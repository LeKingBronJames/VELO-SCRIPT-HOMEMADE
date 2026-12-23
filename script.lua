--[[
================================================================================
  VELO HUB  -  authorized test-instance toolkit for Velo (PlaceId 140143617091915)
================================================================================
  Single-file executor script. Everything runs client-side and talks to the game
  through its own modules, its own Club RemoteEvent and its own input path.

  Tabs
    AUTO RACER     - drives pedal / sprint / tuck / steering for you
    TELEPORT       - mode switching (Home / Solo / Test / Tour / Island / Practice 1-5)
                     + track jumps (course position, lane, next split, finish run-in)
    ECONOMY        - auto claim daily + quests, auto skin spin, auto daily wheel,
                     manual buy next bike / upgrade part / equip best owned bike
    TUNERS         - infinite stamina, anti-fall, hop power, speed multiplier, boost
    ESP / TELEMETRY- live telemetry HUD + rival / rider / gate / split markers

  Controls
    F2        show / hide the panel (button V on the right edge also toggles it)
    H         hop (when Hop Boost is on)
    Drag the header (or the HUD) to move it

  Mobile / touch
    Tap V to show/hide the panel, tap HOP to trigger the boosted hop.
    Buttons, toggles and slider tracks get larger touch hit areas, the panel
    shrinks its height (scrollable tabs) or scales down to fit the viewport,
    and the HUD starts top-left so it clears the game's thumb controls.

  No files are modified. The only game-side change is a runtime wrapper around
  Dynamics.step (restored by UNLOAD) plus one Club.OnClientEvent listener.
================================================================================
]]

local Players = game:GetService("Players")
local RunService = game:GetService("RunService")
local UserInputService = game:GetService("UserInputService")
local ReplicatedStorage = game:GetService("ReplicatedStorage")

local lp = Players.LocalPlayer

local isTouch = false
do
	local ok, te = pcall(function()
		return UserInputService.TouchEnabled == true
	end)
	isTouch = ok and te == true
end

local function log(msg)
	print("[VeloHub] " .. tostring(msg))
end

local function hex(h, fallback)
	local ok, c = pcall(Color3.fromHex, tostring(h or ""))
	if ok and typeof(c) == "Color3" then
		return c
	end
	return fallback or Color3.fromRGB(255, 255, 255)
end

-- ---------------------------------------------------------------- modules ----

local Velo = ReplicatedStorage:WaitForChild("Velo", 15)
local Club = Velo and Velo:WaitForChild("Club", 10)
if not (Velo and Club) then
	log("Velo folder / Club remote not found - is this the Velo place?")
	return
end

local function safeRequire(name)
	local inst = Velo:FindFirstChild(name)
	if not inst then
		log("missing module: " .. name)
		return nil
	end
	local ok, mod = pcall(require, inst)
	if not ok then
		log("require failed for " .. name .. ": " .. tostring(mod))
		return nil
	end
	return mod
end

local cfg = safeRequire("BikeConfig") or {}
local Dynamics = safeRequire("Dynamics")
local circuitsMod = safeRequire("Circuits") or {}
local Breakwater = safeRequire("Breakwater")
local courseMod = safeRequire("Course")
local tourMod = safeRequire("Tour")
local Island = safeRequire("Island")
local Rewards = safeRequire("Rewards")
local Drivetrain = safeRequire("Drivetrain")
local Kit = safeRequire("Kit")
local DailyWheel = safeRequire("DailyWheel")
local Field = safeRequire("Field")

local SCALE = tonumber(cfg.Scale) or 3.25
local MAXSPEED = tonumber(cfg.MaxSpeed) or 32
local ENERGYCAP = tonumber(cfg.Energy) or 100
local JUMPSPEED = tonumber(cfg.JumpSpeed) or 5.65
local JUMPCOST = tonumber(cfg.JumpCost) or 7
local JUMPDELAY = tonumber(cfg.JumpDelay) or 0.19

-- ---------------------------------------------------------------- settings ---

local S = {
	auto = { on = false, sprint = true, tuck = true, steer = true, lane = 0, floor = 25 },
	tp = { pct = 0, lane = 0 },
	ec = { daily = true, quests = true, spin = true, wheel = true },
	t = { infStam = false, antiFall = false, hopBoost = false, hopPower = 1.5, speedMult = 1, boost = false },
	e = { hud = true, rivals = true, riders = true, gate = true, split = true },
}

-- ---------------------------------------------------------------- runtime ----

local unloaded = false
local lobby = nil
local raceInst = nil
local commandFn = nil
local handlerFn = nil
local stateUpIdx = nil
local hookOK = false
local stepCallable = nil
local restoreStep = nil

local lastState = nil
local lastStateAt = 0
local profileData = nil
local fieldRiders = nil

local tpReq = nil
local hopRequested = false
local boostKick = false

local myKeys = {}
local conns = {}
local keep = function(c)
	if c then
		conns[#conns + 1] = c
	end
	return c
end

local pending = { daily = 0, quest = 0, spin = 0, wheel = 0 }
local questTries = 0
local dailyTries = 0
local spinTries = 0
local lastEconMsg = ""
local lastEconAt = 0

-- forward refs filled by buildUi()
local root = nil
local panel = nil
local floating = nil
local hopBtn = nil
local uiScaleObj = nil
local uiScaleMul = 1
local refreshViewport = nil
local COL = nil
local hudFrame = nil
local hudLabel = nil
local lblAutoStatus = nil
local lblTpStatus = nil
local lblEcStatus = nil
local lblTunerStatus = nil
local lblEspStatus = nil
local lblFooter = nil
local tabButtons = {}
local tabFrames = {}
local espPool = {}

-- ------------------------------------------------------------- reflection ----

local function uvals(fn)
	local out = {}
	if type(fn) ~= "function" then
		return out
	end
	if type(getupvalues) == "function" then
		local ok, t = pcall(getupvalues, fn)
		if ok and type(t) == "table" then
			for k, v in pairs(t) do
				if type(k) == "number" then
					out[k] = v
				end
			end
			if next(out) then
				return out
			end
		end
	end
	do
		local ok, t = pcall(function()
			return debug.getupvalues(fn)
		end)
		if ok and type(t) == "table" then
			for k, v in pairs(t) do
				if type(k) == "number" then
					out[k] = v
				end
			end
			if next(out) then
				return out
			end
		end
	end
	for i = 1, 96 do
		local ok, a, b = pcall(debug.getupvalue, fn, i)
		if not ok then
			break
		end
		local v
		if type(a) == "string" and b ~= nil then
			v = b
		else
			v = a
		end
		if v == nil then
			break
		end
		out[i] = v
	end
	return out
end

local function isLobbyTable(t)
	if type(t) ~= "table" then
		return false
	end
	if type(t.touch) ~= "table" then
		return false
	end
	if type(t.build) ~= "function" or type(t.show) ~= "function" then
		return false
	end
	if type(t.toast) ~= "function" then
		return false
	end
	return type(t.page) == "string" or t.page == nil
end

local function isRaceTable(t)
	return type(t) == "table"
		and type(t.pack) == "table"
		and type(t.step) == "function"
		and type(t.prepare) == "function"
		and type(t.state) == "string"
		and type(t.best) == "table"
end

local function isDynState(t)
	return type(t) == "table"
		and type(t.bike) == "number"
		and type(t.s) == "number"
		and type(t.speed) == "number"
		and type(t.steer) == "number"
		and type(t.energy) == "number"
		and typeof(t.pos) == "Vector3"
end

local function arityOf(fn)
	local ok, a = pcall(function()
		return debug.info(fn, "a")
	end)
	if ok and type(a) == "number" then
		return a
	end
	return nil
end

local function discover()
	local fns = {}
	if type(getconnections) == "function" then
		local ok, cs = pcall(getconnections, Club.OnClientEvent)
		if ok and type(cs) == "table" then
			for _, c in ipairs(cs) do
				local fn = c.Function or c["function"] or c.func
				if type(fn) == "function" then
					fns[#fns + 1] = fn
				end
			end
		end
	end
	for _, fn in ipairs(fns) do
		local list = uvals(fn)
		for i, v in pairs(list) do
			if not lobby and isLobbyTable(v) then
				lobby = v
			end
			if not raceInst and isRaceTable(v) then
				raceInst = v
			end
			if not stateUpIdx and type(i) == "number" and isDynState(v) then
				stateUpIdx = i
				handlerFn = fn
			end
		end
	end
	if not lobby or not raceInst then
		for _, fn in ipairs(fns) do
			local list = uvals(fn)
			for _, t in pairs(list) do
				if type(t) == "table" and t ~= lobby then
					pcall(function()
						for _, v in pairs(t) do
							if not lobby and isLobbyTable(v) then
								lobby = v
							end
							if not raceInst and isRaceTable(v) then
								raceInst = v
							end
						end
					end)
				end
			end
			if lobby and raceInst then
				break
			end
		end
	end
	if (not lobby or not raceInst) and type(getgc) == "function" then
		pcall(function()
			for _, obj in ipairs(getgc(true)) do
				if type(obj) == "table" then
					if not lobby and isLobbyTable(obj) then
						lobby = obj
					end
					if not raceInst and isRaceTable(obj) then
						raceInst = obj
					end
				end
				if lobby and raceInst then
					break
				end
			end
		end)
	end
end

local function findCommand()
	if type(lobby) ~= "table" then
		return nil
	end
	local score = {}
	local arity = {}
	local function consider(fn)
		if type(fn) ~= "function" then
			return
		end
		score[fn] = (score[fn] or 0) + 1
		if arity[fn] == nil then
			arity[fn] = arityOf(fn) or false
		end
	end
	for _, holder in ipairs({ lobby.codes, lobby.season }) do
		if type(holder) == "table" then
			for _, fn in pairs(holder) do
				if type(fn) == "function" then
					for _, v in pairs(uvals(fn)) do
						consider(v)
					end
				end
			end
		end
	end
	if type(lobby.build) == "function" then
		for _, v in pairs(uvals(lobby.build)) do
			consider(v)
		end
	end
	local best, bestScore = nil, 0
	for fn, n in pairs(score) do
		local s = n * 10 + (arity[fn] == 2 and 5 or 0)
		if s > bestScore then
			best, bestScore = fn, s
		end
	end
	if best then
		return best
	end
	if type(getgc) == "function" then
		local found = nil
		pcall(function()
			for _, obj in ipairs(getgc(true)) do
				if found then
					break
				end
				if type(obj) == "function" and arityOf(obj) == 2 then
					for _, v in pairs(uvals(obj)) do
						if v == lobby then
							found = obj
							break
						end
					end
				end
			end
		end)
		return found
	end
	return nil
end

-- ------------------------------------------------------------ game helpers ---

local function getData()
	if type(lobby) == "table" and type(lobby.data) == "table" then
		return lobby.data
	end
	if type(profileData) == "table" then
		return profileData
	end
	return nil
end

local function fireCommand(action, arg)
	if type(commandFn) == "function" then
		local ok, err = pcall(commandFn, action, arg)
		if not ok then
			log("command " .. tostring(action) .. " failed: " .. tostring(err))
		end
		return ok
	end
	-- direct remote fallback when the UI command closure could not be recovered
	local ok = pcall(function()
		if action == "claimDaily" then
			Club:FireServer("claimDaily")
		elseif action == "claimQuest" then
			Club:FireServer("claimQuest", arg)
		elseif action == "spin" then
			Club:FireServer("spin")
		elseif action == "buyBike" then
			Club:FireServer("buyBike", arg)
		elseif action == "pick" then
			Club:FireServer("pick", arg)
		elseif action == "upgrade" and type(arg) == "table" then
			local d = getData()
			Club:FireServer("upgrade", arg[1], arg[2], d and d.bike or 2)
		else
			error("no command closure for " .. tostring(action))
		end
	end)
	return ok
end

local function commafy(n)
	local s = tostring(math.floor(tonumber(n) or 0))
	local out = (s:reverse():gsub("(%d%d%d)", "%1,")):reverse()
	out = out:gsub("^,", "")
	return out
end

local function detectCourse(state)
	if not state then
		return nil
	end
	if state.tour and tourMod then
		return tourMod
	end
	if state.track and circuitsMod[state.track] then
		return circuitsMod[state.track]
	end
	if Breakwater and courseMod then
		local s = state.s or 0
		local x = state.x or 0
		local ok1, pB = pcall(Breakwater.sample, s, x)
		local ok2, pC = pcall(courseMod.sample, s, x)
		if ok1 and ok2 and typeof(state.pos) == "Vector3" and typeof(pB) == "Vector3" and typeof(pC) == "Vector3" then
			if (pC - state.pos).Magnitude < (pB - state.pos).Magnitude - 0.5 then
				return courseMod
			end
		end
	end
	return Breakwater or courseMod
end

local function getState()
	local now = os.clock()
	if lastState and now - lastStateAt < 0.75 then
		return lastState
	end
	if handlerFn and stateUpIdx then
		local ok, list = pcall(uvals, handlerFn)
		if ok and type(list) == "table" then
			local v = list[stateUpIdx]
			if type(v) == "table" and type(v.s) == "number" then
				lastState = v
				return v
			end
		end
	end
	return nil
end

local function courseInfo(st)
	if not st then
		if raceInst and raceInst.state == "GRID" then
			return Breakwater, "SOLO RACE"
		end
		return nil, "IDLE"
	end
	if st.island then
		return nil, "ISLAND"
	end
	if st.tour and tourMod then
		return tourMod, "TOUR"
	end
	if st.track and circuitsMod[st.track] then
		return circuitsMod[st.track], "PRACTICE " .. tostring(circuitsMod[st.track].name or st.track)
	end
	if raceInst and (raceInst.state == "LIVE" or raceInst.state == "RESULT" or raceInst.state == "GRID") and not st.online then
		return Breakwater, "SOLO RACE"
	end
	if st.online then
		return detectCourse(st), "ONLINE"
	end
	local c = detectCourse(st)
	if c == courseMod then
		return c, "TEST TRACK"
	end
	return c, "FREE RIDE"
end

local function tpTarget(st)
	local course = select(1, courseInfo(st))
	if not course then
		return nil
	end
	local limit = math.max(10, (tonumber(course.finish or course.length) or 1000) - 20)
	local target = (S.tp.pct / 100) * limit
	return math.clamp(target, 0, limit), limit, course
end

-- -------------------------------------------------------- teleport & tuners --

local function applyTeleport(state, req)
	if state.island then
		if Island and req.gate then
			local tr = Island.track(state.island)
			local pts = tr and tr.points
			if pts and #pts > 4 then
				local g = math.clamp((state.gate or 2) + 1, 2, #pts - 2)
				local p = pts[g]
				local a = pts[g + 1]
				state.pos = p
				state.heading = math.atan2(a.X - p.X, -(a.Z - p.Z))
				state.segment = g
				state.gate = math.min(#pts, g + 8)
				state.vx = 0
				state.air = false
				state.vy = 0
				state.pitch = 0
				state.speed = math.min(state.speed or 0, 6)
				return true
			end
		end
		return false
	end
	local course = detectCourse(state)
	if not course then
		return false
	end
	local maxS = math.max(0, (tonumber(course.length or course.finish) or 1000) - 6)
	local sNew = math.clamp(tonumber(req.s) or 0, 0, maxS)
	local lim = state.track and 13 or 12
	local xNew = math.clamp(tonumber(req.x) or tonumber(state.x) or 0, -lim, lim)
	local pos, h, p = course.sample(sNew, xNew)
	if typeof(pos) ~= "Vector3" then
		return false
	end
	state.s = sNew
	state.x = xNew
	state.pos = pos
	state.heading = h or state.heading
	state.pitch = p or 0
	state.yaw = 0
	state.steer = 0
	state.turnRate = 0
	state.vx = 0
	state.cross = 0
	state.air = false
	state.vy = 0
	state.flight = 0
	state.impact = 0
	state.rub = 0
	state.down = 0
	state.crash = 0
	state.cooldown = 0
	state.slip = 0
	state.sliding = false
	state.segment = nil
	return true
end

local function driveInput(state, input)
	if not input or S.auto.on ~= true then
		return
	end
	-- solo race RESULT passes its own auto-brake table; leave it alone
	if input.brake == true and input.pedal == nil and input.sprint == nil then
		return
	end
	local speed = state.speed or 0
	local energy = state.energy or 0
	local grade = state.grade or 0
	local tired = state.tired == true

	local wantSprint, wantTuck = false, false
	if S.auto.sprint and not tired and energy > S.auto.floor then
		wantSprint = true
	end
	if S.auto.tuck then
		if grade < -0.03 and speed > 5 then
			wantTuck = true
		elseif energy < S.auto.floor and speed > 9 and grade < 0.03 then
			wantTuck = true
		end
	end
	if wantTuck then
		wantSprint = false
	end
	input.pedal = not wantTuck
	input.sprint = wantSprint and not wantTuck
	input.tuck = wantTuck
	input.brake = false

	if S.auto.steer then
		if state.island then
			local g = 0
			if Island and Island.guidance then
				local ok, a = pcall(Island.guidance, state, speed)
				if ok and type(a) == "number" then
					g = a
				end
			end
			input.turn = math.clamp(g * 0.6, -1, 1)
		else
			local l = cfg.SteerLinear or 0.6
			local maxTurn = cfg.MaxTurn or 1.32
			local latAcc = cfg.LateralAccel or 13.2
			local centering = cfg.Centering or 1.45
			local x = state.x or 0
			local yaw = state.yaw or 0
			local v = math.max(speed, 1)
			local k = 2.6
			local f = math.min(1, speed / 2)
			local amax = math.min(maxTurn, latAcc / math.max(speed, 0.1)) * f
			if amax > 0.02 and speed > 1.2 then
				local rate = (centering + k) / (4 * v * SCALE)
				local yawDes = math.clamp((S.auto.lane - x) * rate, -0.55, 0.55)
				local uEff = (centering * yawDes + k * (yawDes - yaw)) / amax
				local sgn = uEff >= 0 and 1 or -1
				local a = math.min(0.999, math.abs(uEff))
				local s
				if (1 - l) > 0.0001 then
					s = (-l + math.sqrt(l * l + 4 * (1 - l) * a)) / (2 * (1 - l))
				else
					s = a
				end
				local cmd = sgn * s
				cmd = cmd + (cmd - (state.steer or 0)) * 0.45
				if state.online then
					input.turn = math.abs(cmd) < 0.12 and 0 or (cmd > 0 and 1 or -1)
				else
					input.turn = math.clamp(cmd, -1, 1)
				end
			else
				input.turn = 0
			end
		end
	end
end

local function preStep(state, input)
	if tpReq then
		local req = tpReq
		tpReq = nil
		pcall(applyTeleport, state, req)
	end
	local t = S.t
	if t.infStam then
		state.energy = ENERGYCAP
		state.tired = false
		state.lock = 0
	end
	if t.antiFall then
		if (state.down or 0) > 0 then
			state.down = 0
		end
		state.slip = 0
		state.sliding = false
		if (state.crash or 0) > 0 then
			state.crash = 0
		end
		state.cooldown = 0
	end
	if t.boost and boostKick and (state.down or 0) <= 0 and not state.frozen then
		boostKick = false
		local mx = MAXSPEED * math.max(1, tonumber(t.speedMult) or 1) * 1.25
		state.speed = math.min((state.speed or 0) + 7, mx)
	end
	if t.hopBoost and input then
		local want = input.jump == true or hopRequested
		if want then
			hopRequested = false
			if not state.air and (state.jumpTimer or 0) <= 0 and (state.down or 0) <= 0 and (state.crash or 0) <= 0 and not state.frozen and type(state.speed) == "number" then
				local spec = state.monster and cfg.MonsterSpec or (cfg.Bikes and cfg.Bikes[state.bike]) or nil
				local hop = ((spec and tonumber(spec.Hop)) or 1) * (tonumber(t.hopPower) or 1.5)
				local grade = state.grade or 0
				state.vy = (state.speed or 0) * SCALE * math.sin(math.atan(grade)) + JUMPSPEED * hop * SCALE
				state.air = true
				state.hops = (state.hops or 0) + 1
				if not t.infStam then
					state.energy = math.max(0, (state.energy or 0) - JUMPCOST)
				end
				state.wheelie = 0
				state.wheelieAngle = 0
				state.wheelieRate = 0
				state.wheelieRun = 0
				state.wheelieTime = 0
				state.jumpTimer = JUMPDELAY
			end
			input.jump = false
		end
	else
		hopRequested = false
	end
	if S.auto.on and input and not state.online then
		pcall(driveInput, state, input)
	end
end

local function postStep(state, input)
	local t = S.t
	if t.infStam then
		state.energy = ENERGYCAP
		state.tired = false
		state.lock = 0
	end
	if t.antiFall then
		if (state.down or 0) > 0 then
			state.down = 0
			state.crash = 0
			state.cooldown = 0
			state.launchV = 0
			state.fallHeading = nil
			state.reason = nil
		end
		state.slip = 0
		state.sliding = false
		state.crushed = 0
	end
	local mult = tonumber(t.speedMult) or 1
	if t.boost then
		mult = mult * 1.25
	end
	if mult ~= 1 and type(state.speed) == "number" and state.speed > 0 and not state.frozen then
		state.speed = math.min(state.speed * mult, MAXSPEED * math.max(1, mult))
	end
end

local function stepHook(state, input, dt)
	local fn = stepCallable or restoreStep
	if type(state) ~= "table" or type(dt) ~= "number" or type(fn) ~= "function" then
		if fn then
			return fn(state, input, dt)
		end
		return
	end
	if state.rival or state.auto then
		return fn(state, input, dt)
	end
	lastState = state
	
