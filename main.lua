--[[
  PHONK CHESS HINT HUB v11
  - Đọc bàn cờ từ EditableImage (Lens(Board) 288x288) hoặc vùng khoanh tay
  - Dựng FEN, engine alpha-beta (depth 2/3/4)
  - Vẽ mũi tên gợi ý nước đi tốt nhất + điểm đánh giá
  - Menu bật/tắt hint, đọc lại vùng khoanh, nhập FEN tay
]]

local Players = game:GetService("Players")
local RS = game:GetService("ReplicatedStorage")
local UIS = game:GetService("UserInputService")
local RunService = game:GetService("RunService")
local CoreGui = game:GetService("CoreGui")
local TweenService = game:GetService("TweenService")

local LP = Players.LocalPlayer
local PlayerGui = LP:WaitForChild("PlayerGui")

-- ============================================================
-- 1. CẤU HÌNH
-- ============================================================
local CONFIG = {
    Enabled = true,
    Depth = 2,                 -- 2 / 3 / 4
    AutoReload = true,         -- tự đọc lại vùng khoanh mỗi 1.5s
    ReloadInterval = 1.5,
    ArrowColor = Color3.fromRGB(255, 220, 60),
    ArrowWidth = 6,
    Debug = false,
}

-- ============================================================
-- 2. GAME REFS (theo log của bạn)
-- ============================================================
local BoardImage = nil
local BoardBox = nil -- {X=0,Y=0,W=288,H=288} trong pixel của EditableImage

local function findBoard()
    -- RS = ChessView, ChessCollection, ChessBattle (theo log)
    local cands = {}
    for _, name in ipairs({"ChessView","ChessCollection","ChessBattle"}) do
        local obj = RS:FindFirstChild(name)
        if obj then table.insert(cands, obj) end
    end
    -- tìm descendant là EditableImage tên Board hoặc Lens
    local function scan(root)
        for _, d in ipairs(root:GetDescendants()) do
            local ok, isEI = pcall(function() return d:IsA("EditableImage") end)
            if ok and isEI then
                local n = d.Name
                local pn = d.Parent and d.Parent.Name or ""
                if string.find(n, "Board") or string.find(pn, "Board") or string.find(pn, "Lens") then
                    return d
                end
            end
        end
        return nil
    end
    for _, c in ipairs(cands) do
        local ei = scan(c)
        if ei then return ei end
    end
    -- fallback: quét toàn bộ game
    return scan(game)
end

local function getImageSize(img)
    local ok, w, h = pcall(function()
        return img.Size.X, img.Size.Y
    end)
    if ok and w and h and w > 0 and h > 0 then return w, h end
    return 288, 288
end

-- ============================================================
-- 3. ĐỌC PIXEL AN TOÀN
-- ============================================================
local function readPixel(img, x, y)
    local ok, r, g, b, a = pcall(function()
        local c = img:GetPixel(Vector2.new(x, y))
        return c.R, c.G, c.B, c.A
    end)
    if ok and r then
        return Color3.new(r, g, b), a or 1
    end
    return Color3.new(0,0,0), 0
end

-- heuristic: quân trắng sáng, quân đen tối, ô nền hồng/vàng
local function isWhitePiece(c)
    return c.R > 0.72 and c.G > 0.72 and c.B > 0.70
end
local function isDarkPiece(c)
    return c.R < 0.40 and c.G < 0.40 and c.B < 0.42
end
local function isLightSquare(c)
    -- vàng nhạt: R>G>B
    return c.R > 0.75 and c.G > 0.65 and c.B < 0.65
end
local function isDarkSquare(c)
    -- hồng đậm: R cao, G thấp, B trung
    return c.R > 0.55 and c.G < 0.45 and c.B < 0.55
end

-- ============================================================
-- 4. NHẬN DIỆN QUÂN CỜ TRÊN 1 Ô
-- ============================================================
local function classifyCell(img, ox, oy, cw, ch)
    local white, dark, total = 0, 0, 0
    local step = 3
    for y = oy + 4, oy + ch - 4, step do
        for x = ox + 4, ox + cw - 4, step do
            local c = readPixel(img, math.floor(x), math.floor(y))
            total += 1
            if isWhitePiece(c) then white += 1
            elseif isDarkPiece(c) then dark += 1 end
        end
    end
    if total == 0 then return "" end
    local wr = white / total
    local dr = dark / total
    if wr > 0.18 and wr > dr then return "W" end
    if dr > 0.18 and dr > wr then return "B" end
    return "" -- ô trống
end

-- Phân biệt loại quân (P,N,B,R,Q,K) bằng pattern pixel đơn giản
-- Dùng tỉ lệ pixel tối/sáng theo chiều cao để đoán thô (fallback P cho quân lính)
local function classifyPiece(img, ox, oy, cw, ch, side)
    local rows = {}
    local stepY = math.max(1, math.floor(ch / 6))
    for i = 0, 5 do
        local y = oy + i * stepY + math.floor(stepY / 2)
        local cnt = 0
        local tot = 0
        for x = ox + 3, ox + cw - 3, 2 do
            local c = readPixel(img, math.floor(x), math.floor(y))
            tot += 1
            if side == "W" then
                if isWhitePiece(c) then cnt += 1 end
            else
                if isDarkPiece(c) then cnt += 1 end
            end
        end
        rows[i] = tot > 0 and cnt / tot or 0
    end
    -- đặc trưng: hàng giữa (i=2,3) rộng -> lính; đỉnh nhọn -> mã/tượng...
    local mid = (rows[2] + rows[3]) / 2
    local top = rows[0]
    local bot = rows[5]
    -- quy tắc heuristic:
    if top > 0.35 and mid > 0.45 then return "Q" end        -- đầu rộng giữa rộng
    if top < 0.15 and mid > 0.45 and bot > 0.5 then return "R" end -- thân thẳng
    if top > 0.30 and mid < 0.35 then return "N" end        -- đầu nhô
    if mid < 0.30 and bot > 0.4 then return "B" end         -- thân hẹp đáy rộng
    return "P" -- mặc định lính
end

-- ============================================================
-- 5. ĐỌC TOÀN BÀN -> FEN
-- ============================================================
local function readBoardFEN(img, box)
    local w, h = getImageSize(img)
    local x0 = box and box.X or 0
    local y0 = box and box.Y or 0
    local bw = box and box.W or w
    local bh = box and box.H or h
    local cw = bw / 8
    local ch = bh / 8

    local pieces = {}
    local whiteCount, darkCount = 0, 0

    for r = 0, 7 do
        for c = 0, 7 do
            local ox = x0 + c * cw
            local oy = y0 + r * ch
            local side = classifyCell(img, ox, oy, cw, ch)
            local piece = ""
            if side ~= "" then
                piece = classifyPiece(img, ox, oy, cw, ch, side)
                if side == "W" then whiteCount += 1 else darkCount += 1 end
            end
            pieces[r * 8 + c] = {side = side, piece = piece}
        end
    end

    local total = whiteCount + darkCount
    if total < 2 then
        return nil, "Chỉ đọc được " .. total .. " quân rời (nghi nhiễu — đã chặn gợi ý ảo)"
    end

    -- Dựng FEN (rank 8 ở trên cùng tương ứng r=0)
    local fenRows = {}
    for r = 0, 7 do
        local s = ""
        local empty = 0
        for c = 0, 7 do
            local p = pieces[r * 8 + c]
            if p.side == "" then
                empty += 1
            else
                if empty > 0 then s = s .. empty; empty = 0 end
                local letter = p.piece
                if p.side == "W" then
                    s = s .. letter
                else
                    s = s .. string.lower(letter)
                end
            end
        end
        if empty > 0 then s = s .. empty end
        fenRows[r + 1] = s
    end
    local fen = table.concat(fenRows, "/") .. " w - - 0 1"
    return fen, string.format("Đọc %d quân (%d trắng, %d đen)", total, whiteCount, darkCount)
end

-- ============================================================
-- 6. ENGINE CỜ VUA (alpha-beta nhúng, thuần Lua)
-- ============================================================
local Chess = {}
Chess.__index = Chess

local values = { p = 100, n = 320, b = 330, r = 500, q = 900, k = 20000 }

local function fenToBoard(fen)
    local b = {}
    for i = 0, 63 do b[i] = "." end
    local ranks = string.split(fen, "/")
    for r = 0, 7 do
        local rank = ranks[r + 1] or "8"
        local c = 0
        for i = 1, #rank do
            local ch = rank:sub(i, i)
            local n = tonumber(ch)
            if n then
                c += n
            else
                b[r * 8 + c] = ch
                c += 1
            end
        end
    end
    return b
end

local function boardToFen(b, turn)
    local ranks = {}
    for r = 0, 7 do
        local s, empty = "", 0
        for c = 0, 7 do
            local p = b[r * 8 + c]
            if p == "." then empty += 1
            else
                if empty > 0 then s = s .. empty; empty = 0 end
                s = s .. p
            end
        end
        if empty > 0 then s = s .. empty end
        ranks[r + 1] = s
    end
    return table.concat(ranks, "/") .. " " .. (turn or "w") .. " - - 0 1"
end

local function inside(r, c) return r >= 0 and r < 8 and c >= 0 and c < 8 end
local function isWhite(p) return p ~= "." and p:match("%u") ~= nil end
local function isBlack(p) return p ~= "." and p:match("%l") ~= nil end
local function lower(p) return p:lower() end

local function genMoves(b, whiteTurn)
    local moves = {}
    local function add(fr, fc, tr, tc)
        if inside(tr, tc) then
            local dst = b[tr * 8 + tc]
            if dst == "." or (whiteTurn and isBlack(dst)) or ((not whiteTurn) and isWhite(dst)) then
                moves[#moves + 1] = {fr, fc, tr, tc}
            end
        end
    end
    for r = 0, 7 do
        for c = 0, 7 do
            local p = b[r * 8 + c]
            if p ~= "." then
                local white = isWhite(p)
                if white == whiteTurn then
                    local t = lower(p)
                    if t == "p" then
                        local dir = white and -1 or 1
                        local startRow = white and 6 or 1
                        if inside(r + dir, c) and b[(r + dir) * 8 + c] == "." then
                            add(r, c, r + dir, c)
                            if r == startRow and b[(r + 2 * dir) * 8 + c] == "." then
                                add(r, c, r + 2 * dir, c)
                            end
                        end
                        for _, dc in ipairs({-1, 1}) do
                            local nr, nc = r + dir, c + dc
                            if inside(nr, nc) then
                                local dst = b[nr * 8 + nc]
                                if (white and isBlack(dst)) or ((not white) and isWhite(dst)) then
                                    add(r, c, nr, nc)
                                end
                            end
                        end
                    elseif t == "n" then
                        for _, d in ipairs({{-2,-1},{-2,1},{-1,-2},{-1,2},{1,-2},{1,2},{2,-1},{2,1}}) do
                            add(r, c, r + d[1], c + d[2])
                        end
                    elseif t == "b" then
                        for _, d in ipairs({{-1,-1},{-1,1},{1,-1},{1,1}}) do
                            local nr, nc = r + d[1], c + d[2]
                            while inside(nr, nc) do
                                local dst = b[nr * 8 + nc]
                                if dst == "." then add(r, c, nr, nc)
                                else
                                    if white and isBlack(dst) or ((not white) and isWhite(dst)) then add(r, c, nr, nc) end
                                    break
                                end
                                nr += d[1]; nc += d[2]
                            end
                        end
                    elseif t == "r" then
                        for _, d in ipairs({{-1,0},{1,0},{0,-1},{0,1}}) do
                            local nr, nc = r + d[1], c + d[2]
                            while inside(nr, nc) do
                                local dst = b[nr * 8 + nc]
                                if dst == "." then add(r, c, nr, nc)
                                else
                                    if white and isBlack(dst) or ((not white) and isWhite(dst)) then add(r, c, nr, nc) end
                                    break
                                end
                                nr += d[1]; nc += d[2]
                            end
                        end
                    elseif t == "q" then
                        for _, d in ipairs({{-1,-1},{-1,1},{1,-1},{1,1},{-1,0},{1,0},{0,-1},{0,1}}) do
                            local nr, nc = r + d[1], c + d[2]
                            while inside(nr, nc) do
                                local dst = b[nr * 8 + nc]
                                if dst == "." then add(r, c, nr, nc)
                                else
                                    if white and isBlack(dst) or ((not white) and isWhite(dst)) then add(r, c, nr, nc) end
                                    break
                                end
                                nr += d[1]; nc += d[2]
                            end
                        end
                    elseif t == "k" then
                        for _, d in ipairs({{-1,-1},{-1,0},{-1,1},{0,-1},{0,1},{1,-1},{1,0},{1,1}}) do
                            add(r, c, r + d[1], c + d[2])
                        end
                    end
                end
            end
        end
    end
    return moves
end

local function evaluate(b)
    local score = 0
    for i = 0, 63 do
        local p = b[i]
        if p ~= "." then
            local v = values[lower(p)]
            if isWhite(p) then score += v else score -= v end
        end
    end
    return score
end

local function makeMove(b, m)
    local fr, fc, tr, tc = m[1], m[2], m[3], m[4]
    local fromIdx, toIdx = fr * 8 + fc, tr * 8 + tc
    local captured = b[toIdx]
    local moving = b[fromIdx]
    b[toIdx] = moving
    b[fromIdx] = "."
    return captured, moving
end

local function undoMove(b, m, captured, moving)
    local fr, fc, tr, tc = m[1], m[2], m[3], m[4]
    b[fr * 8 + fc] = moving
    b[tr * 8 + tc] = captured
end

local function alphaBeta(b, depth, alpha, beta, whiteTurn)
    if depth == 0 then return evaluate(b) end
    local moves = genMoves(b, whiteTurn)
    if #moves == 0 then return whiteTurn and -99999 or 99999 end
    if whiteTurn then
        local best = -math.huge
        for _, m in ipairs(moves) do
            local cap, mov = makeMove(b, m)
            local sc = alphaBeta(b, depth - 1, alpha, beta, false)
            undoMove(b, m, cap, mov)
            if sc > best then best = sc end
            alpha = math.max(alpha, best)
            if beta <= alpha then break end
        end
        return best
    else
        local best = math.huge
        for _, m in ipairs(moves) do
            local cap, mov = makeMove(b, m)
            local sc = alphaBeta(b, depth - 1, alpha, beta, true)
            undoMove(b, m, cap, mov)
            if sc < best then best = sc end
            beta = math.min(beta, best)
            if beta <= alpha then break end
        end
        return best
    end
end

local function bestMove(fen, depth, whiteTurn)
    local b = fenToBoard(fen)
    local moves = genMoves(b, whiteTurn)
    if #moves == 0 then return nil, "Không có nước đi" end
    local bestSc = whiteTurn and -math.huge or math.huge
    local bestM = nil
    for _, m in ipairs(moves) do
        local cap, mov = makeMove(b, m)
        local sc = alphaBeta(b, depth - 1, -math.huge, math.huge, not whiteTurn)
        undoMove(b, m, cap, mov)
        if (whiteTurn and sc > bestSc) or ((not whiteTurn) and sc < bestSc) then
            bestSc = sc
            bestM = m
        end
    end
    local files = "abcdefgh"
    local function sq(r, c) return files:sub(c + 1, c + 1) .. tostring(8 - r) end
    return bestM and (sq(bestM[1], bestM[2]) .. sq(bestM[3], bestM[4])) or nil, bestSc
end

-- ============================================================
-- 7. UI (theo ảnh bạn gửi)
-- ============================================================
local gui = Instance.new("ScreenGui")
gui.Name = "PhonkChessHint"
gui.ResetOnSpawn = false
gui.ZIndexBehavior = Enum.ZIndexBehavior.Sibling
gui.Parent = CoreGui

local main = Instance.new("Frame")
main.Size = UDim2.new(0, 280, 0, 420)
main.Position = UDim2.new(1, -300, 0, 100)
main.BackgroundColor3 = Color3.fromRGB(24, 26, 38)
main.BorderSizePixel = 0
main.Parent = gui

local title = Instance.new("TextLabel")
title.Size = UDim2.new(1, -40, 0, 36)
title.Position = UDim2.new(0, 12, 0, 6)
title.BackgroundTransparency = 1
title.Text = "nghu hub v11"
title.TextColor3 = Color3.fromRGB(230, 230, 255)
title.Font = Enum.Font.GothamBold
title.TextXAlignment = Enum.TextXAlignment.Left
title.Parent = main

local btnToggle = Instance.new("TextButton")
btnToggle.Size = UDim2.new(1, -24, 0, 40)
btnToggle.Position = UDim2.new(0, 12, 0, 50)
btnToggle.BackgroundColor3 = Color3.fromRGB(40, 160, 90)
btnToggle.Text = "Gợi ý: BẬT"
btnToggle.TextColor3 = Color3.new(1,1,1)
btnToggle.Font = Enum.Font.GothamBold
btnToggle.Parent = main

local function styleBtn(b, col)
    b.BackgroundColor3 = col
    b.TextColor3 = Color3.new(1,1,1)
    b.Font = Enum.Font.GothamBold
    b.BorderSizePixel = 0
end

local btnReload = Instance.new("TextButton")
btnReload.Size = UDim2.new(1, -24, 0, 36)
btnReload.Position = UDim2.new(0, 12, 0, 96)
btnReload.Text = "Đọc lại vùng khoanh: BẬT"
styleBtn(btnReload, Color3.fromRGB(40, 140, 80))
btnReload.Parent = main

local lblDepth = Instance.new("TextLabel")
lblDepth.Size = UDim2.new(1, -24, 0, 20)
lblDepth.Position = UDim2.new(0, 12, 0, 140)
lblDepth.BackgroundTransparency = 1
lblDepth.Text = "Độ sâu:"
lblDepth.TextColor3 = Color3.fromRGB(200,200,220)
lblDepth.Font = Enum.Font.Gotham
lblDepth.TextXAlignment = Enum.TextXAlignment.Left
lblDepth.Parent = main

local depthBtns = {}
for i, d in ipairs({2,3,4}) do
    local b = Instance.new("TextButton")
    b.Size = UDim2.new(0, 80, 0, 32)
    b.Position = UDim2.new(0, 12 + (i-1)*88, 0, 164)
    b.Text = tostring(d)
    styleBtn(b, d == CONFIG.Depth and Color3.fromRGB(70,120,220) or Color3.fromRGB(50,55,75))
    b.Parent = main
    depthBtns[d] = b
    b.MouseButton1Click:Connect(function()
        CONFIG.Depth = d
        for k, bb in pairs(depthBtns) do
            styleBtn(bb, k == d and Color3.fromRGB(70,120,220) or Color3.fromRGB(50,55,75))
        end
    end)
end

local txtFen = Instance.new("TextBox")
txtFen.Size = UDim2.new(1, -24, 0, 28)
txtFen.Position = UDim2.new(0, 12, 0, 206)
txtFen.BackgroundColor3 = Color3.fromRGB(15,16,24)
txtFen.TextColor3 = Color3.fromRGB(180,180,200)
txtFen.PlaceholderText = "Dán FEN thủ công..."
txtFen.Text = ""
txtFen.Font = Enum.Font.Gotham
txtFen.Parent = main

local btnAnalyze = Instance.new("TextButton")
btnAnalyze.Size = UDim2.new(0, 130, 0, 34)
btnAnalyze.Position = UDim2.new(0, 12, 0, 242)
btnAnalyze.Text = "Phân tích FEN"
styleBtn(btnAnalyze, Color3.fromRGB(40,140,80))
btnAnalyze.Parent = main

local btnManual = Instance.new("TextButton")
btnManual.Size = UDim2.new(0, 110, 0, 34)
btnManual.Position = UDim2.new(0, 152, 0, 242)
btnManual.Text = "Khoanh tay"
styleBtn(btnManual, Color3.fromRGB(50,100,180))
btnManual.Parent = main

local status = Instance.new("TextLabel")
status.Size = UDim2.new(1, -24, 0, 60)
status.Position = UDim2.new(0, 12, 0, 284)
status.BackgroundTransparency = 1
status.TextColor3 = Color3.fromRGB(220,220,240)
status.Font = Enum.Font.Gotham
status.TextWrapped = true
status.TextXAlignment = Enum.TextXAlignment.Left
status.TextYAlignment = Enum.TextYAlignment.Top
status.Text = "Chưa đọc được bàn"
status.Parent = main

local btnDebug = Instance.new("TextButton")
btnDebug.Size = UDim2.new(1, -24, 0, 30)
btnDebug.Position = UDim2.new(0, 12, 0, 352)
btnDebug.Text = "Quét FEN & toạ độ (debug)"
styleBtn(btnDebug, Color3.fromRGB(60,65,85))
btnDebug.Parent = main

-- ============================================================
-- 8. VẼ MŨI TÊN GỢI Ý
-- ============================================================
local arrowGui = Instance.new("ScreenGui")
arrowGui.Name = "PhonkArrow"
arrowGui.ResetOnSpawn = false
arrowGui.Parent = CoreGui

local arrow = Instance.new("Frame")
arrow.BackgroundColor3 = CONFIG.ArrowColor
arrow.BorderSizePixel = 0
arrow.Size = UDim2.new(0, 0, 0, 0)
arrow.Visible = false
arrow.Parent = arrowGui

local function clearArrow()
    arrow.Visible = false
end

local function getBoardScreenRect()
    -- Tìm Frame chứa bàn cờ (Lens(Board) parent ImageLabel 288x288)
    if not BoardImage then return nil end
    local parentGui = BoardImage.Parent
    local ok, pos, size = pcall(function()
        local f = parentGui
        while f and not f:IsA("Frame") and not f:IsA("ImageLabel") do
            f = f.Parent
        end
        return f.AbsolutePosition, f.AbsoluteSize
    end)
    if ok and pos and size then
        return pos, size
    end
    return nil
end

local function drawArrow(fr, fc, tr, tc)
    local rect = getBoardScreenRect()
    if not rect then return end
    local pos, size = rect
    local cw = size.X / 8
    local ch = size.Y / 8
    local function center(r, c)
        return pos.X + (c + 0.5) * cw, pos.Y + (r + 0.5) * ch
    end
    local x1, y1 = center(fr, fc)
    local x2, y2 = center(tr, tc)
    local dx, dy = x2 - x1, y2 - y1
    local len = math.sqrt(dx*dx + dy*dy)
    if len < 1 then return end
    local ang = math.deg(math.atan2(dy, dx))
    arrow.Visible = true
    arrow.Size = UDim2.new(0, len, 0, CONFIG.ArrowWidth)
    arrow.Position = UDim2.new(0, x1, 0, y1 - CONFIG.ArrowWidth/2)
    arrow.Rotation = ang
    arrow.BackgroundColor3 = CONFIG.ArrowColor
end

-- ============================================================
-- 9. LOGIC CHÍNH
-- ============================================================
local lastFen = nil
local lastHint = nil

local function parseSquare(s)
    local files = "abcdefgh"
    local c = files:find(s:sub(1,1)) - 1
    local r = 8 - tonumber(s:sub(2,2))
    return r, c
end

local function runAnalyze(fenOverride)
    local fen = fenOverride
    if not fen or fen == "" then
        if not BoardImage then BoardImage = findBoard() end
        if not BoardImage then
            status.Text = "Không tìm thấy EditableImage bàn cờ"
            return
        end
        local b, msg = readBoardFEN(BoardImage, BoardBox)
        if not b then
            status.Text = msg
            return
        end
        fen = b
    end
    lastFen = fen
    local whiteTurn = fen:match("%s([wb])%s") == "w"
    local move, eval = bestMove(fen, CONFIG.Depth, whiteTurn)
    if not move then
        status.Text = "Không tìm được nước đi (FEN: " .. fen .. ")"
        return
    end
    lastHint = move
    status.Text = string.format("FEN: %s\nGợi ý: %s (depth %d, eval %.0f)", fen, move, CONFIG.Depth, eval)
    if CONFIG.Enabled then
        local from, to = move:sub(1,2), move:sub(3,4)
        local fr, fc = parseSquare(from)
        local tr, tc = parseSquare(to)
        drawArrow(fr, fc, tr, tc)
    else
        clearArrow()
    end
end

-- ============================================================
-- 10. KẾT NỐI NÚT
-- ============================================================
btnToggle.MouseButton1Click:Connect(function()
    CONFIG.Enabled = not CONFIG.Enabled
    btnToggle.Text = "Gợi ý: " .. (CONFIG.Enabled and "BẬT" or "TẮT")
    styleBtn(btnToggle, CONFIG.Enabled and Color3.fromRGB(40,160,90) or Color3.fromRGB(100,40,40))
    if not CONFIG.Enabled then clearArrow() end
end)

btnReload.MouseButton1Click:Connect(function()
    CONFIG.AutoReload = not CONFIG.AutoReload
    btnReload.Text = "Đọc lại vùng khoanh: " .. (CONFIG.AutoReload and "BẬT" or "TẮT")
    styleBtn(btnReload, CONFIG.AutoReload and Color3.fromRGB(40,140,80) or Color3.fromRGB(100,40,40))
end)

btnAnalyze.MouseButton1Click:Connect(function()
    local f = txtFen.Text
    if f and f ~= "" then
        runAnalyze(f)
    else
        runAnalyze(nil)
    end
end)

btnDebug.MouseButton1Click:Connect(function()
    BoardImage = findBoard()
    if BoardImage then
        local w, h = getImageSize(BoardImage)
        status.Text = string.format("BoardImage: %s | size %dx%d", BoardImage:GetFullName(), w, h)
    else
        status.Text = "Không tìm thấy BoardImage"
    end
end)

btnManual.MouseButton1Click:Connect(function()
    -- đơn giản: cho phép nhập thủ công toạ độ khoanh qua txtFen? 
    -- Ở đây ta đặt Box mặc định = toàn ảnh 288x288
    BoardBox = {X=0, Y=0, W=288, H=288}
    status.Text = "Đã đặt vùng khoanh = toàn ảnh 288x288"
end)

-- ============================================================
-- 11. AUTO LOOP
-- ============================================================
task.spawn(function()
    while true do
        task.wait(CONFIG.ReloadInterval)
        if CONFIG.Enabled and CONFIG.AutoReload then
            pcall(function()
                BoardImage = BoardImage or findBoard()
                if BoardImage then
                    runAnalyze(nil)
                end
            end)
        end
    end
end)

-- Khởi động
BoardImage = findBoard()
if BoardImage then
    status.Text = "Đã tìm thấy BoardImage, đang đọc..."
    task.wait(0.5)
    runAnalyze(nil)
else
    status.Text = "Không tìm thấy BoardImage — bấm debug"
end
