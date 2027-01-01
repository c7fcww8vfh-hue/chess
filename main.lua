--[[
  PHONK CHESS HINT HUB v11.1  (FIX menu kéo + toggle + khoanh vùng)
]]

local Players   = game:GetService("Players")
local RS        = game:GetService("ReplicatedStorage")
local UIS       = game:GetService("UserInputService")
local CoreGui   = game:GetService("CoreGui")

local LP        = Players.LocalPlayer

-- ============================================================
-- CONFIG
-- ============================================================
local CONFIG = {
    Enabled      = true,
    AutoReload   = true,
    Depth        = 2,
    ReloadEvery  = 1.5,
    ArrowColor   = Color3.fromRGB(255, 220, 60),
    ArrowWidth   = 6,
    Debug        = false,
}

-- ============================================================
-- TÌM BÀN CỜ
-- ============================================================
local BoardImage = nil
local BoardFrame = nil   -- Frame/ImageLabel chứa EditableImage (để lấy AbsolutePosition/Size)

local function findBoard()
    local roots = {}
    for _, n in ipairs({"ChessView","ChessCollection","ChessBattle"}) do
        local o = RS:FindFirstChild(n)
        if o then table.insert(roots, o) end
    end
    table.insert(roots, game)

    for _, root in ipairs(roots) do
        for _, d in ipairs(root:GetDescendants()) do
            local ok, isEI = pcall(function() return d:IsA("EditableImage") end)
            if ok and isEI then
                local nm = (d.Name or "") .. "|" .. ((d.Parent and d.Parent.Name) or "")
                if nm:find("Board") or nm:find("Lens") then
                    BoardImage = d
                    -- tìm GUI cha gần nhất có AbsolutePosition
                    local p = d.Parent
                    while p and not (p:IsA("GuiObject")) do p = p.Parent end
                    BoardFrame = p
                    return true
                end
            end
        end
    end
    return false
end

local function imageSize()
    local ok, s = pcall(function() return BoardImage.Size end)
    if ok and s then return s.X, s.Y end
    return 288, 288
end

-- ============================================================
-- ĐỌC PIXEL
-- ============================================================
local function readPixel(x, y)
    local ok, c = pcall(function() return BoardImage:GetPixel(Vector2.new(x, y)) end)
    if ok and c then return c end
    return Color3.new(0,0,0)
end

local function isWhite(c) return c.R > 0.72 and c.G > 0.72 and c.B > 0.68 end
local function isDark(c)  return c.R < 0.42 and c.G < 0.42 and c.B < 0.45 end

local function classifyCell(ox, oy, cw, ch)
    local w, d, t = 0, 0, 0
    for y = oy + 4, oy + ch - 4, 3 do
        for x = ox + 4, ox + cw - 4, 3 do
            local c = readPixel(math.floor(x), math.floor(y))
            t += 1
            if isWhite(c) then w += 1
            elseif isDark(c) then d += 1 end
        end
    end
    if t == 0 then return "" end
    local wr, dr = w/t, d/t
    if wr > 0.16 and wr > dr then return "W" end
    if dr > 0.16 and dr > wr then return "B" end
    return ""
end

local function classifyPiece(ox, oy, cw, ch, side)
    local rows = {}
    local stepY = math.max(1, math.floor(ch/6))
    for i = 0, 5 do
        local y = oy + i*stepY + math.floor(stepY/2)
        local cnt, tot = 0, 0
        for x = ox+3, ox+cw-3, 2 do
            local c = readPixel(math.floor(x), math.floor(y))
            tot += 1
            if (side == "W" and isWhite(c)) or (side == "B" and isDark(c)) then cnt += 1 end
        end
        rows[i] = tot > 0 and cnt/tot or 0
    end
    local top, mid, bot = rows[0], (rows[2]+rows[3])/2, rows[5]
    if top > 0.35 and mid > 0.45 then return "Q" end
    if top < 0.15 and mid > 0.45 and bot > 0.5 then return "R" end
    if top > 0.30 and mid < 0.35 then return "N" end
    if mid < 0.30 and bot > 0.40 then return "B" end
    return "P"
end

-- ============================================================
-- VÙNG KHOANH (lưu theo PIXEL của ảnh)
-- ============================================================
local CropBox = nil -- {x,y,w,h} trong hệ pixel của EditableImage

local function readBoardFEN()
    if not BoardImage then return nil, "Chưa tìm thấy BoardImage" end
    local iw, ih = imageSize()
    local box = CropBox or {x=0, y=0, w=iw, h=ih}
    local cw, ch = box.w/8, box.h/8

    local pieces, wc, dc = {}, 0, 0
    for r = 0, 7 do
        for c = 0, 7 do
            local ox, oy = box.x + c*cw, box.y + r*ch
            local side = classifyCell(ox, oy, cw, ch)
            local piece = ""
            if side ~= "" then
                piece = classifyPiece(ox, oy, cw, ch, side)
                if side == "W" then wc += 1 else dc += 1 end
            end
            pieces[r*8+c] = {side=side, piece=piece}
        end
    end

    local total = wc + dc
    if total < 4 then
        return nil, "Chỉ đọc được " .. total .. " quân (nghi nhiễu — cần ≥ 4)"
    end
    if math.abs(wc - dc) > total * 0.6 then
        return nil, string.format("Đọc lệch (%d trắng / %d đen) — kiểm tra vùng khoanh", wc, dc)
    end

    local ranks = {}
    for r = 0, 7 do
        local s, empty = "", 0
        for c = 0, 7 do
            local p = pieces[r*8+c]
            if p.side == "" then
                empty += 1
            else
                if empty > 0 then s = s .. empty; empty = 0 end
                s = s .. (p.side == "W" and p.piece or p.piece:lower())
            end
        end
        if empty > 0 then s = s .. empty end
        ranks[r+1] = s
    end
    local fen = table.concat(ranks, "/") .. " w - - 0 1"
    return fen, string.format("Đọc %d quân (%d trắng / %d đen)", total, wc, dc)
end

-- ============================================================
-- ENGINE (alpha-beta)
-- ============================================================
local V = {p=100,n=320,b=330,r=500,q=900,k=20000}
local function lower(p) return p:lower() end
local function isW(p) return p ~= "." and p:match("%u") ~= nil end
local function isB(p) return p ~= "." and p:match("%l") ~= nil end

local function fenToBoard(fen)
    local b = {}
    for i=0,63 do b[i]="." end
    local ranks = string.split(fen, "/")
    for r=0,7 do
        local rank = ranks[r+1] or "8"
        local c = 0
        for i=1,#rank do
            local ch = rank:sub(i,i)
            local n = tonumber(ch)
            if n then c += n
            else b[r*8+c] = ch; c += 1 end
        end
    end
    return b
end

local function inside(r,c) return r>=0 and r<8 and c>=0 and c<8 end

local function genMoves(b, whiteTurn)
    local moves = {}
    local function add(fr,fc,tr,tc)
        if inside(tr,tc) then
            local dst = b[tr*8+tc]
            if dst=="." or (whiteTurn and isB(dst)) or ((not whiteTurn) and isW(dst)) then
                moves[#moves+1] = {fr,fc,tr,tc}
            end
        end
    end
    for r=0,7 do for c=0,7 do
        local p = b[r*8+c]
        if p~="." then
            local white = isW(p)
            if white == whiteTurn then
                local t = lower(p)
                if t=="p" then
                    local dir = white and -1 or 1
                    local start = white and 6 or 1
                    if inside(r+dir,c) and b[(r+dir)*8+c]=="." then
                        add(r,c,r+dir,c)
                        if r==start and b[(r+2*dir)*8+c]=="." then add(r,c,r+2*dir,c) end
                    end
                    for _,dc in ipairs({-1,1}) do
                        local nr,nc = r+dir, c+dc
                        if inside(nr,nc) then
                            local dst = b[nr*8+nc]
                            if (white and isB(dst)) or ((not white) and isW(dst)) then add(r,c,nr,nc) end
                        end
                    end
                elseif t=="n" then
                    for _,d in ipairs({{-2,-1},{-2,1},{-1,-2},{-1,2},{1,-2},{1,2},{2,-1},{2,1}}) do
                        add(r,c,r+d[1],c+d[2])
                    end
                elseif t=="b" then
                    for _,d in ipairs({{-1,-1},{-1,1},{1,-1},{1,1}}) do
                        local nr,nc = r+d[1], c+d[2]
                        while inside(nr,nc) do
                            local dst = b[nr*8+nc]
                            if dst=="." then add(r,c,nr,nc)
                            else
                                if (white and isB(dst)) or ((not white) and isW(dst)) then add(r,c,nr,nc) end
                                break
                            end
                            nr+=d[1]; nc+=d[2]
                        end
                    end
                elseif t=="r" then
                    for _,d in ipairs({{-1,0},{1,0},{0,-1},{0,1}}) do
                        local nr,nc = r+d[1], c+d[2]
                        while inside(nr,nc) do
                            local dst = b[nr*8+nc]
                            if dst=="." then add(r,c,nr,nc)
                            else
                                if (white and isB(dst)) or ((not white) and isW(dst)) then add(r,c,nr,nc) end
                                break
                            end
                            nr+=d[1]; nc+=d[2]
                        end
                    end
                elseif t=="q" then
                    for _,d in ipairs({{-1,-1},{-1,1},{1,-1},{1,1},{-1,0},{1,0},{0,-1},{0,1}}) do
                        local nr,nc = r+d[1], c+d[2]
                        while inside(nr,nc) do
                            local dst = b[nr*8+nc]
                            if dst=="." then add(r,c,nr,nc)
                            else
                                if (white and isB(dst)) or ((not white) and isW(dst)) then add(r,c,nr,nc) end
                                break
                            end
                            nr+=d[1]; nc+=d[2]
                        end
                    end
                elseif t=="k" then
                    for _,d in ipairs({{-1,-1},{-1,0},{-1,1},{0,-1},{0,1},{1,-1},{1,0},{1,1}}) do
                        add(r,c,r+d[1],c+d[2])
                    end
                end
            end
        end
    end end
    return moves
end

local function evaluate(b)
    local s = 0
    for i=0,63 do
        local p = b[i]
        if p~="." then
            local v = V[lower(p)]
            if isW(p) then s += v else s -= v end
        end
    end
    return s
end

local function makeMove(b, m)
    local fi, ti = m[1]*8+m[2], m[3]*8+m[4]
    local cap, mov = b[ti], b[fi]
    b[ti] = mov; b[fi] = "."
    return cap, mov
end
local function undoMove(b, m, cap, mov)
    b[m[1]*8+m[2]] = mov; b[m[3]*8+m[4]] = cap
end

local function alphaBeta(b, d, a, bt, whiteTurn)
    if d == 0 then return evaluate(b) end
    local moves = genMoves(b, whiteTurn)
    if #moves == 0 then return whiteTurn and -99999 or 99999 end
    if whiteTurn then
        local best = -math.huge
        for _,m in ipairs(moves) do
            local cap,mov = makeMove(b,m)
            local sc = alphaBeta(b, d-1, a, bt, false)
            undoMove(b,m,cap,mov)
            if sc>best then best=sc end
            if best>a then a=best end
            if bt<=a then break end
        end
        return best
    else
        local best = math.huge
        for _,m in ipairs(moves) do
            local cap,mov = makeMove(b,m)
            local sc = alphaBeta(b, d-1, a, bt, true)
            undoMove(b,m,cap,mov)
            if sc<best then best=sc end
            if best<bt then bt=best end
            if bt<=a then break end
        end
        return best
    end
end

local function bestMove(fen, depth, whiteTurn)
    local b = fenToBoard(fen)
    local moves = genMoves(b, whiteTurn)
    if #moves == 0 then return nil end
    local bestSc = whiteTurn and -math.huge or math.huge
    local bestM
    for _,m in ipairs(moves) do
        local cap,mov = makeMove(b,m)
        local sc = alphaBeta(b, depth-1, -math.huge, math.huge, not whiteTurn)
        undoMove(b,m,cap,mov)
        if (whiteTurn and sc>bestSc) or ((not whiteTurn) and sc<bestSc) then
            bestSc, bestM = sc, m
        end
    end
    local files = "abcdefgh"
    local function sq(r,c) return files:sub(c+1,c+1)..tostring(8-r) end
    return sq(bestM[1],bestM[2])..sq(bestM[3],bestM[4]), bestSc
end

-- ============================================================
-- UI
-- ============================================================
local gui = Instance.new("ScreenGui")
gui.Name = "PhonkChessHint"
gui.ResetOnSpawn = false
gui.ZIndexBehavior = Enum.ZIndexBehavior.Sibling
gui.Parent = CoreGui

local main = Instance.new("Frame")
main.Size = UDim2.new(0, 280, 0, 430)
main.Position = UDim2.new(1, -300, 0, 100)
main.BackgroundColor3 = Color3.fromRGB(24,26,38)
main.BorderSizePixel = 0
main.Active = true
main.Parent = gui

-- Header kéo được
local header = Instance.new("Frame")
header.Size = UDim2.new(1,0,0,36)
header.BackgroundTransparency = 1
header.Active = true
header.Parent = main

local title = Instance.new("TextLabel")
title.Size = UDim2.new(1,-60,1,0)
title.Position = UDim2.new(0,12,0,0)
title.BackgroundTransparency = 1
title.Text = "nghu hub v11.1"
title.TextColor3 = Color3.fromRGB(230,230,255)
title.Font = Enum.Font.GothamBold
title.TextXAlignment = Enum.TextXAlignment.Left
title.Parent = header

local btnMin = Instance.new("TextButton")
btnMin.Size = UDim2.new(0,30,0,26)
btnMin.Position = UDim2.new(1,-38,0,5)
btnMin.BackgroundColor3 = Color3.fromRGB(50,55,75)
btnMin.Text = "−"
btnMin.TextColor3 = Color3.new(1,1,1)
btnMin.Font = Enum.Font.GothamBold
btnMin.Parent = header

local dragStart, dragStartPos
header.InputBegan:Connect(function(input)
    if input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch then
        dragStart = input.Position
        dragStartPos = main.Position
        input.Changed:Connect(function()
            if input.UserInputState == Enum.UserInputState.End then
                dragStart = nil
            end
        end)
    end
end)
UIS.InputChanged:Connect(function(input)
    if dragStart and (input.UserInputType == Enum.UserInputType.MouseMovement or input.UserInputType == Enum.UserInputType.Touch) then
        local delta = input.Position - dragStart
        main.Position = UDim2.new(
            dragStartPos.X.Scale, dragStartPos.X.Offset + delta.X,
            dragStartPos.Y.Scale, dragStartPos.Y.Offset + delta.Y)
    end
end)

local collapsed = false
btnMin.MouseButton1Click:Connect(function()
    collapsed = not collapsed
    for _,c in ipairs(main:GetChildren()) do
        if c ~= header then c.Visible = not collapsed end
    end
    main.Size = collapsed and UDim2.new(0,280,0,36) or UDim2.new(0,280,0,430)
    btnMin.Text = collapsed and "+" or "−"
end)

local function styleBtn(b, col)
    b.BackgroundColor3 = col
    b.TextColor3 = Color3.new(1,1,1)
    b.Font = Enum.Font.GothamBold
    b.BorderSizePixel = 0
end

-- Nút Gợi ý
local btnHint = Instance.new("TextButton")
btnHint.Size = UDim2.new(1,-24,0,40)
btnHint.Position = UDim2.new(0,12,0,44)
styleBtn(btnHint, Color3.fromRGB(40,160,90))
btnHint.Text = "Gợi ý: BẬT"
btnHint.Parent = main
btnHint.MouseButton1Click:Connect(function()
    CONFIG.Enabled = not CONFIG.Enabled
    btnHint.Text = "Gợi ý: " .. (CONFIG.Enabled and "BẬT" or "TẮT")
    styleBtn(btnHint, CONFIG.Enabled and Color3.fromRGB(40,160,90) or Color3.fromRGB(100,40,40))
    if not CONFIG.Enabled then clearArrow() end
end)

-- Nút Đọc lại
local btnReload = Instance.new("TextButton")
btnReload.Size = UDim2.new(1,-24,0,36)
btnReload.Position = UDim2.new(0,12,0,90)
styleBtn(btnReload, Color3.fromRGB(40,140,80))
btnReload.Text = "Đọc lại vùng khoanh: BẬT"
btnReload.Parent = main
btnReload.MouseButton1Click:Connect(function()
    CONFIG.AutoReload = not CONFIG.AutoReload
    btnReload.Text = "Đọc lại vùng khoanh: " .. (CONFIG.AutoReload and "BẬT" or "TẮT")
    styleBtn(btnReload, CONFIG.AutoReload and Color3.fromRGB(40,140,80) or Color3.fromRGB(100,40,40))
end)

local lblDepth = Instance.new("TextLabel")
lblDepth.Size = UDim2.new(1,-24,0,20)
lblDepth.Position = UDim2.new(0,12,0,132)
lblDepth.BackgroundTransparency = 1
lblDepth.Text = "Độ sâu:"
lblDepth.TextColor3 = Color3.fromRGB(200,200,220)
lblDepth.Font = Enum.Font.Gotham
lblDepth.TextXAlignment = Enum.TextXAlignment.Left
lblDepth.Parent = main

local depthBtns = {}
for i,d in ipairs({2,3,4}) do
    local b = Instance.new("TextButton")
    b.Size = UDim2.new(0,80,0,32)
    b.Position = UDim2.new(0,12+(i-1)*88,0,156)
    b.Text = tostring(d)
    styleBtn(b, d==CONFIG.Depth and Color3.fromRGB(70,120,220) or Color3.fromRGB(50,55,75))
    b.Parent = main
    depthBtns[d] = b
    b.MouseButton1Click:Connect(function()
        CONFIG.Depth = d
        for k,bb in pairs(depthBtns) do
            styleBtn(bb, k==d and Color3.fromRGB(70,120,220) or Color3.fromRGB(50,55,75))
        end
    end)
end

local txtFen = Instance.new("TextBox")
txtFen.Size = UDim2.new(1,-24,0,28)
txtFen.Position = UDim2.new(0,12,0,196)
txtFen.BackgroundColor3 = Color3.fromRGB(15,16,24)
txtFen.TextColor3 = Color3.fromRGB(180,180,200)
txtFen.PlaceholderText = "Dán FEN thủ công..."
txtFen.Text = ""
txtFen.Font = Enum.Font.Gotham
txtFen.Parent = main

local btnAnalyze = Instance.new("TextButton")
btnAnalyze.Size = UDim2.new(0,130,0,34)
btnAnalyze.Position = UDim2.new(0,12,0,230)
btnAnalyze.Text = "Phân tích FEN"
styleBtn(btnAnalyze, Color3.fromRGB(40,140,80))
btnAnalyze.Parent = main

local btnManual = Instance.new("TextButton")
btnManual.Size = UDim2.new(0,110,0,34)
btnManual.Position = UDim2.new(0,152,0,230)
btnManual.Text = "Khoanh tay bàn cờ"
styleBtn(btnManual, Color3.fromRGB(50,100,180))
btnManual.Parent = main

local btnClear = Instance.new("TextButton")
btnClear.Size = UDim2.new(0,110,0,30)
btnClear.Position = UDim2.new(0,152,0,268)
btnClear.Text = "Xoá khung"
styleBtn(btnClear, Color3.fromRGB(80,80,95))
btnClear.Parent = main

local status = Instance.new("TextLabel")
status.Size = UDim2.new(1,-24,0,80)
status.Position = UDim2.new(0,12,0,304)
status.BackgroundTransparency = 1
status.TextColor3 = Color3.fromRGB(220,220,240)
status.Font = Enum.Font.Gotham
status.TextWrapped = true
status.TextXAlignment = Enum.TextXAlignment.Left
status.TextYAlignment = Enum.TextYAlignment.Top
status.Text = "Chưa đọc được bàn"
status.Parent = main

local btnDebug = Instance.new("TextButton")
btnDebug.Size = UDim2.new(1,-24,0,30)
btnDebug.Position = UDim2.new(0,12,0,390)
btnDebug.Text = "Quét FEN & toạ độ (debug)"
styleBtn(btnDebug, Color3.fromRGB(60,65,85))
btnDebug.Parent = main

-- ============================================================
-- ARROW
-- ============================================================
local arrowGui = Instance.new("ScreenGui")
arrowGui.Name = "PhonkArrow"
arrowGui.ResetOnSpawn = false
arrowGui.Parent = CoreGui

local arrow = Instance.new("Frame")
arrow.BackgroundColor3 = CONFIG.ArrowColor
arrow.BorderSizePixel = 0
arrow.Size = UDim2.new(0,0,0,0)
arrow.Visible = false
arrow.Parent = arrowGui

function clearArrow()
    arrow.Visible = false
end

-- ============================================================
-- VẼ MŨI TÊN TỪ VÙNG KHOANH (màn hình)
-- ============================================================
local function drawArrowOnScreen(fr, fc, tr, tc)
    if not BoardFrame then return end
    local pos, size = BoardFrame.AbsolutePosition, BoardFrame.AbsoluteSize
    -- Map vùng CropBox (pixel ảnh) → tỉ lệ trên frame
    local iw, ih = imageSize()
    local box = CropBox or {x=0,y=0,w=iw,h=ih}
    local bx = pos.X + (box.x/iw) * size.X
    local by = pos.Y + (box.y/ih) * size.Y
    local bw = (box.w/iw) * size.X
    local bh = (box.h/ih) * size.Y
    local cw, ch = bw/8, bh/8

    local function center(r,c) return bx + (c+0.5)*cw, by + (r+0.5)*ch end
    local x1,y1 = center(fr,fc)
    local x2,y2 = center(tr,tc)
    local dx, dy = x2-x1, y2-y1
    local len = math.sqrt(dx*dx+dy*dy)
    if len < 1 then return end
    local ang = math.deg(math.atan2(dy,dx))
    arrow.Visible = true
    arrow.Size = UDim2.new(0,len,0,CONFIG.ArrowWidth)
    arrow.Position = UDim2.new(0,x1,0,y1-CONFIG.ArrowWidth/2)
    arrow.Rotation = ang
end

-- ============================================================
-- PHÂN TÍCH
-- ============================================================
local function parseSquare(s)
    local files = "abcdefgh"
    local c = files:find(s:sub(1,1)) - 1
    local r = 8 - tonumber(s:sub(2,2))
    return r,c
end

local function runAnalyze(fenOverride)
    local fen, msg
    if fenOverride and fenOverride ~= "" then
        fen = fenOverride
        msg = "FEN thủ công"
    else
        fen, msg = readBoardFEN()
        if not fen then status.Text = msg; return end
    end
    local whiteTurn = (fen:match("%s([wb])%s") or "w") == "w"
    local move, eval = bestMove(fen, CONFIG.Depth, whiteTurn)
    if not move then status.Text = "Không có nước đi từ FEN này"; return end
    status.Text = string.format("%s\nFEN: %s\nGợi ý: %s  (d=%d, eval=%.0f)", msg or "", fen, move, CONFIG.Depth, eval or 0)
    if CONFIG.Enabled then
        local fr,fc = parseSquare(move:sub(1,2))
        local tr,tc = parseSquare(move:sub(3,4))
        drawArrowOnScreen(fr,fc,tr,tc)
    else
        clearArrow()
    end
end

-- ============================================================
-- KHOANH VÙNG BẰNG CHUỘT/CHẠM
-- ============================================================
local selectGui = Instance.new("ScreenGui")
selectGui.Name = "PhonkCrop"
selectGui.ResetOnSpawn = false
selectGui.Parent = CoreGui

local overlay = Instance.new("Frame")
overlay.Size = UDim2.new(1,0,1,0)
overlay.BackgroundTransparency = 1
overlay.Visible = false
overlay.Active = true
overlay.Parent = selectGui

local selRect = Instance.new("Frame")
selRect.BackgroundTransparency = 0.7
selRect.BackgroundColor3 = Color3.fromRGB(80,180,255)
selRect.BorderColor3 = Color3.fromRGB(120,220,255)
selRect.BorderSizePixel = 2
selRect.Visible = false
selRect.Parent = overlay

local hintLbl = Instance.new("TextLabel")
hintLbl.Size = UDim2.new(0,400,0,30)
hintLbl.Position = UDim2.new(0.5,-200,0,20)
hintLbl.BackgroundTransparency = 1
hintLbl.Text = "Kéo để khoanh vùng bàn cờ (thả để lưu)"
hintLbl.TextColor3 = Color3.new(1,1,1)
hintLbl.Font = Enum.Font.GothamBold
hintLbl.TextScaled = false
hintLbl.TextSize = 16
hintLbl.Parent = overlay

local selecting = false
local startPos, curPos

local function screenToPixel(px, py)
    if not BoardFrame then return 0, 0 end
    local pos, size = BoardFrame.AbsolutePosition, BoardFrame.AbsoluteSize
    local iw, ih = imageSize()
    local nx = (px - pos.X) / size.X
    local ny = (py - pos.Y) / size.Y
    return math.clamp(nx * iw, 0, iw), math.clamp(ny * ih, 0, ih)
end

local function beginSelect()
    if not BoardFrame then
        status.Text = "Chưa tìm thấy BoardImage — bấm debug"
        return
    end
    overlay.Visible = true
    selecting = true
    startPos, curPos = nil, nil
    selRect.Visible = false
end

overlay.InputBegan:Connect(function(input)
    if input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch then
        selecting = true
        startPos = input.Position
        curPos = startPos
        selRect.Position = UDim2.new(0, startPos.X, 0, startPos.Y)
        selRect.Size = UDim2.new(0, 0, 0, 0)
        selRect.Visible = true
    end
end)
UIS.InputChanged:Connect(function(input)
    if selecting and startPos and (input.UserInputType == Enum.UserInputType.MouseMovement or input.UserInputType == Enum.UserInputType.Touch) then
        curPos = input.Position
        local x = math.min(startPos.X, curPos.X)
        local y = math.min(startPos.Y, curPos.Y)
        local w = math.abs(curPos.X - startPos.X)
        local h = math.abs(curPos.Y - startPos.Y)
        selRect.Position = UDim2.new(0,x,0,y)
        selRect.Size = UDim2.new(0,w,0,h)
    end
end)
UIS.InputEnded:Connect(function(input)
    if selecting and startPos and (input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch) then
        local x1 = math.min(startPos.X, curPos.X)
        local y1 = math.min(startPos.Y, curPos.Y)
        local x2 = math.max(startPos.X, curPos.X)
        local y2 = math.max(startPos.Y, curPos.Y)
        if (x2 - x1) > 20 and (y2 - y1) > 20 then
            local px1, py1 = screenToPixel(x1, y1)
            local px2, py2 = screenToPixel(x2, y2)
            CropBox = {
                x = math.floor(math.min(px1,px2)),
                y = math.floor(math.min(py1,py2)),
                w = math.floor(math.abs(px2-px1)),
                h = math.floor(math.abs(py2-py1)),
            }
            status.Text = string.format("Đã khoanh: x=%d y=%d w=%d h=%d", CropBox.x, CropBox.y, CropBox.w, CropBox.h)
        end
        selecting = false
        overlay.Visible = false
        selRect.Visible = false
        task.spawn(function() runAnalyze(nil) end)
    end
end)

-- ============================================================
-- GẮN NÚT
-- ============================================================
btnAnalyze.MouseButton1Click:Connect(function()
    if txtFen.Text ~= "" then
        runAnalyze(txtFen.Text)
    else
        runAnalyze(nil)
    end
end)

btnManual.MouseButton1Click:Connect(function()
    beginSelect()
end)

btnClear.MouseButton1Click:Connect(function()
    CropBox = nil
    status.Text = "Đã xoá khung — sẽ đọc toàn ảnh"
    task.spawn(function() runAnalyze(nil) end)
end)

btnDebug.MouseButton1Click:Connect(function()
    if findBoard() then
        local iw, ih = imageSize()
        status.Text = string.format("Board: %s\nImage: %dx%d\nFrame: %s", 
            BoardImage:GetFullName(), iw, ih, BoardFrame and BoardFrame:GetFullName() or "nil")
    else
        status.Text = "Không tìm thấy BoardImage"
    end
end)

-- ============================================================
-- AUTO LOOP
-- ============================================================
task.spawn(function()
    while true do
        task.wait(CONFIG.ReloadEvery)
        if CONFIG.Enabled and CONFIG.AutoReload and not selecting then
            if not BoardImage then findBoard() end
            if BoardImage then
                pcall(function() runAnalyze(nil) end)
            end
        end
    end
end)

-- Khởi động
if findBoard() then
    status.Text = "Đã tìm thấy BoardImage, đang đọc..."
    task.wait(0.4)
    runAnalyze(nil)
else
    status.Text = "Không tìm thấy BoardImage — bấm debug"
end
