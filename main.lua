--[[
    ngphu hub - Chess Hint v7 (Fix Lỗi FEN)
    - Sửa triệt để lỗi "Lỗi FEN: FEN phải 8 hàng" (chặn hoàn toàn chuỗi rác khi quét)
    - Thêm bộ lọc/chuẩn hóa extractFEN() + validate nghiêm ngặt (vua, số cột, tốt hàng 1/8)
    - Đọc bàn cờ đa tầng:
        1) Game FEN thật (StringValue / Attribute / Text tên chứa "fen"), cache đúng Instance
        2) Đọc bàn cờ 2D GUI trực tiếp trong PlayerGui (chạy tốt trên mobile/Delta, không cần getpixelcolor)
        3) OCR pixel (chỉ chạy khi executor hỗ trợ getpixelcolor/getPixelColor)
    - Sửa lỗi "Phân tích FEN" bị treo "Đang tính..." khi Gợi ý đang TẮT
    - Sửa lỗi giữ lại stats cũ / lưu nhầm FEN lỗi vào cache lastFenProcessed
    - Sửa lỗi kéo khung menu bị nhảy về góc trái trên
]]

local okRun, errRun = pcall(function()

-- ============================================================
-- PHẦN 1: ENGINE CỜ VUA
-- ============================================================
local ChessHintEngine = (function()
    local E = {}
    local PIECE_P, PIECE_N, PIECE_B, PIECE_R, PIECE_Q, PIECE_K = 1, 2, 3, 4, 5, 6
    local INF, MATE_SCORE = 1000000, 900000
    local FILES = {"a","b","c","d","e","f","g","h"}
    local PROMO_CHARS = {[PIECE_Q]="q",[PIECE_R]="r",[PIECE_B]="b",[PIECE_N]="n"}
    local CHAR_TO_PIECE = {
        P=1,N=2,B=3,R=4,Q=5,K=6,
        p=-1,n=-2,b=-3,r=-4,q=-5,k=-6,
    }
    local MATERIAL = {[1]=100,[2]=320,[3]=330,[4]=500,[5]=900,[6]=20000}
    local CASTLE_WK,CASTLE_WQ,CASTLE_BK,CASTLE_BQ = 1,2,4,8
    local START_PLACEMENT = "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR"

    local PST = {
        [1]={0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,10,10,20,30,30,20,10,10,
             5,5,10,25,25,10,5,5,0,0,0,20,20,0,0,0,5,-5,-10,0,0,-10,-5,5,
             5,10,10,-20,-20,10,10,5,0,0,0,0,0,0,0,0},
        [2]={-50,-40,-30,-30,-30,-30,-40,-50,-40,-20,0,0,0,0,-20,-40,
             -30,0,10,15,15,10,0,-30,-30,5,15,20,20,15,5,-30,
             -30,0,15,20,20,15,0,-30,-30,5,10,15,15,10,5,-30,
             -40,-20,0,5,5,0,-20,-40,-50,-40,-30,-30,-30,-30,-40,-50},
        [3]={-20,-10,-10,-10,-10,-10,-10,-20,-10,0,0,0,0,0,0,-10,
             -10,0,5,10,10,5,0,-10,-10,5,5,10,10,5,5,-10,
             -10,0,10,10,10,10,0,-10,-10,10,10,10,10,10,10,-10,
             -10,5,0,0,0,0,5,-10,-20,-10,-10,-10,-10,-10,-10,-20},
        [4]={0,0,0,0,0,0,0,0,5,10,10,10,10,10,10,5,
             -5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,
             -5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,
             -5,0,0,0,0,0,0,-5,0,0,0,5,5,0,0,0},
        [5]={-20,-10,-10,-5,-5,-10,-10,-20,-10,0,0,0,0,0,0,-10,
             -10,0,5,5,5,5,0,-10,-5,0,5,5,5,5,0,-5,
             0,0,5,5,5,5,0,-5,-10,5,5,5,5,5,0,-10,
             -10,0,5,0,0,0,0,-10,-20,-10,-10,-5,-5,-10,-10,-20},
        [6]={-30,-40,-40,-50,-50,-40,-40,-30,-30,-40,-40,-50,-50,-40,-40,-30,
             -30,-40,-40,-50,-50,-40,-40,-30,-30,-40,-40,-50,-50,-40,-40,-30,
             -20,-30,-30,-40,-40,-30,-30,-20,-10,-20,-20,-20,-20,-20,-20,-10,
             20,20,0,0,0,0,20,20,20,30,10,0,0,10,30,20},
    }
    local KNIGHT_OFFSETS = {{1,2},{2,1},{2,-1},{1,-2},{-1,-2},{-2,-1},{-2,1},{-1,2}}
    local KING_OFFSETS = {{-1,-1},{0,-1},{1,-1},{-1,0},{1,0},{-1,1},{0,1},{1,1}}
    local BISHOP_DIRS = {{1,1},{1,-1},{-1,1},{-1,-1}}
    local ROOK_DIRS = {{1,0},{-1,0},{0,1},{0,-1}}

    local function hasFlag(m,f) return (math.floor(m/f)%2)==1 end
    local function clearFlag(m,f) if hasFlag(m,f) then return m-f end return m end
    local function toSq(f,r) return (r-1)*8+f end
    local function sqFile(s) return ((s-1)%8)+1 end
    local function sqRank(s) return math.floor((s-1)/8)+1 end
    local function sqName(s) return FILES[sqFile(s)]..tostring(sqRank(s)) end
    local function parseSqName(str)
        if type(str)~="string" or #str~=2 then return nil end
        local f = string.byte(str,1)-string.byte("a")+1
        local r = tonumber(string.sub(str,2,2))
        if f<1 or f>8 or not r or r<1 or r>8 or math.floor(r)~=r then return nil end
        return toSq(f,r)
    end
    local function pieceColor(p) if p>0 then return 1 elseif p<0 then return -1 end return 0 end
    local function absPiece(p) if p<0 then return -p end return p end
    local function pstBonus(ap,sq,color)
        local f,r = sqFile(sq),sqRank(sq)
        local row = (color==1) and (9-r) or r
        return PST[ap][(row-1)*8+f]
    end

    function E.isStartFEN(fen)
        if type(fen) ~= "string" then return false end
        local placement = fen:match("^%s*(%S+)")
        return placement == START_PLACEMENT
    end

    function E.parseFEN(fen, strict)
        if type(fen)~="string" then return nil,"FEN không hợp lệ" end
        local trimmed = fen:match("^%s*(.-)%s*$")
        if trimmed=="" then return nil,"FEN rỗng" end
        local parts = {}
        for tok in trimmed:gmatch("%S+") do parts[#parts+1]=tok end
        if #parts<2 then return nil,"FEN thiếu lượt đi (w/b)" end
        local board = {}
        for i=1,64 do board[i]=0 end
        local ranks = {}
        for r in (parts[1].."/"):gmatch("([^/]*)/") do ranks[#ranks+1]=r end
        if #ranks~=8 then return nil,"FEN phải 8 hàng (nhận "..#ranks..")" end
        local wk,bk = 0,0
        local totalPieces = 0
        for i=1,8 do
            local rs = ranks[i]; local rank = 9-i; local file = 1
            for j=1,#rs do
                local ch = rs:sub(j,j)
                local d = tonumber(ch)
                if d then
                    if d<1 or d>8 then return nil,"Số ô trống sai" end
                    file = file+d
                else
                    local p = CHAR_TO_PIECE[ch]
                    if not p then return nil,"Ký tự quân sai: "..ch end
                    if file>8 then return nil,"Hàng "..rank.." vượt 8 cột" end
                    if strict and (rank==1 or rank==8) and (p==PIECE_P or p==-PIECE_P) then
                        return nil,"Tốt không thể ở hàng "..rank
                    end
                    local sq = toSq(file,rank)
                    board[sq]=p
                    totalPieces = totalPieces + 1
                    if p==PIECE_K then
                        if wk~=0 then return nil,"Nhiều vua Trắng" end
                        wk=sq
                    elseif p==-PIECE_K then
                        if bk~=0 then return nil,"Nhiều vua Đen" end
                        bk=sq
                    end
                    file=file+1
                end
            end
            if file~=9 then return nil,"Hàng "..rank.." thiếu cột" end
        end
        if wk==0 or bk==0 then return nil,"Thiếu vua" end
        if strict and (totalPieces<2 or totalPieces>32) then
            return nil,"Số quân không hợp lệ ("..totalPieces..")"
        end
        local ts = parts[2]:lower(); local turn
        if ts=="w" then turn=1 elseif ts=="b" then turn=-1 else return nil,"Lượt đi sai" end
        local castling = 0
        local cs = parts[3] or "-"
        if cs~="-" then
            for j=1,#cs do
                local ch=cs:sub(j,j)
                if ch=="K" then castling=hasFlag(castling,CASTLE_WK) and castling or (castling+CASTLE_WK)
                elseif ch=="Q" then castling=hasFlag(castling,CASTLE_WQ) and castling or (castling+CASTLE_WQ)
                elseif ch=="k" then castling=hasFlag(castling,CASTLE_BK) and castling or (castling+CASTLE_BK)
                elseif ch=="q" then castling=hasFlag(castling,CASTLE_BQ) and castling or (castling+CASTLE_BQ)
                end
            end
        end
        local ep = 0
        local eps = parts[4] or "-"
        if eps~="-" then
            local parsed = parseSqName(eps)
            if parsed then
                local er = sqRank(parsed)
                if er==3 or er==6 then ep = parsed end
            end
        end
        return {
            board=board, turn=turn, castling=castling, ep=ep,
            halfmove=tonumber(parts[5]) or 0,
            fullmove=tonumber(parts[6]) or 1,
            kingSq={[1]=wk,[-1]=bk},
        }, nil
    end

    -- Trích xuất & xác thực FEN hợp lệ từ bất kỳ chuỗi nào (kể cả JSON, attribute, text có dấu ngoặc...)
    -- Trả về chuỗi FEN đã chuẩn hóa hoặc (nil, lý do lỗi)
    function E.extractFEN(raw, allowPlacementOnly)
        if type(raw) ~= "string" then return nil, "FEN không hợp lệ" end
        if #raw == 0 then return nil, "FEN rỗng" end
        if #raw > 4096 then return nil, "Chuỗi quá dài" end

        local s = raw:gsub("\\/", "/")
        local trimmed = s:match("^%s*(.-)%s*$")
        if trimmed == "" then return nil, "FEN rỗng" end

        -- Chế độ thủ công: nếu bản thân chuỗi đã là FEN hợp lệ thì chuẩn hóa luôn
        if allowPlacementOnly then
            local st = E.parseFEN(trimmed, false)
            if st then
                local parts = {}
                for tok in trimmed:gmatch("%S+") do parts[#parts+1] = tok end
                parts[2] = parts[2]:lower()
                return table.concat(parts, " "), nil
            end
        end

        local rankPat = "[rnbqkpRNBQKP1-8]+"
        local boardPat = "(" .. table.concat({
            rankPat, rankPat, rankPat, rankPat,
            rankPat, rankPat, rankPat, rankPat,
        }, "/") .. ")"

        local pos = 1
        while true do
            local startIdx, endIdx, placement = s:find(boardPat, pos)
            if not startIdx then break end
            pos = endIdx + 1

            -- Chặn chuỗi rác kiểu path/URL dài hơn 8 đoạn (vd a/b/c/d/e/f/g/h/i)
            local prevCh = (startIdx > 1) and s:sub(startIdx - 1, startIdx - 1) or ""
            local nextCh = (endIdx < #s) and s:sub(endIdx + 1, endIdx + 1) or ""
            local prevOk = (prevCh == "") or (not prevCh:match("[%w/]"))
            local nextOk = (nextCh == "") or (not nextCh:match("[%w/]"))

            if prevOk and nextOk then
                local tail = s:sub(endIdx + 1)
                local leadWs = tail:match("^%s+")
                local turn, castling, ep, halfmove, fullmove = nil, "-", "-", "0", "1"
                if leadWs then
                    local rest = tail:sub(#leadWs + 1)
                    local head = rest:match("^([^\"',;}%]]*)") or ""
                    local tokens = {}
                    for tok in head:gmatch("%S+") do
                        tokens[#tokens+1] = tok
                        if #tokens >= 5 then break end
                    end
                    if tokens[1] and (tokens[1]=="w" or tokens[1]=="b" or tokens[1]=="W" or tokens[1]=="B") then
                        turn = tokens[1]:lower()
                        if tokens[2] and (tokens[2]=="-" or tokens[2]:match("^[KQkq]+$")) then
                            castling = tokens[2]
                            if tokens[3] and (tokens[3]=="-" or tokens[3]:match("^[a-h][36]$")) then
                                ep = tokens[3]
                                if tokens[4] and tokens[4]:match("^%d+$") then
                                    halfmove = tokens[4]
                                    if tokens[5] and tokens[5]:match("^%d+$") then
                                        fullmove = tokens[5]
                                    end
                                end
                            end
                        end
                    end
                end

                if turn then
                    local candidate = table.concat({placement, turn, castling, ep, halfmove, fullmove}, " ")
                    local st = E.parseFEN(candidate, true)
                    if st then return candidate, nil end
                elseif allowPlacementOnly and trimmed == placement then
                    local candidate = placement .. " w - - 0 1"
                    local st = E.parseFEN(candidate, true)
                    if st then return candidate, nil end
                end
            end
        end

        if allowPlacementOnly then
            local _, err = E.parseFEN(trimmed, false)
            return nil, err or "Không tìm thấy FEN hợp lệ"
        end
        return nil, "Không tìm thấy FEN hợp lệ"
    end

    function E.boardToFEN(board, turn, castling, ep)
        local ranks = {}
        for rank=8,1,-1 do
            local row = {}
            local empty = 0
            for file=1,8 do
                local sq = toSq(file, rank)
                local p = board[sq]
                if p==0 then
                    empty = empty + 1
                else
                    if empty>0 then row[#row+1]=tostring(empty) empty=0 end
                    local ap = absPiece(p)
                    local base = ({[1]="P",[2]="N",[3]="B",[4]="R",[5]="Q",[6]="K"})[ap]
                    row[#row+1] = (p>0) and base or string.lower(base)
                end
            end
            if empty>0 then row[#row+1]=tostring(empty) end
            ranks[#ranks+1]=table.concat(row)
        end
        local turnStr = (turn==1) and "w" or "b"
        local cStr = "-"
        if castling and castling~=0 then
            cStr = ""
            if hasFlag(castling,CASTLE_WK) then cStr=cStr.."K" end
            if hasFlag(castling,CASTLE_WQ) then cStr=cStr.."Q" end
            if hasFlag(castling,CASTLE_BK) then cStr=cStr.."k" end
            if hasFlag(castling,CASTLE_BQ) then cStr=cStr.."q" end
            if cStr=="" then cStr="-" end
        end
        local epStr = "-"
        if ep and ep~=0 then epStr = sqName(ep) end
        return table.concat(ranks,"/").." "..turnStr.." "..cStr.." "..epStr.." 0 1"
    end

    local function isSquareAttacked(state,sq,byColor)
        local board = state.board
        local f,r = sqFile(sq),sqRank(sq)
        local pr = r - byColor
        if pr>=1 and pr<=8 then
            local pp = byColor*PIECE_P
            if f>1 and board[toSq(f-1,pr)]==pp then return true end
            if f<8 and board[toSq(f+1,pr)]==pp then return true end
        end
        local kp = byColor*PIECE_N
        for i=1,8 do
            local o=KNIGHT_OFFSETS[i]; local nf,nr=f+o[1],r+o[2]
            if nf>=1 and nf<=8 and nr>=1 and nr<=8 then
                if board[toSq(nf,nr)]==kp then return true end
            end
        end
        local kg = byColor*PIECE_K
        for i=1,8 do
            local o=KING_OFFSETS[i]; local nf,nr=f+o[1],r+o[2]
            if nf>=1 and nf<=8 and nr>=1 and nr<=8 then
                if board[toSq(nf,nr)]==kg then return true end
            end
        end
        local bp,qp = byColor*PIECE_B, byColor*PIECE_Q
        for i=1,4 do
            local d=BISHOP_DIRS[i]; local nf,nr=f+d[1],r+d[2]
            while nf>=1 and nf<=8 and nr>=1 and nr<=8 do
                local p=board[toSq(nf,nr)]
                if p~=0 then
                    if p==bp or p==qp then return true end
                    break
                end
                nf,nr = nf+d[1], nr+d[2]
            end
        end
        local rp = byColor*PIECE_R
        for i=1,4 do
            local d=ROOK_DIRS[i]; local nf,nr=f+d[1],r+d[2]
            while nf>=1 and nf<=8 and nr>=1 and nr<=8 do
                local p=board[toSq(nf,nr)]
                if p~=0 then
                    if p==rp or p==qp then return true end
                    break
                end
                nf,nr = nf+d[1], nr+d[2]
            end
        end
        return false
    end

    local function makeMove(state,mv)
        local board = state.board
        local from,to = mv.from,mv.to
        local piece = board[from]
        local captured = board[to]
        local color = state.turn
        local undo = {
            captured=captured, castling=state.castling, ep=state.ep,
            halfmove=state.halfmove, fullmove=state.fullmove,
            epCapturedSq=0, epCapturedPiece=0,
            castleRookFrom=0, castleRookTo=0, movedPiece=piece,
        }
        state.ep = 0
        if absPiece(piece)==PIECE_P or captured~=0 then state.halfmove=0
        else state.halfmove=state.halfmove+1 end
        board[from]=0
        board[to] = mv.promo and (color*mv.promo) or piece
        if mv.isEP then
            local cs = to - color*8
            undo.epCapturedSq = cs
            undo.epCapturedPiece = board[cs]
            board[cs] = 0
        end
        if mv.isDoublePush then state.ep = from + color*8 end
        if mv.isCastle then
            local rf,rt
            if to==7 then rf,rt=8,6 elseif to==3 then rf,rt=1,4
            elseif to==63 then rf,rt=64,62 elseif to==59 then rf,rt=57,60 end
            board[rt] = board[rf]; board[rf]=0
            undo.castleRookFrom=rf; undo.castleRookTo=rt
        end
        if absPiece(piece)==PIECE_K then
            state.kingSq[color]=to
            if color==1 then
                state.castling = clearFlag(clearFlag(state.castling,CASTLE_WK),CASTLE_WQ)
            else
                state.castling = clearFlag(clearFlag(state.castling,CASTLE_BK),CASTLE_BQ)
            end
        end
        if from==1 or to==1 then state.castling=clearFlag(state.castling,CASTLE_WQ) end
        if from==8 or to==8 then state.castling=clearFlag(state.castling,CASTLE_WK) end
        if from==57 or to==57 then state.castling=clearFlag(state.castling,CASTLE_BQ) end
        if from==64 or to==64 then state.castling=clearFlag(state.castling,CASTLE_BK) end
        if color==-1 then state.fullmove=state.fullmove+1 end
        state.turn = -color
        return undo
    end

    local function unmakeMove(state,mv,undo)
        local board = state.board
        local color = -state.turn
        state.turn = color
        state.castling = undo.castling
        state.ep = undo.ep
        state.halfmove = undo.halfmove
        state.fullmove = undo.fullmove
        board[mv.from] = undo.movedPiece
        board[mv.to] = undo.captured
        if undo.epCapturedSq~=0 then board[undo.epCapturedSq]=undo.epCapturedPiece end
        if undo.castleRookFrom~=0 then
            board[undo.castleRookFrom]=board[undo.castleRookTo]
            board[undo.castleRookTo]=0
        end
        if absPiece(undo.movedPiece)==PIECE_K then state.kingSq[color]=mv.from end
    end

    local function addMoveIfLegal(state,list,mv)
        local us = state.turn
        local undo = makeMove(state,mv)
        if not isSquareAttacked(state, state.kingSq[us], -us) then list[#list+1]=mv end
        unmakeMove(state,mv,undo)
    end

    local function generateLegalMoves(state,capturesOnly)
        local board = state.board; local us = state.turn
        local moves = {}
        local promoSet = capturesOnly and {PIECE_Q} or {PIECE_Q,PIECE_R,PIECE_B,PIECE_N}
        for sq=1,64 do
            local p = board[sq]
            if pieceColor(p)==us then
                local ap = absPiece(p)
                local f,r = sqFile(sq),sqRank(sq)
                if ap==PIECE_P then
                    local nr = r + us
                    local promoRank = (us==1) and 8 or 1
                    local startRank = (us==1) and 2 or 7
                    if nr>=1 and nr<=8 then
                        local fwd = toSq(f,nr)
                        if board[fwd]==0 then
                            if nr==promoRank then
                                for i=1,#promoSet do
                                    addMoveIfLegal(state,moves,{from=sq,to=fwd,promo=promoSet[i],cap=0})
                                end
                            elseif not capturesOnly then
                                addMoveIfLegal(state,moves,{from=sq,to=fwd,cap=0})
                                if r==startRank then
                                    local fwd2 = toSq(f, r + us*2)
                                    if board[fwd2]==0 then
                                        addMoveIfLegal(state,moves,{from=sq,to=fwd2,isDoublePush=true,cap=0})
                                    end
                                end
                            end
                        end
                        for df=-1,1,2 do
                            local nf = f+df
                            if nf>=1 and nf<=8 then
                                local capSq = toSq(nf,nr)
                                local target = board[capSq]
                                if pieceColor(target)==-us then
                                    local cv = absPiece(target)
                                    if nr==promoRank then
                                        for i=1,#promoSet do
                                            addMoveIfLegal(state,moves,{from=sq,to=capSq,promo=promoSet[i],cap=cv})
                                        end
                                    else
                                        addMoveIfLegal(state,moves,{from=sq,to=capSq,cap=cv})
                                    end
                                elseif state.ep~=0 and capSq==state.ep then
                                    addMoveIfLegal(state,moves,{from=sq,to=capSq,isEP=true,cap=PIECE_P})
                                end
                            end
                        end
                    end
                elseif ap==PIECE_N then
                    for i=1,8 do
                        local o=KNIGHT_OFFSETS[i]; local nf,nr=f+o[1],r+o[2]
                        if nf>=1 and nf<=8 and nr>=1 and nr<=8 then
                            local to=toSq(nf,nr); local target=board[to]; local tc=pieceColor(target)
                            if tc~=us and (tc==-us or not capturesOnly) then
                                addMoveIfLegal(state,moves,{from=sq,to=to,cap=absPiece(target)})
                            end
                        end
                    end
                elseif ap==PIECE_B or ap==PIECE_R or ap==PIECE_Q then
                    local dirs = (ap==PIECE_B) and BISHOP_DIRS or ((ap==PIECE_R) and ROOK_DIRS or KING_OFFSETS)
                    for i=1,#dirs do
                        local d=dirs[i]; local nf,nr=f+d[1],r+d[2]
                        while nf>=1 and nf<=8 and nr>=1 and nr<=8 do
                            local to=toSq(nf,nr); local target=board[to]
                            if target==0 then
                                if not capturesOnly then
                                    addMoveIfLegal(state,moves,{from=sq,to=to,cap=0})
                                end
                            else
                                if pieceColor(target)==-us then
                                    addMoveIfLegal(state,moves,{from=sq,to=to,cap=absPiece(target)})
                                end
                                break
                            end
                            nf,nr = nf+d[1], nr+d[2]
                        end
                    end
                elseif ap==PIECE_K then
                    for i=1,8 do
                        local o=KING_OFFSETS[i]; local nf,nr=f+o[1],r+o[2]
                        if nf>=1 and nf<=8 and nr>=1 and nr<=8 then
                            local to=toSq(nf,nr); local target=board[to]; local tc=pieceColor(target)
                            if tc~=us and (tc==-us or not capturesOnly) then
                                addMoveIfLegal(state,moves,{from=sq,to=to,cap=absPiece(target)})
                            end
                        end
                    end
                    if not capturesOnly and not isSquareAttacked(state,sq,-us) then
                        if us==1 and sq==5 then
                            if hasFlag(state.castling,CASTLE_WK) and board[8]==PIECE_R and board[6]==0 and board[7]==0
                                and not isSquareAttacked(state,6,-1) and not isSquareAttacked(state,7,-1) then
                                moves[#moves+1]={from=5,to=7,isCastle=true,cap=0}
                            end
                            if hasFlag(state.castling,CASTLE_WQ) and board[1]==PIECE_R and board[4]==0 and board[3]==0 and board[2]==0
                                and not isSquareAttacked(state,4,-1) and not isSquareAttacked(state,3,-1) then
                                moves[#moves+1]={from=5,to=3,isCastle=true,cap=0}
                            end
                        elseif us==-1 and sq==61 then
                            if hasFlag(state.castling,CASTLE_BK) and board[64]==-PIECE_R and board[62]==0 and board[63]==0
                                and not isSquareAttacked(state,62,1) and not isSquareAttacked(state,63,1) then
                                moves[#moves+1]={from=61,to=63,isCastle=true,cap=0}
                            end
                            if hasFlag(state.castling,CASTLE_BQ) and board[57]==-PIECE_R and board[60]==0 and board[59]==0 and board[58]==0
                                and not isSquareAttacked(state,60,1) and not isSquareAttacked(state,59,1) then
                                moves[#moves+1]={from=61,to=59,isCastle=true,cap=0}
                            end
                        end
                    end
                end
            end
        end
        return moves
    end

    local function evaluate(state)
        local board = state.board; local score = 0
        for sq=1,64 do
            local p=board[sq]
            if p~=0 then
                local c=pieceColor(p); local ap=absPiece(p)
                score = score + c*(MATERIAL[ap]+pstBonus(ap,sq,c))
            end
        end
        return score*state.turn
    end

    local function moveKey(mv) return mv.from*1000+mv.to*10+(mv.promo or 0) end
    local function sortMoves(state,moves,pvKey)
        for i=1,#moves do
            local mv=moves[i]
            if pvKey and moveKey(mv)==pvKey then mv._ord=1000000
            else
                local s=0
                if mv.cap and mv.cap>0 then
                    s=s+10000+MATERIAL[mv.cap]*10-MATERIAL[absPiece(state.board[mv.from])]
                end
                if mv.promo then s=s+9000+MATERIAL[mv.promo] end
                if mv.isCastle then s=s+60 end
                mv._ord=s
            end
        end
        table.sort(moves,function(a,b) return a._ord>b._ord end)
    end

    function E.findBestMove(state,opts)
        opts = opts or {}
        local maxDepth = math.max(1,math.min(4,opts.maxDepth or 3))
        local timeBudget = opts.timeBudget or 0.45
        local yieldFn = opts.yieldFn
        local yieldEvery = opts.yieldEvery or 1200
        local isCancelled = opts.isCancelled
        local clockFn = opts.clockFn or os.clock
        local startTime = clockFn()
        local nodes,stopped,cancelled = 0,false,false
        local turnAtRoot = state.turn
        local function checkStop()
            nodes=nodes+1
            if nodes%256==0 then
                if isCancelled and isCancelled() then stopped,cancelled=true,true return true end
                if (clockFn()-startTime)>=timeBudget then stopped=true return true end
            end
            if yieldFn and (nodes%yieldEvery==0) then
                yieldFn()
                if isCancelled and isCancelled() then stopped,cancelled=true,true return true end
            end
            return stopped
        end
        local function quiescence(alpha,beta,qDepth)
            if checkStop() then return 0 end
            local standPat = evaluate(state)
            if standPat>=beta then return beta end
            if standPat>alpha then alpha=standPat end
            if qDepth<=0 then return alpha end
            local captures = generateLegalMoves(state,true)
            sortMoves(state,captures,nil)
            for i=1,#captures do
                local mv=captures[i]
                local gain=(mv.cap and MATERIAL[mv.cap] or 0)+(mv.promo and MATERIAL[mv.promo] or 0)+180
                if standPat+gain>=alpha then
                    local undo=makeMove(state,mv)
                    local score=-quiescence(-beta,-alpha,qDepth-1)
                    unmakeMove(state,mv,undo)
                    if stopped then return 0 end
                    if score>=beta then return beta end
                    if score>alpha then alpha=score end
                end
            end
            return alpha
        end
        local function negamax(depth,alpha,beta,ply)
            if checkStop() then return 0 end
            if depth==0 then return quiescence(alpha,beta,3) end
            local moves=generateLegalMoves(state,false)
            if #moves==0 then
                if isSquareAttacked(state,state.kingSq[state.turn],-state.turn) then
                    return -MATE_SCORE+ply
                end
                return 0
            end
            sortMoves(state,moves,nil)
            local best=-INF
            for i=1,#moves do
                local mv=moves[i]
                local undo=makeMove(state,mv)
                local score=-negamax(depth-1,-beta,-alpha,ply+1)
                unmakeMove(state,mv,undo)
                if stopped then return 0 end
                if score>best then best=score end
                if score>alpha then alpha=score end
                if alpha>=beta then break end
            end
            return best
        end
        local rootMoves=generateLegalMoves(state,false)
        if #rootMoves==0 then
            local inCheck=isSquareAttacked(state,state.kingSq[state.turn],-state.turn)
            return {status=inCheck and "checkmate" or "stalemate",turn=turnAtRoot,nodes=nodes,depth=0,cancelled=false}
        end
        local bestMove,bestScore,completedDepth,pvKey = rootMoves[1],0,0,nil
        for d=1,maxDepth do
            sortMoves(state,rootMoves,pvKey)
            local iterBestMove,iterBestScore = nil,-INF
            local alpha,beta = -INF,INF
            for i=1,#rootMoves do
                local mv=rootMoves[i]
                local undo=makeMove(state,mv)
                local score=-negamax(d-1,-beta,-alpha,1)
                unmakeMove(state,mv,undo)
                if stopped then break end
                if score>iterBestScore then iterBestScore=score iterBestMove=mv end
                if score>alpha then alpha=score end
            end
            if not stopped and iterBestMove then
                bestMove,bestScore,completedDepth = iterBestMove,iterBestScore,d
                pvKey = moveKey(bestMove)
                if math.abs(bestScore)>MATE_SCORE-100 then break end
            else break end
        end
        local mateIn=nil
        if bestScore>MATE_SCORE-100 then mateIn=math.ceil((MATE_SCORE-bestScore)/2)
        elseif bestScore<-MATE_SCORE+100 then mateIn=-math.ceil((MATE_SCORE+bestScore)/2) end
        local promoChar = bestMove.promo and PROMO_CHARS[bestMove.promo] or ""
        local fromStr,toStr = sqName(bestMove.from),sqName(bestMove.to)
        return {
            status=cancelled and "cancelled" or "ok",
            cancelled=cancelled, turn=turnAtRoot,
            from=fromStr, to=toStr,
            promotion=promoChar~="" and promoChar or nil,
            uci=fromStr..toStr..promoChar,
            score=bestScore, mateIn=mateIn,
            depth=completedDepth, nodes=nodes,
            elapsed=clockFn()-startTime,
        }
    end

    return E
end)()

-- ============================================================
-- PHẦN 2: SETUP + UI
-- ============================================================
local Players = game:GetService("Players")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local UserInputService = game:GetService("UserInputService")
local CoreGui = game:GetService("CoreGui")
local localPlayer = Players.LocalPlayer

local GUI_NAME = "NgphuHubChessHintGui_v7"
local PROMO_NAMES_VI = {q="Hậu", r="Xe", b="Tượng", n="Mã"}

for _, parent in ipairs({CoreGui, localPlayer and localPlayer:FindFirstChild("PlayerGui")}) do
    if parent then
        for _, name in ipairs({
            "NgphuHubChessHintGui",
            "NgphuHubChessHintGui_v4",
            "NgphuHubChessHintGui_v5",
            "NgphuHubChessHintGui_v6",
            "NgphuHubChessHintGui_v7",
        }) do
            local old = parent:FindFirstChild(name)
            if old then pcall(function() old:Destroy() end) end
        end
    end
end

local function create(cls,props,parent)
    local inst = Instance.new(cls)
    for k,v in pairs(props) do inst[k]=v end
    if parent then inst.Parent=parent end
    return inst
end

local guiParent = CoreGui
local okCore = pcall(function() local _ = CoreGui:GetChildren() return true end)
if not okCore then guiParent = localPlayer:WaitForChild("PlayerGui") end

local screenGui = create("ScreenGui",{
    Name=GUI_NAME, ResetOnSpawn=false, IgnoreGuiInset=true,
    ZIndexBehavior=Enum.ZIndexBehavior.Sibling,
}, guiParent)

-- ============================================================
-- NÚT TRÒN NỔI (KÉO ĐƯỢC)
-- ============================================================
local openBtn = create("TextButton",{
    Name="NutMoMenu",
    Size=UDim2.new(0,52,0,52),
    Position=UDim2.new(0, 16, 0.35, 0),
    BackgroundColor3=Color3.fromRGB(24,27,36),
    TextColor3=Color3.fromRGB(242,245,252),
    Font=Enum.Font.GothamBold, TextSize=22,
    Text="♟",
    AutoButtonColor=true,
}, screenGui)
create("UICorner",{CornerRadius=UDim.new(1,0)},openBtn)
create("UIStroke",{Color=Color3.fromRGB(82,130,235),Thickness=1.6},openBtn)

-- ============================================================
-- MENU NHỎ GỌN
-- ============================================================
local panel = create("Frame",{
    Name="KhungMenu",
    Size=UDim2.new(0,240,0,356),
    Position=UDim2.new(0.5,-120,0.5,-178),
    BackgroundColor3=Color3.fromRGB(20,22,30),
    Visible=false, Active=true,
}, screenGui)
create("UICorner",{CornerRadius=UDim.new(0,12)},panel)
create("UIStroke",{Color=Color3.fromRGB(72,82,110),Thickness=1.2},panel)

local header = create("Frame",{
    Name="ThanhTieuDe", Size=UDim2.new(1,0,0,34),
    BackgroundColor3=Color3.fromRGB(29,33,45),
    BorderSizePixel=0, Active=true,
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,12)},header)
create("Frame",{
    Size=UDim2.new(1,0,0,10), Position=UDim2.new(0,0,1,-10),
    BackgroundColor3=Color3.fromRGB(29,33,45), BorderSizePixel=0,
}, header)
create("TextLabel",{
    Size=UDim2.new(1,-70,1,0), Position=UDim2.new(0,10,0,0),
    BackgroundTransparency=1, Text="ngphu hub v7",
    TextColor3=Color3.fromRGB(245,247,255),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamBold, TextSize=14,
}, header)

local closeBtn = create("TextButton",{
    Name="NutDong", Size=UDim2.new(0,22,0,22),
    Position=UDim2.new(1,-28,0.5,-11),
    BackgroundColor3=Color3.fromRGB(48,53,70),
    TextColor3=Color3.fromRGB(235,238,246),
    Font=Enum.Font.GothamBold, TextSize=12, Text="−",
}, header)
create("UICorner",{CornerRadius=UDim.new(0,6)},closeBtn)

local toggleHintBtn = create("TextButton",{
    Name="NutBatTatGoiY", Size=UDim2.new(1,-16,0,30),
    Position=UDim2.new(0,8,0,42),
    BackgroundColor3=Color3.fromRGB(64,69,86),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamBold, TextSize=12,
    Text="Gợi ý: TẮT",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,7)},toggleHintBtn)

local autoDetectBtn = create("TextButton",{
    Name="NutTuDong", Size=UDim2.new(1,-16,0,24),
    Position=UDim2.new(0,8,0,76),
    BackgroundColor3=Color3.fromRGB(42,152,94),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamSemibold, TextSize=11,
    Text="Tự động đọc bàn: BẬT",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,6)},autoDetectBtn)

create("TextLabel",{
    Size=UDim2.new(1,-16,0,14), Position=UDim2.new(0,8,0,104),
    BackgroundTransparency=1, Text="Độ sâu:",
    TextColor3=Color3.fromRGB(188,195,215),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamSemibold, TextSize=10,
}, panel)

local depthFrame = create("Frame",{
    Size=UDim2.new(1,-16,0,24), Position=UDim2.new(0,8,0,120),
    BackgroundTransparency=1,
}, panel)
create("UIListLayout",{
    FillDirection=Enum.FillDirection.Horizontal,
    Padding=UDim.new(0,4),
}, depthFrame)

local selectedDepth = 3
local depthButtons = {}
local depthOptions = {
    {depth=2, label="2"},
    {depth=3, label="3"},
    {depth=4, label="4"},
}
local function refreshDepthButtons()
    for d,btn in pairs(depthButtons) do
        if d==selectedDepth then
            btn.BackgroundColor3=Color3.fromRGB(62,128,224)
            btn.TextColor3=Color3.fromRGB(255,255,255)
        else
            btn.BackgroundColor3=Color3.fromRGB(38,42,56)
            btn.TextColor3=Color3.fromRGB(200,206,224)
        end
    end
end

local fenBox = create("TextBox",{
    Name="ONhapFEN", Size=UDim2.new(1,-16,0,26),
    Position=UDim2.new(0,8,0,150),
    BackgroundColor3=Color3.fromRGB(13,15,21),
    TextColor3=Color3.fromRGB(232,236,246),
    PlaceholderText="Dán FEN thủ công...",
    PlaceholderColor3=Color3.fromRGB(122,130,150),
    Text="", ClearTextOnFocus=false,
    Font=Enum.Font.Code, TextSize=10,
    TextTruncate=Enum.TextTruncate.AtEnd,
    TextXAlignment=Enum.TextXAlignment.Left,
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,5)},fenBox)
create("UIPadding",{PaddingLeft=UDim.new(0,6),PaddingRight=UDim.new(0,6)},fenBox)
create("UIStroke",{Color=Color3.fromRGB(58,65,86),Thickness=1},fenBox)

local calibrateBtn = create("TextButton",{
    Name="NutCalibrate", Size=UDim2.new(1,-16,0,26),
    Position=UDim2.new(0,8,0,182),
    BackgroundColor3=Color3.fromRGB(62,128,224),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamBold, TextSize=11,
    Text="Chọn vùng bàn cờ (Calibrate)",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,6)},calibrateBtn)

local analyzeBtn = create("TextButton",{
    Name="NutPhanTich", Size=UDim2.new(1,-16,0,26),
    Position=UDim2.new(0,8,0,212),
    BackgroundColor3=Color3.fromRGB(44,150,98),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamBold, TextSize=11, Text="Phân tích FEN",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,6)},analyzeBtn)

local resultBox = create("Frame",{
    Name="KhungKetQua", Size=UDim2.new(1,-16,0,70),
    Position=UDim2.new(0,8,0,244),
    BackgroundColor3=Color3.fromRGB(29,33,45),
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,7)},resultBox)

local bestMoveLabel = create("TextLabel",{
    Size=UDim2.new(1,-10,0,24), Position=UDim2.new(0,6,0,4),
    BackgroundTransparency=1, Text="Gợi ý: —",
    TextColor3=Color3.fromRGB(140,232,178),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamBold, TextSize=14,
}, resultBox)

local detailLabel = create("TextLabel",{
    Size=UDim2.new(1,-10,0,20), Position=UDim2.new(0,6,0,28),
    BackgroundTransparency=1, Text="Bật gợi ý để bắt đầu",
    TextColor3=Color3.fromRGB(205,212,230),
    TextXAlignment=Enum.TextXAlignment.Left,
    TextWrapped=true,
    Font=Enum.Font.Gotham, TextSize=10,
}, resultBox)

local statsLabel = create("TextLabel",{
    Size=UDim2.new(1,-10,0,16), Position=UDim2.new(0,6,0,50),
    BackgroundTransparency=1, Text="",
    TextColor3=Color3.fromRGB(148,158,182),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.Gotham, TextSize=9,
}, resultBox)

local debugBtn = create("TextButton",{
    Name="NutDebug", Size=UDim2.new(1,-16,0,26),
    Position=UDim2.new(0,8,0,320),
    BackgroundColor3=Color3.fromRGB(42,47,63),
    TextColor3=Color3.fromRGB(208,215,232),
    Font=Enum.Font.GothamSemibold, TextSize=10,
    Text="Quét FEN trong game (debug)",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,6)},debugBtn)

-- ============================================================
-- MENU NHỎ HIỂN THỊ MÃ FEN SAU KHI CHỌN VÙNG (COPY / DÁN PHÂN TÍCH)
-- ============================================================
local fenPopup = create("Frame",{
    Name="KhungMaFEN",
    Size=UDim2.new(0,272,0,152),
    Position=UDim2.new(0,16,0.5,-76),
    BackgroundColor3=Color3.fromRGB(20,22,30),
    Visible=false, Active=true, ZIndex=12,
}, screenGui)
create("UICorner",{CornerRadius=UDim.new(0,10)},fenPopup)
create("UIStroke",{Color=Color3.fromRGB(82,130,235),Thickness=1.4},fenPopup)

local fenPopupHeader = create("Frame",{
    Name="ThanhTieuDeFEN", Size=UDim2.new(1,0,0,28),
    BackgroundColor3=Color3.fromRGB(29,33,45),
    BorderSizePixel=0, Active=true, ZIndex=13,
}, fenPopup)
create("UICorner",{CornerRadius=UDim.new(0,10)},fenPopupHeader)
create("Frame",{
    Size=UDim2.new(1,0,0,8), Position=UDim2.new(0,0,1,-8),
    BackgroundColor3=Color3.fromRGB(29,33,45), BorderSizePixel=0, ZIndex=13,
}, fenPopupHeader)
create("TextLabel",{
    Size=UDim2.new(1,-36,1,0), Position=UDim2.new(0,10,0,0),
    BackgroundTransparency=1, Text="Mã FEN vùng đã chọn",
    TextColor3=Color3.fromRGB(242,245,255),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamBold, TextSize=12, ZIndex=14,
}, fenPopupHeader)

local fenPopupCloseBtn = create("TextButton",{
    Name="NutDongFEN", Size=UDim2.new(0,20,0,20),
    Position=UDim2.new(1,-24,0.5,-10),
    BackgroundColor3=Color3.fromRGB(48,53,70),
    TextColor3=Color3.fromRGB(235,238,246),
    Font=Enum.Font.GothamBold, TextSize=12, Text="×", ZIndex=14,
}, fenPopupHeader)
create("UICorner",{CornerRadius=UDim.new(0,5)},fenPopupCloseBtn)

local fenPopupStatus = create("TextLabel",{
    Name="TrangThaiFEN",
    Size=UDim2.new(1,-16,0,26), Position=UDim2.new(0,8,0,32),
    BackgroundTransparency=1, Text="Đang đọc vùng bàn cờ...",
    TextColor3=Color3.fromRGB(205,212,230),
    TextXAlignment=Enum.TextXAlignment.Left,
    TextWrapped=true,
    Font=Enum.Font.Gotham, TextSize=10, ZIndex=13,
}, fenPopup)

local fenPopupBox = create("TextBox",{
    Name="OMaFEN",
    Size=UDim2.new(1,-16,0,48), Position=UDim2.new(0,8,0,60),
    BackgroundColor3=Color3.fromRGB(13,15,21),
    TextColor3=Color3.fromRGB(170,235,195),
    PlaceholderText="Chưa có mã FEN — bấm Đọc lại hoặc nhập tay...",
    PlaceholderColor3=Color3.fromRGB(122,130,150),
    Text="", ClearTextOnFocus=false, MultiLine=true,
    TextWrapped=true,
    Font=Enum.Font.Code, TextSize=10,
    TextXAlignment=Enum.TextXAlignment.Left,
    ZIndex=13,
}, fenPopup)
create("UICorner",{CornerRadius=UDim.new(0,6)},fenPopupBox)
create("UIPadding",{
    PaddingLeft=UDim.new(0,6), PaddingRight=UDim.new(0,6),
    PaddingTop=UDim.new(0,4), PaddingBottom=UDim.new(0,4),
}, fenPopupBox)
create("UIStroke",{Color=Color3.fromRGB(58,65,86),Thickness=1},fenPopupBox)

local fenPopupBtns = create("Frame",{
    Size=UDim2.new(1,-16,0,28), Position=UDim2.new(0,8,0,116),
    BackgroundTransparency=1, ZIndex=13,
}, fenPopup)
create("UIListLayout",{
    FillDirection=Enum.FillDirection.Horizontal,
    Padding=UDim.new(0,5),
}, fenPopupBtns)

local fenCopyBtn = create("TextButton",{
    Name="NutCopyFEN", Size=UDim2.new(0.34,-3,1,0),
    BackgroundColor3=Color3.fromRGB(62,128,224),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamBold, TextSize=10,
    Text="Copy FEN", ZIndex=14,
}, fenPopupBtns)
create("UICorner",{CornerRadius=UDim.new(0,6)},fenCopyBtn)

local fenPasteAnalyzeBtn = create("TextButton",{
    Name="NutDanPhanTich", Size=UDim2.new(0.42,-3,1,0),
    BackgroundColor3=Color3.fromRGB(44,150,98),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamBold, TextSize=10,
    Text="Dán & Phân tích", ZIndex=14,
}, fenPopupBtns)
create("UICorner",{CornerRadius=UDim.new(0,6)},fenPasteAnalyzeBtn)

local fenRefreshBtn = create("TextButton",{
    Name="NutDocLaiFEN", Size=UDim2.new(0.24,-4,1,0),
    BackgroundColor3=Color3.fromRGB(48,53,70),
    TextColor3=Color3.fromRGB(235,238,246),
    Font=Enum.Font.GothamSemibold, TextSize=10,
    Text="Đọc lại", ZIndex=14,
}, fenPopupBtns)
create("UICorner",{CornerRadius=UDim.new(0,6)},fenRefreshBtn)

-- Khai báo trước để depth buttons có thể gọi lại phân tích
local lastValidFEN = nil
local lastValidSource = nil
local doHintFromFEN

for _,opt in ipairs(depthOptions) do
    local btn = create("TextButton",{
        Size=UDim2.new(1/3,-3,1,0),
        BackgroundColor3=Color3.fromRGB(38,42,56),
        TextColor3=Color3.fromRGB(200,206,224),
        Font=Enum.Font.GothamBold, TextSize=11,
        Text=opt.label,
    }, depthFrame)
    create("UICorner",{CornerRadius=UDim.new(0,5)},btn)
    depthButtons[opt.depth]=btn
    btn.MouseButton1Click:Connect(function()
        selectedDepth = opt.depth
        refreshDepthButtons()
        if lastValidFEN and doHintFromFEN then
            doHintFromFEN(lastValidFEN, lastValidSource, true, true)
        end
    end)
end
refreshDepthButtons()

-- ============================================================
-- PHẦN 3: KÉO DI CHUYỂN (dùng AbsolutePosition, không bị nhảy)
-- ============================================================
local function makeDraggable(frame, dragHandle, onTap)
    local dragging, dragStart, startAbsPos, moved = false, nil, nil, false
    dragHandle.InputBegan:Connect(function(input)
        if input.UserInputType==Enum.UserInputType.MouseButton1 or input.UserInputType==Enum.UserInputType.Touch then
            dragging = true
            moved = false
            dragStart = input.Position
            startAbsPos = frame.AbsolutePosition
        end
    end)
    UserInputService.InputChanged:Connect(function(input)
        if not dragging or not startAbsPos then return end
        if input.UserInputType==Enum.UserInputType.MouseMovement or input.UserInputType==Enum.UserInputType.Touch then
            local d = input.Position - dragStart
            if math.abs(d.X) > 3 or math.abs(d.Y) > 3 then moved = true end
            local cam = workspace.CurrentCamera
            local vp = cam and cam.ViewportSize or Vector2.new(1280, 720)
            local size = frame.AbsoluteSize
            local newX = math.max(0, math.min(vp.X - size.X, startAbsPos.X + d.X))
            local newY = math.max(0, math.min(vp.Y - size.Y, startAbsPos.Y + d.Y))
            frame.Position = UDim2.new(0, newX, 0, newY)
        end
    end)
    UserInputService.InputEnded:Connect(function(input)
        if input.UserInputType==Enum.UserInputType.MouseButton1 or input.UserInputType==Enum.UserInputType.Touch then
            if dragging and not moved and onTap then onTap() end
            dragging = false
        end
    end)
end

makeDraggable(panel, header, nil)
makeDraggable(fenPopup, fenPopupHeader, nil)
makeDraggable(openBtn, openBtn, function()
    panel.Visible = true
    openBtn.Visible = false
end)

fenPopupCloseBtn.MouseButton1Click:Connect(function()
    fenPopup.Visible = false
end)

closeBtn.MouseButton1Click:Connect(function()
    panel.Visible = false
    openBtn.Visible = true
end)

-- ============================================================
-- PHẦN 4: ĐỌC BÀN CỜ ĐA TẦNG (Game FEN -> 2D GUI -> Pixel OCR)
-- ============================================================
local function isOwnGui(inst)
    if not inst then return false end
    local ok, res = pcall(function()
        return inst == screenGui or inst:IsDescendantOf(screenGui)
    end)
    return ok and res
end

local function isInstanceVisible(inst)
    local cur = inst
    while cur do
        if cur:IsA("GuiObject") and not cur.Visible then return false end
        if cur:IsA("ScreenGui") and not cur.Enabled then return false end
        cur = cur.Parent
    end
    return true
end

local function getScanContainers()
    local list = {}
    local pgui = localPlayer and localPlayer:FindFirstChild("PlayerGui")
    if pgui then list[#list+1] = {name="PlayerGui", obj=pgui, bonus=5} end
    if ReplicatedStorage then list[#list+1] = {name="ReplicatedStorage", obj=ReplicatedStorage, bonus=5} end
    if workspace then list[#list+1] = {name="Workspace", obj=workspace, bonus=0} end
    return list
end

local function safeGetAttributes(inst)
    local ok, attrs = pcall(function() return inst:GetAttributes() end)
    if ok and type(attrs) == "table" then return attrs end
    return nil
end

local function scoreFENCandidate(nameOrKey, fen, isValueOrAttr, containerBonus)
    local s = containerBonus or 0
    local n = tostring(nameOrKey or ""):lower()
    if n:find("fen") then s = s + 50 end
    if n:find("board") or n:find("pos") or n:find("state") or n:find("chess") then s = s + 20 end
    if isValueOrAttr then s = s + 5 end
    if not ChessHintEngine.isStartFEN(fen) then s = s + 10 end
    return s
end

-- ---------- TẦNG 1: QUÉT FEN HỢP LỆ TRONG GAME ----------
local GameFEN = {
    cachedInst = nil,
    cachedType = nil, -- "StringValue" | "Attribute" | "Text"
    cachedAttrName = nil,
    lastFullScan = 0,
}

local function readCachedGameFEN()
    local inst = GameFEN.cachedInst
    if not inst then return nil end
    local okParent, parent = pcall(function() return inst.Parent end)
    if not okParent or not parent or isOwnGui(inst) then
        GameFEN.cachedInst = nil
        GameFEN.cachedType = nil
        GameFEN.cachedAttrName = nil
        return nil
    end

    local raw = nil
    if GameFEN.cachedType == "StringValue" then
        local ok, v = pcall(function() return inst.Value end)
        if ok then raw = v end
    elseif GameFEN.cachedType == "Attribute" and GameFEN.cachedAttrName then
        local ok, v = pcall(function() return inst:GetAttribute(GameFEN.cachedAttrName) end)
        if ok then raw = v end
    elseif GameFEN.cachedType == "Text" then
        local ok, v = pcall(function() return inst.Text end)
        if ok then raw = v end
    end

    local cleanFen = raw and ChessHintEngine.extractFEN(raw, false)
    if cleanFen then
        return cleanFen
    end

    -- Cache không còn chứa FEN hợp lệ (vd reset ván) -> xóa cache để quét lại
    GameFEN.cachedInst = nil
    GameFEN.cachedType = nil
    GameFEN.cachedAttrName = nil
    return nil
end

local function findGameFEN(forceScan)
    local cached = readCachedGameFEN()
    if cached then return cached, "Game" end

    local now = os.clock()
    if (not forceScan) and (now - GameFEN.lastFullScan) < 2.5 then
        return nil, nil
    end
    GameFEN.lastFullScan = now

    local bestFen, bestScore, bestInst, bestType, bestAttr = nil, -1, nil, nil, nil

    for _, entry in ipairs(getScanContainers()) do
        local okDesc, descs = pcall(function() return entry.obj:GetDescendants() end)
        if okDesc and type(descs) == "table" then
            for _, d in ipairs(descs) do
                if not isOwnGui(d) then
                    if d:IsA("StringValue") then
                        local okV, v = pcall(function() return d.Value end)
                        if okV and type(v) == "string" and v:find("/", 1, true) then
                            local clean = ChessHintEngine.extractFEN(v, false)
                            if clean then
                                local sc = scoreFENCandidate(d.Name, clean, true, entry.bonus)
                                if sc > bestScore then
                                    bestFen, bestScore, bestInst, bestType, bestAttr = clean, sc, d, "StringValue", nil
                                end
                            end
                        end
                    elseif (d:IsA("TextLabel") or d:IsA("TextBox")) and d.Name:lower():find("fen") then
                        local okT, v = pcall(function() return d.Text end)
                        if okT and type(v) == "string" and v:find("/", 1, true) then
                            local clean = ChessHintEngine.extractFEN(v, false)
                            if clean then
                                local sc = scoreFENCandidate(d.Name, clean, false, entry.bonus)
                                if sc > bestScore then
                                    bestFen, bestScore, bestInst, bestType, bestAttr = clean, sc, d, "Text", nil
                                end
                            end
                        end
                    end

                    local attrs = safeGetAttributes(d)
                    if attrs then
                        for k, v in pairs(attrs) do
                            if type(v) == "string" and v:find("/", 1, true) then
                                local clean = ChessHintEngine.extractFEN(v, false)
                                if clean then
                                    local sc = scoreFENCandidate(k, clean, true, entry.bonus)
                                    if sc > bestScore then
                                        bestFen, bestScore, bestInst, bestType, bestAttr = clean, sc, d, "Attribute", k
                                    end
                                end
                            end
                        end
                    end
                end
            end
        end
    end

    if bestFen and bestInst then
        GameFEN.cachedInst = bestInst
        GameFEN.cachedType = bestType
        GameFEN.cachedAttrName = bestAttr
        return bestFen, "Game"
    end
    return nil, nil
end

-- ---------- TẦNG 2: ĐỌC BÀN CỜ 2D GUI TRỰC TIẾP TRONG PLAYERGUI ----------
local UNICODE_TO_PIECE = {
    ["♙"]=1, ["♘"]=2, ["♗"]=3, ["♖"]=4, ["♕"]=5, ["♔"]=6,
    ["♟"]=-1,["♞"]=-2,["♝"]=-3,["♜"]=-4,["♛"]=-5,["♚"]=-6,
}
local PIECE_WORD_TO_TYPE = {
    pawn=1, knight=2, bishop=3, rook=4, queen=5, king=6,
    tot=1, ma=2, tuong=3, xe=4, hau=5, vua=6,
    p=1, n=2, b=3, r=4, q=5, k=6,
}
local SINGLE_PIECE_CODE = {
    P=1,N=2,B=3,R=4,Q=5,K=6,
    p=-1,n=-2,b=-3,r=-4,q=-5,k=-6,
}

local function parsePieceColorString(str)
    if type(str) ~= "string" then return nil end
    local l = str:lower()
    if l == "w" or l == "white" or l == "light" or l:find("trắng") or l:find("trang") then return 1 end
    if l == "b" or l == "black" or l == "dark" or l:find("đen") or l:find("den") then return -1 end
    return nil
end

local function parsePieceString(str, allowSingleChar)
    if type(str) ~= "string" or str == "" then return nil end
    if UNICODE_TO_PIECE[str] then return UNICODE_TO_PIECE[str] end
    for sym, p in pairs(UNICODE_TO_PIECE) do
        if str:find(sym, 1, true) then return p end
    end
    local trimmed = str:match("^%s*(.-)%s*$")
    if allowSingleChar and #trimmed == 1 and SINGLE_PIECE_CODE[trimmed] then
        return SINGLE_PIECE_CODE[trimmed]
    end
    -- Dạng wP, bK, WP, bk...
    local c1, p1 = trimmed:match("^([wbWB])([pnbrqkPNBRQK])$")
    if c1 and p1 then
        local color = (c1:lower() == "w") and 1 or -1
        local ptype = PIECE_WORD_TO_TYPE[p1:lower()]
        if ptype then return color * ptype end
    end
    -- Dạng Pw, Kb...
    local p2, c2 = trimmed:match("^([pnbrqkPNBRQK])[_%-]?([wbWB])$")
    if p2 and c2 and #trimmed <= 3 then
        local color = (c2:lower() == "w") and 1 or -1
        local ptype = PIECE_WORD_TO_TYPE[p2:lower()]
        if ptype then return color * ptype end
    end
    -- Dạng white_pawn, BlackKnight, w-queen...
    local l = trimmed:lower()
    local color = nil
    if l:match("^white[_%-%s]") or l:match("[_%-%s/]white") or l:match("^light[_%-%s]") or l:match("^w[_%-]") then
        color = 1
    elseif l:match("^black[_%-%s]") or l:match("[_%-%s/]black") or l:match("^dark[_%-%s]") or l:match("^b[_%-]") then
        color = -1
    end
    if color then
        for word, ptype in pairs(PIECE_WORD_TO_TYPE) do
            if #word > 1 and l:find(word, 1, true) then
                return color * ptype
            end
        end
        local shortP = l:match("[_%-%s/]([pnbrqk])$")
        if shortP and PIECE_WORD_TO_TYPE[shortP] then
            return color * PIECE_WORD_TO_TYPE[shortP]
        end
    end
    return nil
end

local function detectPieceOnInstance(inst)
    if not inst then return nil end
    -- 1. Text unicode hoặc ký tự quân duy nhất (bỏ qua nhãn tọa độ cột "b")
    if inst:IsA("TextLabel") or inst:IsA("TextButton") then
        local ok, txt = pcall(function() return inst.Text end)
        if ok and type(txt) == "string" and txt ~= "" then
            local nl = inst.Name:lower()
            local isCoord = nl:find("coord") or nl:find("file") or nl:find("rank") or nl:find("notation") or nl:find("label_b")
            if not isCoord then
                local trimmed = txt:match("^%s*(.-)%s*$")
                local allowSingle = (trimmed ~= "b") or nl:find("piece") or nl:find("bishop") or nl:find("icon")
                local p = parsePieceString(txt, allowSingle)
                if p then return p end
            end
        end
    end
    -- 2. Attributes (Piece + Color/Side...)
    local attrs = safeGetAttributes(inst)
    if attrs then
        local attrType, attrColor = nil, nil
        for k, v in pairs(attrs) do
            local kl = tostring(k):lower()
            if type(v) == "string" then
                if kl == "piece" or kl == "piececode" or kl == "fenchar" then
                    local p = parsePieceString(v, true)
                    if p then return p end
                    attrType = PIECE_WORD_TO_TYPE[v:lower()] or attrType
                elseif kl == "type" or kl == "kind" or kl == "role" or kl == "piecetype" then
                    attrType = PIECE_WORD_TO_TYPE[v:lower()] or attrType
                elseif kl == "color" or kl == "side" or kl == "team" or kl == "piececolor" then
                    attrColor = parsePieceColorString(v) or attrColor
                end
            end
        end
        if attrType and attrColor then return attrColor * attrType end
    end
    -- 3. Tên instance
    local pName = parsePieceString(inst.Name, false)
    if pName then return pName end
    -- 4. Image URL/path (nếu có tên quân dễ đọc)
    if inst:IsA("ImageLabel") or inst:IsA("ImageButton") then
        local ok, img = pcall(function() return inst.Image end)
        if ok and type(img) == "string" and img ~= "" and not img:match("^rbxassetid://%d+$") then
            local pImg = parsePieceString(img, false)
            if pImg then return pImg end
        end
    end
    return nil
end

local function parseSquareCoord(name)
    if type(name) ~= "string" then return nil, nil end
    local l = name:lower()
    local fCh, rCh = l:match("^([a-h])([1-8])$")
    if not fCh then fCh, rCh = l:match("square[_%-]?([a-h])([1-8])$") end
    if not fCh then fCh, rCh = l:match("tile[_%-]?([a-h])([1-8])$") end
    if not fCh then fCh, rCh = l:match("cell[_%-]?([a-h])([1-8])$") end
    if fCh and rCh then
        return string.byte(fCh) - string.byte("a") + 1, tonumber(rCh)
    end
    return nil, nil
end

local function detectGuiTurn()
    local pgui = localPlayer and localPlayer:FindFirstChild("PlayerGui")
    if not pgui then return nil end
    local myColor = nil
    local turnHint = nil
    local okDesc, descs = pcall(function() return pgui:GetDescendants() end)
    if not okDesc or type(descs) ~= "table" then return nil end
    for _, d in ipairs(descs) do
        if not isOwnGui(d) and (d:IsA("TextLabel") or d:IsA("TextButton")) and isInstanceVisible(d) then
            local okT, txt = pcall(function() return d.Text end)
            if okT and type(txt) == "string" and #txt > 0 and #txt <= 80 then
                local l = txt:lower()
                if not myColor then
                    if l:find("trắng") and (l:find("·") or l:find("bạn") or (localPlayer and localPlayer.Name and l:find(localPlayer.Name:lower(), 1, true))) then
                        myColor = 1
                    elseif l:find("đen") and (l:find("·") or l:find("bạn") or (localPlayer and localPlayer.Name and l:find(localPlayer.Name:lower(), 1, true))) then
                        myColor = -1
                    end
                end
                if l:find("lượt đi của bạn") or l:find("your turn") then
                    turnHint = "me"
                elseif l:find("lượt đối thủ") or l:find("opponent's turn") or l:find("opponent turn") then
                    turnHint = "opp"
                elseif l:find("lượt trắng") or l:find("white's turn") or l:find("white to move") then
                    return 1
                elseif l:find("lượt đen") or l:find("black's turn") or l:find("black to move") then
                    return -1
                end
            end
        end
    end
    if turnHint == "me" then return myColor or 1 end
    if turnHint == "opp" then return -(myColor or 1) end
    return myColor
end

local GuiBoard = {
    cachedBoard = nil,
    lastFullScan = 0,
}

local function collectGridSquares(container)
    local okC, children = pcall(function() return container:GetChildren() end)
    if not okC or type(children) ~= "table" then return nil end
    local guiChildren = {}
    for _, ch in ipairs(children) do
        if ch:IsA("GuiObject") and ch.Visible then
            local sz = ch.AbsoluteSize
            if sz.X >= 14 and sz.Y >= 14 and math.abs(sz.X - sz.Y) <= math.max(sz.X, sz.Y) * 0.35 then
                guiChildren[#guiChildren+1] = ch
            end
        end
    end
    if #guiChildren < 64 then return nil end

    -- Ưu tiên 1: tên ô dạng a1..h8
    local namedMap = {}
    local namedCount = 0
    for _, ch in ipairs(guiChildren) do
        local f, r = parseSquareCoord(ch.Name)
        if f and r and not namedMap[(r-1)*8+f] then
            namedMap[(r-1)*8+f] = ch
            namedCount = namedCount + 1
        end
    end
    if namedCount == 64 then
        return namedMap
    end

    -- Ưu tiên 2: đúng 64 ô hình vuông xếp theo lưới 8x8 bằng AbsolutePosition
    if #guiChildren == 64 then
        local sorted = {}
        for i = 1, 64 do sorted[i] = guiChildren[i] end
        table.sort(sorted, function(a, b)
            local pa, pb = a.AbsolutePosition, b.AbsolutePosition
            if math.abs(pa.Y - pb.Y) > a.AbsoluteSize.Y * 0.35 then
                return pa.Y < pb.Y
            end
            return pa.X < pb.X
        end)
        local gridMap = {}
        for row = 1, 8 do
            local rank = 9 - row -- mặc định hàng trên = 8 (đen), hàng dưới = 1 (trắng)
            for col = 1, 8 do
                local inst = sorted[(row - 1) * 8 + col]
                gridMap[(rank - 1) * 8 + col] = inst
            end
        end
        return gridMap
    end

    return nil
end

local function findPieceInSquare(sqInst)
    local p = detectPieceOnInstance(sqInst)
    if p then return p end
    local okD, descs = pcall(function() return sqInst:GetDescendants() end)
    if okD and type(descs) == "table" then
        for _, d in ipairs(descs) do
            if not (d:IsA("GuiObject") and not d.Visible) then
                local dp = detectPieceOnInstance(d)
                if dp then return dp end
            end
        end
    end
    return 0
end

local function extractBoardFromContainer(container)
    local sqMap = collectGridSquares(container)
    if not sqMap then return nil, "Không đủ 64 ô GUI" end

    local board = {}
    local totalPieces = 0
    for sq = 1, 64 do
        local p = findPieceInSquare(sqMap[sq])
        board[sq] = p
        if p ~= 0 then totalPieces = totalPieces + 1 end
    end

    -- Nếu các quân nằm trong 1 frame overlay riêng (cùng Parent với container)
    if totalPieces == 0 and container.Parent then
        local okS, siblings = pcall(function() return container.Parent:GetChildren() end)
        if okS and type(siblings) == "table" then
            for _, sib in ipairs(siblings) do
                if sib ~= container and sib:IsA("GuiObject") and sib.Visible then
                    local okP, pcs = pcall(function() return sib:GetChildren() end)
                    if okP and type(pcs) == "table" and #pcs >= 2 and #pcs <= 40 then
                        local mapped = 0
                        for _, pc in ipairs(pcs) do
                            if pc:IsA("GuiObject") and pc.Visible then
                                local p = detectPieceOnInstance(pc)
                                if p then
                                    local center = pc.AbsolutePosition + pc.AbsoluteSize * 0.5
                                    local bestSq, bestDist = nil, math.huge
                                    for sq = 1, 64 do
                                        local sqInst = sqMap[sq]
                                        local sc = sqInst.AbsolutePosition + sqInst.AbsoluteSize * 0.5
                                        local dx, dy = center.X - sc.X, center.Y - sc.Y
                                        local d2 = dx*dx + dy*dy
                                        if d2 < bestDist then bestDist = d2; bestSq = sq end
                                    end
                                    if bestSq and board[bestSq] == 0 then
                                        board[bestSq] = p
                                        mapped = mapped + 1
                                    end
                                end
                            end
                        end
                        if mapped >= 2 then totalPieces = mapped break end
                    end
                end
            end
        end
    end

    if totalPieces == 0 then
        return nil, "Tìm thấy bàn 64 ô nhưng chưa nhận diện được quân cờ"
    end

    local turn = detectGuiTurn() or 1
    local fen = ChessHintEngine.boardToFEN(board, turn, 0, 0)
    local st, err = ChessHintEngine.parseFEN(fen, true)
    if not st then
        return nil, "Bàn GUI chưa hợp lệ: " .. tostring(err)
    end
    return fen, nil
end

local function findGuiBoardContainer()
    local pgui = localPlayer and localPlayer:FindFirstChild("PlayerGui")
    if not pgui then return nil end
    local okD, descs = pcall(function() return pgui:GetDescendants() end)
    if not okD or type(descs) ~= "table" then return nil end
    for _, d in ipairs(descs) do
        if not isOwnGui(d) and d:IsA("GuiObject") and isInstanceVisible(d) then
            local sz = d.AbsoluteSize
            if sz.X >= 120 and sz.Y >= 120 then
                local sqMap = collectGridSquares(d)
                if sqMap then return d end
            end
        end
    end
    return nil
end

local function readBoardFromGui(forceScan)
    if GuiBoard.cachedBoard then
        local okP, parent = pcall(function() return GuiBoard.cachedBoard.Parent end)
        if not okP or not parent or isOwnGui(GuiBoard.cachedBoard) then
            GuiBoard.cachedBoard = nil
        else
            local fen, err = extractBoardFromContainer(GuiBoard.cachedBoard)
            if fen then return fen, nil end
        end
    end

    local now = os.clock()
    if (not forceScan) and (now - GuiBoard.lastFullScan) < 2.5 then
        return nil, "Đang chờ quét GUI"
    end
    GuiBoard.lastFullScan = now

    local container = findGuiBoardContainer()
    if not container then
        return nil, "Không tìm thấy bàn cờ 64 ô trong PlayerGui"
    end
    GuiBoard.cachedBoard = container
    return extractBoardFromContainer(container)
end

-- Đọc trực tiếp quân cờ GUI nằm bên trong vùng chữ nhật rect={x,y,w,h} người dùng vừa khoanh
-- Trả về: (validFen, err, draftFen)
local function readBoardFromGuiRect(rect)
    if not rect or rect.w < 40 or rect.h < 40 then
        return nil, "Vùng chọn quá nhỏ", nil
    end
    local pgui = localPlayer and localPlayer:FindFirstChild("PlayerGui")
    if not pgui then return nil, "Không có PlayerGui", nil end
    local okD, descs = pcall(function() return pgui:GetDescendants() end)
    if not okD or type(descs) ~= "table" then return nil, "Không đọc được PlayerGui", nil end

    -- 1. Ưu tiên container 64 ô trùng vùng đã chọn
    local bestContainer, bestOverlap = nil, 0
    for _, d in ipairs(descs) do
        if not isOwnGui(d) and d:IsA("GuiObject") and isInstanceVisible(d) then
            local sz = d.AbsoluteSize
            if sz.X >= 100 and sz.Y >= 100 then
                local pos = d.AbsolutePosition
                local ox = math.max(0, math.min(rect.x + rect.w, pos.X + sz.X) - math.max(rect.x, pos.X))
                local oy = math.max(0, math.min(rect.y + rect.h, pos.Y + sz.Y) - math.max(rect.y, pos.Y))
                local overlap = ox * oy
                local refArea = math.max(1, math.min(rect.w * rect.h, sz.X * sz.Y))
                if overlap / refArea >= 0.45 and overlap > bestOverlap then
                    local sqMap = collectGridSquares(d)
                    if sqMap then
                        bestOverlap = overlap
                        bestContainer = d
                    end
                end
            end
        end
    end
    if bestContainer then
        local fen, err = extractBoardFromContainer(bestContainer)
        if fen then
            GuiBoard.cachedBoard = bestContainer
            return fen, nil, nil
        end
    end

    -- 2. Quét trực tiếp mọi GuiObject có thể nhận diện quân cờ nằm trong rect
    local board = {}
    for i = 1, 64 do board[i] = 0 end
    local padX, padY = rect.w * 0.04, rect.h * 0.04
    local matchedInsts = {}
    local mapped = 0

    for _, d in ipairs(descs) do
        if not isOwnGui(d) and d:IsA("GuiObject") and isInstanceVisible(d) then
            local sz = d.AbsoluteSize
            -- Bỏ qua container quá lớn (> 2 ô)
            if sz.X >= 8 and sz.Y >= 8 and sz.X <= rect.w * 0.35 and sz.Y <= rect.h * 0.35 then
                local pos = d.AbsolutePosition
                local cx, cy = pos.X + sz.X * 0.5, pos.Y + sz.Y * 0.5
                if cx >= rect.x - padX and cx <= rect.x + rect.w + padX
                    and cy >= rect.y - padY and cy <= rect.y + rect.h + padY then
                    -- Tránh đếm trùng cả cha lẫn con của cùng 1 quân
                    local skip = false
                    local cur = d.Parent
                    while cur do
                        if matchedInsts[cur] then skip = true break end
                        cur = cur.Parent
                    end
                    if not skip then
                        local p = detectPieceOnInstance(d)
                        if p then
                            local col = math.floor(((cx - rect.x) / rect.w) * 8) + 1
                            local row = math.floor(((cy - rect.y) / rect.h) * 8) + 1
                            col = math.max(1, math.min(8, col))
                            row = math.max(1, math.min(8, row))
                            local rank = 9 - row
                            local sq = (rank - 1) * 8 + col
                            if board[sq] == 0 then
                                board[sq] = p
                                matchedInsts[d] = true
                                mapped = mapped + 1
                            end
                        end
                    end
                end
            end
        end
    end

    if mapped == 0 then
        return nil, "Không nhận diện được quân GUI trong vùng vừa chọn", nil
    end

    local turn = detectGuiTurn() or 1
    local draftFen = ChessHintEngine.boardToFEN(board, turn, 0, 0)
    local st, err = ChessHintEngine.parseFEN(draftFen, true)
    if not st then
        return nil, "Bản nháp GUI chưa đủ/sai: " .. tostring(err), draftFen
    end
    return draftFen, nil, nil
end

-- ---------- TẦNG 3: OCR PIXEL (chỉ dùng khi executor hỗ trợ) ----------
local OCR = {
    boardRect = nil,
    autoRect = nil,
    lastAutoDetect = 0,
}

local function hasPixelAPI()
    return (type(getpixelcolor) == "function") or (type(getPixelColor) == "function")
end

local function getPixel(x, y)
    x, y = math.floor(x), math.floor(y)
    if type(getpixelcolor) == "function" then
        local ok, c = pcall(getpixelcolor, x, y)
        if ok and typeof(c) == "Color3" then return c end
    end
    if type(getPixelColor) == "function" then
        local ok, c = pcall(getPixelColor, x, y)
        if ok and typeof(c) == "Color3" then return c end
    end
    return nil
end

local function luminance(c)
    return 0.299*c.R + 0.587*c.G + 0.114*c.B
end

local function autoDetectBoardRect()
    if not hasPixelAPI() then return nil end
    local now = os.clock()
    if OCR.autoRect and (now - OCR.lastAutoDetect) < 3.0 then return OCR.autoRect end
    if (now - OCR.lastAutoDetect) < 3.0 then return nil end
    OCR.lastAutoDetect = now

    local cam = workspace.CurrentCamera
    if not cam then return nil end
    local vp = cam.ViewportSize
    local W, H = vp.X, vp.Y
    local minX, minY, maxX, maxY = math.huge, math.huge, -math.huge, -math.huge
    local step = math.max(6, math.floor(math.min(W, H) / 100))
    for y = 0, H - 1, step do
        for x = 0, W - 1, step do
            local c = getPixel(x, y)
            if c then
                local r, g, b = c.R, c.G, c.B
                local isLight = (r > 0.78 and g > 0.65 and b > 0.5 and r > b)
                local isDark  = (r > 0.45 and r < 0.85 and r > g + 0.1 and r > b + 0.1)
                if isLight or isDark then
                    if x < minX then minX = x end
                    if y < minY then minY = y end
                    if x > maxX then maxX = x end
                    if y > maxY then maxY = y end
                end
            end
        end
    end
    if minX == math.huge then return nil end
    local w, h = maxX - minX, maxY - minY
    if w < 80 or h < 80 then return nil end
    local side = math.min(w, h)
    local cx = (minX + maxX) / 2
    local cy = (minY + maxY) / 2
    return { x = cx - side/2, y = cy - side/2, w = side, h = side }
end

local function readCell(cx, cy, cellSize)
    local half = cellSize * 0.35
    local nDark, nLight, nMid = 0, 0, 0
    for dy = -2, 2 do
        for dx = -2, 2 do
            local c = getPixel(cx + dx*half/2, cy + dy*half/2)
            if c then
                local l = luminance(c)
                if l < 0.30 then nDark = nDark + 1
                elseif l > 0.85 then nLight = nLight + 1
                else nMid = nMid + 1 end
            end
        end
    end
    local total = nDark + nLight + nMid
    if total == 0 then return 0 end
    if nDark > total * 0.30 then
        local area = nDark / total
        if area < 0.40 then return -1
        elseif area < 0.52 then return -2
        elseif area < 0.62 then return -3
        elseif area < 0.72 then return -4
        elseif area < 0.82 then return -5
        else return -6 end
    end
    if nLight > total * 0.30 then
        local area = nLight / total
        if area < 0.40 then return 1
        elseif area < 0.52 then return 2
        elseif area < 0.62 then return 3
        elseif area < 0.72 then return 4
        elseif area < 0.82 then return 5
        else return 6 end
    end
    return 0
end

local function readBoardFromOCR()
    if not hasPixelAPI() then return nil, "Executor không hỗ trợ getpixelcolor", nil end
    local rect = OCR.boardRect or autoDetectBoardRect()
    if rect and not OCR.boardRect then OCR.autoRect = rect end
    if not rect then return nil, "Không tìm thấy vùng bàn cờ OCR", nil end

    local cellW = rect.w / 8
    local cellH = rect.h / 8
    local board = {}
    for i = 1, 64 do board[i] = 0 end

    for rankIdx = 1, 8 do
        for fileIdx = 1, 8 do
            local cx = rect.x + (fileIdx - 0.5) * cellW
            local cy = rect.y + (rankIdx - 0.5) * cellH
            local p = readCell(cx, cy, math.min(cellW, cellH))
            local rank = 9 - rankIdx
            board[(rank - 1) * 8 + fileIdx] = p
        end
    end

    local turn = detectGuiTurn() or 1
    local fen = ChessHintEngine.boardToFEN(board, turn, 0, 0)
    local st, err = ChessHintEngine.parseFEN(fen, true)
    if not st then
        return nil, "OCR chưa chuẩn: " .. tostring(err), fen
    end
    return fen, nil, nil
end

local function boardSignature()
    local rect = OCR.boardRect or OCR.autoRect
    if not rect or not hasPixelAPI() then return nil end
    local sig = {}
    for rankIdx = 1, 8 do
        for fileIdx = 1, 8 do
            local cx = rect.x + (fileIdx - 0.5) * rect.w / 8
            local cy = rect.y + (rankIdx - 0.5) * rect.h / 8
            local c = getPixel(cx, cy)
            if c then
                sig[#sig+1] = math.floor(c.R*100)..","..math.floor(c.G*100)..","..math.floor(c.B*100)
            end
        end
    end
    return table.concat(sig, "|")
end

-- Quét tổng hợp theo thứ tự ưu tiên: Game FEN -> GUI vùng đã chọn -> 2D GUI -> Pixel OCR
local lastOCRSignature = nil
local function detectBestBoardFEN(forceScan)
    local fen = findGameFEN(forceScan)
    if fen then return fen, "Game", nil end

    if OCR.boardRect then
        local rectFen = readBoardFromGuiRect(OCR.boardRect)
        if rectFen then return rectFen, "GUI vùng chọn", nil end
    end

    local guiFen, guiErr = readBoardFromGui(forceScan)
    if guiFen then return guiFen, "GUI", nil end

    if hasPixelAPI() then
        local rect = OCR.boardRect or OCR.autoRect
        local sig = rect and boardSignature() or nil
        if forceScan or (not rect) or (sig and sig ~= lastOCRSignature) then
            if sig then lastOCRSignature = sig end
            local ocrFen, ocrErr = readBoardFromOCR()
            if ocrFen then return ocrFen, "OCR", nil end
            return nil, nil, ocrErr or guiErr
        end
    end

    return nil, nil, guiErr or "Không tìm thấy FEN hợp lệ"
end

-- ---------- CÔNG CỤ DEBUG (F9 CONSOLE) ----------
local function debugScanGame()
    print("=== [ngphu hub v7] QUÉT FEN & BÀN CỜ ===")
    print("API getpixelcolor:", hasPixelAPI() and "CÓ" or "KHÔNG (mobile/Delta thường không có)")

    local validCount, rejectedCount = 0, 0
    for _, entry in ipairs(getScanContainers()) do
        local okD, descs = pcall(function() return entry.obj:GetDescendants() end)
        if okD and type(descs) == "table" then
            for _, d in ipairs(descs) do
                if not isOwnGui(d) then
                    if d:IsA("StringValue") then
                        local okV, v = pcall(function() return d.Value end)
                        if okV and type(v) == "string" and v:find("/", 1, true) then
                            local clean, err = ChessHintEngine.extractFEN(v, false)
                            if clean then
                                validCount = validCount + 1
                                print("[FEN HỢP LỆ - StringValue]", d:GetFullName(), "=", clean)
                            else
                                local _, cnt = v:gsub("/", "")
                                if cnt >= 7 and rejectedCount < 8 then
                                    rejectedCount = rejectedCount + 1
                                    print("[BỎ QUA RÁC - StringValue]", d:GetFullName(), "lỗi:", err, "val:", v:sub(1, 80))
                                end
                            end
                        end
                    end
                    local attrs = safeGetAttributes(d)
                    if attrs then
                        for k, v in pairs(attrs) do
                            if type(v) == "string" and v:find("/", 1, true) then
                                local clean, err = ChessHintEngine.extractFEN(v, false)
                                if clean then
                                    validCount = validCount + 1
                                    print("[FEN HỢP LỆ - Attr]", d:GetFullName(), k, "=", clean)
                                else
                                    local _, cnt = v:gsub("/", "")
                                    if cnt >= 7 and rejectedCount < 8 then
                                        rejectedCount = rejectedCount + 1
                                        print("[BỎ QUA RÁC - Attr]", d:GetFullName(), k, "lỗi:", err, "val:", v:sub(1, 80))
                                    end
                                end
                            end
                        end
                    end
                end
            end
        end
    end

    local guiContainer = findGuiBoardContainer()
    if guiContainer then
        local guiFen, guiErr = extractBoardFromContainer(guiContainer)
        print("[GUI BOARD]", guiContainer:GetFullName(), "-> FEN:", guiFen or ("KHÔNG ĐỌC ĐƯỢC: " .. tostring(guiErr)))
        local okC, children = pcall(function() return guiContainer:GetChildren() end)
        if okC and type(children) == "table" then
            local samples = {}
            for i = 1, math.min(6, #children) do
                local ch = children[i]
                samples[#samples+1] = ch.ClassName .. ":" .. ch.Name
            end
            print("[GUI SAMPLE]", table.concat(samples, ", "))
        end
    else
        print("[GUI BOARD] Không tìm thấy frame 64 ô")
    end

    local remoteCount = 0
    local okR, rDescs = pcall(function() return ReplicatedStorage:GetDescendants() end)
    if okR and type(rDescs) == "table" then
        for _, d in ipairs(rDescs) do
            if d:IsA("RemoteEvent") or d:IsA("RemoteFunction") then
                local n = d.Name:lower()
                if n:find("move") or n:find("chess") or n:find("board") or n:find("fen") or n:find("state") or n:find("game") then
                    remoteCount = remoteCount + 1
                    if remoteCount <= 12 then
                        print("[Remote]", d.ClassName, d:GetFullName())
                    end
                end
            end
        end
    end

    print("=== KẾT QUẢ: FEN hợp lệ =", validCount, "| Chuỗi rác đã chặn =", rejectedCount, "| Remotes =", remoteCount, "===")
    return validCount
end

-- ============================================================
-- PHẦN 5: CALIBRATE VÙNG BÀN CỜ + MỞ MENU MÃ FEN (COPY / DÁN)
-- ============================================================
local calibrating = false
local calStep = 0
local calStart = nil
local calStartedAt = 0
local calBox = nil
local lastPopupSource = nil

local function copyTextToClipboard(text)
    if type(text) ~= "string" or text == "" then return false end
    if type(setclipboard) == "function" then
        local ok = pcall(setclipboard, text)
        if ok then return true end
    end
    if type(toclipboard) == "function" then
        local ok = pcall(toclipboard, text)
        if ok then return true end
    end
    if type(syn) == "table" and type(syn.write_clipboard) == "function" then
        local ok = pcall(syn.write_clipboard, text)
        if ok then return true end
    end
    return false
end

local function positionFenPopupNearRect(rect)
    local cam = workspace and workspace.CurrentCamera
    local vp = cam and cam.ViewportSize or Vector2.new(1280, 720)
    local pw, ph = 272, 152
    local tx = 16
    local ty = math.floor((vp.Y - ph) * 0.5)
    if rect then
        -- Ưu tiên đặt bên trái vùng bàn cờ nếu còn chỗ, không thì đặt phía trên/dưới
        if rect.x - pw - 12 >= 8 then
            tx = rect.x - pw - 12
            ty = rect.y + (rect.h - ph) * 0.5
        elseif rect.x + rect.w + pw + 12 <= vp.X - 8 then
            tx = rect.x + rect.w + 12
            ty = rect.y + (rect.h - ph) * 0.5
        else
            tx = (vp.X - pw) * 0.5
            ty = (rect.y > ph + 16) and (rect.y - ph - 10) or (vp.Y - ph - 12)
        end
    end
    tx = math.max(8, math.min(vp.X - pw - 8, math.floor(tx)))
    ty = math.max(8, math.min(vp.Y - ph - 8, math.floor(ty)))
    fenPopup.Position = UDim2.new(0, tx, 0, ty)
end

local function refreshFenPopupForRect(rect)
    local chosenFen, chosenSrc, statusMsg, statusColor = nil, nil, nil, Color3.fromRGB(205,212,230)

    -- 1. FEN thật từ game
    local gameFen = findGameFEN(true)
    if gameFen then
        chosenFen, chosenSrc = gameFen, "Game"
        statusMsg = "Nguồn: Game FEN (hợp lệ) — bấm Copy hoặc Dán & Phân tích"
        statusColor = Color3.fromRGB(130,236,174)
    end

    -- 2. Đọc quân GUI trong đúng vùng vừa chọn
    local guiRectDraft, guiRectErr = nil, nil
    if not chosenFen and rect then
        local rf, rerr, rdraft = readBoardFromGuiRect(rect)
        if rf then
            chosenFen, chosenSrc = rf, "GUI vùng chọn"
            statusMsg = "Nguồn: GUI vùng đã chọn (hợp lệ)"
            statusColor = Color3.fromRGB(130,236,174)
        else
            guiRectErr, guiRectDraft = rerr, rdraft
        end
    end

    -- 3. Quét bàn 64 ô GUI toàn PlayerGui
    if not chosenFen then
        local gf = readBoardFromGui(true)
        if gf then
            chosenFen, chosenSrc = gf, "GUI"
            statusMsg = "Nguồn: Bàn cờ 64 ô GUI (hợp lệ)"
            statusColor = Color3.fromRGB(130,236,174)
        end
    end

    -- 4. OCR pixel nếu executor có getpixelcolor
    local ocrDraft, ocrErr = nil, nil
    if not chosenFen and hasPixelAPI() then
        local of, oerr, odraft = readBoardFromOCR()
        if of then
            chosenFen, chosenSrc = of, "OCR vùng chọn"
            statusMsg = "Nguồn: OCR vùng đã chọn (hợp lệ)"
            statusColor = Color3.fromRGB(130,236,174)
        else
            ocrErr, ocrDraft = oerr, odraft
        end
    end

    -- 5. Fallback bản nháp / FEN hợp lệ gần nhất / ô fenBox
    if chosenFen then
        fenPopupBox.Text = chosenFen
        fenPopupBox.TextColor3 = Color3.fromRGB(170,235,195)
        lastPopupSource = chosenSrc
    elseif guiRectDraft then
        fenPopupBox.Text = guiRectDraft
        fenPopupBox.TextColor3 = Color3.fromRGB(255,214,130)
        lastPopupSource = "Bản nháp GUI"
        statusMsg = tostring(guiRectErr) .. " — kiểm tra/sửa rồi dán phân tích"
        statusColor = Color3.fromRGB(255,205,120)
    elseif ocrDraft then
        fenPopupBox.Text = ocrDraft
        fenPopupBox.TextColor3 = Color3.fromRGB(255,214,130)
        lastPopupSource = "Bản nháp OCR"
        statusMsg = tostring(ocrErr) .. " — kiểm tra/sửa rồi dán phân tích"
        statusColor = Color3.fromRGB(255,205,120)
    elseif lastValidFEN then
        fenPopupBox.Text = lastValidFEN
        fenPopupBox.TextColor3 = Color3.fromRGB(170,235,195)
        lastPopupSource = lastValidSource or "FEN gần nhất"
        statusMsg = "Chưa đọc mới từ vùng chọn — hiện FEN hợp lệ gần nhất"
        statusColor = Color3.fromRGB(255,210,125)
    elseif fenBox.Text ~= "" then
        fenPopupBox.Text = fenBox.Text
        fenPopupBox.TextColor3 = Color3.fromRGB(232,236,246)
        lastPopupSource = "Thủ công"
        statusMsg = "Chưa tự đọc được vùng này — hiện FEN trong ô nhập"
        statusColor = Color3.fromRGB(255,205,120)
    else
        fenPopupBox.Text = ""
        fenPopupBox.TextColor3 = Color3.fromRGB(232,236,246)
        lastPopupSource = nil
        if not hasPixelAPI() then
            statusMsg = "Chưa đọc được GUI và executor thiếu getpixelcolor — nhập/dán FEN vào ô dưới"
        else
            statusMsg = tostring(ocrErr or guiRectErr or "Chưa đọc được FEN từ vùng đã chọn")
        end
        statusColor = Color3.fromRGB(255,190,120)
    end

    fenPopupStatus.Text = statusMsg
    fenPopupStatus.TextColor3 = statusColor
    fenCopyBtn.Text = "Copy FEN"
    positionFenPopupNearRect(rect)
    fenPopup.Visible = true
    return chosenFen, chosenSrc
end

local function startCalibrate()
    calibrating = true
    calStep = 0
    calStart = nil
    calStartedAt = os.clock()
    if calBox then calBox:Destroy() calBox = nil end
    calBox = create("Frame",{
        Name="CalBox", Size=UDim2.new(0,0,0,0),
        BackgroundColor3=Color3.fromRGB(82,130,235),
        BackgroundTransparency=0.75,
        BorderSizePixel=0,
        Active=false,
        ZIndex=10,
    }, screenGui)
    create("UIStroke",{Color=Color3.fromRGB(255,255,255),Thickness=2},calBox)
    bestMoveLabel.Text = "Calibrate: chạm góc trên-trái bàn cờ"
    bestMoveLabel.TextColor3 = Color3.fromRGB(255,222,130)
    detailLabel.Text = "Sau đó chạm góc dưới-phải để hiện menu mã FEN"
    statsLabel.Text = "Đang chờ chạm..."
end

UserInputService.InputBegan:Connect(function(input)
    if not calibrating then return end
    if (os.clock() - calStartedAt) < 0.15 then return end
    if input.UserInputType == Enum.UserInputType.Touch or input.UserInputType == Enum.UserInputType.MouseButton1 then
        local pos = input.Position
        if calStep == 0 then
            calStart = pos
            calStep = 1
            bestMoveLabel.Text = "Calibrate: chạm góc dưới-phải bàn cờ"
        elseif calStep == 1 then
            local x1, y1 = math.min(calStart.X, pos.X), math.min(calStart.Y, pos.Y)
            local x2, y2 = math.max(calStart.X, pos.X), math.max(calStart.Y, pos.Y)
            local w, h = x2 - x1, y2 - y1
            local side = math.min(w, h)
            local cx, cy = (x1 + x2) / 2, (y1 + y2) / 2
            OCR.boardRect = { x = cx - side/2, y = cy - side/2, w = side, h = side }
            lastOCRSignature = nil
            calibrating = false
            calStep = 0
            if calBox then
                calBox.Position = UDim2.new(0, OCR.boardRect.x, 0, OCR.boardRect.y)
                calBox.Size = UDim2.new(0, OCR.boardRect.w, 0, OCR.boardRect.h)
                local boxRef = calBox
                task.delay(1.5, function()
                    if boxRef and boxRef.Parent then boxRef:Destroy() end
                    if calBox == boxRef then calBox = nil end
                end)
            end
            local gotFen, gotSrc = refreshFenPopupForRect(OCR.boardRect)
            bestMoveLabel.Text = "Đã lưu vùng bàn cờ!"
            bestMoveLabel.TextColor3 = Color3.fromRGB(130,236,174)
            detailLabel.Text = string.format("Vùng: %dx%d tại (%d,%d)%s",
                math.floor(side), math.floor(side),
                math.floor(OCR.boardRect.x), math.floor(OCR.boardRect.y),
                gotFen and (" | Đã mở mã FEN ("..tostring(gotSrc)..")") or " | Đã mở menu FEN")
            statsLabel.Text = "Copy mã FEN hoặc bấm 'Dán & Phân tích'"
        end
    end
end)

fenCopyBtn.MouseButton1Click:Connect(function()
    local txt = fenPopupBox.Text
    if txt == "" then
        fenPopupStatus.Text = "Chưa có mã FEN để copy!"
        fenPopupStatus.TextColor3 = Color3.fromRGB(255,140,120)
        return
    end
    if copyTextToClipboard(txt) then
        fenCopyBtn.Text = "Đã copy!"
        fenPopupStatus.Text = "Đã copy mã FEN vào clipboard — dán vào ô FEN để phân tích"
        fenPopupStatus.TextColor3 = Color3.fromRGB(130,236,174)
    else
        pcall(function()
            fenPopupBox:CaptureFocus()
            fenPopupBox.SelectionStart = 1
            fenPopupBox.CursorPosition = #txt + 1
        end)
        fenCopyBtn.Text = "Đã bôi đen"
        fenPopupStatus.Text = "Executor thiếu setclipboard — đã bôi đen, hãy bấm Copy"
        fenPopupStatus.TextColor3 = Color3.fromRGB(255,222,130)
    end
    task.delay(1.5, function()
        if fenCopyBtn and fenCopyBtn.Parent then
            fenCopyBtn.Text = "Copy FEN"
        end
    end)
end)

fenPasteAnalyzeBtn.MouseButton1Click:Connect(function()
    local txt = fenPopupBox.Text
    fenBox.Text = txt
    if doHintFromFEN then
        local ok = doHintFromFEN(txt, lastPopupSource or "Vùng chọn", true, true)
        if ok then
            fenPopupStatus.Text = "Đã dán vào ô FEN và đang phân tích!"
            fenPopupStatus.TextColor3 = Color3.fromRGB(130,236,174)
        else
            fenPopupStatus.Text = "FEN chưa hợp lệ — hãy sửa lại trong ô rồi thử lại"
            fenPopupStatus.TextColor3 = Color3.fromRGB(255,130,120)
        end
    end
end)

fenRefreshBtn.MouseButton1Click:Connect(function()
    refreshFenPopupForRect(OCR.boardRect)
end)

-- ============================================================
-- PHẦN 6: LOGIC HINT
-- ============================================================
local hintEnabled = false
local autoDetectEnabled = true
local searchToken = 0
local lastHintUci = nil
local lastFenProcessed = nil

local function clearHintDisplay(msg, sub)
    bestMoveLabel.Text="Gợi ý: —"
    bestMoveLabel.TextColor3=Color3.fromRGB(182,190,212)
    detailLabel.Text=msg or ""
    statsLabel.Text=sub or ""
end

local function cancelSearch() searchToken = searchToken + 1 end

local function formatEval(res)
    if res.mateIn then
        if res.mateIn>0 then return "Chiếu hết sau "..tostring(res.mateIn).." nước" end
        return "Bị chiếu hết sau "..tostring(-res.mateIn).." nước"
    end
    local cp=(res.score or 0)/100
    if cp>=0 then return string.format("Điểm: +%.2f",cp) end
    return string.format("Điểm: %.2f",cp)
end

local function formatTurn(turn)
    if turn==1 then return "Lượt Trắng" elseif turn==-1 then return "Lượt Đen" end
    return ""
end

doHintFromFEN = function(rawFen, sourceLabel, isManual, forceRecompute)
    local cleanFen, extractErr = ChessHintEngine.extractFEN(rawFen, isManual)
    if not cleanFen then
        if isManual then
            cancelSearch()
            bestMoveLabel.Text = "Lỗi FEN"
            bestMoveLabel.TextColor3 = Color3.fromRGB(255,120,120)
            detailLabel.Text = tostring(extractErr or "FEN không hợp lệ")
            statsLabel.Text = ""
        end
        return false
    end

    if (not forceRecompute) and cleanFen == lastFenProcessed then
        return true
    end

    local state, err = ChessHintEngine.parseFEN(cleanFen, not isManual)
    if not state then
        if isManual then
            cancelSearch()
            bestMoveLabel.Text = "Lỗi FEN"
            bestMoveLabel.TextColor3 = Color3.fromRGB(255,120,120)
            detailLabel.Text = tostring(err)
            statsLabel.Text = ""
        end
        return false
    end

    lastFenProcessed = cleanFen
    lastValidFEN = cleanFen
    lastValidSource = sourceLabel
    if (not isManual) and (not fenBox:IsFocused()) then
        fenBox.Text = cleanFen
    end

    cancelSearch()
    local myToken = searchToken
    bestMoveLabel.Text = "Đang tính..."
    bestMoveLabel.TextColor3 = Color3.fromRGB(255,222,130)
    detailLabel.Text = formatTurn(state.turn) .. (sourceLabel and (" | "..sourceLabel) or "")
    statsLabel.Text = "Độ sâu tối đa: " .. tostring(selectedDepth)

    task.spawn(function()
        local ok, res = pcall(function()
            return ChessHintEngine.findBestMove(state,{
                maxDepth=selectedDepth,
                timeBudget=(selectedDepth>=4) and 0.9 or 0.45,
                yieldEvery=1200,
                yieldFn=task.wait,
                clockFn=os.clock,
                isCancelled=function()
                    if myToken ~= searchToken then return true end
                    if (not isManual) and (not hintEnabled) then return true end
                    return false
                end,
            })
        end)
        if myToken ~= searchToken then return end
        if (not isManual) and (not hintEnabled) then return end
        if not ok or type(res) ~= "table" or res.cancelled then return end
        if res.status=="checkmate" then
            bestMoveLabel.Text="Chiếu hết!"
            bestMoveLabel.TextColor3=Color3.fromRGB(255,168,102)
            detailLabel.Text=formatTurn(res.turn).." không còn nước."
            statsLabel.Text=""
            lastHintUci = nil
            return
        elseif res.status=="stalemate" then
            bestMoveLabel.Text="Hòa cờ"
            bestMoveLabel.TextColor3=Color3.fromRGB(205,212,230)
            detailLabel.Text=formatTurn(res.turn).." hết nước."
            statsLabel.Text=""
            lastHintUci = nil
            return
        end
        local ps = res.promotion and (" ("..(PROMO_NAMES_VI[res.promotion] or res.promotion)..")") or ""
        bestMoveLabel.Text=string.format("%s → %s%s",res.from,res.to,ps)
        bestMoveLabel.TextColor3=Color3.fromRGB(130,236,174)
        detailLabel.Text=formatTurn(res.turn).." | "..formatEval(res)..(sourceLabel and (" | "..sourceLabel) or "")
        statsLabel.Text=string.format("Sâu %d | %d nút | %dms",
            res.depth or 0, res.nodes or 0, math.floor((res.elapsed or 0)*1000))
        lastHintUci = res.uci
    end)
    return true
end

-- ============================================================
-- PHẦN 7: VÒNG LẶP TỰ ĐỘNG
-- ============================================================
local autoLoopRunning = false

local function runAutoDetectOnce(forceScan)
    local fen, src, reason = detectBestBoardFEN(forceScan)
    if fen then
        doHintFromFEN(fen, src, false, false)
        return true
    end
    -- Fallback cuối: nếu ô fenBox có FEN hợp lệ thì gợi ý luôn thay vì im lặng
    if (not lastValidFEN) and fenBox.Text ~= "" then
        local manualFen = ChessHintEngine.extractFEN(fenBox.Text, true)
        if manualFen then
            doHintFromFEN(manualFen, "Thủ công", false, false)
            return true
        end
    end
    if not lastValidFEN then
        bestMoveLabel.Text = "Đang dò bàn cờ..."
        bestMoveLabel.TextColor3 = Color3.fromRGB(255,210,120)
        detailLabel.Text = reason or "Chưa tìm thấy FEN hợp lệ trong game"
        statsLabel.Text = "Bấm Debug (F9) hoặc dán FEN thủ công"
    end
    return false
end

local function startAutoLoop()
    if autoLoopRunning then return end
    autoLoopRunning = true
    task.spawn(function()
        while autoLoopRunning do
            if hintEnabled and autoDetectEnabled then
                local ok, err = pcall(runAutoDetectOnce, false)
                if not ok then
                    warn("[ngphu hub v7] Lỗi auto-loop:", err)
                end
            end
            task.wait(0.7)
        end
    end)
end

-- ============================================================
-- PHẦN 8: SỰ KIỆN
-- ============================================================
local function setHintEnabled(enabled)
    hintEnabled = enabled
    if hintEnabled then
        toggleHintBtn.Text="Gợi ý: BẬT"
        toggleHintBtn.BackgroundColor3=Color3.fromRGB(42,152,94)
        lastFenProcessed = nil
        lastValidFEN = nil
        lastOCRSignature = nil
        if autoDetectEnabled then
            runAutoDetectOnce(true)
            startAutoLoop()
        else
            doHintFromFEN(fenBox.Text, "Thủ công", true, true)
        end
    else
        toggleHintBtn.Text="Gợi ý: TẮT"
        toggleHintBtn.BackgroundColor3=Color3.fromRGB(64,69,86)
        cancelSearch()
        clearHintDisplay("Đã tắt")
    end
end

toggleHintBtn.MouseButton1Click:Connect(function() setHintEnabled(not hintEnabled) end)

autoDetectBtn.MouseButton1Click:Connect(function()
    autoDetectEnabled = not autoDetectEnabled
    if autoDetectEnabled then
        autoDetectBtn.Text = "Tự động đọc bàn: BẬT"
        autoDetectBtn.BackgroundColor3 = Color3.fromRGB(42,152,94)
        lastFenProcessed = nil
        lastOCRSignature = nil
        GameFEN.cachedInst = nil
        GuiBoard.cachedBoard = nil
        if hintEnabled then
            runAutoDetectOnce(true)
            startAutoLoop()
        end
    else
        autoDetectBtn.Text = "Tự động đọc bàn: TẮT"
        autoDetectBtn.BackgroundColor3 = Color3.fromRGB(64,69,86)
    end
end)

calibrateBtn.MouseButton1Click:Connect(function()
    startCalibrate()
end)

analyzeBtn.MouseButton1Click:Connect(function()
    doHintFromFEN(fenBox.Text, "Thủ công", true, true)
end)

debugBtn.MouseButton1Click:Connect(function()
    local found = debugScanGame()
    if found > 0 then
        detailLabel.Text = "Tìm thấy " .. tostring(found) .. " FEN hợp lệ (xem F9)"
    else
        detailLabel.Text = "Không có FEN String/Attr (xem F9)"
    end
end)

UserInputService.InputBegan:Connect(function(input, gp)
    if gp then return end
    if input.KeyCode==Enum.KeyCode.M then
        if panel.Visible then
            panel.Visible = false
            openBtn.Visible = true
        else
            panel.Visible = true
            openBtn.Visible = false
        end
    end
end)

screenGui.Destroying:Connect(function()
    autoLoopRunning = false
    cancelSearch()
end)

print("=== [ngphu hub v7] ĐÃ TẢI ===")
print("1. Bấm ♟ / phím M để mở menu")
print("2. Bật 'Gợi ý: BẬT' + 'Tự động đọc bàn: BẬT' (ưu tiên: Game FEN -> GUI 64 ô -> OCR)")
print("3. Đã chặn hoàn toàn chuỗi rác gây lỗi 'FEN phải 8 hàng'")
print("4. Bấm 'Quét FEN trong game (debug)' để xem chi tiết trên F9")

end)

if not okRun then
    warn("[ngphu hub v7] LỖI KHỞI CHẠY:", errRun)
end
