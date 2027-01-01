--[[
    ngphu hub - Chess Hint v10 (Chỉ khoanh tay + Căn chuẩn iPhone 12 Pro Max)
    - Đã xoá tự động khoanh vùng — chỉ dùng Khoanh tay (chạm 2 góc hoặc kéo thả kèm lưới 8x8)
    - Chuẩn hoá hệ tọa độ theo ScreenGui thực tế (hết lệch tỉ lệ / tai thỏ / TopBar inset)
    - Căn chỉnh giao diện gọn gàng, vùng an toàn & tự co giãn cho iPhone 12 Pro Max (926x428 / 428x926)
    - Tự học 12 loại quân từ ảnh trong đúng vùng đã khoanh tay (SpriteLearner)
    - Chặn triệt để gợi ý ảo & xác minh nước đi bắt buộc bằng verifyMove()
    - Đọc bàn cờ: Game FEN -> Đọc GUI / SpriteLearner trong vùng khoanh tay -> OCR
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
        local counts = {[1]={0,0,0,0,0,0}, [-1]={0,0,0,0,0,0}}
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
                    local col = pieceColor(p)
                    local ap = absPiece(p)
                    counts[col][ap] = counts[col][ap] + 1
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
        if strict then
            if totalPieces<2 or totalPieces>32 then
                return nil,"Số quân không hợp lệ ("..totalPieces..")"
            end
            for _, col in ipairs({1, -1}) do
                local c = counts[col]
                local sideTotal = c[1]+c[2]+c[3]+c[4]+c[5]+c[6]
                if sideTotal > 16 then return nil,"Một bên vượt quá 16 quân" end
                if c[1] > 8 then return nil,"Một bên vượt quá 8 tốt" end
                local extra = math.max(0, c[5]-1) + math.max(0, c[4]-2) + math.max(0, c[3]-2) + math.max(0, c[2]-2)
                if extra > (8 - c[1]) then return nil,"Số quân phong cấp không hợp lý" end
            end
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
        local state = {
            board=board, turn=turn, castling=castling, ep=ep,
            halfmove=tonumber(parts[5]) or 0,
            fullmove=tonumber(parts[6]) or 1,
            kingSq={[1]=wk,[-1]=bk},
            pieceCount=totalPieces,
            whiteCount=counts[1][1]+counts[1][2]+counts[1][3]+counts[1][4]+counts[1][5]+counts[1][6],
            blackCount=counts[-1][1]+counts[-1][2]+counts[-1][3]+counts[-1][4]+counts[-1][5]+counts[-1][6],
        }
        if strict and E._checkOpponentKing then
            local okOpp, oppErr = E._checkOpponentKing(state)
            if not okOpp then return nil, oppErr end
        end
        return state, nil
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

    E.toSq = toSq
    E.sqFile = sqFile
    E.sqRank = sqRank
    E.sqName = sqName
    E.parseSqName = parseSqName
    E.isSquareAttacked = isSquareAttacked
    E.generateLegalMoves = generateLegalMoves

    function E._checkOpponentKing(state)
        local opp = -state.turn
        if isSquareAttacked(state, state.kingSq[opp], state.turn) then
            return false, "Bàn cờ không hợp lệ (vua đối phương đang bị chiếu)"
        end
        return true, nil
    end

    function E.verifyMove(state, fromStr, toStr, promoChar)
        if not state or not fromStr or not toStr then return false, "Thiếu thông tin nước đi" end
        local fromSq = parseSqName(fromStr)
        local toSqIdx = parseSqName(toStr)
        if not fromSq or not toSqIdx then return false, "Tọa độ ô không hợp lệ" end
        local piece = state.board[fromSq]
        if not piece or piece == 0 then
            return false, "Ô đi " .. tostring(fromStr) .. " không có quân"
        end
        if pieceColor(piece) ~= state.turn then
            return false, "Quân ở " .. tostring(fromStr) .. " không đúng lượt đi"
        end
        local wantPromo = nil
        if promoChar and promoChar ~= "" then
            local pMap = {q=PIECE_Q, r=PIECE_R, b=PIECE_B, n=PIECE_N}
            wantPromo = pMap[promoChar:lower()]
        end
        local legalMoves = generateLegalMoves(state, false)
        for i = 1, #legalMoves do
            local mv = legalMoves[i]
            if mv.from == fromSq and mv.to == toSqIdx and (mv.promo or nil) == wantPromo then
                return true, nil
            end
        end
        return false, "Nước đi " .. tostring(fromStr) .. "->" .. tostring(toStr) .. " không hợp lệ"
    end

    return E
end)()

-- ============================================================
-- PHẦN 2: SETUP + UI
-- ============================================================
local Players = game:GetService("Players")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local UserInputService = game:GetService("UserInputService")
local GuiService = game:GetService("GuiService")
local CoreGui = game:GetService("CoreGui")
local localPlayer = Players.LocalPlayer

local GUI_NAME = "NgphuHubChessHintGui_v10"
local PROMO_NAMES_VI = {q="Hậu", r="Xe", b="Tượng", n="Mã"}

for _, parent in ipairs({CoreGui, localPlayer and localPlayer:FindFirstChild("PlayerGui")}) do
    if parent then
        for _, name in ipairs({
            "NgphuHubChessHintGui",
            "NgphuHubChessHintGui_v4",
            "NgphuHubChessHintGui_v5",
            "NgphuHubChessHintGui_v6",
            "NgphuHubChessHintGui_v7",
            "NgphuHubChessHintGui_v8",
            "NgphuHubChessHintGui_v9",
            "NgphuHubChessHintGui_v10",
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
-- Mở toàn màn hình để overlay không bị cắt/lệch do tai thỏ iPhone 12 Pro Max
pcall(function() screenGui.ScreenInsets = Enum.ScreenInsets.None end)
pcall(function() screenGui.ClipToDeviceSafeArea = false end)
pcall(function() screenGui.SafeAreaCompatibility = Enum.SafeAreaCompatibility.None end)
pcall(function() screenGui.DisplayOrder = 100 end)

-- Mốc gốc (0,0) thực tế của screenGui trong hệ tọa độ CoreUISafeInsets
-- Giúp đồng bộ tuyệt đối giữa InputObject.Position, GuiObject.AbsolutePosition và overlay trên mọi máy
local coordOriginFrame = create("Frame",{
    Name="_CoordOrigin",
    Size=UDim2.new(0,0,0,0),
    Position=UDim2.new(0,0,0,0),
    AnchorPoint=Vector2.new(0,0),
    BackgroundTransparency=1,
    BorderSizePixel=0,
    Active=false,
    Visible=true,
}, screenGui)

local function getGuiInset()
    local ok, tl = pcall(function()
        local a = GuiService:GetGuiInset()
        return a
    end)
    if ok and tl then return tl end
    return Vector2.new(0, 0)
end

local function getScreenOrigin()
    local ok, pos = pcall(function() return coordOriginFrame.AbsolutePosition end)
    if ok and pos then return pos end
    local inset = getGuiInset()
    return Vector2.new(-inset.X, -inset.Y)
end

local function getFullScreenSize()
    local ok, sz = pcall(function() return screenGui.AbsoluteSize end)
    if ok and sz and sz.X > 100 and sz.Y > 100 then return sz end
    local cam = workspace and workspace.CurrentCamera
    if cam and cam.ViewportSize.X > 100 and cam.ViewportSize.Y > 100 then
        return cam.ViewportSize
    end
    return Vector2.new(926, 428)
end

-- Vùng an toàn cho menu/nút (tránh tai thỏ 47px, thanh Roblox trên và home bar 21-34px của iPhone 12 Pro Max)
local function getSafeBounds()
    local vp = getFullScreenSize()
    local origin = getScreenOrigin()
    local inset = getGuiInset()
    local cam = workspace and workspace.CurrentCamera
    local camVp = cam and cam.ViewportSize or nil
    local isLandscape = vp.X >= vp.Y
    local isIPhoneLike = (vp.X >= 700 and vp.X <= 1020 and vp.Y >= 360 and vp.Y <= 490)
        or (vp.Y >= 700 and vp.Y <= 1020 and vp.X >= 360 and vp.X <= 490)

    local sideInsetFromCam = 0
    if isLandscape and camVp and camVp.X > 0 and vp.X > camVp.X then
        sideInsetFromCam = math.floor((vp.X - camVp.X) * 0.5)
    end
    local leftPad = (isLandscape and (-origin.X > 4 or sideInsetFromCam > 4 or isIPhoneLike))
        and math.max(47, math.floor(-origin.X), sideInsetFromCam) + 6
        or 10
    local rightPad = (isLandscape and (sideInsetFromCam > 4 or isIPhoneLike or -origin.X > 4))
        and math.max(47, sideInsetFromCam, math.floor(-origin.X)) + 6
        or 10
    local topPad = math.max(math.floor(math.max(inset.Y, -origin.Y)) + 6, isLandscape and (isIPhoneLike and 48 or 42) or (isIPhoneLike and 56 or 44))
    local bottomPad = isLandscape and (isIPhoneLike and 22 or 10) or (isIPhoneLike and 34 or 12)

    local minX = math.min(leftPad, vp.X * 0.18)
    local maxX = math.max(minX + 120, vp.X - math.min(rightPad, vp.X * 0.18))
    local minY = math.min(topPad, vp.Y * 0.22)
    local maxY = math.max(minY + 120, vp.Y - math.min(bottomPad, vp.Y * 0.18))
    return {
        vp = vp,
        isLandscape = isLandscape,
        isIPhoneLike = isIPhoneLike,
        minX = minX,
        minY = minY,
        maxX = maxX,
        maxY = maxY,
        w = maxX - minX,
        h = maxY - minY,
    }
end

-- Lớp overlay không chặn click: khung vùng khoanh tay & tô sáng ô đi/đến (tỉ lệ 1:1, không UIScale)
local boardOutline = create("Frame",{
    Name="KhungKhoanhTay", Size=UDim2.new(0,0,0,0),
    BackgroundTransparency=1, BorderSizePixel=0,
    Visible=false, Active=false, ZIndex=2,
}, screenGui)
local boardOutlineStroke = create("UIStroke",{
    Color=Color3.fromRGB(92, 168, 255), Thickness=2, Transparency=0.15,
}, boardOutline)

local moveFromBox = create("Frame",{
    Name="OFromHighlight", Size=UDim2.new(0,0,0,0),
    BackgroundColor3=Color3.fromRGB(255, 214, 70),
    BackgroundTransparency=0.62, BorderSizePixel=0,
    Visible=false, Active=false, ZIndex=3,
}, screenGui)
create("UIStroke",{Color=Color3.fromRGB(255, 232, 120), Thickness=2}, moveFromBox)

local moveToBox = create("Frame",{
    Name="OToHighlight", Size=UDim2.new(0,0,0,0),
    BackgroundColor3=Color3.fromRGB(68, 228, 140),
    BackgroundTransparency=0.58, BorderSizePixel=0,
    Visible=false, Active=false, ZIndex=3,
}, screenGui)
create("UIStroke",{Color=Color3.fromRGB(130, 250, 185), Thickness=2.2}, moveToBox)

-- Thanh hướng dẫn nổi khi đang khoanh tay (nhỏ gọn, tránh tai thỏ & không che bàn cờ)
local calBanner = create("Frame",{
    Name="ThanhKhoanhTay",
    Size=UDim2.new(0,300,0,34),
    Position=UDim2.new(0.5,-150,0,50),
    BackgroundColor3=Color3.fromRGB(20,24,34),
    BackgroundTransparency=0.06,
    Visible=false, Active=true, ZIndex=16,
}, screenGui)
create("UICorner",{CornerRadius=UDim.new(0,9)},calBanner)
create("UIStroke",{Color=Color3.fromRGB(92,168,255),Thickness=1.4},calBanner)
local calBannerText = create("TextLabel",{
    Size=UDim2.new(1,-68,1,0), Position=UDim2.new(0,10,0,0),
    BackgroundTransparency=1,
    Text="Khoanh tay: chạm góc trên-trái (hoặc kéo)",
    TextColor3=Color3.fromRGB(240,244,255),
    TextXAlignment=Enum.TextXAlignment.Left,
    TextTruncate=Enum.TextTruncate.AtEnd,
    Font=Enum.Font.GothamSemibold, TextSize=11, ZIndex=17,
}, calBanner)
local calCancelBtn = create("TextButton",{
    Name="NutHuyKhoanh", Size=UDim2.new(0,52,0,24),
    Position=UDim2.new(1,-58,0.5,-12),
    BackgroundColor3=Color3.fromRGB(178,62,62),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamBold, TextSize=11,
    Text="Huỷ", ZIndex=17,
}, calBanner)
create("UICorner",{CornerRadius=UDim.new(0,6)},calCancelBtn)

-- ============================================================
-- NÚT TRÒN NỔI (KÉO ĐƯỢC, TRÁNH TAI THỎ IPHONE 12 PRO MAX)
-- ============================================================
local openBtn = create("TextButton",{
    Name="NutMoMenu",
    Size=UDim2.new(0,48,0,48),
    Position=UDim2.new(0, 56, 0.42, 0),
    BackgroundColor3=Color3.fromRGB(24,27,36),
    TextColor3=Color3.fromRGB(242,245,252),
    Font=Enum.Font.GothamBold, TextSize=21,
    Text="♟",
    AutoButtonColor=true, ZIndex=8,
}, screenGui)
create("UICorner",{CornerRadius=UDim.new(1,0)},openBtn)
create("UIStroke",{Color=Color3.fromRGB(82,130,235),Thickness=1.6},openBtn)

-- ============================================================
-- MENU NHỎ GỌN (242x312 — vừa khít iPhone 12 Pro Max ngang/dọc)
-- ============================================================
local PANEL_W, PANEL_H = 242, 312
local POPUP_W, POPUP_H = 264, 146

local panel = create("Frame",{
    Name="KhungMenu",
    Size=UDim2.new(0,PANEL_W,0,PANEL_H),
    Position=UDim2.new(0,56,0,54),
    BackgroundColor3=Color3.fromRGB(20,22,30),
    Visible=false, Active=true, ZIndex=8,
}, screenGui)
create("UICorner",{CornerRadius=UDim.new(0,11)},panel)
create("UIStroke",{Color=Color3.fromRGB(72,82,110),Thickness=1.2},panel)
local panelScale = create("UIScale",{ Scale = 1 }, panel)

local header = create("Frame",{
    Name="ThanhTieuDe", Size=UDim2.new(1,0,0,28),
    BackgroundColor3=Color3.fromRGB(29,33,45),
    BorderSizePixel=0, Active=true,
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,11)},header)
create("Frame",{
    Size=UDim2.new(1,0,0,9), Position=UDim2.new(0,0,1,-9),
    BackgroundColor3=Color3.fromRGB(29,33,45), BorderSizePixel=0,
}, header)
create("TextLabel",{
    Size=UDim2.new(1,-42,1,0), Position=UDim2.new(0,10,0,0),
    BackgroundTransparency=1, Text="ngphu hub v10",
    TextColor3=Color3.fromRGB(245,247,255),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamBold, TextSize=13,
}, header)

local closeBtn = create("TextButton",{
    Name="NutDong", Size=UDim2.new(0,22,0,22),
    Position=UDim2.new(1,-26,0.5,-11),
    BackgroundColor3=Color3.fromRGB(48,53,70),
    TextColor3=Color3.fromRGB(235,238,246),
    Font=Enum.Font.GothamBold, TextSize=12, Text="−",
}, header)
create("UICorner",{CornerRadius=UDim.new(0,6)},closeBtn)

local toggleHintBtn = create("TextButton",{
    Name="NutBatTatGoiY", Size=UDim2.new(1,-16,0,26),
    Position=UDim2.new(0,8,0,34),
    BackgroundColor3=Color3.fromRGB(64,69,86),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamBold, TextSize=11,
    Text="Gợi ý: TẮT",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,7)},toggleHintBtn)

local autoDetectBtn = create("TextButton",{
    Name="NutTuDong", Size=UDim2.new(1,-16,0,22),
    Position=UDim2.new(0,8,0,64),
    BackgroundColor3=Color3.fromRGB(42,152,94),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamSemibold, TextSize=10,
    Text="Đọc lại vùng khoanh: BẬT",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,6)},autoDetectBtn)

create("TextLabel",{
    Size=UDim2.new(1,-16,0,12), Position=UDim2.new(0,8,0,90),
    BackgroundTransparency=1, Text="Độ sâu:",
    TextColor3=Color3.fromRGB(188,195,215),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamSemibold, TextSize=10,
}, panel)

local depthFrame = create("Frame",{
    Size=UDim2.new(1,-16,0,22), Position=UDim2.new(0,8,0,103),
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
    Name="ONhapFEN", Size=UDim2.new(1,-16,0,24),
    Position=UDim2.new(0,8,0,129),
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

local regionRow = create("Frame",{
    Name="HangKhoanhVung", Size=UDim2.new(1,-16,0,28),
    Position=UDim2.new(0,8,0,157),
    BackgroundTransparency=1,
}, panel)
create("UIListLayout",{
    FillDirection=Enum.FillDirection.Horizontal,
    Padding=UDim.new(0,4),
}, regionRow)

local calibrateBtn = create("TextButton",{
    Name="NutCalibrate", Size=UDim2.new(0.68,-2,1,0),
    BackgroundColor3=Color3.fromRGB(62,128,224),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamBold, TextSize=11,
    Text="Khoanh tay bàn cờ",
}, regionRow)
create("UICorner",{CornerRadius=UDim.new(0,6)},calibrateBtn)

local clearRegionBtn = create("TextButton",{
    Name="NutXoaKhung", Size=UDim2.new(0.32,-2,1,0),
    BackgroundColor3=Color3.fromRGB(52,60,82),
    TextColor3=Color3.fromRGB(230,236,248),
    Font=Enum.Font.GothamSemibold, TextSize=10,
    Text="Xoá khung",
}, regionRow)
create("UICorner",{CornerRadius=UDim.new(0,6)},clearRegionBtn)

local analyzeBtn = create("TextButton",{
    Name="NutPhanTich", Size=UDim2.new(1,-16,0,26),
    Position=UDim2.new(0,8,0,189),
    BackgroundColor3=Color3.fromRGB(44,150,98),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamBold, TextSize=11, Text="Phân tích FEN",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,6)},analyzeBtn)

local resultBox = create("Frame",{
    Name="KhungKetQua", Size=UDim2.new(1,-16,0,58),
    Position=UDim2.new(0,8,0,219),
    BackgroundColor3=Color3.fromRGB(29,33,45),
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,7)},resultBox)

local bestMoveLabel = create("TextLabel",{
    Size=UDim2.new(1,-10,0,20), Position=UDim2.new(0,6,0,3),
    BackgroundTransparency=1, Text="Gợi ý: —",
    TextColor3=Color3.fromRGB(140,232,178),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamBold, TextSize=13,
}, resultBox)

local detailLabel = create("TextLabel",{
    Size=UDim2.new(1,-10,0,18), Position=UDim2.new(0,6,0,23),
    BackgroundTransparency=1, Text="Bấm 'Khoanh tay' để chọn bàn cờ",
    TextColor3=Color3.fromRGB(205,212,230),
    TextXAlignment=Enum.TextXAlignment.Left,
    TextWrapped=true,
    Font=Enum.Font.Gotham, TextSize=9,
}, resultBox)

local statsLabel = create("TextLabel",{
    Size=UDim2.new(1,-10,0,14), Position=UDim2.new(0,6,0,41),
    BackgroundTransparency=1, Text="",
    TextColor3=Color3.fromRGB(148,158,182),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.Gotham, TextSize=9,
}, resultBox)

local debugBtn = create("TextButton",{
    Name="NutDebug", Size=UDim2.new(1,-16,0,23),
    Position=UDim2.new(0,8,0,281),
    BackgroundColor3=Color3.fromRGB(42,47,63),
    TextColor3=Color3.fromRGB(208,215,232),
    Font=Enum.Font.GothamSemibold, TextSize=10,
    Text="Quét FEN & tọa độ (debug)",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,6)},debugBtn)

-- ============================================================
-- MENU NHỎ HIỂN THỊ MÃ FEN SAU KHI KHOANH TAY (COPY / DÁN PHÂN TÍCH)
-- ============================================================
local fenPopup = create("Frame",{
    Name="KhungMaFEN",
    Size=UDim2.new(0,POPUP_W,0,POPUP_H),
    Position=UDim2.new(0,56,0.5,-73),
    BackgroundColor3=Color3.fromRGB(20,22,30),
    Visible=false, Active=true, ZIndex=12,
}, screenGui)
create("UICorner",{CornerRadius=UDim.new(0,10)},fenPopup)
create("UIStroke",{Color=Color3.fromRGB(82,130,235),Thickness=1.4},fenPopup)
local popupScale = create("UIScale",{ Scale = 1 }, fenPopup)

local fenPopupHeader = create("Frame",{
    Name="ThanhTieuDeFEN", Size=UDim2.new(1,0,0,26),
    BackgroundColor3=Color3.fromRGB(29,33,45),
    BorderSizePixel=0, Active=true, ZIndex=13,
}, fenPopup)
create("UICorner",{CornerRadius=UDim.new(0,10)},fenPopupHeader)
create("Frame",{
    Size=UDim2.new(1,0,0,8), Position=UDim2.new(0,0,1,-8),
    BackgroundColor3=Color3.fromRGB(29,33,45), BorderSizePixel=0, ZIndex=13,
}, fenPopupHeader)
create("TextLabel",{
    Size=UDim2.new(1,-34,1,0), Position=UDim2.new(0,10,0,0),
    BackgroundTransparency=1, Text="Mã FEN vùng khoanh tay",
    TextColor3=Color3.fromRGB(242,245,255),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamBold, TextSize=11, ZIndex=14,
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
    Size=UDim2.new(1,-16,0,24), Position=UDim2.new(0,8,0,30),
    BackgroundTransparency=1, Text="Đang đọc vùng bàn cờ...",
    TextColor3=Color3.fromRGB(205,212,230),
    TextXAlignment=Enum.TextXAlignment.Left,
    TextWrapped=true,
    Font=Enum.Font.Gotham, TextSize=10, ZIndex=13,
}, fenPopup)

local fenPopupBox = create("TextBox",{
    Name="OMaFEN",
    Size=UDim2.new(1,-16,0,46), Position=UDim2.new(0,8,0,56),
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
    Size=UDim2.new(1,-16,0,28), Position=UDim2.new(0,8,0,110),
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

-- Căn chỉnh kích thước & vị trí ban đầu theo vùng an toàn iPhone 12 Pro Max
local function clampFrameToSafe(frame)
    local sb = getSafeBounds()
    local origin = getScreenOrigin()
    local absPos = frame.AbsolutePosition
    local absSz = frame.AbsoluteSize
    local lx = absPos.X - origin.X
    local ly = absPos.Y - origin.Y
    local nx = math.max(sb.minX, math.min(math.max(sb.minX, sb.maxX - absSz.X), lx))
    local ny = math.max(sb.minY, math.min(math.max(sb.minY, sb.maxY - absSz.Y), ly))
    frame.Position = UDim2.new(0, math.floor(nx + 0.5), 0, math.floor(ny + 0.5))
end

local function applyResponsiveLayout(resetPositions)
    local sb = getSafeBounds()
    local pFit = math.min(1, (sb.h - 4) / PANEL_H, (sb.w - 4) / PANEL_W)
    panelScale.Scale = math.max(0.72, pFit)
    local fFit = math.min(1, (sb.h - 8) / POPUP_H, (sb.w - 8) / POPUP_W)
    popupScale.Scale = math.max(0.78, fFit)

    local bw = math.min(310, math.floor(sb.w - 8))
    calBanner.Size = UDim2.new(0, bw, 0, 34)
    calBanner.Position = UDim2.new(0, math.floor(sb.minX + (sb.w - bw) * 0.5), 0, math.floor(sb.minY + 4))

    if resetPositions then
        local pw = PANEL_W * panelScale.Scale
        local ph = PANEL_H * panelScale.Scale
        openBtn.Position = UDim2.new(0, math.floor(sb.minX + 4), 0, math.floor(sb.minY + (sb.h - 48) * 0.42))
        panel.Position = UDim2.new(0, math.floor(sb.minX + (sb.w - pw) * 0.5), 0, math.floor(sb.minY + (sb.h - ph) * 0.5))
        local fw = POPUP_W * popupScale.Scale
        local fh = POPUP_H * popupScale.Scale
        fenPopup.Position = UDim2.new(0, math.floor(sb.minX + (sb.w - fw) * 0.5), 0, math.floor(sb.minY + (sb.h - fh) * 0.5))
    else
        clampFrameToSafe(openBtn)
        clampFrameToSafe(panel)
        clampFrameToSafe(fenPopup)
    end
end

-- Khai báo trước để depth buttons có thể gọi lại phân tích
local lastValidFEN = nil
local lastValidSource = nil
local doHintFromFEN
local calibrating = false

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
-- PHẦN 3: KÉO DI CHUYỂN (trừ gốc screenGui, không nhảy khi có tai thỏ/TopBar)
-- ============================================================
local function makeDraggable(frame, dragHandle, onTap)
    local dragging, dragStart, startLocalPos, moved = false, nil, nil, false
    dragHandle.InputBegan:Connect(function(input)
        if calibrating then return end
        if input.UserInputType==Enum.UserInputType.MouseButton1 or input.UserInputType==Enum.UserInputType.Touch then
            dragging = true
            moved = false
            dragStart = input.Position
            local origin = getScreenOrigin()
            local absPos = frame.AbsolutePosition
            startLocalPos = Vector2.new(absPos.X - origin.X, absPos.Y - origin.Y)
        end
    end)
    UserInputService.InputChanged:Connect(function(input)
        if not dragging or not startLocalPos then return end
        if calibrating then dragging = false return end
        if input.UserInputType==Enum.UserInputType.MouseMovement or input.UserInputType==Enum.UserInputType.Touch then
            local d = input.Position - dragStart
            if math.abs(d.X) > 4 or math.abs(d.Y) > 4 then moved = true end
            local sb = getSafeBounds()
            local size = frame.AbsoluteSize
            local newX = math.max(sb.minX, math.min(math.max(sb.minX, sb.maxX - size.X), startLocalPos.X + d.X))
            local newY = math.max(sb.minY, math.min(math.max(sb.minY, sb.maxY - size.Y), startLocalPos.Y + d.Y))
            frame.Position = UDim2.new(0, math.floor(newX + 0.5), 0, math.floor(newY + 0.5))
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
    applyResponsiveLayout(false)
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

-- Áp dụng bố cục sau 1 frame để AbsoluteSize/AbsolutePosition chính xác 100% trên iPhone
task.defer(function()
    if screenGui and screenGui.Parent then
        applyResponsiveLayout(true)
    end
end)
pcall(function()
    screenGui:GetPropertyChangedSignal("AbsoluteSize"):Connect(function()
        applyResponsiveLayout(false)
    end)
end)
pcall(function()
    local cam = workspace and workspace.CurrentCamera
    if cam then
        cam:GetPropertyChangedSignal("ViewportSize"):Connect(function()
            applyResponsiveLayout(false)
        end)
    end
end)

-- ============================================================
-- PHẦN 4: ĐỌC BÀN CỜ ĐA TẦNG (Game FEN -> GUI / SpriteLearner trong vùng khoanh tay -> OCR)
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

local function getOwnerScreenGui(inst)
    local cur = inst
    while cur do
        if cur:IsA("ScreenGui") then return cur end
        cur = cur.Parent
    end
    return nil
end

-- Chuyển AbsolutePosition (CoreUISafeInsets) của bất kỳ GuiObject nào sang tọa độ local của screenGui
local function toScreenPos(guiObj)
    local pos = guiObj.AbsolutePosition
    local origin = getScreenOrigin()
    return Vector2.new(pos.X - origin.X, pos.Y - origin.Y)
end

-- Chuyển UserInputService input.Position (CoreUISafeInsets) sang tọa độ local của screenGui
local function inputToScreenPos(pos)
    local origin = getScreenOrigin()
    return Vector2.new(pos.X - origin.X, pos.Y - origin.Y)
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
    if cleanFen and ChessHintEngine.parseFEN(cleanFen, true) then
        return cleanFen
    end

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
                            if clean and ChessHintEngine.parseFEN(clean, true) then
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
                            if clean and ChessHintEngine.parseFEN(clean, true) then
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
                                if clean and ChessHintEngine.parseFEN(clean, true) then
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

-- ---------- TẦNG 2: ĐỌC BÀN CỜ 2D GUI & TỰ KHOANH VÙNG TRỰC TIẾP TRONG PLAYERGUI ----------
local UNICODE_TO_PIECE = {
    ["♙"]=1, ["♘"]=2, ["♗"]=3, ["♖"]=4, ["♕"]=5, ["♔"]=6,
    ["♟"]=-1,["♞"]=-2,["♝"]=-3,["♜"]=-4,["♛"]=-5,["♚"]=-6,
}
local PIECE_WORD_EXACT = {
    pawn=1, knight=2, bishop=3, rook=4, queen=5, king=6,
    tot=1, ma=2, tuong=3, xe=4, hau=5, vua=6,
}
local SINGLE_PIECE_CODE = {
    P=1,N=2,B=3,R=4,Q=5,K=6,
    p=-1,n=-2,b=-3,r=-4,q=-5,k=-6,
}
local SHORT_PIECE_MAP = {p=1, n=2, b=3, r=4, q=5, k=6}

local IGNORE_NAME_TOKENS = {
    avatar=true, profile=true, eval=true, evalbar=true, chat=true,
    clock=true, timer=true, coord=true, coords=true, coordinate=true,
    notation=true, captured=true, taken=true, graveyard=true,
    history=true, movehistory=true, scoreboard=true, badge=true,
}

-- Tách token theo dấu phân cách VÀ camelCase (vd "WhiteKnight_Img" -> {"white","knight","img"})
local function splitTokens(str)
    local spaced = tostring(str or ""):gsub("(%l)(%u)", "%1 %2"):gsub("(%u+)(%u%l)", "%1 %2")
    local tokens = {}
    for tok in spaced:lower():gmatch("[a-z]+") do
        tokens[#tokens+1] = tok
    end
    return tokens
end

local function isIgnoredUiName(name)
    local toks = splitTokens(name)
    for i = 1, #toks do
        if IGNORE_NAME_TOKENS[toks[i]] then return true end
    end
    return false
end

local function parsePieceColorString(str)
    if type(str) ~= "string" then return nil end
    local l = str:match("^%s*(.-)%s*$"):lower():gsub("Ắ","ắ"):gsub("Đ","đ")
    if l == "w" or l == "white" or l == "light" or l == "trang" or l == "trắng" or l == "1" or l == "true" then return 1 end
    if l == "b" or l == "black" or l == "dark" or l == "den" or l == "đen" or l == "-1" or l == "2" or l == "false" then return -1 end
    return nil
end

local function isAnyRobloxImageUri(img)
    if type(img) ~= "string" or img == "" then return false end
    local l = img:lower()
    return (l:find("rbxassetid://", 1, true) ~= nil)
        or (l:find("rbxthumb://", 1, true) ~= nil)
        or (l:find("roblox.com/asset", 1, true) ~= nil)
        or (l:find("rbxasset://", 1, true) ~= nil)
end

local function detectColorFromParentChain(inst)
    local cur = inst and inst.Parent
    for _ = 1, 3 do
        if not cur then break end
        local toks = splitTokens(cur.Name)
        for i = 1, #toks do
            local t = toks[i]
            if t == "white" or t == "light" or t == "trang" then return 1 end
            if t == "black" or t == "dark" or t == "den" then return -1 end
        end
        cur = cur.Parent
    end
    return nil
end

local function detectColorFromVisualTint(inst)
    if inst:IsA("ImageLabel") or inst:IsA("ImageButton") then
        local ok, c = pcall(function() return inst.ImageColor3 end)
        if ok and typeof(c) == "Color3" then
            local lum = 0.299*c.R + 0.587*c.G + 0.114*c.B
            if lum >= 0.72 then return 1
            elseif lum <= 0.36 then return -1 end
        end
    elseif inst:IsA("TextLabel") or inst:IsA("TextButton") then
        local ok, c = pcall(function() return inst.TextColor3 end)
        if ok and typeof(c) == "Color3" then
            local lum = 0.299*c.R + 0.587*c.G + 0.114*c.B
            if lum >= 0.72 then return 1
            elseif lum <= 0.36 then return -1 end
        end
    end
    return nil
end

-- Phân tích chuỗi quân cờ an toàn (khớp ranh giới từ, KHÔNG khớp "ma" trong "image" hay "xe" trong "pixel")
-- Trả về: (pieceValue, kind, bareType)
local function parsePieceString(str, allowSingleChar, allowCompactTwo)
    if type(str) ~= "string" or str == "" then return nil, nil, nil end
    if UNICODE_TO_PIECE[str] then return UNICODE_TO_PIECE[str], "unicode", nil end
    for sym, p in pairs(UNICODE_TO_PIECE) do
        if str:find(sym, 1, true) then return p, "unicode", nil end
    end
    local trimmed = str:match("^%s*(.-)%s*$")
    if trimmed == "" or #trimmed > 64 then return nil, nil, nil end

    -- Ký tự đơn (P,N,B,R,Q,K,p,n,b,r,q,k) chỉ cho phép khi được bật rõ ràng
    if allowSingleChar and #trimmed == 1 and SINGLE_PIECE_CODE[trimmed] then
        return SINGLE_PIECE_CODE[trimmed], "char", nil
    end

    -- Bỏ số thứ tự cuối tên (vd "wP1", "bN_2", "WhitePawn3", "wp1" -> "wP", "bN", "WhitePawn", "wp")
    local noDigits = trimmed:gsub("[_%-%s]*%d+$", "")
    if noDigits == "" then noDigits = trimmed end

    -- Dạng ngắn gọn: wP, bK, WP, bk, w_p, Pw, Kb, wP1, bN2...
    if allowCompactTwo ~= false then
        local c1, p1 = noDigits:match("^([wbWB])[_%-]?([pnbrqkPNBRQK])$")
        if c1 and p1 then
            local ptype = SHORT_PIECE_MAP[p1:lower()]
            if ptype then
                if noDigits == "bb" and not allowSingleChar then
                    return nil, nil, nil
                end
                local color = (c1:lower() == "w") and 1 or -1
                return color * ptype, "name", nil
            end
        end
        local p2, c2 = noDigits:match("^([pnbrqkPNBRQK])[_%-]?([wbWB])$")
        if p2 and c2 and #noDigits <= 3 then
            local ptype = SHORT_PIECE_MAP[p2:lower()]
            if ptype then
                if noDigits == "bb" and not allowSingleChar then
                    return nil, nil, nil
                end
                local color = (c2:lower() == "w") and 1 or -1
                return color * ptype, "name", nil
            end
        end
    end

    -- Khớp chính xác theo ranh giới token (chặn lỗi "ma" trong "image", "xe" trong "pixel", "tot" trong "total")
    local tokens = splitTokens(noDigits)
    local color, ptype = nil, nil
    for i = 1, #tokens do
        local t = tokens[i]
        if t == "white" or t == "light" or t == "trang" or (t == "w" and #tokens >= 2) then
            color = 1
        elseif t == "black" or t == "dark" or t == "den" or (t == "b" and #tokens >= 2) then
            color = -1
        elseif PIECE_WORD_EXACT[t] then
            ptype = PIECE_WORD_EXACT[t]
        end
    end
    if color and ptype then
        return color * ptype, "name", nil
    end
    if ptype then
        return nil, nil, ptype
    end
    return nil, nil, nil
end

local function isTextVisiblyRendered(inst)
    local ok, tr = pcall(function() return inst.TextTransparency end)
    if ok and type(tr) == "number" and tr >= 0.98 then return false end
    return true
end

local function isImageVisiblyRendered(inst)
    local okImg, img = pcall(function() return inst.Image end)
    if not okImg or type(img) ~= "string" or img == "" then return false end
    local okTr, tr = pcall(function() return inst.ImageTransparency end)
    if okTr and type(tr) == "number" and tr >= 0.96 then return false end
    return true
end

local function detectPieceFromAttributes(inst)
    local attrs = safeGetAttributes(inst)
    if not attrs then return nil, nil end
    local attrType, attrColor = nil, nil
    for k, v in pairs(attrs) do
        local kl = tostring(k):lower()
        if type(v) == "string" then
            if kl == "piece" or kl == "piececode" or kl == "fenchar" or kl == "symbol" or kl == "code" or kl == "piecename" then
                local p, _, bare = parsePieceString(v, true, true)
                if p then return p, "attr" end
                if bare then attrType = bare end
                attrType = PIECE_WORD_EXACT[v:lower()] or attrType
            elseif kl == "type" or kl == "kind" or kl == "role" or kl == "piecetype" then
                local vl = v:lower()
                attrType = PIECE_WORD_EXACT[vl] or SHORT_PIECE_MAP[vl] or attrType
            elseif kl == "color" or kl == "side" or kl == "team" or kl == "piececolor" or kl == "owner" then
                attrColor = parsePieceColorString(v) or attrColor
            end
        elseif type(v) == "number" then
            if (kl == "piece" or kl == "piececode") and v >= -6 and v <= 6 and v ~= 0 and math.floor(v) == v then
                return v, "attr"
            elseif (kl == "type" or kl == "piecetype") and v >= 1 and v <= 6 and math.floor(v) == v then
                attrType = v
            elseif (kl == "color" or kl == "side" or kl == "team") and (v == 1 or v == -1) then
                attrColor = v
            end
        elseif type(v) == "boolean" then
            if kl == "iswhite" or kl == "white" then
                attrColor = v and 1 or -1
            elseif kl == "isblack" or kl == "black" then
                attrColor = v and -1 or 1
            end
        end
    end
    if attrType and attrColor then return attrColor * attrType, "attr" end
    return nil, nil
end

local function detectPieceFromChildValues(inst)
    local okC, children = pcall(function() return inst:GetChildren() end)
    if not okC or type(children) ~= "table" then return nil, nil end
    local vType, vColor = nil, nil
    for i = 1, #children do
        local ch = children[i]
        local nl = ch.Name:lower()
        if ch:IsA("StringValue") then
            local okV, val = pcall(function() return ch.Value end)
            if okV and type(val) == "string" and val ~= "" then
                if nl == "piece" or nl == "piececode" or nl == "fenchar" or nl == "symbol" or nl == "piecename" then
                    local p, _, bare = parsePieceString(val, true, true)
                    if p then return p, "value" end
                    if bare then vType = bare end
                    vType = PIECE_WORD_EXACT[val:lower()] or vType
                elseif nl == "type" or nl == "piecetype" or nl == "kind" or nl == "role" then
                    local vl = val:lower()
                    vType = PIECE_WORD_EXACT[vl] or SHORT_PIECE_MAP[vl] or vType
                elseif nl == "color" or nl == "side" or nl == "team" or nl == "piececolor" or nl == "owner" then
                    vColor = parsePieceColorString(val) or vColor
                end
            end
        elseif ch:IsA("IntValue") or ch:IsA("NumberValue") then
            local okV, val = pcall(function() return ch.Value end)
            if okV and type(val) == "number" and math.floor(val) == val then
                if (nl == "piece" or nl == "piececode") and val >= -6 and val <= 6 and val ~= 0 then
                    return val, "value"
                elseif (nl == "type" or nl == "piecetype") and val >= 1 and val <= 6 then
                    vType = val
                elseif (nl == "color" or nl == "side" or nl == "team") and (val == 1 or val == -1) then
                    vColor = val
                end
            end
        elseif ch:IsA("BoolValue") then
            local okV, val = pcall(function() return ch.Value end)
            if okV and type(val) == "boolean" then
                if nl == "iswhite" or nl == "white" then
                    vColor = val and 1 or -1
                elseif nl == "isblack" or nl == "black" then
                    vColor = val and -1 or 1
                end
            end
        end
    end
    if vType and vColor then return vColor * vType, "value" end
    return nil, nil
end

-- opts = { inSquare=bool, allowSingleChar=bool }
-- Trả về: (pieceValue, sourceKind)
local function detectPieceOnInstance(inst, opts)
    if not inst or isOwnGui(inst) then return nil, nil end
    if inst:IsA("GuiObject") and not inst.Visible then return nil, nil end
    if isIgnoredUiName(inst.Name) then return nil, nil end
    opts = opts or {}
    local allowSingle = opts.allowSingleChar == true
    local allowCompact = opts.inSquare == true or allowSingle

    -- 1. Attributes rõ ràng trên instance
    local pa, ka = detectPieceFromAttributes(inst)
    if pa then return pa, ka end

    -- 2. StringValue / IntValue / BoolValue con trực tiếp
    local pv, kv = detectPieceFromChildValues(inst)
    if pv then return pv, kv end

    -- 3. TextLabel / TextButton (unicode luôn nhận; ký tự đơn chỉ nhận khi allowSingle)
    if (inst:IsA("TextLabel") or inst:IsA("TextButton")) and isTextVisiblyRendered(inst) then
        local ok, txt = pcall(function() return inst.Text end)
        if ok and type(txt) == "string" and txt ~= "" then
            local trimmed = txt:match("^%s*(.-)%s*$")
            local isCoordText = (#trimmed == 1) and (trimmed:match("^[1-8a-h]$") ~= nil)
            local canSingle = allowSingle and (not isCoordText or inst.Name:lower():find("piece"))
            if trimmed ~= "b" or inst.Name:lower():find("piece") or inst.Name:lower():find("bishop") then
                local p, k, bare = parsePieceString(trimmed, canSingle, allowCompact)
                if p then return p, k end
                if bare then
                    local c = detectColorFromParentChain(inst) or detectColorFromVisualTint(inst)
                    if c then return c * bare, "name" end
                end
            end
        end
    end

    -- 4. Tên instance (token-based; nếu chỉ có loại quân thì tìm màu ở folder cha hoặc tint màu)
    local pName, kName, bareName = parsePieceString(inst.Name, false, allowCompact)
    if pName then return pName, kName end
    if bareName and (opts.inSquare or inst:IsA("ImageLabel") or inst:IsA("ImageButton")) then
        local c = detectColorFromParentChain(inst) or (opts.inSquare and detectColorFromVisualTint(inst) or nil)
        if c then return c * bareName, "name" end
    end

    -- 5. Image URL/path (nếu không phải asset ID số thuần)
    if (inst:IsA("ImageLabel") or inst:IsA("ImageButton")) and isImageVisiblyRendered(inst) then
        local ok, img = pcall(function() return inst.Image end)
        if ok and type(img) == "string" and img ~= "" and not isAnyRobloxImageUri(img) then
            local pImg = parsePieceString(img, false, false)
            if pImg then return pImg, "image" end
        end
    end
    return nil, nil
end

local function parseSquareCoord(name)
    if type(name) ~= "string" then return nil, nil end
    local l = name:lower()
    local fCh, rCh = l:match("^([a-h])([1-8])$")
    if not fCh then fCh, rCh = l:match("square[_%-]?([a-h])([1-8])$") end
    if not fCh then fCh, rCh = l:match("tile[_%-]?([a-h])([1-8])$") end
    if not fCh then fCh, rCh = l:match("cell[_%-]?([a-h])([1-8])$") end
    if not fCh then fCh, rCh = l:match("^sq[_%-]?([a-h])([1-8])$") end
    if fCh and rCh then
        return string.byte(fCh) - string.byte("a") + 1, tonumber(rCh)
    end
    return nil, nil
end

-- Trả về: (turn, myColor) — turn = 1 (Trắng) / -1 (Đen) / nil
local function detectGuiTurn()
    local pgui = localPlayer and localPlayer:FindFirstChild("PlayerGui")
    if not pgui then return nil, nil end
    local myColor = nil
    local turnHint = nil
    local explicitTurn = nil
    local myNameLower = (localPlayer and localPlayer.Name) and localPlayer.Name:lower() or nil
    local okDesc, descs = pcall(function() return pgui:GetDescendants() end)
    if not okDesc or type(descs) ~= "table" then return nil, nil end
    for _, d in ipairs(descs) do
        if not isOwnGui(d) and (d:IsA("TextLabel") or d:IsA("TextButton")) and isInstanceVisible(d) then
            local okT, txt = pcall(function() return d.Text end)
            if okT and type(txt) == "string" and #txt > 0 and #txt <= 56 then
                local l = txt:lower():gsub("Ắ","ắ"):gsub("Đ","đ"):gsub("ƯỢ","ượ"):gsub("Ư","ư"):gsub("Ạ","ạ"):gsub("Ố","ố"):gsub("Ủ","ủ"):gsub("Ệ","ệ"):gsub("Ì","ì")
                if not myColor then
                    local hasWhite = l:find("trắng", 1, true) or l:find("white", 1, true)
                    local hasBlack = l:find("đen", 1, true) or l:find("black", 1, true)
                    local isMeTag = l:find("·", 1, true) or l:find("•", 1, true) or l:find("bạn", 1, true) or l:find("you", 1, true) or (myNameLower and l:find(myNameLower, 1, true))
                    if isMeTag and hasWhite and not hasBlack then
                        myColor = 1
                    elseif isMeTag and hasBlack and not hasWhite then
                        myColor = -1
                    end
                end
                if l:find("lượt đi của bạn", 1, true) or l:find("your turn", 1, true) or l:find("lượt của bạn", 1, true) then
                    turnHint = "me"
                elseif l:find("lượt đối thủ", 1, true) or l:find("opponent's turn", 1, true) or l:find("opponent turn", 1, true) then
                    turnHint = "opp"
                elseif l:find("lượt trắng", 1, true) or l:find("lượt: trắng", 1, true) or l:find("white's turn", 1, true) or l:find("white to move", 1, true) then
                    explicitTurn = 1
                elseif l:find("lượt đen", 1, true) or l:find("lượt: đen", 1, true) or l:find("black's turn", 1, true) or l:find("black to move", 1, true) then
                    explicitTurn = -1
                end
            end
        end
    end
    if explicitTurn then return explicitTurn, myColor end
    if turnHint == "me" then return (myColor or 1), myColor end
    if turnHint == "opp" then return -(myColor or 1), myColor end
    return myColor, myColor
end

local GuiBoard = {
    cachedInfo = nil,
    lastFullScan = 0,
    lastReadSummary = nil,
    lastError = nil,
}

local function computeTilesBoundingRect(tiles)
    local minX, minY, maxX, maxY = math.huge, math.huge, -math.huge, -math.huge
    for i = 1, #tiles do
        local t = tiles[i]
        local p = toScreenPos(t)
        local sz = t.AbsoluteSize
        if p.X < minX then minX = p.X end
        if p.Y < minY then minY = p.Y end
        if p.X + sz.X > maxX then maxX = p.X + sz.X end
        if p.Y + sz.Y > maxY then maxY = p.Y + sz.Y end
    end
    if minX == math.huge then return nil end
    local w, h = maxX - minX, maxY - minY
    if w < 80 or h < 80 then return nil end
    return { x = minX, y = minY, w = w, h = h }
end

local function colorDist(c1, c2)
    return math.abs(c1.R - c2.R) + math.abs(c1.G - c2.G) + math.abs(c1.B - c2.B)
end

-- Tính điểm bàn cờ caro (0..1) từ lưới 8x8 ô
local function computeCheckerScore(gridRows)
    local cEven, cOdd = nil, nil
    local okCount, total = 0, 0
    for r = 1, 8 do
        for c = 1, 8 do
            local tile = gridRows[r] and gridRows[r][c]
            if tile then
                local okBg, bg = pcall(function() return tile.BackgroundColor3 end)
                local okTr, tr = pcall(function() return tile.BackgroundTransparency end)
                if okBg and typeof(bg) == "Color3" and ((not okTr) or tr < 0.9) then
                    total = total + 1
                    if ((r + c) % 2) == 0 then
                        if not cEven then cEven = bg end
                        if colorDist(bg, cEven) < 0.16 then okCount = okCount + 1 end
                    else
                        if not cOdd then cOdd = bg end
                        if colorDist(bg, cOdd) < 0.16 then okCount = okCount + 1 end
                    end
                end
            end
        end
    end
    if total < 32 or (not cEven) or (not cOdd) then return 0 end
    if colorDist(cEven, cOdd) < 0.12 then return 0.1 end
    return okCount / total
end

-- Sắp xếp 64 ô thành lưới 8x8 (row 1 = trên cùng, col 1 = trái cùng)
local function sortTilesToGrid(tiles)
    if #tiles ~= 64 then return nil, nil end
    local sorted = {}
    for i = 1, 64 do sorted[i] = tiles[i] end
    local avgH = 0
    for i = 1, 64 do avgH = avgH + sorted[i].AbsoluteSize.Y end
    avgH = avgH / 64

    table.sort(sorted, function(a, b)
        local pa, pb = toScreenPos(a), toScreenPos(b)
        if math.abs(pa.Y - pb.Y) > avgH * 0.35 then
            return pa.Y < pb.Y
        end
        return pa.X < pb.X
    end)

    local rows = {}
    for r = 1, 8 do
        rows[r] = {}
        local baseY = toScreenPos(sorted[(r-1)*8 + 1]).Y
        for c = 1, 8 do
            local t = sorted[(r-1)*8 + c]
            local pt = toScreenPos(t)
            if math.abs(pt.Y - baseY) > avgH * 0.45 then
                return nil, nil
            end
            rows[r][c] = t
        end
        table.sort(rows[r], function(a, b)
            return toScreenPos(a).X < toScreenPos(b).X
        end)
    end

    local rect = computeTilesBoundingRect(sorted)
    if not rect then return nil, nil end
    local aspect = rect.w / math.max(1, rect.h)
    if aspect < 0.80 or aspect > 1.25 then return nil, nil end

    -- Đảm bảo các hàng/cột không bị chồng lấn
    local cellW, cellH = rect.w / 8, rect.h / 8
    for r = 1, 8 do
        for c = 1, 7 do
            local x1 = toScreenPos(rows[r][c]).X
            local x2 = toScreenPos(rows[r][c+1]).X
            if (x2 - x1) < cellW * 0.45 then return nil, nil end
        end
    end
    for c = 1, 8 do
        for r = 1, 7 do
            local y1 = toScreenPos(rows[r][c]).Y
            local y2 = toScreenPos(rows[r+1][c]).Y
            if (y2 - y1) < cellH * 0.45 then return nil, nil end
        end
    end

    return rows, rect
end

local function isSquareishGui(ch, minSize)
    if not ch:IsA("GuiObject") or not ch.Visible then return false end
    local sz = ch.AbsoluteSize
    if sz.X < (minSize or 14) or sz.Y < (minSize or 14) then return false end
    return math.abs(sz.X - sz.Y) <= math.max(sz.X, sz.Y) * 0.25
end

-- Lấy cụm đúng 64 ô hình vuông cùng kích thước (bỏ qua label/highlight/overlay trộn lẫn)
local function pickExact64Cluster(guiList)
    if #guiList == 64 then return guiList end
    if #guiList < 64 then return nil end
    local clusters = {}
    for i = 1, #guiList do
        local ch = guiList[i]
        local sz = ch.AbsoluteSize
        local placed = false
        for j = 1, #clusters do
            local cl = clusters[j]
            local tol = math.max(6, math.max(cl.w, cl.h) * 0.16)
            if math.abs(sz.X - cl.w) <= tol and math.abs(sz.Y - cl.h) <= tol then
                cl.items[#cl.items+1] = ch
                placed = true
                break
            end
        end
        if not placed then
            clusters[#clusters+1] = { w = sz.X, h = sz.Y, items = { ch } }
        end
    end
    local best = nil
    for i = 1, #clusters do
        local cl = clusters[i]
        if #cl.items == 64 then
            if (not best) or (cl.w * cl.h > best.w * best.h) then
                best = cl
            end
        end
    end
    return best and best.items or nil
end

local function collectGridSquares(container)
    local okC, children = pcall(function() return container:GetChildren() end)
    if not okC or type(children) ~= "table" then return nil end

    -- Cách 1: 8 row container, mỗi row có 8 ô hình vuông
    local rowFrames = {}
    for i = 1, #children do
        local ch = children[i]
        if ch:IsA("GuiObject") and ch.Visible then
            local okRC, rKids = pcall(function() return ch:GetChildren() end)
            if okRC and type(rKids) == "table" then
                local rSq = {}
                for j = 1, #rKids do
                    if isSquareishGui(rKids[j], 14) then
                        rSq[#rSq+1] = rKids[j]
                    end
                end
                if #rSq == 8 then
                    rowFrames[#rowFrames+1] = { frame = ch, tiles = rSq }
                end
            end
        end
    end
    if #rowFrames == 8 then
        local allTiles = {}
        local namedMap, namedCount = {}, 0
        for r = 1, 8 do
            for c = 1, 8 do
                local t = rowFrames[r].tiles[c]
                allTiles[#allTiles+1] = t
                local f, rk = parseSquareCoord(t.Name)
                if f and rk and not namedMap[(rk-1)*8+f] then
                    namedMap[(rk-1)*8+f] = t
                    namedCount = namedCount + 1
                end
            end
        end
        local gridRows, rect = sortTilesToGrid(allTiles)
        if gridRows and rect then
            local isVisualFlipped = false
            if namedCount == 64 then
                local a1, h8 = namedMap[1], namedMap[64]
                if toScreenPos(a1).Y < toScreenPos(h8).Y then isVisualFlipped = true end
            end
            return {
                container = container,
                tiles = allTiles,
                gridRows = gridRows,
                namedMap = (namedCount == 64) and namedMap or nil,
                named = (namedCount == 64),
                rect = rect,
                cellW = rect.w / 8,
                cellH = rect.h / 8,
                checkerScore = computeCheckerScore(gridRows),
                isVisualFlipped = isVisualFlipped,
                layoutKind = "8x8-rows",
            }
        end
    end

    -- Cách 2: các ô hình vuông trực tiếp trong container
    local guiChildren = {}
    for _, ch in ipairs(children) do
        if isSquareishGui(ch, 14) then
            guiChildren[#guiChildren+1] = ch
        end
    end
    if #guiChildren < 64 then return nil end

    -- Ưu tiên tên ô a1..h8 (kể cả khi container có thêm label/highlight phụ)
    local namedMap, namedTiles, namedCount = {}, {}, 0
    for _, ch in ipairs(guiChildren) do
        local f, r = parseSquareCoord(ch.Name)
        if f and r and not namedMap[(r-1)*8+f] then
            namedMap[(r-1)*8+f] = ch
            namedTiles[#namedTiles+1] = ch
            namedCount = namedCount + 1
        end
    end
    if namedCount == 64 then
        local gridRows, rect = sortTilesToGrid(namedTiles)
        if gridRows and rect then
            local a1, h8 = namedMap[1], namedMap[64]
            local isVisualFlipped = (toScreenPos(a1).Y < toScreenPos(h8).Y)
            return {
                container = container,
                tiles = namedTiles,
                gridRows = gridRows,
                namedMap = namedMap,
                named = true,
                rect = rect,
                cellW = rect.w / 8,
                cellH = rect.h / 8,
                checkerScore = computeCheckerScore(gridRows),
                isVisualFlipped = isVisualFlipped,
                layoutKind = "named-64",
            }
        end
    end

    -- Cách 3: cụm đúng 64 ô cùng kích thước
    local cluster = pickExact64Cluster(guiChildren)
    if cluster then
        local gridRows, rect = sortTilesToGrid(cluster)
        if gridRows and rect then
            return {
                container = container,
                tiles = cluster,
                gridRows = gridRows,
                namedMap = nil,
                named = false,
                rect = rect,
                cellW = rect.w / 8,
                cellH = rect.h / 8,
                checkerScore = computeCheckerScore(gridRows),
                isVisualFlipped = false,
                layoutKind = "grid-64",
            }
        end
    end

    return nil
end

-- (Đã xoá tự động khoanh vùng — chỉ đọc GUI/SpriteLearner bên trong vùng khoanh tay OCR.boardRect)

-- Phát hiện bàn cờ có đang bị lật (góc nhìn Đen) dựa trên nhãn 1..8 / a..h, phân bố quân và màu người chơi
local function detectBoardFlip(rect, rawGrid, myColor)
    local pgui = localPlayer and localPlayer:FindFirstChild("PlayerGui")
    if pgui and rect then
        local okD, descs = pcall(function() return pgui:GetDescendants() end)
        if okD and type(descs) == "table" then
            local padX = rect.w * 0.14
            local padY = rect.h * 0.14
            local yRank1, yRank8 = nil, nil
            local xFileA, xFileH = nil, nil
            for _, d in ipairs(descs) do
                if not isOwnGui(d) and d:IsA("TextLabel") and isInstanceVisible(d) and isTextVisiblyRendered(d) then
                    local okT, txt = pcall(function() return d.Text end)
                    if okT and type(txt) == "string" then
                        local t = txt:match("^%s*(.-)%s*$"):lower()
                        if #t == 1 and (t == "1" or t == "8" or t == "a" or t == "h") then
                            local pos = toScreenPos(d)
                            local sz = d.AbsoluteSize
                            local cx, cy = pos.X + sz.X * 0.5, pos.Y + sz.Y * 0.5
                            if sz.X <= rect.w * 0.12 and sz.Y <= rect.h * 0.12
                                and cx >= rect.x - padX and cx <= rect.x + rect.w + padX
                                and cy >= rect.y - padY and cy <= rect.y + rect.h + padY then
                                if t == "1" and cx < rect.x + rect.w * 0.35 then yRank1 = cy
                                elseif t == "8" and cx < rect.x + rect.w * 0.35 then yRank8 = cy
                                elseif t == "a" and cy > rect.y + rect.h * 0.65 then xFileA = cx
                                elseif t == "h" and cy > rect.y + rect.h * 0.65 then xFileH = cx end
                            end
                        end
                    end
                end
            end
            if yRank1 and yRank8 and math.abs(yRank1 - yRank8) > rect.h * 0.4 then
                return yRank1 < yRank8
            end
            if xFileA and xFileH and math.abs(xFileA - xFileH) > rect.w * 0.4 then
                return xFileH < xFileA
            end
        end
    end

    -- Kiểm tra phân bố màu quân giữa 2 hàng trên và 2 hàng dưới
    if rawGrid then
        local topW, topB, botW, botB = 0, 0, 0, 0
        for r = 1, 2 do
            for c = 1, 8 do
                local p = rawGrid[r][c]
                if p and p > 0 then topW = topW + 1 elseif p and p < 0 then topB = topB + 1 end
            end
        end
        for r = 7, 8 do
            for c = 1, 8 do
                local p = rawGrid[r][c]
                if p and p > 0 then botW = botW + 1 elseif p and p < 0 then botB = botB + 1 end
            end
        end
        local normalScore = (topB + botW) - (topW + botB)
        if normalScore >= 3 then return false end
        if normalScore <= -3 then return true end
    end

    if myColor == -1 then return true end
    return false
end

local function findPieceInSquare(sqInst, allowSingleChar)
    local p, k = detectPieceOnInstance(sqInst, { inSquare = true, allowSingleChar = allowSingleChar })
    if p then return p, k, false end
    local hasOpaqueAssetImg = false
    local okD, descs = pcall(function() return sqInst:GetDescendants() end)
    if okD and type(descs) == "table" then
        for _, d in ipairs(descs) do
            if not isOwnGui(d) and (not (d:IsA("GuiObject") and not d.Visible)) then
                if (d:IsA("ImageLabel") or d:IsA("ImageButton")) and isImageVisiblyRendered(d) then
                    local okI, img = pcall(function() return d.Image end)
                    if okI and type(img) == "string" and isAnyRobloxImageUri(img) then
                        hasOpaqueAssetImg = true
                    end
                end
                local dp, dk = detectPieceOnInstance(d, { inSquare = true, allowSingleChar = allowSingleChar })
                if dp then return dp, dk, hasOpaqueAssetImg end
            end
        end
    end
    return 0, nil, hasOpaqueAssetImg
end

-- ---------- TỰ HỌC 12 LOẠI QUÂN TỪ ẢNH / VIEWPORT / FONT (Vua luôn neo ở cột e: e1/e8) ----------
local SpriteLearner = {
    map = nil,         -- { [sig] = pieceCode (-6..6) }
    baseMap = nil,     -- { [baseSig] = pieceCode } dùng khớp khi quân trên ô vàng bị ám màu nhẹ
    learnedCount = 0,
    isFlipped = false,
    failStreak = 0,
    lastFoundCount = 0,
    lastUniqueCount = 0,
    lastDebugKind = "none",
    lastSamples = {},
}

local function resetSpriteLearner()
    SpriteLearner.map = nil
    SpriteLearner.baseMap = nil
    SpriteLearner.learnedCount = 0
    SpriteLearner.isFlipped = false
    SpriteLearner.failStreak = 0
end

local function normalizeAssetId(img)
    if type(img) ~= "string" then return "" end
    local s = img:match("^%s*(.-)%s*$")
    local id = s:match("rbxassetid://(%d+)") or s:match("[?&]id=(%d+)")
    if id then return "id:" .. id end
    return s
end

local function getSpriteBaseSig(imgObj)
    local okImg, img = pcall(function() return imgObj.Image end)
    if not okImg or type(img) ~= "string" or img == "" then return nil end
    local ox, oy, sx, sy = 0, 0, 0, 0
    local okRo, ro = pcall(function() return imgObj.ImageRectOffset end)
    if okRo and ro then ox, oy = math.floor(ro.X + 0.5), math.floor(ro.Y + 0.5) end
    local okRs, rs = pcall(function() return imgObj.ImageRectSize end)
    if okRs and rs then sx, sy = math.floor(rs.X + 0.5), math.floor(rs.Y + 0.5) end
    return string.format("%s@%d,%d,%d,%d", normalizeAssetId(img), ox, oy, sx, sy)
end

local function getVisualColorTag(inst)
    local r, g, b = 1, 1, 1
    if inst:IsA("ImageLabel") or inst:IsA("ImageButton") then
        local okC, col = pcall(function() return inst.ImageColor3 end)
        if okC and typeof(col) == "Color3" then r, g, b = col.R, col.G, col.B end
    elseif inst:IsA("TextLabel") or inst:IsA("TextButton") then
        local okC, col = pcall(function() return inst.TextColor3 end)
        if okC and typeof(col) == "Color3" then r, g, b = col.R, col.G, col.B end
    end
    -- Áp dụng UIGradient nếu game nhuộm quân trắng/đen bằng gradient
    local okG, grad = pcall(function() return inst:FindFirstChildOfClass("UIGradient") end)
    if okG and grad and grad.Enabled then
        local okK, kps = pcall(function() return grad.Color.Keypoints end)
        if okK and type(kps) == "table" and #kps > 0 then
            local c1, c2 = kps[1].Value, kps[#kps].Value
            r = r * (c1.R + c2.R) * 0.5
            g = g * (c1.G + c2.G) * 0.5
            b = b * (c1.B + c2.B) * 0.5
        end
    end
    -- Áp dụng CanvasGroup.GroupColor3 ở cha gần nhất (tối đa 2 tầng)
    local cur = inst.Parent
    for _ = 1, 2 do
        if not cur then break end
        if cur:IsA("CanvasGroup") then
            local okGC, gc = pcall(function() return cur.GroupColor3 end)
            if okGC and typeof(gc) == "Color3" then
                r, g, b = r * gc.R, g * gc.G, b * gc.B
            end
            break
        end
        cur = cur.Parent
    end
    -- Làm tròn bước 0.25 để chịu được ám màu vàng nhẹ trên ô vừa đi nhưng vẫn tách rõ Trắng/Đen
    return string.format("%d,%d,%d",
        math.floor(r * 4 + 0.5),
        math.floor(g * 4 + 0.5),
        math.floor(b * 4 + 0.5))
end

local function getSpriteSignature(imgObj)
    if not isImageVisiblyRendered(imgObj) then return nil, nil end
    local base = getSpriteBaseSig(imgObj)
    if not base then return nil, nil end
    return base .. "|" .. getVisualColorTag(imgObj), base
end

local function getViewportSignature(vpObj)
    if not vpObj or not vpObj:IsA("ViewportFrame") then return nil, nil end
    local okD, descs = pcall(function() return vpObj:GetDescendants() end)
    if not okD or type(descs) ~= "table" then return nil, nil end
    local meshKey, cSumR, cSumG, cSumB, cCnt = nil, 0, 0, 0, 0
    for i = 1, #descs do
        local d = descs[i]
        if d:IsA("MeshPart") then
            local okM, mid = pcall(function() return d.MeshId end)
            if okM and type(mid) == "string" and mid ~= "" then
                meshKey = "vp:" .. normalizeAssetId(mid)
            elseif not meshKey then
                meshKey = "vp:" .. d.Name
            end
            local okC, c = pcall(function() return d.Color end)
            if okC and typeof(c) == "Color3" then
                cSumR, cSumG, cSumB, cCnt = cSumR + c.R, cSumG + c.G, cSumB + c.B, cCnt + 1
            end
        elseif d:IsA("SpecialMesh") and not meshKey then
            local okM, mid = pcall(function() return d.MeshId end)
            if okM and type(mid) == "string" and mid ~= "" then
                meshKey = "vp:" .. normalizeAssetId(mid)
            end
        elseif d:IsA("BasePart") and not meshKey then
            meshKey = "vp:" .. d.Name
            local okC, c = pcall(function() return d.Color end)
            if okC and typeof(c) == "Color3" then
                cSumR, cSumG, cSumB, cCnt = cSumR + c.R, cSumG + c.G, cSumB + c.B, cCnt + 1
            end
        end
    end
    if not meshKey then return nil, nil end
    local ct = "4,4,4"
    if cCnt > 0 then
        ct = string.format("%d,%d,%d",
            math.floor((cSumR / cCnt) * 4 + 0.5),
            math.floor((cSumG / cCnt) * 4 + 0.5),
            math.floor((cSumB / cCnt) * 4 + 0.5))
    end
    return meshKey .. "|" .. ct, meshKey
end

local function getTextGlyphSignature(txtObj, cellW, cellH)
    if not txtObj or not (txtObj:IsA("TextLabel") or txtObj:IsA("TextButton")) then return nil, nil end
    if not isTextVisiblyRendered(txtObj) then return nil, nil end
    local sz = txtObj.AbsoluteSize
    -- Loại bỏ nhãn tọa độ góc a-h / 1-8
    if sz.X < cellW * 0.36 or sz.Y < cellH * 0.36 then return nil, nil end
    local okT, txt = pcall(function() return txtObj.Text end)
    if not okT or type(txt) ~= "string" then return nil, nil end
    local t = txt:match("^%s*(.-)%s*$")
    if t == "" or #t > 6 then return nil, nil end
    local base = "txt:" .. t
    return base .. "|" .. getVisualColorTag(txtObj), base
end

local function buildSpriteGridForMode(descs, rect, cellCenters, mode)
    local cellW = rect.w / 8
    local cellH = rect.h / 8
    local padX = cellW * 0.20
    local padY = cellH * 0.20

    local candidates = {}
    local sqSigSeen = {}
    local sigFreq = {}

    for _, d in ipairs(descs) do
        local matchType = false
        if mode == "img" then
            matchType = (d:IsA("ImageLabel") or d:IsA("ImageButton"))
        elseif mode == "vp" then
            matchType = d:IsA("ViewportFrame")
        elseif mode == "txt" then
            matchType = (d:IsA("TextLabel") or d:IsA("TextButton"))
        end
        if matchType and (not isOwnGui(d)) and isInstanceVisible(d) and (not isIgnoredUiName(d.Name)) then
            local sz = d.AbsoluteSize
            if sz.X >= cellW * 0.24 and sz.Y >= cellH * 0.24
                and sz.X <= cellW * 1.45 and sz.Y <= cellH * 1.45 then
                local pos = toScreenPos(d)
                local cx, cy = pos.X + sz.X * 0.5, pos.Y + sz.Y * 0.5
                if cx >= rect.x - padX and cx <= rect.x + rect.w + padX
                    and cy >= rect.y - padY and cy <= rect.y + rect.h + padY then
                    local sig, baseSig
                    local alpha = 0
                    if mode == "img" then
                        sig, baseSig = getSpriteSignature(d)
                        local okTr, tr = pcall(function() return d.ImageTransparency end)
                        if okTr and type(tr) == "number" then alpha = tr end
                    elseif mode == "vp" then
                        sig, baseSig = getViewportSignature(d)
                    else
                        sig, baseSig = getTextGlyphSignature(d, cellW, cellH)
                        local okTr, tr = pcall(function() return d.TextTransparency end)
                        if okTr and type(tr) == "number" then alpha = tr end
                    end
                    if sig then
                        local row, col
                        if cellCenters then
                            local bestR, bestC, bestD2 = nil, nil, math.huge
                            for r = 1, 8 do
                                for c = 1, 8 do
                                    local cc = cellCenters[r][c]
                                    if cc then
                                        local dx, dy = cx - cc.x, cy - cc.y
                                        local d2 = dx*dx + dy*dy
                                        if d2 < bestD2 then bestD2 = d2; bestR = r; bestC = c end
                                    end
                                end
                            end
                            local maxD = math.max(cellW, cellH) * 0.72
                            if bestR and bestD2 <= maxD * maxD then
                                row, col = bestR, bestC
                            end
                        else
                            col = math.max(1, math.min(8, math.floor(((cx - rect.x) / rect.w) * 8) + 1))
                            row = math.max(1, math.min(8, math.floor(((cy - rect.y) / rect.h) * 8) + 1))
                        end
                        if row and col then
                            local z = 0
                            local okZ, zv = pcall(function() return d.ZIndex end)
                            if okZ and type(zv) == "number" then z = zv end
                            local area = sz.X * sz.Y
                            local nl = d.Name:lower()
                            local pl = (d.Parent and d.Parent.Name:lower()) or ""
                            local nameBoost = (nl:find("piece") or pl:find("piece") or nl:find("chess")) and 1 or 0
                            if nl:find("highlight") or nl:find("select") or nl:find("lastmove") or nl:find("dot") or nl:find("ring") or nl:find("marker") then
                                nameBoost = -2
                            end
                            candidates[#candidates+1] = {
                                row = row, col = col, sig = sig, baseSig = baseSig, z = z, area = area,
                                alpha = alpha, nameBoost = nameBoost, w = sz.X, h = sz.Y, inst = d,
                            }
                            local sKey = tostring(row) .. "," .. tostring(col) .. "|" .. sig
                            if not sqSigSeen[sKey] then
                                sqSigSeen[sKey] = true
                                sigFreq[sig] = (sigFreq[sig] or 0) + 1
                            end
                        end
                    end
                end
            end
        end
    end

    local grid, baseGrid, cellChoice = {}, {}, {}
    for r = 1, 8 do
        grid[r] = {}
        baseGrid[r] = {}
        cellChoice[r] = {}
    end

    local totalKept = 0
    local uniqueMap = {}
    local samples = {}
    for i = 1, #candidates do
        local it = candidates[i]
        local freq = sigFreq[it.sig] or 0
        -- Bỏ qua ảnh nền lặp lại trên > 10 ô (vì mỗi màu tối đa 8 tốt)
        if freq >= 1 and freq <= 10 then
            if not uniqueMap[it.sig] then
                uniqueMap[it.sig] = freq
                if #samples < 14 then
                    samples[#samples+1] = {
                        sig = it.sig, freq = freq, w = it.w, h = it.h,
                        r = it.row, c = it.col,
                        parent = it.inst.Parent and it.inst.Parent.Name or "?",
                        name = it.inst.Name,
                    }
                end
            end
            local prev = cellChoice[it.row][it.col]
            -- Ưu tiên: không phải highlight -> mờ thấp (< 0.25) -> cỡ quân (> 40% ô) -> ZIndex -> diện tích
            local itOpaque = (it.alpha < 0.25) and 1 or 0
            local itGood = (it.w >= cellW * 0.40 and it.h >= cellH * 0.40) and 1 or 0
            local better = false
            if not prev then
                better = true
            else
                local pvOpaque = (prev.alpha < 0.25) and 1 or 0
                local pvGood = (prev.w >= cellW * 0.40 and prev.h >= cellH * 0.40) and 1 or 0
                if it.nameBoost ~= prev.nameBoost then better = (it.nameBoost > prev.nameBoost)
                elseif itOpaque ~= pvOpaque then better = (itOpaque > pvOpaque)
                elseif itGood ~= pvGood then better = (itGood > pvGood)
                elseif it.z ~= prev.z then better = (it.z > prev.z)
                elseif it.area ~= prev.area then better = (it.area > prev.area) end
            end
            if better then
                cellChoice[it.row][it.col] = it
            end
        end
    end

    local uniqueCount = 0
    for _ in pairs(uniqueMap) do uniqueCount = uniqueCount + 1 end
    for r = 1, 8 do
        for c = 1, 8 do
            local ch = cellChoice[r][c]
            if ch then
                grid[r][c] = ch.sig
                baseGrid[r][c] = ch.baseSig
                totalKept = totalKept + 1
            end
        end
    end
    return grid, baseGrid, totalKept, uniqueCount, samples
end

-- Quét toàn bộ ảnh (rồi ViewportFrame / Text glyph nếu ít ảnh) trong vùng khoanh tay rect
local function collectSpriteGrid(rect, gridRows)
    local pgui = localPlayer and localPlayer:FindFirstChild("PlayerGui")
    if not pgui or not rect or rect.w < 60 or rect.h < 60 then
        return nil, 0, 0, {}, nil
    end
    local okD, descs = pcall(function() return pgui:GetDescendants() end)
    if not okD or type(descs) ~= "table" then
        return nil, 0, 0, {}, nil
    end

    local cellCenters = nil
    if gridRows then
        cellCenters = {}
        for r = 1, 8 do
            cellCenters[r] = {}
            for c = 1, 8 do
                local t = gridRows[r] and gridRows[r][c]
                if t then
                    local tp = toScreenPos(t)
                    local ts = t.AbsoluteSize
                    cellCenters[r][c] = { x = tp.X + ts.X * 0.5, y = tp.Y + ts.Y * 0.5 }
                end
            end
        end
    end

    local bestGrid, bestBase, bestKept, bestUniq, bestSamples, bestMode = buildSpriteGridForMode(descs, rect, cellCenters, "img")
    bestMode = "img"
    if bestKept < 12 then
        local vpGrid, vpBase, vpKept, vpUniq, vpSamples = buildSpriteGridForMode(descs, rect, cellCenters, "vp")
        if vpKept > bestKept then
            bestGrid, bestBase, bestKept, bestUniq, bestSamples, bestMode = vpGrid, vpBase, vpKept, vpUniq, vpSamples, "vp"
        end
    end
    if bestKept < 12 then
        local txGrid, txBase, txKept, txUniq, txSamples = buildSpriteGridForMode(descs, rect, cellCenters, "txt")
        if txKept > bestKept then
            bestGrid, bestBase, bestKept, bestUniq, bestSamples, bestMode = txGrid, txBase, txKept, txUniq, txSamples, "txt"
        end
    end

    SpriteLearner.lastFoundCount = bestKept
    SpriteLearner.lastUniqueCount = bestUniq
    SpriteLearner.lastSamples = bestSamples
    SpriteLearner.lastDebugKind = (bestKept > 0) and bestMode or "none"
    return bestGrid, bestKept, bestUniq, bestSamples, bestBase
end

local function learnSpritesFromHomePositions(spriteGrid, myColor, forcedFlip)
    -- Neo Vua cố định tại cột e:
    -- * Góc nhìn Trắng (flipped=false): Vua Trắng = e1 (row 8, col 5), Vua Đen = e8 (row 1, col 5)
    -- * Góc nhìn Đen  (flipped=true) : Vua Trắng = e1 (row 1, col 4), Vua Đen = e8 (row 8, col 4)
    local HOME_NORMAL = {
        [1] = {-4,-2,-3,-5,-6,-3,-2,-4},
        [2] = {-1,-1,-1,-1,-1,-1,-1,-1},
        [7] = { 1, 1, 1, 1, 1, 1, 1, 1},
        [8] = { 4, 2, 3, 5, 6, 3, 2, 4},
    }
    local HOME_FLIPPED = {
        [1] = { 4, 2, 3, 6, 5, 3, 2, 4},
        [2] = { 1, 1, 1, 1, 1, 1, 1, 1},
        [7] = {-1,-1,-1,-1,-1,-1,-1,-1},
        [8] = {-4,-2,-3,-6,-5,-3,-2,-4},
    }

    local function scoreOrientation(home, flipped)
        local votes = {}
        local matchedTotal = 0
        for r, cols in pairs(home) do
            for c = 1, 8 do
                local sig = spriteGrid[r] and spriteGrid[r][c]
                if sig then
                    local p = cols[c]
                    if not votes[sig] then votes[sig] = {} end
                    votes[sig][p] = (votes[sig][p] or 0) + 1
                end
            end
        end
        local sigCandidates = {}
        for sig, pmap in pairs(votes) do
            local bestP, bestV, totalV = nil, 0, 0
            for p, v in pairs(pmap) do
                totalV = totalV + v
                if v > bestV then bestV = v; bestP = p end
            end
            if bestP and bestV > totalV * 0.55 then
                sigCandidates[#sigCandidates+1] = { sig = sig, piece = bestP, votes = bestV, total = totalV }
            end
        end
        table.sort(sigCandidates, function(a, b)
            if a.votes ~= b.votes then return a.votes > b.votes end
            return a.total > b.total
        end)
        local map = {}
        local usedPiece = {}
        local typesLearned = 0
        for i = 1, #sigCandidates do
            local sc = sigCandidates[i]
            if (not map[sc.sig]) and (not usedPiece[sc.piece]) then
                map[sc.sig] = sc.piece
                usedPiece[sc.piece] = true
                typesLearned = typesLearned + 1
                matchedTotal = matchedTotal + sc.votes
            end
        end
        -- Neo bắt buộc Vua tại ô e1 (+6) và e8 (-6) nếu chưa bị tranh chỗ
        local wkRow, wkCol = flipped and 1 or 8, flipped and 4 or 5
        local bkRow, bkCol = flipped and 8 or 1, flipped and 4 or 5
        local wkSig = spriteGrid[wkRow] and spriteGrid[wkRow][wkCol]
        local bkSig = spriteGrid[bkRow] and spriteGrid[bkRow][bkCol]
        if wkSig and (not map[wkSig]) and (not usedPiece[6]) then
            map[wkSig] = 6; usedPiece[6] = true; typesLearned = typesLearned + 1; matchedTotal = matchedTotal + 1
        end
        if bkSig and (not map[bkSig]) and (not usedPiece[-6]) then
            map[bkSig] = -6; usedPiece[-6] = true; typesLearned = typesLearned + 1; matchedTotal = matchedTotal + 1
        end

        local orientBonus = 0
        if forcedFlip ~= nil then
            if forcedFlip == flipped then orientBonus = 10 end
        else
            if myColor == -1 and flipped then orientBonus = 2
            elseif myColor == 1 and not flipped then orientBonus = 2 end
        end
        return {
            map = map,
            usedPiece = usedPiece,
            types = typesLearned,
            matched = matchedTotal,
            score = matchedTotal + typesLearned * 2 + orientBonus,
            flipped = flipped,
        }
    end

    local best
    if forcedFlip == true then
        best = scoreOrientation(HOME_FLIPPED, true)
    elseif forcedFlip == false then
        best = scoreOrientation(HOME_NORMAL, false)
    else
        local nRes = scoreOrientation(HOME_NORMAL, false)
        local fRes = scoreOrientation(HOME_FLIPPED, true)
        best = (fRes.score > nRes.score) and fRes or nRes
    end

    if best.matched < 16 or best.types < 8 then
        return nil, false, best.types
    end

    -- Nếu học được 11/12 loại và còn đúng 1 sig chưa map trên bàn -> tự suy ra loại thứ 12 bị thiếu
    if best.types == 11 then
        local missingPiece = nil
        for _, p in ipairs({-6,-5,-4,-3,-2,-1,1,2,3,4,5,6}) do
            if not best.usedPiece[p] then missingPiece = p break end
        end
        if missingPiece then
            local unknownSigs = {}
            for r = 1, 8 do
                for c = 1, 8 do
                    local sig = spriteGrid[r] and spriteGrid[r][c]
                    if sig and not best.map[sig] then
                        unknownSigs[sig] = (unknownSigs[sig] or 0) + 1
                    end
                end
            end
            local uList = {}
            for s in pairs(unknownSigs) do uList[#uList+1] = s end
            if #uList == 1 then
                best.map[uList[1]] = missingPiece
                best.types = 12
            end
        end
    end

    return best.map, best.flipped, best.types
end

local function computeHomeCastling(board)
    local c = 0
    if board[5] == 6 then -- Vua Trắng ở e1
        if board[8] == 4 then c = c + 1 end -- K (h1)
        if board[1] == 4 then c = c + 2 end -- Q (a1)
    end
    if board[61] == -6 then -- Vua Đen ở e8
        if board[64] == -4 then c = c + 4 end -- k (h8)
        if board[57] == -4 then c = c + 8 end -- q (a8)
    end
    return c
end

local function decodeSpriteBoard(rect, gridRows, myColor, turn)
    local spriteGrid, keptCount, uniqueCount, _, baseGrid = collectSpriteGrid(rect, gridRows)
    if not spriteGrid or keptCount < 2 then
        return nil, nil, keptCount, uniqueCount
    end

    -- Xác định chiều bàn cờ từ nhãn 1/8/a/h quanh vùng khoanh tay để không bao giờ tráo cột d (Hậu) / e (Vua)
    local forcedFlip = nil
    local pgui = localPlayer and localPlayer:FindFirstChild("PlayerGui")
    if pgui and rect then
        local okD, descs = pcall(function() return pgui:GetDescendants() end)
        if okD and type(descs) == "table" then
            local padX, padY = rect.w * 0.14, rect.h * 0.14
            local y1, y8, xa, xh = nil, nil, nil, nil
            for _, d in ipairs(descs) do
                if not isOwnGui(d) and d:IsA("TextLabel") and isInstanceVisible(d) and isTextVisiblyRendered(d) then
                    local okT, txt = pcall(function() return d.Text end)
                    if okT and type(txt) == "string" then
                        local t = txt:match("^%s*(.-)%s*$"):lower()
                        if t == "1" or t == "8" or t == "a" or t == "h" then
                            local pos = toScreenPos(d)
                            local sz = d.AbsoluteSize
                            local cx, cy = pos.X + sz.X * 0.5, pos.Y + sz.Y * 0.5
                            if sz.X <= rect.w * 0.12 and sz.Y <= rect.h * 0.12
                                and cx >= rect.x - padX and cx <= rect.x + rect.w + padX
                                and cy >= rect.y - padY and cy <= rect.y + rect.h + padY then
                                if t == "1" and cx < rect.x + rect.w * 0.35 then y1 = cy
                                elseif t == "8" and cx < rect.x + rect.w * 0.35 then y8 = cy
                                elseif t == "a" and cy > rect.y + rect.h * 0.65 then xa = cx
                                elseif t == "h" and cy > rect.y + rect.h * 0.65 then xh = cx end
                            end
                        end
                    end
                end
            end
            if y1 and y8 and math.abs(y1 - y8) > rect.h * 0.4 then
                forcedFlip = (y1 < y8)
            elseif xa and xh and math.abs(xa - xh) > rect.w * 0.4 then
                forcedFlip = (xh < xa)
            end
        end
    end

    local function buildBaseMap(sMap)
        local bm = {}
        local conflicts = {}
        for sig, p in pairs(sMap) do
            local bs = sig:match("^(.-)|")
            if bs then
                if bm[bs] and bm[bs] ~= p then conflicts[bs] = true
                else bm[bs] = p end
            end
        end
        for bs in pairs(conflicts) do bm[bs] = nil end
        return bm
    end

    local function buildAndValidate(sMap, bMap, isFlipped)
        local board = {}
        for i = 1, 64 do board[i] = 0 end
        local decoded, unknown = 0, 0
        for r = 1, 8 do
            for c = 1, 8 do
                local sig = spriteGrid[r] and spriteGrid[r][c]
                if sig then
                    local p = sMap[sig]
                    if (not p) and bMap and baseGrid and baseGrid[r] and baseGrid[r][c] then
                        p = bMap[baseGrid[r][c]]
                    end
                    if p then
                        local rank = isFlipped and r or (9 - r)
                        local file = isFlipped and (9 - c) or c
                        board[(rank - 1) * 8 + file] = p
                        decoded = decoded + 1
                    else
                        unknown = unknown + 1
                    end
                end
            end
        end
        if decoded < 2 then return nil, nil, "Chưa đủ quân giải mã" end
        if unknown > 2 then return nil, nil, "Có " .. tostring(unknown) .. " ảnh quân chưa học được" end
        local castling = computeHomeCastling(board)
        local fen = ChessHintEngine.boardToFEN(board, turn, castling, 0)
        local st, err = ChessHintEngine.parseFEN(fen, true)
        if not st then return nil, nil, err end
        return fen, st, nil
    end

    -- Dùng map đã học trước đó nếu vẫn khớp sạch
    if SpriteLearner.map and SpriteLearner.learnedCount >= 8 then
        local fen, st = buildAndValidate(SpriteLearner.map, SpriteLearner.baseMap, SpriteLearner.isFlipped)
        if fen and st then
            SpriteLearner.failStreak = 0
            local summary = {
                fen = fen,
                pieceCount = st.pieceCount,
                whiteCount = st.whiteCount,
                blackCount = st.blackCount,
                turn = turn,
                isFlipped = SpriteLearner.isFlipped,
                rect = rect,
                named = false,
                layoutKind = "sprite-" .. tostring(SpriteLearner.lastDebugKind) .. "-" .. tostring(SpriteLearner.learnedCount),
                spriteCount = SpriteLearner.learnedCount,
            }
            return fen, summary, keptCount, uniqueCount
        else
            SpriteLearner.failStreak = SpriteLearner.failStreak + 1
            if SpriteLearner.failStreak >= 2 then
                resetSpriteLearner()
            end
        end
    end

    -- Học mới từ vị trí mở cuộc (Vua neo tại cột e: e1/e8)
    local newMap, isFlipped, learnedTypes = learnSpritesFromHomePositions(spriteGrid, myColor, forcedFlip)
    if newMap then
        local newBase = buildBaseMap(newMap)
        local fen, st = buildAndValidate(newMap, newBase, isFlipped)
        if fen and st then
            SpriteLearner.map = newMap
            SpriteLearner.baseMap = newBase
            SpriteLearner.isFlipped = isFlipped
            SpriteLearner.learnedCount = learnedTypes
            SpriteLearner.failStreak = 0
            local summary = {
                fen = fen,
                pieceCount = st.pieceCount,
                whiteCount = st.whiteCount,
                blackCount = st.blackCount,
                turn = turn,
                isFlipped = isFlipped,
                rect = rect,
                named = false,
                layoutKind = "sprite-" .. tostring(SpriteLearner.lastDebugKind) .. "-" .. tostring(learnedTypes),
                spriteCount = learnedTypes,
            }
            return fen, summary, keptCount, uniqueCount
        end
    end

    return nil, nil, keptCount, uniqueCount
end

local function extractBoardFromInfo(sqInfo)
    if not sqInfo or not sqInfo.gridRows then return nil, "Thông tin bàn cờ trống", nil end

    local rawGrid = {}
    local board = {}
    for i = 1, 64 do board[i] = 0 end
    local sourceKinds = {}
    local totalPieces = 0
    local opaqueImgCount = 0

    if sqInfo.named and sqInfo.namedMap then
        for sq = 1, 64 do
            local p, k, opaque = findPieceInSquare(sqInfo.namedMap[sq], true)
            if opaque then opaqueImgCount = opaqueImgCount + 1 end
            board[sq] = p
            if p ~= 0 then
                totalPieces = totalPieces + 1
                if k then sourceKinds[k] = (sourceKinds[k] or 0) + 1 end
            end
        end
    else
        for r = 1, 8 do
            rawGrid[r] = {}
            for c = 1, 8 do
                local p, k, opaque = findPieceInSquare(sqInfo.gridRows[r][c], true)
                if opaque then opaqueImgCount = opaqueImgCount + 1 end
                rawGrid[r][c] = p
                if p ~= 0 then
                    totalPieces = totalPieces + 1
                    if k then sourceKinds[k] = (sourceKinds[k] or 0) + 1 end
                end
            end
        end
    end

    -- Quét sâu mọi lớp overlay (tới 3 tầng) quanh board container nếu trong ô chưa có metadata
    if totalPieces == 0 then
        local rect = sqInfo.rect
        local pgui = localPlayer and localPlayer:FindFirstChild("PlayerGui")
        if pgui then
            local okD, descs = pcall(function() return pgui:GetDescendants() end)
            if okD and type(descs) == "table" then
                local tmpGrid = {}
                for r = 1, 8 do tmpGrid[r] = {0,0,0,0,0,0,0,0} end
                local matchedInsts = {}
                local mapped = 0
                local cellW, cellH = rect.w / 8, rect.h / 8
                for _, d in ipairs(descs) do
                    if not isOwnGui(d) and d:IsA("GuiObject") and isInstanceVisible(d) and not isIgnoredUiName(d.Name) then
                        local sz = d.AbsoluteSize
                        if sz.X >= cellW * 0.25 and sz.Y >= cellH * 0.25
                            and sz.X <= cellW * 1.45 and sz.Y <= cellH * 1.45 then
                            local center = toScreenPos(d) + sz * 0.5
                            if center.X >= rect.x - cellW * 0.15 and center.X <= rect.x + rect.w + cellW * 0.15
                                and center.Y >= rect.y - cellH * 0.15 and center.Y <= rect.y + rect.h + cellH * 0.15 then
                                local skip = false
                                local cur = d.Parent
                                while cur do
                                    if matchedInsts[cur] then skip = true break end
                                    cur = cur.Parent
                                end
                                if not skip then
                                    local p, k = detectPieceOnInstance(d, { inSquare = true, allowSingleChar = false })
                                    if p then
                                        local col = math.max(1, math.min(8, math.floor(((center.X - rect.x) / rect.w) * 8) + 1))
                                        local row = math.max(1, math.min(8, math.floor(((center.Y - rect.y) / rect.h) * 8) + 1))
                                        if tmpGrid[row][col] == 0 then
                                            tmpGrid[row][col] = p
                                            matchedInsts[d] = true
                                            mapped = mapped + 1
                                            if k then sourceKinds[k] = (sourceKinds[k] or 0) + 1 end
                                        end
                                    end
                                end
                            end
                        end
                    end
                end
                if mapped >= 4 then
                    rawGrid = tmpGrid
                    totalPieces = mapped
                    if sqInfo.named then sqInfo.named = false end
                end
            end
        end
    end

    local turn, myColor = detectGuiTurn()
    turn = turn or 1

    -- Thử đọc metadata trước; nếu thất bại/trống thì dùng SpriteLearner (tự học từ ImageLabel / rbxassetid!)
    if totalPieces > 0 then
        local charCount = sourceKinds["char"] or 0
        local strongCount = totalPieces - charCount
        if strongCount > 0 or totalPieces >= 6 then
            local isFlipped = sqInfo.isVisualFlipped or false
            if not sqInfo.named then
                isFlipped = detectBoardFlip(sqInfo.rect, rawGrid, myColor)
                sqInfo.isVisualFlipped = isFlipped
                for r = 1, 8 do
                    for c = 1, 8 do
                        local rank = isFlipped and r or (9 - r)
                        local file = isFlipped and (9 - c) or c
                        board[(rank - 1) * 8 + file] = rawGrid[r][c] or 0
                    end
                end
            end
            local fen = ChessHintEngine.boardToFEN(board, turn, 0, 0)
            local st, err = ChessHintEngine.parseFEN(fen, true)
            if st then
                local summary = {
                    fen = fen,
                    pieceCount = st.pieceCount,
                    whiteCount = st.whiteCount,
                    blackCount = st.blackCount,
                    turn = turn,
                    isFlipped = isFlipped,
                    rect = sqInfo.rect,
                    named = sqInfo.named,
                    layoutKind = sqInfo.layoutKind,
                    sourceKinds = sourceKinds,
                    opaqueImgCount = opaqueImgCount,
                }
                GuiBoard.lastReadSummary = summary
                return fen, nil, summary
            end
        end
    end

    -- Fallback mạnh: SpriteLearner tự học 12 loại quân từ ImageLabel / sprite sheet!
    local sFen, sSummary, keptCount, uniqueCount = decodeSpriteBoard(sqInfo.rect, sqInfo.gridRows, myColor, turn)
    if sFen and sSummary then
        sqInfo.isVisualFlipped = sSummary.isFlipped
        GuiBoard.lastReadSummary = sSummary
        return sFen, nil, sSummary
    end

    if keptCount and keptCount >= 2 then
        return nil, string.format("Thấy %d ảnh quân (%d loại) — chưa học đủ 12 quân (hãy bật ở đầu ván/mở cuộc hoặc xem F9)", keptCount, uniqueCount or 0), nil
    end
    if opaqueImgCount >= 2 then
        return nil, string.format("Đã khoanh bàn 64 ô nhưng thấy %d ảnh rbxassetid ẩn (chưa đọc được loại quân)", opaqueImgCount), nil
    end
    return nil, "Đã khoanh bàn 64 ô nhưng chưa nhận diện được quân cờ (bấm Debug F9 để xem chi tiết)", nil
end

-- Đọc quân cờ GUI trong vùng chữ nhật rect={x,y,w,h} người dùng khoanh tay (hỗ trợ cả metadata lẫn SpriteLearner!)
-- Trả về: (validFen, err, draftFen, summary)
local function readBoardFromGuiRect(rect)
    if not rect or rect.w < 40 or rect.h < 40 then
        return nil, "Vùng chọn quá nhỏ", nil, nil
    end
    local pgui = localPlayer and localPlayer:FindFirstChild("PlayerGui")
    if not pgui then return nil, "Không có PlayerGui", nil, nil end
    local okD, descs = pcall(function() return pgui:GetDescendants() end)
    if not okD or type(descs) ~= "table" then return nil, "Không đọc được PlayerGui", nil, nil end

    local bestErr = nil
    -- 1. Ưu tiên container 64 ô nằm trùng vùng khoanh tay để đọc chính xác mặt quân
    local bestInfo, bestOverlap = nil, 0
    for _, d in ipairs(descs) do
        if not isOwnGui(d) and d:IsA("GuiObject") and isInstanceVisible(d) then
            local sz = d.AbsoluteSize
            if sz.X >= 100 and sz.Y >= 100 then
                local pos = toScreenPos(d)
                local ox = math.max(0, math.min(rect.x + rect.w, pos.X + sz.X) - math.max(rect.x, pos.X))
                local oy = math.max(0, math.min(rect.y + rect.h, pos.Y + sz.Y) - math.max(rect.y, pos.Y))
                local overlap = ox * oy
                local refArea = math.max(1, math.min(rect.w * rect.h, sz.X * sz.Y))
                if overlap / refArea >= 0.45 and overlap > bestOverlap then
                    local sqInfo = collectGridSquares(d)
                    if sqInfo then
                        bestOverlap = overlap
                        bestInfo = sqInfo
                    end
                end
            end
        end
    end
    if bestInfo then
        local fen, err, summary = extractBoardFromInfo(bestInfo)
        if fen then
            GuiBoard.cachedInfo = bestInfo
            -- Giữ nguyên khung rect người dùng vừa khoanh tay (không tự nhảy khung)
            if summary then summary.rect = rect end
            return fen, nil, nil, summary
        end
        bestErr = err
    end

    local turn, myColor = detectGuiTurn()
    turn = turn or 1

    -- 2. Thử SpriteLearner trực tiếp trên đúng vùng chữ nhật người dùng vừa khoanh!
    local sFen, sSummary, keptCount, uniqueCount = decodeSpriteBoard(rect, nil, myColor, turn)
    if sFen and sSummary then
        return sFen, nil, nil, sSummary
    end

    -- 3. Quét metadata dự phòng (KHÔNG chấp nhận ký tự đơn rời rạc, tránh đọc nhầm chữ thành vua/hậu ảo!)
    local rawGrid = {}
    for r = 1, 8 do rawGrid[r] = {0,0,0,0,0,0,0,0} end
    local padX, padY = rect.w * 0.03, rect.h * 0.03
    local matchedInsts = {}
    local mapped, conflicts = 0, 0

    for _, d in ipairs(descs) do
        if not isOwnGui(d) and d:IsA("GuiObject") and isInstanceVisible(d) and not isIgnoredUiName(d.Name) then
            local sz = d.AbsoluteSize
            if sz.X >= 8 and sz.Y >= 8 and sz.X <= rect.w * 0.25 and sz.Y <= rect.h * 0.25 then
                local pos = toScreenPos(d)
                local cx, cy = pos.X + sz.X * 0.5, pos.Y + sz.Y * 0.5
                if cx >= rect.x - padX and cx <= rect.x + rect.w + padX
                    and cy >= rect.y - padY and cy <= rect.y + rect.h + padY then
                    local skip = false
                    local cur = d.Parent
                    while cur do
                        if matchedInsts[cur] then skip = true break end
                        cur = cur.Parent
                    end
                    if not skip then
                        local p = detectPieceOnInstance(d, { inSquare = false, allowSingleChar = false })
                        if p then
                            local col = math.max(1, math.min(8, math.floor(((cx - rect.x) / rect.w) * 8) + 1))
                            local row = math.max(1, math.min(8, math.floor(((cy - rect.y) / rect.h) * 8) + 1))
                            if rawGrid[row][col] == 0 then
                                rawGrid[row][col] = p
                                matchedInsts[d] = true
                                mapped = mapped + 1
                            else
                                conflicts = conflicts + 1
                            end
                        end
                    end
                end
            end
        end
    end

    local modeLabel = (SpriteLearner.lastDebugKind == "vp" and "3D Viewport")
        or (SpriteLearner.lastDebugKind == "txt" and "Glyph chữ")
        or "ảnh"

    if mapped == 0 then
        if keptCount and keptCount >= 2 then
            return nil, string.format("Thấy %d %s (%d loại) — chưa học đủ 12 quân (bấm Debug xem F9)", keptCount, modeLabel, uniqueCount or 0), nil, nil
        end
        return nil, bestErr or "Không nhận diện được quân GUI trong vùng vừa khoanh (bấm Debug F9)", nil, nil
    end

    local isFlipped = detectBoardFlip(rect, rawGrid, myColor)
    local board = {}
    for i = 1, 64 do board[i] = 0 end
    for r = 1, 8 do
        for c = 1, 8 do
            local rank = isFlipped and r or (9 - r)
            local file = isFlipped and (9 - c) or c
            board[(rank - 1) * 8 + file] = rawGrid[r][c]
        end
    end

    -- Không trả bản nháp rác (<4 quân hoặc thiếu vua) vào ô FEN như 8/8/8/8/8/8/8/1N6
    if mapped < 4 then
        if keptCount and keptCount >= 2 then
            return nil, string.format("Thấy %d %s (%d loại), chỉ có %d nhãn rời — chưa học đủ quân (xem F9)", keptCount, modeLabel, uniqueCount or 0, mapped), nil, nil
        end
        return nil, string.format("Chỉ đọc được %d quân rời (nghi nhiễu — đã chặn gợi ý ảo)", mapped), nil, nil
    end
    if conflicts > mapped * 0.25 then
        return nil, string.format("Phát hiện %d ô bị chồng quân (đã chặn để tránh gợi ý sai)", conflicts), nil, nil
    end

    local draftFen = ChessHintEngine.boardToFEN(board, turn, computeHomeCastling(board), 0)
    local st, err = ChessHintEngine.parseFEN(draftFen, true)
    if not st then
        return nil, "Bản nháp GUI chưa hợp lệ: " .. tostring(err) .. " (Vua phải ở cột e khi mở cuộc)", nil, nil
    end

    local summary = {
        fen = draftFen,
        pieceCount = st.pieceCount,
        whiteCount = st.whiteCount,
        blackCount = st.blackCount,
        turn = turn,
        isFlipped = isFlipped,
        rect = rect,
        named = false,
        layoutKind = "loose-rect",
    }
    return draftFen, nil, nil, summary
end

-- ---------- TẦNG 3: OCR PIXEL (chỉ dùng khi executor hỗ trợ & đã khoanh tay) ----------
local OCR = {
    boardRect = nil,
    lastBoardFlipped = false,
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
    local rect = OCR.boardRect
    if not rect then return nil, "Chưa khoanh tay bàn cờ", nil end

    local cellW = rect.w / 8
    local cellH = rect.h / 8
    local rawGrid = {}
    for r = 1, 8 do
        rawGrid[r] = {}
        for c = 1, 8 do
            local cx = rect.x + (c - 0.5) * cellW
            local cy = rect.y + (r - 0.5) * cellH
            rawGrid[r][c] = readCell(cx, cy, math.min(cellW, cellH))
        end
    end

    local turn, myColor = detectGuiTurn()
    turn = turn or 1
    local isFlipped = detectBoardFlip(rect, rawGrid, myColor)
    local board = {}
    for r = 1, 8 do
        for c = 1, 8 do
            local rank = isFlipped and r or (9 - r)
            local file = isFlipped and (9 - c) or c
            board[(rank - 1) * 8 + file] = rawGrid[r][c]
        end
    end

    local fen = ChessHintEngine.boardToFEN(board, turn, 0, 0)
    local st, err = ChessHintEngine.parseFEN(fen, true)
    if not st then
        return nil, "OCR chưa chuẩn: " .. tostring(err), fen
    end
    return fen, nil, nil
end

local function boardSignature()
    local rect = OCR.boardRect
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

-- Quét tổng hợp theo thứ tự ưu tiên (CHỈ khoanh tay, không tự khoanh):
-- 1) Game FEN thật (đã kiểm định strict)
-- 2) Đọc GUI / SpriteLearner trong đúng vùng khoanh tay OCR.boardRect
-- 3) Pixel OCR trong OCR.boardRect (nếu executor hỗ trợ)
local lastOCRSignature = nil
local function detectBestBoardFEN(forceScan)
    local fen = findGameFEN(forceScan)
    if fen then
        return fen, "Game", nil, { rect = OCR.boardRect, isFlipped = OCR.lastBoardFlipped }
    end

    local guiErr = nil
    if OCR.boardRect then
        local rectFen, rectErr, _, rectSummary = readBoardFromGuiRect(OCR.boardRect)
        if rectFen and rectSummary then
            OCR.lastBoardFlipped = rectSummary.isFlipped == true
            rectSummary.rect = OCR.boardRect
            return rectFen, "Vùng khoanh tay", nil, rectSummary
        end
        guiErr = rectErr
    else
        return nil, nil, "Chưa khoanh tay bàn cờ — bấm 'Khoanh tay'", nil
    end

    if hasPixelAPI() and OCR.boardRect then
        local sig = boardSignature()
        if forceScan or (sig and sig ~= lastOCRSignature) then
            if sig then lastOCRSignature = sig end
            local ocrFen, ocrErr = readBoardFromOCR()
            if ocrFen then
                return ocrFen, "OCR", nil, { rect = OCR.boardRect, isFlipped = OCR.lastBoardFlipped }
            end
            return nil, nil, ocrErr or guiErr, nil
        end
    end

    return nil, nil, guiErr or "Chưa đọc được quân trong vùng khoanh tay", nil
end

-- ---------- CÔNG CỤ DEBUG (F9 CONSOLE) ----------
local function debugScanGame()
    local inset = getGuiInset()
    local origin = getScreenOrigin()
    local vp = getFullScreenSize()
    local cam = workspace and workspace.CurrentCamera
    local camVp = cam and cam.ViewportSize or Vector2.new(0, 0)
    local sb = getSafeBounds()
    print("=== [ngphu hub v10] QUÉT FEN & KIỂM TRA TỌA ĐỘ IPHONE 12 PRM ===")
    print(string.format("FullScreen=(%d,%d) | CamViewport=(%d,%d) | Origin=(%d,%d) | GuiInset=(%d,%d)",
        math.floor(vp.X), math.floor(vp.Y),
        math.floor(camVp.X), math.floor(camVp.Y),
        math.floor(origin.X), math.floor(origin.Y),
        math.floor(inset.X), math.floor(inset.Y)))
    print(string.format("SafeBounds=(%d,%d -> %d,%d | %dx%d) | PanelScale=%.2f | getpixelcolor=%s | SpriteLearner=%d/12",
        math.floor(sb.minX), math.floor(sb.minY), math.floor(sb.maxX), math.floor(sb.maxY),
        math.floor(sb.w), math.floor(sb.h), panelScale.Scale,
        hasPixelAPI() and "CÓ" or "KHÔNG",
        SpriteLearner.learnedCount or 0))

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
                            if clean and ChessHintEngine.parseFEN(clean, true) then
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
                                if clean and ChessHintEngine.parseFEN(clean, true) then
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

    local targetRect = OCR.boardRect
    if targetRect then
        print(string.format("[VÙNG KHOANH TAY] rect=(%d,%d %dx%d) | tỉ lệ W/H=%.3f",
            math.floor(targetRect.x), math.floor(targetRect.y),
            math.floor(targetRect.w), math.floor(targetRect.h),
            targetRect.w / math.max(1, targetRect.h)))
        local rf, rerr, _, rsum = readBoardFromGuiRect(targetRect)
        if rf and rsum then
            print(string.format("[GUI VÙNG CHỌN] FEN=%s | %d quân (W:%d B:%d) | flipped=%s | src=%s",
                rf, rsum.pieceCount, rsum.whiteCount, rsum.blackCount, tostring(rsum.isFlipped), tostring(rsum.layoutKind)))
        else
            print("[GUI VÙNG CHỌN] CHƯA ĐỌC ĐƯỢC QUÂN:", tostring(rerr))
        end
        local sGrid, kept, uniq, samples = collectSpriteGrid(targetRect, nil)
        print(string.format("[SPRITE SCAN] mode=%s | Giữ lại %d ô | %d chữ ký riêng | đã học %d/12",
            tostring(SpriteLearner.lastDebugKind), kept or 0, uniq or 0, SpriteLearner.learnedCount or 0))
        if sGrid then
            local e1n = sGrid[8] and sGrid[8][5]
            local e8n = sGrid[1] and sGrid[1][5]
            local e1f = sGrid[1] and sGrid[1][4]
            local e8f = sGrid[8] and sGrid[8][4]
            print(string.format("  [Neo Vua cột e] normal(e1=%s, e8=%s) | flipped(e1=%s, e8=%s)",
                e1n and e1n:sub(1, 24) or "nil", e8n and e8n:sub(1, 24) or "nil",
                e1f and e1f:sub(1, 24) or "nil", e8f and e8f:sub(1, 24) or "nil"))
        end
        if samples then
            for i = 1, math.min(12, #samples) do
                local s = samples[i]
                print(string.format("  [Sprite %d] r%dc%d x%d (%dx%d) parent=%s name=%s sig=%s",
                    i, s.r, s.c, s.freq, math.floor(s.w), math.floor(s.h), s.parent, s.name, s.sig:sub(1, 70)))
            end
        end
    else
        print("[VÙNG KHOANH TAY] Chưa khoanh tay bàn cờ")
    end

    local turn, myColor = detectGuiTurn()
    print("[LƯỢT ĐI] turn=", tostring(turn), "| myColor=", tostring(myColor))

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
-- PHẦN 5: KHOANH TAY (CHẠM 2 GÓC / KÉO THẢ + LƯỚI 8x8) + TÔ SÁNG Ô + MENU MÃ FEN
-- ============================================================
local calStep = 0
local calStart = nil
local calStartedAt = 0
local calDragging = false
local calDragInput = nil
local calBox = nil
local calStartDot = nil
local calPrevPanelVisible = false
local calPrevPopupVisible = false
local lastPopupSource = nil
local outlineHideToken = 0
local activeHighlightCtx = nil -- { rect, isFlipped }
local hintEnabled = false
local autoDetectEnabled = true
local searchToken = 0
local lastHintUci = nil
local lastFenProcessed = nil

local function clearMoveHighlight()
    moveFromBox.Visible = false
    moveToBox.Visible = false
end

local function hideBoardOutline()
    outlineHideToken = outlineHideToken + 1
    boardOutline.Visible = false
end

local function destroyCalVisuals()
    if calBox then calBox:Destroy() calBox = nil end
    if calStartDot then calStartDot:Destroy() calStartDot = nil end
end

local function finishCalibrateUI(restorePanel)
    calibrating = false
    calStep = 0
    calStart = nil
    calDragging = false
    calDragInput = nil
    calBanner.Visible = false
    if restorePanel then
        panel.Visible = calPrevPanelVisible
        fenPopup.Visible = calPrevPopupVisible
        openBtn.Visible = (not panel.Visible)
    end
end

local function createCalBoxWithGrid()
    destroyCalVisuals()
    calBox = create("Frame",{
        Name="CalBox", Size=UDim2.new(0,0,0,0),
        BackgroundColor3=Color3.fromRGB(82,130,235),
        BackgroundTransparency=0.80,
        BorderSizePixel=0,
        Active=false,
        Visible=false,
        ZIndex=10,
    }, screenGui)
    create("UIStroke",{Color=Color3.fromRGB(130,200,255),Thickness=2},calBox)
    -- Lưới 8x8 trực quan để căn khít từng ô bàn cờ ngay khi đang khoanh
    for i = 1, 7 do
        create("Frame",{
            Size=UDim2.new(0,1,1,0),
            Position=UDim2.new(i/8,0,0,0),
            BackgroundColor3=Color3.fromRGB(255,255,255),
            BackgroundTransparency=0.55,
            BorderSizePixel=0,
            Active=false,
            ZIndex=11,
        }, calBox)
        create("Frame",{
            Size=UDim2.new(1,0,0,1),
            Position=UDim2.new(0,0,i/8,0),
            BackgroundColor3=Color3.fromRGB(255,255,255),
            BackgroundTransparency=0.55,
            BorderSizePixel=0,
            Active=false,
            ZIndex=11,
        }, calBox)
    end
    calStartDot = create("Frame",{
        Name="CalStartDot", Size=UDim2.new(0,12,0,12),
        AnchorPoint=Vector2.new(0.5,0.5),
        BackgroundColor3=Color3.fromRGB(255,214,70),
        BorderSizePixel=0,
        Active=false,
        Visible=false,
        ZIndex=12,
    }, screenGui)
    create("UICorner",{CornerRadius=UDim.new(1,0)},calStartDot)
    create("UIStroke",{Color=Color3.fromRGB(20,24,34),Thickness=1.5},calStartDot)
end

local function updateCalPreview(p1, p2)
    if not calBox or not p1 or not p2 then return end
    local x1 = math.min(p1.X, p2.X)
    local y1 = math.min(p1.Y, p2.Y)
    local x2 = math.max(p1.X, p2.X)
    local y2 = math.max(p1.Y, p2.Y)
    local ix1, iy1 = math.floor(x1 + 0.5), math.floor(y1 + 0.5)
    local ix2, iy2 = math.floor(x2 + 0.5), math.floor(y2 + 0.5)
    calBox.Position = UDim2.new(0, ix1, 0, iy1)
    calBox.Size = UDim2.new(0, math.max(1, ix2 - ix1), 0, math.max(1, iy2 - iy1))
    calBox.Visible = true
end

local function isPointInsideGui(posLocal, guiObj)
    if not guiObj or not guiObj.Visible then return false end
    local p = toScreenPos(guiObj)
    local s = guiObj.AbsoluteSize
    return posLocal.X >= p.X and posLocal.X <= p.X + s.X
        and posLocal.Y >= p.Y and posLocal.Y <= p.Y + s.Y
end

local function showBoardOutline(rect, color, autoHideSec)
    if not rect or rect.w < 40 or rect.h < 40 then
        boardOutline.Visible = false
        return
    end
    outlineHideToken = outlineHideToken + 1
    local myToken = outlineHideToken
    local x1 = math.floor(rect.x + 0.5)
    local y1 = math.floor(rect.y + 0.5)
    local x2 = math.floor(rect.x + rect.w + 0.5)
    local y2 = math.floor(rect.y + rect.h + 0.5)
    boardOutline.Position = UDim2.new(0, x1, 0, y1)
    boardOutline.Size = UDim2.new(0, math.max(1, x2 - x1), 0, math.max(1, y2 - y1))
    boardOutlineStroke.Color = color or Color3.fromRGB(92, 168, 255)
    boardOutline.Visible = true
    if autoHideSec and autoHideSec > 0 then
        task.delay(autoHideSec, function()
            if outlineHideToken == myToken and boardOutline and boardOutline.Parent then
                boardOutline.Visible = false
            end
        end)
    end
end

local function showMoveHighlight(rect, isFlipped, fromStr, toStr)
    if not rect or rect.w < 40 or rect.h < 40 then
        clearMoveHighlight()
        return
    end
    local fSq = ChessHintEngine.parseSqName(fromStr)
    local tSq = ChessHintEngine.parseSqName(toStr)
    if not fSq or not tSq then
        clearMoveHighlight()
        return
    end
    local cellW = rect.w / 8
    local cellH = rect.h / 8
    local function placeBox(box, sq)
        local file = ChessHintEngine.sqFile(sq)
        local rank = ChessHintEngine.sqRank(sq)
        local col = isFlipped and (9 - file) or file
        local row = isFlipped and rank or (9 - rank)
        -- Làm tròn theo từng biên để không bị cộng dồn sai số 1px qua 8 cột/hàng
        local bx1 = math.floor(rect.x + (col - 1) * cellW + 0.5)
        local by1 = math.floor(rect.y + (row - 1) * cellH + 0.5)
        local bx2 = math.floor(rect.x + col * cellW + 0.5)
        local by2 = math.floor(rect.y + row * cellH + 0.5)
        box.Position = UDim2.new(0, bx1, 0, by1)
        box.Size = UDim2.new(0, math.max(1, bx2 - bx1), 0, math.max(1, by2 - by1))
        box.Visible = true
    end
    placeBox(moveFromBox, fSq)
    placeBox(moveToBox, tSq)
end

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
    local sb = getSafeBounds()
    local pw = POPUP_W * popupScale.Scale
    local ph = POPUP_H * popupScale.Scale
    local tx = sb.minX + 6
    local ty = sb.minY + (sb.h - ph) * 0.5
    if rect then
        if rect.x - pw - 10 >= sb.minX then
            tx = rect.x - pw - 10
            ty = rect.y + (rect.h - ph) * 0.5
        elseif rect.x + rect.w + pw + 10 <= sb.maxX then
            tx = rect.x + rect.w + 10
            ty = rect.y + (rect.h - ph) * 0.5
        else
            tx = sb.minX + (sb.w - pw) * 0.5
            ty = (rect.y - sb.minY > ph + 14) and (rect.y - ph - 8) or (sb.maxY - ph - 4)
        end
    end
    tx = math.max(sb.minX, math.min(math.max(sb.minX, sb.maxX - pw), math.floor(tx + 0.5)))
    ty = math.max(sb.minY, math.min(math.max(sb.minY, sb.maxY - ph), math.floor(ty + 0.5)))
    fenPopup.Position = UDim2.new(0, tx, 0, ty)
end

local function refreshFenPopupForRect(rect)
    local chosenFen, chosenSrc, chosenSummary = nil, nil, nil
    local statusMsg, statusColor = nil, Color3.fromRGB(205,212,230)

    -- 1. FEN thật từ game (nếu game có lưu StringValue/Attribute)
    local gameFen = findGameFEN(true)
    if gameFen then
        chosenFen, chosenSrc = gameFen, "Game"
        local st = ChessHintEngine.parseFEN(gameFen, true)
        statusMsg = string.format("Nguồn: Game FEN (%d quân) — hợp lệ", st and st.pieceCount or 0)
        statusColor = Color3.fromRGB(130,236,174)
    end

    -- 2. Đọc quân GUI / SpriteLearner trong đúng vùng người dùng khoanh tay
    local guiErr, guiDraft = nil, nil
    if not chosenFen and rect then
        local rf, rerr, rdraft, rsum = readBoardFromGuiRect(rect)
        if rf and rsum then
            chosenFen, chosenSrc, chosenSummary = rf, "Vùng khoanh tay", rsum
            OCR.lastBoardFlipped = rsum.isFlipped == true
            statusMsg = string.format("Khoanh tay: %d quân (W:%d B:%d)%s",
                rsum.pieceCount, rsum.whiteCount, rsum.blackCount,
                rsum.isFlipped and " | Lật Đen" or "")
            statusColor = Color3.fromRGB(130,236,174)
        else
            guiErr = rerr or guiErr
            guiDraft = rdraft
        end
    end

    -- 3. OCR pixel trong đúng vùng khoanh tay nếu executor có getpixelcolor
    local ocrDraft, ocrErr = nil, nil
    if not chosenFen and rect and hasPixelAPI() then
        local of, oerr, odraft = readBoardFromOCR()
        if of then
            chosenFen, chosenSrc = of, "OCR khoanh tay"
            statusMsg = "Nguồn: OCR vùng khoanh tay (hợp lệ)"
            statusColor = Color3.fromRGB(130,236,174)
        else
            ocrErr, ocrDraft = oerr, odraft
        end
    end

    if chosenFen then
        fenPopupBox.Text = chosenFen
        fenPopupBox.TextColor3 = Color3.fromRGB(170,235,195)
        lastPopupSource = chosenSrc
    elseif guiDraft then
        fenPopupBox.Text = guiDraft
        fenPopupBox.TextColor3 = Color3.fromRGB(255,214,130)
        lastPopupSource = nil
        statusMsg = tostring(guiErr or "Bản nháp nghi nhiễu — kiểm tra kỹ trước khi phân tích")
        statusColor = Color3.fromRGB(255,196,110)
    elseif ocrDraft then
        fenPopupBox.Text = ocrDraft
        fenPopupBox.TextColor3 = Color3.fromRGB(255,214,130)
        lastPopupSource = nil
        statusMsg = tostring(ocrErr or "Bản nháp OCR — kiểm tra kỹ trước khi phân tích")
        statusColor = Color3.fromRGB(255,196,110)
    else
        fenPopupBox.Text = ""
        fenPopupBox.TextColor3 = Color3.fromRGB(232,236,246)
        lastPopupSource = nil
        if not rect then
            statusMsg = "Chưa khoanh tay bàn cờ — hãy bấm 'Khoanh tay bàn cờ'"
        elseif not hasPixelAPI() then
            statusMsg = tostring(guiErr or "Chưa đọc được quân GUI (thiếu getpixelcolor) — xem Debug hoặc dán FEN")
        else
            statusMsg = tostring(ocrErr or guiErr or "Chưa đọc được FEN hợp lệ từ vùng này")
        end
        statusColor = Color3.fromRGB(255,190,120)
    end

    fenPopupStatus.Text = statusMsg
    fenPopupStatus.TextColor3 = statusColor
    fenCopyBtn.Text = "Copy FEN"
    positionFenPopupNearRect(rect)
    fenPopup.Visible = true
    return chosenFen, chosenSrc, chosenSummary, guiErr
end

local function finalizeManualRect(p1, p2)
    local x1 = math.min(p1.X, p2.X)
    local y1 = math.min(p1.Y, p2.Y)
    local x2 = math.max(p1.X, p2.X)
    local y2 = math.max(p1.Y, p2.Y)
    local w = x2 - x1
    local h = y2 - y1
    if w < 40 or h < 40 then
        calBannerText.Text = "Vùng quá nhỏ — chạm hoặc kéo rộng hơn!"
        return false
    end

    -- Giữ NGUYÊN 2 góc người dùng khoanh (không ép math.min làm co/lệch khung!)
    OCR.boardRect = { x = x1, y = y1, w = w, h = h }
    lastOCRSignature = nil
    lastFenProcessed = nil
    finishCalibrateUI(false)
    panel.Visible = true
    openBtn.Visible = false
    updateCalPreview(Vector2.new(x1, y1), Vector2.new(x2, y2))
    local boxRef = calBox
    if calStartDot then calStartDot.Visible = false end
    task.delay(1.2, function()
        if boxRef and boxRef.Parent then boxRef:Destroy() end
        if calBox == boxRef then calBox = nil end
    end)

    showBoardOutline(OCR.boardRect, Color3.fromRGB(92, 168, 255), 0)
    local gotFen, gotSrc, _, readErr = refreshFenPopupForRect(OCR.boardRect)
    if gotFen then
        bestMoveLabel.Text = "Đã khoanh & đọc hợp lệ!"
        bestMoveLabel.TextColor3 = Color3.fromRGB(130,236,174)
        detailLabel.Text = string.format("Vùng %dx%d | %s",
            math.floor(w + 0.5), math.floor(h + 0.5), tostring(gotSrc))
        statsLabel.Text = string.format("Tỉ lệ %.2f | Đã mở menu FEN", w / math.max(1, h))
        if hintEnabled then
            doHintFromFEN(gotFen, gotSrc, false, true, { rect = OCR.boardRect, isFlipped = OCR.lastBoardFlipped })
        end
    else
        clearMoveHighlight()
        bestMoveLabel.Text = "Đã lưu khung khoanh tay"
        bestMoveLabel.TextColor3 = Color3.fromRGB(255,210,120)
        detailLabel.Text = tostring(readErr or "Chưa đọc được quân hợp lệ trong vùng")
        statsLabel.Text = string.format("%dx%d | Tỉ lệ %.2f", math.floor(w + 0.5), math.floor(h + 0.5), w / math.max(1, h))
    end
    return true
end

local function startCalibrate()
    applyResponsiveLayout(false)
    calPrevPanelVisible = panel.Visible
    calPrevPopupVisible = fenPopup.Visible
    panel.Visible = false
    fenPopup.Visible = false
    openBtn.Visible = false

    calibrating = true
    calStep = 0
    calStart = nil
    calDragging = false
    calDragInput = nil
    calStartedAt = os.clock()
    createCalBoxWithGrid()
    calBannerText.Text = "Khoanh tay: chạm góc trên-trái (hoặc kéo)"
    calBanner.Visible = true
    bestMoveLabel.Text = "Đang khoanh tay..."
    bestMoveLabel.TextColor3 = Color3.fromRGB(255,222,130)
    detailLabel.Text = "Chạm 2 góc đối diện hoặc kéo thả bàn cờ"
    statsLabel.Text = ""
end

calCancelBtn.MouseButton1Click:Connect(function()
    if not calibrating then return end
    destroyCalVisuals()
    finishCalibrateUI(true)
    detailLabel.Text = "Đã huỷ khoanh tay"
end)

UserInputService.InputBegan:Connect(function(input)
    if not calibrating then return end
    if (os.clock() - calStartedAt) < 0.12 then return end
    if input.UserInputType == Enum.UserInputType.Touch or input.UserInputType == Enum.UserInputType.MouseButton1 then
        local pos = inputToScreenPos(input.Position)
        if isPointInsideGui(pos, calBanner) then return end
        if calStep == 0 then
            calStart = pos
            calStep = 1
            calDragging = true
            calDragInput = input
            if calStartDot then
                calStartDot.Position = UDim2.new(0, math.floor(pos.X + 0.5), 0, math.floor(pos.Y + 0.5))
                calStartDot.Visible = true
            end
            calBannerText.Text = "Kéo tới hoặc chạm góc đối diện bàn cờ"
        elseif calStep == 1 then
            finalizeManualRect(calStart, pos)
        end
    end
end)

UserInputService.InputChanged:Connect(function(input)
    if not calibrating or calStep ~= 1 or not calStart then return end
    if input.UserInputType == Enum.UserInputType.Touch or input.UserInputType == Enum.UserInputType.MouseMovement then
        local pos = inputToScreenPos(input.Position)
        updateCalPreview(calStart, pos)
    end
end)

UserInputService.InputEnded:Connect(function(input)
    if not calibrating or calStep ~= 1 or not calStart or not calDragging then return end
    if input.UserInputType == Enum.UserInputType.Touch or input.UserInputType == Enum.UserInputType.MouseButton1 then
        if input.UserInputType == Enum.UserInputType.Touch and calDragInput and input ~= calDragInput then
            return
        end
        calDragging = false
        calDragInput = nil
        local pos = inputToScreenPos(input.Position)
        local w = math.abs(pos.X - calStart.X)
        local h = math.abs(pos.Y - calStart.Y)
        -- Nếu người dùng kéo đủ lớn (>= 40x40) thì chốt luôn; nếu chỉ chạm nhẹ thì chờ chạm góc 2
        if w >= 40 and h >= 40 then
            finalizeManualRect(calStart, pos)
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
    local txt = fenPopupBox.Text:match("^%s*(.-)%s*$")
    if txt == "" then
        fenPopupStatus.Text = "Chưa có mã FEN! Hãy bấm Đọc lại, vào đầu ván để tự học ảnh, hoặc dán FEN tay"
        fenPopupStatus.TextColor3 = Color3.fromRGB(255,205,120)
        return
    end
    fenBox.Text = txt
    if doHintFromFEN then
        local ok = doHintFromFEN(txt, lastPopupSource or "Thủ công", true, true, activeHighlightCtx)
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
-- PHẦN 6: LOGIC HINT (CÓ XÁC MINH NƯỚC ĐI BẮT BUỘC)
-- ============================================================
-- (hintEnabled, autoDetectEnabled, searchToken, lastHintUci, lastFenProcessed đã khai báo ở PHẦN 5)

local function clearHintDisplay(msg, sub)
    bestMoveLabel.Text="Gợi ý: —"
    bestMoveLabel.TextColor3=Color3.fromRGB(182,190,212)
    detailLabel.Text=msg or ""
    statsLabel.Text=sub or ""
    clearMoveHighlight()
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

doHintFromFEN = function(rawFen, sourceLabel, isManual, forceRecompute, highlightCtx)
    local cleanFen, extractErr = ChessHintEngine.extractFEN(rawFen, isManual)
    if not cleanFen then
        if isManual then
            cancelSearch()
            clearMoveHighlight()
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
            clearMoveHighlight()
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
    activeHighlightCtx = highlightCtx or (OCR.boardRect and { rect = OCR.boardRect, isFlipped = OCR.lastBoardFlipped } or nil)
    if (not isManual) and (not fenBox:IsFocused()) then
        fenBox.Text = cleanFen
    end

    cancelSearch()
    local myToken = searchToken
    bestMoveLabel.Text = "Đang tính..."
    bestMoveLabel.TextColor3 = Color3.fromRGB(255,222,130)
    detailLabel.Text = formatTurn(state.turn) .. (sourceLabel and (" | "..sourceLabel) or "")
    statsLabel.Text = "Độ sâu tối đa: " .. tostring(selectedDepth)

    -- Sao chép state riêng để kiểm chứng nước đi an toàn trước khi hiển thị
    local verifyFen = cleanFen
    local hlCtx = activeHighlightCtx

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
            clearMoveHighlight()
            bestMoveLabel.Text="Chiếu hết!"
            bestMoveLabel.TextColor3=Color3.fromRGB(255,168,102)
            detailLabel.Text=formatTurn(res.turn).." không còn nước."
            statsLabel.Text=""
            lastHintUci = nil
            return
        elseif res.status=="stalemate" then
            clearMoveHighlight()
            bestMoveLabel.Text="Hòa cờ"
            bestMoveLabel.TextColor3=Color3.fromRGB(205,212,230)
            detailLabel.Text=formatTurn(res.turn).." hết nước."
            statsLabel.Text=""
            lastHintUci = nil
            return
        end

        -- Xác minh bắt buộc: ô đi phải có quân đúng lượt và nước đi phải hợp lệ 100%
        local vState = ChessHintEngine.parseFEN(verifyFen, false)
        local isLegal, legalErr = ChessHintEngine.verifyMove(vState, res.from, res.to, res.promotion)
        if not isLegal then
            clearMoveHighlight()
            bestMoveLabel.Text = "Đã chặn nước ảo"
            bestMoveLabel.TextColor3 = Color3.fromRGB(255,140,120)
            detailLabel.Text = tostring(legalErr or "Nước gợi ý không tồn tại")
            statsLabel.Text = ""
            lastHintUci = nil
            return
        end

        local ps = res.promotion and (" ("..(PROMO_NAMES_VI[res.promotion] or res.promotion)..")") or ""
        bestMoveLabel.Text=string.format("%s → %s%s",res.from,res.to,ps)
        bestMoveLabel.TextColor3=Color3.fromRGB(130,236,174)
        local pieceInfo = vState and vState.pieceCount and (string.format(" | %d quân", vState.pieceCount)) or ""
        detailLabel.Text=formatTurn(res.turn).." | "..formatEval(res)..pieceInfo..(sourceLabel and (" | "..sourceLabel) or "")
        statsLabel.Text=string.format("Sâu %d | %d nút | %dms",
            res.depth or 0, res.nodes or 0, math.floor((res.elapsed or 0)*1000))
        lastHintUci = res.uci

        if hlCtx and hlCtx.rect then
            showMoveHighlight(hlCtx.rect, hlCtx.isFlipped == true, res.from, res.to)
        else
            clearMoveHighlight()
        end
    end)
    return true
end

-- ============================================================
-- PHẦN 7: VÒNG LẶP ĐỌC LẠI VÙNG KHOANH TAY (KHÔNG TỰ KHOANH)
-- ============================================================
local autoLoopRunning = false

local function runAutoDetectOnce(forceScan)
    local fen, src, reason, summary = detectBestBoardFEN(forceScan)
    if fen then
        local hlCtx = nil
        if summary and summary.rect then
            hlCtx = { rect = summary.rect, isFlipped = summary.isFlipped == true }
            showBoardOutline(summary.rect, Color3.fromRGB(68, 224, 148), 0)
        elseif OCR.boardRect then
            hlCtx = { rect = OCR.boardRect, isFlipped = OCR.lastBoardFlipped }
            showBoardOutline(OCR.boardRect, Color3.fromRGB(68, 224, 148), 0)
        end
        doHintFromFEN(fen, src, false, false, hlCtx)
        return true
    end

    clearMoveHighlight()
    if OCR.boardRect then
        showBoardOutline(OCR.boardRect, Color3.fromRGB(255, 198, 96), 0)
    else
        hideBoardOutline()
    end
    cancelSearch()
    lastFenProcessed = nil
    lastValidFEN = nil
    bestMoveLabel.Text = OCR.boardRect and "Chưa đọc được bàn" or "Chưa khoanh tay"
    bestMoveLabel.TextColor3 = Color3.fromRGB(255,210,120)
    detailLabel.Text = reason or "Bấm 'Khoanh tay bàn cờ' để chọn vùng"
    statsLabel.Text = "Không tự khoanh — dùng khung khoanh tay"
    return false
end

local function startAutoLoop()
    if autoLoopRunning then return end
    autoLoopRunning = true
    task.spawn(function()
        while autoLoopRunning do
            if hintEnabled and autoDetectEnabled and not calibrating then
                local ok, err = pcall(runAutoDetectOnce, false)
                if not ok then
                    warn("[ngphu hub v10] Lỗi auto-loop:", err)
                end
            end
            task.wait(0.75)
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
        GuiBoard.cachedInfo = nil
        if autoDetectEnabled then
            runAutoDetectOnce(true)
            startAutoLoop()
        else
            doHintFromFEN(fenBox.Text, "Thủ công", true, true, activeHighlightCtx)
        end
    else
        toggleHintBtn.Text="Gợi ý: TẮT"
        toggleHintBtn.BackgroundColor3=Color3.fromRGB(64,69,86)
        cancelSearch()
        hideBoardOutline()
        clearHintDisplay("Đã tắt")
    end
end

toggleHintBtn.MouseButton1Click:Connect(function() setHintEnabled(not hintEnabled) end)

autoDetectBtn.MouseButton1Click:Connect(function()
    autoDetectEnabled = not autoDetectEnabled
    if autoDetectEnabled then
        autoDetectBtn.Text = "Đọc lại vùng khoanh: BẬT"
        autoDetectBtn.BackgroundColor3 = Color3.fromRGB(42,152,94)
        lastFenProcessed = nil
        lastOCRSignature = nil
        GameFEN.cachedInst = nil
        GuiBoard.cachedInfo = nil
        if hintEnabled then
            runAutoDetectOnce(true)
            startAutoLoop()
        end
    else
        autoDetectBtn.Text = "Đọc lại vùng khoanh: TẮT"
        autoDetectBtn.BackgroundColor3 = Color3.fromRGB(64,69,86)
        clearMoveHighlight()
    end
end)

calibrateBtn.MouseButton1Click:Connect(function()
    startCalibrate()
end)

clearRegionBtn.MouseButton1Click:Connect(function()
    OCR.boardRect = nil
    activeHighlightCtx = nil
    lastOCRSignature = nil
    lastFenProcessed = nil
    GuiBoard.cachedInfo = nil
    hideBoardOutline()
    clearMoveHighlight()
    destroyCalVisuals()
    bestMoveLabel.Text = "Đã xoá khung"
    bestMoveLabel.TextColor3 = Color3.fromRGB(205,212,230)
    detailLabel.Text = "Bấm 'Khoanh tay bàn cờ' để khoanh lại"
    statsLabel.Text = ""
end)

analyzeBtn.MouseButton1Click:Connect(function()
    doHintFromFEN(fenBox.Text, "Thủ công", true, true, activeHighlightCtx)
end)

debugBtn.MouseButton1Click:Connect(function()
    local found = debugScanGame()
    if found > 0 then
        detailLabel.Text = "Thấy " .. tostring(found) .. " FEN hợp lệ (xem F9)"
    elseif OCR.boardRect then
        detailLabel.Text = string.format("Khung %dx%d | đã in tọa độ (F9)",
            math.floor(OCR.boardRect.w + 0.5), math.floor(OCR.boardRect.h + 0.5))
    else
        detailLabel.Text = "Chưa khoanh tay | đã in tọa độ (F9)"
    end
end)

UserInputService.InputBegan:Connect(function(input, gp)
    if gp or calibrating then return end
    if input.KeyCode==Enum.KeyCode.M then
        if panel.Visible then
            panel.Visible = false
            openBtn.Visible = true
        else
            applyResponsiveLayout(false)
            panel.Visible = true
            openBtn.Visible = false
        end
    end
end)

screenGui.Destroying:Connect(function()
    autoLoopRunning = false
    calibrating = false
    cancelSearch()
    destroyCalVisuals()
    hideBoardOutline()
    clearMoveHighlight()
end)

print("=== [ngphu hub v10] ĐÃ TẢI ===")
print("1. Bấm ♟ / phím M để mở menu (đã căn vùng an toàn cho iPhone 12 Pro Max)")
print("2. Đã xoá tự động khoanh — bấm 'Khoanh tay bàn cờ' rồi chạm 2 góc hoặc kéo thả (có lưới 8x8)")
print("3. Đã chuẩn hoá tọa độ theo gốc ScreenGui thực tế để hết lệch tỉ lệ / tai thỏ / TopBar")
print("4. Bấm 'Quét FEN & tọa độ (debug)' để kiểm tra thông số trên F9")

end)

if not okRun then
    warn("[ngphu hub v10] LỖI KHỞI CHẠY:", errRun)
end
