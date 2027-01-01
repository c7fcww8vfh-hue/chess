--[[
    ngphu hub - Chess Hint v5 (Full)
    - Sửa lỗi hint lặp lại nước cũ (b1 -> c3)
    - Ưu tiên đọc FEN thật từ game (Phonk Chess / game cờ Roblox)
    - Fallback: tự theo dõi nước đi và cập nhật FEN cục bộ
    - Nút tròn kéo được + menu nhỏ gọn
    - Chạy trực tiếp trên Delta Executor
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

    function E.parseFEN(fen)
        if type(fen)~="string" then return nil,"FEN không hợp lệ" end
        local trimmed = fen:match("^%s*(.-)%s*$")
        if trimmed=="" then return nil,"FEN rỗng" end
        local parts = {}
        for tok in trimmed:gmatch("%S+") do parts[#parts+1]=tok end
        if #parts<2 then return nil,"FEN thiếu dữ liệu" end
        local board = {}
        for i=1,64 do board[i]=0 end
        local ranks = {}
        for r in (parts[1].."/"):gmatch("([^/]*)/") do ranks[#ranks+1]=r end
        if #ranks~=8 then return nil,"FEN phải 8 hàng" end
        local wk,bk = 0,0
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
                    local sq = toSq(file,rank)
                    board[sq]=p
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
        local ts = parts[2]; local turn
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
            if parsed then ep = parsed end
        end
        return {
            board=board, turn=turn, castling=castling, ep=ep,
            halfmove=tonumber(parts[5]) or 0,
            fullmove=tonumber(parts[6]) or 1,
            kingSq={[1]=wk,[-1]=bk},
        }, nil
    end

    -- Chuyển board 64 ô -> FEN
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

    -- Áp dụng 1 nước đi UCI (vd "b1c3", "e7e8q") lên state, trả về state mới
    -- trả về nil nếu nước đi không hợp lệ
    function E.applyUciMove(state, uci)
        if type(uci)~="string" or #uci<4 then return nil end
        local fromStr, toStr = uci:sub(1,2), uci:sub(3,4)
        local promoCh = (#uci>=5) and uci:sub(5,5) or nil
        local fromSq = parseSqName(fromStr)
        local toSq_ = parseSqName(toStr)
        if not fromSq or not toSq_ then return nil end
        local promo = promoCh and ({q=PIECE_Q,r=PIECE_R,b=PIECE_B,n=PIECE_N})[promoCh] or nil

        -- Tìm trong danh sách nước hợp lệ
        local moves = generateLegalMoves(state, false)
        local matched = nil
        for i=1,#moves do
            local mv = moves[i]
            if mv.from==fromSq and mv.to==toSq_ then
                if promo then
                    if mv.promo==promo then matched=mv break end
                else
                    if not mv.promo then matched=mv break end
                end
            end
        end
        if not matched then return nil end
        makeMove(state, matched)
        return state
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
                            if hasFlag(state.castling,CASTLE_WK) and board[6]==0 and board[7]==0
                                and not isSquareAttacked(state,6,-1) and not isSquareAttacked(state,7,-1) then
                                moves[#moves+1]={from=5,to=7,isCastle=true,cap=0}
                            end
                            if hasFlag(state.castling,CASTLE_WQ) and board[4]==0 and board[3]==0 and board[2]==0
                                and not isSquareAttacked(state,4,-1) and not isSquareAttacked(state,3,-1) then
                                moves[#moves+1]={from=5,to=3,isCastle=true,cap=0}
                            end
                        elseif us==-1 and sq==61 then
                            if hasFlag(state.castling,CASTLE_BK) and board[62]==0 and board[63]==0
                                and not isSquareAttacked(state,62,1) and not isSquareAttacked(state,63,1) then
                                moves[#moves+1]={from=61,to=63,isCastle=true,cap=0}
                            end
                            if hasFlag(state.castling,CASTLE_BQ) and board[60]==0 and board[59]==0 and board[58]==0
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
local UserInputService = game:GetService("UserInputService")
local CoreGui = game:GetService("CoreGui")
local localPlayer = Players.LocalPlayer

local GUI_NAME = "NgphuHubChessHintGui_v5"
local DEFAULT_FEN = "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1"
local PROMO_NAMES_VI = {q="Hậu", r="Xe", b="Tượng", n="Mã"}

-- Dọn GUI cũ
for _, parent in ipairs({CoreGui, localPlayer:FindFirstChild("PlayerGui")}) do
    if parent then
        for _, name in ipairs({"NgphuHubChessHintGui","NgphuHubChessHintGui_v4","NgphuHubChessHintGui_v5"}) do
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
    Size=UDim2.new(0,236,0,300),
    Position=UDim2.new(0.5,-118,0.5,-150),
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
    BackgroundTransparency=1, Text="ngphu hub",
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
    Text=DEFAULT_FEN, ClearTextOnFocus=false,
    Font=Enum.Font.Code, TextSize=10,
    TextTruncate=Enum.TextTruncate.AtEnd,
    TextXAlignment=Enum.TextXAlignment.Left,
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,5)},fenBox)
create("UIPadding",{PaddingLeft=UDim.new(0,6),PaddingRight=UDim.new(0,6)},fenBox)
create("UIStroke",{Color=Color3.fromRGB(58,65,86),Thickness=1},fenBox)

local analyzeBtn = create("TextButton",{
    Name="NutPhanTich", Size=UDim2.new(1,-16,0,26),
    Position=UDim2.new(0,8,0,180),
    BackgroundColor3=Color3.fromRGB(44,150,98),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamBold, TextSize=11, Text="Phân tích FEN",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,6)},analyzeBtn)

local resultBox = create("Frame",{
    Name="KhungKetQua", Size=UDim2.new(1,-16,0,70),
    Position=UDim2.new(0,8,0,212),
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
    Size=UDim2.new(1,-10,0,16), Position=UDim2.new(0,6,0,28),
    BackgroundTransparency=1, Text="Bật gợi ý để bắt đầu",
    TextColor3=Color3.fromRGB(205,212,230),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.Gotham, TextSize=10,
}, resultBox)

local statsLabel = create("TextLabel",{
    Size=UDim2.new(1,-10,0,14), Position=UDim2.new(0,6,0,48),
    BackgroundTransparency=1, Text="",
    TextColor3=Color3.fromRGB(148,158,182),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.Gotham, TextSize=9,
}, resultBox)

-- Nút debug nhỏ (ẩn) - chỉ để kiểm tra FEN game
local debugBtn = create("TextButton",{
    Name="NutDebug", Size=UDim2.new(1,-16,0,18),
    Position=UDim2.new(0,8,0,286),
    BackgroundColor3=Color3.fromRGB(45,50,66),
    TextColor3=Color3.fromRGB(200,206,224),
    Font=Enum.Font.Gotham, TextSize=9,
    Text="Quét FEN trong game (debug)",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,5)},debugBtn)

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
    end)
end
refreshDepthButtons()

-- ============================================================
-- PHẦN 3: KÉO DI CHUYỂN
-- ============================================================
local function makeDraggable(frame, dragHandle, onTap)
    local dragging, dragStart, startPos, moved = false, nil, nil, false
    dragHandle.InputBegan:Connect(function(input)
        if input.UserInputType==Enum.UserInputType.MouseButton1 or input.UserInputType==Enum.UserInputType.Touch then
            dragging = true
            moved = false
            dragStart = input.Position
            startPos = frame.Position
        end
    end)
    UserInputService.InputChanged:Connect(function(input)
        if not dragging then return end
        if input.UserInputType==Enum.UserInputType.MouseMovement or input.UserInputType==Enum.UserInputType.Touch then
            local d = input.Position - dragStart
            if math.abs(d.X) > 3 or math.abs(d.Y) > 3 then moved = true end
            local newX = startPos.X.Offset + d.X
            local newY = startPos.Y.Offset + d.Y
            local vp = workspace.CurrentCamera.ViewportSize
            local size = frame.AbsoluteSize
            newX = math.max(0, math.min(vp.X - size.X, newX))
            newY = math.max(0, math.min(vp.Y - size.Y, newY))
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
makeDraggable(openBtn, openBtn, function()
    panel.Visible = true
    openBtn.Visible = false
end)

closeBtn.MouseButton1Click:Connect(function()
    panel.Visible = false
    openBtn.Visible = true
end)

-- ============================================================
-- PHẦN 4: ĐỌC FEN TỪ GAME (ưu tiên số 1)
-- ============================================================
local GameFEN = {
    cachedPath = nil,
    cachedType = nil, -- "StringValue" hoặc "Attribute"
    cachedAttrName = nil,
}

-- Quét toàn bộ game để tìm FEN
local function findGameFEN()
    -- Nếu đã cache thì kiểm tra lại
    if GameFEN.cachedPath then
        local obj = game:FindFirstChild(GameFEN.cachedPath, true)
        if obj then
            if GameFEN.cachedType == "StringValue" and obj:IsA("StringValue") then
                return obj.Value
            elseif GameFEN.cachedType == "Attribute" then
                local v = obj:GetAttribute(GameFEN.cachedAttrName)
                if type(v) == "string" then return v end
            end
        end
        -- Cache hỏng -> reset
        GameFEN.cachedPath = nil
    end

    -- Quét tìm FEN
    for _, d in ipairs(game:GetDescendants()) do
        -- StringValue
        if d:IsA("StringValue") then
            local v = d.Value
            if type(v) == "string" and v:find("/") and v:find(" ") then
                -- Kiểm tra dạng FEN (có / và khoảng trắng, >= 8 dấu /)
                local _, cnt = v:gsub("/", "")
                if cnt >= 7 then
                    GameFEN.cachedPath = d:GetFullName()
                    GameFEN.cachedType = "StringValue"
                    return v
                end
            end
        end
        -- Attributes
        local attrs = d:GetAttributes()
        for k, v in pairs(attrs) do
            if type(v) == "string" and v:find("/") then
                local _, cnt = v:gsub("/", "")
                if cnt >= 7 then
                    GameFEN.cachedPath = d:GetFullName()
                    GameFEN.cachedType = "Attribute"
                    GameFEN.cachedAttrName = k
                    return v
                end
            end
        end
    end

    return nil
end

-- In kết quả quét ra console (cho nút debug)
local function debugScanGame()
    print("=== [ngphu hub] QUÉT FEN TRONG GAME ===")
    local found = 0
    for _, d in ipairs(game:GetDescendants()) do
        if d:IsA("StringValue") then
            local v = d.Value
            if type(v) == "string" and v:find("/") then
                local _, cnt = v:gsub("/", "")
                if cnt >= 7 then
                    print("[StringValue]", d:GetFullName(), "=", v)
                    found = found + 1
                end
            end
        end
        local attrs = d:GetAttributes()
        for k, v in pairs(attrs) do
            if type(v) == "string" and v:find("/") then
                local _, cnt = v:gsub("/", "")
                if cnt >= 7 then
                    print("[Attribute]", d:GetFullName(), k, "=", v)
                    found = found + 1
                end
            end
        end
    end
    -- Quét RemoteEvent/RemoteFunction liên quan
    for _, d in ipairs(game:GetDescendants()) do
        if d:IsA("RemoteEvent") or d:IsA("RemoteFunction") then
            local n = d.Name:lower()
            if n:find("move") or n:find("chess") or n:find("board") or n:find("fen") or n:find("submit") or n:find("state") then
                print("[Remote]", d.ClassName, d:GetFullName())
            end
        end
    end
    print("=== Tổng FEN tìm thấy:", found, "===")
    return found
end

-- ============================================================
-- PHẦN 5: THEO DÕI NƯỚC ĐI (fallback)
-- ============================================================
-- Lưu state cục bộ, tự áp dụng nước đi để cập nhật FEN
local localState = nil

local function rebuildLocalState(fen)
    local state = ChessHintEngine.parseFEN(fen)
    if state then
        localState = state
        return true
    end
    return false
end

-- Áp dụng nước đi UCI lên localState (nếu hợp lệ)
local function applyMoveToLocalState(uci)
    if not localState then return false end
    -- Tạo bản sao để tránh hỏng nếu nước đi sai
    local fen = ChessHintEngine.boardToFEN(localState.board, localState.turn, localState.castling, localState.ep)
    local backup = ChessHintEngine.parseFEN(fen)
    local res = ChessHintEngine.applyUciMove(localState, uci)
    if not res then
        localState = backup
        return false
    end
    return true
end

-- ============================================================
-- PHẦN 6: LOGIC HINT
-- ============================================================
local hintEnabled = false
local autoDetectEnabled = true
local searchToken = 0
local lastHintUci = nil      -- nước gợi ý gần nhất
local lastFenProcessed = nil -- FEN đã xử lý

local function clearHintDisplay(msg)
    bestMoveLabel.Text="Gợi ý: —"
    bestMoveLabel.TextColor3=Color3.fromRGB(182,190,212)
    detailLabel.Text=msg or ""
    statsLabel.Text=""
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

-- Chạy hint cho một FEN cụ thể
local function doHintFromFEN(fen, sourceLabel)
    if not fen or fen == "" then return end
    if fen == lastFenProcessed then return end -- đã xử lý rồi, tránh lặp
    lastFenProcessed = fen

    local state, err = ChessHintEngine.parseFEN(fen)
    if not state then
        bestMoveLabel.Text = "Lỗi FEN"
        bestMoveLabel.TextColor3 = Color3.fromRGB(255,120,120)
        detailLabel.Text = tostring(err)
        return
    end
    rebuildLocalState(fen)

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
                    return (not hintEnabled) or (myToken~=searchToken)
                end,
            })
        end)
        if myToken~=searchToken or not hintEnabled then return end
        if not ok or type(res)~="table" or res.cancelled then return end
        if res.status=="checkmate" then
            bestMoveLabel.Text="Chiếu hết!"
            bestMoveLabel.TextColor3=Color3.fromRGB(255,168,102)
            detailLabel.Text=formatTurn(res.turn).." không còn nước."
            lastHintUci = nil
            return
        elseif res.status=="stalemate" then
            bestMoveLabel.Text="Hòa cờ"
            detailLabel.Text=formatTurn(res.turn).." hết nước."
            lastHintUci = nil
            return
        end
        local ps = res.promotion and (" ("..(PROMO_NAMES_VI[res.promotion] or res.promotion)..")") or ""
        bestMoveLabel.Text=string.format("%s → %s%s",res.from,res.to,ps)
        bestMoveLabel.TextColor3=Color3.fromRGB(130,236,174)
        detailLabel.Text=formatTurn(res.turn).." | "..formatEval(res)
        statsLabel.Text=string.format("Sâu %d | %d nút | %dms",
            res.depth or 0, res.nodes or 0, math.floor((res.elapsed or 0)*1000))
        lastHintUci = res.uci
    end)
end

-- ============================================================
-- PHẦN 7: VÒNG LẶP TỰ ĐỘNG
-- ============================================================
local autoLoopRunning = false
local lastGameFEN = nil
local lastMoveDetectFEN = nil

local function startAutoLoop()
    if autoLoopRunning then return end
    autoLoopRunning = true
    task.spawn(function()
        while autoLoopRunning do
            if hintEnabled then
                local fen = nil
                local src = nil

                if autoDetectEnabled then
                    -- Ưu tiên 1: đọc FEN thật từ game
                    fen = findGameFEN()
                    if fen then
                        src = "Game"
                    else
                        -- Ưu tiên 2: OCR pixel (chỉ khi game không có FEN)
                        -- Bỏ qua vì OCR pixel không đáng tin trên game 2D
                        src = nil
                    end
                end

                -- Ưu tiên 3 (fallback): dùng localState đã cập nhật qua nước đi
                if not fen and localState then
                    fen = ChessHintEngine.boardToFEN(localState.board, localState.turn, localState.castling, localState.ep)
                    src = "Cục bộ"
                end

                -- Ưu tiên 4 (cuối cùng): FEN thủ công từ ô nhập
                if not fen then
                    fen = fenBox.Text
                    src = "Thủ công"
                end

                if fen and fen ~= lastGameFEN then
                    lastGameFEN = fen
                    doHintFromFEN(fen, src)
                end
            end
            task.wait(1.0)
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
        lastGameFEN = nil
        lastFenProcessed = nil
        if autoDetectEnabled then
            startAutoLoop()
        else
            doHintFromFEN(fenBox.Text, "Thủ công")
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
        lastGameFEN = nil
        lastFenProcessed = nil
        if hintEnabled then startAutoLoop() end
    else
        autoDetectBtn.Text = "Tự động đọc bàn: TẮT"
        autoDetectBtn.BackgroundColor3 = Color3.fromRGB(64,69,86)
    end
end)

analyzeBtn.MouseButton1Click:Connect(function()
    lastGameFEN = nil
    lastFenProcessed = nil
    doHintFromFEN(fenBox.Text, "Thủ công")
end)

debugBtn.MouseButton1Click:Connect(function()
    debugScanGame()
    print("[ngphu hub] Xem console (F9) để biết kết quả quét.")
end)

-- Hook phím để cập nhật nước đi thủ công (nếu bạn biết mình vừa đi)
-- VD bấm phím gán UCI vào console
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

-- In hướng dẫn ra console
print("=== [ngphu hub v5] ĐÃ TẢI ===")
print("1. Bấm nút tròn ♟ hoặc phím M để mở menu")
print("2. Bấm 'Quét FEN trong game (debug)' để xem game có lưu FEN không")
print("3. Nếu có FEN -> bật 'Gợi ý: BẬT' + 'Tự động đọc bàn: BẬT' -> hint liên tục")
print("4. Nếu KHÔNG có FEN -> gửi output console cho mình để điều chỉnh")

end)

if not okRun then
    warn("[ngphu hub v5] LỖI KHỞI CHẠY:", errRun)
end
