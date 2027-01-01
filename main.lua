--[[
    ngphu hub - Chess Hint v2 (Auto Detect cho Delta)
    - Tự đọc bàn cờ từ màn hình → FEN → gợi ý liên tục
    - Vẫn giữ chế độ nhập FEN thủ công để dự phòng
    - Chạy trực tiếp trong Delta Executor
]]

-- ============================================================
-- PHẦN 1: ENGINE (giữ nguyên từ bản cũ)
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
        if trimmed=="" then trimmed = "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1" end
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
        if cs~="-"{ then
        end
        if cs~="-" then
            for j=1,#cs do
                local ch=cs:sub(j,j)
                if ch=="K" then castling=hasFlag(castling,CASTLE_WK) and castling or (castling+CASTLE_WK)
                elseif ch=="Q" then castling=hasFlag(castling,CASTLE_WQ) and castling or (castling+CASTLE_WQ)
                elseif ch=="k" then castling=hasFlag(castling,CASTLE_BK) and castling or (castling+CASTLE_BK)
                elseif ch=="q" then castling=hasFlag(castling,CASTLE_BQ) and castling or (castling+CASTLE_BQ)
                else return nil,"Nhập thành sai: "..ch end
            end
        end
        local ep = 0
        local eps = parts[4] or "-"
        if eps~="-" then
            local parsed = parseSqName(eps)
            if not parsed then return nil,"EP sai: "..eps end
            ep = parsed
        end
        return {
            board=board, turn=turn, castling=castling, ep=ep,
            halfmove=tonumber(parts[5]) or 0,
            fullmove=tonumber(parts[6]) or 1,
            kingSq={[1]=wk,[-1]=bk},
        }, nil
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
-- PHẦN 2: OCR ĐỌC BÀN CỜ TỪ MÀN HÌNH
-- ============================================================
local Players = game:GetService("Players")
local UserInputService = game:GetService("UserInputService")
local CoreGui = game:GetService("CoreGui")
local Workspace = game:GetService("Workspace")
local localPlayer = Players.LocalPlayer

local GUI_NAME = "NgphuHubChessHintGui"
local DEFAULT_FEN = "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1"
local PROMO_NAMES_VI = {q="Hậu", r="Xe", b="Tượng", n="Mã"}

for _, parent in ipairs({CoreGui, localPlayer:FindFirstChild("PlayerGui")}) do
    if parent then
        local old = parent:FindFirstChild(GUI_NAME)
        if old then old:Destroy() end
    end
end

local function create(cls,props,parent)
    local inst = Instance.new(cls)
    for k,v in pairs(props) do inst[k]=v end
    if parent then inst.Parent=parent end
    return inst
end

local guiParent = CoreGui
local okCore = pcall(function() return CoreGui:GetFullName() end)
if not okCore then guiParent = localPlayer:WaitForChild("PlayerGui") end

local screenGui = create("ScreenGui",{
    Name=GUI_NAME, ResetOnSpawn=false, IgnoreGuiInset=true,
    ZIndexBehavior=Enum.ZIndexBehavior.Sibling,
}, guiParent)

-- Biến trạng thái OCR
local OCR = {
    enabled = true,
    boardRect = nil,      -- {x,y,w,h} trên màn hình (pixel)
    lastFEN = nil,
    lastMove = nil,
    detectedTurn = "w",
    lastChangeTime = 0,
    boardColorLight = Color3.fromRGB(240,217,181),
    boardColorDark = Color3.fromRGB(181,136,99),
}

-- Chế độ đọc bàn cờ: dùng ViewportPointToRay + Color3 của pixel
-- Delta cung cấp hàm `getfenv`, `Drawing`, `workspace.CurrentCamera:WorldToViewportPoint`
-- Để đơn giản và ổn định, ta đọc bằng cách chụp màn hình (getPixels) nếu có,
-- còn không thì dùng bộ đọc boardRect người dùng chọn.

local function getScreenPixel(x, y)
    -- Thử các API chụp màn hình phổ biến của executor
    if getpixelcolor then
        local ok, c = pcall(getpixelcolor, x, y)
        if ok and typeof(c) == "Color3" then return c end
    end
    if getPixelColor then
        local ok, c = pcall(getPixelColor, x, y)
        if ok and typeof(c) == "Color3" then return c end
    end
    return nil
end

-- Đọc bàn cờ bằng cách quét các ô trên màn hình theo boardRect
-- Phân biệt quân trắng/đen theo độ sáng pixel giữa ô và viền
local function sampleCell(centerX, centerY, size)
    -- Lấy 5 điểm: tâm + 4 góc trong ô để phân biệt quân (sẫm/sáng so với nền ô)
    local samples = {
        {centerX, centerY},
        {centerX - size*0.28, centerY - size*0.28},
        {centerX + size*0.28, centerY - size*0.28},
        {centerX - size*0.28, centerY + size*0.28},
        {centerX + size*0.28, centerY + size*0.28},
    }
    local dark, light = 0, 0
    for _, p in ipairs(samples) do
        local c = getScreenPixel(p[1], p[2])
        if c then
            local lum = 0.299*c.R + 0.587*c.G + 0.114*c.B
            if lum < 0.35 then dark = dark + 1
            elseif lum > 0.75 then light = light + 1 end
        end
    end
    return dark, light
end

-- Phân loại quân cờ dựa vào mẫu tâm (đen/sáng)
local function classifyCell(centerX, centerY, size, isLightSquare)
    local dark, light = sampleCell(centerX, centerY, size)
    local total = dark + light
    if total == 0 then return 0 end
    -- Ô trống: đa số pixel giống màu nền ô (không sẫm đen, không trắng tinh)
    if dark >= 3 then return -1 end  -- quân đen
    if light >= 3 then return 1 end  -- quân trắng
    -- fallback: xét tâm
    local c = getScreenPixel(centerX, centerY)
    if not c then return 0 end
    local lum = 0.299*c.R + 0.587*c.G + 0.114*c.B
    if isLightSquare then
        if lum < 0.45 then return -1 end
        if lum > 0.85 then return 1 end
    else
        if lum < 0.30 then return -1 end
        if lum > 0.70 then return 1 end
    end
    return 0
end

-- Xác định loại quân (P/N/B/R/Q/K) bằng đặc trưng độ rộng/kích thước quân
-- Đây là heuristic đơn giản; với game cụ thể, cần hiệu chỉnh thêm.
local function detectPieceType(centerX, centerY, size, isWhite)
    -- Đếm số pixel sẫm/sáng trong vùng bao quanh tâm
    local cx, cy = centerX, centerY
    local step = math.max(2, math.floor(size / 12))
    local dark, light = 0, 0
    for dx = -size*0.35, size*0.35, step do
        for dy = -size*0.35, size*0.35, step do
            local c = getScreenPixel(cx + dx, cy + dy)
            if c then
                local lum = 0.299*c.R + 0.587*c.G + 0.114*c.B
                if lum < 0.35 then dark = dark + 1
                elseif lum > 0.75 then light = light + 1 end
            end
        end
    end
    local count = isWhite and light or dark
    -- Ước lượng theo diện tích chiếm chỗ
    local areaRatio = count / math.max(1, (size*0.7/step)^2)
    if areaRatio < 0.15 then return 1      -- Tốt (nhỏ)
    elseif areaRatio < 0.28 then return 2  -- Mã/Tượng
    elseif areaRatio < 0.45 then return 4  -- Xe
    elseif areaRatio < 0.60 then return 5  -- Hậu
    else return 6 end                       -- Vua
end

-- Đọc toàn bộ bàn cờ từ boardRect thành FEN (chỉ phần thế cờ, lượt đi lấy từ UI)
local function readBoardToFEN()
    if not OCR.boardRect or not OCR.enabled then return nil end
    if not getpixelcolor and not getPixelColor then return nil end

    local br = OCR.boardRect
    local cellW = br.w / 8
    local cellH = br.h / 8
    local ranks = {}
    local whiteKingSq, blackKingSq = nil, nil

    for rankIdx = 1, 8 do
        local row = {}
        local emptyCount = 0
        for fileIdx = 1, 8 do
            local cx = br.x + (fileIdx - 0.5) * cellW
            local cy = br.y + (rankIdx - 0.5) * cellH
            -- rankIdx=1 là hàng 8 (trên cùng), rankIdx=8 là hàng 1
            local isLight = ((fileIdx + rankIdx) % 2 == 0)
            local color = classifyCell(cx, cy, math.min(cellW, cellH), isLight)
            if color == 0 then
                emptyCount = emptyCount + 1
            else
                if emptyCount > 0 then row[#row+1] = tostring(emptyCount) emptyCount = 0 end
                local ptype = detectPieceType(cx, cy, math.min(cellW, cellH), color == 1)
                local char
                if color == 1 then
                    char = ({[1]="P",[2]="N",[3]="B",[4]="R",[5]="Q",[6]="K"})[ptype]
                    if ptype == 6 then whiteKingSq = {fileIdx, rankIdx} end
                else
                    char = ({[1]="p",[2]="n",[3]="b",[4]="r",[5]="q",[6]="k"})[ptype]
                    if ptype == 6 then blackKingSq = {fileIdx, rankIdx} end
                end
                row[#row+1] = char or "P"
            end
        end
        if emptyCount > 0 then row[#row+1] = tostring(emptyCount) end
        ranks[#ranks+1] = table.concat(row)
    end

    -- Xác định lượt đi: mặc định "w" (có thể cải tiến bằng cách đọc chữ "Lượt đi của bạn")
    local turn = OCR.detectedTurn or "w"
    return table.concat(ranks, "/") .. " " .. turn .. " - - 0 1"
end

-- ============================================================
-- PHẦN 3: UI
-- ============================================================
local menuOpen = false
local hintEnabled = false
local autoDetectEnabled = true
local searchToken = 0
local selectedDepth = 3

local openBtn = create("TextButton",{
    Name="NutMoMenu", Size=UDim2.new(0,148,0,38),
    Position=UDim2.new(0,16,0.5,-19),
    BackgroundColor3=Color3.fromRGB(24,27,36),
    TextColor3=Color3.fromRGB(242,245,252),
    Font=Enum.Font.GothamBold, TextSize=14, Text="ngphu hub (M)",
    AutoButtonColor=true,
}, screenGui)
create("UICorner",{CornerRadius=UDim.new(0,10)},openBtn)
create("UIStroke",{Color=Color3.fromRGB(82,130,235),Thickness=1.4},openBtn)

local panel = create("Frame",{
    Name="KhungMenuNgphuHub", Size=UDim2.new(0,330,0,380),
    Position=UDim2.new(0,16,0.5,-190),
    BackgroundColor3=Color3.fromRGB(20,22,30),
    Visible=false, Active=true,
}, screenGui)
create("UICorner",{CornerRadius=UDim.new(0,12)},panel)
create("UIStroke",{Color=Color3.fromRGB(72,82,110),Thickness=1.2},panel)

local header = create("Frame",{
    Name="ThanhTieuDe", Size=UDim2.new(1,0,0,48),
    BackgroundColor3=Color3.fromRGB(29,33,45),
    BorderSizePixel=0, Active=true,
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,12)},header)
create("Frame",{
    Size=UDim2.new(1,0,0,12), Position=UDim2.new(0,0,1,-12),
    BackgroundColor3=Color3.fromRGB(29,33,45), BorderSizePixel=0,
}, header)
create("TextLabel",{
    Size=UDim2.new(1,-60,0,24), Position=UDim2.new(0,14,0,5),
    BackgroundTransparency=1, Text="ngphu hub",
    TextColor3=Color3.fromRGB(245,247,255),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamBold, TextSize=17,
}, header)
create("TextLabel",{
    Size=UDim2.new(1,-60,0,16), Position=UDim2.new(0,14,0,27),
    BackgroundTransparency=1, Text="Gợi ý nước đi cờ vua (Tự động)",
    TextColor3=Color3.fromRGB(145,175,240),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamSemibold, TextSize=11,
}, header)

local closeBtn = create("TextButton",{
    Name="NutDong", Size=UDim2.new(0,30,0,30),
    Position=UDim2.new(1,-40,0.5,-15),
    BackgroundColor3=Color3.fromRGB(48,53,70),
    TextColor3=Color3.fromRGB(235,238,246),
    Font=Enum.Font.GothamBold, TextSize=14, Text="X",
}, header)
create("UICorner",{CornerRadius=UDim.new(0,7)},closeBtn)

local toggleHintBtn = create("TextButton",{
    Name="NutBatTatGoiY", Size=UDim2.new(1,-28,0,36),
    Position=UDim2.new(0,14,0,58),
    BackgroundColor3=Color3.fromRGB(64,69,86),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamBold, TextSize=14,
    Text="Gợi ý nước đi: TẮT",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,8)},toggleHintBtn)

-- Nút bật chế độ tự động đọc bàn cờ
local autoDetectBtn = create("TextButton",{
    Name="NutTuDong", Size=UDim2.new(1,-28,0,30),
    Position=UDim2.new(0,14,0,100),
    BackgroundColor3=Color3.fromRGB(42,152,94),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamSemibold, TextSize=12,
    Text="Chế độ tự động đọc bàn cờ: BẬT",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,6)},autoDetectBtn)

create("TextLabel",{
    Size=UDim2.new(1,-28,0,18), Position=UDim2.new(0,14,0,136),
    BackgroundTransparency=1, Text="Mức độ phân tích:",
    TextColor3=Color3.fromRGB(188,195,215),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamSemibold, TextSize=12,
}, panel)

local depthFrame = create("Frame",{
    Size=UDim2.new(1,-28,0,30), Position=UDim2.new(0,14,0,156),
    BackgroundTransparency=1,
}, panel)
create("UIListLayout",{
    FillDirection=Enum.FillDirection.Horizontal,
    Padding=UDim.new(0,6),
}, depthFrame)

local depthButtons = {}
local depthOptions = {
    {depth=2, label="Nhanh (2)"},
    {depth=3, label="Cân bằng (3)"},
    {depth=4, label="Sâu (4)"},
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

create("TextLabel",{
    Size=UDim2.new(1,-104,0,18), Position=UDim2.new(0,14,0,196),
    BackgroundTransparency=1, Text="Thế cờ (mã FEN thủ công):",
    TextColor3=Color3.fromRGB(188,195,215),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamSemibold, TextSize=12,
}, panel)

local resetFenBtn = create("TextButton",{
    Name="NutDatLaiFEN", Size=UDim2.new(0,72,0,20),
    Position=UDim2.new(1,-86,0,194),
    BackgroundColor3=Color3.fromRGB(40,45,60),
    TextColor3=Color3.fromRGB(205,214,235),
    Font=Enum.Font.GothamSemibold, TextSize=11, Text="Mặc định",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,5)},resetFenBtn)

local fenBox = create("TextBox",{
    Name="ONhapFEN", Size=UDim2.new(1,-122,0,32),
    Position=UDim2.new(0,14,0,218),
    BackgroundColor3=Color3.fromRGB(13,15,21),
    TextColor3=Color3.fromRGB(232,236,246),
    PlaceholderText="Dán mã FEN...",
    PlaceholderColor3=Color3.fromRGB(122,130,150),
    Text=DEFAULT_FEN, ClearTextOnFocus=false,
    Font=Enum.Font.Code, TextSize=11,
    TextTruncate=Enum.TextTruncate.AtEnd,
    TextXAlignment=Enum.TextXAlignment.Left,
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,6)},fenBox)
create("UIPadding",{PaddingLeft=UDim.new(0,8),PaddingRight=UDim.new(0,8)},fenBox)
create("UIStroke",{Color=Color3.fromRGB(58,65,86),Thickness=1},fenBox)

local analyzeBtn = create("TextButton",{
    Name="NutPhanTich", Size=UDim2.new(0,88,0,32),
    Position=UDim2.new(1,-102,0,218),
    BackgroundColor3=Color3.fromRGB(44,150,98),
    TextColor3=Color3.fromRGB(255,255,255),
    Font=Enum.Font.GothamBold, TextSize=13, Text="Phân tích",
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,6)},analyzeBtn)

local resultBox = create("Frame",{
    Name="KhungKetQua", Size=UDim2.new(1,-28,0,86),
    Position=UDim2.new(0,14,0,260),
    BackgroundColor3=Color3.fromRGB(29,33,45),
}, panel)
create("UICorner",{CornerRadius=UDim.new(0,8)},resultBox)

local bestMoveLabel = create("TextLabel",{
    Size=UDim2.new(1,-16,0,28), Position=UDim2.new(0,8,0,6),
    BackgroundTransparency=1, Text="Gợi ý: —",
    TextColor3=Color3.fromRGB(140,232,178),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.GothamBold, TextSize=17,
}, resultBox)

local detailLabel = create("TextLabel",{
    Size=UDim2.new(1,-16,0,20), Position=UDim2.new(0,8,0,34),
    BackgroundTransparency=1, Text="Bật gợi ý rồi bấm Phân tích.",
    TextColor3=Color3.fromRGB(205,212,230),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.Gotham, TextSize=12,
}, resultBox)

local statsLabel = create("TextLabel",{
    Size=UDim2.new(1,-16,0,18), Position=UDim2.new(0,8,0,58),
    BackgroundTransparency=1, Text="Phím tắt: M để mở/ẩn menu",
    TextColor3=Color3.fromRGB(148,158,182),
    TextXAlignment=Enum.TextXAlignment.Left,
    Font=Enum.Font.Gotham, TextSize=11,
}, resultBox)

-- ============================================================
-- PHẦN 4: LOGIC TỰ ĐỘNG ĐỌC + HINT LIÊN TỤC
-- ============================================================
local function clearHintDisplay(msg)
    bestMoveLabel.Text="Gợi ý: —"
    bestMoveLabel.TextColor3=Color3.fromRGB(182,190,212)
    detailLabel.Text=msg or "Đã tắt gợi ý."
    statsLabel.Text="Phím tắt: M để mở/ẩn menu"
end

local function cancelSearch() searchToken = searchToken + 1 end

local function formatEval(res)
    if res.mateIn then
        if res.mateIn>0 then return "Chiếu hết sau "..tostring(res.mateIn).." nước" end
        return "Bị chiếu hết sau "..tostring(-res.mateIn).." nước"
    end
    local cp=(res.score or 0)/100
    if cp>=0 then return string.format("Điểm đánh giá: +%.2f",cp) end
    return string.format("Điểm đánh giá: %.2f",cp)
end

local function formatTurn(turn)
    if turn==1 then return "Lượt Trắng" elseif turn==-1 then return "Lượt Đen" end
    return ""
end

-- Tìm khung bàn cờ tự động từ camera (dùng bounding box của bàn cờ nếu là Part/Model có tên "Board")
local function autoFindBoardRect()
    -- Thử tìm Part/Model tên chứa "board" trong Workspace
    local found = nil
    for _, desc in ipairs(Workspace:GetDescendants()) do
        if desc:IsA("BasePart") then
            local n = string.lower(desc.Name)
            if n:find("board") or n:find("chess") or n:find("banco") then
                local cam = Workspace.CurrentCamera
                if cam then
                    local corners = {
                        Vector3.new(desc.Position.X-desc.Size.X/2, desc.Position.Y, desc.Position.Z-desc.Size.Z/2),
                        Vector3.new(desc.Position.X+desc.Size.X/2, desc.Position.Y, desc.Position.Z-desc.Size.Z/2),
                        Vector3.new(desc.Position.X-desc.Size.X/2, desc.Position.Y, desc.Position.Z+desc.Size.Z/2),
                        Vector3.new(desc.Position.X+desc.Size.X/2, desc.Position.Y, desc.Position.Z+desc.Size.Z/2),
                    }
                    local minX,minY,maxX,maxY = math.huge,math.huge,-math.huge,-math.huge
                    for _,c in ipairs(corners) do
                        local vp,inView = cam:WorldToViewportPoint(c)
                        if inView then
                            if vp.X<minX then minX=vp.X end
                            if vp.Y<minY then minY=vp.Y end
                            if vp.X>maxX then maxX=vp.X end
                            if vp.Y>maxY then maxY=vp.Y end
                        end
                    end
                    if maxX>minX and maxY>minY then
                        found = {x=minX, y=minY, w=maxX-minX, h=maxY-minY}
                        break
                    end
                end
            end
        end
    end
    return found
end

-- Vòng lặp tự động: đọc bàn cờ → FEN → hint
local autoLoopRunning = false
local function startAutoLoop()
    if autoLoopRunning then return end
    autoLoopRunning = true
    task.spawn(function()
        while autoLoopRunning do
            if hintEnabled and autoDetectEnabled then
                local rect = OCR.boardRect or autoFindBoardRect()
                if rect then
                    OCR.boardRect = rect
                    local fen = readBoardToFEN()
                    if fen and fen ~= OCR.lastFEN then
                        OCR.lastFEN = fen
                        OCR.lastChangeTime = os.clock()
                        local state, err = ChessHintEngine.parseFEN(fen)
                        if state then
                            fenBox.Text = fen
                            cancelSearch()
                            local myToken = searchToken
                            bestMoveLabel.Text = "Đang tính..."
                            bestMoveLabel.TextColor3 = Color3.fromRGB(255,222,130)
                            detailLabel.Text = formatTurn(state.turn).." | Tự động đọc"
                            task.spawn(function()
                                local ok,res = pcall(function()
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
                                    return
                                elseif res.status=="stalemate" then
                                    bestMoveLabel.Text="Hòa cờ"
                                    detailLabel.Text=formatTurn(res.turn).." hết nước."
                                    return
                                end
                                local ps = res.promotion and (" (phong "..(PROMO_NAMES_VI[res.promotion] or res.promotion)..")") or ""
                                bestMoveLabel.Text=string.format("Gợi ý: %s → %s%s",res.from,res.to,ps)
                                bestMoveLabel.TextColor3=Color3.fromRGB(130,236,174)
                                detailLabel.Text=formatTurn(res.turn).." | "..formatEval(res)
                                statsLabel.Text=string.format("Độ sâu %d | %d nút | %dms",
                                    res.depth or 0, res.nodes or 0, math.floor((res.elapsed or 0)*1000))
                            end)
                        end
                    end
                end
            end
            task.wait(1.0)
        end
    end)
end

local function setHintEnabled(enabled)
    hintEnabled = enabled
    if hintEnabled then
        toggleHintBtn.Text="Gợi ý nước đi: BẬT"
        toggleHintBtn.BackgroundColor3=Color3.fromRGB(42,152,94)
        if autoDetectEnabled then
            startAutoLoop()
        else
            -- Chế độ thủ công: chỉ hint theo FEN nhập tay
            local state = ChessHintEngine.parseFEN(fenBox.Text)
            if state then
                -- Gọi hint một lần
                OCR.lastFEN = nil
                OCR.boardRect = nil
                startAutoLoop()
            end
        end
    else
        toggleHintBtn.Text="Gợi ý nước đi: TẮT"
        toggleHintBtn.BackgroundColor3=Color3.fromRGB(64,69,86)
        cancelSearch()
        clearHintDisplay("Đã tắt gợi ý.")
    end
end

local function setMenuOpen(open)
    menuOpen = open
    panel.Visible = menuOpen
    openBtn.Visible = not menuOpen
end

-- Khởi tạo nút mức độ
for _,opt in ipairs(depthOptions) do
    local btn = create("TextButton",{
        Size=UDim2.new(1/3,-4,1,0),
        BackgroundColor3=Color3.fromRGB(38,42,56),
        TextColor3=Color3.fromRGB(200,206,224),
        Font=Enum.Font.GothamSemibold, TextSize=11,
        Text=opt.label,
    }, depthFrame)
    create("UICorner",{CornerRadius=UDim.new(0,6)},btn)
    depthButtons[opt.depth]=btn
    btn.MouseButton1Click:Connect(function()
        selectedDepth = opt.depth
        refreshDepthButtons()
    end)
end
refreshDepthButtons()

openBtn.MouseButton1Click:Connect(function() setMenuOpen(true) end)
closeBtn.MouseButton1Click:Connect(function() setMenuOpen(false) end)
toggleHintBtn.MouseButton1Click:Connect(function() setHintEnabled(not hintEnabled) end)
autoDetectBtn.MouseButton1Click:Connect(function()
    autoDetectEnabled = not autoDetectEnabled
    if autoDetectEnabled then
        autoDetectBtn.Text = "Chế độ tự động đọc bàn cờ: BẬT"
        autoDetectBtn.BackgroundColor3 = Color3.fromRGB(42,152,94)
        OCR.lastFEN = nil
        if hintEnabled then startAutoLoop() end
    else
        autoDetectBtn.Text = "Chế độ tự động đọc bàn cờ: TẮT"
        autoDetectBtn.BackgroundColor3 = Color3.fromRGB(64,69,86)
        OCR.lastFEN = nil
    end
end)
resetFenBtn.MouseButton1Click:Connect(function()
    fenBox.Text = DEFAULT_FEN
    OCR.lastFEN = nil
end)
analyzeBtn.MouseButton1Click:Connect(function()
    if not hintEnabled then setHintEnabled(true) else
        OCR.lastFEN = nil
        OCR.boardRect = nil
        if autoDetectEnabled then startAutoLoop() end
    end
end)

-- Kéo thả menu
local dragging,dragStart,startPos = false,nil,nil
header.InputBegan:Connect(function(input)
    if input.UserInputType==Enum.UserInputType.MouseButton1 or input.UserInputType==Enum.UserInputType.Touch then
        dragging=true dragStart=input.Position startPos=panel.Position
    end
end)
UserInputService.InputEnded:Connect(function(input)
    if input.UserInputType==Enum.UserInputType.MouseButton1 or input.UserInputType==Enum.UserInputType.Touch then
        dragging=false
    end
end)
UserInputService.InputChanged:Connect(function(input)
    if not dragging then return end
    if input.UserInputType==Enum.UserInputType.MouseMovement or input.UserInputType==Enum.UserInputType.Touch then
        local d = input.Position - dragStart
        panel.Position = UDim2.new(startPos.X.Scale,startPos.X.Offset+d.X,startPos.Y.Scale,startPos.Y.Offset+d.Y)
    end
end)

UserInputService.InputBegan:Connect(function(input,gp)
    if gp then return end
    if input.KeyCode==Enum.KeyCode.M then setMenuOpen(not menuOpen) end
end)

screenGui.Destroying:Connect(function()
    autoLoopRunning = false
    cancelSearch()
end)

-- Tự động chạy vòng lặp khi bật hint
startAutoLoop()
