#!/usr/bin/env python3
"""
╔══════════════════════════════════════════════════════════════╗
║         COW LANGUAGE INTERPRETER + CHESS ENGINE             ║
╠══════════════════════════════════════════════════════════════╣
║  Interpreta arquivos .cow (linguagem esoterica bovina)       ║
║  com extensoes especiais para jogar xadrez no terminal.      ║
║                                                              ║
║  As 12 instrucoes COW (case-sensitive):                      ║
║   moo  (0)  fim de loop: busca MOO correspondente            ║
║   mOo  (1)  ponteiro memoria - 1                             ║
║   moO  (2)  ponteiro memoria + 1                             ║
║   mOO  (3)  executa valor da celula como instrucao           ║
║   Moo  (4)  le/imprime char ASCII                            ║
║   MOo  (5)  decrementa celula atual                          ║
║   MoO  (6)  incrementa celula atual                          ║
║   MOO  (7)  inicio de loop (pula se celula == 0)             ║
║   OOO  (8)  zera celula atual                                ║
║   MMM  (9)  copia ou cola registrador                        ║
║   OOM (10)  imprime inteiro (com extensoes de xadrez)        ║
║   oom (11)  le inteiro do stdin                              ║
║                                                              ║
║  Extensoes (via OOM com valores especiais):                  ║
║   200  -> renderiza tabuleiro de xadrez                      ║
║   201  -> le jogada, executa, atualiza flag na celula 1      ║
╠══════════════════════════════════════════════════════════════╣
║  Uso:                                                        ║
║    python cow_chess.py chess.cow                             ║
║    python cow_chess.py chess.cow --debug                     ║
╚══════════════════════════════════════════════════════════════╝
"""

import sys
import os
import copy
import time
import random

class C:
    RESET   = "\033[0m"
    BOLD    = "\033[1m"
    RED     = "\033[91m"
    GREEN   = "\033[92m"
    YELLOW  = "\033[93m"
    BLUE    = "\033[94m"
    MAGENTA = "\033[95m"
    CYAN    = "\033[96m"
    WHITE   = "\033[97m"
    BG_DARK = "\033[48;5;235m"
    BG_LITE = "\033[48;5;223m"
    BG_SEL  = "\033[48;5;226m"
    FG_W    = "\033[38;5;255m"
    FG_B    = "\033[38;5;232m"

PIECES = {
    'K':'♔','Q':'♕','R':'♖','B':'♗','N':'♘','P':'♙',
    'k':'♚','q':'♛','r':'♜','b':'♝','n':'♞','p':'♟',
}

INIT_BOARD = [
    ['r','n','b','q','k','b','n','r'],
    ['p','p','p','p','p','p','p','p'],
    ['.','.','.','.','.','.','.','.',],
    ['.','.','.','.','.','.','.','.',],
    ['.','.','.','.','.','.','.','.',],
    ['.','.','.','.','.','.','.','.',],
    ['P','P','P','P','P','P','P','P'],
    ['R','N','B','Q','K','B','N','R'],
]

class ChessGame:
    def __init__(self):
        self.board = copy.deepcopy(INIT_BOARD)
        self.turn = 'white'
        self.move_history = []
        self.game_over = False
        self.winner = None
        self.last_from = None
        self.last_to = None
        self.message = ""
        self.castling = {'K':True,'Q':True,'k':True,'q':True}
        self.en_passant = None
        self.move_count = 1

    def is_white(self, p): return p != '.' and p.isupper()
    def is_black(self, p): return p != '.' and p.islower()
    def in_bounds(self, r, c): return 0 <= r < 8 and 0 <= c < 8
    def ally(self, p, color):
        return self.is_white(p) if color=='white' else self.is_black(p)
    def enemy(self, p, color):
        return self.is_black(p) if color=='white' else self.is_white(p)

    def parse_move(self, s):
        s = s.strip().lower()
        if len(s) < 4: return None
        cols = 'abcdefgh'
        try:
            fc = cols.index(s[0]); fr = 8 - int(s[1])
            tc = cols.index(s[2]); tr = 8 - int(s[3])
        except (ValueError, IndexError):
            return None
        promo = s[4] if len(s) >= 5 else None
        return (fr, fc), (tr, tc), promo

    def pawn_moves(self, r, c, color):
        moves = []
        d = -1 if color=='white' else 1
        start_r = 6 if color=='white' else 1
        if self.in_bounds(r+d,c) and self.board[r+d][c]=='.':
            moves.append((r+d,c))
            if r==start_r and self.board[r+2*d][c]=='.':
                moves.append((r+2*d,c))
        for dc in [-1,1]:
            nr,nc = r+d,c+dc
            if self.in_bounds(nr,nc):
                if self.enemy(self.board[nr][nc],color) or (nr,nc)==self.en_passant:
                    moves.append((nr,nc))
        return moves

    def knight_moves(self, r, c, color):
        moves = []
        for dr,dc in [(-2,-1),(-2,1),(-1,-2),(-1,2),(1,-2),(1,2),(2,-1),(2,1)]:
            nr,nc = r+dr,c+dc
            if self.in_bounds(nr,nc) and not self.ally(self.board[nr][nc],color):
                moves.append((nr,nc))
        return moves

    def slide_moves(self, r, c, color, dirs):
        moves = []
        for dr,dc in dirs:
            nr,nc = r+dr,c+dc
            while self.in_bounds(nr,nc):
                p = self.board[nr][nc]
                if self.ally(p,color): break
                moves.append((nr,nc))
                if self.enemy(p,color): break
                nr+=dr; nc+=dc
        return moves

    def king_moves(self, r, c, color):
        moves = []
        for dr in [-1,0,1]:
            for dc in [-1,0,1]:
                if dr==0 and dc==0: continue
                nr,nc = r+dr,c+dc
                if self.in_bounds(nr,nc) and not self.ally(self.board[nr][nc],color):
                    moves.append((nr,nc))
        if color=='white' and r==7 and c==4:
            if (self.castling['K'] and self.board[7][5]=='.' and
                self.board[7][6]=='.' and self.board[7][7]=='R' and
                not self.in_check('white') and
                not self._attacked(7,5,'black') and
                not self._attacked(7,6,'black')):
                moves.append((7,6))
            if (self.castling['Q'] and self.board[7][3]=='.' and
                self.board[7][2]=='.' and self.board[7][1]=='.' and
                self.board[7][0]=='R' and
                not self.in_check('white') and
                not self._attacked(7,3,'black') and
                not self._attacked(7,2,'black')):
                moves.append((7,2))
        elif color=='black' and r==0 and c==4:
            if (self.castling['k'] and self.board[0][5]=='.' and
                self.board[0][6]=='.' and self.board[0][7]=='r' and
                not self.in_check('black') and
                not self._attacked(0,5,'white') and
                not self._attacked(0,6,'white')):
                moves.append((0,6))
            if (self.castling['q'] and self.board[0][3]=='.' and
                self.board[0][2]=='.' and self.board[0][1]=='.' and
                self.board[0][0]=='r' and
                not self.in_check('black') and
                not self._attacked(0,3,'white') and
                not self._attacked(0,2,'white')):
                moves.append((0,2))
        return moves

    def raw_moves(self, r, c, color):
        p = self.board[r][c].upper()
        if p=='P': return self.pawn_moves(r,c,color)
        if p=='N': return self.knight_moves(r,c,color)
        if p=='B': return self.slide_moves(r,c,color,[(-1,-1),(-1,1),(1,-1),(1,1)])
        if p=='R': return self.slide_moves(r,c,color,[(-1,0),(1,0),(0,-1),(0,1)])
        if p=='Q': return (self.slide_moves(r,c,color,[(-1,-1),(-1,1),(1,-1),(1,1)]) +
                           self.slide_moves(r,c,color,[(-1,0),(1,0),(0,-1),(0,1)]))
        if p=='K': return self.king_moves(r,c,color)
        return []

    def _attacked(self, r, c, by):
        for rr in range(8):
            for cc in range(8):
                p = self.board[rr][cc]
                if p=='.': continue
                pc = 'white' if p.isupper() else 'black'
                if pc!=by: continue
                if (r,c) in self.raw_moves(rr,cc,by):
                    return True
        return False

    def in_check(self, color):
        king = 'K' if color=='white' else 'k'
        for r in range(8):
            for c in range(8):
                if self.board[r][c]==king:
                    opp = 'black' if color=='white' else 'white'
                    return self._attacked(r,c,opp)
        return False

    def _apply_raw(self, fr, fc, tr, tc, promo=None):
        p = self.board[fr][fc]
        upper = p.upper()
        color = 'white' if p.isupper() else 'black'
        if upper=='P' and (tr,tc)==self.en_passant:
            cap_r = tr+(1 if color=='white' else -1)
            self.board[cap_r][tc]='.'
        if upper=='K':
            if fc==4 and tc==6:
                self.board[fr][5]=self.board[fr][7]; self.board[fr][7]='.'
            elif fc==4 and tc==2:
                self.board[fr][3]=self.board[fr][0]; self.board[fr][0]='.'
        self.en_passant = None
        if upper=='P' and abs(tr-fr)==2:
            self.en_passant = ((fr+tr)//2, fc)
        if upper=='K':
            if color=='white': self.castling['K']=self.castling['Q']=False
            else: self.castling['k']=self.castling['q']=False
        if upper=='R':
            if fr==7 and fc==7: self.castling['K']=False
            if fr==7 and fc==0: self.castling['Q']=False
            if fr==0 and fc==7: self.castling['k']=False
            if fr==0 and fc==0: self.castling['q']=False
        self.board[tr][tc]=p
        self.board[fr][fc]='.'
        if upper=='P' and (tr==0 or tr==7):
            pp = promo if promo else 'q'
            self.board[tr][tc]=pp.upper() if color=='white' else pp.lower()

    def legal_moves(self, color):
        legal = []
        for r in range(8):
            for c in range(8):
                p = self.board[r][c]
                if p=='.': continue
                pc = 'white' if p.isupper() else 'black'
                if pc!=color: continue
                for (tr,tc) in self.raw_moves(r,c,color):
                    saved_board = copy.deepcopy(self.board)
                    saved_ep = self.en_passant
                    saved_cast = dict(self.castling)
                    self._apply_raw(r,c,tr,tc)
                    ok = not self.in_check(color)
                    self.board = saved_board
                    self.en_passant = saved_ep
                    self.castling = saved_cast
                    if ok:
                        legal.append(((r,c),(tr,tc)))
        return legal

    def make_move(self, move_str):
        parsed = self.parse_move(move_str)
        if not parsed:
            return False, "Formato invalido! Use ex: e2e4"
        (fr,fc),(tr,tc),promo = parsed
        color = self.turn
        p = self.board[fr][fc]
        if p=='.':
            return False, f"Nao ha peca em {move_str[:2]}!"
        if not self.ally(p,color):
            return False, "Essa peca nao e sua!"
        if ((fr,fc),(tr,tc)) not in self.legal_moves(color):
            return False, f"Movimento ilegal! ({PIECES.get(p,p)} nao pode ir para {move_str[2:4]})"
        self._apply_raw(fr,fc,tr,tc,promo)
        self.last_from=(fr,fc); self.last_to=(tr,tc)
        cols='abcdefgh'
        notation=cols[fc]+str(8-fr)+cols[tc]+str(8-tr)
        if promo: notation+=promo
        self.move_history.append(notation)
        self.turn='black' if color=='white' else 'white'
        opp=self.turn
        opp_legal=self.legal_moves(opp)
        msg=""
        if not opp_legal:
            self.game_over=True
            if self.in_check(opp):
                self.winner=color
                winner_name='Brancas' if color=='white' else 'Pretas'
                msg=f"\n  ♟  XEQUE-MATE! {winner_name} vencem! 🎉"
            else:
                msg="\n  ½  AFOGAMENTO! Empate!"
        elif self.in_check(opp):
            msg=f"  {'♔' if opp=='white' else '♚'}  XEQUE!"
        if self.turn=='white': self.move_count+=1
        return True, msg

    def ai_move(self):
        color = self.turn
        legal = self.legal_moves(color)
        if not legal: return None
        captures = [(f,t) for f,t in legal if self.board[t[0]][t[1]]!='.']
        checks = []
        for f,t in legal:
            sb=copy.deepcopy(self.board); sep=self.en_passant; sc=dict(self.castling)
            self._apply_raw(f[0],f[1],t[0],t[1])
            opp='white' if color=='black' else 'black'
            chk=self.in_check(opp)
            self.board=sb; self.en_passant=sep; self.castling=sc
            if chk: checks.append((f,t))
        pool = checks or captures or legal
        move = random.choice(pool)
        cols='abcdefgh'
        fr,fc=move[0]; tr,tc=move[1]
        mstr=cols[fc]+str(8-fr)+cols[tc]+str(8-tr)
        ok,msg=self.make_move(mstr)
        return mstr, msg

def render_board(game):
    cols_label = '  a   b   c   d   e   f   g   h'
    lines = []
    lines.append(f"\n{C.BOLD}{C.CYAN}  ╔══════════════════════════════════════╗{C.RESET}")
    lines.append(f"{C.BOLD}{C.CYAN}  ║        🐄   MOO  CHESS   🐄          ║{C.RESET}")
    lines.append(f"{C.BOLD}{C.CYAN}  ╚══════════════════════════════════════╝{C.RESET}\n")
    lines.append(f"    {C.BOLD}{C.YELLOW}{cols_label}{C.RESET}")
    lines.append("   ┌" + "────┬" * 7 + "────┐")

    for i, r in enumerate(range(8)):
        rank = str(8 - r)
        row_str = f" {C.BOLD}{C.YELLOW}{rank}{C.RESET} │"
        for c in range(8):
            p = game.board[r][c]
            is_last = (game.last_from==(r,c) or game.last_to==(r,c))
            if is_last:
                bg = C.BG_SEL
            elif (r+c)%2==0:
                bg = C.BG_LITE
            else:
                bg = C.BG_DARK
            if p=='.':
                cell = f"{bg}    {C.RESET}"
            else:
                sym = PIECES.get(p,p)
                fg = C.FG_W if p.isupper() else C.FG_B
                cell = f"{bg}{fg} {C.BOLD}{sym}{C.RESET}{bg} {C.RESET} "
            row_str += cell + "│"
        row_str += f" {C.BOLD}{C.YELLOW}{rank}{C.RESET}"
        lines.append(row_str)
        if i < 7:
            lines.append("   ├" + "────┼" * 7 + "────┤")

    lines.append("   └" + "────┴" * 7 + "────┘")
    lines.append(f"    {C.BOLD}{C.YELLOW}{cols_label}{C.RESET}")

    turn_icon = "♔" if game.turn=='white' else "♚"
    turn_name = "Brancas" if game.turn=='white' else "Pretas"
    turn_color = C.WHITE if game.turn=='white' else C.BLUE
    lines.append(f"\n  {turn_color}{C.BOLD}{turn_icon} Vez das {turn_name}{C.RESET}"
                 f"  │  {C.CYAN}Jogada #{game.move_count}{C.RESET}")
    if game.move_history:
        lines.append(f"  {C.MAGENTA}Ultimo mov: {game.move_history[-1]}{C.RESET}")
    return "\n".join(lines)

COW_TOKENS = ['moo','mOo','moO','mOO','Moo','MOo','MoO','MOO','OOO','MMM','OOM','oom']
COW_OPS    = {t:i for i,t in enumerate(COW_TOKENS)}

def tokenize(source):
    """Extrai tokens COW validos ignorando tudo o mais."""
    tokens = []
    i = 0
    sorted_toks = sorted(COW_TOKENS, key=len, reverse=True)
    while i < len(source):
        for tok in sorted_toks:
            if source[i:i+len(tok)] == tok:
                tokens.append(tok)
                i += len(tok)
                break
        else:
            i += 1
    return tokens

def build_loop_table(tokens):
    """Pre-computa tabela de saltos MOO<->moo."""
    table = {}
    stack = []
    for i, tok in enumerate(tokens):
        if tok == 'MOO':
            stack.append(i)
        elif tok == 'moo':
            if stack:
                j = stack.pop()
                table[j] = i
                table[i] = j
    return table


class COWInterpreter:
    def __init__(self, tokens, game, debug=False, mode='pvp'):
        self.tokens = list(tokens)
        self.loops  = build_loop_table(self.tokens)
        self.ip     = 0
        self.mp     = 0
        self.mem    = [0] * 65536
        self.reg    = None
        self.game   = game
        self.debug  = debug
        self.mode   = mode
        self.running = True

    def _extend_mem(self):
        while self.mp >= len(self.mem):
            self.mem.extend([0] * 1024)

    def run(self):
        while self.running and self.ip < len(self.tokens):
            self._step()
        if self.debug:
            print(f"\n[DBG] Execucao encerrada. ip={self.ip} mp={self.mp} "
                  f"mem[0..4]={self.mem[:5]}")

    def _step(self):
        if self.ip >= len(self.tokens):
            self.running = False
            return

        tok = self.tokens[self.ip]
        op  = COW_OPS[tok]

        if self.debug and self.ip < 20:
            print(f"  [DBG] ip={self.ip:4} {tok:4} mp={self.mp} "
                  f"mem[mp]={self.mem[self.mp]}", flush=True)

        if op == 0:
            if self.mem[self.mp] != 0:
                target = self.loops.get(self.ip)
                if target is not None:
                    self.ip = target
                    return
            self.ip += 1

        elif op == 1:
            self.mp = max(0, self.mp - 1)
            self.ip += 1

        elif op == 2:
            self.mp += 1
            self._extend_mem()
            self.ip += 1

        elif op == 3:
            val = self.mem[self.mp]
            if val == 3 or val < 0 or val > 11:
                self.running = False
                return
            inject = COW_TOKENS[val]
            self.tokens.insert(self.ip + 1, inject)
            self.loops = build_loop_table(self.tokens)
            self.ip += 1

        elif op == 4:
            if self.mem[self.mp] == 0:
                ch = sys.stdin.read(1)
                self.mem[self.mp] = ord(ch) if ch else 0
            else:
                print(chr(self.mem[self.mp]), end='', flush=True)
            self.ip += 1

        elif op == 5:
            self.mem[self.mp] -= 1
            self.ip += 1

        elif op == 6:
            self.mem[self.mp] += 1
            self.ip += 1

        elif op == 7:
            if self.mem[self.mp] == 0:
                target = self.loops.get(self.ip)
                if target is not None:
                    self.ip = target + 1  
                else:
                    self.ip += 1
            else:
                self.ip += 1

        elif op == 8:
            self.mem[self.mp] = 0
            self.ip += 1

        elif op == 9:
            if self.reg is None:
                self.reg = self.mem[self.mp]
            else:
                self.mem[self.mp] = self.reg
                self.reg = None
            self.ip += 1

        elif op == 10:
            val = self.mem[self.mp]
            if val == 200:
                print(render_board(self.game), flush=True)
            elif val == 201:
                self._handle_move()
            else:
                print(val, end='', flush=True)
            self.ip += 1

        elif op == 11:
            try:
                s = input().strip()
                self.mem[self.mp] = int(s)
            except (ValueError, EOFError):
                self.mem[self.mp] = 0
            self.ip += 1

    def _handle_move(self):
        """Le jogada do usuario, executa no motor, atualiza mem[1] como flag."""
        if self.game.game_over:
            self.mem[1] = 0
            return

        while True:
            try:
                raw = input().strip()
            except EOFError:
                self.mem[1] = 0
                self.running = False
                return

            cmd = raw.lower()
            if cmd in ('quit','sair','exit','q'):
                print(f"\n{C.YELLOW}  Saindo... Moo! 🐄{C.RESET}")
                self.mem[1] = 0
                self.running = False
                return

            if cmd == 'help':
                print_help()
                turn = "Brancas" if self.game.turn=='white' else "Pretas"
                print(f"{C.CYAN}  {turn} - Digite sua jogada: {C.RESET}", end='', flush=True)
                continue

            if cmd == 'board':
                print(render_board(self.game))
                print(f"{C.CYAN}  Digite sua jogada: {C.RESET}", end='', flush=True)
                continue

            ok, msg = self.game.make_move(raw)
            if ok:
                if msg:
                    print(f"\n{C.GREEN}{C.BOLD}{msg}{C.RESET}")
                break
            else:
                print(f"\n{C.RED}  ✗ {msg}{C.RESET}")
                turn = "Brancas" if self.game.turn=='white' else "Pretas"
                print(f"{C.CYAN}  {turn} - Tente novamente (ex: e2e4): {C.RESET}",
                      end='', flush=True)

        if self.game.game_over:
            self.mem[1] = 0
            return

        if self.mode=='pvc' and self.game.turn=='black' and not self.game.game_over:
            print(f"\n{C.MAGENTA}  🐄 IA pensando... moo...{C.RESET}", flush=True)
            time.sleep(0.4)
            result = self.game.ai_move()
            if result:
                ai_str, msg = result
                print(f"{C.MAGENTA}  ♟  IA jogou: {C.BOLD}{ai_str}{C.RESET}")
                if msg:
                    print(f"\n{C.GREEN}{C.BOLD}{msg}{C.RESET}")

        if self.game.game_over:
            self.mem[1] = 0
        else:
            self.mem[1] = 1  

def print_help():
    print(f"""
{C.BOLD}{C.CYAN}╔══════════════════════════════════════╗
║          AJUDA - MOO CHESS           ║
╚══════════════════════════════════════╝{C.RESET}
{C.BOLD}Formato de jogada:{C.RESET}  {C.GREEN}e2e4{C.RESET}  (origem + destino)
{C.BOLD}Exemplos:{C.RESET}  {C.GREEN}e2e4  d7d5  g1f3  e1g1{C.RESET} (roque)

{C.BOLD}Promocao de peao:{C.RESET}  {C.GREEN}e7e8q{C.RESET} (q r b n)

{C.BOLD}Comandos:{C.RESET}
  {C.YELLOW}help{C.RESET}   esta ajuda
  {C.YELLOW}board{C.RESET}  mostra o tabuleiro novamente
  {C.YELLOW}quit{C.RESET}   sair do jogo

{C.BOLD}Pecas:{C.RESET}
  ♔♕♖♗♘♙  Brancas (maiusculas)
  ♚♛♜♝♞♟  Pretas  (minusculas)
""")

def print_banner():
    print(f"""{C.BOLD}{C.GREEN}
  ╔═══════════════════════════════════════════════╗
  ║                                               ║
  ║    🐄  COW LANGUAGE  +  CHESS ENGINE  🐄      ║
  ║                                               ║
  ║  Interpretador da linguagem esoterica COW     ║
  ║  com motor de xadrez integrado no terminal    ║
  ║                                               ║
  ╚═══════════════════════════════════════════════╝
{C.RESET}""")

def choose_mode():
    print(f"{C.BOLD}  Selecione o modo de jogo:{C.RESET}")
    print(f"  {C.GREEN}[1]{C.RESET} Jogador vs Jogador  (PvP)")
    print(f"  {C.GREEN}[2]{C.RESET} Jogador vs IA       (PvC - voce joga com as Brancas)\n")
    while True:
        try:
            ch = input(f"  {C.CYAN}Escolha (1 ou 2): {C.RESET}").strip()
        except EOFError:
            return 'pvp'
        if ch == '1': return 'pvp'
        if ch == '2': return 'pvc'
        print(f"  {C.RED}Por favor, digite 1 ou 2{C.RESET}")


def main():
    debug = '--debug' in sys.argv
    args  = [a for a in sys.argv[1:] if not a.startswith('-')]

    print_banner()

    if not args:
        print(f"{C.RED}  Uso: python cow_chess.py chess.cow [--debug]{C.RESET}\n")
        sys.exit(1)

    cow_file = args[0]
    if not os.path.exists(cow_file):
        print(f"{C.RED}  Arquivo nao encontrado: {cow_file}{C.RESET}\n")
        sys.exit(1)

    with open(cow_file, 'r', encoding='utf-8') as f:
        source = f.read()

    tokens = tokenize(source)
    print(f"  {C.CYAN}Arquivo COW: {C.BOLD}{cow_file}{C.RESET}  "
          f"{C.CYAN}({len(tokens)} tokens){C.RESET}\n")

    if debug:
        print(f"  {C.YELLOW}[DEBUG] Primeiros 15 tokens: {tokens[:15]}{C.RESET}\n")

    mode = choose_mode()
    print()

    game  = ChessGame()
    interp = COWInterpreter(tokens, game, debug=debug, mode=mode)

    try:
        interp.run()
    except KeyboardInterrupt:
        print(f"\n\n{C.YELLOW}  Interrompido. Moo! 🐄{C.RESET}")

    print()
    if game.game_over:
        if game.winner:
            w = "Brancas ♔" if game.winner=='white' else "Pretas ♚"
            print(f"{C.BOLD}{C.GREEN}  🏆  {w} vencem!{C.RESET}")
        else:
            print(f"{C.BOLD}{C.YELLOW}  ½-½  Empate!{C.RESET}")

    if game.move_history:
        print(f"\n  {C.CYAN}Historico de jogadas:{C.RESET}")
        moves = game.move_history
        for i in range(0, len(moves), 2):
            n = i//2 + 1
            w = moves[i]
            b = moves[i+1] if i+1 < len(moves) else "..."
            print(f"    {n:3}. {w:<8} {b}")

    print(f"\n{C.MAGENTA}  Moo! Obrigado por jogar COW Chess! 🐄{C.RESET}\n")

if __name__ == '__main__':
    main()