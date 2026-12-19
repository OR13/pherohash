# Checks that draft-steele-pherohash-analysis.md describes the candidate that
# the Rust code runs: an independent implementation written from the draft's
# prose, with the parameters parsed from the draft's tables, must reproduce
# the Rust states after 1, 2, 24 and 112 rounds. Round constants are taken
# from the Rust output (they are the specification's). From the repo root:
#   (cd rust && cargo run -q --release --example candidate -- --rc) > /tmp/c.out
#   python3 tools/check_draft.py draft-steele-pherohash-analysis.md /tmp/c.out hillclimb/candidate.txt
import re, sys
md = open(sys.argv[1]).read(); rust = open(sys.argv[2]).read().split('\n')
M = (1 << 64) - 1
def moves(s): return [tuple(map(int, m)) for m in re.findall(r'\((-?\d+),(-?\d+)\)', s)]
LEAK, LD, SPREAD, SD, HUNTS = {}, {}, {}, {}, []
for line in md.split('\n'):
    c = [x.strip() for x in line.strip().strip('|').split('|')]
    if len(c) == 5 and re.fullmatch(r'\d', c[0]):
        if c[1].startswith('('):
            k = int(c[0]); LEAK[k] = moves(c[1]); LD[k] = moves(c[2])[0]; SPREAD[k] = moves(c[3]); SD[k] = moves(c[4])[0]
        else:
            HUNTS.append((int(c[0]), int(c[1]), moves(c[2])[0], int(c[3]), moves(c[4])[0]))
assert len(LEAK) == 8 and len(HUNTS) == 4, (LEAK, HUNTS)
def MOVE(w, m):               # cell definition: bit (x,y) goes to ((x+a)%8,(y+b)%8)
    a, b = m; out = 0
    for y in range(8):
        for x in range(8):
            if w >> (x + 8 * y) & 1:
                out |= 1 << ((x + a) % 8 + 8 * ((y + b) % 8))
    return out
def MOVE_rot(w, m):           # the draft's "equivalently"
    a, b = m[0] % 8, m[1] % 8
    by = [(w >> 8 * i) & 255 for i in range(8)]
    by = [((v << a) | (v >> (8 - a))) & 255 for v in by]
    w = sum(v << 8 * i for i, v in enumerate(by)); s = 8 * b
    return ((w << s) | (w >> (64 - s))) & M if s else w
import random
for _ in range(200):
    w = random.getrandbits(64); m = (random.randint(-9, 9), random.randint(-9, 9))
    assert MOVE(w, m) == MOVE_rot(w, m)
RC = {}
for l in rust:
    p = l.split()
    if p and p[0] == 'rc': RC[(int(p[1]), int(p[2]))] = int(p[3], 16)
def rnd(S, r):
    x = S[:]                                                   # 1 React (spec, section kappa)
    S = [x[i] ^ ((~x[(i+1)%8] & M) & x[(i+2)%8]) ^ ((~x[(i+1)%8] & M) & (~x[(i+3)%8] & M) & x[(i+4)%8]) for i in range(8)]
    for p, q, m, o, n in HUNTS:                                # 2 Hunt
        S[p] ^= MOVE(S[q], m) & (~MOVE(S[o], n) & M)
    for k in range(8):                                         # 3 Leak
        src = S[k]
        for m in LEAK[k]:
            S[(k + 3) % 8] ^= MOVE(src, (m[0] + r * LD[k][0], m[1] + r * LD[k][1]))
    for i in range(8):                                         # 4 Spread
        xi = S[i]
        for m in SPREAD[i]:
            S[i] ^= MOVE(xi, (m[0] + r * SD[i][0], m[1] + r * SD[i][1]))
    return [S[i] ^ RC[(r % 24, i)] for i in range(8)]          # 5 Add constant
bad = 0
for name, start in [('zero', [0] * 8), ('count', [(0x0123456789abcdef * (i + 1)) & M for i in range(8)])]:
    S = start[:]
    for r in range(112):
        S = rnd(S, r)
        if r + 1 in (1, 2, 24, 112):
            mine = f"{name} {r+1} " + ' '.join(f'{w:016x}' for w in S)
            ok = mine in rust; bad += not ok
            print('MATCH' if ok else 'MISMATCH', name, r + 1)
# text form in the draft equals candidate.txt
t = re.search(r'~~~\n(geo=.*?)~~~', md, re.S).group(1)
t = ' '.join(''.join(l.strip() if not re.match(r'\S+=', l.strip()) else ' ' + l.strip() for l in t.split('\n')).split())
cand = open(sys.argv[3]).read().strip()
print('text form == candidate.txt:', t == cand); bad += t != cand
# spread counts even, hunts p != q, o
print('spread sizes', [len(SPREAD[i]) for i in range(8)])
sys.exit(bad)
