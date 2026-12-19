#!/usr/bin/env python3
"""Check that draft-steele-pherohash.md describes the algorithm the code runs.

An independent implementation, written from the draft's prose with every
parameter parsed from the draft's own text and tables, must reproduce the
test vectors in the draft's appendix and in designs/ph-32-vectors.txt (which the
Rust tests and the Lean model also reproduce).

    python3 tools/check_draft.py
"""
import re, sys, pathlib
ROOT = pathlib.Path(__file__).resolve().parent.parent
md = (ROOT / "draft-steele-pherohash.md").read_text()
M = 0xFFFF

def moves(s):
    return [tuple(map(int, m)) for m in re.findall(r"\((-?\d+),(-?\d+)\)", s)]

# --- parameters, from the draft only -------------------------------------
spec = md[md.index("# The Permutation"):md.index("# Sponge Construction")]
ROUNDS = int(re.search(r"applies (\d+) rounds", spec).group(1))
J = int(re.search(r"leak offset is `J = (\d+)`", spec).group(1))
LEAK, LD, SPREAD, SD, HUNTS = {}, {}, {}, {}, []
for line in spec.split("\n"):
    c = [x.strip() for x in line.strip().strip("|").split("|")]
    if len(c) == 5 and re.fullmatch(r"\d", c[0]):
        if c[1].startswith("("):
            k = int(c[0])
            LEAK[k], LD[k], SPREAD[k], SD[k] = moves(c[1]), moves(c[2])[0], moves(c[3]), moves(c[4])[0]
        else:
            HUNTS.append((int(c[0]), int(c[1]), moves(c[2])[0], int(c[3]), moves(c[4])[0]))
assert len(LEAK) == 8 and HUNTS, "tables not found"

def MOVE(w, m):  # cell definition
    out = 0
    for y in range(4):
        for x in range(4):
            if w >> (x + 4 * y) & 1:
                out |= 1 << ((x + m[0]) % 4 + 4 * ((y + m[1]) % 4))
    return out

def MOVE_rot(w, m):  # the draft's "equivalently"
    a, b = m[0] % 4, m[1] % 4
    g = [(w >> 4 * i) & 15 for i in range(4)]
    g = [((v << a) | (v >> (4 - a))) & 15 for v in g]
    w = sum(v << 4 * i for i, v in enumerate(g))
    s = 4 * b
    return ((w << s) | (w >> (16 - s))) & M

for w in range(0, 1 << 16, 257):
    for a in range(-4, 5):
        for b in range(-4, 5):
            assert MOVE(w, (a, b)) == MOVE_rot(w, (a, b))

def constants():
    L, rc = 0x6A09E667F3BCC908, []
    for r in range(ROUNDS):
        row = []
        for i in range(8):
            for _ in range(64):
                L = ((L << 1) & (2**64 - 1)) ^ (0x1B if L >> 63 else 0)
            row.append(L & M)
        rc.append(row)
    return rc
RC = constants()

def P(S):
    S = list(S)
    for r in range(ROUNDS):
        x = S[:]
        S = [x[i] ^ (~x[(i+1) % 8] & M & x[(i+2) % 8]) ^ (~x[(i+1) % 8] & M & ~x[(i+3) % 8] & x[(i+4) % 8]) for i in range(8)]
        for p, q, m, o, n in HUNTS:
            S[p] ^= MOVE(S[q], m) & (~MOVE(S[o], n) & M)
        for k in range(8):
            src = S[k]
            for m in LEAK[k]:
                S[(k + J) % 8] ^= MOVE(src, (m[0] + r * LD[k][0], m[1] + r * LD[k][1]))
        for i in range(8):
            xi = S[i]
            for m in SPREAD[i]:
                S[i] ^= MOVE(xi, (m[0] + r * SD[i][0], m[1] + r * SD[i][1]))
        S = [S[i] ^ RC[r][i] for i in range(8)]
    return S

R = 8
def xor_rate(S, block):
    S = list(S)
    for p, byte in enumerate(block):
        S[p // 2] ^= byte << (8 * (p % 2))
    return S

def phero(msg, L, D=0x1F):
    q = R - len(msg) % R
    pad = msg + (bytes([D ^ 0x80]) if q == 1 else bytes([D]) + bytes(q - 2) + b"\x80")
    S = [0] * 8
    for i in range(0, len(pad), R):
        S = P(xor_rate(S, pad[i:i + R]))
    Z = b""
    while True:
        Z += bytes((S[p // 2] >> (8 * (p % 2))) & 255 for p in range(R))
        if len(Z) >= L:
            return Z[:L].hex()
        S = P(S)

seq = bytes(range(256))
mine = {"permute_zero": " ".join(f"{w:04x}" for w in P([0] * 8)), "xof_empty_32": phero(b"", 32),
        "xof_abc_16": phero(b"abc", 16), "xof_seq7_16": phero(seq[:7], 16),
        "xof_seq8_16": phero(seq[:8], 16), "xof_seq64_16": phero(seq[:64], 16)}
want = dict(l.split(" ", 1) for l in (ROOT / "designs/ph-32-vectors.txt").read_text().strip().split("\n"))
appendix = md[md.index("# Test Vectors"):]
bad = 0
for k in want:
    ok = mine[k] == want[k] and want[k] in appendix
    bad += not ok
    print("MATCH   " if ok else "MISMATCH", k)
form = " ".join(re.sub(r"\n\s+", "", re.search(r"~~~\n(geo=4x4.*?)~~~", md, re.S).group(1)).split())
same = form == (ROOT / "designs/ph-32.txt").read_text().strip()
print("text form equals designs/ph-32.txt:", same)
sys.exit(bad + (not same))
