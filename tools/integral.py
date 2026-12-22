#!/usr/bin/env python3
"""Find the division trails that lean/PheroHash/Integral.lean checks, and
write them to lean/PheroHash/Integral/Witness.lean.

    python3 tools/integral.py      # about 10 minutes on all cores

For every start round r (mod 4) and every cube of 127 active input bits
(all but bit i), a beam search finds five rounds of a division trail and
React and the hunts of the sixth, ending on a single bit from which Lean's
`tail` reaches every output bit in two more steps. The search only proposes
trails: Lean checks them against its own model of the round. Bit b of a
set is bit b mod 16 of row b / 16, as in the Lean model.
"""
import json, pathlib, random, sys
import multiprocessing as mp
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from gen import ROOT, parse

D = parse((ROOT / "designs/ph-32.txt").read_text())
FULL = (1 << 128) - 1
W = lambda x: bin(x).count("1")

def mvpos(p, m):  # where a move takes position p
    return (p % 4 + m[0]) % 4 + 4 * ((p // 4 + m[1]) % 4)
def drifted(m, d, r):
    return (m[0] + (r % 4) * d[0], m[1] + (r % 4) * d[1])

def kappa(v):
    s = [(v >> i) & 1 for i in range(8)]
    o = 0
    for i in range(8):
        n1 = 1 - s[(i + 1) % 8]
        o |= (s[i] ^ (n1 & s[(i + 2) % 8]) ^ (n1 & (1 - s[(i + 3) % 8]) & s[(i + 4) % 8])) << i
    return o

def div_table(f, n):
    """T[k] = the k' with k -> k' (some x^u, u >= k, in the product of f's bits k')."""
    T = {k: set() for k in range(1 << n)}
    for kp in range(1 << n):
        a = [1 if (f(x) & kp) == kp else 0 for x in range(1 << n)]
        for i in range(n):
            for x in range(1 << n):
                if x >> i & 1: a[x] ^= a[x ^ (1 << i)]
        mons = [u for u in range(1 << n) if a[u]]
        for k in range(1 << n):
            if any(u & k == k for u in mons): T[k].add(kp)
    return T

KT = div_table(kappa, 8)
HT = div_table(lambda v: v ^ (((v & 1) & (1 - ((v >> 1) & 1))) << 2), 3)
TRIPLES = [[[16 * q + [p for p in range(16) if mvpos(p, m) == x][0],
             16 * o + [p for p in range(16) if mvpos(p, n) == x][0], 16 * prey + x]
            for x in range(16)] for (prey, q, m, o, n) in D["hunts"]]

def linear(r):
    rows = [1 << b for b in range(128)]
    for k in range(8):
        dst, src = (k + D["jump"]) % 8, rows[16 * k:16 * k + 16]
        for m in D["leak"][k]:
            mm = drifted(m, D["ld"][k], r)
            for p in range(16): rows[16 * dst + mvpos(p, mm)] ^= src[p]
    for i in range(8):
        src = rows[16 * i:16 * i + 16]; new = list(src)
        for m in D["spread"][i]:
            mm = drifted(m, D["sd"][i], r)
            for p in range(16): new[mvpos(p, mm)] ^= src[p]
        rows[16 * i:16 * i + 16] = new
    return rows
LIN = [linear(r) for r in range(4)]

def cellv(k, c): return sum(((k >> (16 * i + c)) & 1) << i for i in range(8))
def setcell(c, v): return sum(((v >> i) & 1) << (16 * i + c) for i in range(8))

def react(k, rnd):
    out = 0
    for c in range(16):
        kv = cellv(k, c); m = min(map(W, KT[kv]))
        out |= setcell(c, rnd.choice(sorted(x for x in KT[kv] if W(x) == m)))
    return out

def hunt(k, rnd):
    """The set after each hunt, choosing the lightest k' on each triple."""
    out = []
    for tr in TRIPLES:
        for bits in tr:
            kv = sum(((k >> b) & 1) << t for t, b in enumerate(bits))
            m = min(map(W, HT[kv]))
            nv = rnd.choice(sorted(z for z in HT[kv] if W(z) == m))
            for t, b in enumerate(bits):
                k = (k & ~(1 << b)) | (((nv >> t) & 1) << b)
        out.append(k)
    return out

def linstep(k, r, rnd, cap):
    """A k' with |k'| = |k| and the submatrix (rows k', columns k) invertible,
    filling at most `cap` bits per cell where it can."""
    rows = LIN[r % 4]
    cols = [b for b in range(128) if k >> b & 1]
    def vec(b): return sum(1 << j for j, c in enumerate(cols) if rows[b] >> c & 1)
    order = list(range(16)); rnd.shuffle(order)
    basis, chosen, cnt = {}, 0, [0] * 16
    while len(basis) < len(cols):
        for cell in order:
            chem = list(range(8)); rnd.shuffle(chem)
            for i in chem:
                b = 16 * i + cell
                if chosen >> b & 1 or cnt[cell] >= cap: continue
                v = vec(b)
                while v and (v.bit_length() - 1) in basis: v ^= basis[v.bit_length() - 1]
                if v: basis[v.bit_length() - 1] = v; chosen |= 1 << b; cnt[cell] += 1
        cap += 1
    return chosen

def one_round(bits, r):
    """Bits reachable from `bits` by single-bit trails through one round."""
    out = set()
    for b in bits:
        s = {16 * j + b % 16 for j in range(8) if (1 << j) in KT[1 << (b // 16)]}
        for tr in TRIPLES:
            s2 = set()
            for x in s:
                t = [t for t in tr if x in t][0] if any(x in t for t in tr) else None
                if t is None: s2.add(x); continue
                s2 |= {t[z.bit_length() - 1] for z in HT[1 << t.index(x)] if W(z) == 1}
            s = s2
        out |= {j for j in range(128) for x in s if LIN[r % 4][j] >> x & 1}
    return out

GOOD = {r: {t for t in range(128)
            if len(one_round({j for j in range(128) if LIN[r][j] >> t & 1}, r + 1)) == 128}
        for r in range(4)}

def forward(job):
    r0, i, A = job
    for attempt in range(20):
        rnd = random.Random(1000 * attempt + 7 * i + r0)
        width, tries = 6 + 4 * attempt, 30 + 10 * attempt
        beam = [(0, FULL ^ (1 << i), [])]
        for t in range(A + 1):
            cand = []
            for _, k, path in beam:
                for _ in range(tries):
                    a = react(k, rnd); hs = hunt(a, rnd)
                    if t == A:
                        sc = W(hs[-1])
                        if sc == 1 and hs[-1].bit_length() - 1 not in GOOD[(r0 + A) % 4]: sc = 2
                        cand.append((sc, hs[-1], path + [a] + hs)); continue
                    c = linstep(hs[-1], r0 + t, rnd, rnd.choice([1, 2, 3, 3, 4, 7, 8]))
                    cand.append((W(hunt(react(c, rnd), rnd)[-1]), c, path + [a] + hs + [c]))
            cand.sort(key=lambda z: z[0]); seen = set(); beam = []
            for z in cand:
                if z[1] not in seen:
                    seen.add(z[1]); beam.append(z)
                if len(beam) == width: break
        if beam[0][0] == 1:
            return beam[0][2]
    raise SystemExit(f"no trail found for start round {r0}, cube {i}")

if __name__ == "__main__":
    with mp.Pool() as pool:
        paths = pool.map(forward, [(r, i, 5) for r in range(4) for i in range(128)])
    out = ROOT / "lean/PheroHash/Integral/Witness.lean"
    out.parent.mkdir(exist_ok=True)
    body = ",\n".join('  "' + " ".join(f"{v:x}" for v in p) + '"' for p in paths)
    out.write_text("/-! Division trails for `Integral.lean`, written by `tools/integral.py`.\n"
                   "Entry `128 r + i`: the sets after React, each hunt and the linear step\n"
                   "for five rounds from cube `i` at start round `r`, then after React and\n"
                   "the hunts of the sixth. Not trusted: `Integral.lean` checks them. -/\n\n"
                   "namespace PheroHash.Integral.Witness\n\n"
                   f"def paths : Array String := #[\n{body}]\n\n"
                   "end PheroHash.Integral.Witness\n")
    print("wrote", out)
