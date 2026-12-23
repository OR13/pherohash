#!/usr/bin/env python3
"""Independently evaluate both instances from the Internet-Draft's prose.

Parse the instance dimensions, round constants, ordered moves and vectors
from the draft itself, then compare the resulting values and parameter
tables against the maintained design files. No Rust or Lean code is run.
"""
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
md = (ROOT / "draft-steele-pherohash.md").read_text()


def block(tag):
    return re.search(rf"<!-- BEGIN {tag}[^\n]*-->\n(.*?)<!-- END {tag} -->", md, re.S).group(1)


def rows(text):
    for line in text.splitlines():
        if line.startswith("|"):
            yield [x.strip() for x in line.strip().strip("|").split("|")]


def moves(text):
    return [tuple(map(int, m)) for m in re.findall(r"\((-?\d+),(-?\d+)\)", text)]


# The normative instance table and constants are read independently of
# the code/data files. The evaluator below follows the stated pseudocode.
dimensions = {}
for row in rows(md[md.index("# Instances"):md.index("# State")]):
    if row[0] in ("PH-32", "PH-256"):
        dimensions[row[0]] = tuple(map(int, row[1:]))
assert set(dimensions) == {"PH-32", "PH-256"}

# Both instances share the round count and drift schedule in Section 5.
permutation = md[md.index("# The Permutation"):md.index("## React")]
rounds = int(re.search(r"The permutation applies (\d+) rounds", permutation).group(1))
period = int(re.search(r"Set k = r mod (\d+) for the drift phase", permutation).group(1))

seed = int(re.search(r"Start LFSR at\s+(0x[0-9A-F]+)", md).group(1), 16)
tap = int(re.search(r"XOR \((0x[0-9A-F]+) if bit 63", md).group(1), 16)
clock_count = int(re.search(r"clock the register (\d+) times", md.replace("\n", " ")).group(1))
domain = int(re.search(r"domain suffix D = (0x[0-9A-F]+)", md).group(1), 16)


def parameters(instance, tag):
    n, c, w, rate, capacity = dimensions[instance]
    assert w == n*n and c*w == rate*8+capacity and rate == (c//2)*(w//8)
    j = int(re.search(r"leak offset is `J = (\d+)`", block(tag)).group(1))
    leak, ld, spread, sd, hunts = [], [], [], [], []
    for row in rows(block(tag)):
        if not re.fullmatch(r"\d+", row[0]):
            continue
        if row[1].startswith("("):
            assert int(row[0]) == len(leak)
            leak.append(moves(row[1]))
            ld.append(moves(row[2])[0])
            spread.append(moves(row[3]))
            sd.append(moves(row[4])[0])
        else:
            p, q, m, o, v = row
            hunts.append((int(p), int(q), moves(m)[0], int(o), moves(v)[0]))
    assert len(leak) == len(ld) == len(spread) == len(sd) == c
    assert hunts and all(p != q and p != o and max(p,q,o) < c for p,q,_,o,_ in hunts)
    return n,c,w,rate,rounds,period,j,leak,ld,spread,sd,hunts


def evaluator(params):
    n,c,w,rate,rounds,period,j,leak,ld,spread,sd,hunts = params
    mask, b = (1<<w)-1, w//8

    def move(word, offset):
        out = 0
        for y in range(n):
            for x in range(n):
                if word >> (x+n*y) & 1:
                    out |= 1 << ((x+offset[0])%n+n*((y+offset[1])%n))
        return out

    def move_rot(word, offset):
        a,v = offset[0]%n, offset[1]%n
        groupmask = (1<<n)-1
        groups = [(word>>(n*i))&groupmask for i in range(n)]
        rotated = sum((((g<<a)|(g>>(n-a)))&groupmask)<<(n*i) for i,g in enumerate(groups))
        v *= n
        return ((rotated<<v)|(rotated>>(w-v)))&mask

    for word in (0,mask,0x5A5A5A5A5A5A5A5A&mask,1,1<<(w-1)):
        for a in range(-n,n+1):
            for v in range(-n,n+1):
                assert move(word,(a,v)) == move_rot(word,(a,v))

    lfsr, rc = seed, []
    for _ in range(rounds):
        row = []
        for _ in range(c):
            for _ in range(clock_count):
                lfsr = ((lfsr<<1)&((1<<64)-1)) ^ (tap if lfsr>>63 else 0)
            row.append(lfsr&mask)
        rc.append(row)

    def permute(s):
        s = list(s)
        for r in range(rounds):
            phase = r%period
            x = s[:]
            s = [x[i] ^ ((~x[(i+1)%c]&mask)&x[(i+2)%c]) ^ ((~x[(i+1)%c]&mask)&(~x[(i+3)%c]&mask)&x[(i+4)%c]) for i in range(c)]
            for p,q,m,o,v in hunts:
                s[p] ^= move(s[q],m) & (~move(s[o],v)&mask)
            for i in range(c):
                src = s[i]
                for a,v in leak[i]:
                    s[(i+j)%c] ^= move(src,(a+phase*ld[i][0],v+phase*ld[i][1]))
            for i in range(c):
                src = s[i]
                for a,v in spread[i]:
                    s[i] ^= move(src,(a+phase*sd[i][0],v+phase*sd[i][1]))
            s = [s[i]^rc[r][i] for i in range(c)]
        return s

    def xof(msg,length):
        q = rate-len(msg)%rate
        padded = msg+(bytes([domain^0x80]) if q==1 else bytes([domain])+bytes(q-2)+b"\x80")
        s = [0]*c
        for i in range(0,len(padded),rate):
            for pos,byte in enumerate(padded[i:i+rate]):
                s[pos//b] ^= byte<<(8*(pos%b))
            s = permute(s)
        out = bytearray()
        while len(out)<length:
            out.extend((s[pos//b]>>(8*(pos%b)))&255 for pos in range(rate))
            if len(out)<length:
                s = permute(s)
        return bytes(out[:length])

    return permute,xof


def canonical_text(tag):
    body = block(tag)
    return " ".join(re.sub(r"\n\s+", "", body.split("~~~")[1].strip()).split())


def compare_design(instance,params,form):
    file = ROOT/"designs"/f"{instance.lower()}.txt"
    assert form == file.read_text().strip(), f"{instance}: text form differs"
    d = dict(field.split("=",1) for field in form.split())
    mv = lambda x: tuple(map(int,x.split(".")))
    n,c,w,rate,rounds,period,j,leak,ld,spread,sd,hunts = params
    assert d["geo"] == f"{n}x{n}" and int(d.get("chem",c)) == c
    assert int(d["jump"]) == j
    for key,table in (("leak",leak),("spread",spread)):
        assert table == [[mv(m) for m in entry.split(",")] for entry in d[key].split(";")]
    for key,table in (("ldrift",ld),("sdrift",sd)):
        assert table == [mv(entry) for entry in d[key].split(";")]
    expected = []
    for entry in d["hunt"].split(";"):
        p,q,m,o,v = entry.split("/")
        expected.append((int(p),int(q),mv(m),int(o),mv(v)))
    assert hunts == expected and rounds == 44 and period == 4
    print(instance+": text form and ordered tables match design")


def draft_cases(tag):
    entries = re.findall(r'^(empty message|"abc"|bytes 00\.\.[0-9a-f]{2}), (\d+):\n((?:  [0-9a-f]+\n?)+)',block(tag),re.M)
    out = []
    for label,length,hexout in entries:
        msg = b"" if label=="empty message" else b"abc" if label=='"abc"' else bytes(range(int(label[-2:],16)+1))
        out.append((msg,int(length),bytes.fromhex(hexout)))
    return out


def main():
    p32 = parameters("PH-32","TABLES")
    p256 = parameters("PH-256","PH256_TABLES")
    form32 = " ".join(re.sub(r"\n\s+", "", re.search(r"~~~\n(geo=4x4.*?)~~~",md,re.S).group(1)).split())
    compare_design("PH-32",p32,form32)
    compare_design("PH-256",p256,canonical_text("PH256_TEXT"))
    permute32,xof32 = evaluator(p32)
    _,xof256 = evaluator(p256)
    wants32 = dict(line.split(" ",1) for line in (ROOT/"designs/ph-32-vectors.txt").read_text().strip().splitlines())
    zero = " ".join(f"{x:04x}" for x in permute32([0]*8))
    assert zero == wants32["permute_zero"] and zero in block("VECTORS")
    print("MATCH PH-32 permute_zero")
    expected32 = [
        (b"",32,"xof_empty_32"),(b"abc",16,"xof_abc_16"),
        (bytes(range(7)),16,"xof_seq7_16"),(bytes(range(8)),16,"xof_seq8_16"),
        (bytes(range(64)),16,"xof_seq64_16"),
    ]
    cases32 = draft_cases("VECTORS")
    assert len(cases32) == len(expected32)
    for (msg,length,out),(refmsg,reflen,key) in zip(cases32,expected32,strict=True):
        assert (msg,length)==(refmsg,reflen)
        assert out.hex()==wants32[key] and xof32(msg,length)==out
        print("MATCH PH-32",key)
    expected256 = []
    for line in (ROOT/"designs/ph-256-vectors.txt").read_text().splitlines():
        msg,length,out = line.split()
        expected256.append((b"" if msg=="-" else bytes.fromhex(msg),int(length),bytes.fromhex(out)))
    cases256 = draft_cases("PH256_VECTORS")
    assert cases256 == expected256 and len(cases256)==5
    for msg,length,out in cases256:
        assert xof256(msg,length)==out
        print(f"MATCH PH-256 {len(msg)} bytes -> {length} bytes")
    for xof in (xof32,xof256):
        assert xof(b"",0)==b""
        assert xof(b"abc",16)==xof(b"abc",64)[:16]


if __name__=="__main__":
    main()
