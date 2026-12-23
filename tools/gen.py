#!/usr/bin/env python3
"""Regenerate the design tables in the Rust, Lean and draft sources from
designs/ph-32.txt and designs/ph-256.txt, so the sources describe
the same two algorithms.

    python3 tools/gen.py            # rewrite the blocks between the markers
    python3 tools/gen.py --check    # exit 1 if any block is out of date

Inputs: designs/ph-32.txt (the design), designs/ph-32-rounds.txt (the round
count), designs/ph-32-vectors.txt (written by the Rust `vectors` example),
and designs/ph-256.txt and designs/ph-256-vectors.txt for the draft.
Blocks are delimited by lines containing "BEGIN TABLES" / "END TABLES" and
"BEGIN VECTORS" / "END VECTORS"; PH256_TABLES, PH256_VECTORS and
PH256_TEXT identify the analogous PH-256 draft blocks.
"""
import re, sys, pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent

def parse(text):
    d = dict(kv.split("=", 1) for kv in text.split())
    mv = lambda s: tuple(int(x) for x in s.split("."))
    lst = lambda s: [[mv(m) for m in e.split(",") if m] for e in s.split(";")]
    hunts = []
    for h in d.get("hunt", "").split(";"):
        if h:
            p, q, m, o, n = h.split("/")
            hunts.append((int(p), int(q), mv(m), int(o), mv(n)))
    return dict(geo=d["geo"], jump=int(d["jump"]), leak=lst(d["leak"]), spread=lst(d["spread"]),
                ld=[mv(m) for m in d["ldrift"].split(";")], sd=[mv(m) for m in d["sdrift"].split(";")], hunts=hunts)

def rust(d):
    m = lambda t: f"({t[0]}, {t[1]})"
    ms = lambda l: "&[" + ", ".join(m(t) for t in l) + "]"
    out = ["/// Number of rounds of the permutation (designs/ph-32-rounds.txt).",
           f"pub const ROUNDS: usize = {d['rounds']};",
           f"pub const JUMP: usize = {d['jump']};",
           "pub const LEAK: [&[Move]; 8] = [" + ", ".join(ms(l) for l in d["leak"]) + "];",
           "pub const LEAK_DRIFT: [Move; 8] = [" + ", ".join(m(t) for t in d["ld"]) + "];",
           "pub const SPREAD: [&[Move]; 8] = [" + ", ".join(ms(l) for l in d["spread"]) + "];",
           "pub const SPREAD_DRIFT: [Move; 8] = [" + ", ".join(m(t) for t in d["sd"]) + "];",
           f"pub const HUNTS: [Hunt; {len(d['hunts'])}] = ["]
    for p, q, a, o, b in d["hunts"]:
        out.append(f"    Hunt {{ prey: {p}, predator: {q}, predator_move: {m(a)}, other: {o}, other_move: {m(b)} }},")
    out.append("];")
    return "\n".join(out)

def lean(d):
    m = lambda t: f"({t[0]}, {t[1]})"
    ms = lambda l: "[" + ", ".join(m(t) for t in l) + "]"
    out = [f"def rounds : Nat := {d['rounds']}",
           f"def jump : Nat := {d['jump']}",
           "def leak : List (List Move) :=\n  [" + ",\n   ".join(ms(l) for l in d["leak"]) + "]",
           "def leakDrift : List Move :=\n  [" + ", ".join(m(t) for t in d["ld"]) + "]",
           "def spread : List (List Move) :=\n  [" + ",\n   ".join(ms(l) for l in d["spread"]) + "]",
           "def spreadDrift : List Move :=\n  [" + ", ".join(m(t) for t in d["sd"]) + "]",
           "def hunts : List Hunt :=\n  [" + ",\n   ".join(f"⟨{p}, {q}, {m(a)}, {o}, {m(b)}⟩" for p, q, a, o, b in d["hunts"]) + "]"]
    return "\n".join(out)

def draft(d, instance="PH-32"):
    m = lambda t: f"({t[0]},{t[1]})"
    ms = lambda l: " ".join(m(t) for t in l)
    j = d["jump"]
    out = [f"The leak offset is `J = {j}`.", "",
           f"| i | LEAK\\[i\\] (into row (i+{j}) mod C) | LD\\[i\\] | SPREAD\\[i\\] | SD\\[i\\] |", "|---|---|---|---|---|"]
    for k in range(len(d["leak"])):
        out.append(f"| {k} | {ms(d['leak'][k])} | {m(d['ld'][k])} | {ms(d['spread'][k])} | {m(d['sd'][k])} |")
    out += ['{: #tab-params title="Leak, spread and drift moves"}', "",
            "| prey p | predator q | move m | other o | move n |", "|---|---|---|---|---|"]
    for p, q, a, o, b in d["hunts"]:
        out.append(f"| {p} | {q} | {m(a)} | {o} | {m(b)} |")
    out.append('{: #tab-hunts title="Hunts, applied in this order"}')
    result = "\n".join(out)
    if instance == "PH-256":
        result = result.replace("#tab-params", "#tab-params256").replace("#tab-hunts", "#tab-hunts256")
        result = result.replace('title="Leak, spread and drift moves"', 'title="PH-256 leak, spread and drift moves"')
        result = result.replace('title="Hunts, applied in this order"', 'title="PH-256 hunts, applied in this order"')
    return result

def draft_vectors256(lines):
    labels = ["empty message", '"abc"', "bytes 00..3e", "bytes 00..3f", "bytes 00..40"]
    out = ["Hash outputs (message, output length in bytes, output):", "", "~~~"]
    for label, line in zip(labels, lines, strict=True):
        msg, length, hexout = line.split()
        out += [f"{label}, {length}:", *("  "+hexout[i:i+64] for i in range(0,len(hexout),64))]
    return "\n".join(out + ["~~~"])

def draft_text256(text):
    out = ["~~~"]
    for field in text.split():
        # Wrap only at complete list elements; remove continuation indentation
        # and line breaks to recover the exact field.
        pieces = field.split(";")
        line = pieces[0]
        for part in pieces[1:]:
            if len(line)+len(part)+1 > 65:
                out.append(line+";")
                line = "  "+part
            else:
                line += ";"+part
        out.append(line)
    return "\n".join(out+["~~~"])

def lean_vectors(v):
    q = lambda h: '"' + h + '"'
    words = ", ".join(q(w) for w in v["permute_zero"].split())
    out = [f"example : (permute zeroState).toList.map wordHex =\n    [{words}] := by\n  native_decide"]
    for name, msg in [("xof_empty_32", "[]"), ("xof_abc_16", '"abc".toUTF8.toList'), ("xof_seq7_16", "(seq 7)"),
                      ("xof_seq8_16", "(seq 8)"), ("xof_seq64_16", "(seq 64)")]:
        n = name.rsplit("_", 1)[1]
        out.append(f"example : toHex (xof {msg} {n}) =\n    {q(v[name])} := by\n  native_decide")
    return "\n\n".join(out)

def draft_vectors(v):
    w = v["permute_zero"].split()
    out = ["The permutation applied to the all-zero state, rows `S[0]` to `S[7]`:", "", "~~~",
           " ".join(w), "~~~", "", "Hash outputs (message, output length in bytes, output):", "", "~~~"]
    for name, label in [("xof_empty_32", "empty message, 32"), ("xof_abc_16", '"abc", 16'),
                        ("xof_seq7_16", "bytes 00..06, 16"), ("xof_seq8_16", "bytes 00..07, 16"),
                        ("xof_seq64_16", "bytes 00..3f, 16")]:
        out += [f"{label}:", f"  {v[name]}"]
    out.append("~~~")
    return "\n".join(out)

def patch(path, body, check, tag="TABLES"):
    p = ROOT / path
    s = p.read_text()
    new, n = re.subn(r"(?m)(^[^\n]*BEGIN TAG[^\n]*\n)(.*?)(^[^\n]*END TAG)".replace("TAG", tag), lambda g: g.group(1) + body + "\n" + g.group(3), s, flags=re.S)
    assert n == 1, f"{path}: expected one BEGIN/END {tag} block"
    if new != s:
        if check:
            print(f"{path} is out of date; run tools/gen.py"); return 1
        p.write_text(new); print(f"updated {path}")
    return 0

if __name__ == "__main__":
    check = "--check" in sys.argv
    d = parse((ROOT / "designs/ph-32.txt").read_text().strip())
    d["rounds"] = int((ROOT / "designs/ph-32-rounds.txt").read_text().strip())
    bad = patch("rust/src/lib.rs", rust(d), check) + patch("lean/PheroHash/Spec.lean", lean(d), check)
    # Vectors come from the Rust implementation; run it after the tables change:
    #   (cd rust && cargo run -q --release --example vectors > ../designs/ph-32-vectors.txt)
    v = dict(l.split(" ", 1) for l in (ROOT / "designs/ph-32-vectors.txt").read_text().strip().split("\n"))
    bad += patch("lean/PheroHash/Vectors.lean", lean_vectors(v), check, "VECTORS")
    if "--no-draft" not in sys.argv:
        bad += patch("draft-steele-pherohash.md", draft(d), check) \
            + patch("draft-steele-pherohash.md", draft_vectors(v), check, "VECTORS")
        spec256 = (ROOT / "designs/ph-256.txt").read_text().strip()
        vectors256 = (ROOT / "designs/ph-256-vectors.txt").read_text().splitlines()
        bad += patch("draft-steele-pherohash.md", draft(parse(spec256), "PH-256"), check, "PH256_TABLES")
        bad += patch("draft-steele-pherohash.md", draft_vectors256(vectors256), check, "PH256_VECTORS")
        bad += patch("draft-steele-pherohash.md", draft_text256(spec256), check, "PH256_TEXT")
    sys.exit(bad)
