#!/usr/bin/env python3
"""Validate complete DIMACS assignment, then extract one rate state
for independent verification by the scalar PH-256 implementation."""
import sys
from pathlib import Path


def main():
    args = sys.argv[1:]
    pair = args[0] == "--pair"
    flip = args[0] == "--flip"
    if flip:
        a, b = map(int, args[1:3])
        bits = tuple(map(int, args[3].split(",")))
        assert bits and len(set(bits)) == len(bits) and all(a <= bit < b for bit in bits)
        slices = [(a, b)]
        cnf, model, out = map(Path, args[4:])
    elif pair:
        a, b, c, d = map(int, args[1:5])
        slices = [(a, b), (c, d)]
        cnf, model, out = map(Path, args[5:])
    else:
        slices = [tuple(map(int, args[:2]))]
        cnf, model, out = map(Path, args[2:])
    assert all(0 <= lo < hi <= 512 for lo, hi in slices)
    assignment = {}
    for line in model.open():
        if line.startswith("v "):
            for raw in line.split()[1:]:
                lit = int(raw)
                if lit:
                    assert abs(lit) not in assignment or assignment[abs(lit)] == (lit > 0)
                    assignment[abs(lit)] = lit > 0
    with cnf.open() as f:
        _, _, n, c = next(f).split()
        n, c = int(n), int(c)
        assert set(assignment) == set(range(1, n + 1))
        clauses = 0
        for line in f:
            lits = list(map(int, line.split()))
            assert lits[-1] == 0
            assert any(assignment[abs(x)] == (x > 0) for x in lits[:-1]), clauses
            clauses += 1
        assert clauses == c
    states = []
    active_sets = []
    for state, (lo, hi) in enumerate(slices):
        offset = state * 1024
        active = [i for i in range(1024) if assignment[offset+i+1]]
        assert all(lo <= i < hi for i in active)
        active_sets.append(active)
        words = [sum(int(assignment[offset+j*64+b+1]) << b for b in range(64)) for j in range(16)]
        states.append(" ".join(f"{w:016x}" for w in words))
    if pair:
        assert active_sets[0] != active_sets[1]
    elif flip:
        words = [int(w,16) for w in states[0].split()]
        for bit in bits:
            words[bit//64] ^= 1 << (bit%64)
        states.append(" ".join(f"{w:016x}" for w in words))
        active_sets.append(sorted(set(active_sets[0]) ^ set(bits)))
    else:
        assert active_sets[0]
    out.write_text("\n".join(states) + "\n")
    print(f"Complete assignment satisfies all {c} clauses ({n} variables); input bits {active_sets}.")


if __name__ == "__main__":
    main()
