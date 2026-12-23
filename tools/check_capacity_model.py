#!/usr/bin/env python3
"""Validate complete DIMACS assignment, then extract one rate state
for independent verification by the scalar PH-256 implementation."""
import sys
from pathlib import Path


def main():
    lo, hi = map(int, sys.argv[1:3])
    cnf, model, out = map(Path, sys.argv[3:])
    assert 0 <= lo < hi <= 512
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
    active = [i for i in range(1024) if assignment[i + 1]]
    assert active and all(lo <= i < hi for i in active)
    words = [sum(int(assignment[j * 64 + b + 1]) << b for b in range(64)) for j in range(16)]
    out.write_text(" ".join(f"{w:016x}" for w in words) + "\n")
    print(f"Complete assignment satisfies all {c} clauses ({n} variables); input bits {active}.")


if __name__ == "__main__":
    main()
