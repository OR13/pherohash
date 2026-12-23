#!/usr/bin/env python3
"""Check each DIMACS clause against a complete solver model, then extract
the six row-major input states to check independently in the scalar Rust
permutation. Input variable order is specified by the exact generator."""
from pathlib import Path
import sys

def main():
    args = sys.argv[1:]
    compact = args[0] == "--compact"
    if compact:
        args = args[1:]
    cnf, model, output = map(Path, args)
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
        assert len(assignment) == n
        assert set(assignment) == set(range(1, n+1))
        clauses = 0
        for line in f:
            lits = list(map(int, line.split()))
            assert lits[-1] == 0
            assert any(assignment[abs(x)] == (x > 0) for x in lits[:-1]), clauses
            clauses += 1
        assert clauses == c
    def input_var(i, j):
        if not compact:
            return 1 + i*1024 + j
        if i == 0:
            return 1 + j
        if j < 766:
            return 1 + 1024 + j
        return 1 + 1790 + (i-1)*258 + j-766
    states = []
    for i in range(6):
        words = []
        for j in range(16):
            val = sum(int(assignment[input_var(i,j*64+b)]) << b for b in range(64))
            words.append(f"{val:016x}")
        states.append(" ".join(words))
    output.write_text("\n".join(states) + "\n")
    print(f"Complete assignment satisfies all {c} clauses ({n} variables).")

if __name__ == "__main__":
    main()
