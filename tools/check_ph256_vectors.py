"""Check the Lean PH-256 parameters and known-answer commitments."""
from pathlib import Path
import ast
import re

ROOT = Path(__file__).resolve().parents[1]
model = (ROOT / "lean/PheroHash/General/PH256.lean").read_text()
params = dict(field.split("=", 1) for field in (ROOT / "designs/ph-256.txt").read_text().split())

def move(text):
    return tuple(map(int, text.split(".")))

def moves(text):
    return [move(value) for value in text.split(",")]

def list_definition(name):
    # Lean's lists and integer tuples have the same literal syntax as
    # Python here. This parses data only, never evaluates code.
    match = re.search(rf"def {name} : [^=]+:= (\[.*?\])\s*\n\s*def ", model, re.S)
    assert match, f"missing Lean table {name}"
    return ast.literal_eval(match.group(1))

for lean_name, design_name in [("leakMoves", "leak"), ("spreadMoves", "spread")]:
    assert list_definition(lean_name) == [moves(step) for step in params[design_name].split(";")], lean_name
for lean_name, design_name in [("leakDrift", "ldrift"), ("spreadDrift", "sdrift")]:
    assert list_definition(lean_name) == [move(step) for step in params[design_name].split(";")], lean_name
hunts = []
for entry in params["hunt"].split(";"):
    prey, pred, pm, other, om = entry.split("/")
    hunts.append((int(prey), int(pred), move(pm), int(other), move(om)))
lean_hunts = [
    (int(prey), int(pred), ast.literal_eval(pm), int(other), ast.literal_eval(om))
    for prey, pred, pm, other, om in re.findall(
        r"⟨(\d+), (\d+), toCell (\([^)]*\)), (\d+), toCell (\([^)]*\))⟩", model
    )
]
assert hunts == lean_hunts
assert re.search(rf"jump := {params['jump']}\b", model)
assert params["geo"] == "8x8" and params["chem"] == "16"
assert "abbrev State := GState 8 16" in model
assert "def rounds : Nat := 44" in model and "def rate : Nat := 64" in model
print("PH-256: Lean parameter tables match the current design")

rows = []
for match in re.finditer(
    r"theorem vector_(\d+)_(\d+) : xof (.*?) (\d+) =\s*\[([\d, ]+)\] := by native_decide",
    model,
):
    size, length = map(int, match.group(1, 2))
    expression, output_length = match.group(3, 4)
    assert int(output_length) == length
    expected_expression = "[]" if size == 0 else "[97,98,99]" if size == 3 else f"((List.range {size}).map UInt8.ofNat)"
    assert expression == expected_expression, f"PH-256 vector message drift: {expression}"
    result = bytes(map(int, match.group(5).split(",")))
    assert len(result) == length
    message = b"abc" if size == 3 else bytes(range(size))
    rows.append(f"{message.hex() or '-'} {length} {result.hex()}")
assert len(rows) == 5, "missing PH-256 known-answer cases"
assert "\n".join(rows) + "\n" == (ROOT / "designs/ph-256-vectors.txt").read_text()
print("PH-256: five Lean vector commitments match the shared vectors")
