import PheroHash.General.Grid
import PheroHash.General.Invertible
import PheroHash.General.Degree
import PheroHash.General.Sponge
import PheroHash.General.PH32
import PheroHash.General.PH256

/-!
# PheroHash at any size

The permutation (`Grid`), the invertibility of every step (`Invertible`),
the degree rules (`Degree`) and the sponge facts (`Sponge`), stated for
any side `n`, any number of chemicals `c` and any design, and
PH-32 and PH-256 as concrete instances. A library of its own,
`General`, not a default target (`lake build General`).
CI explicitly builds the PH-256 structural model.
-/
