import PheroHash.General.Grid
import PheroHash.General.Invertible
import PheroHash.General.Degree
import PheroHash.General.Sponge
import PheroHash.General.PH32

/-!
# PheroHash at any size

The permutation (`Grid`), the invertibility of every step (`Invertible`),
the degree rules (`Degree`) and the sponge facts (`Sponge`), stated for
any side `n`, any number of chemicals `c` and any design, and
PH-32.unconfirmed as an instance of them (`PH32`). A library of its own,
`General`: not a default target and not built in CI
(`lake build General`).
-/
