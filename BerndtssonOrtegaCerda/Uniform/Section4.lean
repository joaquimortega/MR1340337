import BerndtssonOrtegaCerda.Defs

/-!
# M20 — Section 4: uniform norms (NOT formalized)

See `blueprint/M20_Uniform.md` and `NOTEBOOK.md` (N-20, N-21, N-22).

Theorems 5 and 6 of the paper rest on two external results:
* Theorem F, from [Be3] (Berndtsson, J. Geom. Anal.);
* Theorem G, from [Be2] (Berndtsson, Duke Math. J. 66, 1992).

These are uniform estimates for the canonical solution of `∂̄` with *singular* plurisubharmonic weights. The proofs of Theorems 5 and 6 are also only sketched in the paper.

A conditional formalization would need a faithful `Prop`-valued statement of Theorems F and G for such weights. That statement is not available in this development, so no Lean statement of Theorems 5 and 6 is included. A `sorry`'d theorem with a placeholder hypothesis would be misleading.

The definitions needed to state them (`MemBF`, `IsBFInterpolating`, `MemDiskBF`, and the corrected `IsDiskBFInterpolating`) are in `Defs.lean`.
-/
