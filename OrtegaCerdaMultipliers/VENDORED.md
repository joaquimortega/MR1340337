# Vendored library

This directory is a copy of the library `OrtegaCerdaMultipliers` from the companion formalization of
J. Ortega-Cerdà, *Multipliers and weighted ∂̄-estimates*, Rev. Mat. Iberoam. 18 (2002):
https://github.com/joaquimortega/MR1949832, commit `4aa833effea581fa4a511772c4f55e3666b53930`.

It is vendored so that this repository builds with Mathlib as its only dependency. Do not edit it here.
To update it, copy `OrtegaCerdaMultipliers/` and `OrtegaCerdaMultipliers.lean` from that repository.
Only `BerndtssonOrtegaCerda/Uniform/Theorem6Unconditional.lean` imports it.

**Note (2026-11-02).** From MR1949832 commit `503f1af` on, `OrtegaCerdaMultipliers` also imports a vendored subset of the library `OrtegaCerdaSeip` (github.com/joaquimortega/MR1682065), which proves `OC.TheoremOCS` and makes MR1949832's Theorem 3 unconditional. A refresh of this copy from such a commit must also copy `OrtegaCerdaSeip/` and `OrtegaCerdaSeip.lean` and declare that library in `lakefile.toml`. The copy here (`4aa833e`) predates that change and is sufficient for this project, which only uses `OC.theorem2_uniform`.
