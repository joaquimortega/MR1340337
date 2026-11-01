# Vendored library

This directory is a copy of the library `OrtegaCerdaMultipliers` from the companion formalization of
J. Ortega-Cerdà, *Multipliers and weighted ∂̄-estimates*, Rev. Mat. Iberoam. 18 (2002):
https://github.com/joaquimortega/MR1949832, commit `4224d148f10bda7b9dd75eab11f0fed7c77663b2`.

It is vendored so that this repository builds with Mathlib as its only dependency. Do not edit it here.
To update it, copy `OrtegaCerdaMultipliers/` and `OrtegaCerdaMultipliers.lean` from that repository.
Only `BerndtssonOrtegaCerda/Uniform/Theorem6Unconditional.lean` imports it.
