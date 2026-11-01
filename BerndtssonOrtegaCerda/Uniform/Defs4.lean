import BerndtssonOrtegaCerda.Defs

/-!
# Section 4 statement-level definitions

The definitions used to state Theorems 5 and 6 (`IsCanonicalSol`, `supBall`, `supPseudo`,
`logPoleWeight`, `logPoleWeightDisc`, `TheoremF`, `TheoremG`) live at the end of
`BerndtssonOrtegaCerda/Defs.lean`, in the same module as all other statement-level definitions.
This keeps the project's elaborated constants identical to those of the single-file
`Challenge.lean` (Lean shares auxiliary proof terms within a module, so splitting the definitions
over two modules produced different, though equivalent, constants and comparator rejected them).
This file only re-exports `Defs`.
-/
