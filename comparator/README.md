# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) is a trustworthy judge for Lean proofs. It checks that every theorem in `config.json`:
1. is stated in `Solution` exactly as in `Challenge` (all declarations used in the statements must coincide);
2. uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`;
3. is accepted by the Lean kernel.

## Files

| File | Role |
|---|---|
| `../Challenge.lean` | **The self-contained file with the main results.** It imports only `Mathlib`, contains every definition used in the statements (a verbatim copy of `BerndtssonOrtegaCerda/Defs.lean`), and states the twenty-one main theorems with `sorry`. This includes the Section 4 definitions at the end of `Defs.lean`, among them the hypothesis `Prop`s `TheoremF` and `TheoremG`. It is generated; do not edit by hand. |
| `statements.lean` | The main-theorem statements, copied verbatim from the project. |
| `../scripts/make_challenge.py` | Regenerates `Challenge.lean` and `config.json` from `Defs.lean` and `statements.lean`. |
| `../Solution.lean` | `import BerndtssonOrtegaCerda`. The project proves the theorems with the same names (namespace `BOC`). Through `theorem6` (and the check `Disc/OhsawaSanity.lean`) it also imports the library `OrtegaCerdaMultipliers` (vendored from the companion project); `Challenge.lean` does not. |
| `config.json` | The comparator configuration (21 theorems). |

## The twenty-one theorems

| Name | Paper |
|---|---|
| `BOC.hormander` | Hörmander's L²-estimate for ∂̄ (p. 115, (8) on p. 126), on any open Ω ⊆ ℂ |
| `BOC.theorem1a`, `BOC.theorem1b` | Theorem 1(a),(b): thin ⇒ interpolating, dense ⇒ sampling in `F²_φ(ℂ)` |
| `BOC.theorem2a`, `BOC.theorem2b` | Theorem 2(a),(b): averaged density conditions |
| `BOC.theorem1a_general`, `BOC.theorem1b_general`, `BOC.theorem2a_general`, `BOC.theorem2b_general` | Theorems 1 and 2 for every subharmonic `φ` with bounded distributional Laplacian, the class of the paper (blueprint M24) |
| `BOC.theoremE` | Theorem E (Ohsawa) with the Appendix constant `2/δ + 4/δ²` |
| `BOC.theoremE_general` | Theorem E for every subharmonic `ψ` with `Δ̃ψ ≥ δ`, same constant (blueprint M26) |
| `BOC.theorem3a`, `BOC.theorem3b` | Theorem 3(a),(b): disc versions with the invariant Laplacian |
| `BOC.theorem4a`, `BOC.theorem4b` | Theorem 4(a),(b): averaged disc versions |
| `BOC.theorem5` | Theorem 5 (uniform norms in ℂ), unconditional |
| `BOC.theorem5_general` | Theorem 5 for the same general weights (blueprint M24) |
| `BOC.theoremF_holds` | `TheoremF` itself: Theorem F of [Be3] in the one-variable form used (blueprint M21) |
| `BOC.theorem6` | Theorem 6 (uniform norms in 𝔻, corrected definition), unconditional: the ∂̄ sup estimate comes from `OC.theorem2_uniform` (Ortega-Cerdà 2002; blueprint M23) |
| `BOC.theorem6_general` | Theorem 6 for every subharmonic weight with bounded invariant Laplacian (blueprint M25) |
| `BOC.theorem6_of_theoremG` | Theorem 6 by the paper's route, with hypothesis `TheoremG` (Theorem G = [Be2, Theorem 4], for `C²` weights as in the source; blueprint M22) |

## How to run

Prerequisites (see the comparator README):
- `landrun` built from its `main` branch: `GOBIN=$PWD/bin go install github.com/zouuup/landrun/cmd/landrun@main`;
- `lean4export` and `comparator`, built from a checkout of the comparator repository: `lake build lean4export comparator`.

From the repository root:

```sh
lake exe cache get                     # prebuilt Mathlib
python3 scripts/make_challenge.py      # (re)generate Challenge.lean and comparator/config.json
export COMPARATOR_LANDRUN=/path/to/landrun
export COMPARATOR_LEAN4EXPORT=/path/to/lean4export
systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --pipe --wait -E PATH="$PATH" \
  -E COMPARATOR_LANDRUN -E COMPARATOR_LEAN4EXPORT --working-directory "$(pwd)" -- \
  bash -c 'lake env /path/to/comparator comparator/config.json'
```

**The RMI dependency.** `theorem6` uses the library `OrtegaCerdaMultipliers`, which is vendored in this repository from the companion project [joaquimortega/MR1949832](https://github.com/joaquimortega/MR1949832). `Solution` imports both libraries; `Challenge` imports only Mathlib.

Expected final output:

```
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

This was obtained on 2026-11-01 with Lean v4.35.0 and Mathlib v4.35.0, for all fourteen theorems (vendored RMI library from commit `4aa833e`), and again on 2026-11-04 after the lint fixes (vendored RMI library `4aa833e` with the lint fixes of `c8916e6`). It was repeated on 2026-11-25 with Lean/Mathlib v4.36.0, after the final quality pass, with the vendored RMI library ported to v4.36.0; all fourteen theorems accepted. The current log, `comparator/last_run.log`, is from 2026-12-25, with `lake comparator` (the same checker, shipped with Lean ≥ 4.35), after the general weights were added (blueprint M24, M25 and M26), with Lean v4.37.0-rc2: all twenty-one theorems accepted.
