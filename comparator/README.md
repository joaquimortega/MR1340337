# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) is a trustworthy judge for Lean proofs. It checks that every theorem in `config.json`:
1. is stated in `Solution` exactly as in `Challenge` (all declarations used in the statements must coincide);
2. uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`;
3. is accepted by the Lean kernel.

## Files

| File | Role |
|---|---|
| `../Challenge.lean` | **The self-contained file with the main results.** It imports only `Mathlib`, contains every definition used in the statements (a verbatim copy of `BerndtssonOrtegaCerda/Defs.lean`), and states the fifteen main theorems with `sorry`. This includes the Section 4 definitions at the end of `Defs.lean`, among them the hypothesis `Prop`s `TheoremF` and `TheoremG`. It is generated; do not edit by hand. |
| `statements.lean` | The main-theorem statements, copied verbatim from the project. |
| `../scripts/make_challenge.py` | Regenerates `Challenge.lean` and `config.json` from `Defs.lean` and `statements.lean`. |
| `../Solution.lean` | `import BerndtssonOrtegaCerda`. The project proves the theorems with the same names (namespace `BOC`). Through `theorem6_uncond` it also imports the companion project `OrtegaCerdaMultipliers` (`../RMI`); `Challenge.lean` does not. |
| `config.json` | The comparator configuration (15 theorems). |

## The fifteen theorems

| Name | Paper |
|---|---|
| `BOC.hormander` | Hörmander's L²-estimate for ∂̄ (p. 115, (8) on p. 126), on any open Ω ⊆ ℂ |
| `BOC.theorem1a`, `BOC.theorem1b` | Theorem 1(a),(b): thin ⇒ interpolating, dense ⇒ sampling in `F²_φ(ℂ)` |
| `BOC.theorem2a`, `BOC.theorem2b` | Theorem 2(a),(b): averaged density conditions |
| `BOC.theoremE` | Theorem E (Ohsawa) with the Appendix constant `2/δ + 4/δ²` |
| `BOC.theorem3a`, `BOC.theorem3b` | Theorem 3(a),(b): disc versions with the invariant Laplacian |
| `BOC.theorem4a`, `BOC.theorem4b` | Theorem 4(a),(b): averaged disc versions |
| `BOC.theorem5` | Theorem 5 (uniform norms in ℂ), with hypothesis `TheoremF` (Theorem F of [Be3]) |
| `BOC.theoremF_holds` | `TheoremF` itself: Theorem F of [Be3] in the one-variable form used (blueprint M21) |
| `BOC.theorem5_uncond` | Theorem 5, unconditionally |
| `BOC.theorem6` | Theorem 6 (uniform norms in 𝔻, corrected definition), with hypothesis `TheoremG` (Theorem G = [Be2, Theorem 4], for `C²` weights as in the source) |
| `BOC.theorem6_uncond` | Theorem 6, unconditionally: the ∂̄ sup estimate comes from `OC.theorem2_uniform` (Ortega-Cerdà 2002, companion project `../RMI`; blueprint M23) |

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
  bash -c 'lake env bash -c "export LEAN_PATH=\"\$PWD/.lake/build/lib/lean:\$LEAN_PATH\"; /path/to/comparator comparator/config.json"'
```

**Why `LEAN_PATH` is prefixed.** The dependency `OrtegaCerdaMultipliers` (`../RMI`) also has root modules named `Challenge` and `Solution`, and `lake env` lists a dependency's `lib/lean` *before* the root package's. Comparator builds the right modules (`lake build Challenge` resolves to this package's library), but `lean4export` finds modules through `LEAN_PATH`. With plain `lake env /path/to/comparator …` it therefore loads RMI's `Challenge.olean` and fails with `PANIC … Constant BOC.hormander not found in environment`. Putting this package's build directory first fixes this. The other modules (`Mathlib`, `BerndtssonOrtegaCerda.*`, `OrtegaCerdaMultipliers.*`) are unaffected. RMI's modules must already be built: the sandboxed `lake build` may only write to this package's `.lake`.

Expected final output:

```
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

This was obtained on 2026-11-01 with Lean v4.35.0 and Mathlib v4.35.0, for all fifteen theorems (log: `comparator/last_run.log`; RMI at commit `0631e77`). Lean ≥ 4.35 also ships the same checker as `lake comparator`.
