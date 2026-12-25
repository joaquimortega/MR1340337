# M23 — Theorem 6 without Theorem G (via the RMI project)

**Status:** done. The unconditional result is now named `BOC.theorem6` (alias `theorem6_uncond`), and the conditional M22 result is `BOC.theorem6_of_theoremG`. Sorry-free; `#print axioms BOC.theorem6`: `propext`, `Classical.choice`, `Quot.sound`). It depends on the companion project `OrtegaCerdaMultipliers` (github.com/joaquimortega/MR1949832) (Ortega-Cerdà, *Multipliers and weighted ∂̄-estimates*, Rev. Mat. Iberoam. 18 (2002)), through `OC.dbar_sup_estimate_C2_uniform` (RMI M11, a corollary of `OC.theorem2_uniform`).

**Lean files:**
- `BerndtssonOrtegaCerda/Uniform/Theorem6Unconditional.lean`: `theorem theorem6_uncond`, the statement of `theorem6` without the hypothesis `hG : TheoremG`;
- `OrtegaCerdaMultipliers/`: a vendored copy of the RMI library (github.com/joaquimortega/MR1949832; versions in its `VENDORED.md`), declared as a second `lean_lib` in `lakefile.toml`. Only `Theorem6Unconditional.lean` and `Disc/OhsawaSanity.lean` (M26) import it, and the RMI library does not import BOC. The repository therefore depends only on Mathlib.

**Depends on:**
- M22 (`Uniform/Theorem6Aux.lean`): the Blaschke-division finite step;
- RMI: `OC.theorem2_uniform` and RMI M11's bridge lemma for `C²` weights.

## 1. Why this works

Theorem G (Duke 1992, Thm 4) was used in M22 only for one family of weights:
- `ψ₀ = ψ₀(S) ∈ C²(𝔻)` with `δ ≤ invLap ψ₀ ≤ M` uniformly in the finite set `S ⊆ Γ`;
- data `g = ∂̄f_S / B_S`, smooth with compact support in `𝔻`, and `|g| e^{-ψ₀/2} ≤ C D / (1 − |z|)`.

M22 needed *some* solution `W` of `∂̄W = g` on `𝔻` with `|W| e^{-ψ₀/2} ≤ C' D` a.e., and `C'` independent of `S`. The canonical solution was only a means to that end: the rest of M22 uses only the weak equation, holomorphy of `W` near `S` (Weyl, since `g = 0` there), and the a.e. bound.

RMI's Theorem 2 gives such a `W` from an explicit kernel built with multipliers, without boundary regularity. Its uniform form `theorem2_uniform` has a constant that depends only on the doubling constant and the mass radius of the Laplacian measure.

## 2. The finite step with RMI

1. **Weight.** Put `φ := ψ₀/2`. Then `|W| e^{-φ} = |W| e^{-ψ₀/2}`. Its Laplacian measure is `μ := Δφ · dm|_𝔻 = 2 · lap ψ₀ · dm|_𝔻`, where BOC's `lap = Δ/4`.
2. **Hypotheses of `theorem2_uniform`** (RMI M11 bridge lemma). From `δ ≤ (1−|z|²)² lap ψ₀ ≤ M`:
   - **`IsSubharmonicWeight 𝔻 φ μ`:** integration by parts for `C²` functions;
   - **local doubling** in hyperbolic balls, with a constant `C_d(δ, M)`: `μ` is comparable to the hyperbolic area measure, with density between `2δ` and `2M`;
   - **the mass condition** `1 < μ(hypBall z r)` for every `z`, with `r = r(δ)`.
3. **Data.** `essSup |g| (1 − |z|²) e^{-φ} ≤ 2 C D`, so the `p = ∞` norm in `theorem2_uniform` is finite. Measurability: `g` is continuous.
4. **Conclusion.** `theorem2_uniform` at `p = ∞` gives `W` with `IsWeakDbarSol 𝔻 W g` and `essSup |W| e^{-ψ₀/2} ≤ C(δ, M) · 2 C D`. This replaces `t6_ae_bound` (Theorem G plus harmonic replacement): neither the harmonic replacement `P_a` nor the canonical solution is needed any more.
5. **The rest is unchanged from M22:** `U = B_S W`, `H_S = f_S − U` holomorphic with `H_S = c` on `S`, the a.e. bound upgraded to an everywhere bound by continuity, and the normal-family limit.

## 3. Bridging the two projects

- **`IsWeakDbarSol` and `dbar`:** `BOC.IsWeakDbarSol` and `OC.IsWeakDbarSol` (likewise `dbar`, `𝔻`) have textually identical bodies, so a one-line bridge lemma `BOC.isWeakDbarSol_iff_oc` holds by `Iff.rfl`.
- **Norms:** `essSup` with respect to `OC.discMeasure` and with respect to `volume.restrict 𝔻` have the same null sets.

## 4. Comparator and documentation

- Add `theorem6_uncond` to `comparator/statements.lean`. The `Challenge` statement is self-contained in BOC's `Defs`; only the `Solution` side imports RMI.
- `formalization.yaml`:
  - Theorem 6: status proved;
  - Theorem G: no longer a literature dependency for `theorem6_uncond`;
  - add RMI as a dependency project.
- NOTEBOOK: an entry on replacing Duke's Theorem 4 by the multiplier method of the second author's later paper.

## 5. As implemented

- **Bridge.** `disc_eq_oc`, `dbar_eq_oc`, `isWeakDbarSol_iff_oc`, `lap_eq_oc`, `invLap_eq_oc`: all `rfl`/`Iff.rfl`.
- **`t6u_dbar_sup_estimate`.** RMI's `dbar_sup_estimate_C2_uniform` restated for data `g` that is smooth on `𝔻` and vanishes off a compact `L ⊆ 𝔻`, with `|g| e^{-ψ₀/2} ≤ A/(1−|z|²)`. RMI wants a globally smooth `g`, so `g` is extended by `0` off `𝔻` (as in `t6_ae_bound`). Its premise `|g|(1−|z|)e^{-ψ₀/2} ≤ A` follows from `1−|z| ≤ 1−|z|²`. Constant: RMI's `C(δ, M)`.
- **`t6u_finite_step`.** A copy of `t6_finite_step` with the Ohsawa / canonical-solution / Theorem-G block replaced by one call to `t6u_dbar_sup_estimate` (with `A = B_c D`). The final constant is `e^{K/2} + C(δ, M) B_c`. The harmonic replacement `t6_exists_P` and the factor `m = min(δ/4, 1)` are no longer needed.
- **No measurability hypothesis.** Only the canonical solution needed `φ` measurable on `ℂ`. So `t6u_isDiskBFInterpolating_of_thin` drops `hφm`, and `theorem6_uncond` drops the extension of the smoothed weight by `0` off `𝔻`.
- The M22 declarations (`t6_finite_step`, `theorem6`, …) are unchanged.

### The `Challenge` / `Solution` module names

Both projects have root modules named `Challenge` and `Solution`. In `lake env`, `LEAN_PATH` lists the dependency's `lib/lean` before the root package's. So `lean4export Challenge` run under plain `lake env` loads RMI's `Challenge.olean`, not BOC's; see `comparator/README.md` for how comparator is run. `lake build Challenge` and `lake build Solution` do resolve to BOC's own libraries.
