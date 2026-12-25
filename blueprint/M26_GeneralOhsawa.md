# M26 — Theorem E (Ohsawa) for every subharmonic weight

The paper (p. 121) states Theorem E for every subharmonic `ψ` in the disc with `Δ̃ψ > δ > 0`. M16 proves it for `ψ ∈ C²(𝔻)` (`theoremE`). This module removes `C²`.

**Lean files:** `Disc/OhsawaRegularization.lean`, `Disc/OhsawaGeneral.lean`, `Disc/OhsawaSanity.lean` (logarithmic poles).
**Depends on:** M16 (`ohsawa_on`), M18 (Green's formula `t3b_integral_mul_lap`), M24 (`moll`, `exists_test_function`, `ae_tendsto_moll`).
**Origin:** the thesis of the second author, formalized in the companion project MR2714969 (`Tesi.Chapter3.theorem3_5`), contains the same theorem. `OhsawaGeneral.lean` is a copy of that proof. `OhsawaRegularization.lean` is adapted: it uses the mollifications of M24 instead of the libraries AnalysisToolkit and Tau Ceti, so only Mathlib is needed.

## 1. Statement

`HasInvLapGE ψ δ` (in `Defs.lean`), for `ψ : ℂ → ℝ` (only its values on `𝔻` count): `ψ ∈ L¹_loc(𝔻)` and
`δ ∫ χ/(1-|z|²)² dm ≤ ∫ ψ Δχ dm` for all real `χ ∈ C_c^∞(𝔻)`, `χ ≥ 0`, `Δ = ∂²/∂z∂z̄`. This is `Δ̃ψ ≥ δ` in the sense of distributions.

* *It covers every weight of the paper.* If `ψ ≢ -∞` is subharmonic in `𝔻`, it is locally integrable, and finite off a null set, where its value does not matter: the hypothesis, the two integrals and the conclusion only see `ψ` up to null sets. So real values lose nothing. The Laplacian of `ψ` may have a singular part (for instance logarithmic poles); no upper bound is asked.
* *It asks for nothing more than subharmonicity and `Δ̃ψ ≥ δ`.* With `δ ≥ 0` the inequality says that `Δψ` is a positive measure, so `ψ` agrees almost everywhere with a subharmonic function.
* `≥ δ` instead of the `> δ` of the paper: a weaker hypothesis (NOTEBOOK N-19).

**Theorem** (`theoremE_general`). Let `δ > 0`, `HasInvLapGE ψ δ`, `g` measurable on `𝔻` with `∫_𝔻 |g|² e^{-ψ}(1-|z|²) < ∞`. There is `U` with `∂̄U = g` in the sense of distributions on `𝔻` and
`∫_𝔻 |U|² e^{-ψ}/(1-|z|²) dm ≤ (2/δ + 4/δ²) ∫_𝔻 |g|² e^{-ψ}(1-|z|²) dm`, the constant of `theoremE`.

**The `C²` case** (`hasInvLapGE_of_contDiffOn`): `ψ ∈ C²(𝔻)` with `δ ≤ Δ̃ψ` satisfies `HasInvLapGE ψ δ` (Green's formula). So `theoremE_general` contains `theoremE`.

**Logarithmic poles** (`HasInvLapGE.add_log_normSq`): if `HasInvLapGE ψ δ` then `HasInvLapGE (ψ + log|z-a|²) δ`, because `∫ log|z-a|² Δχ = π χ(a) ≥ 0` (vendored library). These are the weights to which Section 3 applies Theorem E.

## 2. Regularization

`k_s` is the radial kernel of M24 (`kernel ((s/2)²) (s²)`), `ψ_s = ψ ∗ k_s` (`moll ψ s`). For `|z| + s ≤ R < 1` only the values of `ψ` on `|w| ≤ R` count, and `ψ 1_{|w| ≤ R}` is integrable.

1. **Laplacian.** `Δ(ψ ∗ k_s)(z) = ∫ ψ(w) (Δk_s)(z-w) dm(w)` for `ψ ∈ L¹_loc`. With `χ(w) = k_s(z-w)` in the hypothesis, `Δψ_s(z) ≥ δ ∫ k_s(z-w)/(1-|w|²)² dm(w)`.
2. **Loss in the constant.** For `|w-z| < s`, `1-|w|² ≤ 1-|z|²+2s`. So `Δ̃ψ_s(z) ≥ δ ((1-|z|²)/(1-|z|²+2s))²`.
3. **Monotonicity.** Let `t ≤ s/2`, `|z| + s < 1`. M24 gives `χ ∈ C_c^∞`, `χ ≥ 0`, zero for `|u| ≥ s`, with `Δχ = k_s - k_t`. Then `ψ_s(z) - ψ_t(z) = ∫ ψ(w) (Δχ)(w-z) dm(w) ≥ δ ∫ χ(w-z)/(1-|w|²)² ≥ 0`.
4. **Limits.** `ψ_s → ψ` almost everywhere as `s = s_n → 0` (Lebesgue points, M24). Since `s_m ≤ s_n/2` for `m > n`, 3 gives `ψ ≤ ψ_{s_n}` almost everywhere on `|z| + s_n < 1`. (The lemma of M24 is applied to `ψ` cut off, which is integrable on `ℂ`.)

## 3. Proof of the theorem

Let `r_n = 1 - 2^{-(n+1)}`, `s_n = 4^{-(n+2)}`, `D_n = {|z| < r_n}`, `ψ_n = ψ_{s_n}` (with `ψ` cut off so that it is smooth on `ℂ`). On `D_n`: `ψ_n` decreases with `n`, `ψ_n ≥ ψ` a.e., and `Δ̃ψ_n ≥ δ_n := δ/(1+2^{-n})²`.

1. M16 on `D_n` (`ohsawa_on`) gives `U_n` with `∂̄U_n = g` in `D_n` and `∫_{D_n} |U_n|² e^{-ψ_n}/(1-|z|²) ≤ C(δ_n) ∫_{D_n} |g|² e^{-ψ_n}(1-|z|²) ≤ C(δ_n) A`, with `A = ∫_𝔻 |g|² e^{-ψ}(1-|z|²)` and `C(δ) = 2/δ + 4/δ²`, because `e^{-ψ_n} ≤ e^{-ψ}`.
2. Put `q_v = (e^v (1-|z|²))^{1/2}` and `V_n = 1_{D_n} U_n/q_{ψ_n}`. Then `‖V_n‖²_{L²(ℂ)} ≤ C(δ_n) A`. Let `X` be a weak limit along an ultrafilter finer than `n → ∞`: `‖X‖² ≤ C(δ) A`. Put `U = X q_ψ`: this is the estimate.
3. **The equation.** Let `α ∈ C_c^∞(𝔻)`, with support in `D_m`. For `n ≥ m`, `-∫ g α = ∫ U_n ∂̄α = ∫ V_n q_{ψ_n} ∂̄α`. As `0 ≤ q_ψ ≤ q_{ψ_n} ≤ q_{ψ_m}` on `D_m`, which is bounded there, `q_{ψ_n} ∂̄α → q_ψ ∂̄α` in `L²` by dominated convergence. A weakly and a strongly convergent sequence can be paired, so `-∫ g α = ∫ X q_ψ ∂̄α = ∫ U ∂̄α`.
4. **Local integrability.** `U = X q_ψ` with `X ∈ L²` and `q_ψ ≤ q_{ψ_m}` bounded a.e. on `D_m`; `g` is locally integrable on each `D_n` by M16, and the `D_n` cover `𝔻`. ∎

**Difference with the text of the paper.** The Appendix takes (9) for general weights from Hörmander's theorem, without details on their regularity. The corrected paper (`fixed/fixed.pdf`) sketches it: approximation from above by smooth subharmonic functions in smaller discs, and a weak limit. This is that argument, with two simplifications: `ψ` is mollified instead of `ψ - δφ₀` (the constant `δ_n → δ` replaces `δ`), and there is one weak limit in `L²(ℂ)` instead of a diagonal sequence.

## 4. Lean statements

```lean
structure HasInvLapGE (ψ : ℂ → ℝ) (δ : ℝ) : Prop where
  locallyIntegrableOn : LocallyIntegrableOn ψ 𝔻
  le_integral : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ 𝔻 →
    (∀ z, 0 ≤ χ z) → δ * ∫ z, χ z / (1 - ‖z‖ ^ 2) ^ 2 ≤ ∫ z, ψ z * lap χ z

theorem hasInvLapGE_of_contDiffOn {ψ : ℂ → ℝ} {δ : ℝ} (hψ : ContDiffOn ℝ 2 ψ 𝔻)
    (hδψ : ∀ z ∈ 𝔻, δ ≤ invLap ψ z) : HasInvLapGE ψ δ

theorem theoremE_general {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℝ} (hψ : HasInvLapGE ψ δ) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict 𝔻))
    (hfin : ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in 𝔻, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol 𝔻 U g
```
