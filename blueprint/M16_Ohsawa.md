# M16 — Theorem E (Ohsawa's L²-estimate in the disc) and its proof from the Appendix

**Lean file:** `BerndtssonOrtegaCerda/Disc/Ohsawa.lean`
**Depends on:** M01, M08 (`weighted_dbar_duality`), M09 (`apriori_estimate`), M15 (G10).
**Used by:** M18 (Thm 3(a)), Main.

## Paper

**Theorem E** [p. 121]. "Let ψ be any subharmonic function in the disk such that `Δ̃ψ > δ > 0`. Then there is a solution `U` to the equation `∂̄U = g` such that
`∫_𝔻 |U|² e^{-ψ}/(1−|z|²) dm ≤ C_δ ∫_𝔻 |g|² e^{-ψ}(1−|z|²) dm`."

**Appendix** [pp. 126–127].
- Let `φ₀ = log 1/(1 − |z|²)`, put `φ = ψ + φ₀` in (9), and use (10) `Δφ₀ ≥ |∂φ₀|²`.
- Substitute `α = γ e^{-φ₀}`. Assume `Δψ ≥ δΔφ₀`, and estimate with `|a+b|² ≤ (1+2/δ)|a|² + (1+δ/2)|b|²`.
- This gives `∫ |γ|² e^ψ/(1−|z|²) ≤ C/δ² ∫ |∂γ/∂z|² (1−|z|²) e^ψ`.
- A "standard functional analysis argument" finishes.

## Our statement

(This module is the `C²` case. `theoremE_general` of M26 is Theorem E for every subharmonic `ψ`, deduced from `ohsawa_on`.)

We assume `ψ ∈ C²` (the paper's "subharmonic" in the Appendix argument is used through (9), which needs regularity). We prove the estimate on any open `Ω ⊆ 𝔻`, which is needed for Thm 3(a) on `Ω = 𝔻 ∖ Γ`. Theorem E is the case `Ω = 𝔻`. The explicit constant is `C_δ = 2/δ + 4/δ²`.

## Proof

**Step 1 (weighted a-priori estimate).** Let `ψ ∈ C²(Ω)` with `lap ψ ≥ δ(1 − |z|²)⁻²` on `Ω`, i.e. `invLap ψ ≥ δ`. Then for `γ ∈ C^∞_c(Ω)`:
`(δ/2) ∫ |γ|² e^ψ/(1−|z|²) ≤ (1 + 2/δ) ∫ |∂̄γ|² (1−|z|²) e^ψ`.

*Proof.* Let `φ₀(z) = −log(1−|z|²)`, which is `C^∞` on `𝔻`. Put `Φ := ψ + φ₀ ∈ C²(Ω)` and `α := γ e^{-φ₀} = γ(1 − |z|²) ∈ C^∞_c(Ω)`.

1. By (AP1) of M09: `∫ lap Φ |α|² e^Φ ≤ ∫ |∂̄α|² e^Φ`.
2. **Left side.** `lap Φ = lap ψ + lap φ₀ ≥ (δ + 1) lap φ₀` (G10), and `|α|²e^Φ = |γ|² e^{ψ − φ₀}`. So LHS `≥ (δ+1) ∫ lap φ₀ |γ|² e^{ψ−φ₀}`.
3. **Right side.** `∂̄α = (∂̄γ − γ ∂̄φ₀) e^{-φ₀}`, so `|∂̄α|²e^Φ = |∂̄γ − γ∂̄φ₀|² e^{ψ−φ₀}`. This is
   `≤ (1 + 2/δ)|∂̄γ|² e^{ψ−φ₀} + (1 + δ/2)|γ|²|∂̄φ₀|² e^{ψ−φ₀}`.
4. **(10).** `|∂̄φ₀|² = |∂φ₀|² = |z|²/(1−|z|²)² ≤ lap φ₀`.
5. **Rearrange.** All integrals are finite (compact support), so
   `(δ/2) ∫ lap φ₀ |γ|² e^{ψ−φ₀} ≤ (1 + 2/δ) ∫ |∂̄γ|² e^{ψ−φ₀}`.
6. **Substitute.** `lap φ₀ e^{-φ₀} = (1−|z|²)⁻¹` and `e^{-φ₀} = 1 − |z|²`. ∎

**Step 2 (duality).** Apply M08 with:
- `w := e^{-ψ}/(1−|z|²)`;
- `K := C_δ e^{-ψ}(1−|z|²)`, where `C_δ := (1 + 2/δ)(2/δ) = 2/δ + 4/δ²`.

Both are continuous and positive on `Ω ⊆ 𝔻`. (AP) is Step 1 divided by `δ/2`:
`∫ |γ|²/K = C_δ⁻¹ ∫ |γ|² e^ψ/(1−|z|²) ≤ ∫|∂̄γ|²(1−|z|²) e^ψ = ∫ |∂̄γ|²/w`.
M08 gives `U` with `∫_Ω |U|² e^{-ψ}/(1−|z|²) ≤ C_δ ∫_Ω |g|² e^{-ψ}(1−|z|²)` and `∂̄U = g` weakly on `Ω`. ∎

## Lean statements

```lean
theorem ohsawa_apriori {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ 𝔻) {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) (hδψ : ∀ z ∈ Ω, δ ≤ invLap ψ z)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    δ / 2 * ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2) ≤
      (1 + 2 / δ) * ∫ z, ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)

theorem ohsawa_on {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ 𝔻) {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) (hδψ : ∀ z ∈ Ω, δ ≤ invLap ψ z)
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hfin : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol Ω U g

/-- **Theorem E** (Ohsawa), for `C²` weights. -/
theorem theoremE {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ 𝔻)
    (hδψ : ∀ z ∈ 𝔻, δ ≤ invLap ψ z) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict 𝔻))
    (hfin : ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in 𝔻, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol 𝔻 U g
```

## Remarks for the notebook

* The paper states Thm E with `Δ̃ψ > δ`, but the Appendix proves it from `Δψ ≥ δΔφ₀`. These are the same condition, since `Δφ₀ = (1−|z|²)⁻²`. Worth stating explicitly.
* The constant: the Appendix gets `(1+2/δ)/(δ/2) = 2/δ + 4/δ²`, written as `C/δ²`. That is correct for `δ ≤ 1`; for large `δ` it is `O(1/δ)`.
