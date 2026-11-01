/-- **Hörmander's L²-estimate for `∂̄`** on an open set `Ω ⊆ ℂ` (paper, p. 115 and (8) on
p. 126), for `C²` weights `ψ` and any continuous `0 < Λ ≤ Δψ`. -/
theorem hormander {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ Λ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hΛ : ContinuousOn Λ Ω) (hΛ0 : ∀ z ∈ Ω, 0 < Λ z) (hΛψ : ∀ z ∈ Ω, Λ z ≤ lap ψ z)
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) ∧
      IsWeakDbarSol Ω U g := sorry

/-- **Theorem 1(a).** -/
theorem theorem1a (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThin φ Γ) : IsInterpolating φ Γ := sorry

/-- **Theorem 1(b).** -/
theorem theorem1b (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseFor φ Γ) : IsSampling φ Γ := sorry

/-- **Theorem 2(a).** -/
theorem theorem2a (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinAvg φ Γ) : IsInterpolating φ Γ := sorry

/-- **Theorem 2(b).** -/
theorem theorem2b (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseAvg φ Γ) : IsSampling φ Γ := sorry

/-- **Theorem E** (Ohsawa), for `C²` weights, with the explicit constant of the Appendix. -/
theorem theoremE {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ 𝔻)
    (hδψ : ∀ z ∈ 𝔻, δ ≤ invLap ψ z) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict 𝔻))
    (hfin : ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in 𝔻, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol 𝔻 U g := sorry

/-- **Theorem 3(a).** -/
theorem theorem3a (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (ht : IsDiskThin φ Γ) : IsDiskInterpolating φ Γ := sorry

/-- **Theorem 3(b).** -/
theorem theorem3b (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (hd : IsDiskDense φ Γ) : IsDiskSampling φ Γ := sorry

/-- **Theorem 4(a).** -/
theorem theorem4a (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (ht : IsDiskThinAvg φ Γ) : IsDiskInterpolating φ Γ := sorry

/-- **Theorem 4(b).** -/
theorem theorem4b (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (hd : IsDiskDenseAvg φ Γ) : IsDiskSampling φ Γ := sorry
