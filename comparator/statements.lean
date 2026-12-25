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

/-- **Theorem 1(a)** of the paper, for every subharmonic `φ` with bounded Laplacian: if `Γ` is
uniformly separated and thin with respect to `Δφ`, it is interpolating for `F²_φ`. -/
theorem theorem1a_general (φ Λ : ℂ → ℝ) (hφ : BddLapWeight φ Λ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinAE Λ Γ) : IsInterpolating φ Γ := sorry

/-- **Theorem 1(b)** of the paper, for every subharmonic `φ` with bounded Laplacian: if `Γ` is
uniformly separated and dense with respect to `Δφ`, it is sampling for `F²_φ`. -/
theorem theorem1b_general (φ Λ : ℂ → ℝ) (hφ : BddLapWeight φ Λ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseAE Λ Γ) : IsSampling φ Γ := sorry

/-- **Theorem 2(a)** of the paper, for every subharmonic `φ` with bounded Laplacian. -/
theorem theorem2a_general (φ Λ : ℂ → ℝ) (hφ : BddLapWeight φ Λ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinMean Λ Γ) : IsInterpolating φ Γ := sorry

/-- **Theorem 2(b)** of the paper, for every subharmonic `φ` with bounded Laplacian. -/
theorem theorem2b_general (φ Λ : ℂ → ℝ) (hφ : BddLapWeight φ Λ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseMean Λ Γ) : IsSampling φ Γ := sorry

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

/-- **Theorem E** (Ohsawa) of the paper, for every subharmonic weight `ψ` with `Δ̃ψ ≥ δ > 0`, with
the explicit constant of the Appendix. -/
theorem theoremE_general {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℝ} (hψ : HasInvLapGE ψ δ) {g : ℂ → ℂ}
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

/-- **Theorem 5**: a uniformly separated sequence satisfying the hypothesis of Theorem 2(a) is
interpolating for `BF_φ`.  (Unconditional: the external Theorem F is proved, blueprint M21.) -/
theorem theorem5 (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinAvg φ Γ) : IsBFInterpolating φ Γ := sorry

/-- **Theorem 5** of the paper, for every subharmonic `φ` with bounded Laplacian: a uniformly
separated sequence satisfying the hypothesis of Theorem 2(a) is interpolating for `BF_φ`. -/
theorem theorem5_general (φ Λ : ℂ → ℝ) (hφ : BddLapWeight φ Λ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinMean Λ Γ) : IsBFInterpolating φ Γ := sorry

/-- **Theorem F** of [Be3], in the generality used for Theorem 5 (one variable, weights
`ψ₀ + ∑ log|z - s|²` with `ψ₀ ∈ C²`, `Δψ₀ ≥ δ`): proved in the project (blueprint M21). -/
theorem theoremF_holds : TheoremF := sorry

/-- **Theorem 6**: a separated sequence in the disc satisfying the hypothesis of Theorem 4(a) is
interpolating for `BF_φ(𝔻)` (corrected definition, NOTEBOOK N-20).  Unconditional: the weighted
sup estimate for `∂̄` that the paper takes from Theorem G of [Be2] comes instead from Theorem 2 of
Ortega-Cerdà (2002), proved in the companion library `OrtegaCerdaMultipliers` (blueprint M23). -/
theorem theorem6 (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ)
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThinAvg φ Γ) : IsDiskBFInterpolating φ Γ := sorry

/-- **Theorem 6** for every weight `φ` subharmonic in `𝔻` with bounded invariant Laplacian `L` (in
the sense of distributions), as in the paper; same conclusion as `theorem6` (blueprint M25). -/
theorem theorem6_general (φ L : ℂ → ℝ) (hφ : BddDiskLapWeight φ L) (Γ : Set ℂ)
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThinMean L Γ) : IsDiskBFInterpolating φ Γ := sorry

/-- **Theorem 6, the paper's route**, conditional on Theorem G of [Be2] (stated as `TheoremG`, for
`C²` weights as in its source; blueprint M22). -/
theorem theorem6_of_theoremG (hG : TheoremG) (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ)
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThinAvg φ Γ) : IsDiskBFInterpolating φ Γ := sorry
