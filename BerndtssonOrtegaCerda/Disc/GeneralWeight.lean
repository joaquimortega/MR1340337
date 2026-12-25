/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Disc.Theorem4Aux
import BerndtssonOrtegaCerda.Plane.GeneralSanity

/-!
# M25 — invariant mollification of a subharmonic weight with bounded invariant Laplacian

For `φ` subharmonic in `𝔻` with `Δ̃φ = L ∈ L^∞` in the sense of distributions
(`BddDiskLapWeight φ L`), the invariant convolution `φ' = φ ∗ K̃` with the smooth kernel of
Theorem 4 is a `C²` weight of the first version of the theorems, `Δ̃φ' = L ∗ K̃`, and `φ - φ'` is
bounded on `𝔻`.

See `blueprint/M25_GeneralDiskWeights.md`, §2.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BOC

/-! ### Step 2: the weak Laplacian and the automorphisms of the disc -/

/-- A locally integrable function times a continuous one vanishing off a pseudo-hyperbolic disc of
centre `z` is integrable on `𝔻`. -/
theorem integrableOn_mul_of_mobius {f g : ℂ → ℝ} (hf : LocallyIntegrableOn f 𝔻)
    (hg : ContinuousOn g 𝔻) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {z : ℂ} (hz : z ∈ 𝔻)
    (h0 : ∀ ζ ∈ 𝔻, ρ ≤ ‖mobius z ζ‖ → g ζ = 0) : IntegrableOn (fun ζ ↦ f ζ * g ζ) 𝔻 := by
  have hz1 := norm_lt_one_of_mem_disc hz
  obtain ⟨ρ₁, -, hρ1, hsupp⟩ := t4_setup (τ := ρ ^ 2) (R := (‖z‖ + 1) / 2) (sq_nonneg ρ)
    (by nlinarith) (by positivity) (by linarith)
  have hsub : closedBall (0 : ℂ) ρ₁ ⊆ 𝔻 := closedBall_subset_ball hρ1
  refine IntegrableOn.of_forall_sdiff_eq_zero ((hf.integrableOn_compact_subset hsub
    (isCompact_closedBall 0 ρ₁)).mul_continuousOn (hg.mono hsub) (isCompact_closedBall 0 ρ₁))
    measurableSet_ball fun ζ hζ ↦ ?_
  rw [h0 ζ hζ.1, mul_zero]
  by_contra hlt
  rw [not_le] at hlt
  exact hζ.2 (mem_closedBall_zero_iff.2 (hsupp z ζ (by linarith) hζ.1 (by gcongr)))

theorem continuousOn_normSq_deriv_mobius {z : ℂ} (hz : z ∈ 𝔻) :
    ContinuousOn (fun ζ ↦ ‖deriv (mobius z) ζ‖ ^ 2) 𝔻 :=
  ((differentiableOn_mobius hz).deriv isOpen_ball).continuousOn.norm.pow 2

/-- The weak Laplacian tested against `u ∘ φ_z`, for a test function `u` on `𝔻`. -/
theorem HasDiskWeakLap.integral_mobius {φ Λ : ℂ → ℝ} (h : HasDiskWeakLap φ Λ) {u : ℂ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hu0 : ∀ w, ρ ≤ ‖w‖ → u w = 0) {z : ℂ} (hz : z ∈ 𝔻) :
    ∫ ζ in 𝔻, φ ζ * (lap u (mobius z ζ) * ‖deriv (mobius z) ζ‖ ^ 2) =
      ∫ ζ in 𝔻, Λ ζ * u (mobius z ζ) := by
  have hz1 := norm_lt_one_of_mem_disc hz
  obtain ⟨ρ₁, -, hρ1, hsupp⟩ := t4_setup (τ := ρ ^ 2) (R := (‖z‖ + 1) / 2) (sq_nonneg ρ)
    (by nlinarith) (by positivity) (by linarith)
  obtain ⟨χ, hχ⟩ : ∃ χ : ℂ → ℝ, χ = 𝔻.indicator (fun ζ ↦ u (mobius z ζ)) := ⟨_, rfl⟩
  have hχ𝔻 : EqOn χ (u ∘ mobius z) 𝔻 := fun ζ hζ ↦ by rw [hχ, indicator_of_mem hζ]; rfl
  have hts : tsupport χ ⊆ closedBall 0 ρ₁ := by
    refine closure_minimal (fun ζ hζ ↦ ?_) isClosed_closedBall
    have hζ𝔻 : ζ ∈ 𝔻 := by
      by_contra hn
      exact hζ (by rw [hχ, indicator_of_notMem hn])
    refine mem_closedBall_zero_iff.2 (hsupp z ζ (by linarith) hζ𝔻 ?_)
    by_contra hlt
    exact hζ ((hχ𝔻 hζ𝔻).trans (hu0 _ (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (not_le.1 hlt)).le))
  have hsub : tsupport χ ⊆ 𝔻 := hts.trans (closedBall_subset_ball hρ1)
  have hmob : ∀ ζ ∈ 𝔻, ContDiffAt ℝ (⊤ : ℕ∞) (mobius z) ζ := fun ζ hζ ↦
    ((Complex.analyticAt_iff_eventually_differentiableAt.2
      (eventually_differentiableAt_mobius hz hζ)).contDiffAt).restrict_scalars ℝ
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := by
    refine contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball (ContDiffOn.congr
      (fun ζ hζ ↦ (hu.contDiffAt.comp ζ (hmob ζ hζ)).contDiffWithinAt) hχ𝔻) hsub
  have hw := h.2.2 χ hχs ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hts)
    hsub
  have e1 : ∫ ζ in 𝔻, φ ζ * lap χ ζ =
      ∫ ζ in 𝔻, φ ζ * (lap u (mobius z ζ) * ‖deriv (mobius z) ζ‖ ^ 2) := by
    refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
    rw [lap_congr (hχ𝔻.eventuallyEq_of_mem (isOpen_ball.mem_nhds hζ)),
      lap_comp_holomorphic (eventually_differentiableAt_mobius hz hζ)
        (hu.contDiffAt.of_le (by simp)) (contDiffAt_mobius hz hζ)]
  rw [← e1, hw]
  exact setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ by rw [hχ𝔻 hζ]; rfl

/-- `φ ∗ K` is `C²` and `Δ̃(φ ∗ K) = L ∗ K`, for a smooth radial kernel `K` with compact support in
`𝔻` and a locally integrable `φ` with `Δ̃φ = L` in the sense of distributions. -/
theorem HasDiskWeakLap.conv_regular {φ L : ℂ → ℝ}
    (h : HasDiskWeakLap φ (fun z ↦ L z / (1 - ‖z‖ ^ 2) ^ 2)) {κ : ℝ → ℝ} {τ : ℝ}
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hτ0 : 0 ≤ τ) (hτ : τ < 1) (hκ0 : ∀ t, τ ≤ t → κ t = 0)
    {z : ℂ} (hz : z ∈ 𝔻) :
    ContDiffAt ℝ 2 (t4Conv φ (t4Rad κ)) z ∧
      invLap (t4Conv φ (t4Rad κ)) z = t4Conv L (t4Rad κ) z := by
  obtain ⟨h1, h2⟩ := t4_conv_local (hκ.of_le (by simp)) hτ0 hτ hκ0 h.1 hz
  refine ⟨h1, h2.trans ?_⟩
  have hw := h.integral_mobius (u := t4Rad κ) (hκ.comp (contDiff_norm_sq ℝ)) (Real.sqrt_nonneg τ)
    (by rw [Real.sqrt_lt' one_pos]; simpa using hτ)
    (fun w hw ↦ hκ0 _ ((Real.sqrt_le_left (norm_nonneg w)).1 hw)) hz
  have hπ := Real.pi_pos.ne'
  have e1 : ∫ ζ in 𝔻, invLap (t4Rad κ) (mobius z ζ) * φ ζ * invDensity ζ = Real.pi⁻¹ *
      ∫ ζ in 𝔻, φ ζ * (lap (t4Rad κ) (mobius z ζ) * ‖deriv (mobius z) ζ‖ ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
    have hm := (one_sub_normSq_pos (mobius_mem_disc hz hζ)).ne'
    rw [← invDensity_mobius_mul_norm_deriv_sq hz hζ]
    unfold invLap invDensity
    field_simp
  rw [e1, hw, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
  have hm := (one_sub_normSq_pos hζ).ne'
  unfold invDensity
  field_simp

/-! ### Step 3: concentrated invariant kernels -/

/-- The invariant convolution of `φ` with the kernel `K_ε` given by `K_ε dλ = k_ε dm`, where `k_ε`
is the Euclidean radial kernel of radius `ε`. -/
def diskMoll (φ : ℂ → ℝ) (ε : ℝ) (z : ℂ) : ℝ :=
  ∫ ζ in 𝔻, φ ζ * (kernel ((ε / 2) ^ 2) (ε ^ 2) (mobius z ζ) * ‖deriv (mobius z) ζ‖ ^ 2)

/-- Comparison of the convolutions of `φ` with two invariant kernels, the second one being more
concentrated: the difference is bounded independently of the second kernel. -/
theorem HasDiskWeakLap.abs_conv_sub_diskMoll_le {φ L : ℂ → ℝ}
    (h : HasDiskWeakLap φ (fun z ↦ L z / (1 - ‖z‖ ^ 2) ^ 2)) {M : ℝ} (hM : ∀ z, 0 ≤ L z ∧ L z ≤ M)
    {p : ℝ → ℝ} {R ε : ℝ} (hR : 0 < R) (hR1 : R < 1) (hp : IsProfile p (R ^ 2)) (hε : 0 < ε)
    (hεR : ε ≤ R) (hm : ∀ t, 0 ≤ t → massFn p t ≤ massFn (planeProfile ((ε / 2) ^ 2) (ε ^ 2)) t)
    (h1 : ∫ u : ℂ, p (‖u‖ ^ 2) / Real.pi = 1) {z : ℂ} (hz : z ∈ 𝔻) :
    |(∫ ζ in 𝔻, φ ζ * (p (‖mobius z ζ‖ ^ 2) / Real.pi * ‖deriv (mobius z) ζ‖ ^ 2)) -
      diskMoll φ ε z| ≤ M * (R ^ 2 / (1 - R ^ 2) ^ 2) := by
  obtain ⟨ha, hab⟩ := moll_params hε
  have hq : IsProfile (planeProfile ((ε / 2) ^ 2) (ε ^ 2)) (R ^ 2) :=
    isProfile_of_le (isProfile_planeProfile ha hab) (by gcongr)
  obtain ⟨χ, hχ, -, hχ0, hχs, hχl, hχi⟩ := exists_profile_test_function hR hq hp hm h1
  have hM0 : 0 ≤ M := (hM 0).1.trans (hM 0).2
  have hmc : ContinuousOn (mobius z) 𝔻 := (differentiableOn_mobius hz).continuousOn
  have hint : ∀ {q : ℝ → ℝ}, IsProfile q (R ^ 2) → IntegrableOn
      (fun ζ ↦ φ ζ * (q (‖mobius z ζ‖ ^ 2) / Real.pi * ‖deriv (mobius z) ζ‖ ^ 2)) 𝔻 := by
    intro q hq
    refine integrableOn_mul_of_mobius h.1 (((hq.continuous.comp_continuousOn
      (hmc.norm.pow 2)).div_const _).mul (continuousOn_normSq_deriv_mobius hz)) hR.le hR1 hz
      fun ζ _ hζ ↦ ?_
    rw [hq.vanish _ (by gcongr), zero_div, zero_mul]
  have key : (∫ ζ in 𝔻, φ ζ * (p (‖mobius z ζ‖ ^ 2) / Real.pi * ‖deriv (mobius z) ζ‖ ^ 2)) -
      diskMoll φ ε z = ∫ ζ in 𝔻, L ζ / (1 - ‖ζ‖ ^ 2) ^ 2 * χ (mobius z ζ) := by
    rw [← h.integral_mobius hχ hR.le hR1 hχs hz, diskMoll]
    simp only [kernel]
    rw [← integral_sub (hint hp) (hint hq)]
    congr 1; ext ζ
    rw [hχl]; ring
  have hχI : IntegrableOn (fun ζ ↦ invDensity ζ * χ (mobius z ζ)) 𝔻 :=
    integrableOn_mul_of_mobius (t4_continuousOn_invDensity.locallyIntegrableOn measurableSet_ball)
      (hχ.continuous.comp_continuousOn hmc) hR.le hR1 hz fun ζ _ hζ ↦ hχs _ hζ
  have hχI0 : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun u hu ↦ hχs u
      (not_le.1 (mt mem_closedBall_zero_iff.2 hu)).le)
  have hR2 : 0 < 1 - R ^ 2 := by nlinarith
  have hint1 : ∫ ζ in 𝔻, invDensity ζ * χ (mobius z ζ) ≤ (Real.pi * (1 - R ^ 2) ^ 2)⁻¹ * R ^ 2 := by
    have e : ∫ ζ in 𝔻, invDensity ζ * χ (mobius z ζ) = ∫ ζ in 𝔻, χ ζ * invDensity ζ := by
      rw [← integral_comp_mobius hz]
      exact setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ mul_comm _ _
    calc ∫ ζ in 𝔻, invDensity ζ * χ (mobius z ζ)
        ≤ ∫ ζ in 𝔻, (Real.pi * (1 - R ^ 2) ^ 2)⁻¹ * χ ζ := by
          rw [e]
          refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_ball fun ζ hζ ↦
            mul_nonneg (hχ0 ζ) (t4_invDensity_pos hζ).le) (hχI0.integrableOn.const_mul _)
            (ae_restrict_of_forall_mem measurableSet_ball fun ζ _ ↦ ?_)
          dsimp only
          rcases le_total R ‖ζ‖ with hζR | hζR
          · rw [hχs ζ hζR, zero_mul, mul_zero]
          · rw [mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (hχ0 ζ)
            unfold invDensity
            gcongr
      _ ≤ (Real.pi * (1 - R ^ 2) ^ 2)⁻¹ * R ^ 2 := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hχI0 (ae_of_all _ hχ0)).trans
            hχi) (by positivity)
  rw [key, ← Real.norm_eq_abs]
  calc ‖∫ ζ in 𝔻, L ζ / (1 - ‖ζ‖ ^ 2) ^ 2 * χ (mobius z ζ)‖
      ≤ ∫ ζ in 𝔻, M * Real.pi * (invDensity ζ * χ (mobius z ζ)) := by
        refine norm_integral_le_of_norm_le (hχI.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_ball fun ζ hζ ↦ ?_)
        have hζ' := one_sub_normSq_pos hζ
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (hM ζ).1 (by positivity)) (hχ0 _)),
          ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hχ0 _)
        have : M * Real.pi * invDensity ζ = M / (1 - ‖ζ‖ ^ 2) ^ 2 := by
          unfold invDensity; field_simp
        rw [this]
        gcongr
        exact (hM ζ).2
    _ ≤ M * Real.pi * ((Real.pi * (1 - R ^ 2) ^ 2)⁻¹ * R ^ 2) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hint1 (by positivity)
    _ = M * (R ^ 2 / (1 - R ^ 2) ^ 2) := by field_simp

/-- Where the kernel of `diskMoll` does not vanish, `ζ` is close to `z`. -/
theorem norm_sub_le_of_kernel_mobius_ne_zero {ε : ℝ} (hε : 0 < ε) {z ζ : ℂ} (hz : z ∈ 𝔻)
    (hζ : ζ ∈ 𝔻) (h : kernel ((ε / 2) ^ 2) (ε ^ 2) (mobius z ζ) ≠ 0) : ‖ζ - z‖ ≤ 2 * ε := by
  have h1 : ‖mobius z ζ‖ < ε := by
    by_contra hn
    rw [not_lt] at hn
    exact h (kernel_eq_zero (moll_params hε).2 (by gcongr))
  have h2 := norm_one_sub_conj_mul_pos hz hζ
  have h3 := norm_one_sub_conj_mul_le z ζ
  have h4 : ‖z‖ * ‖ζ‖ < 1 := norm_mul_lt_one hz hζ
  have e : ‖ζ - z‖ = ‖mobius z ζ‖ * ‖1 - conj z * ζ‖ := by
    rw [mobius, norm_div, div_mul_cancel₀ _ h2.ne', norm_sub_rev]
  rw [e]
  calc ‖mobius z ζ‖ * ‖1 - conj z * ζ‖ ≤ ε * 2 := by gcongr; linarith
    _ = 2 * ε := mul_comm _ _

theorem norm_deriv_mobius_le {z ζ : ℂ} (hz : z ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    ‖deriv (mobius z) ζ‖ ≤ 2 / (1 - ‖z‖) := by
  have hz1 := norm_lt_one_of_mem_disc hz
  have hζ1 := norm_lt_one_of_mem_disc hζ
  have h0 := norm_nonneg z
  have h1 := one_sub_conj_mul_ne_zero_of_mem hz hζ
  have h2 : 1 - ‖z‖ ≤ ‖1 - conj z * ζ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj z * ζ)
    rw [norm_one, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg ζ]
  rw [(hasDerivAt_mobius h1).deriv, norm_div, norm_neg, norm_one_sub_conj_mul_self hz, norm_pow]
  calc (1 - ‖z‖ ^ 2) / ‖1 - conj z * ζ‖ ^ 2 ≤ (1 - ‖z‖ ^ 2) / (1 - ‖z‖) ^ 2 := by
        have : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith
        have : 0 < 1 - ‖z‖ := by linarith
        gcongr
    _ = (1 + ‖z‖) / (1 - ‖z‖) := by
        have : 1 - ‖z‖ ≠ 0 := by linarith
        field_simp
        ring
    _ ≤ 2 / (1 - ‖z‖) := by
        have : 0 < 1 - ‖z‖ := by linarith
        gcongr
        linarith

/-- The kernels of `diskMoll` have total mass `1`. -/
theorem integral_kernel_mobius {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {z : ℂ} (hz : z ∈ 𝔻) :
    ∫ ζ in 𝔻, kernel ((ε / 2) ^ 2) (ε ^ 2) (mobius z ζ) * ‖deriv (mobius z) ζ‖ ^ 2 = 1 := by
  obtain ⟨ha, hab⟩ := moll_params hε
  have e1 : ∫ ζ in 𝔻, kernel ((ε / 2) ^ 2) (ε ^ 2) (mobius z ζ) * ‖deriv (mobius z) ζ‖ ^ 2 =
      ∫ ζ in 𝔻, (fun w ↦ kernel ((ε / 2) ^ 2) (ε ^ 2) w / invDensity w) (mobius z ζ) *
        invDensity ζ := by
    refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
    have := (t4_invDensity_pos (mobius_mem_disc hz hζ)).ne'
    dsimp only
    rw [← invDensity_mobius_mul_norm_deriv_sq hz hζ]
    field_simp
  have e2 : ∫ ζ in 𝔻, kernel ((ε / 2) ^ 2) (ε ^ 2) ζ / invDensity ζ * invDensity ζ =
      ∫ ζ in 𝔻, kernel ((ε / 2) ^ 2) (ε ^ 2) ζ :=
    setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦
      div_mul_cancel₀ _ (t4_invDensity_pos hζ).ne'
  rw [e1, integral_comp_mobius (f := fun w ↦ kernel ((ε / 2) ^ 2) (ε ^ 2) w / invDensity w) hz, e2,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ ?_, integral_kernel ha hab]
  rw [mem_disc_iff_norm_lt_one, not_lt] at hζ
  exact kernel_eq_zero hab (pow_le_pow_left₀ hε.le (hε1.trans hζ) 2)

/-- `φ ∗ K_{ε_n} → φ` almost everywhere on a smaller disc. -/
theorem ae_tendsto_diskMoll_ball {φ : ℂ → ℝ} (hφ : LocallyIntegrableOn φ 𝔻) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) {ρ : ℝ} (hρ : ρ < 1) :
    ∀ᵐ z, z ∈ ball (0 : ℂ) ρ → Tendsto (fun n ↦ diskMoll φ (ε n) z) atTop (𝓝 (φ z)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℝ, f = (closedBall (0 : ℂ) ((1 + ρ) / 2)).indicator φ := ⟨_, rfl⟩
  have hfi : LocallyIntegrable f := by
    rw [hf]
    exact ((integrable_indicator_iff measurableSet_closedBall).2 (hφ.integrableOn_compact_subset
      (closedBall_subset_ball (by linarith)) (isCompact_closedBall _ _))).locallyIntegrable
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℂ)).ae_tendsto_average_norm_sub hfi]
    with z hz hzρ
  have hzρ' := mem_ball_zero_iff.1 hzρ
  have hz𝔻 : z ∈ 𝔻 := ball_subset_ball hρ.le hzρ
  have hz1 := norm_lt_one_of_mem_disc hz𝔻
  have hε2 : Tendsto (fun n ↦ 2 * ε n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hlim.const_mul 2,
      Eventually.of_forall fun n ↦ mul_pos two_pos (hε n)⟩
  have h1 := (hz.comp (Besicovitch.tendsto_filterAt volume z)).comp hε2
  have hsmall : ∀ᶠ n in atTop, ε n < min 1 ((1 - ρ) / 4) :=
    hlim.eventually (gt_mem_nhds (lt_min one_pos (by linarith)))
  have h2 := tendsto_integral_smul_of_tendsto_average_norm_sub (μ := volume) (f := f) (c := f z)
    (a := fun n ↦ closedBall z (2 * ε n))
    (g := fun n ↦ 𝔻.indicator fun ζ ↦
      kernel ((ε n / 2) ^ 2) (ε n ^ 2) (mobius z ζ) * ‖deriv (mobius z) ζ‖ ^ 2) (l := atTop)
    (16 * (2 / (1 - ‖z‖)) ^ 2) h1
    (Eventually.of_forall fun n ↦ hfi.integrableOn_isCompact (isCompact_closedBall _ _))
    (tendsto_const_nhds.congr' ?_) (Eventually.of_forall fun n ζ hζ ↦ ?_)
    (Eventually.of_forall fun n ζ ↦ ?_)
  · have hfz : f z = φ z := by
      rw [hf, indicator_of_mem (mem_closedBall_zero_iff.2 (by linarith))]
    rw [hfz] at h2
    refine h2.congr' (hsmall.mono fun n hn ↦ ?_)
    dsimp only
    rw [diskMoll, ← integral_indicator measurableSet_ball]
    congr 1; ext ζ
    by_cases hζ : ζ ∈ 𝔻
    · rw [indicator_of_mem hζ, indicator_of_mem hζ, smul_eq_mul, mul_comm]
      by_cases h0 : kernel ((ε n / 2) ^ 2) (ε n ^ 2) (mobius z ζ) = 0
      · rw [h0, zero_mul, mul_zero, mul_zero]
      · have h3 := norm_sub_le_of_kernel_mobius_ne_zero (hε n) hz𝔻 hζ h0
        have h4 := norm_sub_norm_le ζ z
        have h5 := hn.trans_le (min_le_right _ _)
        rw [hf, indicator_of_mem (mem_closedBall_zero_iff.2 (by linarith))]
    · rw [indicator_of_notMem hζ, indicator_of_notMem hζ, zero_smul]
  · filter_upwards [hsmall] with n hn
    rw [integral_indicator measurableSet_ball,
      integral_kernel_mobius (hε n) (hn.trans_le (min_le_left _ _)).le hz𝔻]
  · have hζ𝔻 : ζ ∈ 𝔻 := by
      by_contra hn
      exact hζ (indicator_of_notMem hn _)
    have h0 : kernel ((ε n / 2) ^ 2) (ε n ^ 2) (mobius z ζ) ≠ 0 := fun h0 ↦
      hζ (by rw [indicator_of_mem hζ𝔻, h0, zero_mul])
    rw [mem_closedBall, dist_eq_norm]
    exact norm_sub_le_of_kernel_mobius_ne_zero (hε n) hz𝔻 hζ𝔻 h0
  · have hεn := hε n
    obtain ⟨ha, hab⟩ := moll_params hεn
    rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball,
      volume_ball_complex z (by positivity), ENNReal.toReal_ofReal (by positivity)]
    by_cases hζ : ζ ∈ 𝔻
    · rw [indicator_of_mem hζ, abs_of_nonneg (mul_nonneg (kernel_nonneg ha hab _) (sq_nonneg _))]
      calc _ ≤ (Real.pi * (ε n / 2) ^ 2)⁻¹ * (2 / (1 - ‖z‖)) ^ 2 := by
            gcongr
            · exact kernel_le ha hab _
            · exact norm_deriv_mobius_le hz𝔻 hζ
        _ = _ := by field_simp; norm_num
    · rw [indicator_of_notMem hζ, abs_zero]
      positivity

/-- `φ ∗ K_{ε_n} → φ` almost everywhere on `𝔻`. -/
theorem ae_tendsto_diskMoll {φ : ℂ → ℝ} (hφ : LocallyIntegrableOn φ 𝔻) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    ∀ᵐ z, z ∈ 𝔻 → Tendsto (fun n ↦ diskMoll φ (ε n) z) atTop (𝓝 (φ z)) := by
  have h : ∀ m : ℕ, ∀ᵐ z, z ∈ ball (0 : ℂ) (1 - 1 / ((m : ℝ) + 1)) →
      Tendsto (fun n ↦ diskMoll φ (ε n) z) atTop (𝓝 (φ z)) := fun m ↦
    ae_tendsto_diskMoll_ball hφ hε hlim (sub_lt_self _ (by positivity))
  filter_upwards [ae_all_iff.2 h] with z hz hz𝔻
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (norm_lt_one_of_mem_disc hz𝔻))
  exact hz m (mem_ball_zero_iff.2 (by linarith))

/-! ### Step 4: from almost all points to all points -/

/-- A subharmonic function within `C` of a continuous function almost everywhere is so
everywhere. -/
theorem IsDiskSubharmonic.abs_sub_le_of_ae {φ g : ℂ → ℝ} (hφ : IsDiskSubharmonic φ)
    (hg : ContinuousOn g 𝔻) {C : ℝ} (h : ∀ᵐ z, z ∈ 𝔻 → |φ z - g z| ≤ C) :
    ∀ z ∈ 𝔻, |φ z - g z| ≤ C := by
  intro z hz
  have h𝔻 := isOpen_ball.mem_nhds hz
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine sub_le_iff_le_add.2 (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_)
    have hev : ∀ᶠ w in 𝓝 z, w ∈ 𝔻 ∧ g w < c - C :=
      (eventually_of_mem h𝔻 fun _ hw ↦ hw).and
        ((hg.continuousAt h𝔻).eventually (gt_mem_nhds (by linarith)))
    obtain ⟨r, hr, hrc⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
    have hvol : 0 < Real.pi * r ^ 2 := by positivity
    refine (hφ.le_mean z r hr fun w hw ↦ (hrc hw).1).trans ?_
    have hle : ∫ w in ball z r, φ w ≤ ∫ _ in ball z r, c := by
      refine setIntegral_mono_ae_restrict ((hφ.locallyIntegrableOn.integrableOn_compact_subset
        (fun w hw ↦ (hrc hw).1) (isCompact_closedBall z r)).mono_set ball_subset_closedBall)
        integrableOn_const ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_ball]
      filter_upwards [h] with w hw hwr
      have h1 := hrc (ball_subset_closedBall hwr)
      linarith [(abs_le.1 (hw h1.1)).2]
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_complex z hr.le,
      ENNReal.toReal_ofReal hvol.le] at hle
    rwa [inv_mul_le_iff₀ hvol]
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between (show φ z < g z - C by linarith)
    have hev : ∀ᶠ w in 𝓝 z, w ∈ 𝔻 ∧ φ w < c ∧ c < g w - C := by
      have h1 := hφ.upperSemicontinuousOn z hz c hc1
      rw [isOpen_ball.nhdsWithin_eq hz] at h1
      exact (eventually_of_mem h𝔻 fun _ hw ↦ hw).and (h1.and
        (((hg.continuousAt h𝔻).sub continuousAt_const).eventually (lt_mem_nhds hc2)))
    obtain ⟨r, hr, hrc⟩ := Metric.nhds_basis_ball.eventually_iff.1 hev
    refine (isOpen_ball.measure_pos volume ⟨z, mem_ball_self hr⟩).ne'
      (measure_mono_null (fun w hw ↦ ?_) h)
    obtain ⟨h1, h2, h3⟩ := hrc hw
    intro h4
    linarith [(abs_le.1 (h4 h1)).1]

/-! ### Step 0: a representative bounded at every point -/

/-- The invariant Laplacian of a weight has a Borel representative with values in `[0, M]`. -/
theorem BddDiskLapWeight.exists_representative {φ L : ℂ → ℝ} (h : BddDiskLapWeight φ L) :
    ∃ (L' : ℂ → ℝ) (M : ℝ), Measurable L' ∧ (∀ z, 0 ≤ L' z ∧ L' z ≤ M) ∧
      L' =ᵐ[volume.restrict 𝔻] L ∧ HasDiskWeakLap φ (fun z ↦ L' z / (1 - ‖z‖ ^ 2) ^ 2) := by
  obtain ⟨M, hM⟩ := h.bdd
  obtain ⟨hφ, hΛ, hweak⟩ := h.hasWeakLap
  have hLm : AEMeasurable L (volume.restrict 𝔻) := by
    have h1 : AEMeasurable (fun z ↦ L z / (1 - ‖z‖ ^ 2) ^ 2 * (1 - ‖z‖ ^ 2) ^ 2)
        (volume.restrict 𝔻) := hΛ.aestronglyMeasurable.aemeasurable.mul (by fun_prop)
    refine h1.congr (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_)
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (one_sub_normSq_pos hz).ne')
  have hae : (fun z ↦ max 0 (min (max M 0) (hLm.mk L z))) =ᵐ[volume.restrict 𝔻] L := by
    filter_upwards [hM, hLm.ae_eq_mk] with z hz hz'
    rw [← hz', min_eq_right (hz.2.trans (le_max_left _ _)), max_eq_right hz.1]
  refine ⟨_, max M 0, measurable_const.max (measurable_const.min hLm.measurable_mk),
    fun z ↦ ⟨le_max_left _ _, max_le (le_max_right _ _) (min_le_left _ _)⟩, hae, hφ, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht, hti⟩ := hΛ z hz
    refine ⟨t ∩ 𝔻, inter_mem ht self_mem_nhdsWithin,
      (hti.mono_set inter_subset_left).congr_fun_ae ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hae] with w hw
    rw [hw]
  · intro χ hχ hχc hχs
    rw [hweak χ hχ hχc hχs]
    refine integral_congr_ae ?_
    filter_upwards [hae] with w hw
    rw [hw]

end BOC
