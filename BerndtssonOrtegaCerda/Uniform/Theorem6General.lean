/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Disc.GeneralWeight
import BerndtssonOrtegaCerda.Uniform.Theorem6Unconditional

/-!
# M25 — Theorem 6 for general subharmonic weights with bounded invariant Laplacian

The `C²` case is `theorem6` (M23).  A general weight is replaced by its invariant convolution with
the smooth kernel of Theorem 4 (`Disc/GeneralWeight.lean`).

See `blueprint/M25_GeneralDiskWeights.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BOC

/-- The profile `p` of the smooth kernel `K̃` of Theorem 4: `K̃ dλ = p(|w|²)/π dm`. -/
theorem discKernel_mul_invDensity {t₁ t₂ t₃ t₄ : ℝ} (w : ℂ) :
    discKernel t₁ t₂ t₃ t₄ w * invDensity w = discProfile t₁ t₂ t₃ t₄ (‖w‖ ^ 2) / Real.pi := by
  unfold discKernel invDensity discProfile
  rw [← div_div, mul_inv]
  ring

/-- The bound `|φ - φ ∗ K̃| ≤ C` on `𝔻`, for the smooth kernel `K̃` of Theorem 4. -/
theorem abs_sub_conv_discKernel_le {φ L : ℂ → ℝ} (hφ : IsDiskSubharmonic φ)
    (h : HasDiskWeakLap φ (fun z ↦ L z / (1 - ‖z‖ ^ 2) ^ 2)) {M : ℝ} (hM : ∀ z, 0 ≤ L z ∧ L z ≤ M)
    {t₂ t₃ R : ℝ} (h₁₂ : 1 / 4 < t₂) (h₂₃ : t₂ ≤ t₃) (hR : 1 / 2 < R) (hR1 : R < 1)
    (h₃₄ : t₃ < R ^ 2) (hc : ContinuousOn (t4Conv φ (discKernel (1 / 4) t₂ t₃ (R ^ 2))) 𝔻) :
    ∀ z ∈ 𝔻, |φ z - t4Conv φ (discKernel (1 / 4) t₂ t₃ (R ^ 2)) z| ≤
      M * (R ^ 2 / (1 - R ^ 2) ^ 2) := by
  have h₁ : (0 : ℝ) < 1 / 4 := by norm_num
  have h₄ : R ^ 2 < 1 := by nlinarith
  have hp := isProfile_discProfile h₁ h₁₂ h₂₃ h₃₄ h₄
  obtain ⟨p, hpdef⟩ : ∃ p, p = discProfile (1 / 4) t₂ t₃ (R ^ 2) := ⟨_, rfl⟩
  rw [← hpdef] at hp
  have hmass : ∫ u : ℂ, p (‖u‖ ^ 2) / Real.pi = 1 := by
    rw [← t4_integral_discKernel h₁ h₁₂ h₂₃ h₃₄ h₄,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := 𝔻) fun u hu ↦ ?_]
    · simp only [discKernel_mul_invDensity, hpdef]
    · rw [mem_disc_iff_norm_lt_one, not_lt] at hu
      rw [hp.vanish _ (h₄.le.trans (one_le_pow₀ hu)), zero_div]
  have hle : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t, 0 ≤ t →
      massFn p t ≤ massFn (planeProfile ((ε / 2) ^ 2) (ε ^ 2)) t := by
    intro ε hε hε1 t ht
    have hq := isProfile_planeProfile (moll_params hε).1 (moll_params hε).2
    rcases le_total t (1 / 4) with h4 | h4
    · have h0 : massFn p t = 0 := by
        rw [massFn, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ ?_]
        · simp
        · rw [uIcc_of_le ht] at hτ
          simp only [hpdef, discProfile, bumpT_eq_zero_of_le h₁₂ (hτ.2.trans h4), mul_zero,
            zero_div]
      rw [h0]
      exact hq.massFn_nonneg ht
    · rw [hq.massFn_of_ge (le_trans (by nlinarith) h4)]
      exact hp.massFn_le_one ht
  have hrepr : ∀ z ∈ 𝔻, t4Conv φ (discKernel (1 / 4) t₂ t₃ (R ^ 2)) z =
      ∫ ζ in 𝔻, φ ζ * (p (‖mobius z ζ‖ ^ 2) / Real.pi * ‖deriv (mobius z) ζ‖ ^ 2) := by
    intro z hz
    refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
    rw [hpdef, ← discKernel_mul_invDensity, ← invDensity_mobius_mul_norm_deriv_sq hz hζ]
    ring
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℕ → ℝ, ε = fun n ↦ (1 / 2) ^ (n + 1) := ⟨_, rfl⟩
  have hε : ∀ n, 0 < ε n := fun n ↦ by rw [hεdef]; positivity
  have hε2 : ∀ n, ε n ≤ 1 / 2 := fun n ↦ by
    rw [hεdef]
    exact pow_le_of_le_one (by norm_num) (by norm_num) n.succ_ne_zero
  have hlim : Tendsto ε atTop (𝓝 0) := by
    rw [hεdef]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  refine hφ.abs_sub_le_of_ae hc ?_
  filter_upwards [ae_tendsto_diskMoll h.1 hε hlim] with z hz hz𝔻
  rw [abs_sub_comm]
  refine le_of_tendsto (tendsto_const_nhds.sub (hz hz𝔻)).abs (Eventually.of_forall fun n ↦ ?_)
  rw [hrepr z hz𝔻]
  exact h.abs_conv_sub_diskMoll_le hM (by linarith) hR1 hp (hε n) ((hε2 n).trans hR.le)
    (hle _ (hε n) (hε2 n)) hmass hz𝔻

/-- **Reduction to `C²` weights in the disc.**  A subharmonic weight `φ` with bounded invariant
Laplacian `L` is within a bounded function of a `C²` weight `φ'` with `|Δ̃φ' - L ∗ ξ_r| ≤ δ/2`. -/
theorem BddDiskLapWeight.exists_goodDiskWeight {φ L : ℂ → ℝ} (h : BddDiskLapWeight φ L) {r : ℝ}
    (hr : 1 / 2 < r) (hr1 : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ' : ℂ → ℝ, GoodDiskWeight φ' ∧ (∃ C, ∀ z ∈ 𝔻, |φ z - φ' z| ≤ C) ∧
      ∀ z ∈ 𝔻, |invLap φ' z - invConvXi L r z| ≤ δ / 2 := by
  obtain ⟨L', M, hLm, hM, hae, hw⟩ := h.exists_representative
  have hM0 : 0 ≤ M := (hM 0).1.trans (hM 0).2
  have h₄ : r ^ 2 < 1 := by nlinarith
  obtain ⟨η, hη, hη1, hηK⟩ := t4_exists_kernel hr hr1 (ε := δ / (2 * (M + 1))) (by positivity)
  have h₁ : (0 : ℝ) < 1 / 4 := by norm_num
  have h₁₂ : (1 / 4 : ℝ) < 1 / 4 + η := by linarith
  have h₂₃ : 1 / 4 + η ≤ r ^ 2 - η := by linarith
  have h₃₄ : r ^ 2 - η < r ^ 2 := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = discKernel (1 / 4) (1 / 4 + η) (r ^ 2 - η) (r ^ 2) := ⟨_, rfl⟩
  have hreg : ∀ z ∈ 𝔻, ContDiffAt ℝ 2 (t4Conv φ K) z ∧ invLap (t4Conv φ K) z = t4Conv L' K z :=
    fun z hz ↦ hK ▸ hw.conv_regular (t4_contDiff_discκ h₁ h₁₂ h₃₄ h₄) (sq_nonneg r) h₄
      (fun t ht ↦ t4_discκ_eq_zero h₃₄ ht) hz
  have hKi : ∫ w in 𝔻, K w * invDensity w = 1 := hK ▸ t4_integral_discKernel h₁ h₁₂ h₂₃ h₃₄ h₄
  have hKI : IntegrableOn (fun w ↦ K w * invDensity w) 𝔻 :=
    Integrable.of_integral_ne_zero (by rw [hKi]; exact one_ne_zero)
  have hK0 : ∀ w ∈ 𝔻, 0 ≤ K w * invDensity w := fun w hw ↦
    mul_nonneg (hK ▸ t4_discκ_nonneg h₁ h₁₂ h₂₃ h₃₄ h₄ _) (t4_invDensity_pos hw).le
  have hmeas : ∀ z, AEStronglyMeasurable (fun w ↦ L' (mobius z w)) (volume.restrict 𝔻) := fun z ↦
    (hLm.comp (by unfold mobius; fun_prop)).aestronglyMeasurable
  have hrepr : ∀ (k : ℂ → ℝ) (z : ℂ), z ∈ 𝔻 →
      t4Conv L' k z = ∫ w in 𝔻, L' (mobius z w) * (k w * invDensity w) := by
    intro k z hz
    rw [t4_conv_eq _ _ hz]
    exact setIntegral_congr_fun measurableSet_ball fun w _ ↦ by ring
  have hbd : ∀ z ∈ 𝔻, 0 ≤ invLap (t4Conv φ K) z ∧ invLap (t4Conv φ K) z ≤ M := by
    intro z hz
    rw [(hreg z hz).2, hrepr _ z hz]
    exact t4_integral_mul_weight_bounds hKI hK0 hKi (hmeas z) (fun w _ ↦ (hM _).1)
      fun w _ ↦ (hM _).2
  have hC2 : ContDiffOn ℝ 2 (t4Conv φ K) 𝔻 := fun z hz ↦ (hreg z hz).1.contDiffWithinAt
  refine ⟨t4Conv φ K, ⟨hC2, fun z hz ↦ ?_, M, fun z hz ↦ (hbd z hz).2⟩,
    ⟨M * (r ^ 2 / (1 - r ^ 2) ^ 2), ?_⟩, fun z hz ↦ ?_⟩
  · have hpos := one_sub_normSq_pos hz
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 (hbd z hz).1
  · subst hK
    exact abs_sub_conv_discKernel_le h.subharmonic hw hM h₁₂ h₂₃ hr hr1 h₃₄ hC2.continuousOn
  · have e : invConvXi L r z = t4Conv L' (xi r) z := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with w hw
      rw [hw]
    rw [e, (hreg z hz).2, hrepr _ z hz, hrepr _ z hz, hK]
    calc _ ≤ M * (δ / (2 * (M + 1))) :=
          hηK _ M (hmeas z) (fun w _ ↦ (hM _).1) fun w _ ↦ (hM _).2
      _ = δ / 2 * (M / (M + 1)) := by field_simp
      _ ≤ δ / 2 := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).2 (by linarith))

/-- **Theorem 6** for every subharmonic weight with bounded invariant Laplacian: `φ` is subharmonic
in `𝔻`, `L` is its invariant Laplacian in the sense of distributions, and `L` is bounded.  A
separated sequence satisfying the hypothesis of Theorem 4(a) is interpolating for `BF_φ(𝔻)`. -/
theorem theorem6_general (φ L : ℂ → ℝ) (hφ : BddDiskLapWeight φ L) (Γ : Set ℂ)
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThinMean L Γ) : IsDiskBFInterpolating φ Γ := by
  obtain ⟨r, hr, hr1, δ, hδ, hthin⟩ := ht
  obtain ⟨φ', hφ', ⟨C, hC⟩, hclose⟩ := hφ.exists_goodDiskWeight hr hr1 hδ
  have hthin' : IsDiskThin φ' Γ := ⟨r, hr, hr1, δ / 2, by positivity, fun z hz ↦
    (hthin z hz).trans_le (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hclose z hz)).1]))⟩
  exact isDiskBFInterpolating_of_abs_sub_le hΓ.1 hC
    (t6u_isDiskBFInterpolating_of_thin hφ' hΓ hthin')

/-! ### The `C²` weights are included -/

/-- The `C²` weights are weights of the general class, with `L = Δ̃φ`. -/
theorem GoodDiskWeight.bddDiskLapWeight {φ : ℂ → ℝ} (hφ : GoodDiskWeight φ) :
    BddDiskLapWeight φ (invLap φ) := by
  obtain ⟨M, hM⟩ := hφ.invLap_bdd
  have hcont := hφ.contDiffOn.continuousOn
  have hlap : EqOn (lap φ) (fun z ↦ invLap φ z / (1 - ‖z‖ ^ 2) ^ 2) 𝔻 := fun z hz ↦
    (mul_div_cancel_left₀ _ (pow_ne_zero 2 (one_sub_normSq_pos hz).ne')).symm
  have hlc := continuousOn_lap isOpen_ball hφ.contDiffOn
  refine ⟨⟨hcont.upperSemicontinuousOn, hcont.locallyIntegrableOn measurableSet_ball,
    fun z r hr hzr ↦ ?_⟩, ⟨hcont.locallyIntegrableOn measurableSet_ball,
    (hlc.congr hlap.symm).locallyIntegrableOn measurableSet_ball, fun χ hχ hχc hχs ↦ ?_⟩, M,
    ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
      ⟨mul_nonneg (sq_nonneg _) (hφ.lap_nonneg z hz), hM z hz⟩⟩
  · -- multiply by a cut-off equal to `1` near `closedBall z r`
    obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn
      ⟨z, mem_closedBall_self hr.le⟩ continuous_norm.continuousOn
    have hm1 := norm_lt_one_of_mem_disc (hzr hw₀)
    have hm0 := norm_nonneg w₀
    obtain ⟨χ, hχs, -, hχt, hχ1, -⟩ := t4_exists_cutoff (a := (1 + ‖w₀‖) / 2)
      (b := (3 + ‖w₀‖) / 4) (by linarith) (by linarith) (by linarith)
    have hg : ContDiff ℝ 2 (fun w ↦ χ w * φ w) :=
      t4_contDiff_mul_of_tsupport isOpen_ball hχs hφ.contDiffOn hχt
    have heq : ∀ w ∈ closedBall z r, (fun w ↦ χ w * φ w) =ᶠ[𝓝 w] φ := fun w hw ↦
      (t4_eventually_eq_one hχ1 (by linarith [show ‖w‖ ≤ ‖w₀‖ from hmax hw])).mono fun y hy ↦ by
        dsimp only; rw [hy, one_mul]
    have hmean := le_mean_of_lap_nonneg hg hr fun w hw ↦ by
      rw [lap_congr (heq w (ball_subset_closedBall hw))]
      exact hφ.lap_nonneg w (hzr (ball_subset_closedBall hw))
    rw [setIntegral_congr_fun measurableSet_ball fun w hw ↦
      (heq w (ball_subset_closedBall hw)).eq_of_nhds] at hmean
    rwa [(heq z (mem_closedBall_self hr.le)).eq_of_nhds] at hmean
  · have hG := t3b_integral_mul_lap isOpen_ball (hχ.of_le (by simp)) hχc hχs hφ.contDiffOn
    have h0 : ∀ z ∉ 𝔻, χ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hz (hχs h)
    have h0' : ∀ z ∉ 𝔻, lap χ z = 0 := fun z hz ↦ by
      have hev : χ =ᶠ[𝓝 z] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hχs h)
      rw [lap_congr hev]
      simp [lap]
    calc ∫ z in 𝔻, φ z * lap χ z = ∫ z, φ z * lap χ z :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [h0' z hz, mul_zero]
      _ = ∫ z, lap φ z * χ z := by simpa only [mul_comm] using hG.symm
      _ = ∫ z in 𝔻, lap φ z * χ z :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
            rw [h0 z hz, mul_zero]).symm
      _ = _ := setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
          dsimp only; rw [hlap hz]

end BOC
