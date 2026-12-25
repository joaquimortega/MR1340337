/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Plane.Mollify

/-!
# M24 — Theorems 1 and 2 for subharmonic weights with bounded Laplacian

The paper allows every subharmonic `φ` whose Laplacian, in the sense of distributions, is bounded.
The theorems for these weights are deduced here from the `C²` case, by mollification.

See `blueprint/M24_GeneralWeights.md`, §3 and §4.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BOC

/-! ### Transfer of the density conditions to the mollified Laplacian -/

/-- **L4.** A thin condition for `F`, valid almost everywhere, gives one for `F ∗ k_s`, valid
everywhere, with a slightly smaller radius. -/
theorem exists_thin_moll {Γ : Set ℂ} (hΓ : IsSeparated Γ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (M : ℝ) : ∃ s ρ : ℝ, 0 < s ∧ 0 < ρ ∧ ∀ F : ℂ → ℝ, LocallyIntegrable F → (∀ᵐ w, F w ≤ M) →
      (∀ᵐ w, ((Γ ∩ ball w r).ncard : ℝ) / r ^ 2 < F w - δ) →
      ∀ z, ((Γ ∩ ball z ρ).ncard : ℝ) / ρ ^ 2 < moll F s z - δ / 2 := by
  have hc : ContinuousAt (fun s : ℝ ↦ M * (r ^ 2 / (r - s) ^ 2 - 1)) 0 := by
    have : (r - 0) ^ 2 ≠ 0 := by simpa using hr.ne'
    fun_prop (disch := assumption)
  have h0 : (fun s : ℝ ↦ M * (r ^ 2 / (r - s) ^ 2 - 1)) 0 < δ / 2 := by
    have : r ^ 2 / (r - 0) ^ 2 = 1 := by rw [sub_zero]; exact div_self (by positivity)
    simp only [this]; linarith
  obtain ⟨s, ⟨hsM, hsr⟩, hs⟩ := (((hc.eventually (gt_mem_nhds h0)).and
    (gt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hρ : 0 < r - s := sub_pos.2 hsr
  refine ⟨s, r - s, hs, hρ, fun F hF hFM hthin z ↦ ?_⟩
  set N : ℝ := ((Γ ∩ ball z (r - s)).ncard : ℝ)
  have h1 : N / r ^ 2 + δ ≤ moll F s z := by
    refine le_moll hF hs (hthin.mono fun w hw hwz ↦ ?_)
    have hsub : Γ ∩ ball z (r - s) ⊆ Γ ∩ ball w r := inter_subset_inter_right _
      (ball_subset_ball' (by rw [dist_comm]; linarith [mem_ball.1 hwz]))
    have hN : N ≤ ((Γ ∩ ball w r).ncard : ℝ) :=
      Nat.cast_le.2 (ncard_le_ncard hsub (hΓ.finite_inter_ball w r))
    have : N / r ^ 2 ≤ ((Γ ∩ ball w r).ncard : ℝ) / r ^ 2 := by gcongr
    linarith
  have h2 : moll F s z ≤ M := moll_le hF hs (hFM.mono fun w hw _ ↦ hw)
  have hq : 0 ≤ r ^ 2 / (r - s) ^ 2 - 1 := by
    rw [sub_nonneg, one_le_div (by positivity)]
    gcongr; linarith
  have h3 : N / (r - s) ^ 2 = N / r ^ 2 + N / r ^ 2 * (r ^ 2 / (r - s) ^ 2 - 1) := by
    field_simp; ring
  have h4 : N / r ^ 2 * (r ^ 2 / (r - s) ^ 2 - 1) ≤ M * (r ^ 2 / (r - s) ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hq
  rw [h3]
  linarith

/-- **L5.** A dense condition for `F`, valid almost everywhere, gives one for `F ∗ k_s`, valid
everywhere, with a slightly larger radius. -/
theorem exists_dense_moll {Γ : Set ℂ} (hΓ : IsSeparated Γ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (M : ℝ) : ∃ s ρ : ℝ, 0 < s ∧ 0 < ρ ∧ ∀ F : ℂ → ℝ, LocallyIntegrable F → (∀ᵐ w, F w ≤ M) →
      (∀ᵐ w, F w + δ < ((Γ ∩ ball w r).ncard : ℝ) / r ^ 2) →
      ∀ z, moll F s z + δ / 2 < ((Γ ∩ ball z ρ).ncard : ℝ) / ρ ^ 2 := by
  have hc : ContinuousAt (fun s : ℝ ↦ (M + δ) * (1 - r ^ 2 / (r + s) ^ 2)) 0 := by
    have : (r + 0) ^ 2 ≠ 0 := by simpa using hr.ne'
    fun_prop (disch := assumption)
  have h0 : (fun s : ℝ ↦ (M + δ) * (1 - r ^ 2 / (r + s) ^ 2)) 0 < δ / 2 := by
    have : r ^ 2 / (r + 0) ^ 2 = 1 := by rw [add_zero]; exact div_self (by positivity)
    simp only [this]; linarith
  obtain ⟨s, hsM, hs⟩ := (((hc.eventually (gt_mem_nhds h0))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hρ : 0 < r + s := by positivity
  refine ⟨s, r + s, hs, hρ, fun F hF hFM hdense z ↦ ?_⟩
  set N : ℝ := ((Γ ∩ ball z (r + s)).ncard : ℝ)
  have h1 : moll F s z ≤ N / r ^ 2 - δ := by
    refine moll_le hF hs (hdense.mono fun w hw hwz ↦ ?_)
    have hsub : Γ ∩ ball w r ⊆ Γ ∩ ball z (r + s) := inter_subset_inter_right _
      (ball_subset_ball' (by linarith [mem_ball.1 hwz]))
    have hN : ((Γ ∩ ball w r).ncard : ℝ) ≤ N :=
      Nat.cast_le.2 (ncard_le_ncard hsub (hΓ.finite_inter_ball z (r + s)))
    have : ((Γ ∩ ball w r).ncard : ℝ) / r ^ 2 ≤ N / r ^ 2 := by gcongr
    linarith
  have h2 : moll F s z ≤ M := moll_le hF hs (hFM.mono fun w hw _ ↦ hw)
  have hq0 : 0 ≤ r ^ 2 / (r + s) ^ 2 := by positivity
  have hq : 0 ≤ 1 - r ^ 2 / (r + s) ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    gcongr; linarith
  have h3 : N / (r + s) ^ 2 = N / r ^ 2 * (r ^ 2 / (r + s) ^ 2) := by
    field_simp
  have h4 : (moll F s z + δ) * (r ^ 2 / (r + s) ^ 2) ≤ N / r ^ 2 * (r ^ 2 / (r + s) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hq0
  have h5 : (moll F s z + δ) * (1 - r ^ 2 / (r + s) ^ 2) ≤
      (M + δ) * (1 - r ^ 2 / (r + s) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hq
  rw [h3]
  linarith

/-! ### A good representative of the Laplacian -/

theorem HasWeakLap.congr {φ Λ Λ' : ℂ → ℝ} (h : HasWeakLap φ Λ) (he : Λ =ᵐ[volume] Λ') :
    HasWeakLap φ Λ' :=
  ⟨h.1, h.2.1.congr he, fun χ hχ hχc ↦ (h.2.2 χ hχ hχc).trans
    (integral_congr_ae (he.mono fun z hz ↦ by simp only [hz]))⟩

/-- `Δφ` has a Borel representative with `0 ≤ Λ ≤ M` everywhere. -/
theorem BddLapWeight.exists_representative {φ Λ : ℂ → ℝ} (hφ : BddLapWeight φ Λ) :
    ∃ (Λ' : ℂ → ℝ) (M : ℝ), Λ =ᵐ[volume] Λ' ∧ Measurable Λ' ∧ (∀ z, 0 ≤ Λ' z ∧ Λ' z ≤ M) ∧
      HasWeakLap φ Λ' := by
  obtain ⟨M, hM⟩ := hφ.bdd
  obtain ⟨w₀, hw₀⟩ := hM.exists
  have hM0 : 0 ≤ M := hw₀.1.trans hw₀.2
  have hm := hφ.hasWeakLap.2.1.aestronglyMeasurable
  have he : Λ =ᵐ[volume] fun z ↦ max 0 (min M (hm.mk Λ z)) := by
    filter_upwards [hm.ae_eq_mk, hM] with z hz hz'
    rw [← hz, min_eq_right hz'.2, max_eq_right hz'.1]
  exact ⟨_, M, he, measurable_const.max (measurable_const.min hm.stronglyMeasurable_mk.measurable),
    fun z ↦ ⟨le_max_left _ _, max_le hM0 (min_le_left _ _)⟩, hφ.hasWeakLap.congr he⟩

theorem locallyIntegrable_of_bdd {F : ℂ → ℝ} (hF : Measurable F) {M : ℝ}
    (hM : ∀ z, 0 ≤ F z ∧ F z ≤ M) : LocallyIntegrable F :=
  (locallyIntegrable_const M).mono hF.aestronglyMeasurable (ae_of_all _ fun z ↦ by
    rw [Real.norm_of_nonneg (hM z).1]
    exact (hM z).2.trans (le_abs_self M))

/-! ### Theorem 1 -/

/-- **Theorem 1(a)** of the paper, for every subharmonic `φ` with bounded Laplacian: if `Γ` is
uniformly separated and thin with respect to `Δφ`, it is interpolating for `F²_φ`. -/
theorem theorem1a_general (φ Λ : ℂ → ℝ) (hφ : BddLapWeight φ Λ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinAE Λ Γ) : IsInterpolating φ Γ := by
  obtain ⟨M, hM⟩ := hφ.bdd
  have hMa : ∀ᵐ z, |Λ z| ≤ M := hM.mono fun z hz ↦ by rw [abs_of_nonneg hz.1]; exact hz.2
  obtain ⟨hφc, hφs⟩ := continuous_and_abs_moll_sub_le hφ.subharmonic hφ.hasWeakLap hMa
  obtain ⟨r, hr, δ, hδ, ht⟩ := ht
  obtain ⟨s, ρ, hs, hρ, h⟩ := exists_thin_moll hΓ hr hδ M
  have hthin : IsThin (moll φ s) Γ := ⟨ρ, hρ, δ / 2, half_pos hδ, fun z ↦
    ⟨hΓ.finite_inter_ball z ρ, by
      rw [lap_moll hφc hφ.hasWeakLap hs]
      exact h Λ hφ.hasWeakLap.2.1 (hM.mono fun w hw ↦ hw.2) (ht.mono fun w hw ↦ hw.2) z⟩⟩
  exact isInterpolating_of_abs_sub_le (K := M * s ^ 2)
    (fun z ↦ by rw [abs_sub_comm]; exact hφs s hs z)
    (theorem1a _ (goodWeight_moll hφc hφ.hasWeakLap hM hs) Γ hΓ hthin)

/-- **Theorem 1(b)** of the paper, for every subharmonic `φ` with bounded Laplacian: if `Γ` is
uniformly separated and dense with respect to `Δφ`, it is sampling for `F²_φ`. -/
theorem theorem1b_general (φ Λ : ℂ → ℝ) (hφ : BddLapWeight φ Λ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseAE Λ Γ) : IsSampling φ Γ := by
  obtain ⟨M, hM⟩ := hφ.bdd
  have hMa : ∀ᵐ z, |Λ z| ≤ M := hM.mono fun z hz ↦ by rw [abs_of_nonneg hz.1]; exact hz.2
  obtain ⟨hφc, hφs⟩ := continuous_and_abs_moll_sub_le hφ.subharmonic hφ.hasWeakLap hMa
  obtain ⟨r, hr, δ, hδ, hd⟩ := hd
  obtain ⟨s, ρ, hs, hρ, h⟩ := exists_dense_moll hΓ hr hδ M
  have hdense : IsDenseFor (moll φ s) Γ := ⟨ρ, hρ, δ / 2, half_pos hδ, fun z ↦ Or.inr (by
    rw [lap_moll hφc hφ.hasWeakLap hs]
    exact h Λ hφ.hasWeakLap.2.1 (hM.mono fun w hw ↦ hw.2)
      (hd.mono fun w hw ↦ hw.resolve_left (not_not.2 (hΓ.finite_inter_ball w r))) z)⟩
  exact isSampling_of_abs_sub_le (K := M * s ^ 2)
    (fun z ↦ by rw [abs_sub_comm]; exact hφs s hs z)
    (theorem1b _ (goodWeight_moll hφc hφ.hasWeakLap hM hs) Γ hΓ hdense)

/-! ### Theorem 2 -/

theorem phiAvg_eq_setIntegral (f : ℂ → ℝ) (r : ℝ) (z : ℂ) :
    phiAvg f r z = (Real.pi * r ^ 2)⁻¹ * ∫ ζ in ball z r, f ζ := by
  rw [phiAvg, setIntegral_ball_zero_add]

theorem measurable_phiAvg {F : ℂ → ℝ} (hF : Measurable F) (r : ℝ) : Measurable (phiAvg F r) := by
  have h : StronglyMeasurable (Function.uncurry fun z w : ℂ ↦ F (z + w)) :=
    (hF.comp measurable_add).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume.restrict (ball (0 : ℂ) r))).measurable.const_mul _

theorem phiAvg_mem_Icc {F : ℂ → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ z, 0 ≤ F z ∧ F z ≤ M)
    {r : ℝ} (hr : 0 < r) (z : ℂ) : 0 ≤ phiAvg F r z ∧ phiAvg F r z ≤ M := by
  have hvol : 0 < Real.pi * r ^ 2 := by positivity
  rw [phiAvg_eq_setIntegral]
  refine ⟨mul_nonneg (inv_nonneg.2 hvol.le)
    (setIntegral_nonneg measurableSet_ball fun w _ ↦ (hM w).1), ?_⟩
  have hle : ∫ w in ball z r, F w ≤ ∫ _ in ball z r, M :=
    setIntegral_mono_on (((locallyIntegrable_of_bdd hF hM).integrableOn_isCompact
      (isCompact_closedBall z r)).mono_set ball_subset_closedBall) integrableOn_const
      measurableSet_ball fun w _ ↦ (hM w).2
  rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_complex z hr.le,
    ENNReal.toReal_ofReal hvol.le] at hle
  rwa [inv_mul_le_iff₀ hvol]

/-- Averages over discs commute with the mollification (Fubini). -/
theorem moll_phiAvg {F : ℂ → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ z, 0 ≤ F z ∧ F z ≤ M)
    {r s : ℝ} (hs : 0 < s) (z : ℂ) : moll (phiAvg F r) s z = phiAvg (moll F s) r z := by
  obtain ⟨ha, hab⟩ := moll_params hs
  set k : ℂ → ℝ := kernel ((s / 2) ^ 2) (s ^ 2)
  have hk : Continuous k := (contDiff_kernel _ _).continuous
  have hkz : Integrable (fun w ↦ k (z - w)) :=
    (continuous_kernel_sub _ _ z).integrable_of_hasCompactSupport
      (hasCompactSupport_sub_left (hasCompactSupport_kernel hab) z)
  have hint : Integrable (Function.uncurry fun w v : ℂ ↦ F (w + v) * k (z - w))
      (volume.prod (volume.restrict (ball (0 : ℂ) r))) := by
    have hfin : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have h1 : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (volume.restrict (ball (0 : ℂ) r)) :=
      integrable_const _
    refine ((hkz.mul_prod h1).const_mul M).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · exact ((hF.comp measurable_add).mul
        (hk.measurable.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable
    · have h0 : 0 ≤ k (z - p.1) := kernel_nonneg ha hab _
      simp only [Function.uncurry, norm_mul, mul_one]
      rw [Real.norm_of_nonneg (hM _).1, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right (hM _).2 h0
  calc moll (phiAvg F r) s z
      = ∫ w, (Real.pi * r ^ 2)⁻¹ * ∫ v in ball (0 : ℂ) r, F (w + v) * k (z - w) := by
        unfold moll phiAvg
        congr 1; ext w
        rw [mul_assoc, ← integral_mul_const]
    _ = (Real.pi * r ^ 2)⁻¹ * ∫ v in ball (0 : ℂ) r, ∫ w, F (w + v) * k (z - w) := by
        rw [integral_const_mul, integral_integral_swap hint]
    _ = phiAvg (moll F s) r z := by
        unfold phiAvg moll
        congr 2; ext v
        rw [← integral_add_right_eq_self (fun w ↦ F w * k (z + v - w)) v]
        congr 1; ext w
        rw [add_sub_add_right_eq_sub]

/-- The common part of Theorems 2 and 5: a smooth weight at bounded distance from `φ` whose
Laplacian is the mollified average of `Δφ`. -/
theorem exists_goodWeight_average {φ Λ : ℂ → ℝ} (hφ : BddLapWeight φ Λ) {r : ℝ} (hr : 0 < r) :
    ∃ (A : ℂ → ℝ) (M : ℝ), LocallyIntegrable A ∧ (∀ z, A z ≤ M) ∧
      (∀ z, A z = (Real.pi * r ^ 2)⁻¹ * ∫ ζ in ball z r, Λ ζ) ∧
      ∀ s, 0 < s → ∃ (φ' : ℂ → ℝ) (K : ℝ), GoodWeight φ' ∧ (∀ z, |φ z - φ' z| ≤ K) ∧
        ∀ z, lap φ' z = moll A s z := by
  obtain ⟨Λ', M, he, hm, hM, hw⟩ := hφ.exists_representative
  have hMa : ∀ᵐ z, |Λ' z| ≤ M :=
    ae_of_all _ fun z ↦ by rw [abs_of_nonneg (hM z).1]; exact (hM z).2
  obtain ⟨hφc, hφs⟩ := continuous_and_abs_moll_sub_le hφ.subharmonic hw hMa
  have hA := phiAvg_mem_Icc hm hM hr
  refine ⟨phiAvg Λ' r, M, locallyIntegrable_of_bdd (measurable_phiAvg hm r) hA,
    fun z ↦ (hA z).2, fun z ↦ ?_, fun s hs ↦ ?_⟩
  · rw [phiAvg_eq_setIntegral,
      setIntegral_congr_ae measurableSet_ball (he.mono fun w hw _ ↦ hw.symm)]
  · have hg := goodWeight_moll hφc hw (ae_of_all _ hM) hs
    obtain ⟨M', hM'⟩ := abs_lap_le_of_goodWeight hg
    refine ⟨phiAvg (moll φ s) r, 128 * M' * r ^ 2 + M * s ^ 2, goodWeight_phiAvg hg hr,
      fun z ↦ ?_, fun z ↦ ?_⟩
    · have h1 := abs_phiAvg_sub_le hg.contDiff hM' hr z
      have h2 := hφs s hs z
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [lap_phiAvg hg.contDiff, moll_phiAvg hm hM hs, phiAvg_eq_setIntegral, avgLap]
      simp only [lap_moll hφc hw hs]

/-- The thin condition of Theorems 2(a) and 5 gives a `C²` weight at bounded distance from `φ` for
which `Γ` is thin. -/
theorem exists_goodWeight_thin {φ Λ : ℂ → ℝ} (hφ : BddLapWeight φ Λ) {Γ : Set ℂ}
    (hΓ : IsSeparated Γ) (ht : IsThinMean Λ Γ) :
    ∃ (φ' : ℂ → ℝ) (K : ℝ), GoodWeight φ' ∧ (∀ z, |φ z - φ' z| ≤ K) ∧ IsThin φ' Γ := by
  obtain ⟨r, hr, δ, hδ, ht⟩ := ht
  obtain ⟨A, M, hAi, hAM, hA, hs⟩ := exists_goodWeight_average hφ hr
  obtain ⟨s, ρ, hs0, hρ, h⟩ := exists_thin_moll hΓ hr hδ M
  obtain ⟨φ', K, hg, hK, hl⟩ := hs s hs0
  refine ⟨φ', K, hg, hK, ρ, hρ, δ / 2, half_pos hδ, fun z ↦ ⟨hΓ.finite_inter_ball z ρ, ?_⟩⟩
  rw [hl]
  exact h A hAi (ae_of_all _ hAM) (ae_of_all _ fun w ↦ by rw [hA]; exact (ht w).2) z

/-- **Theorem 2(a)** of the paper, for every subharmonic `φ` with bounded Laplacian. -/
theorem theorem2a_general (φ Λ : ℂ → ℝ) (hφ : BddLapWeight φ Λ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinMean Λ Γ) : IsInterpolating φ Γ := by
  obtain ⟨φ', K, hg, hK, hthin⟩ := exists_goodWeight_thin hφ hΓ ht
  exact isInterpolating_of_abs_sub_le hK (theorem1a φ' hg Γ hΓ hthin)

/-- **Theorem 2(b)** of the paper, for every subharmonic `φ` with bounded Laplacian. -/
theorem theorem2b_general (φ Λ : ℂ → ℝ) (hφ : BddLapWeight φ Λ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseMean Λ Γ) : IsSampling φ Γ := by
  obtain ⟨r, hr, δ, hδ, hd⟩ := hd
  obtain ⟨A, M, hAi, hAM, hA, hs⟩ := exists_goodWeight_average hφ hr
  obtain ⟨s, ρ, hs0, hρ, h⟩ := exists_dense_moll hΓ hr hδ M
  obtain ⟨φ', K, hg, hK, hl⟩ := hs s hs0
  refine isSampling_of_abs_sub_le hK (theorem1b φ' hg Γ hΓ
    ⟨ρ, hρ, δ / 2, half_pos hδ, fun z ↦ Or.inr ?_⟩)
  rw [hl]
  exact h A hAi (ae_of_all _ hAM) (ae_of_all _ fun w ↦ by
    rw [hA]; exact (hd w).resolve_left (not_not.2 (hΓ.finite_inter_ball w r))) z

end BOC
