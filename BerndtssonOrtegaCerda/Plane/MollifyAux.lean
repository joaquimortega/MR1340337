/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Potential.Radial

/-!
# M24 (auxiliary) — radial test functions and derivatives of a mollification

The lemmas of this file are copied, with `BD.lap` replaced by the identical `BOC.lap`, from the
formalization of J. Ortega-Cerdà and K. Seip, *Beurling-type density theorems for weighted `L^p`
spaces of entire functions* (github.com/joaquimortega/MR1655834, commit `bfc86e0`, file
`BeurlingDensity/Regularization/RadialAux.lean`), which was itself built on this library.

See `blueprint/M24_GeneralWeights.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BOC

theorem hasCompactSupport_sub_left {G : ℂ → ℝ} (hc : HasCompactSupport G) (z : ℂ) :
    HasCompactSupport (fun w ↦ G (z - w)) :=
  hc.comp_homeomorph (Homeomorph.subLeft z)

theorem isProfile_of_le {p : ℝ → ℝ} {b B : ℝ} (hp : IsProfile p b) (hbB : b ≤ B) :
    IsProfile p B := by
  refine ⟨hp.pos.trans_le hbB, hp.smooth, hp.nonneg, fun t ht ↦ hp.vanish t (hbB.trans ht),
    hp.const_near_zero, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
    (hp.continuous.intervalIntegrable _ _) (hp.continuous.intervalIntegrable _ _), hp.mass]
  have hzero : ∫ t in b..B, p t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
    · simp
    · intro t ht; rw [uIcc_of_le hbB] at ht; exact hp.vanish t ht.1
  rw [hzero, add_zero]

theorem massFn_planeProfile_le {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁)
    (hb : b₁ ≤ a₂) (hab₂ : a₂ < b₂) {t : ℝ} (ht : 0 ≤ t) :
    massFn (planeProfile a₂ b₂) t ≤ massFn (planeProfile a₁ b₁) t := by
  have hp₁ := isProfile_planeProfile ha₁ hab₁
  have ha₂ : 0 < a₂ := (ha₁.trans hab₁).trans_le hb
  have hp₂ := isProfile_planeProfile ha₂ hab₂
  rcases le_total b₁ t with hbt | htb
  · rw [hp₁.massFn_of_ge hbt]; exact hp₂.massFn_le_one ht
  · have hm₂ : massFn (planeProfile a₂ b₂) t = t * (profMass a₂ b₂)⁻¹ := by
      unfold massFn
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (profMass a₂ b₂)⁻¹) fun τ hτ ↦ by
        rw [uIcc_of_le ht] at hτ
        simp [planeProfile, cutProfile_of_le hab₂ (hτ.2.trans (htb.trans hb))]]
      simp
    have hm₂_le : massFn (planeProfile a₂ b₂) t ≤ t * b₁⁻¹ := by
      rw [hm₂]
      exact mul_le_mul_of_nonneg_left ((inv_anti₀ ha₂ (le_profMass ha₂ hab₂)).trans
        (inv_anti₀ (ha₁.trans hab₁) hb)) ht
    have hanti := antitone_planeProfile ha₁ hab₁
    have hlow : t * planeProfile a₁ b₁ t ≤ massFn (planeProfile a₁ b₁) t := by
      unfold massFn
      calc t * planeProfile a₁ b₁ t = ∫ _ in (0 : ℝ)..t, planeProfile a₁ b₁ t := by simp
        _ ≤ ∫ τ in (0 : ℝ)..t, planeProfile a₁ b₁ τ :=
            intervalIntegral.integral_mono_on ht intervalIntegrable_const
              (hp₁.continuous.intervalIntegrable _ _) (fun τ hτ ↦ hanti hτ.2)
    have hhigh : 1 - massFn (planeProfile a₁ b₁) t ≤
        (b₁ - t) * planeProfile a₁ b₁ t := by
      have hsplit : massFn (planeProfile a₁ b₁) t +
          ∫ τ in t..b₁, planeProfile a₁ b₁ τ = 1 := by
        unfold massFn
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hp₁.continuous.intervalIntegrable _ _) (hp₁.continuous.intervalIntegrable _ _)]
        exact hp₁.mass
      have hint : ∫ τ in t..b₁, planeProfile a₁ b₁ τ ≤
          ∫ _ in t..b₁, planeProfile a₁ b₁ t :=
        intervalIntegral.integral_mono_on htb (hp₁.continuous.intervalIntegrable _ _)
          intervalIntegrable_const (fun τ hτ ↦ hanti hτ.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hint
      linarith
    have hb₁_pos : 0 < b₁ := ha₁.trans hab₁
    have hprod : t ≤ b₁ * massFn (planeProfile a₁ b₁) t := by
      have h1 := mul_le_mul_of_nonneg_left hlow (sub_nonneg.2 htb)
      have h2 := mul_le_mul_of_nonneg_left hhigh ht
      linarith
    exact hm₂_le.trans (by rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ hb₁_pos]; linarith)

theorem sFn_sub_sFn_eq_integral {p₁ p₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp₁ : IsProfile p₁ (R ^ 2)) (hp₂ : IsProfile p₂ (R ^ 2)) (z : ℂ) :
    (sFn p₁ (R ^ 2) (‖z‖ ^ 2) - sFn p₂ (R ^ 2) (‖z‖ ^ 2)) / Real.pi =
      (2 / Real.pi) *
        ∫ t in Ioo ‖z‖ R, (massFn p₁ (t ^ 2) - massFn p₂ (t ^ 2)) / t := by
  rcases le_or_gt R ‖z‖ with hzR | hzR
  · have hz2 : R ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
    rw [hp₁.sFn_of_ge hz2, hp₂.sFn_of_ge hz2, sub_self, zero_div,
      Ioo_eq_empty (not_lt.2 hzR), setIntegral_empty, mul_zero]
  · have hsub : sFn p₁ (R ^ 2) (‖z‖ ^ 2) - sFn p₂ (R ^ 2) (‖z‖ ^ 2) =
        ∫ τ in ‖z‖ ^ 2..R ^ 2, (gFn p₁ τ - gFn p₂ τ) := by
      simp only [sFn]
      rw [show (-Real.log (R ^ 2) + ∫ τ in ‖z‖ ^ 2..R ^ 2, gFn p₁ τ) -
          (-Real.log (R ^ 2) + ∫ τ in ‖z‖ ^ 2..R ^ 2, gFn p₂ τ) =
          (∫ τ in ‖z‖ ^ 2..R ^ 2, gFn p₁ τ) -
          (∫ τ in ‖z‖ ^ 2..R ^ 2, gFn p₂ τ) by ring,
        ← intervalIntegral.integral_sub (hp₁.continuous_gFn.intervalIntegrable _ _)
          (hp₂.continuous_gFn.intervalIntegrable _ _)]
    have hcomp : ∫ τ in ‖z‖ ^ 2..R ^ 2, (gFn p₁ τ - gFn p₂ τ) =
        ∫ t in ‖z‖..R, (gFn p₁ (t ^ 2) - gFn p₂ (t ^ 2)) * (2 * t) := by
      symm
      exact intervalIntegral.integral_comp_mul_deriv (f := fun t : ℝ ↦ t ^ 2) (f' := fun t ↦ 2 * t)
        (g := fun τ ↦ gFn p₁ τ - gFn p₂ τ)
        (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
        (continuous_const.mul continuous_id).continuousOn
        (hp₁.continuous_gFn.sub hp₂.continuous_gFn)
    rw [hsub, hcomp, intervalIntegral.integral_of_le hzR.le, integral_Ioc_eq_integral_Ioo]
    have hcongr : EqOn (fun t ↦ (gFn p₁ (t ^ 2) - gFn p₂ (t ^ 2)) * (2 * t))
        (fun t ↦ 2 * ((massFn p₁ (t ^ 2) - massFn p₂ (t ^ 2)) / t)) (Ioo ‖z‖ R) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt (norm_nonneg z) ht.1
      have ht2_ne : t ^ 2 ≠ 0 := (pow_pos ht_pos 2).ne'
      dsimp only
      rw [gFn_eq_inv_mul_massFn p₁ ht2_ne, gFn_eq_inv_mul_massFn p₂ ht2_ne]
      field_simp [ht_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
    ring

theorem chi_compactSupport_lap {p₁ p₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp₁ : IsProfile p₁ (R ^ 2)) (hp₂ : IsProfile p₂ (R ^ 2)) :
    let χ := fun u : ℂ ↦ (sFn p₁ (R ^ 2) (‖u‖ ^ 2) - sFn p₂ (R ^ 2) (‖u‖ ^ 2)) / Real.pi
    ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      ∀ u, lap χ u = p₂ (‖u‖ ^ 2) / Real.pi - p₁ (‖u‖ ^ 2) / Real.pi := by
  intro χ
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ ↦ sFn p₁ (R ^ 2) (‖u‖ ^ 2)) :=
    hp₁.contDiff_sFn.comp (contDiff_norm_sq ℝ)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ ↦ sFn p₂ (R ^ 2) (‖u‖ ^ 2)) :=
    hp₂.contDiff_sFn.comp (contDiff_norm_sq ℝ)
  refine ⟨(h1.sub h2).div_const Real.pi, ?_, fun u ↦ ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun u hu ↦ ?_
    by_contra huR
    rw [mem_closedBall_zero_iff, not_le] at huR
    have hu2 : R ^ 2 ≤ ‖u‖ ^ 2 := by gcongr
    exact hu (by simp [χ, hp₁.sFn_of_ge hu2, hp₂.sFn_of_ge hu2])
  · have h2' : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ ↦ (-1 : ℝ) * sFn p₂ (R ^ 2) (‖u‖ ^ 2)) :=
      contDiff_const.mul h2
    have hχ_eq : χ = fun w ↦ Real.pi⁻¹ *
        (sFn p₁ (R ^ 2) (‖w‖ ^ 2) + (-1) * sFn p₂ (R ^ 2) (‖w‖ ^ 2)) := by
      ext w; simp only [χ]; ring
    rw [hχ_eq, lap_const_mul _ ((h1.add h2').contDiffAt.of_le (by simp)),
      lap_add (h1.contDiffAt.of_le (by simp)) (h2'.contDiffAt.of_le (by simp)),
      lap_const_mul (-1) (h2.contDiffAt.of_le (by simp)),
      hp₁.lap_sFn_normSq, hp₂.lap_sFn_normSq]
    ring

theorem fderiv_conv_apply {φ G : ℂ → ℝ} (hφ : Continuous φ) (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) (z v : ℂ) :
    fderiv ℝ (fun x ↦ ∫ w, φ w * G (x - w)) z v = ∫ w, φ w * fderiv ℝ G (z - w) v := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : ℂ)
  set R' : ℝ := max R 1
  have hts : tsupport G ⊆ ball 0 R' := hR.trans (ball_subset_ball (le_max_left R 1))
  obtain ⟨Cφ, hCφ⟩ := (isCompact_closedBall z (R' + 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  obtain ⟨CG, hCG⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
    (hG.continuous_fderiv one_ne_zero).continuousOn
  set F : ℂ → ℂ → ℝ := fun x w ↦ φ w * G (x - w)
  set F' : ℂ → ℂ → (ℂ →L[ℝ] ℝ) := fun x w ↦ φ w • fderiv ℝ G (x - w)
  have h_zero : ∀ x ∈ ball z 1, ∀ w ∉ closedBall z (R' + 1),
      G (x - w) = 0 ∧ fderiv ℝ G (x - w) = 0 := fun x hx w hw ↦ by
    rw [mem_closedBall, not_le, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm] at hx
    have hxw : x - w ∉ tsupport G := fun hmem ↦ by
      have h1 : ‖x - w‖ < R' := by simpa [dist_zero_right] using hts hmem
      have h2 : ‖w - z‖ ≤ ‖x - w‖ + ‖x - z‖ := by
        simpa [dist_eq_norm, norm_sub_rev w x] using dist_triangle w x z
      linarith
    rw [notMem_tsupport_iff_eventuallyEq] at hxw
    exact ⟨hxw.eq_of_nhds, hxw.fderiv_eq.trans (by simp)⟩
  have hF_meas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x ↦
      (hφ.mul (hG.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F z) volume := by
    refine (hφ.mul (hG.continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (R' + 1))
        fun w hw ↦ ?_)
    by_contra hwn
    simp only [Function.mem_support, ne_eq, Pi.mul_apply, Function.comp_apply, Pi.sub_apply,
      id_eq] at hw
    rw [(h_zero z (mem_ball_self one_pos) w hwn).1, mul_zero] at hw
    exact hw rfl
  have hF'_meas : AEStronglyMeasurable (F' z) volume :=
    (hφ.smul ((hG.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  have h_bound : ∀ᵐ w ∂volume, ∀ x ∈ ball z 1,
      ‖F' x w‖ ≤ (closedBall z (R' + 1)).indicator (fun _ ↦ max Cφ 0 * max CG 0) w := by
    refine ae_of_all _ fun w x hx ↦ ?_
    by_cases hw : w ∈ closedBall z (R' + 1)
    · rw [indicator_of_mem hw, norm_smul]
      by_cases hxw : x - w ∈ closedBall (0 : ℂ) R'
      · exact mul_le_mul ((hCφ w hw).trans (le_max_left _ _))
          ((hCG (x - w) hxw).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      · have hxw' : x - w ∉ tsupport G := fun hmem ↦ hxw (ball_subset_closedBall (hts hmem))
        rw [notMem_tsupport_iff_eventuallyEq] at hxw'
        have hfd0 : fderiv ℝ G (x - w) = 0 := hxw'.fderiv_eq.trans (by simp)
        simp only [hfd0, norm_zero, mul_zero]
        exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
    · rw [indicator_of_notMem hw]
      simp [F', (h_zero x hx w hw).2]
  have hbound_int : Integrable
      ((closedBall z (R' + 1)).indicator (fun _ ↦ max Cφ 0 * max CG 0)) volume :=
    (integrableOn_const
      (hs := (isCompact_closedBall z (R' + 1)).measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hdiff : ∀ᵐ w ∂volume, ∀ x ∈ ball z 1, HasFDerivAt (fun x ↦ F x w) (F' x w) x := by
    refine ae_of_all _ fun w x _ ↦ ?_
    have hd : HasFDerivAt (fun x ↦ G (x - w)) (fderiv ℝ G (x - w)) x :=
      (hG.differentiable one_ne_zero (x - w)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const w)
    exact hd.const_mul (φ w)
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds z one_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int hdiff
  have hF'_int : Integrable (F' z) volume :=
    Integrable.mono' hbound_int hF'_meas (h_bound.mono fun w hw ↦ hw z (mem_ball_self one_pos))
  rw [hfd.fderiv, ContinuousLinearMap.integral_apply hF'_int]
  simp [F']

theorem lap_even {G : ℂ → ℝ} (hG : ContDiff ℝ 2 G) (hrad : ∀ u, G (-u) = G u)
    (u : ℂ) : lap G (-u) = lap G u := by
  have hderiv1 : ∀ v x, fderiv ℝ (fun y ↦ G (-y)) x v = -fderiv ℝ G (-x) v := fun v x ↦ by
    have hd : fderiv ℝ (fun y ↦ G (-y)) x =
        (fderiv ℝ G (-x)).comp (-ContinuousLinearMap.id ℝ ℂ) :=
      ((hG.differentiable (by norm_num) (-x)).hasFDerivAt.comp x
        (hasFDerivAt_id x).neg).fderiv
    simp [hd]
  have hderiv2 : ∀ v x, fderiv ℝ (fun y ↦ fderiv ℝ G (-y) v) x v =
      -fderiv ℝ (fun y ↦ fderiv ℝ G y v) (-x) v := fun v x ↦ by
    have hG1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ G y v) :=
      (hG.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hd : fderiv ℝ (fun y ↦ fderiv ℝ G (-y) v) x =
        (fderiv ℝ (fun y ↦ fderiv ℝ G y v) (-x)).comp (-ContinuousLinearMap.id ℝ ℂ) :=
      ((hG1.differentiable one_ne_zero (-x)).hasFDerivAt.comp x
        (hasFDerivAt_id x).neg).fderiv
    simp [hd]
  have hcomp : ∀ v, fderiv ℝ (fun y ↦ fderiv ℝ G y v) u v =
      fderiv ℝ (fun y ↦ fderiv ℝ G y v) (-u) v := fun v ↦ by
    have hfun1 : (fun y ↦ fderiv ℝ (fun x ↦ G (-x)) y v) = fun y ↦ fderiv ℝ G y v := by
      ext y; simp [funext hrad]
    have hfun2 : (fun y ↦ fderiv ℝ (fun x ↦ G (-x)) y v) = fun y ↦ -fderiv ℝ G (-y) v :=
      funext (hderiv1 v)
    have h1 := congrArg (fun f ↦ fderiv ℝ f u v) hfun1
    rw [hfun2] at h1
    have hneg : fderiv ℝ (fun y ↦ -fderiv ℝ G (-y) v) u v =
        -fderiv ℝ (fun y ↦ fderiv ℝ G (-y) v) u v := by
      rw [fderiv_fun_neg]; simp
    rw [hneg, hderiv2 v u, neg_neg] at h1
    exact h1.symm
  have hda : DifferentiableAt ℝ (fderiv ℝ G) u :=
    differentiableAt_fderiv_of_contDiffAt hG.contDiffAt
  have hda' : DifferentiableAt ℝ (fderiv ℝ G) (-u) :=
    differentiableAt_fderiv_of_contDiffAt hG.contDiffAt
  simp only [lap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← fderiv_fderiv_apply_const hda 1 1, ← fderiv_fderiv_apply_const hda I I,
    ← fderiv_fderiv_apply_const hda' 1 1, ← fderiv_fderiv_apply_const hda' I I,
    hcomp 1, hcomp I]

theorem hasCompactSupport_kernel {a b : ℝ} (hab : a < b) :
    HasCompactSupport (kernel a b) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) (Real.sqrt (max b 0))) fun z hz ↦ ?_
  by_contra hzb
  rw [mem_closedBall_zero_iff, not_le] at hzb
  have hz2 : b ≤ ‖z‖ ^ 2 := by
    have h1 : Real.sqrt (max b 0) ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
    rw [Real.sq_sqrt (le_max_right b 0)] at h1
    exact (le_max_left b 0).trans h1
  exact hz (kernel_eq_zero hab hz2)

end BOC
