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

The lemmas of this file, except `fderiv_conv_apply`, are copied, with `BD.lap` replaced by the
identical `BOC.lap`, from the formalization of J. Ortega-Cerdà and K. Seip, *Beurling-type density
theorems for weighted `L^p` spaces of entire functions* (github.com/joaquimortega/MR1655834, commit
`bfc86e0`, file `BeurlingDensity/Regularization/RadialAux.lean`), which was itself built on this
library.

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

/-- The derivative of a convolution falls on the smooth factor. -/
theorem fderiv_conv_apply {φ G : ℂ → ℝ} (hφ : LocallyIntegrable φ) (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) (z v : ℂ) :
    fderiv ℝ (fun x ↦ ∫ w, φ w * G (x - w)) z v = ∫ w, φ w * fderiv ℝ G (z - w) v := by
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hφ hG z
  have hint := (hc.fderiv (𝕜 := ℝ)).convolutionExists_right
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompR ℂ) hφ (hG.continuous_fderiv one_ne_zero) z
  have heq : (fun x ↦ ∫ w, φ w * G (x - w)) =
      convolution φ G (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    ext x; simp [convolution]
  rw [heq, h.fderiv, convolution, ContinuousLinearMap.integral_apply hint]
  simp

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
