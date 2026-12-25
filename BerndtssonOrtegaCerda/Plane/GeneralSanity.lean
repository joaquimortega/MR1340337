/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Plane.Mollify

/-!
# M24 — the general weights contain the `C²` weights

`GoodWeight φ` implies `BddLapWeight φ (lap φ)`, so the general theorems contain the `C²` ones and
their hypotheses can be satisfied.

See `blueprint/M24_GeneralWeights.md`, §5.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BOC

theorem hasWeakLap_of_contDiff {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) : HasWeakLap φ (lap φ) := by
  have hlc : Continuous (lap φ) :=
    continuousOn_univ.mp (continuousOn_lap isOpen_univ hφ.contDiffOn)
  refine ⟨hφ.continuous.locallyIntegrable, hlc.locallyIntegrable, fun χ hχ hχc ↦ ?_⟩
  simpa only [mul_comm] using (integral_mul_lap (hχ.of_le (by simp)) hχc hφ).symm

/-- A `C²` function with `Δφ ≥ 0` on `Δ(z,r)` is below its mean for the radial kernels there. -/
theorem le_integral_kernel_of_lap_nonneg {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (har : a < r ^ 2) {z : ℂ}
    (h0 : ∀ w ∈ ball z r, 0 ≤ lap φ w) :
    φ z ≤ ∫ w, φ w * kernel a (r ^ 2) (z - w) := by
  have hloc := hφ.continuous.locallyIntegrable (μ := (volume : Measure ℂ))
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨η, hη, hηc⟩ := Metric.isOpen_iff.1 (isOpen_Ioi.preimage hφ.continuous) z hc
  set t : ℝ := min η (Real.sqrt a)
  have ht : 0 < t := lt_min hη (Real.sqrt_pos.2 ha)
  have hta : t ^ 2 ≤ a := by
    calc t ^ 2 ≤ Real.sqrt a ^ 2 := by gcongr; exact min_le_right _ _
      _ = a := Real.sq_sqrt ha.le
  obtain ⟨χ, hχ, hχc, hχ0, hχs, hχl, -⟩ := exists_test_function hr ht hta har
  have key : (∫ w, φ w * kernel a (r ^ 2) (z - w)) - moll φ t z = ∫ w, lap φ w * χ (w - z) := by
    rw [← (hasWeakLap_of_contDiff hφ).2.2 (fun w ↦ χ (w - z))
      (hχ.comp (contDiff_id.sub contDiff_const)) (hχc.comp_homeomorph (Homeomorph.subRight z))]
    unfold moll
    rw [← integral_sub (integrable_mul_kernel hloc har z)
      (integrable_mul_kernel hloc (moll_params ht).2 z)]
    congr 1; ext w
    rw [lap_comp_sub, hχl, kernel_sub_comm _ _ z w, kernel_sub_comm _ _ z w]
    ring
  have h1 : 0 ≤ ∫ w, lap φ w * χ (w - z) := integral_nonneg fun w ↦ by
    by_cases hw : w ∈ ball z r
    · exact mul_nonneg (h0 w hw) (hχ0 _)
    · rw [mem_ball, not_lt, dist_eq_norm] at hw
      simp [hχs _ hw]
  have h2 : c ≤ moll φ t z := le_moll hloc ht (ae_of_all _ fun w hw ↦
    (hηc (ball_subset_ball (min_le_left _ _) hw)).le)
  linarith

/-- A `C²` function with `Δφ ≥ 0` on `Δ(z,r)` is below its mean over that disc. -/
theorem le_mean_of_lap_nonneg {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (h0 : ∀ w ∈ ball z r, 0 ≤ lap φ w) :
    φ z ≤ (Real.pi * r ^ 2)⁻¹ * ∫ ζ in ball z r, φ ζ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  have hvol : 0 < Real.pi * r ^ 2 := by positivity
  have hball : ∫ _ in ball z r, C = Real.pi * r ^ 2 * C := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_complex z hr.le,
      ENNReal.toReal_ofReal hvol.le]
  have hI : ∫ w in ball z r, (φ w + C) = (∫ w in ball z r, φ w) + Real.pi * r ^ 2 * C := by
    rw [integral_add (integrableOn_ball_of_continuous hφ.continuous z r) integrableOn_const, hball]
  -- the inequality for the radial kernels, compared with the disc
  have hstep : ∀ a, 0 < a → a < r ^ 2 →
      φ z + C ≤ (Real.pi * a)⁻¹ * ∫ w in ball z r, (φ w + C) := by
    intro a ha har
    have hloc := hφ.continuous.locallyIntegrable (μ := (volume : Measure ℂ))
    have hC1 : Integrable (fun w : ℂ ↦ C * kernel a (r ^ 2) (z - w)) :=
      integrable_mul_kernel (continuous_const (y := C)).locallyIntegrable har z
    have h1 : φ z + C ≤ ∫ w, (φ w + C) * kernel a (r ^ 2) (z - w) := by
      simp only [add_mul]
      rw [integral_add (integrable_mul_kernel hloc har z) hC1, integral_const_mul,
        integral_kernel_sub ha har, mul_one]
      linarith [le_integral_kernel_of_lap_nonneg hφ ha hr har h0]
    refine h1.trans ?_
    rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
    refine integral_mono (by simp only [add_mul]; exact (integrable_mul_kernel hloc har z).add hC1)
      (IntegrableOn.integrable_indicator ((integrableOn_ball_of_continuous
        (hφ.continuous.add continuous_const) z r).const_mul _) measurableSet_ball) fun w ↦ ?_
    dsimp only
    by_cases hw : w ∈ ball z r
    · have h2 : 0 ≤ φ w + C := by
        have := hC w (ball_subset_closedBall hw)
        rw [Real.norm_eq_abs] at this
        linarith [(abs_le.1 this).1]
      rw [indicator_of_mem hw, mul_comm]
      exact mul_le_mul_of_nonneg_right (kernel_le ha har _) h2
    · have : r ^ 2 ≤ ‖z - w‖ ^ 2 := by
        rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at hw
        gcongr
      rw [indicator_of_notMem hw, kernel_eq_zero har this, mul_zero]
  have hlim : Tendsto (fun a : ℝ ↦ (Real.pi * a)⁻¹ * ∫ w in ball z r, (φ w + C)) (𝓝[<] (r ^ 2))
      (𝓝 ((Real.pi * r ^ 2)⁻¹ * ∫ w in ball z r, (φ w + C))) := by
    have hc : ContinuousAt (fun a : ℝ ↦ (Real.pi * a)⁻¹ * ∫ w in ball z r, (φ w + C)) (r ^ 2) := by
      have := hvol.ne'
      fun_prop (disch := assumption)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hfin : φ z + C ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in ball z r, (φ w + C) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < r ^ 2 by positivity)] with a ha
    exact hstep a ha.1 ha.2
  rw [hI, mul_add, inv_mul_cancel_left₀ hvol.ne'] at hfin
  linarith

/-- A `C²` function with `Δφ ≥ 0` is subharmonic. -/
theorem isSubharmonic_of_lap_nonneg {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (h0 : ∀ z, 0 ≤ lap φ z) :
    IsSubharmonic φ :=
  ⟨hφ.continuous.upperSemicontinuous, hφ.continuous.locallyIntegrable, fun _ _ hr ↦
    le_mean_of_lap_nonneg hφ hr fun w _ ↦ h0 w⟩

/-- The `C²` weights are weights of the general class, with `Λ = Δφ`. -/
theorem GoodWeight.bddLapWeight {φ : ℂ → ℝ} (hφ : GoodWeight φ) : BddLapWeight φ (lap φ) := by
  obtain ⟨M, hM⟩ := hφ.lap_bdd
  exact ⟨isSubharmonic_of_lap_nonneg hφ.contDiff hφ.lap_nonneg,
    hasWeakLap_of_contDiff hφ.contDiff, M, ae_of_all _ fun z ↦ ⟨hφ.lap_nonneg z, hM z⟩⟩

end BOC
