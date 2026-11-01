import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Dbar.Duality
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Disc.Geometry

/-!
# M16 — Theorem E (Ohsawa's L²-estimate in the disc) and its proof from the Appendix

See `blueprint/M16_Ohsawa.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Auxiliary facts about `φ₀ = -log(1 - |z|²)` -/

/-- `t ↦ -log(1 - t)`, the radial profile of `φ₀`. -/
theorem ohsawa_contDiffAt_negLog {t : ℝ} (ht : t ≠ 1) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ -Real.log (1 - s)) t :=
  ((Real.contDiffAt_log.2 (sub_ne_zero.2 ht.symm)).comp t
    (contDiffAt_const.sub contDiffAt_id)).neg

/-- `φ₀ = -log(1 - |z|²)` is smooth on the disc. -/
theorem ohsawa_contDiffAt_phi0 {z : ℂ} (hz : z ∈ 𝔻) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ -Real.log (1 - ‖w‖ ^ 2)) z := by
  have h1 : ‖z‖ ^ 2 ≠ 1 := fun h ↦ (one_sub_normSq_pos hz).ne' (by rw [h]; ring)
  exact ContDiffAt.comp (g := fun s : ℝ ↦ -Real.log (1 - s)) (f := fun w : ℂ ↦ ‖w‖ ^ 2) z
    (ohsawa_contDiffAt_negLog h1) (contDiff_norm_sq ℝ).contDiffAt

/-- `∂̄(γ (1 - |z|²)) = (1 - |z|²) ∂̄γ - γ z`. -/
theorem ohsawa_dbar_mul_one_sub_normSq {γ : ℂ → ℂ} {z : ℂ} (hγ : DifferentiableAt ℝ γ z) :
    dbar (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * dbar γ z - γ z * z := by
  have hG : DifferentiableAt ℝ (fun t : ℝ ↦ 1 - t) (‖z‖ ^ 2) :=
    (differentiableAt_const _).sub differentiableAt_id
  have hd : dbar (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z = -z := by
    have h : dbar (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z =
        ((deriv (fun t : ℝ ↦ 1 - t) (‖z‖ ^ 2) : ℝ) : ℂ) * z :=
      dbar_cplx_comp_normSq hG
    rw [h]
    simp
  have hsd : DifferentiableAt ℝ (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z
      ((differentiableAt_const _).sub ((contDiff_norm_sq ℝ).differentiable two_ne_zero z))
  rw [dbar_mul hγ hsd, hd]
  ring

/-- `|a - b|² ≤ (1 + 2/δ)|a|² + (1 + δ/2)|b|²`. -/
theorem ohsawa_norm_sub_sq_le {δ : ℝ} (hδ : 0 < δ) (a b : ℂ) :
    ‖a - b‖ ^ 2 ≤ (1 + 2 / δ) * ‖a‖ ^ 2 + (1 + δ / 2) * ‖b‖ ^ 2 := by
  have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 2 / δ * ‖a‖ ^ 2 + δ / 2 * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ =
      2 / δ * (‖a‖ - δ / 2 * ‖b‖) ^ 2 := by
    field_simp
    ring
  have h4 : 0 ≤ 2 / δ * (‖a‖ - δ / 2 * ‖b‖) ^ 2 := by positivity
  nlinarith

theorem ohsawa_apriori {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ 𝔻) {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) (hδψ : ∀ z ∈ Ω, δ ≤ invLap ψ z)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    δ / 2 * ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2) ≤
      (1 + 2 / δ) * ∫ z, ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z) := by
  have hγ2 : ContDiff ℝ 2 γ := contDiff_two_of_contDiff_top hγ
  have hpos : ∀ z ∈ Ω, 0 < 1 - ‖z‖ ^ 2 := fun z hz ↦ one_sub_normSq_pos (hΩD hz)
  have hγ0 : ∀ z ∉ Ω, γ z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)
  have hdγ0 : ∀ z ∉ Ω, dbar γ z = 0 := fun z hz ↦
    dbar_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)
  -- the weight `Φ = ψ + φ₀`
  have hΦ : ContDiffOn ℝ 2 (fun w ↦ ψ w + -Real.log (1 - ‖w‖ ^ 2)) Ω :=
    hψ.add fun z hz ↦ (ohsawa_contDiffAt_phi0 (hΩD hz)).contDiffWithinAt
  -- the test function `α = γ (1 - |z|²) = γ e^{-φ₀}`
  have hsm : ContDiff ℝ 2 (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hα2 : ContDiff ℝ 2 (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) := hγ2.mul hsm
  have hαc : HasCompactSupport (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) := hc.mul_right
  have hαs : tsupport (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) ⊆ Ω :=
    (tsupport_mul_subset_left).trans hs
  have hdα0 : ∀ z ∉ Ω, dbar (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z = 0 := fun z hz ↦
    dbar_eq_zero_of_notMem_tsupport fun h ↦ hz (hαs h)
  have hAP := apriori_estimate hΩ hΦ hα2 hαc hαs
  -- continuity of the pieces on `Ω`
  have hsc : Continuous fun w : ℂ ↦ 1 - ‖w‖ ^ 2 := continuous_const.sub (continuous_norm.pow 2)
  have hEc : ContinuousOn (fun z ↦ Real.exp (ψ z)) Ω := hψ.continuousOn.rexp
  -- integrability
  have ha : Integrable fun z ↦ ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2) := by
    refine integrable_of_continuousOn_of_eq_zero hΩ hc hs ?_ fun z hz ↦ ?_
    · exact ((hγ2.continuous.norm.pow 2).continuousOn.mul hEc).div hsc.continuousOn
        fun z hz ↦ (hpos z hz).ne'
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hb : Integrable fun z ↦ ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z) := by
    refine integrable_of_continuousOn_of_eq_zero hΩ hc hs ?_ fun z hz ↦ ?_
    · exact (((contDiff_dbar hγ2).continuous.norm.pow 2).continuousOn.mul
        hsc.continuousOn).mul hEc
    · simp [dbar_eq_zero_of_notMem_tsupport hz]
  have hL : Integrable fun z ↦ lap (fun w ↦ ψ w + -Real.log (1 - ‖w‖ ^ 2)) z *
      ‖γ z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 * Real.exp (ψ z + -Real.log (1 - ‖z‖ ^ 2)) := by
    refine integrable_of_continuousOn_of_eq_zero hΩ hc hs ?_ fun z hz ↦ ?_
    · exact ((continuousOn_lap hΩ hΦ).mul (hα2.continuous.norm.pow 2).continuousOn).mul
        hΦ.continuousOn.rexp
    · simp [image_eq_zero_of_notMem_tsupport hz]
  -- pointwise lower bound for the left-hand side
  have hptL : ∀ z, (δ + 1) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) ≤
      lap (fun w ↦ ψ w + -Real.log (1 - ‖w‖ ^ 2)) z *
        ‖γ z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 * Real.exp (ψ z + -Real.log (1 - ‖z‖ ^ 2)) := by
    intro z
    by_cases hz : z ∈ Ω
    · have ht := hpos z hz
      have hψz : ContDiffAt ℝ 2 ψ z := hψ.contDiffAt (hΩ.mem_nhds hz)
      rw [lap_add hψz (ohsawa_contDiffAt_phi0 (hΩD hz)), lap_neg_log_one_sub_normSq (hΩD hz),
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Real.exp_add,
        Real.exp_neg, Real.exp_log ht]
      have heq : (lap ψ z + (1 - ‖z‖ ^ 2)⁻¹ ^ 2) * (‖γ z‖ * (1 - ‖z‖ ^ 2)) ^ 2 *
          (Real.exp (ψ z) * (1 - ‖z‖ ^ 2)⁻¹) =
          (invLap ψ z + 1) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) := by
        simp only [invLap]
        field_simp
      rw [heq]
      have hδz := hδψ z hz
      exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by positivity) ht.le)
    · simp [hγ0 z hz]
  -- pointwise upper bound for the right-hand side
  have hptR : ∀ z, ‖dbar (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z‖ ^ 2 *
        Real.exp (ψ z + -Real.log (1 - ‖z‖ ^ 2)) ≤
      (1 + 2 / δ) * (‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) +
        (1 + δ / 2) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) := by
    intro z
    by_cases hz : z ∈ Ω
    · have ht := hpos z hz
      have hz1 : ‖z‖ < 1 := norm_lt_one_of_mem_disc (hΩD hz)
      rw [ohsawa_dbar_mul_one_sub_normSq (hγ2.differentiable two_ne_zero z), Real.exp_add,
        Real.exp_neg, Real.exp_log ht]
      have h1 := ohsawa_norm_sub_sq_le hδ (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * dbar γ z) (γ z * z)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h1
      have hw : 0 ≤ Real.exp (ψ z) * (1 - ‖z‖ ^ 2)⁻¹ :=
        mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 ht.le)
      have h2 : (‖γ z‖ * ‖z‖) ^ 2 ≤ ‖γ z‖ ^ 2 := by
        rw [mul_pow]
        have : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
        nlinarith [sq_nonneg ‖γ z‖]
      calc ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * dbar γ z - γ z * z‖ ^ 2 *
            (Real.exp (ψ z) * (1 - ‖z‖ ^ 2)⁻¹)
          ≤ ((1 + 2 / δ) * ((1 - ‖z‖ ^ 2) * ‖dbar γ z‖) ^ 2 +
              (1 + δ / 2) * (‖γ z‖ * ‖z‖) ^ 2) * (Real.exp (ψ z) * (1 - ‖z‖ ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right h1 hw
        _ ≤ ((1 + 2 / δ) * ((1 - ‖z‖ ^ 2) * ‖dbar γ z‖) ^ 2 +
              (1 + δ / 2) * ‖γ z‖ ^ 2) * (Real.exp (ψ z) * (1 - ‖z‖ ^ 2)⁻¹) := by
            refine mul_le_mul_of_nonneg_right ?_ hw
            have : 0 ≤ 1 + δ / 2 := by positivity
            nlinarith
        _ = (1 + 2 / δ) * (‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) +
              (1 + δ / 2) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) := by
            field_simp
    · rw [hdα0 z hz, hγ0 z hz, hdγ0 z hz]
      simp
  -- integrate
  have hmain : (δ + 1) * ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2) ≤
      (1 + 2 / δ) * (∫ z, ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) +
        (1 + δ / 2) * ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2) := by
    calc (δ + 1) * ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)
        = ∫ z, (δ + 1) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) :=
          (integral_const_mul _ _).symm
      _ ≤ _ := integral_mono (ha.const_mul _) hL hptL
      _ ≤ _ := hAP
      _ ≤ ∫ z, ((1 + 2 / δ) * (‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) +
            (1 + δ / 2) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2))) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦ by positivity)
            ((hb.const_mul _).add (ha.const_mul _)) (Filter.Eventually.of_forall hptR)
      _ = _ := by
          rw [integral_add (hb.const_mul _) (ha.const_mul _), integral_const_mul,
            integral_const_mul]
  linarith

theorem ohsawa_on {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ 𝔻) {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) (hδψ : ∀ z ∈ Ω, δ ≤ invLap ψ z)
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hfin : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol Ω U g := by
  sorry

/-- **Theorem E** (Ohsawa), for `C²` weights. -/
theorem theoremE {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ 𝔻)
    (hδψ : ∀ z ∈ 𝔻, δ ≤ invLap ψ z) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict 𝔻))
    (hfin : ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in 𝔻, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol 𝔻 U g := by
  sorry

end BOC
