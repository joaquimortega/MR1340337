import BerndtssonOrtegaCerda.Defs

/-!
# M02 — Integrals in polar coordinates

See `blueprint/M02_Polar.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

theorem lintegral_comp_normSq_sub (a : ℂ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : ℂ, F (‖z - a‖ ^ 2) = ENNReal.ofReal Real.pi * ∫⁻ t in Set.Ioi (0 : ℝ), F t := by
  sorry

theorem integral_comp_normSq_sub (a : ℂ) {F : ℝ → ℝ} (hF : IntegrableOn F (Set.Ioi 0)) :
    ∫ z : ℂ, F (‖z - a‖ ^ 2) = Real.pi * ∫ t in Set.Ioi (0 : ℝ), F t := by
  sorry

theorem integrable_comp_normSq_sub (a : ℂ) {F : ℝ → ℝ} (hF : IntegrableOn F (Set.Ioi 0)) :
    Integrable (fun z : ℂ ↦ F (‖z - a‖ ^ 2)) := by
  sorry

theorem volume_ball_complex (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  sorry

theorem lintegral_inv_norm_sub_ball (a : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ z in Metric.ball a R, ENNReal.ofReal ‖z - a‖⁻¹ = ENNReal.ofReal (2 * Real.pi * R) := by
  sorry

theorem integrableOn_inv_sub_ball (a : ℂ) (R : ℝ) :
    IntegrableOn (fun z : ℂ ↦ (z - a)⁻¹) (Metric.ball a R) := by
  sorry

theorem locallyIntegrable_inv_sub (a : ℂ) : LocallyIntegrable (fun z : ℂ ↦ (z - a)⁻¹) := by
  sorry

theorem lintegral_inv_norm_sub_le {c w : ℂ} {R : ℝ} (hw : w ∈ Metric.closedBall c R) :
    ∫⁻ z in Metric.closedBall c R, ENNReal.ofReal ‖z - w‖⁻¹ ≤
      ENNReal.ofReal (4 * Real.pi * R) := by
  sorry

theorem lintegral_inv_normSq_sub_ball_eq_top (a : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in Metric.ball a R, ENNReal.ofReal (‖z - a‖⁻¹ ^ 2) = ∞ := by
  sorry

end BOC
