import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Polar

/-!
# M03 — Local L² estimates for holomorphic functions

See `blueprint/M03_LocalEstimates.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

theorem norm_sq_le_lintegral_ball {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball a r)) :
    ENNReal.ofReal (Real.pi * r ^ 2 * ‖g a‖ ^ 2) ≤
      ∫⁻ z in Metric.ball a r, ENNReal.ofReal (‖g z‖ ^ 2) := by
  sorry

theorem norm_deriv_sq_le {g : ℂ → ℂ} {a z : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball a R)) (hz : z ∈ Metric.ball a (R / 2)) :
    ENNReal.ofReal (‖deriv g z‖ ^ 2) ≤
      ENNReal.ofReal (256 / (Real.pi * R ^ 4)) *
        ∫⁻ w in Metric.ball a R, ENNReal.ofReal (‖g w‖ ^ 2) := by
  sorry

theorem integral_re_ball {G : ℂ → ℂ} {a : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hG : DifferentiableOn ℂ G (Metric.ball a R)) :
    ∫ z in Metric.ball a r, (G z).re = Real.pi * r ^ 2 * (G a).re := by
  sorry

end BOC
