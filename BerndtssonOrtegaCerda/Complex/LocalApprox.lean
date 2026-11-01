import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# M07 — Local holomorphic approximation of the weight

Substitute for the Riesz decomposition.  See `blueprint/M07_LocalApprox.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

theorem exists_local_holo_approx {φ : ℂ → ℝ} {a : ℂ} {R R' M : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hφ : ContDiffOn ℝ 2 φ (Metric.ball a R'))
    (hM : ∀ z ∈ Metric.ball a R', |lap φ z| ≤ M) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball a R) ∧ G a = 0 ∧
      ∀ z ∈ Metric.ball a R, |φ z - φ a - 2 * (G z).re| ≤ 16 * M * R * R' := by
  sorry

/-- Local Bergman inequality for weighted norms [p. 117, "the other inequality is trivial"]. -/
theorem norm_sq_mul_exp_le {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiff ℝ 2 φ) (hM : ∀ z, |lap φ z| ≤ M)
    {h : ℂ → ℂ} (hh : Differentiable ℂ h) {a : ℂ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ENNReal.ofReal (Real.pi * s ^ 2 * (‖h a‖ ^ 2 * Real.exp (-φ a))) ≤
      ENNReal.ofReal (Real.exp (64 * M)) *
        ∫⁻ z in Metric.ball a s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
  sorry

end BOC
