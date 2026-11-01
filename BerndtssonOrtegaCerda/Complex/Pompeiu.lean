import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar

/-!
# M05 — Cauchy–Pompeiu formula and the Cauchy transform

See `blueprint/M05_Pompeiu.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Cauchy transform `C[f](w) = (1/π) ∫ f(z)/(w − z) dm(z)`. -/
def cauchyTransform (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (1 / Real.pi : ℂ) * ∫ z, f z / (w - z)

theorem pompeiu {α : ℂ → ℂ} (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (w : ℂ) :
    cauchyTransform (dbar α) w = α w := by
  sorry

theorem continuous_cauchyTransform {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (cauchyTransform f) := by
  sorry

theorem norm_cauchyTransform_le {f : ℂ → ℂ} {M R : ℝ} {c w : ℂ} (hf : Continuous f)
    (hM : ∀ z, ‖f z‖ ≤ M) (hsupp : tsupport f ⊆ Metric.closedBall c R)
    (hw : w ∈ Metric.closedBall c R) :
    ‖cauchyTransform f w‖ ≤ 4 * M * R := by
  sorry

theorem isWeakDbarSol_cauchyTransform {f : ℂ → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    IsWeakDbarSol Set.univ (cauchyTransform f) f := by
  sorry

theorem contDiff_cauchyTransform {β : ℂ → ℂ} (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    (hc : HasCompactSupport β) :
    ContDiff ℝ (⊤ : ℕ∞) (cauchyTransform β) := by
  sorry

theorem dbar_cauchyTransform {β : ℂ → ℂ} (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hc : HasCompactSupport β)
    (w : ℂ) : dbar (cauchyTransform β) w = β w := by
  sorry

theorem differentiableOn_cauchyTransform {f : ℂ → ℂ} (hf : Integrable f)
    (hc : HasCompactSupport f) {U : Set ℂ} (hU : IsOpen U) (hdisj : Disjoint (tsupport f) U) :
    DifferentiableOn ℂ (cauchyTransform f) U := by
  sorry

end BOC
