import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Plane.Sampling
import BerndtssonOrtegaCerda.Plane.Interpolation

/-!
# M14 — Theorem 2: averaged density conditions in `ℂ`

See `blueprint/M14_AveragedPlane.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- `φ_r(z) = (πr²)⁻¹ ∫_{|w|<r} φ(z + w) dm(w)`. -/
def phiAvg (φ : ℂ → ℝ) (r : ℝ) (z : ℂ) : ℝ :=
  (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball (0 : ℂ) r, φ (z + w)

theorem contDiff_phiAvg {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 2 (phiAvg φ r) := by
  sorry
theorem lap_phiAvg {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    lap (phiAvg φ r) z = avgLap φ z r := by
  sorry
theorem goodWeight_phiAvg {φ : ℂ → ℝ} (hφ : GoodWeight φ) {r : ℝ} (hr : 0 < r) :
    GoodWeight (phiAvg φ r) := by
  sorry
theorem abs_phiAvg_sub_le {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {M : ℝ} (hM : ∀ z, |lap φ z| ≤ M)
    {r : ℝ} (hr : 0 < r) (z : ℂ) : |phiAvg φ r z - φ z| ≤ 128 * M * r ^ 2 := by
  sorry
theorem isSampling_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z, |φ z - φ' z| ≤ K) (h : IsSampling φ' Γ) : IsSampling φ Γ := by
  sorry
theorem isInterpolating_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z, |φ z - φ' z| ≤ K) (h : IsInterpolating φ' Γ) : IsInterpolating φ Γ := by
  sorry
/-- **Theorem 2(a).** -/
theorem theorem2a (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinAvg φ Γ) : IsInterpolating φ Γ := by
  sorry
/-- **Theorem 2(b).** -/
theorem theorem2b (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseAvg φ Γ) : IsSampling φ Γ := by
  sorry

end BOC
