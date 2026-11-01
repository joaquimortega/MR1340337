import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Geometry.Separated
import BerndtssonOrtegaCerda.Potential.Radial

/-!
# M11 — From disc counts to smooth-kernel sums

See `blueprint/M11_DensityTransfer.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- `∑_{w ∈ Γ} ρ(z − w)`; a locally finite sum when `Γ` is separated. -/
def kernelSum (a b : ℝ) (Γ : Set ℂ) (z : ℂ) : ℝ := ∑' w : Γ, kernel a b (z - w)

theorem IsSeparated.kernelSum_eq_sum {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (z : ℂ) :
    kernelSum a b Γ z =
      ∑ w ∈ (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset, kernel a b (z - w) := by
  sorry
theorem IsSeparated.contDiff_kernelSum {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (kernelSum a b Γ) := by
  sorry
theorem IsSeparated.kernelSum_nonneg {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (z : ℂ) : 0 ≤ kernelSum a b Γ z := by
  sorry
theorem IsSeparated.kernelSum_le_ncard {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (z : ℂ) :
    kernelSum a b Γ z ≤ (Real.pi * a)⁻¹ * (Γ ∩ Metric.ball z (Real.sqrt b)).ncard := by
  sorry
theorem IsSeparated.ncard_le_kernelSum {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (z : ℂ) :
    (Real.pi * b)⁻¹ * (Γ ∩ Metric.ball z (Real.sqrt a)).ncard ≤ kernelSum a b Γ z := by
  sorry
theorem IsSeparated.exists_kernelSum_bdd {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : ∃ C : ℝ, ∀ z, kernelSum a b Γ z ≤ C := by
  sorry
theorem thin_kernel {φ : ℂ → ℝ} {Γ : Set ℂ} {M : ℝ} (hΓ : IsSeparated Γ)
    (hM : ∀ z, lap φ z ≤ M) (h : IsThin φ Γ) :
    ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ 0 < δ ∧ ∀ z, Real.pi * kernelSum a b Γ z ≤ lap φ z - δ := by
  sorry
theorem dense_kernel {φ : ℂ → ℝ} {Γ : Set ℂ} {M : ℝ} (hΓ : IsSeparated Γ)
    (hM : ∀ z, lap φ z ≤ M) (h0 : ∀ z, 0 ≤ lap φ z) (h : IsDenseFor φ Γ) :
    ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ 0 < δ ∧ ∀ z, lap φ z + δ ≤ Real.pi * kernelSum a b Γ z := by
  sorry

end BOC
