import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Plane.Interpolation
import BerndtssonOrtegaCerda.Plane.Averaged
import BerndtssonOrtegaCerda.Uniform.Theorem5Aux

/-!
# M20(a) — Theorem 5: interpolation for `BF_φ`, conditional on Theorem F

See `blueprint/M20_Uniform.md`, §3.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Bounded perturbations of the weight preserve interpolation for `BF_φ`. -/
theorem isBFInterpolating_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z, |φ z - φ' z| ≤ K) (h : IsBFInterpolating φ' Γ) : IsBFInterpolating φ Γ := by
  intro c ⟨C, hC⟩
  have hK' : ∀ z, |φ' z - φ z| ≤ K := fun z ↦ by rw [abs_sub_comm]; exact hK z
  obtain ⟨f, ⟨hfd, C', hC'⟩, hfc⟩ := h c ⟨Real.exp K * C, fun z hz ↦ by
    calc ‖c z‖ ^ 2 * Real.exp (-φ' z) ≤ ‖c z‖ ^ 2 * (Real.exp K * Real.exp (-φ z)) :=
          mul_le_mul_of_nonneg_left (exp_neg_le_of_abs_sub_le (hK' z)) (by positivity)
      _ = Real.exp K * (‖c z‖ ^ 2 * Real.exp (-φ z)) := by ring
      _ ≤ Real.exp K * C := mul_le_mul_of_nonneg_left (hC z hz) (Real.exp_pos K).le⟩
  refine ⟨f, ⟨hfd, Real.exp K * C', fun z ↦ ?_⟩, hfc⟩
  calc ‖f z‖ ^ 2 * Real.exp (-φ z) ≤ ‖f z‖ ^ 2 * (Real.exp K * Real.exp (-φ' z)) :=
        mul_le_mul_of_nonneg_left (exp_neg_le_of_abs_sub_le (hK z)) (by positivity)
    _ = Real.exp K * (‖f z‖ ^ 2 * Real.exp (-φ' z)) := by ring
    _ ≤ Real.exp K * C' := mul_le_mul_of_nonneg_left (hC' z) (Real.exp_pos K).le

/-- **Theorem 5** (conditional on Theorem F of [Be3]): a uniformly separated sequence satisfying
the hypothesis of Theorem 2(a) is interpolating for `BF_φ`. -/
theorem theorem5 (hF : TheoremF) (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ)
    (hΓ : IsSeparated Γ) (ht : IsThinAvg φ Γ) : IsBFInterpolating φ Γ := by
  sorry

end BOC
