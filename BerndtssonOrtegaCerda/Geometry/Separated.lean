import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Polar

/-!
# M04 — Uniformly separated sets in `ℂ`

See `blueprint/M04_Separated.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

variable {Γ : Set ℂ} {ε : ℝ}

theorem pairwiseDisjoint_ball_of_sep (hε : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → ε ≤ dist a b) :
    Γ.PairwiseDisjoint (fun a ↦ Metric.ball a (ε / 2)) := by
  sorry

theorem IsSeparated.finite_inter_ball (hΓ : IsSeparated Γ) (z : ℂ) (R : ℝ) :
    (Γ ∩ Metric.ball z R).Finite := by
  sorry

theorem IsSeparated.exists_ncard_le (hΓ : IsSeparated Γ) (R : ℝ) :
    ∃ N : ℕ, ∀ z : ℂ, (Γ ∩ Metric.ball z R).ncard ≤ N := by
  sorry

theorem IsSeparated.countable (hΓ : IsSeparated Γ) : Γ.Countable := by
  sorry

theorem IsSeparated.volume_eq_zero (hΓ : IsSeparated Γ) : volume Γ = 0 := by
  sorry

theorem IsSeparated.isClosed (hΓ : IsSeparated Γ) : IsClosed Γ := by
  sorry

theorem IsSeparated.mono {Γ' : Set ℂ} (hΓ : IsSeparated Γ) (h : Γ' ⊆ Γ) : IsSeparated Γ' := by
  sorry

theorem IsSeparated.exists_tsum_lintegral_ball_le (hΓ : IsSeparated Γ) (R : ℝ) :
    ∃ N : ℕ, ∀ F : ℂ → ℝ≥0∞, Measurable F →
      ∑' a : Γ, ∫⁻ z in Metric.ball (a : ℂ) R, F z ≤ (N : ℝ≥0∞) * ∫⁻ z, F z := by
  sorry

theorem tsum_lintegral_ball_le_of_sep (hε0 : 0 < ε)
    (hε : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → ε ≤ dist a b) (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    ∑' a : Γ, ∫⁻ z in Metric.ball (a : ℂ) (ε / 2), F z ≤ ∫⁻ z, F z := by
  sorry

theorem IsSeparated.locallyFinite_ball (hΓ : IsSeparated Γ) (R : ℝ) :
    LocallyFinite (fun a : Γ ↦ Metric.ball (a : ℂ) R) := by
  sorry

end BOC
