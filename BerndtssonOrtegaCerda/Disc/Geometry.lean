import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Geometry.Separated

/-!
# M15 — Geometry of the unit disc: Möbius maps, invariant Laplacian, separated sets

See `blueprint/M15_DiscGeometry.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

theorem mobius_mem_disc {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) : mobius a ζ ∈ 𝔻 := by
  sorry
theorem mobius_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) : mobius a (mobius a ζ) = ζ := by
  sorry
theorem mobius_self (a : ℂ) : mobius a a = 0 := by
  sorry
theorem mobius_zero (a : ℂ) : mobius a 0 = a := by
  sorry
theorem one_sub_normSq_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    1 - ‖mobius a ζ‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 - conj a * ζ‖ ^ 2 := by
  sorry
theorem differentiableOn_mobius {a : ℂ} (ha : a ∈ 𝔻) : DifferentiableOn ℂ (mobius a) 𝔻 := by
  sorry
theorem deriv_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    deriv (mobius a) ζ = -(1 - ‖a‖ ^ 2 : ℂ) / (1 - conj a * ζ) ^ 2 := by
  sorry
theorem norm_deriv_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    ‖deriv (mobius a) ζ‖ = (1 - ‖mobius a ζ‖ ^ 2) / (1 - ‖ζ‖ ^ 2) := by
  sorry
theorem lap_comp_holomorphic {u : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w)
    (hu : ContDiffAt ℝ 2 u (F z)) (hF2 : ContDiffAt ℝ 2 F z) :
    lap (u ∘ F) z = lap u (F z) * ‖deriv F z‖ ^ 2 := by
  sorry
theorem invLap_comp_mobius {u : ℂ → ℝ} {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻)
    (hu : ContDiffAt ℝ 2 u (mobius a z)) :
    invLap (u ∘ mobius a) z = invLap u (mobius a z) := by
  sorry
theorem pseudoHyp_comm (z ζ : ℂ) : pseudoHyp z ζ = pseudoHyp ζ z := by
  sorry
theorem pseudoHyp_mobius {a u v : ℂ} (ha : a ∈ 𝔻) (hu : u ∈ 𝔻) (hv : v ∈ 𝔻) :
    pseudoHyp (mobius a u) (mobius a v) = pseudoHyp u v := by
  sorry
theorem pseudoHyp_triangle {u v w : ℂ} (hu : u ∈ 𝔻) (hv : v ∈ 𝔻) (hw : w ∈ 𝔻) :
    pseudoHyp u w ≤ pseudoHyp u v + pseudoHyp v w := by
  sorry
theorem ball_subset_pseudoBall {a : ℂ} (ha : a ∈ 𝔻) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Metric.ball a (s * (1 - ‖a‖ ^ 2) / 2) ⊆ {z ∈ 𝔻 | pseudoHyp a z < s} := by
  sorry
theorem pseudoBall_subset_ball {a : ℂ} (ha : a ∈ 𝔻) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    {z ∈ 𝔻 | pseudoHyp a z < s} ⊆ Metric.ball a (s * (1 - ‖a‖ ^ 2) / (1 - s)) := by
  sorry
theorem one_sub_normSq_comparable {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) {s : ℝ} (hs1 : s < 1)
    (hρ : pseudoHyp a z < s) :
    (1 - s) / (1 + s) * (1 - ‖a‖ ^ 2) ≤ 1 - ‖z‖ ^ 2 ∧
      1 - ‖z‖ ^ 2 ≤ (1 + s) / (1 - s) * (1 - ‖a‖ ^ 2) := by
  sorry
theorem integral_comp_mobius {f : ℂ → ℝ} {a : ℂ} (ha : a ∈ 𝔻) :
    ∫ ζ in 𝔻, f (mobius a ζ) * invDensity ζ = ∫ ζ in 𝔻, f ζ * invDensity ζ := by
  sorry
theorem IsDiskSeparated.exists_ncard_le {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {s : ℝ}
    (hs1 : s < 1) : ∃ N : ℕ, ∀ z ∈ 𝔻, {w ∈ Γ | pseudoHyp z w < s}.ncard ≤ N := by
  sorry
theorem IsDiskSeparated.finite_pseudoBall {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {s : ℝ}
    (hs1 : s < 1) (z : ℂ) (hz : z ∈ 𝔻) : {w ∈ Γ | pseudoHyp z w < s}.Finite := by
  sorry
theorem IsDiskSeparated.isOpen_diff {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) : IsOpen (𝔻 \ Γ) := by
  sorry
theorem IsDiskSeparated.volume_eq_zero {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) : volume Γ = 0 := by
  sorry
theorem IsDiskSeparated.exists_tsum_lintegral_le {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {s : ℝ}
    (hs1 : s < 1) : ∃ N : ℕ, ∀ F : ℂ → ℝ≥0∞, Measurable F →
      ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < s}, F z ≤ (N : ℝ≥0∞) * ∫⁻ z in 𝔻, F z := by
  sorry
theorem lap_neg_log_one_sub_normSq {z : ℂ} (hz : z ∈ 𝔻) :
    lap (fun w ↦ -Real.log (1 - ‖w‖ ^ 2)) z = (1 - ‖z‖ ^ 2)⁻¹ ^ 2 := by
  sorry
theorem invLap_log_bergman (α : ℝ) {z : ℂ} (hz : z ∈ 𝔻) :
    invLap (fun w ↦ α * Real.log (1 / (1 - ‖w‖ ^ 2))) z = α := by
  sorry

end BOC
