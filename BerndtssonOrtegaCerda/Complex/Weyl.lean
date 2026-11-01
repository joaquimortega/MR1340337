import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.Pompeiu

/-!
# M06 — Weyl's lemma for `∂̄` and an L² removable-singularity theorem

See `blueprint/M06_Weyl.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

theorem weyl_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h : ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ᵐ z ∂(volume.restrict Ω), u z = H z := by
  sorry

theorem IsWeakDbarSol.exists_holomorphic {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (h : IsWeakDbarSol Ω u 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ᵐ z ∂(volume.restrict Ω), u z = H z := by
  sorry

theorem IsWeakDbarSol.sub {Ω : Set ℂ} {u₁ u₂ g₁ g₂ : ℂ → ℂ} (h₁ : IsWeakDbarSol Ω u₁ g₁)
    (h₂ : IsWeakDbarSol Ω u₂ g₂) : IsWeakDbarSol Ω (u₁ - u₂) (g₁ - g₂) := by
  sorry

theorem IsWeakDbarSol.mono {Ω Ω' : Set ℂ} {u g : ℂ → ℂ} (h : IsWeakDbarSol Ω u g)
    (hΩ : Ω' ⊆ Ω) : IsWeakDbarSol Ω' u g := by
  sorry

/-- Change the right-hand side on `Ω` (it only matters there). -/
theorem IsWeakDbarSol.congr {Ω : Set ℂ} (hΩ : IsOpen Ω) {u g g' : ℂ → ℂ}
    (h : IsWeakDbarSol Ω u g) (hg : Set.EqOn g g' Ω) : IsWeakDbarSol Ω u g' := by
  sorry

theorem differentiableOn_of_isWeakDbarSol_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hc : ContinuousOn u Ω) (h : IsWeakDbarSol Ω u 0) : DifferentiableOn ℂ u Ω := by
  sorry

theorem removable_of_lintegral_div_normSq {u : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : DifferentiableOn ℂ u (Metric.ball a R \ {a}))
    (hL2 : ∫⁻ z in Metric.ball a R, ENNReal.ofReal (‖u z‖ ^ 2 / ‖z - a‖ ^ 2) < ∞) :
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U (Metric.ball a R) ∧ U a = 0 ∧
      ∀ z ∈ Metric.ball a R \ {a}, U z = u z := by
  sorry

end BOC
