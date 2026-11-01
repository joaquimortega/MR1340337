import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Geometry.Separated
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Potential.DensityTransfer

/-!
# M13 — Theorem 1(a): thin ⇒ interpolating in `F²_φ(ℂ)`

See `blueprint/M13_InterpolationPlane.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- The interpolation weight `ψ = φ + ∑_{w ∈ Γ} w_ρ(z − w)`. -/
def interpWeight (φ : ℂ → ℝ) (Γ : Set ℂ) (a b : ℝ) (z : ℂ) : ℝ :=
  φ z + ∑' w : Γ, wFun a b (z - w)

theorem interpWeight_spec {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) (hΓ : IsSeparated Γ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) :
    ContDiffOn ℝ 2 (interpWeight φ Γ a b) Γᶜ ∧
    (∀ z ∉ Γ, lap (interpWeight φ Γ a b) z = lap φ z - Real.pi * kernelSum a b Γ z) ∧
    (∀ z ∉ Γ, interpWeight φ Γ a b z ≤ φ z) ∧
    (∃ C₁ : ℝ, ∀ w ∈ Γ, ∀ z ∈ Metric.ball w ε₀, z ≠ w →
      |interpWeight φ Γ a b z - φ z - Real.log (‖z - w‖ ^ 2)| ≤ C₁) ∧
    (∃ C₂ : ℝ, ∀ z, (∀ w ∈ Γ, ε₀ / 2 ≤ ‖z - w‖) → φ z - C₂ ≤ interpWeight φ Γ a b z) := by
  sorry

/-- Steps 1–2: a smooth interpolant with controlled `∂̄`. -/
theorem exists_smooth_interpolant {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1 / 2)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) :
    ∃ C : ℝ, ∀ c : ℂ → ℂ, ∃ f : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ w ∈ Γ, f w = c w) ∧
      (∀ w ∈ Γ, DifferentiableOn ℂ f (Metric.ball w (ε₀ / 2))) ∧
      (∀ z, dbar f z ≠ 0 → ∃ w ∈ Γ, ε₀ / 2 ≤ ‖z - w‖ ∧ ‖z - w‖ < ε₀) ∧
      fockNormSq φ f ≤ ENNReal.ofReal C * seqNormSq φ Γ c ∧
      ∫⁻ z, ENNReal.ofReal (‖dbar f z‖ ^ 2 * Real.exp (-φ z)) ≤
        ENNReal.ofReal C * seqNormSq φ Γ c := by
  sorry

/-- **Theorem 1(a).** -/
theorem theorem1a (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThin φ Γ) : IsInterpolating φ Γ := by
  sorry

end BOC
