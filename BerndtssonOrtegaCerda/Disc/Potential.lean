import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Disc.Geometry

/-!
# M17 — Invariant kernels, potentials and density transfer in the disc

See `blueprint/M17_DiscPotential.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## The smooth disc kernel -/

/-- Smooth bump in `t = |w|²`: `0` outside `(t₁, t₄)`, `1` on `[t₂, t₃]`, values in `[0,1]`. -/
def bumpT (t₁ t₂ t₃ t₄ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - t₁) / (t₂ - t₁)) *
    (1 - Real.smoothTransition ((t - t₃) / (t₄ - t₃)))
/-- `c̃ = ∫_𝔻 log(1/|w|²) θ(|w|²) dλ(w) = ∫₀¹ log(1/t) θ(t)/(1−t)² dt`. -/
def discConst (t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.log (1 / t) * bumpT t₁ t₂ t₃ t₄ t / (1 - t) ^ 2
/-- The λ-density of the smooth kernel: `K̃(w) = log(1/|w|²) θ(|w|²)/c̃`. -/
def discKernel (t₁ t₂ t₃ t₄ : ℝ) (w : ℂ) : ℝ :=
  Real.log (1 / ‖w‖ ^ 2) * bumpT t₁ t₂ t₃ t₄ (‖w‖ ^ 2) / discConst t₁ t₂ t₃ t₄
/-- The corresponding Euclidean profile `p(t) = K̃/(1−t)²`; an `IsProfile` with `b = t₄`. -/
def discProfile (t₁ t₂ t₃ t₄ : ℝ) (t : ℝ) : ℝ :=
  Real.log (1 / t) * bumpT t₁ t₂ t₃ t₄ t / (discConst t₁ t₂ t₃ t₄ * (1 - t) ^ 2)

/-! ## Statements -/

theorem isProfile_discProfile {t₁ t₂ t₃ t₄ : ℝ} (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃)
    (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1) : IsProfile (discProfile t₁ t₂ t₃ t₄) t₄ := by
  sorry
theorem invLap_sFn_comp_mobius {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {a z : ℂ} (ha : a ∈ 𝔻)
    (hz : z ∈ 𝔻) :
    invLap (fun ζ ↦ sFn p b (‖mobius a ζ‖ ^ 2)) z =
      -(1 - ‖mobius a z‖ ^ 2) ^ 2 * p (‖mobius a z‖ ^ 2) := by
  sorry
/-- `ν ∗ K̃` for the smooth kernel. -/
def discKernelSum (t₁ t₂ t₃ t₄ : ℝ) (Γ : Set ℂ) (z : ℂ) : ℝ :=
  ∑' w : Γ, discKernel t₁ t₂ t₃ t₄ (mobius z w)
theorem disc_thin_kernel {φ : ℂ → ℝ} {Γ : Set ℂ} {M : ℝ} (hΓ : IsDiskSeparated Γ)
    (hM : ∀ z ∈ 𝔻, invLap φ z ≤ M) (h : IsDiskThin φ Γ) :
    ∃ t₁ t₂ t₃ t₄ δ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧ t₄ < 1 ∧ 0 < δ ∧
      ∀ z ∈ 𝔻, discKernelSum t₁ t₂ t₃ t₄ Γ z ≤ invLap φ z - δ := by
  sorry
theorem disc_dense_kernel {φ : ℂ → ℝ} {Γ : Set ℂ} {M : ℝ} (hΓ : IsDiskSeparated Γ)
    (hM : ∀ z ∈ 𝔻, invLap φ z ≤ M) (h0 : ∀ z ∈ 𝔻, 0 ≤ invLap φ z) (h : IsDiskDense φ Γ) :
    ∃ t₁ t₂ t₃ t₄ δ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧ t₄ < 1 ∧ 0 < δ ∧
      ∀ z ∈ 𝔻, invLap φ z + δ ≤ discKernelSum t₁ t₂ t₃ t₄ Γ z := by
  sorry

end BOC
