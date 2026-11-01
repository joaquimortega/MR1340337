import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Dbar.Duality

/-!
# M09 — Hörmander's L²-estimate for `∂̄` on open subsets of `ℂ`

See `blueprint/M09_Hormander.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

theorem apriori_identity {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    ∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) =
      ∫ z, lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) +
        ∫ z, ‖dz γ z + γ z * dz (cplx ψ) z‖ ^ 2 * Real.exp (ψ z) := by
  sorry

theorem apriori_estimate {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    ∫ z, lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) ≤ ∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) := by
  sorry

theorem hormander {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ Λ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hΛ : ContinuousOn Λ Ω) (hΛ0 : ∀ z ∈ Ω, 0 < Λ z) (hΛψ : ∀ z ∈ Ω, Λ z ≤ lap ψ z)
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) ∧
      IsWeakDbarSol Ω U g := by
  sorry

end BOC
