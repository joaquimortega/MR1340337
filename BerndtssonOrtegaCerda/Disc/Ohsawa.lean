import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Dbar.Duality
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Disc.Geometry

/-!
# M16 — Theorem E (Ohsawa's L²-estimate in the disc) and its proof from the Appendix

See `blueprint/M16_Ohsawa.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

theorem ohsawa_apriori {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ 𝔻) {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) (hδψ : ∀ z ∈ Ω, δ ≤ invLap ψ z)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    δ / 2 * ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2) ≤
      (1 + 2 / δ) * ∫ z, ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z) := by
  sorry

theorem ohsawa_on {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ 𝔻) {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) (hδψ : ∀ z ∈ Ω, δ ≤ invLap ψ z)
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hfin : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol Ω U g := by
  sorry

/-- **Theorem E** (Ohsawa), for `C²` weights. -/
theorem theoremE {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ 𝔻)
    (hδψ : ∀ z ∈ 𝔻, δ ≤ invLap ψ z) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict 𝔻))
    (hfin : ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in 𝔻, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol 𝔻 U g := by
  sorry

end BOC
