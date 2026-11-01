import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Dbar.Duality

/-!
# M20 (infrastructure) — canonical solutions, removability, twisting, normal families

See `blueprint/M20_Uniform.md`, §2.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- **Existence of the canonical solution.** Any solution in `L²(Ω, e^{-ψ})` can be projected onto
the orthogonal complement of the holomorphic `L²` functions; the result is the canonical solution,
with smaller norm.  (`e^{-ψ}` bounded below on compact subsets of `Ω` makes `L²(Ω, e^{-ψ}) ⊆ L²_loc`,
so that the holomorphic subspace is closed.) -/
theorem exists_canonicalSol {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : Measurable ψ)
    (hloc : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ z ∈ K, c ≤ Real.exp (-ψ z))
    {U f : ℂ → ℂ} (hU : IsWeakDbarSol Ω U f) (hUm : AEStronglyMeasurable U (volume.restrict Ω))
    (hfin : (∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z))) < ∞) :
    ∃ u : ℂ → ℂ, IsCanonicalSol Ω ψ u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z))) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) := by
  sorry

/-- **Removability of finitely many points for the weak `∂̄`-equation** when the right-hand side
vanishes near them and the solution is `L²` against `|z - s|^{-2}` there. -/
theorem IsWeakDbarSol.of_diff_finset {Ω : Set ℂ} (hΩ : IsOpen Ω) {S : Finset ℂ} {U f : ℂ → ℂ}
    (h : IsWeakDbarSol (Ω \ ↑S) U f) (hU : LocallyIntegrableOn U Ω)
    (hf : LocallyIntegrableOn f Ω)
    (hS : ∀ s ∈ S, s ∈ Ω → ∃ r > 0, (∀ z ∈ Metric.ball s r, f z = 0) ∧
      (∫⁻ z in Metric.ball s r, ENNReal.ofReal (‖U z‖ ^ 2 / ‖z - s‖ ^ 2)) < ∞) :
    IsWeakDbarSol Ω U f := by
  sorry

/-- **Twisting by `e^{-P}`** (paper, p. 125: "`v = u e^{-H/2}` is the canonical solution …"): if `u`
is the canonical solution of `∂̄u = f` for the weight `ψ` and `P` is holomorphic on `Ω`, then
`u e^{-P}` is the canonical solution of `∂̄v = f e^{-P}` for the weight `ψ - 2 Re P`. -/
theorem IsCanonicalSol.twist {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} {u f P : ℂ → ℂ}
    (h : IsCanonicalSol Ω ψ u f) (hP : DifferentiableOn ℂ P Ω) :
    IsCanonicalSol Ω (fun z ↦ ψ z - 2 * (P z).re) (fun z ↦ u z * Complex.exp (-P z))
      (fun z ↦ f z * Complex.exp (-P z)) := by
  sorry

/-- **Normal families** (Montel): a family of holomorphic functions on `U` bounded by a continuous
function has, along any non-trivial filter, a holomorphic cluster point (pointwise), with the same
bound. -/
theorem exists_holomorphic_clusterPt {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ}
    (hU : IsOpen U) {F : ι → ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) U) {M : ℂ → ℝ}
    (hM : ContinuousOn M U) (hFM : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M z) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ (∀ z ∈ U, ‖H z‖ ≤ M z) ∧
      ∀ z ∈ U, ∀ ε > 0, ∃ᶠ i in l, ‖F i z - H z‖ < ε := by
  sorry

end BOC
