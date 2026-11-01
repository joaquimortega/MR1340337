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
  obtain ⟨hsol, hum, hfin, horth⟩ := h
  set E : ℂ → ℂ := fun z ↦ Complex.exp (-P z) with hEdef
  have hEd : DifferentiableOn ℂ E Ω := hP.neg.cexp
  have hEc : ContinuousOn E Ω := hEd.continuousOn
  have hEs : ContDiffOn ℝ (⊤ : ℕ∞) E Ω :=
    (hEd.contDiffOn (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hΩ).restrict_scalars ℝ
  -- the norm identity `|e^{-P}|² e^{-(ψ - 2 Re P)} = e^{-ψ}`
  have hnorm : ∀ z, ‖E z‖ ^ 2 * Real.exp (-(ψ z - 2 * (P z).re)) = Real.exp (-ψ z) := by
    intro z
    rw [hEdef, Complex.norm_exp, Complex.neg_re, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the weak equation
    refine ⟨hsol.1.mul_continuousOn hEc hΩ.isLocallyClosed,
      hsol.2.1.mul_continuousOn hEc hΩ.isLocallyClosed, fun α hα hc hs ↦ ?_⟩
    set β : ℂ → ℂ := fun z ↦ E z * α z with hβdef
    have hβs : tsupport β ⊆ tsupport α := tsupport_mul_subset_right
    have hβ : ContDiff ℝ (⊤ : ℕ∞) β :=
      contDiff_of_contDiffOn_of_tsupport_subset hΩ (hEs.mul hα.contDiffOn) (hβs.trans hs)
    have hβc : HasCompactSupport β := hc.mul_left
    have key := hsol.2.2 β hβ hβc (hβs.trans hs)
    have hdβ : ∀ z, dbar β z = E z * dbar α z := by
      intro z
      by_cases hz : z ∈ Ω
      · have h1 : DifferentiableAt ℂ E z := hEd.differentiableAt (hΩ.mem_nhds hz)
        have h2 : DifferentiableAt ℝ α z :=
          (hα.differentiable (by simp)) z
        rw [hβdef, dbar_mul (h1.restrictScalars ℝ) h2, dbar_eq_zero_of_differentiableAt h1]
        ring
      · have hzα : z ∉ tsupport α := fun h' ↦ hz (hs h')
        rw [dbar_eq_zero_of_notMem_tsupport hzα,
          dbar_eq_zero_of_notMem_tsupport (fun h' ↦ hzα (hβs h'))]
        ring
    calc ∫ z, u z * E z * dbar α z = ∫ z, u z * dbar β z := by
          congr 1; ext z; rw [hdβ]; ring
      _ = -∫ z, f z * β z := key
      _ = -∫ z, f z * E z * α z := by
          congr 2; ext z; simp only [hβdef]; ring
  · exact hum.mul (hEc.aestronglyMeasurable hΩ.measurableSet)
  · calc (∫⁻ z in Ω, ENNReal.ofReal (‖u z * E z‖ ^ 2 * Real.exp (-(ψ z - 2 * (P z).re))))
        = ∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z)) := by
          congr 1; ext z; rw [norm_mul, mul_pow, mul_assoc, hnorm]
      _ < ∞ := hfin
  · intro H hH hHfin
    set H' : ℂ → ℂ := fun z ↦ H z * Complex.exp (P z) with hH'def
    have hH'd : DifferentiableOn ℂ H' Ω := hH.mul hP.cexp
    have hH'fin : (∫⁻ z in Ω, ENNReal.ofReal (‖H' z‖ ^ 2 * Real.exp (-ψ z))) < ∞ := by
      calc (∫⁻ z in Ω, ENNReal.ofReal (‖H' z‖ ^ 2 * Real.exp (-ψ z)))
          = ∫⁻ z in Ω, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-(ψ z - 2 * (P z).re))) := by
            congr 1; ext z
            rw [hH'def, norm_mul, Complex.norm_exp, mul_pow, mul_assoc, ← Real.exp_nat_mul,
              ← Real.exp_add]
            congr 3; push_cast; ring
        _ < ∞ := hHfin
    have h0 := horth H' hH'd hH'fin
    rw [← h0]
    congr 1; ext z
    simp only [hH'def, map_mul, ← Complex.exp_conj, Complex.ofReal_exp]
    have : Complex.exp (-P z) * Complex.exp (((-(ψ z - 2 * (P z).re) : ℝ) : ℂ)) =
        Complex.exp (conj (P z)) * Complex.exp (((-ψ z : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp; ring
      · simp
    linear_combination (u z * conj (H z)) * this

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
