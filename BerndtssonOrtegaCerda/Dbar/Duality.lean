import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger

/-!
# M08 — Hilbert-space duality: from an a-priori inequality to a weak solution

See `blueprint/M08_Duality.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

theorem exists_inner_eq_of_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {D : Type*} [AddCommGroup D] [Module ℂ D] (A : D →ₗ[ℂ] H) (ℓ : D →ₗ[ℂ] ℂ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ d, ‖ℓ d‖ ≤ C * ‖A d‖) :
    ∃ u : H, ‖u‖ ≤ C ∧ ∀ d, ℓ d = inner ℂ u (A d) := by
  sorry

/-- Test functions on `Ω` as a `ℂ`-submodule of `ℂ → ℂ`. -/
def testFunctions (Ω : Set ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {α | ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ω}
  add_mem' := by
    rintro f g ⟨hf, hfc, hfs⟩ ⟨hg, hgc, hgs⟩
    refine ⟨hf.add hg, hfc.add hgc, ?_⟩
    exact (closure_mono (Function.support_add f g)).trans
      (by rw [closure_union]; exact Set.union_subset hfs hgs)
  zero_mem' := by
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    simp [tsupport]
  smul_mem' := by
    rintro c f ⟨hf, hfc, hfs⟩
    exact ⟨hf.const_smul c, hfc.mono (Function.support_const_smul_subset c f),
      (closure_mono (Function.support_const_smul_subset c f)).trans hfs⟩

theorem weighted_dbar_duality {Ω : Set ℂ} (hΩ : IsOpen Ω) {w K : ℂ → ℝ}
    (hw : ContinuousOn w Ω) (hw0 : ∀ z ∈ Ω, 0 < w z)
    (hK : ContinuousOn K Ω) (hK0 : ∀ z ∈ Ω, 0 < K z)
    (hAP : ∀ γ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) γ → HasCompactSupport γ → tsupport γ ⊆ Ω →
      ∫⁻ z in Ω, ENNReal.ofReal (‖γ z‖ ^ 2 / K z) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 / w z))
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hgK : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * K z) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * w z) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * K z) ∧
      IsWeakDbarSol Ω U g := by
  sorry

end BOC
