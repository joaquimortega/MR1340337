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

/-! ### Auxiliary integrability facts -/

/-- A function locally integrable on `Ω`, times a continuous compactly supported function whose
support lies in `Ω`, is integrable. -/
lemma integrable_mul_of_locallyIntegrableOn {Ω : Set ℂ} {u φ : ℂ → ℂ}
    (hu : LocallyIntegrableOn u Ω) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) : Integrable (fun z ↦ u z * φ z) := by
  have hK : IsCompact (tsupport φ) := hc.isCompact
  have h1 : IntegrableOn u (tsupport φ) := hu.integrableOn_compact_subset hs hK
  have h2 : IntegrableOn (fun z ↦ u z * φ z) (tsupport φ) := h1.mul_continuousOn hφ.continuousOn hK
  exact h2.integrable_of_forall_notMem_eq_zero
    (fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz])

/-- The `∂̄` of a smooth test function on `Ω`, multiplied by `u ∈ L¹_loc(Ω)`, is integrable. -/
lemma integrable_mul_dbar_of_locallyIntegrableOn {Ω : Set ℂ} {u α : ℂ → ℂ}
    (hu : LocallyIntegrableOn u Ω) (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ Ω) : Integrable (fun z ↦ u z * dbar α z) :=
  integrable_mul_of_locallyIntegrableOn hu (continuous_dbar hα) (hasCompactSupport_dbar hc)
    ((tsupport_dbar_subset α).trans hs)

lemma contDiff_one_of_top {α : ℂ → ℂ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) : ContDiff ℝ 1 α :=
  hα.of_le (by exact_mod_cast le_top)

theorem weyl_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h : ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ᵐ z ∂(volume.restrict Ω), u z = H z := by
  sorry

theorem IsWeakDbarSol.exists_holomorphic {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (h : IsWeakDbarSol Ω u 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ᵐ z ∂(volume.restrict Ω), u z = H z :=
  weyl_dbar hΩ h.1 (fun α hα hc hs ↦ by rw [h.2.2 α hα hc hs]; simp)

theorem IsWeakDbarSol.sub {Ω : Set ℂ} {u₁ u₂ g₁ g₂ : ℂ → ℂ} (h₁ : IsWeakDbarSol Ω u₁ g₁)
    (h₂ : IsWeakDbarSol Ω u₂ g₂) : IsWeakDbarSol Ω (u₁ - u₂) (g₁ - g₂) := by
  obtain ⟨hu1, hg1, h1⟩ := h₁
  obtain ⟨hu2, hg2, h2⟩ := h₂
  refine ⟨hu1.sub hu2, hg1.sub hg2, fun α hα hc hs ↦ ?_⟩
  have hα1 := contDiff_one_of_top hα
  have i1 := integrable_mul_dbar_of_locallyIntegrableOn hu1 hα1 hc hs
  have i2 := integrable_mul_dbar_of_locallyIntegrableOn hu2 hα1 hc hs
  have j1 := integrable_mul_of_locallyIntegrableOn hg1 hα1.continuous hc hs
  have j2 := integrable_mul_of_locallyIntegrableOn hg2 hα1.continuous hc hs
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub i1 i2, integral_sub j1 j2, h1 α hα hc hs, h2 α hα hc hs]
  ring

theorem IsWeakDbarSol.mono {Ω Ω' : Set ℂ} {u g : ℂ → ℂ} (h : IsWeakDbarSol Ω u g)
    (hΩ : Ω' ⊆ Ω) : IsWeakDbarSol Ω' u g :=
  ⟨h.1.mono_set hΩ, h.2.1.mono_set hΩ, fun α hα hc hs ↦ h.2.2 α hα hc (hs.trans hΩ)⟩

/-- Change the right-hand side on `Ω` (it only matters there). -/
theorem IsWeakDbarSol.congr {Ω : Set ℂ} (hΩ : IsOpen Ω) {u g g' : ℂ → ℂ}
    (h : IsWeakDbarSol Ω u g) (hg : Set.EqOn g g' Ω) : IsWeakDbarSol Ω u g' := by
  refine ⟨h.1, h.2.1.congr (ae_restrict_of_forall_mem hΩ.measurableSet hg),
    fun α hα hc hs ↦ ?_⟩
  rw [h.2.2 α hα hc hs]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ Ω
  · simp only [hg hz]
  · have : α z = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hs h))
    simp [this]

theorem differentiableOn_of_isWeakDbarSol_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hc : ContinuousOn u Ω) (h : IsWeakDbarSol Ω u 0) : DifferentiableOn ℂ u Ω := by
  obtain ⟨H, hH, hae⟩ := h.exists_holomorphic hΩ
  have heq := Measure.eqOn_open_of_ae_eq hae hΩ hc hH.continuousOn
  exact hH.congr (fun z hz ↦ heq hz)

theorem removable_of_lintegral_div_normSq {u : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : DifferentiableOn ℂ u (Metric.ball a R \ {a}))
    (hL2 : ∫⁻ z in Metric.ball a R, ENNReal.ofReal (‖u z‖ ^ 2 / ‖z - a‖ ^ 2) < ∞) :
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U (Metric.ball a R) ∧ U a = 0 ∧
      ∀ z ∈ Metric.ball a R \ {a}, U z = u z := by
  sorry

end BOC
