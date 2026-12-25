/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import OrtegaCerdaMultipliers.Potential.Fundamental

/-!
# M26 — weights with logarithmic poles are weights of Theorem E

A check of the definition `BOC.HasInvLapGE`: adding `log |z - a|²` to a weight, which adds the point
mass `π δ_a` to its Laplacian, stays in the class.  The weights `ψ = φ + v` to which the paper
applies Theorem E (p. 121) have such poles.  See `blueprint/M26_GeneralOhsawa.md`, §1.
-/

open MeasureTheory Metric Set

namespace BOC

/-- A weight of Theorem E plus `log |z - a|²` is a weight of Theorem E. -/
theorem HasInvLapGE.add_log_normSq {ψ : ℂ → ℝ} {δ : ℝ} (h : HasInvLapGE ψ δ) (a : ℂ) :
    HasInvLapGE (fun z ↦ ψ z + Real.log (‖z - a‖ ^ 2)) δ := by
  have hlog := OC.locallyIntegrable_log_normSq_sub a
  refine ⟨h.locallyIntegrableOn.add (hlog.locallyIntegrableOn 𝔻), fun χ hχ hc hs h0 ↦ ?_⟩
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hlc : Continuous (lap χ) := continuous_const.mul (OC.continuous_laplacian hχ2)
  have hl0 : ∀ z ∉ tsupport χ, lap χ z = 0 := fun z hz ↦ by
    rw [lap, OC.laplacian_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hint : ∀ f : ℂ → ℝ, LocallyIntegrableOn f 𝔻 → Integrable fun z ↦ f z * lap χ z :=
    fun f hf ↦ ((hf.integrableOn_compact_subset hs hc).mul_continuousOn hlc.continuousOn
      hc).integrable_of_forall_notMem_eq_zero fun z hz ↦ by rw [hl0 z hz, mul_zero]
  have hpole : ∫ z, Real.log (‖z - a‖ ^ 2) * lap χ z = Real.pi * χ a := by
    have := OC.integral_log_normSq_sub_mul_laplacian hχ2 hc a
    simp only [lap, mul_left_comm _ (1 / 4 : ℝ), integral_const_mul, this]
    ring
  simp only [add_mul]
  rw [integral_add (hint _ h.locallyIntegrableOn) (hint _ (hlog.locallyIntegrableOn 𝔻)), hpole]
  exact (h.le_integral χ hχ hc hs h0).trans
    (le_add_of_nonneg_right (mul_nonneg Real.pi_pos.le (h0 a)))

end BOC
