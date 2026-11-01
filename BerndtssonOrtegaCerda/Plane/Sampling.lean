import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Geometry.Separated
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Potential.DensityTransfer
import BerndtssonOrtegaCerda.Plane.SamplingAux

/-!
# M12 — Theorem 1(b): dense ⇒ sampling in `F²_φ(ℂ)`

See `blueprint/M12_SamplingPlane.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Step A. -/
theorem integral_normSq_exp_mul_lap_nonneg {h : ℂ → ℂ} {ψ : ℂ → ℝ} (hh : Differentiable ℂ h)
    (hψ : ContDiff ℝ 2 ψ) {L : ℝ} (hL : ∀ z, |lap ψ z| ≤ L)
    (hfin : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-ψ z)) < ∞) :
    0 ≤ ∫ z, ‖h z‖ ^ 2 * Real.exp (-ψ z) * lap ψ z :=
  integral_normSq_exp_mul_lap_nonneg_aux hh hψ hL hfin

/-- The sampling weight. -/
def samplingWeight (φ : ℂ → ℝ) (Γ : Set ℂ) (a b t ε : ℝ) (z : ℂ) : ℝ :=
  φ z + t * ∑' w : Γ, (sFun a b (‖z - w‖ ^ 2) - sFun (ε ^ 2 / 4) (ε ^ 2) (‖z - w‖ ^ 2))

theorem samplingWeight_spec {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) (hΓ : IsSeparated Γ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ε₁ > 0, ∃ C₁ : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₁,
      ContDiff ℝ 2 (samplingWeight φ Γ a b t ε) ∧
      (∀ z, samplingWeight φ Γ a b t ε z ≤ φ z) ∧
      (∃ Cε : ℝ, ∀ z, φ z - Cε ≤ samplingWeight φ Γ a b t ε z) ∧
      (∀ w ∈ Γ, ∀ z ∈ Metric.ball w ε,
        |samplingWeight φ Γ a b t ε z - φ z - t * Real.log (ε ^ 2)| ≤ C₁) ∧
      (∀ z, lap (samplingWeight φ Γ a b t ε) z =
        lap φ z + Real.pi * t * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z
          - Real.pi * t * kernelSum a b Γ z) := by
  sorry

/-- Step C. -/
theorem local_sampling_estimate {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM : ∀ z, |lap φ z| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℂ, Differentiable ℂ h → ∀ w : ℂ, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∫⁻ z in Metric.ball w ε, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) ≤
        ENNReal.ofReal (C * ε ^ 2 * (‖h w‖ ^ 2 * Real.exp (-φ w))) +
        ENNReal.ofReal (C * ε ^ 4) *
          ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
  sorry

/-- Step E. -/
theorem upper_sampling {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) (hΓ : IsSeparated Γ) :
    ∃ B : ℝ≥0, ∀ h : ℂ → ℂ, MemFock φ h → seqNormSq φ Γ h ≤ (B : ℝ≥0∞) * fockNormSq φ h := by
  sorry

/-- **Theorem 1(b).** -/
theorem theorem1b (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseFor φ Γ) : IsSampling φ Γ := by
  sorry

end BOC
