import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Uniform.Theorem6Aux
import BerndtssonOrtegaCerda.Disc.Theorem3Interp
import BerndtssonOrtegaCerda.Disc.Theorem4

/-!
# M20(b) — Theorem 6: interpolation for `BF_φ(𝔻)`, conditional on Theorem G

See `blueprint/M20_Uniform.md`, §4.  Uses the corrected definition `IsDiskBFInterpolating`
(NOTEBOOK N-20).
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Bounded perturbations of the weight on `𝔻` preserve interpolation for `BF_φ(𝔻)`. -/
theorem isDiskBFInterpolating_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ} (hΓ : Γ ⊆ 𝔻)
    (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K) (h : IsDiskBFInterpolating φ' Γ) :
    IsDiskBFInterpolating φ Γ := by
  sorry

/-- **Theorem 6** (conditional on Theorem G of [Be2]): a separated sequence in the disc satisfying
the hypothesis of Theorem 4(a) is interpolating for `BF_φ(𝔻)`. -/
theorem theorem6 (hG : TheoremG) (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ)
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThinAvg φ Γ) : IsDiskBFInterpolating φ Γ := by
  sorry

end BOC
