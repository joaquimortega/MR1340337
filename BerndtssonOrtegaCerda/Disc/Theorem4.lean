import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Theorem3

/-!
# M19 — Theorem 4: averaged conditions in the disc

See `blueprint/M19_Theorem4.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Invariant convolution with a (smooth) radial kernel. -/
def invConv (f : ℂ → ℝ) (K : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ ζ in 𝔻, K (mobius z ζ) * f ζ * invDensity ζ
theorem isDiskSampling_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K) (h : IsDiskSampling φ' Γ) : IsDiskSampling φ Γ := by
  sorry
theorem isDiskInterpolating_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K) (h : IsDiskInterpolating φ' Γ) :
    IsDiskInterpolating φ Γ := by
  sorry
/-- **Theorem 4(a).** -/
theorem theorem4a (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (ht : IsDiskThinAvg φ Γ) : IsDiskInterpolating φ Γ := by
  sorry
/-- **Theorem 4(b).** -/
theorem theorem4b (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (hd : IsDiskDenseAvg φ Γ) : IsDiskSampling φ Γ := by
  sorry

end BOC
