import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Local
import BerndtssonOrtegaCerda.Plane.Averaged

/-!
# M19 (auxiliary) — tools for Theorem 4

See `blueprint/M19_Theorem4.md`.

* bounded perturbations of the weight in the disc;
* differentiation under the integral sign for jointly `C²` compactly supported kernels;
* the invariant convolution with a smooth radial kernel: regularity, commutation with `Δ̃`
  (via Green's identity), boundedness of `φ ∗ K − φ`, comparison with `ξ_r`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Bounded perturbations of the weight in the disc -/

theorem t4_bergmanNormSq_le {φ φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K)
    (f : ℂ → ℂ) : bergmanNormSq φ f ≤ ENNReal.ofReal (Real.exp K) * bergmanNormSq φ' f := by
  unfold bergmanNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
  have h1 := one_sub_normSq_pos hz
  have e : ∀ ψ : ℂ → ℝ, ‖f z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2) =
      (‖f z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * Real.exp (-ψ z) := fun ψ ↦ by ring
  rw [e φ, e φ']
  exact ofReal_mul_exp_le (by positivity) (hK z hz)

theorem t4_diskSeqNormSq_le {φ φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K)
    (Γ : Set ℂ) (c : ℂ → ℂ) :
    diskSeqNormSq φ Γ c ≤ ENNReal.ofReal (Real.exp K) * diskSeqNormSq φ' Γ c := by
  unfold diskSeqNormSq
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z ↦ ?_
  by_cases hz : (z : ℂ) ∈ 𝔻
  · have h1 := one_sub_normSq_pos hz
    have e : ∀ ψ : ℂ → ℝ, ‖c z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖(z : ℂ)‖ ^ 2) =
        (‖c z‖ ^ 2 * (1 - ‖(z : ℂ)‖ ^ 2)) * Real.exp (-ψ z) := fun ψ ↦ by ring
    rw [e φ, e φ']
    exact ofReal_mul_exp_le (by positivity) (hK z hz)
  · have h1 : 1 - ‖(z : ℂ)‖ ^ 2 ≤ 0 := by
      rw [mem_disc_iff_norm_lt_one, not_lt] at hz; nlinarith
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1)]
    exact zero_le

theorem t4_memBergman_of_abs_sub_le {φ φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K)
    {f : ℂ → ℂ} (hf : MemBergman φ' f) : MemBergman φ f :=
  ⟨hf.1, (t4_bergmanNormSq_le hK f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

end BOC
