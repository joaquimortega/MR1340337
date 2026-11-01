import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Disc.Geometry

/-!
# M18 (shared part) — local tools in the disc, transported by Möbius maps

See `blueprint/M18_Theorem3.md`, "Preliminaries common to (a) and (b)".
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Local holomorphic approximation of the weight on pseudo-hyperbolic discs (M07 transported by
`mobius w`): the constant depends only on `M` and `s`, not on the centre `w`. -/
theorem disc_local_holo_approx {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    (hM : ∀ z ∈ 𝔻, |invLap φ z| ≤ M) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, ∀ w ∈ 𝔻, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z ∈ 𝔻 | pseudoHyp w z < s} ∧ G w = 0 ∧
      ∀ z ∈ 𝔻, pseudoHyp w z < s → |φ z - φ w - 2 * (G z).re| ≤ C := by
  sorry

/-- Local weighted Bergman inequality in the disc:
`|h(w)|² e^{-φ(w)} (1 - |w|²) ≲ ∫_{ρ(w,z) < s} |h|² e^{-φ} / (1 - |z|²)`. -/
theorem disc_local_bergman {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    (hM : ∀ z ∈ 𝔻, |invLap φ z| ≤ M) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 → ∀ w ∈ 𝔻,
      ENNReal.ofReal (‖h w‖ ^ 2 * Real.exp (-φ w) * (1 - ‖w‖ ^ 2)) ≤
        ENNReal.ofReal C * ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < s},
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2)) := by
  sorry

end BOC
