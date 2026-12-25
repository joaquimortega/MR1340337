/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Plane.General
import BerndtssonOrtegaCerda.Uniform.Theorem5Unconditional

/-!
# M24 — Theorem 5 for subharmonic weights with bounded Laplacian

See `blueprint/M24_GeneralWeights.md`, §4.
-/

namespace BOC

/-- **Theorem 5** of the paper, for every subharmonic `φ` with bounded Laplacian: a uniformly
separated sequence satisfying the hypothesis of Theorem 2(a) is interpolating for `BF_φ`. -/
theorem theorem5_general (φ Λ : ℂ → ℝ) (hφ : BddLapWeight φ Λ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinMean Λ Γ) : IsBFInterpolating φ Γ := by
  obtain ⟨φ', K, hg, hK, hthin⟩ := exists_goodWeight_thin hφ hΓ ht
  exact isBFInterpolating_of_abs_sub_le hK (t5_of_isThin theoremF_holds φ' hg Γ hΓ hthin)

end BOC
