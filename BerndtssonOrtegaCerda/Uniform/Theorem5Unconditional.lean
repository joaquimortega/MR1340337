import BerndtssonOrtegaCerda.Uniform.Theorem5
import BerndtssonOrtegaCerda.Uniform.TheoremFProof

/-!
# Theorem 5, unconditionally

Combining `BOC.theorem5` (Theorem 5 assuming `TheoremF`) with `BOC.theoremF_holds`.
-/

namespace BOC

/-- **Theorem 5** (unconditional): a uniformly separated sequence satisfying the hypothesis of
Theorem 2(a) is interpolating for `BF_φ`. -/
theorem theorem5_uncond (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinAvg φ Γ) : IsBFInterpolating φ Γ :=
  theorem5 theoremF_holds φ hφ Γ hΓ ht

end BOC
