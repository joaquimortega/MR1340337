import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Plane.Interpolation
import BerndtssonOrtegaCerda.Disc.Theorem3

/-!
# M20 — Section 4: uniform norms (conditional on Theorems F and G)

See `blueprint/M20_Uniform.md`.  Stretch goal; not part of the comparator challenge.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Hypothesis-form of Theorem F ([Be3], uniform estimates for the canonical solution of `∂̄`),
as used in the proof of Theorem 5 (to be refined).

**PLACEHOLDER.**  This is currently defined as `True`, so it carries no information and
`theorem5_of_F` below is, as stated, an *unconditional* claim of Theorem 5.  It must be replaced
by the precise formulation (quantifying over the weights `ψ = φ + v` produced by the
construction of M13, with `lap ψ ≥ δ` off `Γ`, and asserting
`sup |u| e^{-ψ̃/2} ≤ C sup |f| e^{-ψ/2}` for the canonical solution) before §4 is attempted;
see `blueprint/M20_Uniform.md`. -/
def TheoremF_plane : Prop := True

theorem theorem5_of_F (hF : TheoremF_plane) (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ)
    (hΓ : IsSeparated Γ) (ht : IsThinAvg φ Γ) : IsBFInterpolating φ Γ := by
  sorry

end BOC
