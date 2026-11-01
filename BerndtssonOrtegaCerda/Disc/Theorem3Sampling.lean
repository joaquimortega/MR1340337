import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Local
import BerndtssonOrtegaCerda.Disc.Theorem3SamplingAux

/-!
# M18(b) — Theorem 3(b): dense ⇒ sampling in `F²_φ(𝔻)`

See `blueprint/M18_Theorem3.md`, part (b).
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- **Theorem 3(b).** -/
theorem theorem3b (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (hd : IsDiskDense φ Γ) : IsDiskSampling φ Γ := by
  sorry

end BOC
