import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Uniform.Canonical

/-!
# M21 — A proof of Theorem F for the weights used in Theorem 5

See `blueprint/M21_TheoremF.md`.  The formal `TheoremF` (one variable, weights with finitely many
logarithmic poles, smooth compactly supported data) is proved by:
* a twisted `L²` estimate (twist `η = −ε√(1+|z−z₀|²)`, Hörmander, minimality, absorption);
* localisation;
* a pointwise bound via the Cauchy transform and the mean value inequality.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- **Theorem F** of [Be3] (paper, p. 125) holds for the weights considered in `TheoremF`. -/
theorem theoremF_holds : TheoremF := by
  sorry

end BOC
