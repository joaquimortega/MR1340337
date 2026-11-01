import BerndtssonOrtegaCerda.Defs

/-!
# Statement-level definitions for Section 4 (uniform norms)

This file imports only `BerndtssonOrtegaCerda.Defs` and contains the definitions needed to *state*
Theorems 5 and 6. In particular it contains faithful `Prop`-valued formulations of the external
Theorems F (from [Be3]) and G (from [Be2]), which the paper quotes on pp. 125–126 and uses as
black boxes. Theorems 5 and 6 are formalized *conditionally* on them (literature dependencies).

Both formulations restrict the quoted theorems to weights with finitely many logarithmic poles,
`ψ = ψ₀ + ∑_{s ∈ S} log |z - s|²` (resp. `log |φ_s(z)|²` in the disc), with `ψ₀` of class `C²`.
These weights are (pluri)subharmonic, with `Δψ = Δψ₀ + π ∑ δ_s`. Restricting the class of weights
(in G: `Δψ₀ > 0`, which also makes `η > 0`), restricting the data to smooth compactly supported `f`,
and requiring the bounds pointwise everywhere only *weakens* the hypotheses, so each `Prop` below is implied by
the theorem as quoted in the paper (see `blueprint/M20_Uniform.md`). Lean's junk value
`Real.log 0 = 0` at the poles only enlarges `supBall`/`supPseudo`, which again weakens the
conclusion.

This file is copied verbatim into `Challenge.lean` (after `Defs.lean`).
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BOC

/-- `u` is the canonical (`L²(Ω, e^{-ψ})`-minimal) solution of `∂̄u = f` on `Ω`:
* it solves the equation weakly on `Ω`;
* it lies in `L²(Ω, e^{-ψ})`;
* it is orthogonal there to every function holomorphic on `Ω` that lies in `L²(Ω, e^{-ψ})`.

Since the solutions in `L²` form `u + (holomorphic L² functions)`, this characterises the solution of
minimal norm. -/
def IsCanonicalSol (Ω : Set ℂ) (ψ : ℂ → ℝ) (u f : ℂ → ℂ) : Prop :=
  IsWeakDbarSol Ω u f ∧ AEStronglyMeasurable u (volume.restrict Ω) ∧
    (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z))) < ∞ ∧
    ∀ H : ℂ → ℂ, DifferentiableOn ℂ H Ω →
      (∫⁻ z in Ω, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-ψ z))) < ∞ →
      ∫ z in Ω, u z * conj (H z) * ((Real.exp (-ψ z) : ℝ) : ℂ) = 0

/-- `ψ̃(z) = sup_{|ζ - z| < R} ψ(ζ)` (paper, p. 124). -/
def supBall (ψ : ℂ → ℝ) (R : ℝ) (z : ℂ) : ℝ :=
  ⨆ ζ : Metric.ball z R, ψ ζ

/-- `ψ̃(z) = sup_{ρ(z,ζ) < 1/2} ψ(ζ)` over the pseudo-hyperbolic disc (paper, Theorem G). -/
def supPseudo (ψ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ⨆ ζ : {ζ : ℂ // ζ ∈ 𝔻 ∧ pseudoHyp z ζ < 1 / 2}, ψ ζ

/-- A weight with finitely many logarithmic poles in the plane: `ψ₀ + ∑_{s ∈ S} log |z - s|²`. -/
def logPoleWeight (ψ₀ : ℂ → ℝ) (S : Finset ℂ) (z : ℂ) : ℝ :=
  ψ₀ z + ∑ s ∈ S, Real.log (‖z - s‖ ^ 2)

/-- A weight with finitely many logarithmic poles in the disc: `ψ₀ + ∑_{s ∈ S} log |φ_s(z)|²`. -/
def logPoleWeightDisc (ψ₀ : ℂ → ℝ) (S : Finset ℂ) (z : ℂ) : ℝ :=
  ψ₀ z + ∑ s ∈ S, Real.log (‖mobius s z‖ ^ 2)

/-- **Theorem F** ([Be3]; paper, p. 125), in dimension one, for weights with finitely many
logarithmic poles. Let `ψ = ψ₀ + ∑ log|z - s|²` with `ψ₀ ∈ C²` and `Δψ₀ ≥ δ`, so that `ψ` is
subharmonic with `Δψ ≥ δ`. Let `f` be smooth with compact support, and `u` the canonical solution of
`∂̄u = f` in `L²(ℂ, e^{-ψ})`. Then `sup |u| e^{-ψ̃/2} ≤ C sup |f| e^{-ψ/2}`, with
`ψ̃(z) = sup_{|ζ - z| < 1} ψ(ζ)` and `C` depending only on `δ`. (The paper's `ψ̃` uses the radius
`ε₀/2 ≤ 1/2`; a larger radius gives a larger `ψ̃`, hence a weaker conclusion, so this version is
implied by the paper's.) -/
def TheoremF : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (ψ₀ : ℂ → ℝ) (S : Finset ℂ), ContDiff ℝ 2 ψ₀ →
    (∀ z, δ ≤ lap ψ₀ z) → ∀ (f u : ℂ → ℂ) (B : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∀ z, ‖f z‖ * Real.exp (-logPoleWeight ψ₀ S z / 2) ≤ B) →
      IsCanonicalSol Set.univ (logPoleWeight ψ₀ S) u f →
      ∀ᵐ z, ‖u z‖ * Real.exp (-supBall (logPoleWeight ψ₀ S) 1 z / 2) ≤ C * B

/-- **Theorem G** ([Be2]; paper, p. 126), for weights with finitely many logarithmic poles in the
disc. Let `ψ = ψ₀ + ∑ log|φ_s(z)|²` with `ψ₀ ∈ C²(𝔻)` strictly subharmonic, and
`η = min((1 - |z|) Δψ, 1/(1 - |z|))` (so `η > 0` on `𝔻`). Let `f` be smooth with compact support in
`𝔻`, and `u` the canonical solution of `∂̄u = f` in `L²(𝔻, e^{-ψ})`. Then `sup |u| e^{-ψ̃/2} ≤ C sup (|f|/η) e^{-ψ/2}`, with
`ψ̃(z) = sup_{ρ(z,ζ) < 1/2} ψ(ζ)`. -/
def TheoremG : Prop :=
  ∃ C : ℝ, ∀ (ψ₀ : ℂ → ℝ) (S : Finset ℂ), (↑S : Set ℂ) ⊆ 𝔻 → ContDiffOn ℝ 2 ψ₀ 𝔻 →
    (∀ z ∈ 𝔻, 0 < lap ψ₀ z) → ∀ (f u : ℂ → ℂ) (B : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → tsupport f ⊆ 𝔻 →
      (∀ z ∈ 𝔻, ‖f z‖ * Real.exp (-logPoleWeightDisc ψ₀ S z / 2) ≤
        B * min ((1 - ‖z‖) * lap ψ₀ z) (1 / (1 - ‖z‖))) →
      IsCanonicalSol 𝔻 (logPoleWeightDisc ψ₀ S) u f →
      ∀ᵐ z ∂(volume.restrict 𝔻),
        ‖u z‖ * Real.exp (-supPseudo (logPoleWeightDisc ψ₀ S) z / 2) ≤ C * B

end BOC
