/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

Berndtsson, B. and Ortega-Cerdà, J., *On interpolation and sampling in Hilbert spaces of analytic
functions*, J. reine angew. Math. **464** (1995), 109–128.

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems.  It is copied verbatim into `Challenge.lean` (the self-contained file checked by
`comparator`), so it must stay free of project imports.

Conventions (see `blueprint/M00_Defs.md`):

* `lap φ` is the paper's Laplacian `Δ = ∂²/∂z∂z̄`, which is `1/4` of the standard Laplacian.
* All weighted norms and sampling sums are `ℝ≥0∞`-valued (`∫⁻`, `∑'`), so that non-integrable or
  non-summable quantities are `∞` and never silently become `0`.
* A "sequence" `Γ` is a subset of `ℂ` (resp. of the unit disc).  The theorems assume `Γ` is
  uniformly separated, so no information is lost by forgetting the enumeration.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace BOC

/-! ## The plane -/

/-- The paper's Laplacian `Δ = ∂²/∂z∂z̄`, i.e. `1/4` of the standard Laplacian
`∂²/∂x² + ∂²/∂y²` (paper, p. 111: "a convention which differs from the standard one by a factor
4"). -/
def lap (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 / 4 : ℝ) * Laplacian.laplacian φ z

/-- The weighted squared norm `‖f‖²_φ = ∫_ℂ |f|² e^{-φ} dm`, valued in `ℝ≥0∞`. -/
def fockNormSq (φ : ℂ → ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-φ z))

/-- Membership in the weighted Fock space `F²_φ = {h ∈ H(ℂ) : ∫ |h|² e^{-φ} < ∞}`. -/
def MemFock (φ : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ fockNormSq φ f < ∞

/-- The weighted `ℓ²` norm `∑_{z ∈ Γ} |c(z)|² e^{-φ(z)}`, valued in `ℝ≥0∞`. -/
def seqNormSq (φ : ℂ → ℝ) (Γ : Set ℂ) (c : ℂ → ℂ) : ℝ≥0∞ :=
  ∑' z : Γ, ENNReal.ofReal (‖c z‖ ^ 2 * Real.exp (-φ z))

/-- `Γ` is *sampling* for `F²_φ`: there are constants `0 < A` and `B < ∞` with
`A ‖h‖²_φ ≤ ∑_{z ∈ Γ} |h(z)|² e^{-φ(z)} ≤ B ‖h‖²_φ` for every `h ∈ F²_φ`. -/
def IsSampling (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ A B : ℝ≥0, 0 < A ∧ ∀ h : ℂ → ℂ, MemFock φ h →
    (A : ℝ≥0∞) * fockNormSq φ h ≤ seqNormSq φ Γ h ∧ seqNormSq φ Γ h ≤ (B : ℝ≥0∞) * fockNormSq φ h

/-- `Γ` is *interpolating* for `F²_φ`: every datum with `∑ |c(z)|² e^{-φ(z)} < ∞` is the
restriction to `Γ` of some `h ∈ F²_φ`. -/
def IsInterpolating (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∀ c : ℂ → ℂ, seqNormSq φ Γ c < ∞ → ∃ h : ℂ → ℂ, MemFock φ h ∧ ∀ z ∈ Γ, h z = c z

/-- `Γ` is *uniformly separated*: the distances between distinct points are bounded below by a
positive constant. -/
def IsSeparated (Γ : Set ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → ε ≤ dist a b

/-- `Γ` is *thin with respect to `Δφ`* (paper, p. 112): for some `r < ∞` and `δ > 0`,
`n(Γ ∩ Δ(z,r)) / r² < Δφ(z) - δ` for all `z`.  Here `Δ(z,r)` is the open disc and the count is
required to be finite (an infinite count can never satisfy the inequality). -/
def IsThin (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ,
    (Γ ∩ ball z r).Finite ∧ ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 < lap φ z - δ

/-- `Γ` is *dense with respect to `Δφ`* (paper, p. 111): for some `r < ∞` and `δ > 0`,
`n(Γ ∩ Δ(z,r)) / r² > Δφ(z) + δ` for all `z` (an infinite count counts as `+∞`). -/
def IsDenseFor (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ,
    (Γ ∩ ball z r).Infinite ∨ lap φ z + δ < ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2

/-- The average of `Δφ` over the disc `Δ(z,r)`: `(1/πr²) ∫_{|ζ-z|<r} Δφ(ζ) dm(ζ)`. -/
def avgLap (φ : ℂ → ℝ) (z : ℂ) (r : ℝ) : ℝ :=
  (Real.pi * r ^ 2)⁻¹ * ∫ ζ in ball z r, lap φ ζ

/-- Hypothesis of Theorem 2(a): `n(Γ ∩ Δ(z,r))/r² < (1/πr²) ∫_{Δ(z,r)} Δφ - δ` for all `z`. -/
def IsThinAvg (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ,
    (Γ ∩ ball z r).Finite ∧ ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 < avgLap φ z r - δ

/-- Hypothesis of Theorem 2(b): `n(Γ ∩ Δ(z,r))/r² > (1/πr²) ∫_{Δ(z,r)} Δφ + δ` for all `z`. -/
def IsDenseAvg (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ,
    (Γ ∩ ball z r).Infinite ∨ avgLap φ z r + δ < ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2

/-- Standing hypothesis on the weight in Section 2: `φ` is `C²`, subharmonic (`Δφ ≥ 0`) and has
uniformly bounded Laplacian.  (The paper allows any subharmonic `φ` with bounded `Δφ`; that class is
`BddLapWeight` below, and the theorems for it are deduced from the `C²` case.) -/
structure GoodWeight (φ : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 φ
  lap_nonneg : ∀ z, 0 ≤ lap φ z
  lap_bdd : ∃ M : ℝ, ∀ z, lap φ z ≤ M

/-! ### General weights: `φ` subharmonic with `Δφ ∈ L^∞` in the sense of distributions -/

/-- `φ : ℂ → ℝ` is *subharmonic*: upper semicontinuous, and below its mean over every disc.  Local
integrability (automatic for subharmonic functions that are not `-∞` identically) is included so
that the integral is a genuine one.  A subharmonic function with bounded Laplacian never takes the
value `-∞`, so real values lose no generality for the weights of the paper. -/
structure IsSubharmonic (φ : ℂ → ℝ) : Prop where
  upperSemicontinuous : UpperSemicontinuous φ
  locallyIntegrable : LocallyIntegrable φ
  le_mean : ∀ (z : ℂ) (r : ℝ), 0 < r → φ z ≤ (Real.pi * r ^ 2)⁻¹ * ∫ ζ in ball z r, φ ζ

/-- `Λ` is the Laplacian `Δφ = ∂²φ/∂z∂z̄` in the sense of distributions: both functions are locally
integrable and `∫ φ Δχ = ∫ Λ χ` for every test function `χ`. -/
def HasWeakLap (φ Λ : ℂ → ℝ) : Prop :=
  LocallyIntegrable φ ∧ LocallyIntegrable Λ ∧
    ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∫ z, φ z * lap χ z = ∫ z, Λ z * χ z

/-- The weights of Theorems 1, 2 and 5 of the paper: `φ` is subharmonic and its Laplacian, in the
sense of distributions, is the bounded function `Λ`.  (`0 ≤ Λ` almost everywhere is a consequence of
subharmonicity.)  `Λ` is determined by `φ` up to null sets. -/
structure BddLapWeight (φ Λ : ℂ → ℝ) : Prop where
  subharmonic : IsSubharmonic φ
  hasWeakLap : HasWeakLap φ Λ
  bdd : ∃ M : ℝ, ∀ᵐ z, 0 ≤ Λ z ∧ Λ z ≤ M

/-- `Γ` is *thin with respect to `Δφ = Λ`* (paper, p. 112), for a bounded function `Λ`: for some `r
< ∞` and `δ > 0`, `n(Γ ∩ Δ(z,r)) / r² < Λ(z) - δ` for almost all `z`.  As `Δφ` is defined only up
to null sets, "for all `z`" in the paper cannot be read literally; "for almost all `z`" is the
weakest reading, so it gives the strongest theorem. -/
def IsThinAE (Λ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ z : ℂ,
    (Γ ∩ ball z r).Finite ∧ ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 < Λ z - δ

/-- `Γ` is *dense with respect to `Δφ = Λ`* (paper, p. 111), for a bounded function `Λ`: for some
`r < ∞` and `δ > 0`, `n(Γ ∩ Δ(z,r)) / r² > Λ(z) + δ` for almost all `z` (see `IsThinAE`). -/
def IsDenseAE (Λ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ z : ℂ,
    (Γ ∩ ball z r).Infinite ∨ Λ z + δ < ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2

/-- Hypothesis of Theorem 2(a) for `Δφ = Λ`:
`n(Γ ∩ Δ(z,r))/r² < (1/πr²) ∫_{Δ(z,r)} Λ - δ` for all `z`. -/
def IsThinMean (Λ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ,
    (Γ ∩ ball z r).Finite ∧
      ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 < (Real.pi * r ^ 2)⁻¹ * (∫ ζ in ball z r, Λ ζ) - δ

/-- Hypothesis of Theorem 2(b) for `Δφ = Λ`:
`n(Γ ∩ Δ(z,r))/r² > (1/πr²) ∫_{Δ(z,r)} Λ + δ` for all `z`. -/
def IsDenseMean (Λ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ,
    (Γ ∩ ball z r).Infinite ∨
      (Real.pi * r ^ 2)⁻¹ * (∫ ζ in ball z r, Λ ζ) + δ < ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2

/-! ## The unit disc -/

/-- The open unit disc `𝔻`. -/
abbrev 𝔻 : Set ℂ := ball (0 : ℂ) 1

/-- Weighted Bergman squared norm `∫_𝔻 |f|² e^{-φ} / (1 - |z|²) dm` (paper, p. 117). -/
def bergmanNormSq (φ : ℂ → ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in 𝔻, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2))

/-- Membership in `F²_φ(𝔻)`. -/
def MemBergman (φ : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f 𝔻 ∧ bergmanNormSq φ f < ∞

/-- `∑_{z ∈ Γ} |c(z)|² e^{-φ(z)} (1 - |z|²)`. -/
def diskSeqNormSq (φ : ℂ → ℝ) (Γ : Set ℂ) (c : ℂ → ℂ) : ℝ≥0∞ :=
  ∑' z : Γ, ENNReal.ofReal (‖c z‖ ^ 2 * Real.exp (-φ z) * (1 - ‖(z : ℂ)‖ ^ 2))

/-- `Γ ⊆ 𝔻` is sampling for `F²_φ(𝔻)`. -/
def IsDiskSampling (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ A B : ℝ≥0, 0 < A ∧ ∀ h : ℂ → ℂ, MemBergman φ h →
    (A : ℝ≥0∞) * bergmanNormSq φ h ≤ diskSeqNormSq φ Γ h ∧
      diskSeqNormSq φ Γ h ≤ (B : ℝ≥0∞) * bergmanNormSq φ h

/-- `Γ ⊆ 𝔻` is interpolating for `F²_φ(𝔻)`. -/
def IsDiskInterpolating (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∀ c : ℂ → ℂ, diskSeqNormSq φ Γ c < ∞ → ∃ h : ℂ → ℂ, MemBergman φ h ∧ ∀ z ∈ Γ, h z = c z

/-- The disc automorphism `φ_z(ζ) = (z - ζ) / (1 - z̄ ζ)` (paper, p. 118). -/
def mobius (z ζ : ℂ) : ℂ :=
  (z - ζ) / (1 - conj z * ζ)

/-- The pseudo-hyperbolic distance `ρ(z, ζ) = |z - ζ| / |1 - z̄ ζ|` (paper, p. 117). -/
def pseudoHyp (z ζ : ℂ) : ℝ :=
  ‖mobius z ζ‖

/-- `Γ ⊆ 𝔻` is uniformly separated in the pseudo-hyperbolic distance. -/
def IsDiskSeparated (Γ : Set ℂ) : Prop :=
  Γ ⊆ 𝔻 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → ε ≤ pseudoHyp a b

/-- The invariant Laplacian `Δ̃ = (1 - |z|²)² ∂²/∂z∂z̄` (paper, p. 119). -/
def invLap (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) ^ 2 * lap φ z

/-- Density of the invariant measure: `dλ = dm / (π (1 - |z|²)²)`. -/
def invDensity (ζ : ℂ) : ℝ :=
  (Real.pi * (1 - ‖ζ‖ ^ 2) ^ 2)⁻¹

/-- The unnormalised kernel `log (1/|ζ|²)` on the annulus `1/2 < |ζ| < r`, `0` elsewhere. -/
def xiRaw (r : ℝ) (ζ : ℂ) : ℝ :=
  if 1 / 2 < ‖ζ‖ ∧ ‖ζ‖ < r then Real.log (1 / ‖ζ‖ ^ 2) else 0

/-- The normalising constant `c_r = ∫_𝔻 xiRaw r dλ`. -/
def xiConst (r : ℝ) : ℝ :=
  ∫ ζ in 𝔻, xiRaw r ζ * invDensity ζ

/-- The kernel `ξ_r = xiRaw r / c_r`, normalised in `L¹(dλ)` (paper, p. 119). -/
def xi (r : ℝ) (ζ : ℂ) : ℝ :=
  xiRaw r ζ / xiConst r

/-- `(ν * ξ_r)(z) = ∑_{w ∈ Γ} ξ_r(φ_z(w))` for `ν = π ∑ (1 - |w|²)² δ_w` (paper, p. 119),
valued in `ℝ≥0∞`. -/
def nuConvXi (Γ : Set ℂ) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ∑' w : Γ, ENNReal.ofReal (xi r (mobius z w))

/-- `Γ` is thin with respect to `Δ̃φ` (paper, p. 119). -/
def IsDiskThin (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ 𝔻,
    nuConvXi Γ r z < ENNReal.ofReal (invLap φ z - δ)

/-- `Γ` is dense with respect to `Δ̃φ` (paper, p. 119). -/
def IsDiskDense (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ 𝔻,
    ENNReal.ofReal (invLap φ z + δ) < nuConvXi Γ r z

/-- Invariant convolution of a function with `ξ_r`:
`(f * ξ_r)(z) = ∫_𝔻 ξ_r(φ_z(ζ)) f(ζ) dλ(ζ)` (paper, p. 118). -/
def invConvXi (f : ℂ → ℝ) (r : ℝ) (z : ℂ) : ℝ :=
  ∫ ζ in 𝔻, xi r (mobius z ζ) * f ζ * invDensity ζ

/-- Hypothesis of Theorem 4(a). -/
def IsDiskThinAvg (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ 𝔻,
    nuConvXi Γ r z < ENNReal.ofReal (invConvXi (invLap φ) r z - δ)

/-- Hypothesis of Theorem 4(b). -/
def IsDiskDenseAvg (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ 𝔻,
    ENNReal.ofReal (invConvXi (invLap φ) r z + δ) < nuConvXi Γ r z

/-- Standing hypothesis on the weight in Section 3: `φ` is `C²` on `𝔻`, subharmonic, and has
uniformly bounded invariant Laplacian. -/
structure GoodDiskWeight (φ : ℂ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 φ 𝔻
  lap_nonneg : ∀ z ∈ 𝔻, 0 ≤ lap φ z
  invLap_bdd : ∃ M : ℝ, ∀ z ∈ 𝔻, invLap φ z ≤ M

/-! ### General weights in the disc: `φ` subharmonic with bounded invariant Laplacian -/

/-- `φ` is *subharmonic* in `𝔻` (only its values on `𝔻` count): upper semicontinuous, and below its
mean over every disc whose closure lies in `𝔻`.  Local integrability is included so that the
integral is a genuine one; for the weights of the paper, whose invariant Laplacian is bounded, real
values lose no generality (see `IsSubharmonic`). -/
structure IsDiskSubharmonic (φ : ℂ → ℝ) : Prop where
  upperSemicontinuousOn : UpperSemicontinuousOn φ 𝔻
  locallyIntegrableOn : LocallyIntegrableOn φ 𝔻
  le_mean : ∀ (z : ℂ) (r : ℝ), 0 < r → closedBall z r ⊆ 𝔻 →
    φ z ≤ (Real.pi * r ^ 2)⁻¹ * ∫ ζ in ball z r, φ ζ

/-- `Λ` is the Laplacian `Δφ = ∂²φ/∂z∂z̄` on `𝔻` in the sense of distributions: both functions are
locally integrable on `𝔻` and `∫_𝔻 φ Δχ = ∫_𝔻 Λ χ` for every test function `χ` on `𝔻`. -/
def HasDiskWeakLap (φ Λ : ℂ → ℝ) : Prop :=
  LocallyIntegrableOn φ 𝔻 ∧ LocallyIntegrableOn Λ 𝔻 ∧
    ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ 𝔻 →
      ∫ z in 𝔻, φ z * lap χ z = ∫ z in 𝔻, Λ z * χ z

/-- The weights of Theorem 6 of the paper (p. 125): `φ` is subharmonic in `𝔻` and its invariant
Laplacian `(1 - |z|²)² Δφ`, in the sense of distributions, is the bounded function `L`. -/
structure BddDiskLapWeight (φ L : ℂ → ℝ) : Prop where
  subharmonic : IsDiskSubharmonic φ
  hasWeakLap : HasDiskWeakLap φ (fun z ↦ L z / (1 - ‖z‖ ^ 2) ^ 2)
  bdd : ∃ M : ℝ, ∀ᵐ z ∂(volume.restrict 𝔻), 0 ≤ L z ∧ L z ≤ M

/-- Hypothesis of Theorem 4(a) (and of Theorem 6) for a weight with invariant Laplacian `L`:
`ν * ξ_r < L * ξ_r - δ` at every point of `𝔻`.  The right side is an integral, so it depends only
on the class of `L` up to null sets.  `IsDiskThinAvg φ` is the case `L = invLap φ`. -/
def IsDiskThinMean (L : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ 𝔻,
    nuConvXi Γ r z < ENNReal.ofReal (invConvXi L r z - δ)

/-- The weights of Theorem E of the paper (p. 121): `ψ` is subharmonic in `𝔻` and `Δ̃ψ ≥ δ`, in the
sense of distributions: `ψ` is locally integrable on `𝔻` (only its values there count) and
`δ ∫ χ / (1 - |z|²)² ≤ ∫ ψ Δχ` for every test function `χ ≥ 0` on `𝔻`.  For `δ ≥ 0` this says that
`Δψ` is a positive measure, at least `δ / (1 - |z|²)²`; it may have a singular part.  Only the class
of `ψ` up to null sets matters, so a subharmonic function with values `-∞` (on a null set) is
covered. -/
structure HasInvLapGE (ψ : ℂ → ℝ) (δ : ℝ) : Prop where
  locallyIntegrableOn : LocallyIntegrableOn ψ 𝔻
  le_integral : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ 𝔻 →
    (∀ z, 0 ≤ χ z) → δ * ∫ z, χ z / (1 - ‖z‖ ^ 2) ^ 2 ≤ ∫ z, ψ z * lap χ z

/-! ## Weak solutions of `∂̄` -/

/-- The Wirtinger derivative `∂f/∂z̄ = ½ (∂f/∂x + i ∂f/∂y)`. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

/-- `u` solves `∂̄u = g` on the open set `Ω` in the sense of distributions (paper, appendix):
`u, g` are locally integrable on `Ω` and `∫ u ∂̄α = -∫ g α` for every smooth `α` with compact
support in `Ω`. -/
def IsWeakDbarSol (Ω : Set ℂ) (u g : ℂ → ℂ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = -∫ z, g z * α z

/-! ## Uniform norms (Section 4) -/

/-- `f ∈ BF_φ`: entire with `sup |f|² e^{-φ} < ∞` (paper, p. 124). -/
def MemBF (φ : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∃ C : ℝ, ∀ z, ‖f z‖ ^ 2 * Real.exp (-φ z) ≤ C

/-- `Γ` is interpolating for `BF_φ` (paper, p. 124). -/
def IsBFInterpolating (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∀ c : ℂ → ℂ, (∃ C : ℝ, ∀ z ∈ Γ, ‖c z‖ ^ 2 * Real.exp (-φ z) ≤ C) →
    ∃ f : ℂ → ℂ, MemBF φ f ∧ ∀ z ∈ Γ, f z = c z

/-- `f ∈ BF_φ(𝔻)`: holomorphic on `𝔻` with `sup_𝔻 |f|² e^{-φ} < ∞` (paper, p. 125). -/
def MemDiskBF (φ : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f 𝔻 ∧ ∃ C : ℝ, ∀ z ∈ 𝔻, ‖f z‖ ^ 2 * Real.exp (-φ z) ≤ C

/-- `Γ ⊆ 𝔻` is interpolating for `BF_φ(𝔻)`.  NOTE: the paper (p. 125) writes the data condition
as `sup |c_j|² e^{-φ(z_j)} (1 - |z_j|²) ≤ C`; with that factor the property fails for every
infinite `Γ` (see `NOTEBOOK.md`, entry N-20).  We use the corrected condition without the factor
`(1 - |z_j|²)`, which is the one consistent with `BF_φ(𝔻)` and with Seip's sharp results. -/
def IsDiskBFInterpolating (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∀ c : ℂ → ℂ, (∃ C : ℝ, ∀ z ∈ Γ, ‖c z‖ ^ 2 * Real.exp (-φ z) ≤ C) →
    ∃ f : ℂ → ℂ, MemDiskBF φ f ∧ ∀ z ∈ Γ, f z = c z

/-! ## Section 4 (uniform norms)

This part contains the definitions needed to *state*
Theorems 5 and 6. In particular it contains faithful `Prop`-valued formulations of the external
Theorems F (from [Be3]) and G (from [Be2]), which the paper quotes on pp. 125–126 and uses as
black boxes. The paper's proofs of Theorems 5 and 6 are formalized *conditionally* on them;
`TheoremF` is then proved in the project (`BOC.theoremF_holds`, blueprint M21), and Theorem 6 is
proved without `TheoremG` (blueprint M23).

* `TheoremF` restricts the quoted theorem to weights with finitely many logarithmic poles,
  `ψ = ψ₀ + ∑_{s ∈ S} log |z - s|²` with `ψ₀ ∈ C²`. These weights are subharmonic, with
  `Δψ = Δψ₀ + π ∑ δ_s`. Lean's junk value `Real.log 0 = 0` at the poles only enlarges `supBall`,
  which weakens the conclusion.
* `TheoremG` is stated for weights `ψ ∈ C²(𝔻)` with `Δψ > 0` (which makes `η > 0`), as in its
  source [Be2, Theorem 4], which assumes `ψ ∈ C²`. Theorem 6 divides out the nodes with a finite
  Blaschke product, so it only needs this smooth case (blueprint M22).

Restricting the data to smooth compactly supported `f`, and requiring the bounds pointwise
everywhere while concluding only almost everywhere, *weakens* the hypotheses further. So each
`Prop` below is implied by the theorem in its source (see `blueprint/M20_Uniform.md`, M22).
-/

/-- `u` is the canonical (`L²(Ω, e^{-ψ})`-minimal) solution of `∂̄u = f` on `Ω`:
* it solves the equation weakly on `Ω`;
* it lies in `L²(Ω, e^{-ψ})`;
* it is orthogonal there to every function holomorphic on `Ω` that lies in `L²(Ω, e^{-ψ})`.

Since the solutions in `L²` form `u + (holomorphic L² functions)`, this
characterises the solution of minimal norm. -/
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

/-- **Theorem G** ([Be2] = Berndtsson, Duke Math. J. 66 (1992), Theorem 4; paper, p. 126), for
smooth weights, as in the source, which assumes `ψ ∈ C²`. Let `ψ ∈ C²(𝔻)` be strictly subharmonic,
`η = min((1 - |z|) Δψ, 1/(1 - |z|))` (so `η > 0` on `𝔻`), `f` smooth with compact support in `𝔻`,
and `u` the canonical solution of `∂̄u = f` in `L²(𝔻, e^{-ψ})`. Then
`sup |u| e^{-ψ̃/2} ≤ C sup (|f|/η) e^{-ψ/2}` with an absolute constant `C`, where
`ψ̃(z) = sup_{ρ(z,ζ) < 1/2} ψ(ζ)`. ([Be2] takes the sup over `|ζ - z| < (1 - |z|)/2`, a smaller
set, so its conclusion is stronger.) -/
def TheoremG : Prop :=
  ∃ C : ℝ, ∀ (ψ : ℂ → ℝ), ContDiffOn ℝ 2 ψ 𝔻 → (∀ z ∈ 𝔻, 0 < lap ψ z) →
    ∀ (f u : ℂ → ℂ) (B : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → tsupport f ⊆ 𝔻 →
      (∀ z ∈ 𝔻, ‖f z‖ * Real.exp (-ψ z / 2) ≤
        B * min ((1 - ‖z‖) * lap ψ z) (1 / (1 - ‖z‖))) →
      IsCanonicalSol 𝔻 ψ u f →
      ∀ᵐ z ∂(volume.restrict 𝔻), ‖u z‖ * Real.exp (-supPseudo ψ z / 2) ≤ C * B

end BOC
