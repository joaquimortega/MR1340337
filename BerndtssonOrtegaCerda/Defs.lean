import Mathlib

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

noncomputable section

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
uniformly bounded Laplacian.  (The paper allows any subharmonic `φ` with bounded `Δφ`; restricting
to `C²` weights is a documented divergence, see `formalization.yaml`.) -/
structure GoodWeight (φ : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 φ
  lap_nonneg : ∀ z, 0 ≤ lap φ z
  lap_bdd : ∃ M : ℝ, ∀ z, lap φ z ≤ M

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

end BOC
