# M17 — Invariant kernels, potentials and density transfer in the disc

**Lean file:** `BerndtssonOrtegaCerda/Disc/Potential.lean`
**Depends on:** M00, M01, M02, M10 (generic profiles), M15 (G4 invariance, separated sets).
**Used by:** M18, M19.

## Paper [pp. 118–120, 122]

The paper's objects:
- `ξ_r` is the `L¹(dλ)`-normalised kernel `log(1/|ζ|²)` on the annulus `1/2 < |ζ| < r`.
- `v = (ν − ν∗ξ_r)∗E`, with `E = log|z|²` and `ν = π∑(1−|z_i|²)²δ_{z_i}`.
- `Δ̃(μ∗E) = μ`.
- `v = ν∗E − (ν∗E)∗ξ_r ≤ 0`, by subharmonicity of `ν∗E`.
- `|v − log|φ_{z_j}(z)|²| ≤ C` near `z_j`.
- For sampling, `ν_ε = (t/ε²)(ν ∗ χ_{Δ(0,ε)})`, with (6) `−C_ε ≤ v ≤ 0` and (7) `|v − t log ε²| ≤ C` near `z_j`.

`ξ_r` is discontinuous at `|ζ| = 1/2` and at `|ζ| = r`, so `v` is only `C^{1,1}`. Ohsawa's a-priori estimate (M16) needs `C²`. As in the plane, we replace `ξ_r` by a smooth kernel that is pointwise comparable to it.

## 1. The smooth disc kernel

Parameters: `0 < t₁ < t₂ ≤ t₃ < t₄ < 1`. The thin case uses `t₁ = 1/4`; the dense case uses `t₁ = 1/4 − η`.

```lean
/-- Smooth bump in `t = |w|²`: `0` outside `(t₁, t₄)`, `1` on `[t₂, t₃]`, values in `[0,1]`. -/
def bumpT (t₁ t₂ t₃ t₄ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - t₁) / (t₂ - t₁)) *
    (1 - Real.smoothTransition ((t - t₃) / (t₄ - t₃)))
/-- `c̃ = ∫_𝔻 log(1/|w|²) θ(|w|²) dλ(w) = ∫₀¹ log(1/t) θ(t)/(1−t)² dt`. -/
def discConst (t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.log (1 / t) * bumpT t₁ t₂ t₃ t₄ t / (1 - t) ^ 2
/-- The λ-density of the smooth kernel: `K̃(w) = log(1/|w|²) θ(|w|²)/c̃`. -/
def discKernel (t₁ t₂ t₃ t₄ : ℝ) (w : ℂ) : ℝ :=
  Real.log (1 / ‖w‖ ^ 2) * bumpT t₁ t₂ t₃ t₄ (‖w‖ ^ 2) / discConst t₁ t₂ t₃ t₄
/-- The corresponding Euclidean profile `p(t) = K̃/(1−t)²`; an `IsProfile` with `b = t₄`. -/
def discProfile (t₁ t₂ t₃ t₄ : ℝ) (t : ℝ) : ℝ :=
  Real.log (1 / t) * bumpT t₁ t₂ t₃ t₄ t / (discConst t₁ t₂ t₃ t₄ * (1 - t) ^ 2)
```

### Facts

1. `discProfile` is an `IsProfile` with `b = t₄`.
   - Smooth: `bumpT` is smooth and supported in `[t₁, t₄] ⊂ (0,1)`, where `log(1/t)/(1−t)²` is smooth.
   - `∫₀^{t₄} p = 1` by definition of `c̃`.
2. **Invariant Laplacian of the profile potential.** For `w ∈ 𝔻`, by (W9) and M10:
   `invLap (sFn p t₄ ∘ ‖·‖²)(w) = (1−|w|²)² · (−p(|w|²)) = −K̃(w)`.
   Composing with `φ_a` and using G4: `invLap (z ↦ sFn p t₄ (|φ_a z|²)) z = −K̃(φ_a z)`.
3. **Small bumps.** `β_ε := π(1−|w|²)² · kernel (ε²/4) ε² (w)` is a λ-density of λ-mass 1. Its profile is the plane profile `planeProfile (ε²/4) ε²`, so all of M10 applies. In particular, `invLap (sFun (ε²/4) ε² ∘ ‖·‖² ∘ φ_a) = −β_ε ∘ φ_a`.
4. **Comparison.** If `ε² ≤ t₁`, then `gFn (planeProfile (ε²/4) ε²) ≥ gFn (discProfile …)`. Indeed, the mass of `β_ε` is 1 beyond `ε²`, while the disc profile has mass 0 before `t₁`. By M10.6, `sFn (discProfile…) t₄ ≤ sFun (ε²/4) ε²`.

## 2. Density transfer

Write `ν∗K(z) := ∑_{w∈Γ} K(φ_z w)`. Recall `ξ_r = xiRaw r / c_r`, with `xiRaw r(w) = log(1/|w|²) 1_{1/4 < |w|² < r²}`. Let `M ≥ invLap φ ≥ 0`.

**Thin.** Choose `t₁ = 1/4`, `t₄ = r²`, `t₂ = 1/4 + η`, `t₃ = r² − η`. Then `θ ≤ 1_{(1/4, r²)}`, so
`K̃ ≤ (c_r/c̃) ξ_r` pointwise.
- As `η → 0`, `c̃ → c_r` by monotone/dominated convergence, so `c_r/c̃ → 1`.
- Choose `η` with `(c_r/c̃ − 1) M ≤ δ/2`.
- From `ν∗ξ_r < invLap φ − δ`: `ν∗K̃ ≤ (c_r/c̃)(invLap φ − δ) ≤ invLap φ − δ/2`. (Uses `invLap φ − δ > 0`, which follows from the hypothesis.)

**Dense.** Choose `t₂ = 1/4`, `t₃ = r²`, `t₁ = 1/4 − η`, `t₄ = r² + η < 1`. Then `θ ≥ 1_{(1/4,r²)}`, so `K̃ ≥ (c_r/c̃) ξ_r`, with `c̃ ↓ c_r`. Hence `ν∗K̃ ≥ (c_r/c̃)(invLap φ + δ) ≥ invLap φ + δ/2`.
- The constraint `t₁ ≥ ε²` for the comparison in Fact 4 only requires `ε² ≤ 1/4 − η`.

**For Thm 4 (averaged hypotheses).** We need `(invLap φ)∗K̃` close to `(invLap φ)∗ξ_r`. With the inner approximation (thin case choice), `0 ≤ ξ_r − (c̃/c_r)K̃` and its `L¹(λ)` norm tends to 0. Hence
`|(f∗K̃)(z) − (f∗ξ_r)(z)| ≤ M · ‖K̃ − ξ_r‖_{L¹(λ)} → 0`
uniformly for `0 ≤ f ≤ M`. This uses invariance of `λ`, G8.

## 3. Weights

**Interpolation weight.**
```
ψ(z) = φ(z) + ∑_{w∈Γ} wFn p t₄ (φ_w z)      (z ∈ 𝔻 ∖ Γ),
```
with `wFn p t₄ (ζ) = log|ζ|² + sFn p t₄ (|ζ|²)` (M10).
- On `𝔻∖Γ`: `invLap ψ = invLap φ − ν∗K̃ ≥ δ/2`.
- `ψ ≤ φ`.
- `|ψ − φ − log|φ_{z_j} z|²| ≤ C₁` on `Δ_ρ(z_j, ε₀)∖{z_j}`. Other points are at ρ-distance `≥ ε₀`, and they number at most `N(√t₄)`.
- `ψ ≥ φ − C₂` off `⋃ Δ_ρ(z_j, ε₀/2)`.

**Sampling weight** (`0 < t < 1`, `ε` small):
```
ψ(z) = φ(z) + t ∑_{w∈Γ} [ sFn p t₄ (|φ_w z|²) − sFun (ε²/4) ε² (|φ_w z|²) ]      (z ∈ 𝔻).
```
It is smooth on `𝔻`, and:
- `invLap ψ = invLap φ + t ∑ β_ε(φ_w z) − t ν∗K̃ ≤ ∑_w β_ε(φ_w z) − δ/4` for `t ≥ t₀(M, δ)`;
- `ψ ≤ φ` (Fact 4);
- `ψ ≥ φ − C_ε`;
- `|ψ − φ − t log ε²| ≤ C₁` on `Δ_ρ(z_j, ε)`, with `C₁` independent of `ε, t` (scaling, as in M12).

These are the paper's (6) and (7).

## Lean statements

```lean
theorem isProfile_discProfile {t₁ t₂ t₃ t₄ : ℝ} (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃)
    (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1) : IsProfile (discProfile t₁ t₂ t₃ t₄) t₄
theorem invLap_sFn_comp_mobius {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {a z : ℂ} (ha : a ∈ 𝔻)
    (hz : z ∈ 𝔻) :
    invLap (fun ζ ↦ sFn p b (‖mobius a ζ‖ ^ 2)) z =
      -(1 - ‖mobius a z‖ ^ 2) ^ 2 * p (‖mobius a z‖ ^ 2)
/-- `ν ∗ K̃` for the smooth kernel. -/
def discKernelSum (t₁ t₂ t₃ t₄ : ℝ) (Γ : Set ℂ) (z : ℂ) : ℝ :=
  ∑' w : Γ, discKernel t₁ t₂ t₃ t₄ (mobius z w)
theorem disc_thin_kernel {φ : ℂ → ℝ} {Γ : Set ℂ} {M : ℝ} (hΓ : IsDiskSeparated Γ)
    (hM : ∀ z ∈ 𝔻, invLap φ z ≤ M) (h : IsDiskThin φ Γ) :
    ∃ t₁ t₂ t₃ t₄ δ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧ t₄ < 1 ∧ 0 < δ ∧
      ∀ z ∈ 𝔻, discKernelSum t₁ t₂ t₃ t₄ Γ z ≤ invLap φ z - δ
theorem disc_dense_kernel {φ : ℂ → ℝ} {Γ : Set ℂ} {M : ℝ} (hΓ : IsDiskSeparated Γ)
    (hM : ∀ z ∈ 𝔻, invLap φ z ≤ M) (h0 : ∀ z ∈ 𝔻, 0 ≤ invLap φ z) (h : IsDiskDense φ Γ) :
    ∃ t₁ t₂ t₃ t₄ δ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧ t₄ < 1 ∧ 0 < δ ∧
      ∀ z ∈ 𝔻, invLap φ z + δ ≤ discKernelSum t₁ t₂ t₃ t₄ Γ z
```
