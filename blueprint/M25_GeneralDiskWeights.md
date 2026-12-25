# M25 — Theorem 6 for general subharmonic weights with bounded invariant Laplacian

The paper (p. 125) states Theorem 6 for every `φ` subharmonic in the disc whose invariant Laplacian is uniformly bounded, without `C²` (NOTEBOOK N-31). M22 and M23 prove it for `φ ∈ C²(𝔻)` (`GoodDiskWeight`). This module removes `C²`.

## 1. Definitions (in `Defs.lean`)

* `IsDiskSubharmonic φ`, for `φ : ℂ → ℝ` (only its values on `𝔻` count): upper semicontinuous on `𝔻`, locally integrable
  on `𝔻`, and `φ(z) ≤ (πr²)⁻¹ ∫_{Δ(z,r)} φ dm` whenever `r > 0` and the closed disc `Δ̄(z,r)` lies in `𝔻`. As in M24 §1,
  real values and local integrability lose nothing for a weight with locally bounded Laplacian.
* `HasDiskWeakLap φ Λ`: `φ, Λ ∈ L¹_loc(𝔻)` and `∫_𝔻 φ Δχ = ∫_𝔻 Λ χ` for all real `χ ∈ C_c^∞(𝔻)`, `Δ = ∂²/∂z∂z̄`.
* `BddDiskLapWeight φ L`: `φ` is subharmonic in `𝔻`, `Δφ = L/(1-|z|²)²` in the sense of distributions, i.e. `Δ̃φ = L`, and
  `0 ≤ L ≤ M` a.e. on `𝔻` for some `M`.
* `IsDiskThinMean L Γ`: for some `r ∈ (1/2,1)`, `δ > 0`: `(ν∗ξ_r)(z) < (L∗ξ_r)(z) - δ` for **all** `z ∈ 𝔻`. This is the hypothesis
  of Theorem 4(a) with `Δ̃φ = L`. `L∗ξ_r` is an integral, so it does not depend on the representative of `L` and "for all `z`" is
  literal. `IsDiskThinAvg φ Γ` is `IsDiskThinMean (invLap φ) Γ` by definition.

**Theorem** (`theorem6_general`). `BddDiskLapWeight φ L`, `Γ` separated in `𝔻`, `IsDiskThinMean L Γ` ⟹
`IsDiskBFInterpolating φ Γ` (the corrected definition of N-20, unchanged).

## 2. Proof

Notation: `dλ = dm/(π(1-|w|²)²)`, `φ_z` the involution of `𝔻`, `(f∗K)(z) = ∫_𝔻 K(φ_z ζ) f(ζ) dλ(ζ)` (`t4Conv`). Let `K̃` be the smooth radial
kernel of Theorem 4 (`t4_smoothed_weight`): `K̃ ≥ 0`, `∫K̃ dλ = 1`, supported in `1/4 ≤ |w|² ≤ r²`, with `‖K̃-ξ_r‖_{L¹(λ)} ≤ δ/(2(M+1))`.
Put `φ' = φ∗K̃`.

0. **Normalisation.** Replace `L` by a Borel function with `0 ≤ L ≤ M` at every point, equal to `L` a.e. on `𝔻`. Neither `HasDiskWeakLap` nor
   `L∗ξ_r` changes.
1. **Regularity.** `φ' ∈ C²(𝔻)` and `Δ̃φ'(z) = ∫ (Δ̃K̃)(φ_z ζ) φ(ζ) dλ(ζ)`. This is `t4_conv_local`, whose proof uses `φ` only through the
   integrability of `φ dλ` on compact subsets of `𝔻`: continuity is relaxed to local integrability.
2. **Weak Green** (replaces `t4_green`). If `u ∈ C_c^∞(𝔻)` then, with `χ = u∘φ_z ∈ C_c^∞(𝔻)` and `Δ̃χ = (Δ̃u)∘φ_z`,
   `∫ (Δ̃u)(φ_z ζ) φ(ζ) dλ(ζ) = π⁻¹ ∫ φ Δχ dm = π⁻¹ ∫ L χ/(1-|ζ|²)² dm = ∫ L (u∘φ_z) dλ`.    (∗)
   (In Lean `u∘φ_z` is not smooth at the pole `1/z̄`, where division by zero gives `φ_z = 0`: use the
   indicator `𝔻.indicator (u∘φ_z)`, smooth because its support is a compact subset of `𝔻`.)
   With `u = K̃`: `Δ̃φ' = L∗K̃`. Hence `0 ≤ Δ̃φ' ≤ M` (so `GoodDiskWeight φ'`) and `|Δ̃φ' - L∗ξ_r| ≤ M‖K̃-ξ_r‖_{L¹(λ)} ≤ δ/2` on `𝔻`.
3. **`|φ - φ'| ≤ C` a.e.** For `0 < ε ≤ 1/2` let `K_ε` be the kernel with `K_ε dλ = k_ε dm`, `k_ε` the Euclidean radial kernel of mass 1 and
   radius `ε`. The profiles of `K_ε dλ/dm` and `K̃ dλ/dm` are `IsProfile`s (`isProfile_planeProfile`, `isProfile_discProfile`), so
   `chi_compactSupport_lap` (times `π`) gives a radial `u ∈ C_c^∞(𝔻)`, zero for `|w| ≥ r`, with `Δ̃u = K̃ - K_ε`. The mass of `k_ε` in each disc is at
   least that of `K̃` (`K̃ = 0` for `|w|² < 1/4`, all the mass of `k_ε` is in `|w|² ≤ ε² ≤ 1/4`), so `u ≥ 0`; and
   `∫u dm = ∫ Δu |w|² dm ≤ π r²`, because `Δu = (K̃-K_ε)/(1-|w|²)²` and `K̃/(1-|w|²)²` has `dm`-mass `π`. By (∗) and the invariance of `λ`,
   `|φ'(z) - (φ∗K_ε)(z)| = |∫ L (u∘φ_z) dλ| ≤ M ∫u dλ ≤ M r²/(1-r²)² =: C`, for all `z ∈ 𝔻` and all `ε`.
   As `ε → 0`, `(φ∗K_ε)(z) → φ(z)` at every Lebesgue point `z`: the kernels `ζ ↦ K_ε(φ_z ζ)(π(1-|ζ|²)²)⁻¹` have integral 1, vanish
   off `|ζ-z| ≤ 2ε`, and are `≤ C_z/ε²` (the plateau `ε/2` of `k_ε` is comparable to `ε`). For the Lebesgue points cut `φ` off to a
   compact subset of `𝔻` first, since `φ` is only locally integrable on `𝔻`.
4. **`|φ - φ'| ≤ C` on `𝔻`.** `φ'` is continuous. By the mean value inequality `φ(z) ≤ mean_{Δ(z,ρ)} φ ≤ mean_{Δ(z,ρ)} φ' + C → φ'(z) + C`. If
   `φ(z) < c < φ'(z) - C`, then by upper semicontinuity `φ < c < φ' - C` on a neighbourhood of `z`, against 3.
5. **Conclusion** (as `theorem6`). By 2, `IsDiskThin φ' Γ` with `δ/2`. `t6u_isDiskBFInterpolating_of_thin` applies to `φ'`, and
   `isDiskBFInterpolating_of_abs_sub_le` passes from `φ'` to `φ`. ∎

Continuity of `φ`, the invariance of subharmonicity under `φ_z` and Weyl's lemma are not needed.

**Non-vacuity**: `GoodDiskWeight φ → BddDiskLapWeight φ (invLap φ)` (`GoodDiskWeight.bddDiskLapWeight`).
