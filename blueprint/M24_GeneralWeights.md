# M24 — Theorems 1, 2 and 5 for general subharmonic weights with bounded Laplacian

The paper (p. 112) allows every subharmonic `φ` on `ℂ` whose Laplacian (in the sense of distributions) is
bounded. M12–M14 and M20 prove the theorems for `φ ∈ C²` (`GoodWeight`). This module removes `C²`.

## 1. Definitions (in `Defs.lean`)

* `IsSubharmonic φ`, for `φ : ℂ → ℝ`: upper semicontinuous, locally integrable, and
  `φ(z) ≤ (πr²)⁻¹ ∫_{Δ(z,r)} φ dm` for all `z` and all `r > 0`. This is the classical definition for functions
  that do not take the value `-∞`. (A subharmonic function with bounded Laplacian is finite everywhere, so
  taking real values loses nothing.) Local integrability is automatic for subharmonic functions `≢ -∞`; it is
  a field so that the integral cannot be Lean's junk value `0`.
* `HasWeakLap φ Λ`: `φ, Λ ∈ L¹_loc` and `∫ φ Δχ = ∫ Λ χ` for every real `χ ∈ C_c^∞(ℂ)`, `Δ = ∂²/∂z∂z̄`.
* `BddLapWeight φ Λ`: `φ` subharmonic, `HasWeakLap φ Λ`, and `0 ≤ Λ ≤ M` a.e. for some `M`.
  (`0 ≤ Λ` a.e. follows from subharmonicity; stating it is harmless.) `Λ` is determined by `φ` up to null sets.
* Pointwise conditions (Theorem 1). `Δφ ∈ L^∞` is a class of functions up to null sets, so "for all `z`" can
  only mean "for almost all `z`" or "for all `z`, for some representative". The second implies
  the first with the same `r, δ`. Conversely, by the inclusions of §3, an a.e. condition with `(r, δ)` gives, for
  **every** `z` and small `s`, `n(z,r+s)/r² ≥ Λ*(z) + δ` (dense) and `n(z,r-s)/r² ≤ Λ_*(z) - δ` (thin), where `Λ*, Λ_*`
  are the ess. limsup and liminf of `Λ` at `z`. As `Λ_* ≤ Λ ≤ Λ*` a.e., the functions `max(Λ, Λ_*)` (thin) and `min(Λ, Λ*)`
  (dense) are representatives of `Δφ`, and the condition holds for them at all `z`, after changing `r` and `δ`.
  The a.e. condition is the weakest hypothesis, so it gives the strongest theorem.
  - `IsThinAE Λ Γ`: `∃ r > 0, ∃ δ > 0`, for a.e. `z`: `n(Γ ∩ Δ(z,r))/r² < Λ(z) - δ`.
  - `IsDenseAE Λ Γ`: `∃ r > 0, ∃ δ > 0`, for a.e. `z`: `n(Γ ∩ Δ(z,r))/r² > Λ(z) + δ`.
  For `φ ∈ C²` and `Λ = lap φ`, `IsThin φ Γ → IsThinAE (lap φ) Γ` trivially.
* Averaged conditions (Theorems 2, 5). `A(z) = (πr²)⁻¹ ∫_{Δ(z,r)} Λ` does not depend on the representative; the
  condition is for all `z`, as in the paper: `IsThinMean Λ Γ`, `IsDenseMean Λ Γ`.

## 2. The mollified weight

`k_s = kernel (s²/4) (s²)`: smooth, `≥ 0`, radial, `∫ k_s = 1`, zero for `|u| ≥ s` (M10).
`φ_s = φ ∗ k_s`. Let `0 ≤ Λ ≤ M` a.e.

**L1.** Let `0 < s'` and `s' ≤ s/2`. Then `|φ_s(z) - φ_{s'}(z)| ≤ M s²` for all `z`.
*Proof.* There is `χ ∈ C_c^∞`, `χ ≥ 0`, with `Δχ = k_s - k_{s'}` (difference of the radial potentials of the two
profiles). `χ ≥ 0` because `k_s` is constant on `|u| ≤ s/2`, with mass constant `≥ s²/4 ≥ s'²`, so the mass of `k_{s'}` in
each disc `Δ(0,t)` is at least that of `k_s` (`massFn_planeProfile_le`). With `χ_z(w) = χ(w - z)` the definition of the
weak Laplacian gives `φ_s(z) - φ_{s'}(z) = ∫ Λ χ_z ∈ [0, M ∫ χ]`. The same identity for the smooth function `|w|²`,
whose Laplacian is `1`, at `z = 0` gives `∫ χ = ∫ |w|² (k_s - k_{s'}) ≤ s²`. ∎

**L2.** `φ` is continuous and `|φ_s(z) - φ(z)| ≤ M s²` for all `z`.
*Proof.* `φ_{s_n}`, `s_n = 2^{-n}`, are continuous and by L1 uniformly Cauchy: `φ_{s_n} → g` uniformly, `g`
continuous. At every Lebesgue point of `φ`, `φ_{s_n}(z) → φ(z)`, because `k_s ≤ 4/(πs²)`. So `φ = g` a.e. and the disc
averages of `φ` and `g` agree. Then `φ(z) ≤ avg_r φ(z) = avg_r g(z) → g(z)`. If `φ(z) < c`, then `φ < c` near `z`, so
`g(z) = lim avg_r φ(z) ≤ c`; hence `g(z) ≤ φ(z)`. So `φ = g`. Let `s' → 0` in L1. ∎

**L3.** `φ_s ∈ C^∞` and `Δφ_s(z) = ∫ k_s(z - w) Λ(w) dm(w) ∈ [0, M]`. So `φ_s` is a `GoodWeight`.

## 3. The densities

`n(z,r) = n(Γ ∩ Δ(z,r))`, finite because `Γ` is separated. For `|w - z| < s < r`:
`n(z, r - s) ≤ n(w, r) ≤ n(z, r + s)` (discs contained in each other; no condition on the borders).

**L4 (thin).** Let `F` be a.e. measurable, `0 ≤ F ≤ M` a.e. (so `M ≥ 0`), `n(w,r)/r² < F(w) - δ` for a.e. `w`. There are `s > 0` and
`ρ > 0`, depending only on `r, δ, M`, `s < r`, with `n(z,ρ)/ρ² < (k_s ∗ F)(z) - δ/2` for **all** `z`.
*Proof.* Integrate against `k_s(z - w) dw`: `n(z, r-s)/r² ≤ (k_s ∗ F)(z) - δ`. Put `ρ = r - s`. Then
`n(z,ρ)/ρ² - n(z,ρ)/r² = (r²/ρ² - 1) n(z,ρ)/r² ≤ (r²/ρ² - 1) M < δ/2` for small `s`. ∎

**L5 (dense).** If `n(w,r)/r² > F(w) + δ` for a.e. `w`, there are `s, ρ` with `n(z,ρ)/ρ² > (k_s ∗ F)(z) + δ/2` for all `z`.
*Proof.* `ρ = r + s`: `(k_s ∗ F)(z) + δ ≤ n(z,ρ)/r²`, so `n(z,ρ)/ρ² ≥ (r²/ρ²)((k_s ∗ F)(z) + δ)
≥ (k_s ∗ F)(z) + δ - (1 - r²/ρ²)(M + δ)`. Take `s` small. ∎

## 4. The theorems

**Theorem 1.** L4/L5 with `F = Λ`: `Γ` is thin/dense, in the sense of the `C²` theorem, for `φ_s` (L3). By `theorem1a`,
`theorem1b` it is interpolating/sampling for `F²_{φ_s}`. By L2 `φ - φ_s` is bounded, and both properties are
stable under bounded perturbations of the weight (M14).

**Theorems 2 and 5.** `A = avg_r Λ` is measurable, `0 ≤ A ≤ M`. L4/L5 with `F = A` give `s, ρ`. By Fubini
`k_s ∗ A = avg_r (k_s ∗ Λ) = avg_r Δφ_s = Δ((φ_s)_r)`, with `(φ_s)_r = phiAvg φ_s r`. This is the weight `φ_r` of the paper's
proof of Theorem 2 (p. 112), mollified. It is a `GoodWeight` (M14), `Γ` is thin/dense for it with radius `ρ`, and
`|(φ_s)_r - φ| ≤ 128 M r² + M s²`. Conclude as above, with `t5_of_isThin` for Theorem 5.

## 5. The class contains the `C²` weights

If `φ ∈ C²`, `0 ≤ Δφ ≤ M`, then `BddLapWeight φ (lap φ)`. The weak Laplacian is Green's formula (M01). For the mean value
inequality, use L1 with a kernel `k_{a,r²}`, `a < r²`, in place of `k_s`: `φ(z) ≤ ∫ φ k_{a,r²}(z - ·)`, by continuity of `φ` at `z`.
Add a constant to make `φ ≥ 0` on `Δ(z,r)`; as `k_{a,r²} ≤ (πa)⁻¹` there and `0` outside, `φ(z) ≤ (πa)⁻¹ ∫_{Δ(z,r)} φ`. Let `a → r²`.
