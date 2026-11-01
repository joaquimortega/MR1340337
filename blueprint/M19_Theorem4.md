# M19 — Theorem 4: averaged conditions in the disc

**Lean file:** `BerndtssonOrtegaCerda/Disc/Theorem4.lean`
**Depends on:** M03, M07, M15 (G4, G8), M17 (smooth kernels, `L¹(λ)` approximation), M18.
**Used by:** Main.

## Paper [p. 120]

"The proof of Theorem 4 follows the same pattern as the proof of Theorem 2. Notice that `Δ̃(φ∗ξ_r) = (Δ̃φ ∗ ξ_r)` since `Δ̃(φ(ϕ)) = (Δ̃φ)∘ϕ`, for any `ϕ ∈ Aut(𝔻)`."

## Difficulty, and our route

`φ∗ξ_r` is in fact `C²` when `φ` is: write it as `∫ ξ_r(η) φ(φ_z η) dλ(η)`, and note that `(z,η) ↦ φ_z(η)` is real-analytic. (An earlier version of this file wrongly claimed otherwise.) But the paper's one-line justification of `Δ̃(φ∗ξ_r) = Δ̃φ∗ξ_r` hides a non-trivial commutation argument:
- `φ_z(ζ)` is not holomorphic in `z`;
- one has to move `Δ̃` onto the kernel and use self-adjointness of `Δ̃` with respect to `λ`.

The commutation is cleanest for smooth compactly supported kernels, so we avoid the sharp kernel. (Alternative: use `φ' = φ∗ξ_r` directly, with the identity obtained from the smooth case by an `L¹(λ)` limit.) Let `K̃` be the smooth kernel of M17, chosen with `‖ξ_r − K̃‖_{L¹(λ)}` small, and let `φ' := φ ∗ K̃` (invariant convolution).

1. **`φ'(z) = ∫_𝔻 K̃(φ_z w) φ(w) dλ(w) = ∫_𝔻 K̃(w) φ(φ_z w) dλ(w)`** (G8, and `φ_z ∘ φ_z = id`).
2. **Regularity.**
   - `φ' ∈ C²(𝔻)`: differentiate the first form under the integral sign. `z ↦ K̃(φ_z w) = k(|φ_w(z)|²)` is smooth, and for `z` in a compact subset of `𝔻` the integrand vanishes unless `w` is in a compact subset (ρ-ball).
   - `invLap φ'(z) = ∫ (Δ̃K̃)(φ_w z) φ(w) dλ(w)`, by G4 applied to `u = K̃`, `F = φ_w`.
3. **Self-adjointness.** With `w = φ_z(ζ)`:
   `∫ (Δ̃K̃)(φ_w z) φ(w) dλ(w) = ∫ (Δ̃K̃)(ζ) φ(φ_z ζ) dλ(ζ)`.
   Here `|φ_{φ_z ζ}(z)| = |ζ|` (G5) and `Δ̃K̃` is radial. Then
   `= ∫ K̃(ζ) Δ̃_ζ[φ(φ_z ζ)] dλ(ζ)`.
   This is Green (W13) for the compactly supported `K̃`: `∫ Δ̃u · v dλ = π⁻¹∫ lap u · v dm`. Then
   `= ∫ K̃(ζ) (Δ̃φ)(φ_z ζ) dλ(ζ) = ((Δ̃φ)∗K̃)(z)`, by G4.
4. **Boundedness of `φ − φ'`.** Use the local approximation of `u = φ∘φ_z` on `ball 0 R` (`R` beyond `supp K̃`, `R' = (1+R)/2`). Then `|φ(φ_z ζ) − φ(z) − 2Re G̃(ζ)| ≤ C`, and `∫ K̃(ζ) Re G̃(ζ) dλ(ζ) = Re G̃(0) ∫ K̃ dλ = 0`: `K̃` is radial and circle means of `Re G̃` equal `Re G̃(0)` (M03-style). Hence `|φ' − φ| ≤ C`.
5. **Transfer of the hypothesis.** With `0 ≤ invLap φ ≤ M`:
   `|(Δ̃φ)∗K̃ − (Δ̃φ)∗ξ_r| ≤ M ‖K̃ − ξ_r‖_{L¹(λ)} ≤ δ/2`.
   - Thin case: `ν∗ξ_r < invLap φ' − δ/2`, i.e. `IsDiskThin φ' Γ`. Dense case similar.
   - `GoodDiskWeight φ'` holds: `C²`, `invLap φ' = (Δ̃φ)∗K̃ ∈ [0, M]`.
6. **Conclusion.** Theorem 3 for `φ'`, then transfer through `|φ − φ'| ≤ C`. This is the disc analogue of M14.4. ∎

## Lean statements

```lean
/-- Invariant convolution with a (smooth) radial kernel. -/
def invConv (f : ℂ → ℝ) (K : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ ζ in 𝔻, K (mobius z ζ) * f ζ * invDensity ζ
theorem isDiskSampling_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K) (h : IsDiskSampling φ' Γ) : IsDiskSampling φ Γ
theorem isDiskInterpolating_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K) (h : IsDiskInterpolating φ' Γ) :
    IsDiskInterpolating φ Γ
/-- **Theorem 4(a).** -/
theorem theorem4a (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (ht : IsDiskThinAvg φ Γ) : IsDiskInterpolating φ Γ
/-- **Theorem 4(b).** -/
theorem theorem4b (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (hd : IsDiskDenseAvg φ Γ) : IsDiskSampling φ Γ
```
