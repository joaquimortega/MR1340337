# M14 — Theorem 2: averaged density conditions in ℂ

**Lean file:** `BerndtssonOrtegaCerda/Plane/Averaged.lean`
**Depends on:** M01, M02, M03 (`integral_re_ball`), M07, M12 (`theorem1b`), M13 (`theorem1a`). Mathlib: differentiation under the integral sign (`hasFDerivAt_integral_of_dominated_of_fderiv_le`), or convolution with compact-support smooth functions after localization.
**Used by:** Main.

## Paper [p. 112–113]

"Let `χ_r = (1/πr²) χ_{Δ(0,r)}` and `φ_r = φ∗χ_r` … φ_r is again subharmonic, and the conditions mean precisely that Γ is thin (or dense) with respect to `Δφ_r`. From Theorem 1 we conclude that Γ is interpolating (sampling) for `F²_{φ_r}`. But it is easily seen that, if the laplacian of φ is uniformly bounded, then `φ − φ_r = O(r²)`. Since r is a fixed number, this proves Theorem 2, given Theorem 1."

## Definition

```lean
/-- `φ_r(z) = (πr²)⁻¹ ∫_{|w|<r} φ(z + w) dm(w)`. -/
def phiAvg (φ : ℂ → ℝ) (r : ℝ) (z : ℂ) : ℝ :=
  (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball (0 : ℂ) r, φ (z + w)
```

## Mathematics

1. **Regularity and Laplacian.** If `φ ∈ C²`, then `φ_r ∈ C²` and `lap φ_r(z) = (πr²)⁻¹ ∫_{ball 0 r} lap φ(z + w) = avgLap φ z r`.
   - *Proof:* differentiate twice under the integral sign. The domain `ball 0 r` has finite measure, and on `ball z₀ 1 × ball 0 r` the derivatives of `φ(z + w)` are continuous, hence bounded on the compact closure.
   - The Laplacian is linear and commutes with the integral, and `lap (φ(· + w)) z = lap φ (z + w)`.
2. **Subharmonic, bounded Laplacian.** `0 ≤ lap φ_r ≤ M` (averages). So `GoodWeight φ_r`.
3. **`|φ_r − φ| ≤ 128 M r²`.**
   - M07 at `z` with `R = 2r`, `R' = 4r` gives `G` holomorphic on `ball z (2r)` with `G(z) = 0` and `|φ(z + w) − φ(z) − 2Re G(z + w)| ≤ 128 M r²` for `|w| < 2r`.
   - Average over `ball 0 r`. By M03.3 (`r < 2r`), `(πr²)⁻¹ ∫_{ball z r} Re G = Re G(z) = 0`. Hence `|φ_r(z) − φ(z)| ≤ 128 M r²`.
4. **Invariance of sampling/interpolation under bounded perturbations.** Suppose `|φ − φ'| ≤ K` everywhere. Then `e^{-K} e^{-φ'} ≤ e^{-φ} ≤ e^{K} e^{-φ'}`. Hence:
   - `F²_φ = F²_{φ'}`;
   - `fockNormSq φ ≤ e^K fockNormSq φ'` and `seqNormSq φ ≤ e^K seqNormSq φ'`, and symmetrically.
   - Sampling for `φ'` ⇒ sampling for `φ`, with `A ↦ A e^{-2K}` and `B ↦ B e^{2K}`.
   - Interpolating for `φ'` ⇒ interpolating for `φ`.
5. **Theorem 2.** `IsThinAvg φ Γ` with `(r, δ)` is literally `IsThin φ_r Γ` with the same `(r, δ)`, by 1. Theorem 1(a) for `φ_r` and 4 give `IsInterpolating φ Γ`. Same for (b).

## Lean statements

```lean
theorem contDiff_phiAvg {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 2 (phiAvg φ r)
theorem lap_phiAvg {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    lap (phiAvg φ r) z = avgLap φ z r
theorem goodWeight_phiAvg {φ : ℂ → ℝ} (hφ : GoodWeight φ) {r : ℝ} (hr : 0 < r) :
    GoodWeight (phiAvg φ r)
theorem abs_phiAvg_sub_le {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {M : ℝ} (hM : ∀ z, |lap φ z| ≤ M)
    {r : ℝ} (hr : 0 < r) (z : ℂ) : |phiAvg φ r z - φ z| ≤ 128 * M * r ^ 2
theorem isSampling_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z, |φ z - φ' z| ≤ K) (h : IsSampling φ' Γ) : IsSampling φ Γ
theorem isInterpolating_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z, |φ z - φ' z| ≤ K) (h : IsInterpolating φ' Γ) : IsInterpolating φ Γ
/-- **Theorem 2(a).** -/
theorem theorem2a (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinAvg φ Γ) : IsInterpolating φ Γ
/-- **Theorem 2(b).** -/
theorem theorem2b (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseAvg φ Γ) : IsSampling φ Γ
```

## Remark (generalization for free)

Steps 1–4 show that Thm 2 is equivalent to Thm 1 applied to the smoothed weight. The proof needs only `|Δφ| ≤ M`, not `Δφ ≥ 0`, except to keep `GoodWeight` as stated. See NOTEBOOK for the observation that subharmonicity is never used.

## Notes from the independent review (Lean route for step 1)

`HasCompactSupport.contDiff_convolution_left` needs the `C²` factor to be compactly supported, which `φ` is not. Two options:
- *(Preferred.)* Differentiate under the integral sign twice over the bounded set `ball 0 r` (`hasFDerivAt_integral_of_dominated_of_fderiv_le`), with continuity from `continuous_parametric_integral_of_continuous`.
- Localize: near `z₀`, replace `φ` by `χφ` with `χ = 1` on `ball z₀ (r + 1)`, and use the convolution lemmas.

The constant `128 M r²` could be `64 M r²` with the sharper M07 bound. Keep 128; it is correct.
