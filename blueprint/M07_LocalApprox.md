# M07 — Local holomorphic approximation of the weight (substitute for the Riesz decomposition)

**Lean file:** `BerndtssonOrtegaCerda/Complex/LocalApprox.lean`
**Depends on:** M01, M05, M06. Mathlib:
- `DifferentiableOn.isExactOn_ball` (`Mathlib/Analysis/Complex/HasPrimitives.lean`): holomorphic functions on discs have primitives;
- `exists_smooth_tsupport_subset` / `ContDiffBump`;
- `Convex.norm_image_sub_le_of_norm_fderiv_le` (mean value inequality).

**Used by:** M12 (p. 116–117: `g_j = h e^{-G_j}`), M13 (p. 114: `f_j = c_j e^{G_j}`), M14, M18 (after a Möbius change of variables).

## Statement in the paper

[p. 114] "For each j we apply the Riesz decomposition formula in a disk `Δ_j` of radius `ε₀` and center `z_j`. Write `φ = h_j + G[Δφ]` where `h_j` is harmonic and `G[Δφ]` is a Green potential. Write `h_j = 2Re H_j`, …, `G_j = H_j − H_j(z_j)`. Then `G_j` is a holomorphic function satisfying `G_j(z_j) = 0` and `|φ − φ(z_j) − 2Re G_j| ≤ C` in `Δ_j`."

The constant `C` must depend only on `sup |Δφ|` and the radius. The paper leaves this implicit; it holds because the Green potential of a bounded density on a disc of radius `R` is `O(R²)`.

## Our statement

**Claim.** Let `0 < R < R'` and `φ ∈ C²(B(a, R'))` with `|Δφ| ≤ M` on `B(a,R')`. Then there is `G` holomorphic on `B(a, R)` with `G(a) = 0` and
`|φ(z) − φ(a) − 2 Re G(z)| ≤ 16 M R R'` for `z ∈ B(a, R)`.

The typical uses:
- `R' = 2R` (plane), with constant `32 M R²`;
- `R' = (1 + R)/2 < 1` in the disc after a Möbius change of variables (M18, M19).

## Proof

Fix radii `R < R₁ < R₂ < R'`, e.g. `R₁ = R + (R'−R)/3` and `R₂ = R + 2(R'−R)/3`.

1. **Cut-off.** Choose `χ ∈ C^∞_c(ℂ)` with `0 ≤ χ ≤ 1`, `χ = 1` on `closedBall a R₁` and `tsupport χ ⊆ closedBall a R₂` (Mathlib `ContDiffBump` with `rIn = R₁`, `rOut = R₂`). Let `f := χ · lap φ`, extended by `0`. It is continuous with compact support and `|f| ≤ M`.
2. **Bounded ∂̄-primitive of `Δφ`.** Let `T := C[f]` (M05).
   - `T` is continuous and `IsWeakDbarSol univ T f`.
   - For `w ∈ B(a, R)`: `tsupport f ⊆ closedBall a R₂ ⊆ closedBall w (R + R₂)`. M05.3, applied with centre `c = w` and radius `R + R₂ ≤ 2R'`, gives `|T(w)| ≤ 4M(R + R₂) ≤ 8 M R'`.
3. **A holomorphic function.** Let `K := dz (cplx φ) − T` on `B(a, R₁)`.
   - `dz (cplx φ)` is `C¹` on `B(a,R')`. By (W12), `IsWeakDbarSol B(a,R') (dz φ) (dbar dz φ)`, and `dbar (dz (cplx φ)) = lap φ` by (W8).
   - Hence `K` is weakly `∂̄`-closed on `B(a, R₁)`, because `lap φ − f = 0` there (`χ = 1`).
   - `K` is continuous, so by M06 it is holomorphic on `B(a, R₁)`.
4. **Primitive.** By `DifferentiableOn.isExactOn_ball` there is `G` holomorphic on `B(a, R₁)` with `G' = K`. Normalise `G(a) = 0`.
5. **Estimate.** Let `F := φ − 2 Re G` (real). For `z ∈ B(a,R)` and `w ∈ ℂ`, by (W6):
   `DF(z) w = 2 Re(dz φ(z) w) − 2 Re(G'(z) w) = 2 Re(T(z) w)`.
   So `‖DF(z)‖ ≤ 2|T(z)| ≤ 16 M R'`. The mean value inequality on the convex ball gives
   `|F(z) − F(a)| ≤ 16 M R' |z − a| ≤ 16 M R R'`.
   Since `F(a) = φ(a)`, we are done. ∎

## Lean statement

```lean
theorem exists_local_holo_approx {φ : ℂ → ℝ} {a : ℂ} {R R' M : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hφ : ContDiffOn ℝ 2 φ (Metric.ball a R'))
    (hM : ∀ z ∈ Metric.ball a R', |lap φ z| ≤ M) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball a R) ∧ G a = 0 ∧
      ∀ z ∈ Metric.ball a R, |φ z - φ a - 2 * (G z).re| ≤ 16 * M * R * R'
```

## Corollaries used later

```lean
/-- Local Bergman inequality for weighted norms [p. 117, "the other inequality is trivial"]. -/
theorem norm_sq_mul_exp_le {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiff ℝ 2 φ) (hM : ∀ z, |lap φ z| ≤ M)
    {h : ℂ → ℂ} (hh : Differentiable ℂ h) {a : ℂ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ENNReal.ofReal (Real.pi * s ^ 2 * (‖h a‖ ^ 2 * Real.exp (-φ a))) ≤
      ENNReal.ofReal (Real.exp (64 * M)) *
        ∫⁻ z in Metric.ball a s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))
```

Proof:
- Take `G` on `B(a,1)` (from the claim with `R = 1`, `R' = 2`) and set `g = h e^{-G}`, so `g(a) = h(a)`.
- `|g|² = |h|² e^{-2Re G} ≤ |h|² e^{-φ} e^{φ(a)} e^{32M}`.
- Apply M03.1 to `g` on `B(a, s)`.
- The constant `e^{64M}` leaves room for slack.

## Notes from the independent review

* In step 2 one may apply M05.3 with centre `a` and radius `R₂` (allowed, since `w ∈ B(a,R) ⊆ closedBall a R₂`). This gives `|T| ≤ 4MR₂ < 4MR'` and the constant `8MRR'`. The stated `16MRR'` remains true; keep it.
* Use `IsWeakDbarSol.congr` (M06) to replace the right-hand side `lap φ − χ lap φ` by `0` on `B(a, R₁)`.
