# M03 — Local L² estimates for holomorphic functions

**Lean file:** `BerndtssonOrtegaCerda/Complex/LocalEstimates.lean`
**Depends on:** M02. Mathlib:
- `DiffContOnCl.circleAverage` (`Mathlib/Analysis/Complex/MeanValue.lean`): the circle mean of a holomorphic function equals its central value;
- `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` (Cauchy estimate);
- polar coordinates (M02).

**Used by:** M06, M12, M13, M14, M18.

## Mathematics

1. **Sub-mean-value inequality in L²** [used on p. 117 for `|g_j(z_j)|`, and implicitly in the "other inequality is trivial" step].
   Let `g` be holomorphic on `ball a r`. For `0 < s < r`, the function `g²` is holomorphic, so `g(a)² = (1/2π)∫ g(a + s e^{iθ})² dθ`. Hence
   `|g(a)|² ≤ (1/2π) ∫_0^{2π} |g(a + se^{iθ})|² dθ`.
   No Cauchy–Schwarz is needed, since we applied the mean value property to `g²`.
   Multiply by `2πs` and integrate over `s ∈ (0, r)`, using polar coordinates:
   **`πr² |g(a)|² ≤ ∫_{ball a r} |g|² dm`.**
2. **Cauchy-type estimate for the derivative** [p. 117: "by Cauchy's estimate, `sup |g'_j|² e^{-φ(z_j)} ≤ C ∫_{|z − z_j|<1} |g_j|² e^{-φ(z_j)}`"].
   Let `g` be holomorphic on `ball a R` and `z ∈ ball a (R/2)`.
   - The circle `|w − z| = R/4` lies in `ball a (3R/4)`.
   - For `w` on that circle, `ball w (R/4) ⊆ ball a R`. So by 1, `|g(w)|² ≤ (16/(πR²)) ∫_{ball a R} |g|²`.
   - Cauchy's estimate gives `|g'(z)| ≤ (4/R) max_{|w−z|=R/4} |g(w)|`.

   Hence **`|g'(z)|² ≤ (256/(πR⁴)) ∫_{ball a R} |g|²`.**
3. **Mean value over discs for harmonic real parts** (needed for Thm 2, `|φ − φ_r| = O(r²)`).
   Let `G` be holomorphic on `ball a R` and `0 < r < R`. Then `∫_{ball a r} Re G dm = πr² Re G(a)`.
   Proof: circle means of `G` equal `G(a)`; integrate in polar coordinates and take real parts.

## Lean statements

```lean
theorem norm_sq_le_lintegral_ball {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball a r)) :
    ENNReal.ofReal (Real.pi * r ^ 2 * ‖g a‖ ^ 2) ≤
      ∫⁻ z in Metric.ball a r, ENNReal.ofReal (‖g z‖ ^ 2)

theorem norm_deriv_sq_le {g : ℂ → ℂ} {a z : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball a R)) (hz : z ∈ Metric.ball a (R / 2)) :
    ENNReal.ofReal (‖deriv g z‖ ^ 2) ≤
      ENNReal.ofReal (256 / (Real.pi * R ^ 4)) *
        ∫⁻ w in Metric.ball a R, ENNReal.ofReal (‖g w‖ ^ 2)

theorem integral_re_ball {G : ℂ → ℂ} {a : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hG : DifferentiableOn ℂ G (Metric.ball a R)) :
    ∫ z in Metric.ball a r, (G z).re = Real.pi * r ^ 2 * (G a).re
```

## Notes

* For 1 with only the open ball: prove it for `s < r` with `DiffContOnCl` on `ball a s`, then let `s ↑ r` by monotone convergence. Alternatively, integrate the circle inequality over `s ∈ (0, r)` directly; for each `s < r` the closed disc lies inside the open ball.
