# M02 — Integrals in polar coordinates

**Lean file:** `BerndtssonOrtegaCerda/Calculus/Polar.lean`
**Depends on:** Mathlib.
- `Complex.lintegral_comp_polarCoord_symm` and `Complex.integral_comp_polarCoord_symm` (`Mathlib/Analysis/SpecialFunctions/PolarCoord.lean`);
- `Complex.volume_ball` (or the `EuclideanSpace` version through `Complex.measurableEquivRealProd`);
- the change of variables `t = s²` (`MeasureTheory.integral_comp_mul_deriv_Ioi`, or `lintegral_comp_...`).

**Used by:** M03, M05, M06, M10, M12, M13, M15.

## Mathematics

1. **Radial integrals.** In polar coordinates `z = s e^{iθ}` we have `dm = s ds dθ`. Hence, for measurable `F ≥ 0`,
   `∫_ℂ F(|z|²) dm(z) = 2π ∫_0^∞ F(s²) s ds = π ∫_0^∞ F(t) dt`.
   The same holds for `F` integrable on `(0,∞)` (Bochner version). By translation, `∫ F(|z − a|²) dm(z) = π ∫_0^∞ F`.
2. **Area of discs.** `m(ball a r) = πr²`. Mathlib may already have this as `Complex.volume_ball`; otherwise it follows from 1 with `F = 1_{[0,r²)}`.
3. **The Cauchy kernel is locally integrable.**
   `∫_{ball a R} |z − a|⁻¹ dm = 2π ∫_0^R s⁻¹ s ds = 2πR`.
   Hence `z ↦ (z − a)⁻¹` is integrable on every ball. Since `|·|⁻¹` is radially decreasing, `∫_K |z − w|⁻¹ dm(z) ≤ ∫_{ball w ρ} |z − w|⁻¹ = 2πρ` whenever `m(K) ≤ πρ²`. We only use the simpler bound `∫_{ball c R} |z − w|⁻¹ dm(z) ≤ ∫_{ball w (2R)} |z−w|⁻¹ = 4πR` for `w ∈ closedBall c R`.
4. **`|z|⁻²` is not integrable at 0.**
   `∫_{ball a R} |z − a|⁻² dm = 2π ∫_0^R s⁻¹ ds = ∞`.
   This is the fact behind "U(z_j) = 0 since `e^{-ψ} ∼ 1/|z − z_j|²`" [p. 115].

## Lean statements

```lean
theorem lintegral_comp_normSq_sub (a : ℂ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : ℂ, F (‖z - a‖ ^ 2) = ENNReal.ofReal Real.pi * ∫⁻ t in Set.Ioi (0 : ℝ), F t

theorem integral_comp_normSq_sub (a : ℂ) {F : ℝ → ℝ} (hF : IntegrableOn F (Set.Ioi 0)) :
    ∫ z : ℂ, F (‖z - a‖ ^ 2) = Real.pi * ∫ t in Set.Ioi (0 : ℝ), F t

theorem integrable_comp_normSq_sub (a : ℂ) {F : ℝ → ℝ} (hF : IntegrableOn F (Set.Ioi 0)) :
    Integrable (fun z : ℂ ↦ F (‖z - a‖ ^ 2))

theorem volume_ball_complex (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball a r) = ENNReal.ofReal (Real.pi * r ^ 2)

theorem lintegral_inv_norm_sub_ball (a : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ z in Metric.ball a R, ENNReal.ofReal ‖z - a‖⁻¹ = ENNReal.ofReal (2 * Real.pi * R)

theorem integrableOn_inv_sub_ball (a : ℂ) (R : ℝ) :
    IntegrableOn (fun z : ℂ ↦ (z - a)⁻¹) (Metric.ball a R)

theorem locallyIntegrable_inv_sub (a : ℂ) : LocallyIntegrable (fun z : ℂ ↦ (z - a)⁻¹)

theorem lintegral_inv_norm_sub_le {c w : ℂ} {R : ℝ} (hw : w ∈ Metric.closedBall c R) :
    ∫⁻ z in Metric.closedBall c R, ENNReal.ofReal ‖z - w‖⁻¹ ≤
      ENNReal.ofReal (4 * Real.pi * R)

theorem lintegral_inv_normSq_sub_ball_eq_top (a : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in Metric.ball a R, ENNReal.ofReal (‖z - a‖⁻¹ ^ 2) = ∞
```

## Notes from the independent review

* Simpler radial route: `integral_fun_norm_addHaar` and `integrableOn_fun_norm_addHaar` (`HaarToSphere.lean`) give `∫ f(‖x‖) = 2·π·∫ y f(y)` in dimension 2 directly.
* `Complex.volume_ball : volume (ball a r) = .ofReal r ^ 2 * NNReal.pi`. Our statement adds `0 ≤ r` (false for `r < 0` otherwise).
* `locallyIntegrable_of_norm_le_rpow` gives local integrability of `1/z`.
* **Area versus circle averages** (needed in M03 and M05; not in Mathlib): prove `∫_{ball c r} f dm = ∫₀ʳ 2π s · circleAverage f c s ds` for `f` integrable on the ball.
