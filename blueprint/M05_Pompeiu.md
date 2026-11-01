# M05 — Cauchy–Pompeiu formula and the Cauchy transform

**Lean file:** `BerndtssonOrtegaCerda/Complex/Pompeiu.lean`
**Depends on:** M01, M02. Mathlib:
- `circleMap` and `circleAverage`;
- `Complex.integral_comp_polarCoord_symm`;
- differentiation under the integral sign: `hasDerivAt_integral_of_dominated_loc_of_deriv_le`;
- `intervalIntegral.integral_eq_sub_of_hasDerivAt` (FTC);
- `MeasureTheory.integral_integral_swap` (Fubini);
- convolution: `MeasureTheory.convolution`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.continuous_convolution_left`, `HasCompactSupport.hasFDerivAt_convolution_left`.

**Used by:** M06 (Weyl), M07 (local approximation).

## Definition

```lean
/-- Cauchy transform `C[f](w) = (1/π) ∫ f(z)/(w − z) dm(z)`. -/
def cauchyTransform (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (1 / Real.pi : ℂ) * ∫ z, f z / (w - z)
```
Equivalently, `C[f] = f ⋆ k` with `k(z) = 1/(πz)`, which is locally integrable by M02. The fundamental fact is `∂̄ C[f] = f`.

## Mathematics

### 1. Cauchy–Pompeiu for test functions

**Claim.** If `α ∈ C¹_c(ℂ)`, then for every `w`,
`α(w) = (1/π) ∫ ∂̄α(z)/(w − z) dm(z) = C[∂̄α](w)`.

*Proof.*

**Step 1 (circle means).** Fix `w` and let `A(s) = (1/2π) ∫_0^{2π} α(w + s e^{iθ}) dθ` for `s ≥ 0`. Then `A(0) = α(w)`, and `A(s) = 0` for `s ≥ R`, where `supp α ⊆ ball w R`.

**Step 2 (derivative of A).** Differentiating under the integral sign (`α ∈ C¹`, compact domain):
`A'(s) = (1/2π) ∫ Dα(w + se^{iθ})(e^{iθ}) dθ`.

**Step 3 (polar identity).** With `ζ = w + se^{iθ}` and (W1):
- `Dα(ζ)(e^{iθ}) = ∂α e^{iθ} + ∂̄α e^{-iθ}`;
- `∂_θ[α(w + se^{iθ})] = Dα(ζ)(i s e^{iθ}) = i s (∂α e^{iθ} − ∂̄α e^{-iθ})`.

So `Dα(ζ)(e^{iθ}) − (1/(is)) ∂_θ[α(w+se^{iθ})] = 2 ∂̄α(ζ) e^{-iθ}`. Integrating over `θ ∈ [0, 2π]`, the `∂_θ` term vanishes by periodicity. Hence for `s > 0`:
`A'(s) = (1/π) ∫_0^{2π} ∂̄α(w + se^{iθ}) e^{-iθ} dθ`.

**Step 4 (FTC).** By FTC on `[0, R]`: `∫_0^R A'(s) ds = A(R) − A(0) = −α(w)`.

**Step 5 (back to the plane).** In polar coordinates around `w`, `1/(z − w) = e^{-iθ}/s` and `dm = s ds dθ`. Hence
`∫ ∂̄α(z)/(z − w) dm(z) = ∫_0^R ∫_0^{2π} ∂̄α(w+se^{iθ}) e^{-iθ} dθ ds = π ∫_0^R A'(s) ds = −π α(w)`.
So `α(w) = −(1/π)∫ ∂̄α/(z−w) = (1/π) ∫ ∂̄α/(w−z)`. ∎

Lean notes:
- Steps 1–4 are 1-D statements about `s ↦ circleAverage α w s`. Mathlib's `circleAverage` may already have derivative lemmas; otherwise prove `HasDerivAt` with `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
- The vanishing of `∫_0^{2π} ∂_θ(...)` is `intervalIntegral.integral_deriv_eq_sub` combined with periodicity of `circleMap`.
- Step 5 is `Complex.integral_comp_polarCoord_symm`, translated by `w`.

### 2. Weak equation for the Cauchy transform

**Claim.** Let `f` be continuous with compact support. Then `∫ C[f](w) ∂̄α(w) dm(w) = −∫ f α` for every `α ∈ C^∞_c`. That is, `IsWeakDbarSol univ (C f) f`.

*Proof.* By Fubini:
`∫_w C[f](w) ∂̄α(w) = (1/π) ∫_z f(z) ∫_w ∂̄α(w)/(w − z) dm(w) dm(z) = ∫_z f(z)(−α(z))`.
The inner integral is `−π α(z)` by part 1. Fubini is justified because `|f(z)| |∂̄α(w)| / |w − z|` is integrable on `ℂ×ℂ`: both factors are bounded with compact support, and `∫_{K} |w − z|⁻¹ dm(w) ≤ C_K` uniformly in `z` (M02). Local integrability of `C f` follows from part 3 (continuity). ∎

### 3. Continuity and a uniform bound

- `C[f] = f ⋆ k` with `f` continuous of compact support and `k ∈ L¹_loc`. So `C[f]` is continuous (`HasCompactSupport.continuous_convolution_left`).
- **Bound.** Suppose `|f| ≤ M`, `tsupport f ⊆ closedBall c R` and `w ∈ closedBall c R`. Then `|C[f](w)| ≤ (M/π) ∫_{closedBall c R} |w − z|⁻¹ ≤ (M/π)·4πR = 4MR`, by M02.3.

### 4. Smoothness on test functions

If `β ∈ C^∞_c`, then `C[β] = β ⋆ k` is `C^∞` (`HasCompactSupport.contDiff_convolution_left`). Its derivative is `(Dβ) ⋆ k`, so `∂̄ C[β] = C[∂̄β] = β` by part 1.

### 5. Holomorphy off the support

If `f` is integrable with compact support `S` and `U` is open with `U ∩ S = ∅`, then `C[f]` is holomorphic on `U`. Differentiate `w ↦ f(z)/(w − z)` under the integral sign: for `w` in a compact subset of `U`, `|w − z|` is bounded below on `S`.

## Lean statements

```lean
theorem pompeiu {α : ℂ → ℂ} (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (w : ℂ) :
    cauchyTransform (dbar α) w = α w

theorem continuous_cauchyTransform {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (cauchyTransform f)

theorem norm_cauchyTransform_le {f : ℂ → ℂ} {M R : ℝ} {c w : ℂ} (hf : Continuous f)
    (hM : ∀ z, ‖f z‖ ≤ M) (hsupp : tsupport f ⊆ Metric.closedBall c R)
    (hw : w ∈ Metric.closedBall c R) :
    ‖cauchyTransform f w‖ ≤ 4 * M * R

theorem isWeakDbarSol_cauchyTransform {f : ℂ → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    IsWeakDbarSol Set.univ (cauchyTransform f) f

theorem contDiff_cauchyTransform {β : ℂ → ℂ} (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    (hc : HasCompactSupport β) :
    ContDiff ℝ (⊤ : ℕ∞) (cauchyTransform β)

theorem dbar_cauchyTransform {β : ℂ → ℂ} (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hc : HasCompactSupport β)
    (w : ℂ) : dbar (cauchyTransform β) w = β w

theorem differentiableOn_cauchyTransform {f : ℂ → ℂ} (hf : Integrable f)
    (hc : HasCompactSupport f) {U : Set ℂ} (hU : IsOpen U) (hdisj : Disjoint (tsupport f) U) :
    DifferentiableOn ℂ (cauchyTransform f) U
```

## Notes from the independent review (Lean route)

* **Pompeiu without differentiating under the integral.** For each fixed `θ`, apply FTC in `s` to `s ↦ α(w + s e^{iθ})` on `[0,R]`. Swap the order of integration (continuous integrand on a compact rectangle). Then use the Step 3 identity for `s > 0` and periodicity in `θ`.
* `Complex.integral_comp_polarCoord_symm` uses `θ ∈ Ioo (−π) π`, while `circleMap` uses `[0, 2π]`. Bridge with `Function.Periodic.intervalIntegral_add_eq`.
* The interval-integral version of differentiation under the integral sign is `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
* **M05.4.** Write `C[β] = β ⋆[ContinuousLinearMap.mul ℝ ℂ] k` with `k z = (π z)⁻¹`. `HasCompactSupport.hasFDerivAt_convolution_left` returns `(fderiv ℝ β ⋆[L.precompL ℂ] k) x₀`; a small lemma evaluating this at `v` gives `C[Dβ·v]`. Local integrability of `k`: `locallyIntegrable_of_norm_le_rpow`, or M02.
