# M01 — Wirtinger calculus and integration by parts on ℂ

**Lean file:** `BerndtssonOrtegaCerda/Calculus/Wirtinger.lean`
**Depends on:** M00. Mathlib:
- `fderiv` calculus, including `fderiv_mul`, `fderiv_exp` and `Complex.conjCLE`;
- `ContDiffAt.isSymmSndFDerivAt` (symmetry of second derivatives);
- `laplacian_eq_iteratedFDeriv_complexPlane`;
- `integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable` (integration by parts on finite-dimensional spaces);
- `HasCompactSupport`.

**Used by:** every analytic module.

## 1. Definitions

```lean
/-- `∂f/∂z = ½ (∂f/∂x − i ∂f/∂y)`. -/
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (1 / 2 : ℂ) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)

/-- The complexification of a real function. -/
def cplx (φ : ℂ → ℝ) : ℂ → ℂ := fun z ↦ (φ z : ℂ)
```
`dbar` is defined in M00.

## 2. Mathematics

Let `L = Df(z) : ℂ →L[ℝ] ℂ`. Every real-linear map `ℂ → ℂ` can be written uniquely as
`L w = A w + B w̄`, with `A = ½(L1 − iL(i))` and `B = ½(L1 + iL(i))`. Indeed, `L1 = A + B` and `L(i) = i(A − B)`. Hence

**(W1)** `Df(z) w = dz f z · w + dbar f z · w̄`.

Consequences:

- **(W2)** `f` is ℂ-differentiable at `z` ⟺ `f` is ℝ-differentiable and `dbar f z = 0`. Then `dz f z = f'(z)`. Proof: `Df(z)` is ℂ-linear ⟺ `B = 0`. In Lean, a real derivative of the form `w ↦ A w` is the `restrictScalars` of the ℂ-linear map `A • id`, so `HasFDerivAt` upgrades to `HasDerivAt`.
- **(W3) Product rule.** `D(fg) = f Dg + g Df`. Read off the `w` and `w̄` coefficients: `dbar(fg) = f dbar g + g dbar f`, and similarly for `dz`.
- **(W4) Conjugation.** `D(f̄)w = conj(Df w) = conj(dz f) w̄ + conj(dbar f) w`. Hence `dbar f̄ = conj(dz f)` and `dz f̄ = conj(dbar f)`. For a real function `φ`, `cplx φ = conj (cplx φ)`, so `dbar (cplx φ) = conj (dz (cplx φ))`.
- **(W5) Chain rule with exp.** `dbar (exp ∘ F) = exp F · dbar F`.
- **(W6) Real derivative of a real function.** For real `φ`: `Dφ(z) w = Re(D(cplx φ)(z) w) = Re(dz w + conj(dz) w̄) = 2 Re(dz φ · w)`.
- **(W7) Translation.** `dbar (f ∘ (· − a)) z = dbar f (z − a)`, and the same for `dz` and `lap`.
- **(W8) Second order.** Let `f` be `C²` at `z`, with `H = D²f(z)` symmetric. Write `∂_x = D·1` and `∂_y = D·i`. Then:
  - concretely, `4 dz dbar f = (∂_x − i∂_y)(∂_x + i∂_y) f = ∂_xx f + ∂_yy f + i(∂_x∂_y − ∂_y∂_x) f = Δ_std f`, by symmetry;
  - likewise `4 dbar dz f = Δ_std f`.

  For real `φ`, `Δ_std (cplx φ) = cplx (Δ_std φ)`, since the Laplacian commutes with the continuous linear map `ofRealCLM` (Mathlib `ContDiffAt.laplacian_CLM_comp_left`). Hence

  **`dz (dbar (cplx φ)) z = dbar (dz (cplx φ)) z = (lap φ z : ℂ)`.**

  `laplacian_eq_iteratedFDeriv_complexPlane` gives `Δ_std f z = D²f(z)(1,1) + D²f(z)(i,i)`. The derivative of `z ↦ fderiv ℝ f z v` is `w ↦ D²f(z)(w, v)`; this is where `C²` is needed, to differentiate under the fixed vector `v`.
- **(W9) Radial Laplacian.** Let `F : ℝ → ℝ` be `C²` near `t = |z|²`, and set `f(z) = F(|z|²)`.
  - The first derivative is `Df(z)w = F'(t)·2Re(z̄w)`.
  - Then `∂_xx f = 2F' + 4x²F''` and `∂_yy f = 2F' + 4y²F''`.
  - So `Δ_std f = 4F' + 4tF''`.

  Hence **`lap (F ∘ ‖·‖²) z = F'(t) + t F''(t)`**. Equivalently, it is `(t F'(t))'` at `t = |z|²`.

  Corollaries:
  - **`lap (fun z ↦ α‖z‖²) = α`.** Take `F t = αt`. This is the sanity check of the factor 4.
  - **`lap (log ‖·‖²) z = 0` for `z ≠ 0`.** Take `F = log` near `t > 0`: `F' + tF'' = 1/t − t/t² = 0`.
- **(W10) Integral of a derivative.** If `A : ℂ → ℂ` is `C¹` with compact support, then `∫ DA(z)v dz = 0` for every `v`.
  - Proof: apply Mathlib's IBP lemma `integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable` with `f = 1` and `B` = multiplication. Alternatively, use Fubini plus the 1-D FTC on a large box.
  - Hence `∫ dbar A = 0` and `∫ dz A = 0`.
- **(W11) Integration by parts.** Let `u` be `C¹` on an open `Ω ⊇ tsupport α`, with `α ∈ C¹_c`. Then `∫ u · dbar α = −∫ dbar u · α`.
  - Proof: let `χ` be a smooth cut-off equal to 1 on `tsupport α` and supported in `Ω` (Mathlib `exists_smooth_tsupport_subset`).
  - Replace `u` by `χu ∈ C¹_c(ℂ)`; this does not change either side.
  - Apply (W10) to `A = χu·α` together with (W3).
- **(W12) Smooth functions are weak solutions.** If `u ∈ C¹(Ω)`, then `IsWeakDbarSol Ω u (dbar u)`. Local integrability follows from continuity on the open set `Ω`. The identity is (W11).
- **(W13) Green's identity.** For `g ∈ C²_c` and `U ∈ C²` (real), `∫ g · lap U = ∫ lap g · U`.
  - Proof: by (W8), `lap U = Re(dbar(dz U))`.
  - Apply (W11) twice: `∫ g dbar(dz U) = −∫ dbar g · dz U = ∫ dz(dbar g) U`.
  - Take real parts.
- **(W14) The key identity for the sampling proof** (paper p. 115, "Δ log U ≥ −Δψ"). Let `h` be entire, `ψ ∈ C²` real, and `U = |h|² e^{-ψ}`. Then
  `lap U = |h' − h ∂_zψ|² e^{-ψ} − U · lap ψ`.
  - Proof: `U = h · h̄ · e^{-ψ}`, with `dbar h = 0`, `dz h = h'`, `dz h̄ = 0` and `dbar h̄ = conj h'`.
  - `dbar U = h (conj h' − h̄ ∂_z̄ψ) e^{-ψ}`.
  - Then `dz(dbar U) = h' conj(h' − h∂_zψ) e^{-ψ} − h h̄ ψ_{zz̄} e^{-ψ} − h ∂_zψ conj(h' − h ∂_zψ) e^{-ψ}`.
  - This equals `|h' − h∂_zψ|² e^{-ψ} − |h|² lapψ e^{-ψ}`. It uses `conj(∂_z̄ψ) = ∂_zψ` from (W4).

  This *exact identity* makes the paper's appeal to subharmonicity of `log|h|²` unnecessary; see NOTEBOOK.

## 3. Lean statements

```lean
theorem fderiv_apply_eq_dz_dbar {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (w : ℂ) :
    fderiv ℝ f z w = dz f z * w + dbar f z * conj w

theorem differentiableAt_iff_dbar_eq_zero {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔ dbar f z = 0

theorem dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dbar f z = 0

theorem dz_eq_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) : dz f z = deriv f z

theorem dbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w + g w) z = dbar f z + dbar g z

theorem dbar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w - g w) z = dbar f z - dbar g z

theorem dz_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w + g w) z = dz f z + dz g z

theorem dz_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w - g w) z = dz f z - dz g z

theorem dbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w * g w) z = dbar f z * g z + f z * dbar g z

theorem dz_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w * g w) z = dz f z * g z + f z * dz g z

theorem dbar_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ c * f w) z = c * dbar f z

theorem dbar_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ conj (f w)) z = conj (dz f z)

theorem dz_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ conj (f w)) z = conj (dbar f z)

theorem dbar_cplx_eq_conj_dz (φ : ℂ → ℝ) (z : ℂ) : dbar (cplx φ) z = conj (dz (cplx φ) z)

theorem dbar_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dbar f z

theorem fderiv_real_eq_two_re_dz {φ : ℂ → ℝ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z) (w : ℂ) :
    fderiv ℝ φ z w = 2 * (dz (cplx φ) z * w).re

theorem dbar_comp_sub (f : ℂ → ℂ) (a z : ℂ) : dbar (fun w ↦ f (w - a)) z = dbar f (z - a)

theorem dz_comp_sub (f : ℂ → ℂ) (a z : ℂ) : dz (fun w ↦ f (w - a)) z = dz f (z - a)

theorem lap_comp_sub (φ : ℂ → ℝ) (a z : ℂ) : lap (fun w ↦ φ (w - a)) z = lap φ (z - a)

theorem lap_add {φ ψ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    lap (fun w ↦ φ w + ψ w) z = lap φ z + lap ψ z

theorem lap_const_mul (c : ℝ) {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    lap (fun w ↦ c * φ w) z = c * lap φ z

theorem lap_congr {φ ψ : ℂ → ℝ} {z : ℂ} (h : φ =ᶠ[𝓝 z] ψ) : lap φ z = lap ψ z

theorem continuousOn_lap {φ : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 2 φ Ω) :
    ContinuousOn (lap φ) Ω

theorem dz_dbar_cplx {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    dz (dbar (cplx φ)) z = (lap φ z : ℂ)

theorem dbar_dz_cplx {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    dbar (dz (cplx φ)) z = (lap φ z : ℂ)

theorem lap_comp_normSq {F : ℝ → ℝ} {z : ℂ} (hF : ContDiffAt ℝ 2 F (‖z‖ ^ 2)) :
    lap (fun w ↦ F (‖w‖ ^ 2)) z = deriv F (‖z‖ ^ 2) + ‖z‖ ^ 2 * deriv (deriv F) (‖z‖ ^ 2)

theorem lap_log_normSq {z : ℂ} (hz : z ≠ 0) : lap (fun w ↦ Real.log (‖w‖ ^ 2)) z = 0

theorem lap_const_mul_normSq (α : ℝ) (z : ℂ) : lap (fun w ↦ α * ‖w‖ ^ 2) z = α

theorem integral_dbar_eq_zero {A : ℂ → ℂ} (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) :
    ∫ z, dbar A z = 0

theorem integral_dz_eq_zero {A : ℂ → ℂ} (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) :
    ∫ z, dz A z = 0

theorem integral_mul_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω)
    (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ Ω) :
    ∫ z, u z * dbar α z = -∫ z, dbar u z * α z

theorem isWeakDbarSol_of_contDiffOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u Ω) : IsWeakDbarSol Ω u (dbar u)

theorem integral_mul_lap {g U : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hU : ContDiff ℝ 2 U) : ∫ z, g z * lap U z = ∫ z, lap g z * U z

theorem lap_normSq_mul_exp {h : ℂ → ℂ} {ψ : ℂ → ℝ} {z : ℂ} (hh : Differentiable ℂ h)
    (hψ : ContDiffAt ℝ 2 ψ z) :
    lap (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w)) z =
      ‖deriv h z - h z * dz (cplx ψ) z‖ ^ 2 * Real.exp (-ψ z)
        - ‖h z‖ ^ 2 * Real.exp (-ψ z) * lap ψ z
```

## 4. Implementation notes

* Prove (W1) with the explicit decomposition `L w = L (re w • 1 + im w • I)`.
* (W8): use `fderiv ℝ (fun z ↦ fderiv ℝ f z v) z w = fderiv ℝ (fderiv ℝ f) z w v`, then `isSymmSndFDerivAt`. `iteratedFDeriv ℝ 2 f z ![v, w] = fderiv ℝ (fderiv ℝ f) z v w` (Mathlib `iteratedFDeriv_two_apply`).
* For `lap` of real functions versus `dz dbar` of their complexification, go through `ContDiffAt.laplacian_CLM_comp_left` with `Complex.ofRealCLM`.

## Notes from the independent review

* **Added statements** needed downstream: `dz_cexp`, `dz_dbar_comm` (complex-valued `C²`; used in M09), and `integral_mul_dz` (the `dz` version of (W11); used in (W13)). `IsWeakDbarSol.congr` was added to M06. For `(Real.exp x : ℂ) = Complex.exp x` use Mathlib `Complex.ofReal_exp`.
* **(W11) needs no cut-off.** Use `integral_bilinear_fderiv_right_eq_neg_left_of_integrable` (or the `hasFDerivAt` version) with `B = ContinuousLinearMap.mul ℝ ℂ`, `f = u`, `g = α`, and directions `v = 1` and `v = I`.
  - Differentiability of `u` is only needed on `tsupport α`.
  - The three integrands are continuous with compact support, since `α` vanishes near every point outside `Ω`.
  - Note: `exists_smooth_tsupport_subset` does not exist; for cut-offs use `ContDiffBump` or `exists_contDiff_zero_iff_one_iff_of_isClosed`.
* **(W2):** Mathlib `differentiableAt_complex_iff_differentiableAt_real` (`Analysis/Complex/Conformal.lean`): `fderiv ℝ f x I = I • fderiv ℝ f x 1`, which is equivalent to `dbar f = 0`.
* `ContDiffAt.isSymmSndFDerivAt` needs `minSmoothness ℝ 2 ≤ n`, which holds for `n = 2`.
* Current name: `notMem_tsupport_iff_eventuallyEq` (not `not_mem_…`).
