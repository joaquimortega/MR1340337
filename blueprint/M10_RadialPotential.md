# M10 — Smooth radial kernels and their logarithmic potentials

**Lean file:** `BerndtssonOrtegaCerda/Potential/Radial.lean`
**Depends on:** M01 (radial Laplacian (W9)), M02 (radial integrals). Mathlib:
- `Real.smoothTransition` (`Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean`);
- `intervalIntegral` FTC (`integral_hasDerivAt_right`) and `ContDiff` of parametric integrals (`contDiff_parametric_integral_of_contDiff`, or direct);
- `Real.log`.

**Used by:** M11, M12, M13, M17.

## Role in the paper

The paper uses `χ_r = (πr²)⁻¹ 1_{Δ(0,r)}` and the explicit potential [p. 113]
`u_r(z) = (1/π)(|z|²/r² − 1 + log(r²/|z|²))` for `|z| < r`, and `0` otherwise.
It satisfies `Δu_r = 1/πr² − δ₀`, `u_r ≥ 0`, and `u_r = ∂u_r/∂n = 0` on `|z| = r`.

`u_r` is only `C^{1,1}` across `|z| = r`. We replace `χ_r` by a smooth radial kernel `ρ` and compute its potential explicitly. Up to the factor `−π`, `w = −π u_ρ` is the analogue of `−π u_r = π(δ₀ − χ_r) ∗ E`, i.e. `πv` for a single point mass.

## Generic profiles

The machinery is set up for an arbitrary **profile** `p : ℝ → ℝ`:
- `p` is `C^∞` and `p ≥ 0`;
- `p(t) = 0` for `t ≥ b`, where `b > 0`;
- `∫₀ᵇ p = 1`.

Read `p(|z|²)/π` as the Euclidean density of a radial probability measure on ℂ. Two instances are used:
- **plane** (`planeProfile a b = cutProfile a b / profMass a b`): flat near 0, cut off between `a` and `b`;
- **disc** (M17): `p(t) = log(1/t) θ(t) / (c̃ (1−t)²)`, supported in an annulus.

```lean
/-- Mass function `m_p(t) = ∫₀ᵗ p` (mass of the radial measure in `{|z|² < t}`). -/
def massFn (p : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, p τ
/-- `g_p(t) = m_p(t)/t`, written smoothly: `∫₀¹ p(tu) du`. -/
def gFn (p : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, p (t * u)
/-- `S_p(t) = −log b + ∫ₜᵇ g_p`; equals `−log t` for `t ≥ b`. -/
def sFn (p : ℝ → ℝ) (b t : ℝ) : ℝ := -Real.log b + ∫ τ in t..b, gFn p τ
/-- The singular potential `w_p(z) = log|z|² + S_p(|z|²)`, with `Δ w_p = πδ₀ − p(|z|²)`. -/
def wFn (p : ℝ → ℝ) (b : ℝ) (z : ℂ) : ℝ := Real.log (‖z‖ ^ 2) + sFn p b (‖z‖ ^ 2)

/-- A profile: the standing hypotheses. -/
structure IsProfile (p : ℝ → ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  smooth : ContDiff ℝ (⊤ : ℕ∞) p
  nonneg : ∀ t, 0 ≤ p t
  vanish : ∀ t, b ≤ t → p t = 0
  /-- `p` is constant near and below `0` (so `z ↦ p(|z|²)` and `gFn p` are smooth). -/
  const_near_zero : ∃ c > 0, ∀ t < c, p t = p 0
  mass : ∫ t in (0 : ℝ)..b, p t = 1
```

## Plane instance (parameters `0 < a < b`; `t` stands for `|z|²`)

```lean
/-- Smooth cut-off: `1` on `(-∞, a]`, `0` on `[b, ∞)`, nonincreasing. -/
def cutProfile (a b t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - a) / (b - a))
/-- `∫₀ᵇ σ ∈ [a, b]`. -/
def profMass (a b : ℝ) : ℝ := ∫ t in (0 : ℝ)..b, cutProfile a b t
def planeProfile (a b : ℝ) (t : ℝ) : ℝ := cutProfile a b t / profMass a b
/-- The smooth radial kernel `ρ(z) = σ(|z|²)/(π ∫σ)`, of total mass 1. -/
def kernel (a b : ℝ) (z : ℂ) : ℝ := planeProfile a b (‖z‖ ^ 2) / Real.pi
def gFun (a b : ℝ) : ℝ → ℝ := gFn (planeProfile a b)
def sFun (a b : ℝ) : ℝ → ℝ := sFn (planeProfile a b) b
def wFun (a b : ℝ) : ℂ → ℝ := wFn (planeProfile a b) b
```

## Mathematics

1. **Profile.** `σ = cutProfile a b` is `C^∞`, nonincreasing, takes values in `[0,1]`, equals 1 on `t ≤ a` and 0 on `t ≥ b`. Hence `a ≤ profMass a b ≤ b`.
2. **Kernel.**
   - `ρ = kernel a b` is `C^∞`, nonnegative, and vanishes for `|z|² ≥ b`.
   - Total mass: `∫ρ dm = π ∫_0^∞ σ(t) dt / (π profMass) = 1` (M02.1).
   - Comparison with indicators (the key to M11): `ρ ≤ (π profMass)⁻¹ 1_{ball 0 √b} ≤ (π a)⁻¹ 1_{ball 0 √b}` and `ρ ≥ (π profMass)⁻¹ 1_{ball 0 √a} ≥ (π b)⁻¹ 1_{ball 0 √a}`.
3. **Mass function (generic `p`).** Let `m = massFn p`. By substitution `τ = tu`, `gFn p t = m(t)/t` for `t ≠ 0`, and `gFn p 0 = p(0)`. For the plane profile, `gFn 0 = 1/profMass`.
   - `gFun` is `C^∞`: a parametric integral of a smooth function over `[0,1]`.
   - `gFun t = 1/t` for `t ≥ b`, since then `m(t) = 1`.
   - `0 ≤ gFun t ≤ 1/t` for `t > 0`, since `0 ≤ m ≤ 1`.
   - `gFun` is nonincreasing, since `σ` is.
4. **The potential `S`.**
   - `S = sFun a b` is `C^∞` with `S' = −g`.
   - For `t ≥ b`: `S(t) = −log b − ∫_b^t τ⁻¹ dτ = −log t`.
   - **Radial Laplacian.** By (W9), `lap (S ∘ ‖·‖²)(z) = (t S'(t))' = −(t g(t))' = −m'(t) = −p(t)`. For the plane profile this is `−σ(t)/profMass = −π ρ(z)`.
   - The function `t g(t) = ∫_0^t p` is smooth on all of ℝ and the identity `(t g)' = p` holds for all `t`. So the formula is valid at `z = 0` too.
   - **Generic statement:** `lap (sFn p b ∘ ‖·‖²) z = −p(‖z‖²)`.
5. **The singular potential `w`.** For `z ≠ 0`, `w(z) = W(|z|²)` with `W(t) = log t + S(t)`.
   - `W' = 1/t − g = (1 − m(t))/t ≥ 0`, and `W(t) = 0` for `t ≥ b`. Hence **`w ≤ 0`**, and **`w = 0` for `|z|² ≥ b`**.
   - **`lap w = −πρ` on `z ≠ 0`** (with `lap log|z|² = 0`, W9).
   - `w` is `C^∞` on `{0}ᶜ`.
   - `|w(z) − log|z|²| = |S(|z|²)| ≤ C_S` for `|z|² ≤ b` (continuity on a compact interval).
   - For `|z| ≥ η > 0`: `w(z) ≥ −C(η)`, since `W` is continuous on `[η², b]`.
6. **Comparison of potentials** (needed for `v ≤ 0` in the sampling weight).
   - **Generic:** if `massFn p₁ ≥ massFn p₂` on `(0, ∞)` and `p₁(t) ≥ p₂(t)`-type control near `t ≤ 0` holds (e.g. `gFn p₂ ≤ gFn p₁` everywhere), then `sFn p₂ b₂ ≤ sFn p₁ b₁`. Indeed, with `T ≥ max(b₁, b₂, t)`, `S_i(t) = −log T + ∫_t^T g_i`.
   - **Disc use (M17):** if `p₁` is supported in `[0, b₁]` and `p₂` in `[b₁, b₂]`, then `m₁ = 1 ≥ m₂` on `[b₁, ∞)` and `m₂ = 0 ≤ m₁` on `[0, b₁]`. For `t ≤ 0`, `g₂ = p₂(0)·… = 0 ≤ g₁`.
   - **Plane use:** the argument below.
   - Let `(a₁, b₁)` and `(a₂, b₂)` be two parameter pairs with `b₁ ≤ a₂`. Then `g_{a₂,b₂} ≤ g_{a₁,b₁}` pointwise. Writing `g = m/t`:
     - for `τ ≥ b₁`, `m₁(τ) = 1 ≥ m₂(τ)`;
     - for `0 < τ < b₁ ≤ a₂`, `g₂(τ) = 1/profMass₂ ≤ 1/a₂ ≤ 1/b₁ ≤ g₁(b₁) ≤ g₁(τ)`, using monotonicity of `g₁`;
     - for `τ ≤ 0` both are constants `1/profMass_i`, and `profMass₁ ≤ b₁ ≤ a₂ ≤ profMass₂`.
   - Choose `T ≥ max(b₁, b₂, t)`. Then `S_i(t) = −log T + ∫_t^T g_i`. Hence **`S_{a₂,b₂}(t) ≤ S_{a₁,b₁}(t)`** for all `t`.
7. **Scaling.** For `ε > 0`:
   - `cutProfile (ε²a) (ε²b) t = cutProfile a b (t/ε²)`;
   - `profMass (ε²a) (ε²b) = ε² profMass a b`;
   - `gFun (ε²a)(ε²b) t = ε⁻² gFun a b (t/ε²)`.

   Hence **`sFun (ε²a) (ε²b) t = sFun a b (t/ε²) − log ε²`** and **`kernel (ε²a) (ε²b) z = ε⁻² kernel a b (z/ε)`**. In particular `kernel (ε²a)(ε²b) ≤ (π a ε²)⁻¹`, and it is supported in `|z|² < ε² b`.

## Lean statements

```lean
variable {a b : ℝ}

theorem contDiff_cutProfile (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (cutProfile a b)
theorem cutProfile_of_le (hab : a < b) {t : ℝ} (ht : t ≤ a) : cutProfile a b t = 1
theorem cutProfile_of_ge (hab : a < b) {t : ℝ} (ht : b ≤ t) : cutProfile a b t = 0
theorem cutProfile_mem_Icc (hab : a < b) (t : ℝ) : cutProfile a b t ∈ Set.Icc (0 : ℝ) 1
theorem antitone_cutProfile (hab : a < b) : Antitone (cutProfile a b)
theorem le_profMass (ha : 0 < a) (hab : a < b) : a ≤ profMass a b
theorem profMass_le (ha : 0 < a) (hab : a < b) : profMass a b ≤ b

theorem contDiff_kernel (ha : 0 < a) (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (kernel a b)
theorem kernel_nonneg (ha : 0 < a) (hab : a < b) (z : ℂ) : 0 ≤ kernel a b z
theorem kernel_eq_zero (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : b ≤ ‖z‖ ^ 2) :
    kernel a b z = 0
theorem integral_kernel (ha : 0 < a) (hab : a < b) : ∫ z, kernel a b z = 1
theorem kernel_le_indicator (ha : 0 < a) (hab : a < b) (z : ℂ) :
    kernel a b z ≤ (Real.pi * a)⁻¹ * (Metric.ball (0 : ℂ) (Real.sqrt b)).indicator 1 z
theorem indicator_le_kernel (ha : 0 < a) (hab : a < b) (z : ℂ) :
    (Real.pi * b)⁻¹ * (Metric.ball (0 : ℂ) (Real.sqrt a)).indicator 1 z ≤ kernel a b z
theorem kernel_le (ha : 0 < a) (hab : a < b) (z : ℂ) : kernel a b z ≤ (Real.pi * a)⁻¹

-- generic profile API
theorem IsProfile.contDiff_gFn {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) :
    ContDiff ℝ (⊤ : ℕ∞) (gFn p)
theorem IsProfile.gFn_of_ge {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {t : ℝ} (ht : b ≤ t) :
    gFn p t = t⁻¹
theorem IsProfile.contDiff_sFn {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) :
    ContDiff ℝ (⊤ : ℕ∞) (sFn p b)
theorem IsProfile.sFn_of_ge {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {t : ℝ} (ht : b ≤ t) :
    sFn p b t = -Real.log t
theorem IsProfile.lap_sFn_normSq {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) (z : ℂ) :
    lap (fun w ↦ sFn p b (‖w‖ ^ 2)) z = -p (‖z‖ ^ 2)
theorem IsProfile.wFn_nonpos {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {z : ℂ} (hz : z ≠ 0) :
    wFn p b z ≤ 0
theorem IsProfile.wFn_eq_zero {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {z : ℂ}
    (hz : b ≤ ‖z‖ ^ 2) : wFn p b z = 0
theorem IsProfile.contDiffOn_wFn {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (wFn p b) {0}ᶜ
theorem IsProfile.exists_abs_sFn_le {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) (B : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) B, |sFn p b t| ≤ C
theorem IsProfile.exists_wFn_ge {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ z : ℂ, η ≤ ‖z‖ → -C ≤ wFn p b z
theorem sFn_le_sFn_of_gFn_le {p₁ p₂ : ℝ → ℝ} {b₁ b₂ : ℝ} (h₁ : IsProfile p₁ b₁)
    (h₂ : IsProfile p₂ b₂) (hg : ∀ τ, 0 ≤ τ → gFn p₂ τ ≤ gFn p₁ τ) {t : ℝ} (ht : 0 ≤ t) :
    sFn p₂ b₂ t ≤ sFn p₁ b₁ t
-- plane instance
theorem isProfile_planeProfile (ha : 0 < a) (hab : a < b) : IsProfile (planeProfile a b) b
theorem contDiff_gFun (ha : 0 < a) (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (gFun a b)
theorem gFun_of_ge (ha : 0 < a) (hab : a < b) {t : ℝ} (ht : b ≤ t) : gFun a b t = t⁻¹
theorem contDiff_sFun (ha : 0 < a) (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (sFun a b)
theorem sFun_of_ge (ha : 0 < a) (hab : a < b) {t : ℝ} (ht : b ≤ t) :
    sFun a b t = -Real.log t
theorem lap_sFun_normSq (ha : 0 < a) (hab : a < b) (z : ℂ) :
    lap (fun w ↦ sFun a b (‖w‖ ^ 2)) z = -Real.pi * kernel a b z
theorem exists_abs_sFun_le (ha : 0 < a) (hab : a < b) (B : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) B, |sFun a b t| ≤ C

theorem contDiffOn_wFun (ha : 0 < a) (hab : a < b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (wFun a b) {0}ᶜ
theorem wFun_nonpos (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : z ≠ 0) : wFun a b z ≤ 0
theorem wFun_eq_zero (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : b ≤ ‖z‖ ^ 2) :
    wFun a b z = 0
theorem lap_wFun (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : z ≠ 0) :
    lap (wFun a b) z = -Real.pi * kernel a b z
theorem exists_wFun_ge (ha : 0 < a) (hab : a < b) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ z : ℂ, η ≤ ‖z‖ → -C ≤ wFun a b z

theorem sFun_le_sFun {a₁ b₁ a₂ b₂ : ℝ} (h₁ : 0 < a₁) (h₁' : a₁ < b₁) (h₂' : a₂ < b₂)
    (hb : b₁ ≤ a₂) (t : ℝ) : sFun a₂ b₂ t ≤ sFun a₁ b₁ t
theorem sFun_scale (ha : 0 < a) (hab : a < b) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    sFun (ε ^ 2 * a) (ε ^ 2 * b) t = sFun a b (t / ε ^ 2) - Real.log (ε ^ 2)
theorem kernel_scale (ha : 0 < a) (hab : a < b) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    kernel (ε ^ 2 * a) (ε ^ 2 * b) z = kernel a b (z / ε) / ε ^ 2
```

## Notes from the independent review

* **Smoothness of `gFn` (important).** Mathlib has no `ContDiff` lemma for parametric integrals. Hence the field `IsProfile.const_near_zero : ∃ c > 0, ∀ t < c, p t = p 0` was added. It holds for both instances: `cutProfile = 1` on `(−∞, a]`, and the disc profile vanishes on `(−∞, t₁)`. Then:
  - `gFn p = p 0` on `(−∞, c)`;
  - `gFn p = massFn p / t` on `(0, ∞)`;
  - `massFn` is `C^∞` by FTC (`contDiff_infty_iff_deriv` and `intervalIntegral.integral_hasDerivAt_right`).

  Glue the two pieces with `contDiff_iff_contDiffAt` and `ContDiffAt.congr_of_eventuallyEq`.
* `sFn_le_sFn_of_gFn_le` now assumes the comparison only for `τ ≥ 0` and concludes for `t ≥ 0`. Only `τ ∈ [t, T]` is used.
* `exists_abs_sFn_le` / `exists_abs_sFun_le` now take an arbitrary bound `B`. M13 property 4 needs `S` bounded on `[0, ε₀²]`, which may exceed `b`. `S` is continuous, hence bounded on compacts.
