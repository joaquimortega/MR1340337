# M12 — Theorem 1(b): dense ⇒ sampling in `F²_φ(ℂ)`

**Lean file:** `BerndtssonOrtegaCerda/Plane/Sampling.lean`
**Depends on:**
- M01: (W13) Green's identity, (W14) `lap(|h|²e^{-ψ})`, `lap_add`, `lap_comp_sub`;
- M02;
- M03: `norm_sq_le_lintegral_ball`, `norm_deriv_sq_le`;
- M04: counting, bounded overlap, disjoint balls;
- M07: `exists_local_holo_approx`, `norm_sq_mul_exp_le`;
- M10: `sFun`, `kernel`, comparison, scaling;
- M11: `dense_kernel`.

**Used by:** M14, Main.

## Paper [pp. 115–117]

The paper's construction:
- Smooth the measure: `ν = t ∑ (1/πε²) χ_{Δ(0,ε)}(z − z_j)`.
- `v = (ν − ν∗χ_r)∗E` and `ψ = πv + φ`.
- Estimates (i') `φ − C_ε ≤ ψ ≤ φ` and (ii') `|ψ − t log ε² − φ| ≤ C` on `|z − z_j| ≤ ε`.
- Inequality (3) `δ∫|h|²e^{-ψ} ≤ ∫|h|² e^{-ψ} dν` (a factor `π` is missing; see NOTEBOOK). It comes from `ΔU ≥ −UΔψ` and integration against `g(z/R)`.
- Then (4) and (5), the local estimate via `g_j = h e^{-G_j}` and Cauchy's estimate, and absorption for small `ε`.

## Our construction

Fix the data:
- separation constant `ε_s > 0`;
- dense-kernel parameters `(a, b)` and `δ > 0` from M11: `lap φ + δ ≤ π kernelSum a b Γ`;
- `M` with `0 ≤ lap φ ≤ M`.

Let `β_ε := kernel (ε²/4) ε²`, a bump of mass 1 supported in `|z| < ε`, with `β_ε ≤ 4/(πε²)`.

**Sampling weight.** For `0 < t < 1` and `0 < ε ≤ ε* := min(√a, ε_s/2, 1/2)`:
```
Q_ε(z) := sFun a b (|z|²) − sFun (ε²/4) ε² (|z|²)
ψ(z)   := φ(z) + t ∑_{w ∈ Γ} Q_ε(z − w)
```
Note that `Q_ε = W_ρ − W_{β_ε}`, the difference of the two singular potentials of M10.5; the `log` terms cancel. In particular, `Q_ε` is smooth on ℂ.

### Properties of ψ

1. **Support and smoothness.** `Q_ε` is `C^∞` and vanishes for `|z|² ≥ b`, because both `sFun` equal `−log t` there. So the sum is locally finite and `ψ ∈ C²`.
2. **Laplacian.** By `lap_sFun_normSq` and translation:
   `lap ψ = lap φ + πt ∑_w β_ε(z − w) − πt ∑_w ρ(z − w) = lap φ + πt B_ε(z) − t π kernelSum a b Γ z`,
   where `B_ε(z) = ∑_w β_ε(z − w)` (`= kernelSum (ε²/4) ε² Γ z`).
   With `t ≥ t₀ := (M + δ/2)/(M + δ)`:
   `lap φ − tπ kernelSum ≤ lap φ − t(lap φ + δ) = (1−t) lap φ − tδ ≤ (1−t)M − tδ ≤ −δ/2`.
   Hence **`lap ψ ≤ πt B_ε − δ/2 ≤ π B_ε − δ/2`**. Also `lap ψ` is bounded, since `B_ε ≤ N/(πε²/4)` and `kernelSum` is bounded (M11).
3. **`ψ ≤ φ`.** `Q_ε ≤ 0`, by M10.6 with `(a₁,b₁) = (ε²/4, ε²)` and `(a₂,b₂) = (a,b)`, using `ε² ≤ a`.
4. **`ψ ≥ φ − C_ε`.** `Q_ε` is continuous with compact support, hence bounded below; and at most `N(√b)` terms are nonzero at each point.
5. **(ii') with `C` independent of `ε` and `t`.** Let `w₀ ∈ Γ` and `|z − w₀| < ε`.
   - **Own term.** By `sFun_scale`, `Q_ε(z − w₀) = sFun a b(|z−w₀|²) − sFun (1/4) 1 (|z − w₀|²/ε²) + log ε²`. Here `|z − w₀|²/ε² ∈ [0,1]` and `|z−w₀|² ≤ b`, so both `sFun` values are bounded by constants independent of `ε` (M10.5).
   - **Other terms.** For `w ≠ w₀` in `Γ`: `|z − w| ≥ ε_s − ε ≥ ε_s/2 ≥ ε`, so `sFun (ε²/4) ε² (|z−w|²) = −log|z − w|²`, and `Q_ε(z − w) = W_ρ(|z−w|²) ∈ [−C(ε_s/2), 0]` (M10.5, `exists_wFun_ge`). At most `N(√b)` of them are nonzero.

   Hence **`|ψ(z) − φ(z) − t log ε²| ≤ C₁`** for `|z − w₀| < ε`, with `C₁` depending only on `a, b, ε_s`.

## Steps of the proof

**Step A (integration by parts) [p. 115–116, eq. (3)].** Let `h` be entire with `∫|h|²e^{-ψ} < ∞`, `ψ ∈ C²` and `|lap ψ| ≤ L`. Then `∫ |h|² e^{-ψ} lap ψ ≥ 0`.

*Proof.*
- Let `U = |h|²e^{-ψ} ∈ L¹`, and `χ_R(z) = χ(z/R)` with `χ ∈ C^∞_c`, `0 ≤ χ ≤ 1`, `χ = 1` on `ball 0 1`.
- By (W14), `lap U = |h' − h ∂ψ|² e^{-ψ} − U lap ψ ≥ −U lap ψ`.
- By (W13), `∫ χ_R lap U = ∫ lap χ_R · U`, and `|lap χ_R| ≤ C/R²`, so this tends to 0.
- Hence `∫ χ_R U lap ψ ≥ −∫ χ_R lap U → 0`. By dominated convergence (`|U lap ψ| ≤ LU`), `∫ U lap ψ ≥ 0`. ∎

**Step B (the main inequality, eq. (4)).**
- Combining Step A with property 2: `0 ≤ ∫ U lap ψ ≤ π ∫ U B_ε − (δ/2) ∫ U`.
- Since `ψ ≤ φ`: `(δ/2)∫|h|² e^{-φ} ≤ (δ/2) ∫ U ≤ π ∑_{w∈Γ} ∫_{ball w ε} β_ε(z − w) U`.
- With `β_ε ≤ 4/(πε²)` and, by 5, `e^{-ψ} ≤ e^{C₁} ε^{-2t} e^{-φ}` on `ball w ε`:
  `(δ/2)‖h‖²_φ ≤ 4 e^{C₁} ε^{-2-2t} ∑_{w∈Γ} ∫_{ball w ε} |h|² e^{-φ}`.
- `∫U < ∞` follows from `ψ ≥ φ − C_ε` and `h ∈ F²_φ`.

**Step C (local estimate, eq. (5) and p. 117).** For `w ∈ Γ`, `0 < ε ≤ 1/2`:
`∫_{ball w ε} |h|² e^{-φ} ≤ C₂ ε² |h(w)|² e^{-φ(w)} + C₂ ε⁴ ∫_{ball w 1} |h|² e^{-φ}`,
with `C₂` depending only on `M`.

*Proof.*
- Take `G` from M07 on `ball w 1` (`R = 1`, `R' = 2`, so `K₀ := 32M`) and set `g = h e^{-G}`. Then `g(w) = h(w)`, and `|h|²e^{-φ} ≤ |g|² e^{K₀} e^{-φ(w)}` on `ball w 1`.
- For `z ∈ ball w ε`: `|g(z)|² ≤ 2|g(w)|² + 2ε² sup_{ball w (1/2)} |g'|²`.
- M03.2 with `R = 1`: `sup_{ball w (1/2)} |g'|² ≤ (256/π) ∫_{ball w 1} |g|² ≤ (256/π) e^{K₀} e^{φ(w)} ∫_{ball w 1} |h|² e^{-φ}`.
- Integrate over `ball w ε` (area `πε²`). ∎

**Step D (absorb).**
- Sum Step C over `w ∈ Γ`, using bounded overlap of `ball w 1` (M04.4, constant `N₁`):
  `(δ/2)‖h‖² ≤ C₃ ε^{-2t} ∑_w |h(w)|² e^{-φ(w)} + C₃ N₁ ε^{2−2t} ‖h‖²`,
  where `C₃ = 4 e^{C₁} C₂`.
- Fix `t = t₀`, then `ε ≤ ε*` with `C₃ N₁ ε^{2−2t₀} ≤ δ/4`. Since `‖h‖² < ∞`, we get `(δ/4)‖h‖² ≤ C₃ ε^{-2t₀} ∑_w |h(w)|² e^{-φ(w)}`.
- So `A := δ ε^{2t₀}/(4 C₃)`.

**Step E (upper bound) [p. 117, "the other inequality is trivial since Γ is separated"].** By M07's `norm_sq_mul_exp_le` with `s = min(ε_s/2, 1)` and the disjointness of the balls `ball w s` (M04.5):
`∑_w |h(w)|² e^{-φ(w)} ≤ e^{64M}/(πs²) · ‖h‖²_φ`.

## Lean statements

```lean
/-- Step A. -/
theorem integral_normSq_exp_mul_lap_nonneg {h : ℂ → ℂ} {ψ : ℂ → ℝ} (hh : Differentiable ℂ h)
    (hψ : ContDiff ℝ 2 ψ) {L : ℝ} (hL : ∀ z, |lap ψ z| ≤ L)
    (hfin : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-ψ z)) < ∞) :
    0 ≤ ∫ z, ‖h z‖ ^ 2 * Real.exp (-ψ z) * lap ψ z

/-- The sampling weight. -/
def samplingWeight (φ : ℂ → ℝ) (Γ : Set ℂ) (a b t ε : ℝ) (z : ℂ) : ℝ :=
  φ z + t * ∑' w : Γ, (sFun a b (‖z - w‖ ^ 2) - sFun (ε ^ 2 / 4) (ε ^ 2) (‖z - w‖ ^ 2))

theorem samplingWeight_spec {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) (hΓ : IsSeparated Γ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ε₁ > 0, ∃ C₁ : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₁,
      ContDiff ℝ 2 (samplingWeight φ Γ a b t ε) ∧
      (∀ z, samplingWeight φ Γ a b t ε z ≤ φ z) ∧
      (∃ Cε : ℝ, ∀ z, φ z - Cε ≤ samplingWeight φ Γ a b t ε z) ∧
      (∀ w ∈ Γ, ∀ z ∈ Metric.ball w ε,
        |samplingWeight φ Γ a b t ε z - φ z - t * Real.log (ε ^ 2)| ≤ C₁) ∧
      (∀ z, lap (samplingWeight φ Γ a b t ε) z =
        lap φ z + Real.pi * t * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z
          - Real.pi * t * kernelSum a b Γ z)

/-- Step C. -/
theorem local_sampling_estimate {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM : ∀ z, |lap φ z| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℂ, Differentiable ℂ h → ∀ w : ℂ, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∫⁻ z in Metric.ball w ε, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) ≤
        ENNReal.ofReal (C * ε ^ 2 * (‖h w‖ ^ 2 * Real.exp (-φ w))) +
        ENNReal.ofReal (C * ε ^ 4) *
          ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))

/-- Step E. -/
theorem upper_sampling {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) (hΓ : IsSeparated Γ) :
    ∃ B : ℝ≥0, ∀ h : ℂ → ℂ, MemFock φ h → seqNormSq φ Γ h ≤ (B : ℝ≥0∞) * fockNormSq φ h

/-- **Theorem 1(b).** -/
theorem theorem1b (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseFor φ Γ) : IsSampling φ Γ
```
