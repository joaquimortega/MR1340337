# M13 — Theorem 1(a): thin ⇒ interpolating in `F²_φ(ℂ)`

**Lean file:** `BerndtssonOrtegaCerda/Plane/Interpolation.lean`
**Depends on:**
- M01: (W3), (W11), (W12), `lap_add`;
- M02: `lintegral_inv_normSq_sub_ball_eq_top`;
- M04;
- M06: Weyl, removability;
- M07: `exists_local_holo_approx`;
- M09: `hormander`;
- M10: `wFun`;
- M11: `thin_kernel`.

**Used by:** M14, Main.

## Paper [pp. 113–115]

The paper's argument:
- `v = (ν − ν∗χ_r)∗E` with `ν = ∑ δ_{z_j}`, and `ψ = πv + φ`. Then `Δψ ≥ πν + δ ≥ δ`, (i) `ψ ≤ φ`, and (ii) `|ψ − log|z − z_j|² − φ| ≤ C_r` near `z_j`.
- Local solutions `f_j = c_j e^{G_j}`, glued as `f = ∑ g(z − z_j) f_j`.
- Hörmander gives `U` with `∫|U|²e^{-ψ} ≤ ∫ |∂̄f|² e^{-ψ}/Δψ`.
- "`U(z_j) = 0` since `e^{-ψ} ∼ 1/|z − z_j|²`", and `h = f − U`.

## Our construction

Data:
- separation constant `ε_s`;
- kernel parameters `(a, b)` and `δ > 0` from M11: `π kernelSum a b Γ ≤ lap φ − δ`;
- `0 ≤ lap φ ≤ M`.

Put `ε₀ := min(ε_s/2, 1/2)`, so the balls `ball z_j ε₀` are pairwise disjoint.

**Interpolation weight.**
```
ψ(z) := φ(z) + ∑_{w ∈ Γ} wFun a b (z − w)
```
This is `πv + φ`, with `wFun = −π u_ρ` the single-point potential (M10.5).

### Properties of ψ

1. **Smoothness.** On `Ω := Γᶜ` (open, since `Γ` is closed by M04.3) the sum is locally finite and each term is `C^∞` off its pole. So `ψ ∈ C²(Ω)`.
2. **Laplacian.** On `Ω`: `lap ψ = lap φ − π kernelSum a b Γ ≥ δ` (M10 `lap_wFun`).
3. **`ψ ≤ φ` on `Ω`**, since `wFun ≤ 0` (M10.5). This is the paper's (i).
4. **The paper's (ii).** For `w₀ ∈ Γ` and `0 < |z − w₀| < ε₀`:
   `|ψ(z) − φ(z) − log|z − w₀|²| ≤ C₁`.
   - The own term contributes `sFun a b (|z−w₀|²)`, which is bounded.
   - For the other `w`: `|z − w| ≥ ε_s/2`, and `wFun ∈ [−C(ε_s/2), 0]` with at most `N(√b)` nonzero terms.
5. **Away from Γ.** For `z` with `|z − w| ≥ ε₀/2` for all `w ∈ Γ`: `ψ(z) ≥ φ(z) − C₂`.

## Steps of the proof

Let `c : ℂ → ℂ` with `A := ∑_{w∈Γ} |c(w)|² e^{-φ(w)} < ∞`.

**Step 1 (local interpolants).** For each `w ∈ Γ`, M07 on `ball w ε₀` (`R' = 2ε₀`) gives `G_w` with `G_w(w) = 0` and `|φ − φ(w) − 2 Re G_w| ≤ K := 32 M ε₀²`. Put `f_w := c(w) e^{G_w}`. Then on `ball w ε₀`:
- `f_w(w) = c(w)`;
- `|f_w|² e^{-φ} ≤ e^{K} |c(w)|² e^{-φ(w)}`.

**Step 2 (gluing).** Fix `χ ∈ C^∞_c(ℂ)` with `0 ≤ χ ≤ 1`, `χ = 1` on `ball 0 (ε₀/2)`, `tsupport χ ⊆ ball 0 ε₀`, and `|∂̄χ| ≤ C_χ`. Put
`f(z) := ∑_{w ∈ Γ} χ(z − w) f_w(z)`.
At most one term is nonzero at each point, by disjointness.
- `f` is `C^∞`.
- `f(w) = c(w)` for `w ∈ Γ`.
- `f = f_w` on `ball w (ε₀/2)`, so `f` is holomorphic there.
- `∂̄f = ∑_w ∂̄χ(z − w) f_w`, supported in the annuli `ε₀/2 ≤ |z − w| ≤ ε₀`.
- **Estimates.** `∫ |f|² e^{-φ} ≤ π ε₀² e^K A` and `∫ |∂̄f|² e^{-φ} ≤ C_χ² π ε₀² e^K A`.

**Step 3 (∂̄-equation).** Apply M09 (`hormander`) on `Ω = Γᶜ` with `Λ ≡ δ` and `g := ∂̄f`.
- On the support of `∂̄f`, property 5 gives `e^{-ψ} ≤ e^{C₂} e^{-φ}`. So
  `I = ∫_Ω |∂̄f|² e^{-ψ}/δ ≤ (e^{C₂}/δ) C_χ² π ε₀² e^K A < ∞`.
- We get `U` with `∫_Ω |U|² e^{-ψ} ≤ I` and `∂̄U = ∂̄f` weakly on `Ω`.

**Step 4 (holomorphy off Γ).**
- `f − U` is weakly `∂̄`-closed on `Ω`: (W12) for `f`, and `IsWeakDbarSol.sub`.
- Weyl (M06) gives `H` holomorphic on `Ω` with `H = f − U` a.e. on `Ω`.

**Step 5 (vanishing at Γ, replacing "U(z_j) = 0 since e^{-ψ} ∼ |z−z_j|^{-2}").** Fix `w ∈ Γ` and let `B* = ball w (ε₀/2) ∖ {w} ⊆ Ω`. Put `Ũ := f − H` on `B*`.
- `Ũ` is holomorphic on `B*`, since `f = f_w` is.
- `Ũ = U` a.e. on `B*`.
- By property 4, `e^{-ψ(z)} ≥ e^{-C₁} e^{-φ(z)} |z − w|^{-2} ≥ c_w |z − w|^{-2}` on `B*`, with `c_w = e^{-C₁ − sup_{ball w ε₀} φ} > 0`.
- Hence `∫_{B*} |Ũ|²/|z − w|² ≤ c_w⁻¹ ∫_Ω |U|²e^{-ψ} < ∞`.
- Removability (M06) gives `Û_w` holomorphic on `ball w (ε₀/2)` with `Û_w(w) = 0` and `Û_w = Ũ` on `B*`.

**Step 6 (the interpolating function).** Define `h(z) := H(z)` for `z ∉ Γ` and `h(w) := c(w)` for `w ∈ Γ`.
- On `ball w (ε₀/2)`, `h = f − Û_w`. At `w`: `f(w) − 0 = c(w)`. On `B*`: `f − Ũ = H`.
- So `h` is holomorphic near each point of `Γ` and on `Ω`; hence `h` is entire. Also `h(w) = c(w)`.

**Step 7 (norm).**
- `h = f − U` a.e. on ℂ, since `Γ` is null (M04.3).
- `∫ |h|² e^{-φ} ≤ 2 ∫ |f|²e^{-φ} + 2 ∫_Ω |U|² e^{-φ} ≤ 2∫|f|²e^{-φ} + 2∫_Ω |U|² e^{-ψ} < ∞`, using `ψ ≤ φ` on `Ω`. ∎

## Lean statements

```lean
/-- The interpolation weight `ψ = φ + ∑_{w ∈ Γ} w_ρ(z − w)`. -/
def interpWeight (φ : ℂ → ℝ) (Γ : Set ℂ) (a b : ℝ) (z : ℂ) : ℝ :=
  φ z + ∑' w : Γ, wFun a b (z - w)

theorem interpWeight_spec {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) (hΓ : IsSeparated Γ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) :
    ContDiffOn ℝ 2 (interpWeight φ Γ a b) Γᶜ ∧
    (∀ z ∉ Γ, lap (interpWeight φ Γ a b) z = lap φ z - Real.pi * kernelSum a b Γ z) ∧
    (∀ z ∉ Γ, interpWeight φ Γ a b z ≤ φ z) ∧
    (∃ C₁ : ℝ, ∀ w ∈ Γ, ∀ z ∈ Metric.ball w ε₀, z ≠ w →
      |interpWeight φ Γ a b z - φ z - Real.log (‖z - w‖ ^ 2)| ≤ C₁) ∧
    (∃ C₂ : ℝ, ∀ z, (∀ w ∈ Γ, ε₀ / 2 ≤ ‖z - w‖) → φ z - C₂ ≤ interpWeight φ Γ a b z)

/-- Steps 1–2: a smooth interpolant with controlled `∂̄`. -/
theorem exists_smooth_interpolant {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1 / 2)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) :
    ∃ C : ℝ, ∀ c : ℂ → ℂ, ∃ f : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ w ∈ Γ, f w = c w) ∧
      (∀ w ∈ Γ, DifferentiableOn ℂ f (Metric.ball w (ε₀ / 2))) ∧
      (∀ z, dbar f z ≠ 0 → ∃ w ∈ Γ, ε₀ / 2 ≤ ‖z - w‖ ∧ ‖z - w‖ < ε₀) ∧
      fockNormSq φ f ≤ ENNReal.ofReal C * seqNormSq φ Γ c ∧
      ∫⁻ z, ENNReal.ofReal (‖dbar f z‖ ^ 2 * Real.exp (-φ z)) ≤
        ENNReal.ofReal C * seqNormSq φ Γ c

/-- **Theorem 1(a).** -/
theorem theorem1a (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThin φ Γ) : IsInterpolating φ Γ
```

## Notes from the independent review

* If `χ` is a `ContDiffBump`, `tsupport χ ⊆ ball 0 ε₀` needs `rOut < ε₀` (e.g. `rIn = ε₀/2`, `rOut = 3ε₀/4`). The annuli become `ε₀/2 ≤ |z − w| ≤ 3ε₀/4`, which is harmless.
* Property 4: the distance from `z ∈ ball w₀ ε₀` to the other points `w ∈ Γ` is `≥ ε₀`, by `hsep` (`2ε₀ ≤ dist`), not "`≥ ε_s/2`". The own-term bound needs `S` bounded on `[0, ε₀²]` (`exists_abs_sFun_le` with `B = ε₀²`).
