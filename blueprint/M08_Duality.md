# M08 — Hilbert-space duality: from an a-priori inequality to a weak solution

**Lean file:** `BerndtssonOrtegaCerda/Dbar/Duality.lean`
**Depends on:** M00, M01. Mathlib:
- `exists_extension_norm_eq` (Hahn–Banach for `RCLike` scalars, `Mathlib/Analysis/Normed/Module/HahnBanach.lean`);
- `InnerProductSpace.toDual` (Riesz);
- `MeasureTheory.Lp`, `MeasureTheory.L2.inner_def` and `MeasureTheory.L2.innerProductSpace`;
- `Measure.withDensity`;
- `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` (Cauchy–Schwarz / Hölder).

**Used by:** M09 (Hörmander), M16 (Ohsawa's Theorem E).

## Statement in the paper

[Appendix, p. 127] "A standard functional analysis argument then shows that for a given `g` we may find `u` such that `∫ g·γ̄ = −∫ u · \overline{∂γ/∂z}` for all `γ ∈ C^∞_c(𝔻)`, and `∫|u|² e^{-ψ}/(1−|z|²) ≤ C_δ ∫ |g|² e^{-ψ}(1 − |z|²)`." The same "standard argument" turns (9) into (8) on p. 126.

## 1. Abstract lemma

**Claim.** Let:
- `H` be a complex Hilbert space;
- `D` a complex vector space;
- `A : D →ₗ[ℂ] H` and `ℓ : D →ₗ[ℂ] ℂ` linear maps;
- `C ≥ 0` with `|ℓ d| ≤ C ‖A d‖` for all `d`.

Then there is `u ∈ H` with `‖u‖ ≤ C` and `ℓ d = ⟪u, A d⟫` for all `d`. Mathlib's `⟪·,·⟫` is conjugate-linear in the first argument.

*Proof.*
- Let `V = range A`, a ℂ-subspace of `H`.
- If `A d = A d'`, then `|ℓ d − ℓ d'| ≤ C ‖A(d−d')‖ = 0`. So `f₀(A d) := ℓ d` is a well-defined linear map `V → ℂ` with `|f₀ v| ≤ C ‖v‖`. In Lean: `LinearMap.range A ≃ D ⧸ ker A`, and `ker A ≤ ker ℓ`; or construct `f₀` with `LinearPMap`.
- So `f₀ ∈ StrongDual ℂ V` with `‖f₀‖ ≤ C`.
- Hahn–Banach extends it to `f ∈ StrongDual ℂ H` with `‖f‖ = ‖f₀‖ ≤ C`.
- Riesz: `u := (InnerProductSpace.toDual ℂ H).symm f` satisfies `⟪u, x⟫ = f x` and `‖u‖ = ‖f‖`. ∎

## 2. Weighted ∂̄-duality

**Setting.** `Ω ⊆ ℂ` is open. `w, K : ℂ → ℝ` are continuous and strictly positive on `Ω`:
- `w` is the *solution weight*;
- `K` is the *data weight*.

**A-priori hypothesis (AP).** For every `γ ∈ C^∞_c(Ω)`:
`∫_Ω |γ|²/K ≤ ∫_Ω |∂̄γ|²/w`.

**Claim.** For every measurable `g` with `‖g‖²_K := ∫_Ω |g|² K < ∞`, there is `U` with
`∫_Ω |U|² w ≤ ∫_Ω |g|² K` and `IsWeakDbarSol Ω U g`.

*Proof.*

**The spaces.**
- `H := L²(Ω, w dm)` = `Lp ℂ 2 ((volume.restrict Ω).withDensity (ofReal ∘ w))`.
- `D := ` the ℂ-submodule of `ℂ → ℂ` consisting of test functions on `Ω` (`testFunctions Ω`).

**The operator A.** `A γ := [ (1/w) · ∂̄γ ]`. Here `∂̄γ ∈ C^∞_c(Ω)` and `1/w` is continuous on `Ω`, so `(1/w)∂̄γ` is continuous with compact support in `Ω`, hence in `H`. Moreover:
- `‖Aγ‖²_H = ∫_Ω |∂̄γ|²/w`;
- `A` is ℂ-linear, because `dbar` is ℂ-linear (W3 with constants).

**The functional ℓ.** `ℓ γ := −∫ g γ`.
- `g` is locally integrable on `Ω`: on a compact `L ⊆ Ω`, `K ≥ k_L > 0`, so `∫_L |g|² ≤ ‖g‖²_K / k_L`.
- Hence `gγ` is integrable and `ℓ` is well defined and linear.

**The bound.** By Cauchy–Schwarz, writing `gγ = (g K^{1/2}) · (γ K^{-1/2})`:
`|ℓ γ|² ≤ (∫_Ω |g|² K)(∫_Ω |γ|²/K) ≤ ‖g‖²_K · ‖Aγ‖²_H`, by (AP).
So the abstract lemma applies with `C = ‖g‖_K`.

**Conclusion.** We get `u ∈ H` with `‖u‖_H ≤ ‖g‖_K` and `−∫ gγ = ⟪u, Aγ⟫_H = ∫_Ω \bar u · (1/w)∂̄γ · w = ∫_Ω \bar u ∂̄γ`.
- Put `U := conj ∘ (representative of u)` on `Ω`, and `U := 0` off `Ω`.
- Then `∫ U ∂̄γ = ∫_Ω U ∂̄γ = −∫ g γ`, since `∂̄γ = 0` off `Ω`.
- `∫_Ω |U|² w = ‖u‖² ≤ ‖g‖²_K`.
- `U` is locally integrable on `Ω`: `w` is bounded below on compacts, the same argument as for `g`. ∎

## Lean statements

```lean
theorem exists_inner_eq_of_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {D : Type*} [AddCommGroup D] [Module ℂ D] (A : D →ₗ[ℂ] H) (ℓ : D →ₗ[ℂ] ℂ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ d, ‖ℓ d‖ ≤ C * ‖A d‖) :
    ∃ u : H, ‖u‖ ≤ C ∧ ∀ d, ℓ d = inner ℂ u (A d)

/-- Test functions on `Ω` as a `ℂ`-submodule of `ℂ → ℂ`. -/
def testFunctions (Ω : Set ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {α | ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ω}
  add_mem' := ...
  zero_mem' := ...
  smul_mem' := ...

theorem weighted_dbar_duality {Ω : Set ℂ} (hΩ : IsOpen Ω) {w K : ℂ → ℝ}
    (hw : ContinuousOn w Ω) (hw0 : ∀ z ∈ Ω, 0 < w z)
    (hK : ContinuousOn K Ω) (hK0 : ∀ z ∈ Ω, 0 < K z)
    (hAP : ∀ γ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) γ → HasCompactSupport γ → tsupport γ ⊆ Ω →
      ∫⁻ z in Ω, ENNReal.ofReal (‖γ z‖ ^ 2 / K z) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 / w z))
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hgK : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * K z) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * w z) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * K z) ∧
      IsWeakDbarSol Ω U g
```

## Notes from the independent review (recommended Lean route)

The `withDensity` route is awkward: `w` is only `ContinuousOn Ω`, and representatives of `u` are only defined a.e. for `w·dm`. Use instead:
* `H := L²(volume.restrict Ω)` (`Lp ℂ 2 (volume.restrict Ω)`);
* `A γ := w^{-1/2} · ∂̄γ`;
* `U := w^{-1/2} · conj(u)` on `Ω`, and `0` off `Ω`.

Then `‖Aγ‖² = ∫_Ω |∂̄γ|²/w`, `⟪u, Aγ⟫ = ∫ U ∂̄γ` and `∫_Ω |U|² w = ‖u‖²`.

Further points:
* Do Cauchy–Schwarz in `ℝ≥0∞` (`ENNReal.lintegral_mul_le_Lp_mul_Lq`, `enorm_integral_le_lintegral_enorm`) to match the `∫⁻` hypotheses.
* Build `f₀` as `(ker A).liftQ ℓ h ∘ₗ A.quotKerEquivRange.symm`, then `LinearMap.mkContinuous`.
* `MeasureTheory.L2.inner_def` gives `⟪f, g⟫ = ∫ ⟪f a, g a⟫`; on `ℂ`, `⟪x, y⟫ = conj x * y`.
