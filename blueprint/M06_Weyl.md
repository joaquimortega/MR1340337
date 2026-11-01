# M06 — Weyl's lemma for ∂̄ and an L² removable-singularity theorem

**Lean file:** `BerndtssonOrtegaCerda/Complex/Weyl.lean`
**Depends on:** M01, M02, M03, M05. Mathlib:
- `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` (`Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean`): the fundamental lemma of the calculus of variations;
- `exists_smooth_tsupport_subset` and `ContDiffBump` (cut-offs);
- `Complex.differentiableOn_update_limUnder_of_bddAbove`, or the `isLittleO` variant (removable singularities);
- `TopologicalSpace.IsSeparable` / Lindelöf, to cover an open set by countably many balls.

**Used by:** M07, M13, M18 (`h = f − U` is holomorphic; `U(z_j) = 0`).

## Mathematics

### 1. Weyl's lemma

**Claim.** Let `Ω ⊆ ℂ` be open and `u ∈ L¹_loc(Ω)` with `∫ u ∂̄α = 0` for all `α ∈ C^∞_c(Ω)`. Then there is `H` holomorphic on `Ω` with `u = H` a.e. on `Ω`.

*Proof, local step.* Fix a ball `B(a, R)` with `closedBall a R ⊆ Ω`. Choose `χ ∈ C^∞_c(B(a,R))` with `χ = 1` on `B(a, R/2)`. Define
`H_a := C[u ∂̄χ]`, i.e. `H_a(w) = (1/π) ∫ u(z) ∂̄χ(z) / (w − z) dm(z)`.

This is the Pompeiu formula `χu = C[∂̄(χu)]`, read with `∂̄u = 0`.

- `u∂̄χ` is integrable with compact support inside the annulus `R/2 ≤ |z − a| ≤ R`. By M05.5, `H_a` is holomorphic on `B(a, R/2)`.
- **Claim: `u = H_a` a.e. on `B(a, R/4)`.**
  - Let `β ∈ C^∞_c(B(a,R/4))` and put `B := C[β]`. By M05.4 it is smooth with `∂̄B = β`.
  - Then `χB ∈ C^∞_c(Ω)`, and `∂̄(χB) = B ∂̄χ + χβ = B∂̄χ + β`, since `χ = 1` on `supp β`.
  - By hypothesis, `0 = ∫ u ∂̄(χB) = ∫ u ∂̄χ · B + ∫ u β`.
  - By Fubini, `∫ u ∂̄χ · B = ∫_w β(w) (1/π) ∫_z u(z)∂̄χ(z)/(z − w) dm(z) dm(w) = −∫ β H_a`.
  - Fubini applies: `u∂̄χ` is integrable with support at distance `≥ R/4` from `supp β`, so the kernel `1/(z−w)` is bounded on the relevant product set.
  - Hence `∫ β (u − H_a) = 0` for all `β ∈ C^∞_c(B(a,R/4))`.

  By the fundamental lemma (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), `u = H_a` a.e. on `B(a,R/4)`.

*Proof, gluing step.* For each `x ∈ Ω`, pick a ball `B_x ⊆ Ω` and `H_x` holomorphic on `B_x` with `u = H_x` a.e. on `B_x`. Define `H(x) := H_x(x)`.

- On `B_x ∩ B_y`, `H_x = H_y` a.e. Both are continuous and nonempty open sets have positive measure, so `H_x = H_y` everywhere on `B_x ∩ B_y`.
- Hence `H = H_x` on `B_x`, so `H` is holomorphic on `Ω`.
- `Ω` is covered by countably many `B_x` (Lindelöf), so `u = H` a.e. on `Ω`. ∎

**Corollary (continuous version).** If moreover `u` is continuous on `Ω`, then `u = H` on `Ω`. In particular `u` is holomorphic.

### 2. Removable singularities under an L² condition

**Claim.** Suppose `u` is holomorphic on `B(a,R) ∖ {a}` and `I := ∫_{B(a,R)} |u|²/|z − a|² dm < ∞`. Then `u` extends holomorphically to `B(a,R)`, and the extension vanishes at `a`.

*Proof.*
- Let `0 < |z − a| = d < R/3`. The ball `B(z, d/2)` lies in the punctured ball, so by M03.1
  `|u(z)|² ≤ (4/(πd²)) ∫_{B(z,d/2)} |u|²`.
- On `B(z,d/2)` we have `|w − a| ≤ 3d/2`, so `1 ≤ (9d²/4)/|w−a|²`. Hence
  `|u(z)|² ≤ (9/π) ∫_{B(a, 3d/2)∖{a}} |u|²/|w−a|²`.
- This tends to `0` as `d → 0`, by dominated (or monotone) convergence, since `I < ∞` and the singleton has measure zero.
- Hence `u(z) → 0` as `z → a`. In particular `u` is bounded near `a`. Riemann's theorem (Mathlib `differentiableOn_update_limUnder_of_bddAbove`) gives a holomorphic extension, whose value at `a` is `lim u = 0`. ∎

## Lean statements

```lean
theorem weyl_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h : ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ᵐ z ∂(volume.restrict Ω), u z = H z

theorem IsWeakDbarSol.exists_holomorphic {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (h : IsWeakDbarSol Ω u 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ᵐ z ∂(volume.restrict Ω), u z = H z

theorem IsWeakDbarSol.sub {Ω : Set ℂ} {u₁ u₂ g₁ g₂ : ℂ → ℂ} (h₁ : IsWeakDbarSol Ω u₁ g₁)
    (h₂ : IsWeakDbarSol Ω u₂ g₂) : IsWeakDbarSol Ω (u₁ - u₂) (g₁ - g₂)

theorem IsWeakDbarSol.mono {Ω Ω' : Set ℂ} {u g : ℂ → ℂ} (h : IsWeakDbarSol Ω u g)
    (hΩ : Ω' ⊆ Ω) : IsWeakDbarSol Ω' u g

theorem differentiableOn_of_isWeakDbarSol_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hc : ContinuousOn u Ω) (h : IsWeakDbarSol Ω u 0) : DifferentiableOn ℂ u Ω

theorem removable_of_lintegral_div_normSq {u : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : DifferentiableOn ℂ u (Metric.ball a R \ {a}))
    (hL2 : ∫⁻ z in Metric.ball a R, ENNReal.ofReal (‖u z‖ ^ 2 / ‖z - a‖ ^ 2) < ∞) :
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U (Metric.ball a R) ∧ U a = 0 ∧
      ∀ z ∈ Metric.ball a R \ {a}, U z = u z
```

## Alternative (if the Cauchy-transform route is awkward)

Use mollification. Let `u_ε = u ⋆ η_ε` with radial bumps `η_ε`.
- `u_ε` is smooth on `Ω_ε` with `∂̄u_ε = 0` (test the weak equation against `η_ε(x − ·)`). By (W2), `u_ε` is holomorphic.
- `u_ε ⋆ η_δ = u_ε` (mean value property over radial bumps), and `(u ⋆ η_ε) ⋆ η_δ = (u ⋆ η_δ) ⋆ η_ε` by Fubini. Hence `u_ε = u_δ` on `Ω_{ε+δ}`.
- `u_ε → u` a.e. by `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`.

## Notes from the independent review (Lean route)

* `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` uses *real* test functions `g : E → ℝ` (with `g x • f x`) and concludes `∀ᵐ x ∂μ, x ∈ U → f x = 0`. Take `β = ofReal ∘ g`.
* Gluing: `MeasureTheory.Measure.eqOn_open_of_ae_eq` and `TopologicalSpace.countable_cover_nhdsWithin`.
* Removability: `|u(z)|² ≤ 9I/π` for all `0 < |z − a| < R/3` gives `BddAbove` for `Complex.differentiableOn_update_limUnder_of_bddAbove` directly. `U(a) = 0` follows from M02.4: otherwise `∫|U|²/|z−a|² = ∞`.
* `IsWeakDbarSol.congr` (new): the right-hand side only matters on `Ω`. Used in M07 step 3.
