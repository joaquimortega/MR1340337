# M11 — From disc counts to smooth-kernel sums

**Lean file:** `BerndtssonOrtegaCerda/Potential/DensityTransfer.lean`
**Depends on:** M00, M04 (separated sets: finiteness and local finiteness), M10 (kernel comparisons).
**Used by:** M12, M13, M14.

## Role in the paper

[p. 113] "Assume now that Γ is thin with respect to Δφ. This means precisely that for some large enough `r` and some positive `δ`: `πν∗χ_r < Δφ − δ`." The analogous statement for dense sequences is on p. 115/116. Here `πν∗χ_r(z) = n(Γ ∩ Δ(z,r))/r²`.

We need the same with the smooth kernel `ρ` of M10 in place of `χ_r`, at the cost of halving `δ`.

## Definition

```lean
/-- `∑_{w ∈ Γ} ρ(z − w)`; a locally finite sum when `Γ` is separated. -/
def kernelSum (a b : ℝ) (Γ : Set ℂ) (z : ℂ) : ℝ := ∑' w : Γ, kernel a b (z - w)
```

## Mathematics

1. **Finite sums.** If `Γ` is separated, then for every `z` only the finitely many `w ∈ Γ ∩ ball z √b` contribute. So `kernelSum a b Γ z = ∑_{w ∈ (Γ ∩ ball z √b).toFinset} ρ(z − w)`, and the family is summable.
2. **Comparison with counts** (M10.2):
   - `kernelSum a b Γ z ≤ (πa)⁻¹ · #(Γ ∩ ball z √b)`;
   - `kernelSum a b Γ z ≥ (πb)⁻¹ · #(Γ ∩ ball z √a)`.
3. **Smoothness.** `kernelSum a b Γ` is `C^∞`. It is locally a finite sum of translates of `ρ` (M04.6), and its Laplacian is the sum of the Laplacians.
4. **Thin ⇒ kernel thin.** Suppose `IsThin φ Γ` with `r, δ`, and `lap φ ≤ M`. Put `b = r²` and `a = θ r²`, where `θ := max(1/2, 1 − δ/(2(M + 1)))`, so `θ ∈ [1/2, 1)`.
   - Then `π kernelSum ≤ a⁻¹ n = θ⁻¹ n/r² < θ⁻¹ (L − δ)`, with `n = #(Γ ∩ ball z r)` and `L = lap φ z`.
   - We need `θ⁻¹(L − δ) ≤ L − δ/2`, i.e. `(1−θ)L ≤ δ(1 − θ/2)`.
   - `L > δ > 0` here, because `n ≥ 0`. So `(1−θ)L ≤ (1−θ)M ≤ δ/2 ≤ δ(1 − θ/2)`.

   **Conclusion:** `π kernelSum a b Γ z ≤ lap φ z − δ/2` for all `z`.
5. **Dense ⇒ kernel dense.** Suppose `IsDenseFor φ Γ` with `r, δ`, `0 ≤ lap φ ≤ M`, and `Γ` separated (so counts are finite). Put `a = r²` and `b = r²/θ`, where `θ := max(3/4, 1 − δ/(4(M + 1)))`.
   - Then `π kernelSum ≥ b⁻¹ n = θ n/r² > θ(L + δ)`.
   - We need `θ(L + δ) ≥ L + δ/2`, i.e. `(1−θ)L ≤ θδ − δ/2`.
   - The right side is `≥ δ/4`, and `(1−θ)L ≤ (1−θ)M ≤ δ/4`.

   **Conclusion:** `lap φ z + δ/2 ≤ π kernelSum a b Γ z` for all `z`.

(The paper writes "for some large r" on p. 116, and passes from `ν` to a smoothed `ν` while keeping the same `r`. The comparison above makes this step precise; see NOTEBOOK.)

## Lean statements

```lean
theorem IsSeparated.kernelSum_eq_sum {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (z : ℂ) :
    kernelSum a b Γ z =
      ∑ w ∈ (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset, kernel a b (z - w)
theorem IsSeparated.contDiff_kernelSum {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (kernelSum a b Γ)
theorem IsSeparated.kernelSum_nonneg {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (z : ℂ) : 0 ≤ kernelSum a b Γ z
theorem IsSeparated.kernelSum_le_ncard {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (z : ℂ) :
    kernelSum a b Γ z ≤ (Real.pi * a)⁻¹ * (Γ ∩ Metric.ball z (Real.sqrt b)).ncard
theorem IsSeparated.ncard_le_kernelSum {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (z : ℂ) :
    (Real.pi * b)⁻¹ * (Γ ∩ Metric.ball z (Real.sqrt a)).ncard ≤ kernelSum a b Γ z
theorem IsSeparated.exists_kernelSum_bdd {Γ : Set ℂ} (hΓ : IsSeparated Γ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : ∃ C : ℝ, ∀ z, kernelSum a b Γ z ≤ C
theorem thin_kernel {φ : ℂ → ℝ} {Γ : Set ℂ} {M : ℝ} (hΓ : IsSeparated Γ)
    (hM : ∀ z, lap φ z ≤ M) (h : IsThin φ Γ) :
    ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ 0 < δ ∧ ∀ z, Real.pi * kernelSum a b Γ z ≤ lap φ z - δ
theorem dense_kernel {φ : ℂ → ℝ} {Γ : Set ℂ} {M : ℝ} (hΓ : IsSeparated Γ)
    (hM : ∀ z, lap φ z ≤ M) (h0 : ∀ z, 0 ≤ lap φ z) (h : IsDenseFor φ Γ) :
    ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ 0 < δ ∧ ∀ z, lap φ z + δ ≤ Real.pi * kernelSum a b Γ z
```

## Notes from the independent review

* **Smoothness of locally finite sums** (also M12.1, M13.1). Mathlib's `contDiff_tsum` needs summable global derivative bounds, which fail for translates over infinite Γ. Prove smoothness pointwise instead:
  - on a neighbourhood of `z₀`, the sum equals a finite sum (`tsum_eq_sum` with the finite set `Γ ∩ ball z₀ (√b + 1)`, by M04.6);
  - this gives `ContDiffAt` at each point;
  - finish with `contDiff_iff_contDiffAt`.
* In `dense_kernel` only `M ≥ 0` is really needed, not `lap φ ≥ 0`.

## Implementation note (as formalized)

The Lean proofs use simpler witnesses than the `θ = max(…)` choices above:
* **Thin:** `η = δ/(2(M+1))`, `a = r²/(1+η)`, `b = r²`; the output margin is `δ/2`. `M > 0` follows from `IsThin` at `z = 0`.
* **Dense:** `η = δ/(2M+δ+1)`, `a = r²`, `b = r²(1+η)`; the output margin is `δ/2`. The `Infinite` alternative is excluded by separation.

General helpers for locally finite sums over separated sets are in this file: `IsSeparated.tsum_eq_sum_of_support_subset_ball`, `IsSeparated.eventually_tsum_eq_sum_of_support_subset_ball`, and the `contDiffAt` / `contDiffOn` / `contDiff` versions `IsSeparated.contDiff…_tsum_of_support_subset_ball`.

