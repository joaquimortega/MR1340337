# M04 — Uniformly separated sets in ℂ

**Lean file:** `BerndtssonOrtegaCerda/Geometry/Separated.lean`
**Depends on:** M00, M02 (area of discs). Mathlib: `Set.Finite`, `Set.ncard`, `MeasureTheory.measure_biUnion_le`, `lintegral_tsum`, `Set.Countable.measure_zero`.
**Used by:** M11, M12, M13, M14.

Throughout, `hε : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → ε ≤ dist a b` with `ε > 0`.

## Mathematics

1. **Disjoint half-balls.** The balls `ball a (ε/2)`, `a ∈ Γ`, are pairwise disjoint, by the triangle inequality.
2. **Uniform counting bound.** The balls `ball a (ε/2)` with `a ∈ Γ ∩ ball z R` are disjoint and contained in `ball z (R + ε/2)`. Comparing areas: `#(Γ ∩ ball z R) · π(ε/2)² ≤ π(R + ε/2)²`. So
   `#(Γ ∩ ball z R) ≤ N(R) := ⌊(2R/ε + 1)²⌋`.
   In particular `Γ ∩ ball z R` is finite. Prove finiteness first: any finite subset has at most `N(R)` elements, by the area argument.
3. **Topology and measure.** `Γ` is countable (it is a countable union of the finite sets `Γ ∩ ball 0 n`). Hence `volume Γ = 0`. `Γ` is closed: a limit point `p` of `Γ` would have two distinct points of `Γ` in `ball p (ε/2)`.
4. **Bounded overlap.** For every `z`, `#{a ∈ Γ : z ∈ ball a R} = #(Γ ∩ ball z R) ≤ N(R)`. Hence, for measurable `F ≥ 0`,
   `∑_{a∈Γ} ∫_{ball a R} F = ∫ F · ∑_a 1_{ball a R} ≤ N(R) ∫ F`.
   Use `lintegral_tsum` and the pointwise bound on the sum of indicators.
5. **Disjoint version.** `∑_{a∈Γ} ∫_{ball a (ε/2)} F ≤ ∫ F`.
6. **Local finiteness.** The family `(ball a R)_{a ∈ Γ}` is locally finite. Hence sums `∑'_{a∈Γ} f_a(z)`, with `f_a` supported in `ball a R`, are locally finite sums. On `ball z₀ 1` such a sum equals the finite sum over `Γ ∩ ball z₀ (R+1)`. This is used to prove smoothness of the auxiliary weights (M12, M13).

## Lean statements

```lean
variable {Γ : Set ℂ} {ε : ℝ}

theorem pairwiseDisjoint_ball_of_sep (hε : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → ε ≤ dist a b) :
    Γ.PairwiseDisjoint (fun a ↦ Metric.ball a (ε / 2))

theorem IsSeparated.finite_inter_ball (hΓ : IsSeparated Γ) (z : ℂ) (R : ℝ) :
    (Γ ∩ Metric.ball z R).Finite

theorem IsSeparated.exists_ncard_le (hΓ : IsSeparated Γ) (R : ℝ) :
    ∃ N : ℕ, ∀ z : ℂ, (Γ ∩ Metric.ball z R).ncard ≤ N

theorem IsSeparated.countable (hΓ : IsSeparated Γ) : Γ.Countable

theorem IsSeparated.volume_eq_zero (hΓ : IsSeparated Γ) : volume Γ = 0

theorem IsSeparated.isClosed (hΓ : IsSeparated Γ) : IsClosed Γ

theorem IsSeparated.mono {Γ' : Set ℂ} (hΓ : IsSeparated Γ) (h : Γ' ⊆ Γ) : IsSeparated Γ'

theorem IsSeparated.exists_tsum_lintegral_ball_le (hΓ : IsSeparated Γ) (R : ℝ) :
    ∃ N : ℕ, ∀ F : ℂ → ℝ≥0∞, Measurable F →
      ∑' a : Γ, ∫⁻ z in Metric.ball (a : ℂ) R, F z ≤ (N : ℝ≥0∞) * ∫⁻ z, F z

theorem tsum_lintegral_ball_le_of_sep (hε0 : 0 < ε)
    (hε : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → ε ≤ dist a b) (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    ∑' a : Γ, ∫⁻ z in Metric.ball (a : ℂ) (ε / 2), F z ≤ ∫⁻ z, F z

theorem IsSeparated.locallyFinite_ball (hΓ : IsSeparated Γ) (R : ℝ) :
    LocallyFinite (fun a : Γ ↦ Metric.ball (a : ℂ) R)
```
