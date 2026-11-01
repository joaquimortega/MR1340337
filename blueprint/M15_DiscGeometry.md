# M15 — Geometry of the unit disc: Möbius maps, invariant Laplacian, separated sets

**Lean file:** `BerndtssonOrtegaCerda/Disc/Geometry.lean`
**Depends on:** M00, M01 (W8, W9), M02, M04 (the counting-by-area technique). Mathlib:
- `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` (change of variables);
- `Complex.ofReal`, `DifferentiableOn` of rational functions.

**Used by:** M16, M17, M18, M19.

Notation: `φ_a := mobius a` and `ρ = pseudoHyp`.

## Mathematics

**G1. Möbius maps.** For `a ∈ 𝔻`, `φ_a(ζ) = (a − ζ)/(1 − āζ)` is holomorphic on `{ζ : āζ ≠ 1} ⊇ closedBall 0 1`.
- `φ_a(a) = 0` and `φ_a(0) = a`.
- `φ_a ∘ φ_a = id` on `𝔻`.
- `φ_a(𝔻) = 𝔻`.

**G2. The key identity.** `1 − |φ_a(ζ)|² = (1 − |a|²)(1 − |ζ|²)/|1 − āζ|²`. Pure algebra: expand `|1 − āζ|² − |a − ζ|²`.

**G3. Derivative.** `φ_a'(ζ) = −(1 − |a|²)/(1 − āζ)²`. Hence, by G2,
`|φ_a'(ζ)| = (1 − |φ_a(ζ)|²)/(1 − |ζ|²)`.

**G4. Chain rule for `lap` with holomorphic maps.** If `F` is holomorphic near `z` and `u` is `C²` near `F(z)`, then
`lap (u ∘ F)(z) = lap u (F z) · |F'(z)|²`.
- Proof: `D(u∘F)(z)w = Du(F z)(F'(z) w)`. Wirtinger: `dz(u∘F) = (dz u ∘ F)·F'` and `dbar(u∘F) = (dbar u ∘ F)·\overline{F'}`.
- Then `dz dbar (u∘F) = (dz dbar u ∘ F) |F'|²`, since `\overline{F'}` is antiholomorphic: `dz \overline{F'} = 0`.

Combining with G3: **`invLap (u ∘ φ_a) z = invLap u (φ_a z)`** for `z ∈ 𝔻` and `u ∈ C²(𝔻)`.

**G5. Invariance of `ρ` and symmetry.**
- `ρ(φ_a u, φ_a v) = ρ(u, v)`, i.e. `|φ_{φ_a u}(φ_a v)| = |φ_u(v)|`. This follows from G2 applied twice, or from the explicit identity `φ_a u − φ_a v = (1−|a|²)(v − u)/((1−āu)(1−āv))`, together with the analogous formula for `1 − \overline{φ_a u} φ_a v`.
- Symmetry: `|φ_z(ζ)| = |φ_ζ(z)|` (immediate).

**G6. ρ is a metric on 𝔻.** In particular the triangle inequality `ρ(u,w) ≤ ρ(u,v) + ρ(v,w)` holds.
- Proof (classical): by G5, reduce to `v = 0`. Then show `|φ_u(w)| ≤ (|u| + |w|)/(1 + |u||w|) ≤ |u| + |w|`.
- Equivalently `1 − |φ_u w|² = (1 − |u|²)(1−|w|²)/|1 − ūw|² ≥ (1 − |u|²)(1 − |w|²)/(1 + |u||w|)²`, and `1 − ((|u|+|w|)/(1+|u||w|))²` equals the right-hand side.

**G7. Pseudo-hyperbolic discs `Δ_ρ(a,s) := {z ∈ 𝔻 : ρ(a,z) < s}`, `0 < s < 1`.**
- Writing `z = φ_a(w)` with `|w| < s` gives `z − a = −w(1−|a|²)/(1 − āw)`. Hence `|w|(1−|a|²)/2 ≤ |z − a| ≤ |w|(1−|a|²)/(1 − s)`. Consequently
  `ball a (s(1−|a|²)/2) ⊆ Δ_ρ(a,s) ⊆ ball a (s(1−|a|²)/(1−s))`.
  The left ball lies in `𝔻`, because `|a| + (1−|a|²)/2 < 1`.
- For `z ∈ Δ_ρ(a,s)`, by G2:
  `(1−s)/(1+s) · (1−|a|²) ≤ 1 − |z|² ≤ (1+s)/(1−s) · (1 − |a|²)`.
  - Proof: write `z = φ_a(w)` with `|w| < s`. G2 with the roles exchanged gives `1 − |z|² = (1−|a|²)(1−|w|²)/|1 − āw|²`.
  - `(1−|w|²)/|1−āw|² ∈ [(1−s)/(1+s), (1+s)/(1−s)]`. Use `1 − |w| ≤ |1 − āw| ≤ 1 + |w|`: the upper bound is `(1−|w|²)/(1−|w|)² = (1+|w|)/(1−|w|)`, the lower bound is `(1−|w|)/(1+|w|)`. (Corrected by the implementer: the cruder bound `|1 − āw| ≥ 1 − s` is too weak.)
  - (The naive bounds `|1 − āz| ≤ 1 + |a||z|` do not give the upper estimate uniformly as `|a| → 1`.)
  - Precise constants are irrelevant; state them as `C(s)`.
- Area: `πs²(1−|a|²)²/4 ≤ m(Δ_ρ(a,s)) ≤ πs²(1−|a|²)²/(1−s)²`.

**G8. Invariant measure.** `∫_𝔻 f(φ_a ζ) dλ(ζ) = ∫_𝔻 f dλ`, where `dλ = invDensity · dm`. This is change of variables with Jacobian `|φ_a'|²` together with G3.

**G9. Separated sets in 𝔻.** Suppose `Γ ⊆ 𝔻` with `ρ(v,w) ≥ ε` for distinct `v, w ∈ Γ`.
- The discs `Δ_ρ(w, ε/2)` are pairwise disjoint (G6).
- `#(Γ ∩ Δ_ρ(z,s)) ≤ N(s, ε)` uniformly in `z`. Proof: by G5, take `z = 0`. Points `w ∈ Δ_ρ(0,s) = ball 0 s` have disjoint discs `Δ_ρ(w,ε/2)`. Each contains the Euclidean ball `ball w (ε(1−s²)/4)` (G7). All lie in `𝔻`, so `N ≤ 16/(ε²(1−s²)²)`.
- Bounded overlap: `∑_{w∈Γ} ∫_{Δ_ρ(w,s)} F ≤ N(s,ε) ∫_𝔻 F` for measurable `F ≥ 0`.
- `Γ` is countable, relatively closed in `𝔻`, and null. `𝔻 ∖ Γ` is open.
- Local finiteness in `𝔻`: `Γ ∩ K` is finite for compact `K ⊆ 𝔻`.

**G10. Sanity checks.**
- `lap (−log(1 − ‖z‖²)) = (1 − |z|²)⁻²` on `𝔻`, by W9 with `F(t) = −log(1−t)`: `F' + tF'' = 1/(1−t) + t/(1−t)² = 1/(1−t)²`.
- Hence `invLap (α log(1/(1−|z|²))) = α`. This is the weight of Theorems C/D.
- Also `|dz(−log(1−|z|²))|² = |z|²/(1−|z|²)² ≤ lap(...)`, which is the paper's (10), used in M16.

## Lean statements

```lean
theorem mobius_mem_disc {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) : mobius a ζ ∈ 𝔻
theorem mobius_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) : mobius a (mobius a ζ) = ζ
theorem mobius_self (a : ℂ) : mobius a a = 0
theorem mobius_zero (a : ℂ) : mobius a 0 = a
theorem one_sub_normSq_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    1 - ‖mobius a ζ‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 - conj a * ζ‖ ^ 2
theorem differentiableOn_mobius {a : ℂ} (ha : a ∈ 𝔻) : DifferentiableOn ℂ (mobius a) 𝔻
theorem deriv_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    deriv (mobius a) ζ = -(1 - ‖a‖ ^ 2 : ℂ) / (1 - conj a * ζ) ^ 2
theorem norm_deriv_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    ‖deriv (mobius a) ζ‖ = (1 - ‖mobius a ζ‖ ^ 2) / (1 - ‖ζ‖ ^ 2)
theorem lap_comp_holomorphic {u : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w)
    (hu : ContDiffAt ℝ 2 u (F z)) (hF2 : ContDiffAt ℝ 2 F z) :
    lap (u ∘ F) z = lap u (F z) * ‖deriv F z‖ ^ 2
theorem invLap_comp_mobius {u : ℂ → ℝ} {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻)
    (hu : ContDiffAt ℝ 2 u (mobius a z)) :
    invLap (u ∘ mobius a) z = invLap u (mobius a z)
theorem pseudoHyp_comm (z ζ : ℂ) : pseudoHyp z ζ = pseudoHyp ζ z
theorem pseudoHyp_mobius {a u v : ℂ} (ha : a ∈ 𝔻) (hu : u ∈ 𝔻) (hv : v ∈ 𝔻) :
    pseudoHyp (mobius a u) (mobius a v) = pseudoHyp u v
theorem pseudoHyp_triangle {u v w : ℂ} (hu : u ∈ 𝔻) (hv : v ∈ 𝔻) (hw : w ∈ 𝔻) :
    pseudoHyp u w ≤ pseudoHyp u v + pseudoHyp v w
theorem ball_subset_pseudoBall {a : ℂ} (ha : a ∈ 𝔻) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Metric.ball a (s * (1 - ‖a‖ ^ 2) / 2) ⊆ {z ∈ 𝔻 | pseudoHyp a z < s}
theorem pseudoBall_subset_ball {a : ℂ} (ha : a ∈ 𝔻) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    {z ∈ 𝔻 | pseudoHyp a z < s} ⊆ Metric.ball a (s * (1 - ‖a‖ ^ 2) / (1 - s))
theorem one_sub_normSq_comparable {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) {s : ℝ} (hs1 : s < 1)
    (hρ : pseudoHyp a z < s) :
    (1 - s) / (1 + s) * (1 - ‖a‖ ^ 2) ≤ 1 - ‖z‖ ^ 2 ∧
      1 - ‖z‖ ^ 2 ≤ (1 + s) / (1 - s) * (1 - ‖a‖ ^ 2)
theorem integral_comp_mobius {f : ℂ → ℝ} {a : ℂ} (ha : a ∈ 𝔻) :
    ∫ ζ in 𝔻, f (mobius a ζ) * invDensity ζ = ∫ ζ in 𝔻, f ζ * invDensity ζ
theorem IsDiskSeparated.exists_ncard_le {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {s : ℝ}
    (hs1 : s < 1) : ∃ N : ℕ, ∀ z ∈ 𝔻, {w ∈ Γ | pseudoHyp z w < s}.ncard ≤ N
theorem IsDiskSeparated.finite_pseudoBall {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {s : ℝ}
    (hs1 : s < 1) (z : ℂ) (hz : z ∈ 𝔻) : {w ∈ Γ | pseudoHyp z w < s}.Finite
theorem IsDiskSeparated.isOpen_diff {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) : IsOpen (𝔻 \ Γ)
theorem IsDiskSeparated.volume_eq_zero {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) : volume Γ = 0
theorem IsDiskSeparated.exists_tsum_lintegral_le {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {s : ℝ}
    (hs1 : s < 1) : ∃ N : ℕ, ∀ F : ℂ → ℝ≥0∞, Measurable F →
      ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < s}, F z ≤ (N : ℝ≥0∞) * ∫⁻ z in 𝔻, F z
theorem lap_neg_log_one_sub_normSq {z : ℂ} (hz : z ∈ 𝔻) :
    lap (fun w ↦ -Real.log (1 - ‖w‖ ^ 2)) z = (1 - ‖z‖ ^ 2)⁻¹ ^ 2
theorem invLap_log_bergman (α : ℝ) {z : ℂ} (hz : z ∈ 𝔻) :
    invLap (fun w ↦ α * Real.log (1 / (1 - ‖w‖ ^ 2))) z = α
```
