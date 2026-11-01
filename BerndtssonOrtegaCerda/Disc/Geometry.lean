import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Geometry.Separated

/-!
# M15 — Geometry of the unit disc: Möbius maps, invariant Laplacian, separated sets

See `blueprint/M15_DiscGeometry.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Elementary facts about the disc and Möbius maps -/

theorem norm_lt_one_of_mem_disc {z : ℂ} (hz : z ∈ 𝔻) : ‖z‖ < 1 := by
  simpa using hz

theorem mem_disc_iff_norm_lt_one {z : ℂ} : z ∈ 𝔻 ↔ ‖z‖ < 1 := by
  simp

theorem one_sub_normSq_pos {z : ℂ} (hz : z ∈ 𝔻) : 0 < 1 - ‖z‖ ^ 2 := by
  have h := norm_lt_one_of_mem_disc hz
  nlinarith [norm_nonneg z]

/-- `‖1 - ā ζ‖ ≥ 1 - ‖a‖ ‖ζ‖`. -/
theorem one_sub_mul_le_norm_one_sub_conj_mul (a ζ : ℂ) :
    1 - ‖a‖ * ‖ζ‖ ≤ ‖1 - conj a * ζ‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (conj a * ζ)
  simpa [norm_mul, Complex.norm_conj] using h

/-- `‖1 - ā ζ‖ ≤ 1 + ‖a‖ ‖ζ‖`. -/
theorem norm_one_sub_conj_mul_le (a ζ : ℂ) : ‖1 - conj a * ζ‖ ≤ 1 + ‖a‖ * ‖ζ‖ := by
  have h := norm_sub_le (1 : ℂ) (conj a * ζ)
  simpa [norm_mul, Complex.norm_conj] using h

theorem one_sub_conj_mul_ne_zero {a ζ : ℂ} (h : ‖a‖ * ‖ζ‖ < 1) : 1 - conj a * ζ ≠ 0 := by
  intro h0
  have := one_sub_mul_le_norm_one_sub_conj_mul a ζ
  rw [h0, norm_zero] at this
  linarith

theorem norm_mul_lt_one {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) : ‖a‖ * ‖ζ‖ < 1 := by
  have h1 := norm_lt_one_of_mem_disc ha
  have h2 := norm_lt_one_of_mem_disc hζ
  nlinarith [norm_nonneg a, norm_nonneg ζ]

theorem one_sub_conj_mul_ne_zero_of_mem {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    1 - conj a * ζ ≠ 0 :=
  one_sub_conj_mul_ne_zero (norm_mul_lt_one ha hζ)

theorem norm_one_sub_conj_mul_pos {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    0 < ‖1 - conj a * ζ‖ :=
  norm_pos_iff.2 (one_sub_conj_mul_ne_zero_of_mem ha hζ)

/-- The key real identity `|1 - āζ|² - |a - ζ|² = (1 - |a|²)(1 - |ζ|²)`. -/
theorem norm_one_sub_conj_mul_sq_sub (a ζ : ℂ) :
    ‖1 - conj a * ζ‖ ^ 2 - ‖a - ζ‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re,
    conj_im, one_re, one_im]
  ring

theorem one_sub_conj_mul_self_ne_zero {a : ℂ} (ha : a ∈ 𝔻) : 1 - conj a * a ≠ 0 :=
  one_sub_conj_mul_ne_zero_of_mem ha ha

/-- `1 - ā a = 1 - |a|²` as complex numbers. -/
theorem one_sub_conj_mul_self (a : ℂ) : 1 - conj a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']
  push_cast
  ring

theorem norm_one_sub_conj_mul_self {a : ℂ} (ha : a ∈ 𝔻) : ‖1 - conj a * a‖ = 1 - ‖a‖ ^ 2 := by
  rw [one_sub_conj_mul_self, Complex.norm_of_nonneg (one_sub_normSq_pos ha).le]

theorem one_sub_normSq_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    1 - ‖mobius a ζ‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 - conj a * ζ‖ ^ 2 := by
  have hD := norm_one_sub_conj_mul_pos ha hζ
  rw [mobius, norm_div, div_pow, ← norm_one_sub_conj_mul_sq_sub, sub_div,
    div_self (by positivity)]

theorem mobius_mem_disc {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) : mobius a ζ ∈ 𝔻 := by
  have h := one_sub_normSq_mobius ha hζ
  have hpos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 - conj a * ζ‖ ^ 2 := by
    have := norm_one_sub_conj_mul_pos ha hζ
    have := one_sub_normSq_pos ha
    have := one_sub_normSq_pos hζ
    positivity
  rw [mem_disc_iff_norm_lt_one]
  have h2 : ‖mobius a ζ‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg (mobius a ζ)]

theorem mobius_self (a : ℂ) : mobius a a = 0 := by
  simp [mobius]

theorem mobius_zero (a : ℂ) : mobius a 0 = a := by
  simp [mobius]

theorem zero_mobius (ζ : ℂ) : mobius 0 ζ = -ζ := by
  simp [mobius]

theorem sub_mobius {a ζ : ℂ} (hζ : 1 - conj a * ζ ≠ 0) :
    a - mobius a ζ = ζ * (1 - conj a * a) / (1 - conj a * ζ) := by
  unfold mobius
  rw [eq_div_iff hζ, sub_mul, div_mul_cancel₀ _ hζ]
  ring

theorem mobius_sub_self {a ζ : ℂ} (hζ : 1 - conj a * ζ ≠ 0) :
    mobius a ζ - a = -(ζ * (1 - conj a * a)) / (1 - conj a * ζ) := by
  rw [← neg_sub, sub_mobius hζ, neg_div]

theorem one_sub_conj_mul_mobius {a ζ : ℂ} (hζ : 1 - conj a * ζ ≠ 0) :
    1 - conj a * mobius a ζ = (1 - conj a * a) / (1 - conj a * ζ) := by
  unfold mobius
  rw [eq_div_iff hζ, sub_mul, mul_assoc, div_mul_cancel₀ _ hζ]
  ring

theorem mobius_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) : mobius a (mobius a ζ) = ζ := by
  have h1 := one_sub_conj_mul_ne_zero_of_mem ha hζ
  have h2 := one_sub_conj_mul_self_ne_zero ha
  rw [mobius, sub_mobius h1, one_sub_conj_mul_mobius h1, div_div_div_cancel_right₀ h1,
    mul_div_cancel_right₀ _ h2]

theorem injOn_mobius {a : ℂ} (ha : a ∈ 𝔻) : InjOn (mobius a) 𝔻 := by
  intro x hx y hy hxy
  rw [← mobius_mobius ha hx, hxy, mobius_mobius ha hy]

theorem mobius_image_disc {a : ℂ} (ha : a ∈ 𝔻) : mobius a '' 𝔻 = 𝔻 := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact mobius_mem_disc ha hw
  · intro hz
    exact ⟨mobius a z, mobius_mem_disc ha hz, mobius_mobius ha hz⟩

/-! ### Derivative of the Möbius map -/

theorem hasDerivAt_mobius {a ζ : ℂ} (h : 1 - conj a * ζ ≠ 0) :
    HasDerivAt (mobius a) (-(1 - conj a * a) / (1 - conj a * ζ) ^ 2) ζ := by
  have h1 : HasDerivAt (fun w ↦ a - w) (-1) ζ := (hasDerivAt_id ζ).const_sub a
  have h2 : HasDerivAt (fun w ↦ 1 - conj a * w) (-(conj a * 1)) ζ :=
    ((hasDerivAt_id ζ).const_mul (conj a)).const_sub 1
  have := h1.div h2 h
  have e : ((fun w ↦ a - w) / fun w ↦ 1 - conj a * w) = mobius a := rfl
  rw [e] at this
  convert this using 1
  ring

theorem differentiableOn_mobius {a : ℂ} (ha : a ∈ 𝔻) : DifferentiableOn ℂ (mobius a) 𝔻 :=
  fun _ hζ ↦ (hasDerivAt_mobius (one_sub_conj_mul_ne_zero_of_mem ha hζ)).differentiableAt
    |>.differentiableWithinAt

theorem differentiableAt_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    DifferentiableAt ℂ (mobius a) ζ :=
  (hasDerivAt_mobius (one_sub_conj_mul_ne_zero_of_mem ha hζ)).differentiableAt

theorem eventually_differentiableAt_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    ∀ᶠ w in 𝓝 ζ, DifferentiableAt ℂ (mobius a) w :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) fun _ hw ↦ differentiableAt_mobius ha hw

theorem deriv_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    deriv (mobius a) ζ = -(1 - ‖a‖ ^ 2 : ℂ) / (1 - conj a * ζ) ^ 2 := by
  rw [(hasDerivAt_mobius (one_sub_conj_mul_ne_zero_of_mem ha hζ)).deriv, Complex.conj_mul']

theorem norm_deriv_mobius {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    ‖deriv (mobius a) ζ‖ = (1 - ‖mobius a ζ‖ ^ 2) / (1 - ‖ζ‖ ^ 2) := by
  have hD := norm_one_sub_conj_mul_pos ha hζ
  have hζ' := one_sub_normSq_pos hζ
  have ha' := one_sub_normSq_pos ha
  rw [deriv_mobius ha hζ, one_sub_normSq_mobius ha hζ, norm_div, norm_neg, norm_pow]
  have : (1 - (‖a‖ : ℂ) ^ 2) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_of_nonneg ha'.le]
  field_simp

/-! ### Möbius invariance of the pseudo-hyperbolic distance -/

theorem pseudoHyp_comm (z ζ : ℂ) : pseudoHyp z ζ = pseudoHyp ζ z := by
  unfold pseudoHyp mobius
  rw [norm_div, norm_div, norm_sub_rev z ζ]
  congr 1
  rw [← Complex.norm_conj (1 - conj z * ζ)]
  simp [mul_comm]

theorem pseudoHyp_self (z : ℂ) : pseudoHyp z z = 0 := by
  simp [pseudoHyp, mobius_self]

theorem pseudoHyp_zero_left (ζ : ℂ) : pseudoHyp 0 ζ = ‖ζ‖ := by
  simp [pseudoHyp, zero_mobius]

theorem pseudoHyp_zero_right (z : ℂ) : pseudoHyp z 0 = ‖z‖ := by
  simp [pseudoHyp, mobius_zero]

theorem pseudoHyp_nonneg (z ζ : ℂ) : 0 ≤ pseudoHyp z ζ := norm_nonneg _

theorem pseudoHyp_lt_one {z ζ : ℂ} (hz : z ∈ 𝔻) (hζ : ζ ∈ 𝔻) : pseudoHyp z ζ < 1 :=
  norm_lt_one_of_mem_disc (mobius_mem_disc hz hζ)

theorem mobius_sub_mobius {a u v : ℂ} (hu : 1 - conj a * u ≠ 0) (hv : 1 - conj a * v ≠ 0) :
    mobius a u - mobius a v =
      (1 - conj a * a) * (v - u) / ((1 - conj a * u) * (1 - conj a * v)) := by
  unfold mobius
  rw [div_sub_div _ _ hu hv]
  ring

theorem one_sub_conj_mobius_mul_mobius {a u v : ℂ} (hu : 1 - conj a * u ≠ 0)
    (hv : 1 - conj a * v ≠ 0) :
    1 - conj (mobius a u) * mobius a v =
      (1 - conj a * a) * (1 - conj u * v) / ((1 - a * conj u) * (1 - conj a * v)) := by
  have hu' : 1 - a * conj u ≠ 0 := by
    intro h
    apply hu
    have := congrArg conj h
    simpa using this
  unfold mobius
  simp only [map_div₀, map_sub, map_mul, conj_conj, map_one]
  rw [div_mul_div_comm, one_sub_div (mul_ne_zero hu' hv)]
  ring

theorem mobius_mobius_mobius {a u v : ℂ} (ha : a ∈ 𝔻) (hu : u ∈ 𝔻) (hv : v ∈ 𝔻) :
    mobius (mobius a u) (mobius a v) = -((1 - a * conj u) / (1 - conj a * u)) * mobius u v := by
  have h1 := one_sub_conj_mul_ne_zero_of_mem ha hu
  have h2 := one_sub_conj_mul_ne_zero_of_mem ha hv
  have h3 := one_sub_conj_mul_ne_zero_of_mem hu hv
  have h4 := one_sub_conj_mul_self_ne_zero ha
  have h5 : 1 - a * conj u ≠ 0 := by
    intro h
    apply h1
    have := congrArg conj h
    simpa using this
  have h6 : 1 - conj u * v ≠ 0 := h3
  rw [show mobius (mobius a u) (mobius a v) =
      (mobius a u - mobius a v) / (1 - conj (mobius a u) * mobius a v) from rfl,
    mobius_sub_mobius h1 h2, one_sub_conj_mobius_mul_mobius h1 h2, div_div_div_eq, mobius,
    neg_mul, div_mul_div_comm, ← neg_div, eq_div_iff (mul_ne_zero h1 h6), div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h4 h6))]
  ring

theorem pseudoHyp_mobius {a u v : ℂ} (ha : a ∈ 𝔻) (hu : u ∈ 𝔻) (hv : v ∈ 𝔻) :
    pseudoHyp (mobius a u) (mobius a v) = pseudoHyp u v := by
  have h1 := one_sub_conj_mul_ne_zero_of_mem ha hu
  unfold pseudoHyp
  rw [mobius_mobius_mobius ha hu hv, norm_mul, norm_neg, norm_div]
  have : ‖1 - a * conj u‖ = ‖1 - conj a * u‖ := by
    rw [← Complex.norm_conj (1 - conj a * u)]
    simp [mul_comm]
  rw [this, div_self (norm_ne_zero_iff.2 h1), one_mul]

/-- The core estimate behind the triangle inequality: `ρ(p, q) ≤ |p| + |q|`. -/
theorem pseudoHyp_le_norm_add_norm {p q : ℂ} (hp : p ∈ 𝔻) (hq : q ∈ 𝔻) :
    pseudoHyp p q ≤ ‖p‖ + ‖q‖ := by
  have h := one_sub_normSq_mobius hp hq
  have hD := norm_one_sub_conj_mul_pos hp hq
  have hDle := norm_one_sub_conj_mul_le p q
  have hp1 := norm_lt_one_of_mem_disc hp
  have hq1 := norm_lt_one_of_mem_disc hq
  have hp0 := norm_nonneg p
  have hq0 := norm_nonneg q
  set x := ‖p‖
  set y := ‖q‖
  set D := ‖1 - conj p * q‖
  have hnum : 0 ≤ (1 - x ^ 2) * (1 - y ^ 2) := by
    apply mul_nonneg <;> nlinarith
  have hD2 : D ^ 2 ≤ (1 + x * y) ^ 2 := by
    apply pow_le_pow_left₀ hD.le hDle
  have hle : (1 - x ^ 2) * (1 - y ^ 2) / (1 + x * y) ^ 2 ≤ (1 - x ^ 2) * (1 - y ^ 2) / D ^ 2 :=
    div_le_div_of_nonneg_left hnum (by positivity) hD2
  have hxy : 0 < 1 + x * y := by positivity
  have hid : 1 - (1 - x ^ 2) * (1 - y ^ 2) / (1 + x * y) ^ 2 = (x + y) ^ 2 / (1 + x * y) ^ 2 := by
    field_simp
    ring
  have hρ2 : pseudoHyp p q ^ 2 ≤ (x + y) ^ 2 := by
    have h1 : pseudoHyp p q ^ 2 ≤ (x + y) ^ 2 / (1 + x * y) ^ 2 := by
      unfold pseudoHyp
      linarith
    have h2 : (x + y) ^ 2 / (1 + x * y) ^ 2 ≤ (x + y) ^ 2 := by
      apply div_le_self (by positivity)
      nlinarith [mul_nonneg hp0 hq0]
    linarith
  exact (pow_le_pow_iff_left₀ (pseudoHyp_nonneg p q) (by positivity) two_ne_zero).1 hρ2

theorem pseudoHyp_triangle {u v w : ℂ} (hu : u ∈ 𝔻) (hv : v ∈ 𝔻) (hw : w ∈ 𝔻) :
    pseudoHyp u w ≤ pseudoHyp u v + pseudoHyp v w := by
  have e1 : pseudoHyp u w = pseudoHyp (mobius v u) (mobius v w) := (pseudoHyp_mobius hv hu hw).symm
  have e2 : pseudoHyp u v = ‖mobius v u‖ := by
    rw [← pseudoHyp_mobius hv hu hv, mobius_self, pseudoHyp_zero_right]
  have e3 : pseudoHyp v w = ‖mobius v w‖ := by
    rw [← pseudoHyp_mobius hv hv hw, mobius_self, pseudoHyp_zero_left]
  rw [e1, e2, e3]
  exact pseudoHyp_le_norm_add_norm (mobius_mem_disc hv hu) (mobius_mem_disc hv hw)

theorem lap_comp_holomorphic {u : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w)
    (hu : ContDiffAt ℝ 2 u (F z)) (hF2 : ContDiffAt ℝ 2 F z) :
    lap (u ∘ F) z = lap u (F z) * ‖deriv F z‖ ^ 2 := by
  sorry
theorem invLap_comp_mobius {u : ℂ → ℝ} {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻)
    (hu : ContDiffAt ℝ 2 u (mobius a z)) :
    invLap (u ∘ mobius a) z = invLap u (mobius a z) := by
  sorry
theorem ball_subset_pseudoBall {a : ℂ} (ha : a ∈ 𝔻) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Metric.ball a (s * (1 - ‖a‖ ^ 2) / 2) ⊆ {z ∈ 𝔻 | pseudoHyp a z < s} := by
  sorry
theorem pseudoBall_subset_ball {a : ℂ} (ha : a ∈ 𝔻) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    {z ∈ 𝔻 | pseudoHyp a z < s} ⊆ Metric.ball a (s * (1 - ‖a‖ ^ 2) / (1 - s)) := by
  sorry
theorem one_sub_normSq_comparable {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) {s : ℝ} (hs1 : s < 1)
    (hρ : pseudoHyp a z < s) :
    (1 - s) / (1 + s) * (1 - ‖a‖ ^ 2) ≤ 1 - ‖z‖ ^ 2 ∧
      1 - ‖z‖ ^ 2 ≤ (1 + s) / (1 - s) * (1 - ‖a‖ ^ 2) := by
  sorry
theorem integral_comp_mobius {f : ℂ → ℝ} {a : ℂ} (ha : a ∈ 𝔻) :
    ∫ ζ in 𝔻, f (mobius a ζ) * invDensity ζ = ∫ ζ in 𝔻, f ζ * invDensity ζ := by
  sorry
theorem IsDiskSeparated.exists_ncard_le {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {s : ℝ}
    (hs1 : s < 1) : ∃ N : ℕ, ∀ z ∈ 𝔻, {w ∈ Γ | pseudoHyp z w < s}.ncard ≤ N := by
  sorry
theorem IsDiskSeparated.finite_pseudoBall {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {s : ℝ}
    (hs1 : s < 1) (z : ℂ) (hz : z ∈ 𝔻) : {w ∈ Γ | pseudoHyp z w < s}.Finite := by
  sorry
theorem IsDiskSeparated.isOpen_diff {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) : IsOpen (𝔻 \ Γ) := by
  sorry
theorem IsDiskSeparated.volume_eq_zero {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) : volume Γ = 0 := by
  sorry
theorem IsDiskSeparated.exists_tsum_lintegral_le {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {s : ℝ}
    (hs1 : s < 1) : ∃ N : ℕ, ∀ F : ℂ → ℝ≥0∞, Measurable F →
      ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < s}, F z ≤ (N : ℝ≥0∞) * ∫⁻ z in 𝔻, F z := by
  sorry
theorem lap_neg_log_one_sub_normSq {z : ℂ} (hz : z ∈ 𝔻) :
    lap (fun w ↦ -Real.log (1 - ‖w‖ ^ 2)) z = (1 - ‖z‖ ^ 2)⁻¹ ^ 2 := by
  sorry
theorem invLap_log_bergman (α : ℝ) {z : ℂ} (hz : z ∈ 𝔻) :
    invLap (fun w ↦ α * Real.log (1 / (1 - ‖w‖ ^ 2))) z = α := by
  sorry

end BOC
