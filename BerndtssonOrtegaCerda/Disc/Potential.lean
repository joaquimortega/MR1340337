import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Disc.Geometry

/-!
# M17 — Invariant kernels, potentials and density transfer in the disc

See `blueprint/M17_DiscPotential.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## The smooth disc kernel -/

/-- Smooth bump in `t = |w|²`: `0` outside `(t₁, t₄)`, `1` on `[t₂, t₃]`, values in `[0,1]`. -/
def bumpT (t₁ t₂ t₃ t₄ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - t₁) / (t₂ - t₁)) *
    (1 - Real.smoothTransition ((t - t₃) / (t₄ - t₃)))
/-- `c̃ = ∫_𝔻 log(1/|w|²) θ(|w|²) dλ(w) = ∫₀¹ log(1/t) θ(t)/(1−t)² dt`. -/
def discConst (t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.log (1 / t) * bumpT t₁ t₂ t₃ t₄ t / (1 - t) ^ 2
/-- The λ-density of the smooth kernel: `K̃(w) = log(1/|w|²) θ(|w|²)/c̃`. -/
def discKernel (t₁ t₂ t₃ t₄ : ℝ) (w : ℂ) : ℝ :=
  Real.log (1 / ‖w‖ ^ 2) * bumpT t₁ t₂ t₃ t₄ (‖w‖ ^ 2) / discConst t₁ t₂ t₃ t₄
/-- The corresponding Euclidean profile `p(t) = K̃/(1−t)²`; an `IsProfile` with `b = t₄`. -/
def discProfile (t₁ t₂ t₃ t₄ : ℝ) (t : ℝ) : ℝ :=
  Real.log (1 / t) * bumpT t₁ t₂ t₃ t₄ t / (discConst t₁ t₂ t₃ t₄ * (1 - t) ^ 2)

/-! ## Auxiliary lemmas -/

section Bump

variable {t₁ t₂ t₃ t₄ : ℝ}

theorem bumpT_eq_zero_of_le (h₁₂ : t₁ < t₂) {t : ℝ} (ht : t ≤ t₁) :
    bumpT t₁ t₂ t₃ t₄ t = 0 := by
  unfold bumpT
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]

theorem bumpT_eq_zero_of_ge (h₃₄ : t₃ < t₄) {t : ℝ} (ht : t₄ ≤ t) :
    bumpT t₁ t₂ t₃ t₄ t = 0 := by
  have h : 1 ≤ (t - t₃) / (t₄ - t₃) := (one_le_div (by linarith)).2 (by linarith)
  unfold bumpT
  rw [Real.smoothTransition.one_of_one_le h, sub_self, mul_zero]

theorem bumpT_eq_one (h₁₂ : t₁ < t₂) (h₃₄ : t₃ < t₄) {t : ℝ} (ht₂ : t₂ ≤ t) (ht₃ : t ≤ t₃) :
    bumpT t₁ t₂ t₃ t₄ t = 1 := by
  have h1 : 1 ≤ (t - t₁) / (t₂ - t₁) := (one_le_div (by linarith)).2 (by linarith)
  have h2 : (t - t₃) / (t₄ - t₃) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold bumpT
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]
  norm_num

theorem bumpT_nonneg (t₁ t₂ t₃ t₄ t : ℝ) : 0 ≤ bumpT t₁ t₂ t₃ t₄ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 (Real.smoothTransition.le_one _))

theorem bumpT_le_one (t₁ t₂ t₃ t₄ t : ℝ) : bumpT t₁ t₂ t₃ t₄ t ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (sub_le_self _ (Real.smoothTransition.nonneg _))
    (sub_nonneg.2 (Real.smoothTransition.le_one _)) zero_le_one).trans_eq (mul_one 1)

theorem bumpT_pos (h₁₂ : t₁ < t₂) (h₃₄ : t₃ < t₄) {t : ℝ} (ht₁ : t₁ < t) (ht₄ : t < t₄) :
    0 < bumpT t₁ t₂ t₃ t₄ t :=
  mul_pos (Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith)))
    (sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (by linarith)).2
      (by linarith))))

theorem contDiff_bumpT (t₁ t₂ t₃ t₄ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bumpT t₁ t₂ t₃ t₄) := by
  unfold bumpT
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

end Bump

/-- `log(1/t)/(1−t)²`: the density of `log(1/|w|²) dλ(w)` in the variable `t = |w|²`. -/
def xiDensity (t : ℝ) : ℝ := Real.log (1 / t) / (1 - t) ^ 2

theorem continuousOn_xiDensity {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn xiDensity (Icc a b) := by
  intro t ht
  have ht0 : 0 < t := ha.trans_le ht.1
  have ht1 : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne'
  apply ContinuousAt.continuousWithinAt
  unfold xiDensity
  exact ((continuousAt_const.div continuousAt_id ht0.ne').log (by simp [ht0.ne'])).div
    (by fun_prop) ht1

theorem xiDensity_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < xiDensity t :=
  div_pos (Real.log_pos (one_lt_one_div h0 h1)) (by nlinarith)

theorem xiDensity_nonneg {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : 0 ≤ xiDensity t :=
  div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)) (sq_nonneg _)

theorem xiDensity_le {a b t : ℝ} (ha : 0 < a) (hb : b < 1) (hat : a ≤ t) (htb : t ≤ b) :
    xiDensity t ≤ a⁻¹ / (1 - b) ^ 2 := by
  have ht0 : 0 < t := ha.trans_le hat
  have hlog : Real.log (1 / t) ≤ a⁻¹ := by
    have := Real.log_le_sub_one_of_pos (one_div_pos.2 ht0)
    have h2 : 1 / t ≤ a⁻¹ := by rw [one_div]; exact inv_anti₀ ha hat
    linarith
  unfold xiDensity
  exact div_le_div₀ (inv_nonneg.2 ha.le) hlog (by nlinarith)
    (pow_le_pow_left₀ (by linarith) (by linarith) 2)

theorem integral_xiDensity_le {a b u v : ℝ} (ha : 0 < a) (hb : b < 1) (hau : a ≤ u)
    (huv : u ≤ v) (hvb : v ≤ b) :
    ∫ t in u..v, xiDensity t ≤ a⁻¹ / (1 - b) ^ 2 * (v - u) := by
  have := intervalIntegral.integral_mono_on huv
    (((continuousOn_xiDensity (ha.trans_le hau) (hvb.trans_lt hb))).intervalIntegrable_of_Icc huv)
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ a⁻¹ / (1 - b) ^ 2) volume u v)
    (fun t ht ↦ xiDensity_le ha hb (hau.trans ht.1) (ht.2.trans hvb))
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

/-- The integrand of `discConst`. -/
def discIntegrand (t₁ t₂ t₃ t₄ t : ℝ) : ℝ := xiDensity t * bumpT t₁ t₂ t₃ t₄ t

section Integrand

variable {t₁ t₂ t₃ t₄ : ℝ}

theorem discConst_eq_integral (t₁ t₂ t₃ t₄ : ℝ) :
    discConst t₁ t₂ t₃ t₄ = ∫ t in (0 : ℝ)..1, discIntegrand t₁ t₂ t₃ t₄ t := by
  unfold discConst discIntegrand xiDensity
  congr 1; funext t; ring

theorem discIntegrand_eq_zero_of_le (h₁₂ : t₁ < t₂) {t : ℝ} (ht : t ≤ t₁) :
    discIntegrand t₁ t₂ t₃ t₄ t = 0 := by
  rw [discIntegrand, bumpT_eq_zero_of_le h₁₂ ht, mul_zero]

theorem discIntegrand_eq_zero_of_ge (h₃₄ : t₃ < t₄) {t : ℝ} (ht : t₄ ≤ t) :
    discIntegrand t₁ t₂ t₃ t₄ t = 0 := by
  rw [discIntegrand, bumpT_eq_zero_of_ge h₃₄ ht, mul_zero]

theorem contDiff_discIntegrand (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (discIntegrand t₁ t₂ t₃ t₄) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t t₁ with ht | ht
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact discIntegrand_eq_zero_of_le h₁₂ (le_of_lt hs)
  rcases lt_or_ge t₄ t with ht' | ht'
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht'] with s hs
    exact discIntegrand_eq_zero_of_ge h₃₄ (le_of_lt hs)
  have ht0 : 0 < t := h₁.trans_le ht
  have ht1 : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith : (0 : ℝ) < 1 - t).ne'
  unfold discIntegrand xiDensity
  refine ContDiffAt.mul ?_ (contDiff_bumpT _ _ _ _).contDiffAt
  refine ContDiffAt.div ?_ (by fun_prop) ht1
  exact (contDiffAt_const.div contDiffAt_id ht0.ne').log (by simp [ht0.ne'])

theorem discIntegrand_nonneg (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1)
    (t : ℝ) : 0 ≤ discIntegrand t₁ t₂ t₃ t₄ t := by
  rcases le_or_gt t t₁ with ht | ht
  · rw [discIntegrand_eq_zero_of_le h₁₂ ht]
  rcases le_or_gt t₄ t with ht' | ht'
  · rw [discIntegrand_eq_zero_of_ge h₃₄ ht']
  exact mul_nonneg (xiDensity_nonneg (h₁.trans ht) (by linarith)) (bumpT_nonneg _ _ _ _ _)

theorem discIntegrand_pos (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1)
    {t : ℝ} (ht : t₁ < t) (ht' : t < t₄) : 0 < discIntegrand t₁ t₂ t₃ t₄ t :=
  mul_pos (xiDensity_pos (h₁.trans ht) (by linarith)) (bumpT_pos h₁₂ h₃₄ ht ht')

theorem discIntegrand_le (h₁ : 0 < t₁) (h₄ : t₄ < 1) {t : ℝ} (ht : t₁ ≤ t) (ht' : t ≤ t₄) :
    discIntegrand t₁ t₂ t₃ t₄ t ≤ xiDensity t :=
  mul_le_of_le_one_right (xiDensity_nonneg (h₁.trans_le ht) (by linarith)) (bumpT_le_one _ _ _ _ _)

/-- The integral of the integrand over any interval containing `[t₁, t₄]`. -/
theorem integral_discIntegrand_eq (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1)
    {a b : ℝ} (ha : a ≤ t₁) (hb : t₄ ≤ b) :
    ∫ t in a..b, discIntegrand t₁ t₂ t₃ t₄ t = ∫ t in t₁..t₄, discIntegrand t₁ t₂ t₃ t₄ t := by
  have hc := (contDiff_discIntegrand (t₂ := t₂) (t₃ := t₃) h₁ h₁₂ h₃₄ h₄).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t₁) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← intervalIntegral.integral_add_adjacent_intervals (a := t₁)
    (b := t₄) (c := b) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ t in a..t₁, discIntegrand t₁ t₂ t₃ t₄ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le ha] at ht
      exact discIntegrand_eq_zero_of_le h₁₂ ht.2
  have e2 : ∫ t in t₄..b, discIntegrand t₁ t₂ t₃ t₄ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le hb] at ht
      exact discIntegrand_eq_zero_of_ge h₃₄ ht.1
  rw [e1, e2]; ring

theorem discConst_eq_integral_Icc (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1) :
    discConst t₁ t₂ t₃ t₄ = ∫ t in t₁..t₄, discIntegrand t₁ t₂ t₃ t₄ t := by
  rw [discConst_eq_integral, integral_discIntegrand_eq h₁ h₁₂ h₃₄ h₄ h₁.le h₄.le]

theorem discConst_pos (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃) (h₃₄ : t₃ < t₄)
    (h₄ : t₄ < 1) : 0 < discConst t₁ t₂ t₃ t₄ := by
  have hc := (contDiff_discIntegrand (t₂ := t₂) (t₃ := t₃) h₁ h₁₂ h₃₄ h₄).continuous
  rw [discConst_eq_integral_Icc h₁ h₁₂ h₃₄ h₄]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    (fun t ht ↦ discIntegrand_pos h₁ h₁₂ h₃₄ h₄ ht.1 ht.2) (by linarith)

/-- `log(1/t) θ(t) ≥ 0` for all `t`. -/
theorem log_mul_bumpT_nonneg (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1)
    (t : ℝ) : 0 ≤ Real.log (1 / t) * bumpT t₁ t₂ t₃ t₄ t := by
  rcases le_or_gt t t₁ with ht | ht
  · rw [bumpT_eq_zero_of_le h₁₂ ht, mul_zero]
  rcases le_or_gt t₄ t with ht' | ht'
  · rw [bumpT_eq_zero_of_ge h₃₄ ht', mul_zero]
  have ht0 : 0 < t := h₁.trans ht
  exact mul_nonneg (Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith)) (bumpT_nonneg _ _ _ _ _)

end Integrand

theorem discProfile_eq (t₁ t₂ t₃ t₄ t : ℝ) :
    discProfile t₁ t₂ t₃ t₄ t = discIntegrand t₁ t₂ t₃ t₄ t / discConst t₁ t₂ t₃ t₄ := by
  unfold discProfile discIntegrand xiDensity
  rw [div_mul_eq_mul_div, div_div, mul_comm (discConst _ _ _ _)]

/-! ### The paper's constant `c_r` -/

/-- Radial integration: `c_r = ∫_𝔻 xiRaw r dλ = ∫_{1/4}^{r²} log(1/t)/(1−t)² dt`. -/
theorem xiConst_eq {r : ℝ} (hr : 1 / 2 < r) (hr1 : r < 1) :
    xiConst r = ∫ t in (1 / 4 : ℝ)..r ^ 2, xiDensity t := by
  have hr2 : (1 / 4 : ℝ) < r ^ 2 := by nlinarith
  have hr21 : r ^ 2 < 1 := by nlinarith
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ,
      F = fun t ↦ (Ioo (1 / 4 : ℝ) (r ^ 2)).indicator xiDensity t * Real.pi⁻¹ := ⟨_, rfl⟩
  have hpt : ∀ ζ : ℂ, xiRaw r ζ * invDensity ζ = F (‖ζ - 0‖ ^ 2) := by
    intro ζ
    have hiff : (1 / 2 < ‖ζ‖ ∧ ‖ζ‖ < r) ↔ ‖ζ‖ ^ 2 ∈ Ioo (1 / 4 : ℝ) (r ^ 2) := by
      rw [mem_Ioo, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        sq_lt_sq₀ (by norm_num) (norm_nonneg _), sq_lt_sq₀ (norm_nonneg _) (by linarith)]
    simp only [hF, sub_zero, xiRaw, invDensity]
    by_cases h : 1 / 2 < ‖ζ‖ ∧ ‖ζ‖ < r
    · rw [if_pos h, indicator_of_mem (hiff.1 h), xiDensity, mul_inv]; ring
    · rw [if_neg h, indicator_of_notMem (mt hiff.2 h)]; ring
  have hFint : IntegrableOn F (Ioi 0) := by
    have : IntegrableOn xiDensity (Ioo (1 / 4 : ℝ) (r ^ 2)) :=
      ((continuousOn_xiDensity (by norm_num) hr21).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    rw [hF]
    exact ((this.integrable_indicator measurableSet_Ioo).mul_const _).integrableOn
  have hsupp : ∀ ζ ∉ 𝔻, xiRaw r ζ * invDensity ζ = 0 := by
    intro ζ hζ
    have : ¬ (1 / 2 < ‖ζ‖ ∧ ‖ζ‖ < r) := by
      rintro ⟨-, h⟩; exact hζ (mem_ball_zero_iff.2 (h.trans hr1))
    simp only [xiRaw, if_neg this, zero_mul]
  unfold xiConst
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    show (fun ζ ↦ xiRaw r ζ * invDensity ζ) = fun ζ ↦ F (‖ζ - 0‖ ^ 2) from funext hpt,
    integral_comp_normSq_sub 0 hFint, hF, integral_mul_const,
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 4))),
    intervalIntegral.integral_of_le hr2.le, integral_Ioc_eq_integral_Ioo]
  field_simp

theorem xiConst_pos {r : ℝ} (hr : 1 / 2 < r) (hr1 : r < 1) : 0 < xiConst r := by
  have hr2 : (1 / 4 : ℝ) < r ^ 2 := by nlinarith
  have hr21 : r ^ 2 < 1 := by nlinarith
  rw [xiConst_eq hr hr1]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuousOn_xiDensity (by norm_num) hr21).intervalIntegrable_of_Icc hr2.le)
    (fun t ht ↦ xiDensity_pos (by linarith [ht.1]) (ht.2.trans hr21)) hr2

theorem xiRaw_nonneg {r : ℝ} (hr1 : r ≤ 1) (ζ : ℂ) : 0 ≤ xiRaw r ζ := by
  unfold xiRaw
  split_ifs with h
  · have h0 : 0 < ‖ζ‖ ^ 2 := by nlinarith [h.1]
    exact Real.log_nonneg (by rw [le_div_iff₀ h0]; nlinarith [h.1, h.2])
  · exact le_rfl

theorem norm_lt_of_xiRaw_ne_zero {r : ℝ} {ζ : ℂ} (h : xiRaw r ζ ≠ 0) : ‖ζ‖ < r := by
  unfold xiRaw at h
  split_ifs at h with h'
  · exact h'.2
  · exact absurd rfl h

/-! ### Sums over disc-separated sets -/

/-- A sum over a disc-separated `Γ` of `f ∘ φ_z`, with `f` supported in a disc of radius
`s < 1`, has finitely many nonzero terms. -/
theorem finite_support_comp_mobius {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {f : ℂ → ℝ} {s : ℝ}
    (hs : s < 1) (hf : ∀ ζ, f ζ ≠ 0 → ‖ζ‖ < s) {z : ℂ} (hz : z ∈ 𝔻) :
    (Function.support fun w : Γ ↦ f (mobius z w)).Finite := by
  refine ((hΓ.finite_pseudoBall hs z hz).preimage Subtype.val_injective.injOn).subset ?_
  intro w hw
  exact ⟨w.2, hf _ hw⟩

theorem summable_comp_mobius {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {f : ℂ → ℝ} {s : ℝ}
    (hs : s < 1) (hf : ∀ ζ, f ζ ≠ 0 → ‖ζ‖ < s) {z : ℂ} (hz : z ∈ 𝔻) :
    Summable fun w : Γ ↦ f (mobius z w) :=
  summable_of_hasFiniteSupport (finite_support_comp_mobius hΓ hs hf hz)

/-- The `ℝ≥0∞`-valued `ν ∗ ξ_r` is the real finite sum `(∑ xiRaw r ∘ φ_z) / c_r`. -/
theorem nuConvXi_eq {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {r : ℝ} (hr1 : r < 1)
    (hc : 0 ≤ xiConst r) {z : ℂ} (hz : z ∈ 𝔻) :
    nuConvXi Γ r z = ENNReal.ofReal ((∑' w : Γ, xiRaw r (mobius z w)) / xiConst r) := by
  unfold nuConvXi xi
  rw [← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg
    (f := fun w : Γ ↦ xiRaw r (mobius z w) / xiConst r)
    (fun w ↦ div_nonneg (xiRaw_nonneg hr1.le _) hc)
    (summable_comp_mobius (f := fun ζ ↦ xiRaw r ζ / xiConst r) hΓ hr1
      (fun ζ h ↦ norm_lt_of_xiRaw_ne_zero (div_ne_zero_iff.1 h).1) hz)]

section Kernel

variable {t₁ t₂ t₃ t₄ : ℝ}

theorem norm_lt_of_discKernel_ne_zero (h₃₄ : t₃ < t₄) (h₄ : 0 ≤ t₄) {ζ : ℂ}
    (h : discKernel t₁ t₂ t₃ t₄ ζ ≠ 0) : ‖ζ‖ < Real.sqrt t₄ := by
  by_contra hcon
  push_neg at hcon
  apply h
  have : t₄ ≤ ‖ζ‖ ^ 2 :=
    calc t₄ = Real.sqrt t₄ ^ 2 := (Real.sq_sqrt h₄).symm
      _ ≤ ‖ζ‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcon 2
  rw [discKernel, bumpT_eq_zero_of_ge h₃₄ this, mul_zero, zero_div]

theorem summable_discKernel_comp_mobius {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) (h₃₄ : t₃ < t₄)
    (h₄0 : 0 ≤ t₄) (h₄ : t₄ < 1) {z : ℂ} (hz : z ∈ 𝔻) :
    Summable fun w : Γ ↦ discKernel t₁ t₂ t₃ t₄ (mobius z w) :=
  summable_comp_mobius hΓ ((Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact h₄))
    (fun _ h ↦ norm_lt_of_discKernel_ne_zero h₃₄ h₄0 h) hz

theorem discKernel_nonneg (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃) (h₃₄ : t₃ < t₄)
    (h₄ : t₄ < 1) (ζ : ℂ) : 0 ≤ discKernel t₁ t₂ t₃ t₄ ζ :=
  div_nonneg (log_mul_bumpT_nonneg h₁ h₁₂ h₃₄ h₄ _) (discConst_pos h₁ h₁₂ h₂₃ h₃₄ h₄).le

/-- Inner approximation: if `1/4 ≤ t₁` and `t₄ ≤ r²` then `K̃ ≤ xiRaw r / c̃`. -/
theorem discKernel_le_xiRaw_div {r : ℝ} (hr : 0 ≤ r) (h₁₂ : t₁ < t₂) (h₃₄ : t₃ < t₄)
    (ht₁ : 1 / 4 ≤ t₁) (ht₄ : t₄ ≤ r ^ 2) (hr1 : r ≤ 1) (hc : 0 < discConst t₁ t₂ t₃ t₄)
    (ζ : ℂ) : discKernel t₁ t₂ t₃ t₄ ζ ≤ xiRaw r ζ / discConst t₁ t₂ t₃ t₄ := by
  unfold discKernel xiRaw
  split_ifs with h
  · apply div_le_div_of_nonneg_right _ hc.le
    have h0 : 0 < ‖ζ‖ ^ 2 := by nlinarith [h.1]
    have hlog : 0 ≤ Real.log (1 / ‖ζ‖ ^ 2) :=
      Real.log_nonneg (by rw [le_div_iff₀ h0]; nlinarith [h.1, h.2])
    exact mul_le_of_le_one_right hlog (bumpT_le_one _ _ _ _ _)
  · rw [not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · have : ‖ζ‖ ^ 2 ≤ t₁ := by nlinarith [norm_nonneg ζ]
      rw [bumpT_eq_zero_of_le h₁₂ this, mul_zero, zero_div]
    · have : t₄ ≤ ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
      rw [bumpT_eq_zero_of_ge h₃₄ this, mul_zero, zero_div]

/-- Outer approximation: if `t₂ ≤ 1/4` and `r² ≤ t₃` then `xiRaw r / c̃ ≤ K̃`. -/
theorem xiRaw_div_le_discKernel {r : ℝ} (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃)
    (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1) (ht₂ : t₂ ≤ 1 / 4) (ht₃ : r ^ 2 ≤ t₃) (ζ : ℂ) :
    xiRaw r ζ / discConst t₁ t₂ t₃ t₄ ≤ discKernel t₁ t₂ t₃ t₄ ζ := by
  have hc := discConst_pos h₁ h₁₂ h₂₃ h₃₄ h₄
  have hK := discKernel_nonneg h₁ h₁₂ h₂₃ h₃₄ h₄ ζ
  unfold discKernel xiRaw at *
  split_ifs with h
  · have h0 : 1 / 4 < ‖ζ‖ ^ 2 := by nlinarith [h.1]
    have h1 : ‖ζ‖ ^ 2 < r ^ 2 := by nlinarith [h.1, h.2]
    rw [bumpT_eq_one h₁₂ h₃₄ (by linarith) (by linarith), mul_one]
  · rw [zero_div]; exact hK

end Kernel

/-! ## Statements -/

theorem isProfile_discProfile {t₁ t₂ t₃ t₄ : ℝ} (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃)
    (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1) : IsProfile (discProfile t₁ t₂ t₃ t₄) t₄ := by
  have hc := discConst_pos h₁ h₁₂ h₂₃ h₃₄ h₄
  have hfun : discProfile t₁ t₂ t₃ t₄ =
      fun t ↦ discIntegrand t₁ t₂ t₃ t₄ t / discConst t₁ t₂ t₃ t₄ :=
    funext (discProfile_eq _ _ _ _)
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfun]; exact (contDiff_discIntegrand h₁ h₁₂ h₃₄ h₄).div_const _
  · intro t
    rw [discProfile_eq]
    exact div_nonneg (discIntegrand_nonneg h₁ h₁₂ h₃₄ h₄ t) hc.le
  · intro t ht
    rw [discProfile_eq, discIntegrand_eq_zero_of_ge h₃₄ ht, zero_div]
  · refine ⟨t₁, h₁, fun t ht ↦ ?_⟩
    rw [discProfile_eq, discProfile_eq, discIntegrand_eq_zero_of_le h₁₂ ht.le,
      discIntegrand_eq_zero_of_le h₁₂ h₁.le]
  · simp_rw [discProfile_eq]
    rw [intervalIntegral.integral_div, integral_discIntegrand_eq h₁ h₁₂ h₃₄ h₄ h₁.le le_rfl,
      ← discConst_eq_integral_Icc h₁ h₁₂ h₃₄ h₄, div_self hc.ne']
theorem invLap_sFn_comp_mobius {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {a z : ℂ} (ha : a ∈ 𝔻)
    (hz : z ∈ 𝔻) :
    invLap (fun ζ ↦ sFn p b (‖mobius a ζ‖ ^ 2)) z =
      -(1 - ‖mobius a z‖ ^ 2) ^ 2 * p (‖mobius a z‖ ^ 2) := by
  have hu : ContDiffAt ℝ 2 (fun w : ℂ ↦ sFn p b (‖w‖ ^ 2)) (mobius a z) :=
    (hp.contDiff_sFn.comp (contDiff_norm_sq ℝ)).contDiffAt.of_le (by simp)
  have h := invLap_comp_mobius ha hz hu
  simp only [Function.comp_def] at h
  rw [h]
  unfold invLap
  rw [hp.lap_sFn_normSq]
  ring
/-- `ν ∗ K̃` for the smooth kernel. -/
def discKernelSum (t₁ t₂ t₃ t₄ : ℝ) (Γ : Set ℂ) (z : ℂ) : ℝ :=
  ∑' w : Γ, discKernel t₁ t₂ t₃ t₄ (mobius z w)
theorem disc_thin_kernel {φ : ℂ → ℝ} {Γ : Set ℂ} {M : ℝ} (hΓ : IsDiskSeparated Γ)
    (hM : ∀ z ∈ 𝔻, invLap φ z ≤ M) (h : IsDiskThin φ Γ) :
    ∃ t₁ t₂ t₃ t₄ δ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧ t₄ < 1 ∧ 0 < δ ∧
      ∀ z ∈ 𝔻, discKernelSum t₁ t₂ t₃ t₄ Γ z ≤ invLap φ z - δ := by
  sorry
theorem disc_dense_kernel {φ : ℂ → ℝ} {Γ : Set ℂ} {M : ℝ} (hΓ : IsDiskSeparated Γ)
    (hM : ∀ z ∈ 𝔻, invLap φ z ≤ M) (h0 : ∀ z ∈ 𝔻, 0 ≤ invLap φ z) (h : IsDiskDense φ Γ) :
    ∃ t₁ t₂ t₃ t₄ δ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧ t₄ < 1 ∧ 0 < δ ∧
      ∀ z ∈ 𝔻, invLap φ z + δ ≤ discKernelSum t₁ t₂ t₃ t₄ Γ z := by
  sorry

end BOC
