import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar

/-!
# M05 — Cauchy–Pompeiu formula and the Cauchy transform

See `blueprint/M05_Pompeiu.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Cauchy transform `C[f](w) = (1/π) ∫ f(z)/(w − z) dm(z)`. -/
def cauchyTransform (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (1 / Real.pi : ℂ) * ∫ z, f z / (w - z)

/-! ### Polar coordinates around a point -/

/-- The unit vector `e^{iθ}`, written as in `Complex.polarCoord_symm_apply`. -/
def unitVec (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I

lemma conj_unitVec (θ : ℝ) : conj (unitVec θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
  simp only [unitVec, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma unitVec_mul_conj (θ : ℝ) : unitVec θ * conj (unitVec θ) = 1 := by
  rw [conj_unitVec, unitVec]
  have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq]
    simp
  linear_combination h - (Real.sin θ : ℂ) ^ 2 * I_sq

lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have := unitVec_mul_conj θ
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
  have h2 : ‖unitVec θ‖ ^ 2 = 1 := by exact_mod_cast this
  have := norm_nonneg (unitVec θ)
  nlinarith

lemma unitVec_ne_zero (θ : ℝ) : unitVec θ ≠ 0 := by
  intro h; have := norm_unitVec θ; rw [h, norm_zero] at this; exact zero_ne_one this

lemma hasDerivAt_unitVec (θ : ℝ) : HasDerivAt unitVec (I * unitVec θ) θ := by
  have h1 := (Real.hasDerivAt_cos θ).ofReal_comp
  have h2 := ((Real.hasDerivAt_sin θ).ofReal_comp).mul_const I
  convert h1.add h2 using 1
  · ext y; simp [unitVec]
  · simp only [unitVec, Complex.ofReal_neg]
    linear_combination (Real.sin θ : ℂ) * I_sq

lemma continuous_unitVec : Continuous unitVec := by
  unfold unitVec; fun_prop

lemma unitVec_pi : unitVec Real.pi = unitVec (-Real.pi) := by simp [unitVec]

lemma two_dbar_mul_conj (L : ℂ →L[ℝ] ℂ) (θ : ℝ) :
    (L 1 + I * L I) * conj (unitVec θ) = L (unitVec θ) + I * L (I * unitVec θ) := by
  have e1 : unitVec θ = (Real.cos θ) • (1:ℂ) + (Real.sin θ) • I := by
    simp [unitVec, Complex.real_smul]
  have e2 : I * unitVec θ = (Real.cos θ) • I + (-Real.sin θ) • (1:ℂ) := by
    simp only [unitVec, Complex.real_smul, Complex.ofReal_neg]
    linear_combination (Real.sin θ : ℂ) * I_sq
  rw [conj_unitVec, e2, e1, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  linear_combination (- (Real.sin θ : ℂ) * L I) * I_sq

lemma fderiv_eq_zero_of_lt {α : ℂ → ℂ} {w : ℂ} {R : ℝ} (hR : tsupport α ⊆ closedBall w R)
    {ζ : ℂ} (hζ : R < ‖ζ - w‖) : fderiv ℝ α ζ = 0 := by
  have : ζ ∉ tsupport α := fun h => by
    have := hR h; rw [mem_closedBall, dist_eq_norm] at this; linarith
  exact Function.notMem_support.mp (fun h => this (support_fderiv_subset ℝ h))

lemma eq_zero_of_lt {α : ℂ → ℂ} {w : ℂ} {R : ℝ} (hR : tsupport α ⊆ closedBall w R)
    {ζ : ℂ} (hζ : R < ‖ζ - w‖) : α ζ = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h; have := hR h; rw [mem_closedBall, dist_eq_norm] at this; linarith

lemma norm_polar_sub (w : ℂ) (r θ : ℝ) : ‖(w + (r : ℂ) * unitVec θ) - w‖ = |r| := by
  simp [norm_unitVec]

/-- A continuous function on `ℝ × ℝ` vanishing for `|r| > R` is integrable on the polar target. -/
lemma integrableOn_target_of_continuous {h : ℝ × ℝ → ℂ} (hc : Continuous h) {R : ℝ}
    (hz : ∀ p : ℝ × ℝ, R < |p.1| → h p = 0) :
    IntegrableOn h (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hK : IsCompact (Icc (0:ℝ) R ×ˢ Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
  refine (hc.continuousOn.integrableOn_compact hK).of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo) ?_
  rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hn⟩
  simp only [mem_Ioi, mem_Ioo] at hr hθ
  simp only [mem_prod, mem_Icc, not_and_or, not_le] at hn
  apply hz
  rcases hn with (h | h) | (h | h)
  · linarith
  · rw [abs_of_pos hr]; exact h
  · linarith
  · linarith

lemma integrableOn_Ioi_of_continuous {h : ℝ → ℂ} (hc : Continuous h) {R : ℝ}
    (hz : ∀ r : ℝ, R < r → h r = 0) : IntegrableOn h (Ioi (0:ℝ)) := by
  refine (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := (0:ℝ)) (b := R))).of_forall_sdiff_eq_zero
    measurableSet_Ioi ?_
  rintro r ⟨hr, hn⟩
  simp only [mem_Ioi] at hr
  simp only [mem_Icc, not_and_or, not_le] at hn
  apply hz
  rcases hn with h | h
  · linarith
  · exact h

/-- The polar form of `∫ ∂̄α(z)/(w − z)`. -/
lemma integral_dbar_div_eq {α : ℂ → ℂ} (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α)
    (w : ℂ) : ∫ z, dbar α z / (w - z) = Real.pi * α w := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall w
  have hDc : Continuous (fderiv ℝ α) := hα.continuous_fderiv one_ne_zero
  have hαd : Differentiable ℝ α := hα.differentiable one_ne_zero
  set h1 : ℝ × ℝ → ℂ := fun p => fderiv ℝ α (w + p.1 * unitVec p.2) (unitVec p.2) with hh1
  set h2 : ℝ × ℝ → ℂ := fun p => fderiv ℝ α (w + p.1 * unitVec p.2) (I * unitVec p.2) with hh2
  have hcu := continuous_unitVec
  have h1c : Continuous h1 := by
    refine (hDc.comp ?_).clm_apply (hcu.comp continuous_snd)
    exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul (hcu.comp continuous_snd))
  have h2c : Continuous h2 := by
    refine (hDc.comp ?_).clm_apply (continuous_const.mul (hcu.comp continuous_snd))
    exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul (hcu.comp continuous_snd))
  have h1z : ∀ p : ℝ × ℝ, R < |p.1| → h1 p = 0 := fun p hp => by
    simp only [h1]; rw [fderiv_eq_zero_of_lt hR (by rwa [norm_polar_sub])]; rfl
  have h2z : ∀ p : ℝ × ℝ, R < |p.1| → h2 p = 0 := fun p hp => by
    simp only [h2]; rw [fderiv_eq_zero_of_lt hR (by rwa [norm_polar_sub])]; rfl
  have hT : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi := polarCoord_target
  have i1 := integrableOn_target_of_continuous h1c h1z
  have i2 := integrableOn_target_of_continuous h2c h2z
  -- Step 1: translation and polar coordinates
  have step1 : ∫ z, dbar α z / (w - z) =
      ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, -(1/2 : ℂ) * (h1 p + I * h2 p) := by
    have e := integral_add_left_eq_self (μ := volume) (fun z => dbar α z / (w - z)) w
    rw [← e, ← Complex.integral_comp_polarCoord_symm, hT]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp => ?_)
    have hp1 : (p.1 : ℂ) ≠ 0 := by
      have : 0 < p.1 := hp.1
      exact_mod_cast this.ne'
    have hsym : Complex.polarCoord.symm p = p.1 * unitVec p.2 := by
      simp [Complex.polarCoord_symm_apply, unitVec]
    have key := two_dbar_mul_conj (fderiv ℝ α (w + p.1 * unitVec p.2)) p.2
    have hconj : conj (unitVec p.2) = (unitVec p.2)⁻¹ :=
      (inv_eq_of_mul_eq_one_right (unitVec_mul_conj p.2)).symm
    have hu := unitVec_ne_zero p.2
    simp only [hsym, h1, h2, ← key, dbar, Complex.real_smul, hconj]
    field_simp
    ring
  -- Step 2: the angular term integrates to zero
  have step2 : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, h2 p = 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ i2]
    refine (setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℂ)) (fun r hr => ?_)).trans
      (by simp)
    have hr : 0 < r := hr
    have hderiv : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => α (w + (r:ℂ) * unitVec θ)) (r • h2 (r, θ)) θ := by
      intro θ
      have hγ : HasDerivAt (fun θ : ℝ => w + (r:ℂ) * unitVec θ) ((r:ℂ) * (I * unitVec θ)) θ :=
        ((hasDerivAt_unitVec θ).const_mul (r:ℂ)).const_add w
      have := (hαd (w + (r:ℂ) * unitVec θ)).hasFDerivAt.comp_hasDerivAt θ hγ
      rw [show ((r:ℂ) * (I * unitVec θ)) = r • (I * unitVec θ) from (Complex.real_smul ..).symm,
        map_smul] at this
      exact this
    have hcont : Continuous (fun θ : ℝ => r • h2 (r, θ)) :=
      (h2c.comp (Continuous.prodMk continuous_const continuous_id)).const_smul r
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
      (hcont.intervalIntegrable (-Real.pi) Real.pi)
    rw [unitVec_pi, sub_self, intervalIntegral.integral_smul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
      at hftc
    exact (smul_eq_zero.mp hftc).resolve_left hr.ne'
  -- Step 3: the radial term gives `-2π α(w)`
  have step3 : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, h1 p = -(2 * Real.pi) • α w := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ i1]
    rw [integral_integral_swap (by rw [Measure.prod_restrict]; exact i1)]
    have inner : ∀ θ : ℝ, ∫ r in Ioi (0:ℝ), h1 (r, θ) = -α w := by
      intro θ
      have hderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ => α (w + (r:ℂ) * unitVec θ)) (h1 (r, θ)) r := by
        intro r
        have hγ : HasDerivAt (fun r : ℝ => w + (r:ℂ) * unitVec θ) (unitVec θ) r := by
          have := (((hasDerivAt_id r).ofReal_comp).mul_const (unitVec θ)).const_add w
          simpa using this
        exact (hαd (w + (r:ℂ) * unitVec θ)).hasFDerivAt.comp_hasDerivAt r hγ
      have hcf : Continuous (fun r : ℝ => α (w + (r:ℂ) * unitVec θ)) := by
        exact hα.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      have hint : IntegrableOn (fun r => h1 (r, θ)) (Ioi 0) :=
        integrableOn_Ioi_of_continuous (h1c.comp (Continuous.prodMk continuous_id continuous_const))
          (R := R) (fun r hr => h1z _ (lt_of_lt_of_le hr (le_abs_self r)))
      have hlim : Filter.Tendsto (fun r : ℝ => α (w + (r:ℂ) * unitVec θ)) Filter.atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (max R 0)] with r hr
        symm
        apply eq_zero_of_lt hR
        rw [norm_polar_sub]
        exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hr (le_abs_self r))
      have := integral_Ioi_of_hasDerivAt_of_tendsto hcf.continuousWithinAt (fun r _ => hderiv r)
        hint hlim
      simpa using this
    rw [setIntegral_congr_fun measurableSet_Ioo (fun θ _ => inner θ), setIntegral_const]
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
      smul_neg, neg_smul]
    ring_nf
  rw [step1, integral_const_mul, integral_add i1 (i2.const_mul I), integral_const_mul, step2, step3]
  rw [Complex.real_smul]
  push_cast
  ring

theorem pompeiu {α : ℂ → ℂ} (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (w : ℂ) :
    cauchyTransform (dbar α) w = α w := by
  rw [cauchyTransform, integral_dbar_div_eq hα hc w]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem continuous_cauchyTransform {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (cauchyTransform f) := by
  sorry

theorem norm_cauchyTransform_le {f : ℂ → ℂ} {M R : ℝ} {c w : ℂ} (hf : Continuous f)
    (hM : ∀ z, ‖f z‖ ≤ M) (hsupp : tsupport f ⊆ Metric.closedBall c R)
    (hw : w ∈ Metric.closedBall c R) :
    ‖cauchyTransform f w‖ ≤ 4 * M * R := by
  sorry

theorem isWeakDbarSol_cauchyTransform {f : ℂ → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    IsWeakDbarSol Set.univ (cauchyTransform f) f := by
  sorry

theorem contDiff_cauchyTransform {β : ℂ → ℂ} (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    (hc : HasCompactSupport β) :
    ContDiff ℝ (⊤ : ℕ∞) (cauchyTransform β) := by
  sorry

theorem dbar_cauchyTransform {β : ℂ → ℂ} (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hc : HasCompactSupport β)
    (w : ℂ) : dbar (cauchyTransform β) w = β w := by
  sorry

theorem differentiableOn_cauchyTransform {f : ℂ → ℂ} (hf : Integrable f)
    (hc : HasCompactSupport f) {U : Set ℂ} (hU : IsOpen U) (hdisj : Disjoint (tsupport f) U) :
    DifferentiableOn ℂ (cauchyTransform f) U := by
  sorry

end BOC
