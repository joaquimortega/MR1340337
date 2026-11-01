import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Plane.SamplingAux

/-!
# M21 (auxiliary) — tools for the proof of Theorem F

See `blueprint/M21_TheoremF.md`.

* Bounds for weights with logarithmic poles `logPoleWeight ψ₀ S`.
* The twist `η = -2 log(1 + b|z - z₀|²)`: smoothness, Laplacian, `∂̄η`, `∫ e^η`.
* The product rule for weak solutions, and the minimality (Pythagoras) inequality.

Deviation from the blueprint: the twist is `-2 log(1 + b|z-z₀|²)` (instead of
`-ε√(1+|z-z₀|²)`), so that `e^η = (1 + b|z-z₀|²)^{-2}` is integrable by an elementary
computation; and the extension of Hörmander's solution across `S` is done for the difference
`V - v` of two solutions (right-hand side `0`), so that `IsWeakDbarSol.of_diff_finset` applies
and no new removability lemma is needed.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Weights with logarithmic poles -/

section LogPole

/-- `logPoleWeight ψ₀ S ≤ ψ₀ + ∑ ‖z - s‖²` (using `log x ≤ x`, also at the poles). -/
theorem tf_logPoleWeight_le (ψ₀ : ℂ → ℝ) (S : Finset ℂ) (z : ℂ) :
    logPoleWeight ψ₀ S z ≤ ψ₀ z + ∑ s ∈ S, ‖z - s‖ ^ 2 := by
  unfold logPoleWeight
  gcongr with _ _
  exact Real.log_le_self (sq_nonneg _)

theorem tf_measurable_logPoleWeight {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) (S : Finset ℂ) :
    Measurable (logPoleWeight ψ₀ S) :=
  hψ₀.measurable.add (Finset.measurable_sum S fun _ _ ↦
    ((continuous_id.sub continuous_const).norm.pow 2).measurable.log)

/-- `logPoleWeight ψ₀ S` is bounded above on compact sets. -/
theorem tf_logPoleWeight_bdd {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) (S : Finset ℂ) {K : Set ℂ}
    (hK : IsCompact K) : ∃ M, ∀ z ∈ K, logPoleWeight ψ₀ S z ≤ M := by
  have hc : Continuous (fun z ↦ ψ₀ z + ∑ s ∈ S, ‖z - s‖ ^ 2) := by fun_prop
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc.continuousOn
  exact ⟨M, fun z hz ↦ (tf_logPoleWeight_le ψ₀ S z).trans (hM ⟨z, hz, rfl⟩)⟩

theorem tf_bddAbove_supBall {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) (S : Finset ℂ) (z : ℂ) (R : ℝ) :
    BddAbove (range fun ζ : ball z R ↦ logPoleWeight ψ₀ S ζ) := by
  obtain ⟨M, hM⟩ := tf_logPoleWeight_bdd hψ₀ S (isCompact_closedBall z R)
  exact ⟨M, by rintro _ ⟨ζ, rfl⟩; exact hM ζ (ball_subset_closedBall ζ.2)⟩

theorem tf_le_supBall {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) (S : Finset ℂ) {z ζ : ℂ} {R : ℝ}
    (hζ : ζ ∈ ball z R) : logPoleWeight ψ₀ S ζ ≤ supBall (logPoleWeight ψ₀ S) R z :=
  le_ciSup (f := fun ζ : ball z R ↦ logPoleWeight ψ₀ S ζ) (tf_bddAbove_supBall hψ₀ S z R)
    ⟨ζ, hζ⟩

/-- A continuous positive lower bound for `e^{-ψ}`. -/
theorem tf_exp_neg_ge (ψ₀ : ℂ → ℝ) (S : Finset ℂ) (z : ℂ) :
    Real.exp (-(ψ₀ z + ∑ s ∈ S, ‖z - s‖ ^ 2)) ≤ Real.exp (-logPoleWeight ψ₀ S z) :=
  Real.exp_le_exp.2 (neg_le_neg (tf_logPoleWeight_le ψ₀ S z))

/-- Functions in `L²(e^{-ψ})` are locally integrable. -/
theorem tf_locallyIntegrable {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) (S : Finset ℂ) {F : ℂ → ℂ}
    (hF : AEStronglyMeasurable F volume)
    (hfin : ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) < ∞) :
    LocallyIntegrableOn F univ := by
  refine locallyIntegrableOn_of_lintegral_lt_top isOpen_univ
    (v := fun z ↦ Real.exp (-(ψ₀ z + ∑ s ∈ S, ‖z - s‖ ^ 2))) (by fun_prop)
    (fun z _ ↦ Real.exp_pos _) (by rwa [Measure.restrict_univ]) ?_
  rw [Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_) hfin
  exact mul_le_mul_of_nonneg_left (tf_exp_neg_ge ψ₀ S z) (by positivity)

/-- Near a pole `s`: `ψ ≤ M + log |z - s|²`. -/
theorem tf_logPoleWeight_le_near {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) {S : Finset ℂ} {s : ℂ}
    (hs : s ∈ S) : ∃ M, ∀ z ∈ closedBall s 1,
      logPoleWeight ψ₀ S z ≤ M + Real.log (‖z - s‖ ^ 2) := by
  have hc : Continuous (fun z ↦ ψ₀ z + ∑ t ∈ S.erase s, ‖z - t‖ ^ 2) := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_closedBall s 1).bddAbove_image hc.continuousOn
  refine ⟨M, fun z hz ↦ ?_⟩
  have h1 := hM ⟨z, hz, rfl⟩
  have h2 : ∑ t ∈ S.erase s, Real.log (‖z - t‖ ^ 2) ≤ ∑ t ∈ S.erase s, ‖z - t‖ ^ 2 :=
    Finset.sum_le_sum fun t _ ↦ Real.log_le_self (sq_nonneg _)
  unfold logPoleWeight
  rw [← Finset.add_sum_erase S _ hs]
  dsimp only at h1
  linarith

/-- Near a pole `s`, `|z - s|^{-2} ≲ e^{-ψ}`, so `L²(e^{-ψ}) ⊆ L²(|z - s|^{-2})` there. -/
theorem tf_lintegral_div_normSq_lt_top {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) {S : Finset ℂ}
    {s : ℂ} (hs : s ∈ S) {F : ℂ → ℂ}
    (hfin : ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) < ∞) :
    ∫⁻ z in ball s 1, ENNReal.ofReal (‖F z‖ ^ 2 / ‖z - s‖ ^ 2) < ∞ := by
  obtain ⟨M, hM⟩ := tf_logPoleWeight_le_near hψ₀ hs
  calc ∫⁻ z in ball s 1, ENNReal.ofReal (‖F z‖ ^ 2 / ‖z - s‖ ^ 2)
      ≤ ∫⁻ z in ball s 1, ENNReal.ofReal (Real.exp M) *
          ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases eq_or_ne z s with rfl | hzs
        · simp only [sub_self, norm_zero]; simp; positivity
        have hd : 0 < ‖z - s‖ ^ 2 := by
          have : z - s ≠ 0 := sub_ne_zero.2 hzs
          positivity
        have h1 := hM z (ball_subset_closedBall hz)
        have h2 : (‖z - s‖ ^ 2)⁻¹ ≤ Real.exp M * Real.exp (-logPoleWeight ψ₀ S z) := by
          rw [← Real.exp_add, ← Real.exp_log (inv_pos.2 hd), Real.log_inv]
          exact Real.exp_le_exp.2 (by linarith)
        calc ‖F z‖ ^ 2 / ‖z - s‖ ^ 2 = ‖F z‖ ^ 2 * (‖z - s‖ ^ 2)⁻¹ := div_eq_mul_inv _ _
          _ ≤ ‖F z‖ ^ 2 * (Real.exp M * Real.exp (-logPoleWeight ψ₀ S z)) := by gcongr
          _ = _ := by ring
    _ = ENNReal.ofReal (Real.exp M) *
          ∫⁻ z in ball s 1, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp M) *
          ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) := by
        gcongr; exact Measure.restrict_le_self
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

theorem tf_contDiffAt_log_normSq_sub {s z : ℂ} (hz : z ≠ s) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun w ↦ Real.log (‖w - s‖ ^ 2)) z := by
  have h1 : ContDiffAt ℝ n (fun w : ℂ ↦ ‖w - s‖ ^ 2) z :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
  refine h1.log ?_
  have : z - s ≠ 0 := sub_ne_zero.2 hz
  positivity

theorem tf_contDiffAt_logPoleWeight {ψ₀ : ℂ → ℝ} (hψ₀ : ContDiff ℝ 2 ψ₀) {S : Finset ℂ} {z : ℂ}
    (hz : z ∉ S) : ContDiffAt ℝ 2 (logPoleWeight ψ₀ S) z := by
  show ContDiffAt ℝ 2 (fun z ↦ ψ₀ z + ∑ s ∈ S, Real.log (‖z - s‖ ^ 2)) z
  exact hψ₀.contDiffAt.add (ContDiffAt.sum fun s hs ↦
    tf_contDiffAt_log_normSq_sub (fun h : z = s ↦ hz (h ▸ hs)))

theorem tf_contDiffOn_logPoleWeight {ψ₀ : ℂ → ℝ} (hψ₀ : ContDiff ℝ 2 ψ₀) (S : Finset ℂ) :
    ContDiffOn ℝ 2 (logPoleWeight ψ₀ S) (↑S : Set ℂ)ᶜ :=
  fun _ hz ↦ (tf_contDiffAt_logPoleWeight hψ₀ hz).contDiffWithinAt

/-- Off the poles, the logarithmic terms are harmonic. -/
theorem tf_lap_logPoleWeight {ψ₀ : ℂ → ℝ} (hψ₀ : ContDiff ℝ 2 ψ₀) {S : Finset ℂ} {z : ℂ}
    (hz : z ∉ S) : lap (logPoleWeight ψ₀ S) z = lap ψ₀ z := by
  have hL : ∀ s ∈ S, ContDiffAt ℝ 2 (fun w ↦ Real.log (‖w - s‖ ^ 2)) z := fun s hs ↦
    tf_contDiffAt_log_normSq_sub (fun h : z = s ↦ hz (h ▸ hs))
  show lap (fun w ↦ ψ₀ w + ∑ s ∈ S, Real.log (‖w - s‖ ^ 2)) z = lap ψ₀ z
  rw [lap_add hψ₀.contDiffAt (ContDiffAt.sum hL), lap_sum_finset S hL]
  have h0 : ∀ s ∈ S, lap (fun w ↦ Real.log (‖w - s‖ ^ 2)) z = 0 := fun s hs ↦
    (lap_comp_sub (fun w ↦ Real.log (‖w‖ ^ 2)) s z).trans
      (lap_log_normSq (sub_ne_zero.2 fun h ↦ hz (h ▸ hs)))
  rw [Finset.sum_eq_zero h0, add_zero]

end LogPole

/-! ### The twist `η = -2 log(1 + b|z - z₀|²)` -/

section Twist

/-- The radial profile `F(t) = -2 log(1 + b t)` of the twist. -/
def tf_prof (b t : ℝ) : ℝ := -2 * Real.log (1 + b * t)

/-- The twist `η(z) = -2 log(1 + b|z - z₀|²)`, so that `e^η = (1 + b|z - z₀|²)^{-2}`. -/
def tf_eta (b : ℝ) (z₀ z : ℂ) : ℝ := tf_prof b (‖z - z₀‖ ^ 2)

variable {b : ℝ}

theorem tf_one_add_pos (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + b * t := by positivity

theorem tf_contDiff_eta (hb : 0 < b) (z₀ : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (tf_eta b z₀) := by
  have h1 : ContDiff ℝ n (fun z : ℂ ↦ 1 + b * ‖z - z₀‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
  exact contDiff_const.mul (h1.log fun z ↦ (tf_one_add_pos hb (sq_nonneg _)).ne')

theorem tf_eta_nonpos (hb : 0 < b) (z₀ z : ℂ) : tf_eta b z₀ z ≤ 0 := by
  have h0 : 0 ≤ b * ‖z - z₀‖ ^ 2 := by positivity
  have : 0 ≤ Real.log (1 + b * ‖z - z₀‖ ^ 2) := Real.log_nonneg (by linarith)
  simp only [tf_eta, tf_prof]; linarith

theorem tf_exp_eta (hb : 0 < b) (z₀ z : ℂ) :
    Real.exp (tf_eta b z₀ z) = ((1 + b * ‖z - z₀‖ ^ 2) ^ 2)⁻¹ := by
  have hp := tf_one_add_pos hb (sq_nonneg ‖z - z₀‖)
  rw [tf_eta, tf_prof, show (-2 : ℝ) * Real.log (1 + b * ‖z - z₀‖ ^ 2) =
      -Real.log ((1 + b * ‖z - z₀‖ ^ 2) ^ 2) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_neg, Real.exp_log (by positivity)]

/-- On `ball z₀ 1`, `e^η ≥ (1 + b)^{-2}`. -/
theorem tf_exp_eta_ge (hb : 0 < b) {z₀ z : ℂ} (hz : z ∈ ball z₀ 1) :
    ((1 + b) ^ 2)⁻¹ ≤ Real.exp (tf_eta b z₀ z) := by
  rw [tf_exp_eta hb]
  have h1 : ‖z - z₀‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hz
  have h2 : ‖z - z₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - z₀)]
  have hp := tf_one_add_pos hb (sq_nonneg ‖z - z₀‖)
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le (by nlinarith) 2)

theorem tf_hasDerivAt_lin (b t : ℝ) : HasDerivAt (fun t ↦ 1 + b * t) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add 1

theorem tf_hasDerivAt_prof {t : ℝ} (ht : 0 < 1 + b * t) :
    HasDerivAt (tf_prof b) (-2 * (b / (1 + b * t))) t :=
  ((tf_hasDerivAt_lin b t).log ht.ne').const_mul (-2)

theorem tf_hasDerivAt_dprof {t : ℝ} (ht : 0 < 1 + b * t) :
    HasDerivAt (fun s ↦ -2 * (b / (1 + b * s))) (2 * b ^ 2 / (1 + b * t) ^ 2) t := by
  have h2 := ((tf_hasDerivAt_lin b t).inv ht.ne').const_mul (-2 * b)
  convert h2 using 1
  · ext s; simp only [Pi.inv_apply]; ring
  · ring

/-- `Δη ≥ -2b`. -/
theorem tf_lap_eta_ge (hb : 0 < b) (z₀ z : ℂ) : -(2 * b) ≤ lap (tf_eta b z₀) z := by
  have he := lap_comp_sub (fun w ↦ tf_prof b (‖w‖ ^ 2)) z₀ z
  rw [show lap (tf_eta b z₀) z = lap (fun w ↦ tf_prof b (‖w‖ ^ 2)) (z - z₀) from he]
  set t := ‖z - z₀‖ ^ 2 with ht_def
  have ht : 0 ≤ t := sq_nonneg _
  have hpos : 0 < 1 + b * t := tf_one_add_pos hb ht
  have hC : ContDiffAt ℝ 2 (tf_prof b) t := by
    have : ContDiffAt ℝ 2 (fun t ↦ 1 + b * t) t := by fun_prop
    exact contDiffAt_const.mul (this.log hpos.ne')
  rw [lap_comp_normSq hC]
  have hcont : Continuous (fun s : ℝ ↦ 1 + b * s) := by fun_prop
  have hev : ∀ᶠ s in 𝓝 t, 0 < 1 + b * s :=
    continuousAt_const.eventually_lt hcont.continuousAt hpos
  have hd : deriv (tf_prof b) =ᶠ[𝓝 t] fun s ↦ -2 * (b / (1 + b * s)) :=
    hev.mono fun s hs ↦ (tf_hasDerivAt_prof hs).deriv
  rw [hd.deriv_eq, (tf_hasDerivAt_prof hpos).deriv, (tf_hasDerivAt_dprof hpos).deriv]
  have h1 : 0 ≤ t * (2 * b ^ 2 / (1 + b * t) ^ 2) := by positivity
  have h2 : b / (1 + b * t) ≤ b := div_le_self hb.le (by nlinarith)
  linarith

theorem tf_dbar_eta (hb : 0 < b) (z₀ z : ℂ) :
    dbar (cplx (tf_eta b z₀)) z =
      (((-2 * (b / (1 + b * ‖z - z₀‖ ^ 2))) : ℝ) : ℂ) * (z - z₀) := by
  have hpos := tf_one_add_pos hb (sq_nonneg ‖z - z₀‖)
  have h1 := dbar_comp_sub (cplx (fun u ↦ tf_prof b (‖u‖ ^ 2))) z₀ z
  have h2 := dbar_cplx_comp_normSq (G := tf_prof b) (w := z - z₀)
    (tf_hasDerivAt_prof hpos).differentiableAt
  rw [(tf_hasDerivAt_prof hpos).deriv] at h2
  exact h1.trans h2

/-- `|∂̄η|² ≤ b`. -/
theorem tf_norm_dbar_eta_sq_le (hb : 0 < b) (z₀ z : ℂ) :
    ‖dbar (cplx (tf_eta b z₀)) z‖ ^ 2 ≤ b := by
  rw [tf_dbar_eta hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hpos := tf_one_add_pos hb (sq_nonneg ‖z - z₀‖)
  set t := ‖z - z₀‖ ^ 2 with ht
  rw [show (-2 * (b / (1 + b * t))) ^ 2 * t = 4 * b ^ 2 * t / (1 + b * t) ^ 2 by
    field_simp; ring, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hb.le (sq_nonneg (1 - b * t))]

/-- `∫₀^∞ (1 + b t)^{-2} dt < ∞`. -/
theorem tf_integrableOn_prof (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ ((1 + b * t) ^ 2)⁻¹) (Ioi 0) := by
  set g : ℝ → ℝ := fun t ↦ -(b * (1 + b * t))⁻¹ with hg
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (((1 + b * t) ^ 2)⁻¹) t := by
    intro t ht
    have hpos : 0 < 1 + b * t := tf_one_add_pos hb (le_of_lt ht)
    have h1 : HasDerivAt (fun t ↦ b * (1 + b * t)) (b * b) t :=
      (tf_hasDerivAt_lin b t).const_mul b
    have h2 := (h1.inv (by positivity)).neg
    convert h2 using 1
    field_simp
  refine integrableOn_Ioi_deriv_of_nonneg (g := g) (l := 0) ?_ hderiv
    (fun t _ ↦ by positivity) ?_
  · have hc : Continuous (fun t : ℝ ↦ b * (1 + b * t)) := by fun_prop
    exact (hc.continuousAt.inv₀ (by simp; exact hb.ne')).neg.continuousWithinAt
  · have h1 : Tendsto (fun t : ℝ ↦ b * (1 + b * t)) atTop atTop :=
      Tendsto.const_mul_atTop hb
        (tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hb))
    rw [show (0 : ℝ) = -0 by simp]
    exact (tendsto_inv_atTop_zero.comp h1).neg

/-- The constant `∫_ℂ e^η dm = π ∫₀^∞ (1 + b t)^{-2} dt` (independent of the centre). -/
def tf_etaInt (b : ℝ) : ℝ := Real.pi * ∫ t in Ioi (0 : ℝ), ((1 + b * t) ^ 2)⁻¹

theorem tf_lintegral_exp_eta (hb : 0 < b) (z₀ : ℂ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (tf_eta b z₀ z)) = ENNReal.ofReal (tf_etaInt b) := by
  have hI := tf_integrableOn_prof hb
  have e : (fun z ↦ Real.exp (tf_eta b z₀ z)) =
      fun z ↦ (fun t : ℝ ↦ ((1 + b * t) ^ 2)⁻¹) (‖z - z₀‖ ^ 2) := by
    ext z; exact tf_exp_eta hb z₀ z
  have hint : Integrable (fun z ↦ Real.exp (tf_eta b z₀ z)) := by
    rw [e]; exact integrable_comp_normSq_sub z₀ hI
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z ↦ (Real.exp_pos _).le), e,
    integral_comp_normSq_sub z₀ hI, tf_etaInt]

end Twist

/-! ### Product rule for weak solutions, and minimality -/

section Weak

/-- **Product rule** for a weak solution on `ℂ` and a smooth function `E`:
`∂̄(u E) = f E + u ∂̄E`. -/
theorem tf_isWeakDbarSol_mul {u f E : ℂ → ℂ} (hu : IsWeakDbarSol univ u f)
    (hE : ContDiff ℝ (⊤ : ℕ∞) E) :
    IsWeakDbarSol univ (fun z ↦ u z * E z) (fun z ↦ f z * E z + u z * dbar E z) := by
  have hEc : Continuous E := hE.continuous
  have hdE : Continuous (dbar E) := (contDiff_dbar (contDiff_two_of_contDiff_top hE)).continuous
  refine ⟨hu.1.mul_continuousOn hEc.continuousOn isOpen_univ.isLocallyClosed, ?_,
    fun α hα hc _ ↦ ?_⟩
  · exact (hu.2.1.mul_continuousOn hEc.continuousOn isOpen_univ.isLocallyClosed).add
      (hu.1.mul_continuousOn hdE.continuousOn isOpen_univ.isLocallyClosed)
  set β : ℂ → ℂ := fun z ↦ E z * α z with hβdef
  have hβ : ContDiff ℝ (⊤ : ℕ∞) β := hE.mul hα
  have hβc : HasCompactSupport β := hc.mul_left
  have key := hu.2.2 β hβ hβc (subset_univ _)
  have hdβ : ∀ z, dbar β z = dbar E z * α z + E z * dbar α z := fun z ↦
    dbar_mul (hE.differentiable (by simp) z) (hα.differentiable (by simp) z)
  have hα1 := contDiff_one_of_top hα
  have i1 : Integrable (fun z ↦ u z * dbar β z) :=
    integrable_mul_dbar_of_locallyIntegrableOn hu.1 (contDiff_one_of_top hβ) hβc (subset_univ _)
  have i2 : Integrable (fun z ↦ u z * (dbar E z * α z)) :=
    integrable_mul_of_locallyIntegrableOn hu.1 (hdE.mul hα1.continuous) hc.mul_left
      (subset_univ _)
  have i3 : Integrable (fun z ↦ f z * β z) :=
    integrable_mul_of_locallyIntegrableOn hu.2.1 hβ.continuous hβc (subset_univ _)
  calc ∫ z, u z * E z * dbar α z = ∫ z, (u z * dbar β z - u z * (dbar E z * α z)) := by
        congr 1; ext z; rw [hdβ]; ring
    _ = (∫ z, u z * dbar β z) - ∫ z, u z * (dbar E z * α z) := integral_sub i1 i2
    _ = -((∫ z, f z * β z) + ∫ z, u z * (dbar E z * α z)) := by rw [key]; ring
    _ = -∫ z, (f z * E z + u z * dbar E z) * α z := by
        rw [← integral_add i3 i2]; congr 2; ext z; simp only [hβdef]; ring

/-- **Minimality** (Pythagoras in `L²(e^{-φ})`): if `v ⊥ H`, then `‖v‖ ≤ ‖v + H‖`. -/
theorem tf_lintegral_le_of_orth {φ : ℂ → ℝ} (hφ : Measurable φ) {v H : ℂ → ℂ}
    (hv : AEStronglyMeasurable v volume) (hH : AEStronglyMeasurable H volume)
    (hvfin : ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-φ z)) < ∞)
    (hHfin : ∫⁻ z, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-φ z)) < ∞)
    (horth : ∫ z, v z * conj (H z) * ((Real.exp (-φ z) : ℝ) : ℂ) = 0) :
    ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-φ z)) ≤
      ∫⁻ z, ENNReal.ofReal (‖v z + H z‖ ^ 2 * Real.exp (-φ z)) := by
  have hvL : MemLp v 2 (c4_wmeas univ φ) := c4_memLp (Ω := univ) hφ
    (by rwa [Measure.restrict_univ]) (by rwa [Measure.restrict_univ])
  have hHL : MemLp H 2 (c4_wmeas univ φ) := c4_memLp (Ω := univ) hφ
    (by rwa [Measure.restrict_univ]) (by rwa [Measure.restrict_univ])
  set Lv := hvL.toLp v
  set LH := hHL.toLp H
  have hinner : inner ℂ LH Lv = 0 := by
    rw [c4_inner_eq hφ LH Lv (MemLp.coeFn_toLp hHL) (MemLp.coeFn_toLp hvL),
      Measure.restrict_univ]
    exact horth
  have hsum : (Lv + LH : Lp ℂ 2 (c4_wmeas univ φ)) =ᵐ[c4_wmeas univ φ] fun z ↦ v z + H z := by
    filter_upwards [Lp.coeFn_add Lv LH, MemLp.coeFn_toLp hvL, MemLp.coeFn_toLp hHL]
      with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  have e1 := c4_ofReal_norm_sq hφ Lv (MemLp.coeFn_toLp hvL)
  have e2 := c4_ofReal_norm_sq hφ (Lv + LH) hsum
  rw [Measure.restrict_univ] at e1 e2
  rw [← e1, ← e2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) Lv LH
    (by rw [inner_eq_zero_symm]; exact hinner)
  nlinarith [mul_self_nonneg ‖LH‖]

end Weak

end BOC
