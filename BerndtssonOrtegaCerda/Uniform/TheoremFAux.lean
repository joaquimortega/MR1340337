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

end BOC
