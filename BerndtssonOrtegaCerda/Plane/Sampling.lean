import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Geometry.Separated
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Potential.DensityTransfer
import BerndtssonOrtegaCerda.Plane.SamplingAux

/-!
# M12 — Theorem 1(b): dense ⇒ sampling in `F²_φ(ℂ)`

See `blueprint/M12_SamplingPlane.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Step A. -/
theorem integral_normSq_exp_mul_lap_nonneg {h : ℂ → ℂ} {ψ : ℂ → ℝ} (hh : Differentiable ℂ h)
    (hψ : ContDiff ℝ 2 ψ) {L : ℝ} (hL : ∀ z, |lap ψ z| ≤ L)
    (hfin : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-ψ z)) < ∞) :
    0 ≤ ∫ z, ‖h z‖ ^ 2 * Real.exp (-ψ z) * lap ψ z :=
  integral_normSq_exp_mul_lap_nonneg_aux hh hψ hL hfin

/-- The sampling weight. -/
def samplingWeight (φ : ℂ → ℝ) (Γ : Set ℂ) (a b t ε : ℝ) (z : ℂ) : ℝ :=
  φ z + t * ∑' w : Γ, (sFun a b (‖z - w‖ ^ 2) - sFun (ε ^ 2 / 4) (ε ^ 2) (‖z - w‖ ^ 2))

theorem samplingWeight_eq (φ : ℂ → ℝ) (Γ : Set ℂ) (a b t ε : ℝ) :
    samplingWeight φ Γ a b t ε = fun z ↦ φ z + t * ∑' w : Γ, sampQ a b ε (z - w) := rfl

section samplingWeightAux

variable {Γ : Set ℂ} {a b ε : ℝ}

theorem sampQ_vanish (ha : 0 < a) (hab : a < b) (hε : 0 < ε) (hεa : ε ^ 2 ≤ a)
    (z : ℂ) : ∀ w ∈ Γ, w ∉ Metric.ball z (Real.sqrt b) → sampQ a b ε (z - w) = 0 := by
  intro w _ hw
  apply sampQ_eq_zero_of_le_norm ha hab hε hεa
  rw [Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hw
  exact hw

theorem IsSeparated.contDiff_tsum_sampQ (hΓ : IsSeparated Γ) (ha : 0 < a) (hab : a < b)
    (hε : 0 < ε) (hεa : ε ^ 2 ≤ a) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∑' w : Γ, sampQ a b ε (z - w)) :=
  hΓ.contDiff_tsum_of_support_subset_ball (fun w z ↦ sampQ a b ε (z - w))
    (fun w _ ↦ support_sampQ_sub_subset ha hab hε hεa w)
    (fun _ _ ↦ (contDiff_sampQ ha hab hε).comp (contDiff_id.sub contDiff_const))

theorem IsSeparated.lap_tsum_sampQ (hΓ : IsSeparated Γ) (ha : 0 < a) (hab : a < b)
    (hε : 0 < ε) (hεa : ε ^ 2 ≤ a) (z₀ : ℂ) :
    lap (fun z ↦ ∑' w : Γ, sampQ a b ε (z - w)) z₀ =
      Real.pi * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z₀ - Real.pi * kernelSum a b Γ z₀ := by
  set T := (hΓ.finite_inter_ball z₀ (Real.sqrt b + 1)).toFinset with hT
  have hev : (fun z ↦ ∑' w : Γ, sampQ a b ε (z - w)) =ᶠ[𝓝 z₀]
      fun z ↦ ∑ w ∈ T, sampQ a b ε (z - w) :=
    hΓ.eventually_tsum_eq_sum_of_support_subset_ball (fun w z ↦ sampQ a b ε (z - w))
      (fun w _ ↦ support_sampQ_sub_subset ha hab hε hεa w) z₀
  have hQC : ContDiff ℝ 2 (sampQ a b ε) := (contDiff_sampQ ha hab hε).of_le (by simp)
  rw [lap_congr hev, lap_finset_sum (F := fun w z ↦ sampQ a b ε (z - w)) T (fun w _ ↦ (hQC.comp
    (contDiff_id.sub contDiff_const)).contDiffAt)]
  simp_rw [lap_comp_sub (sampQ a b ε), lap_sampQ ha hab hε]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hε2 : 0 < ε ^ 2 := by positivity
  have hsb : Real.sqrt (ε ^ 2) ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith)
  have hk1 : kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z₀ = ∑ w ∈ T, kernel (ε ^ 2 / 4) (ε ^ 2) (z₀ - w) :=
    hΓ.tsum_eq_sum_of_support_subset_ball (fun w z ↦ kernel (ε ^ 2 / 4) (ε ^ 2) (z - w))
      (fun w _ ↦ (support_kernel_sub_subset (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε)
        w).trans (Metric.ball_subset_ball hsb)) (Metric.mem_ball_self one_pos)
  have hk2 : kernelSum a b Γ z₀ = ∑ w ∈ T, kernel a b (z₀ - w) :=
    hΓ.tsum_eq_sum_of_support_subset_ball (fun w z ↦ kernel a b (z - w))
      (fun w _ ↦ support_kernel_sub_subset ha hab w) (Metric.mem_ball_self one_pos)
  rw [hk1, hk2]

/-- Estimate (ii') for the sum: `|∑ Q_ε(z − w) − log ε²| ≤ C_own + N C_far` near `w₀ ∈ Γ`. -/
theorem IsSeparated.abs_tsum_sampQ_sub_log_le (hΓ : IsSeparated Γ) {εs : ℝ}
    (hsep : ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y → εs ≤ dist x y) (ha : 0 < a) (hab : a < b) {N : ℕ}
    (hN : ∀ z, (Γ ∩ Metric.ball z (Real.sqrt b)).ncard ≤ N) {Cown Cfar : ℝ}
    (hown : ∀ ε : ℝ, 0 < ε → ε ^ 2 ≤ a → ∀ z : ℂ, ‖z‖ < ε →
      |sampQ a b ε z - Real.log (ε ^ 2)| ≤ Cown)
    (hCfar : 0 ≤ Cfar)
    (hfar : ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, εs / 2 ≤ ‖z‖ → ε ≤ ‖z‖ → |sampQ a b ε z| ≤ Cfar)
    (hε : 0 < ε) (hεa : ε ^ 2 ≤ a) (hεs : ε ≤ εs / 2) {w₀ : ℂ} (hw₀ : w₀ ∈ Γ) {z : ℂ}
    (hz : z ∈ Metric.ball w₀ ε) :
    |∑' w : Γ, sampQ a b ε (z - w) - Real.log (ε ^ 2)| ≤ Cown + N * Cfar := by
  have hfin := hΓ.finite_inter_ball z (Real.sqrt b)
  rw [hΓ.tsum_eq_sum_of_vanish (sampQ_vanish (Γ := Γ) ha hab hε hεa z)]
  set T := hfin.toFinset with hT
  have hzw₀ : dist z w₀ < ε := Metric.mem_ball.1 hz
  have hεsa : ε ≤ Real.sqrt a := Real.le_sqrt_of_sq_le hεa
  have hsab : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.le hab
  have hw₀T : w₀ ∈ T := by
    rw [hT, Set.Finite.mem_toFinset]
    refine ⟨hw₀, ?_⟩
    rw [Metric.mem_ball, dist_comm]
    linarith
  rw [← Finset.add_sum_erase T _ hw₀T]
  have h1 : |sampQ a b ε (z - w₀) - Real.log (ε ^ 2)| ≤ Cown := by
    apply hown ε hε hεa
    rw [← dist_eq_norm]; exact hzw₀
  have h2 : |∑ w ∈ T.erase w₀, sampQ a b ε (z - w)| ≤ N * Cfar := by
    calc |∑ w ∈ T.erase w₀, sampQ a b ε (z - w)|
        ≤ ∑ w ∈ T.erase w₀, |sampQ a b ε (z - w)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ T.erase w₀, Cfar := Finset.sum_le_sum fun w hw ↦ by
          rw [Finset.mem_erase, hT, Set.Finite.mem_toFinset] at hw
          have hd := hsep w hw.2.1 w₀ hw₀ hw.1
          have htri := dist_triangle w z w₀
          have hzw : εs / 2 ≤ ‖z - w‖ := by
            rw [← dist_eq_norm, dist_comm]; linarith
          exact hfar ε hε _ hzw (hεs.trans hzw)
      _ = (T.erase w₀).card * Cfar := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * Cfar := by
          gcongr ?_ * _
          calc ((T.erase w₀).card : ℝ) ≤ T.card := by
                exact_mod_cast Finset.card_erase_le
            _ = (Γ ∩ Metric.ball z (Real.sqrt b)).ncard := by
                rw [Set.ncard_eq_toFinset_card _ hfin]
            _ ≤ N := by exact_mod_cast hN z
  calc |sampQ a b ε (z - w₀) + ∑ w ∈ T.erase w₀, sampQ a b ε (z - w) - Real.log (ε ^ 2)|
      = |(sampQ a b ε (z - w₀) - Real.log (ε ^ 2)) + ∑ w ∈ T.erase w₀, sampQ a b ε (z - w)| := by
        ring_nf
    _ ≤ |sampQ a b ε (z - w₀) - Real.log (ε ^ 2)| + |∑ w ∈ T.erase w₀, sampQ a b ε (z - w)| :=
        abs_add_le _ _
    _ ≤ Cown + N * Cfar := add_le_add h1 h2

end samplingWeightAux

theorem samplingWeight_spec {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) (hΓ : IsSeparated Γ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ε₁ > 0, ∃ C₁ : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₁,
      ContDiff ℝ 2 (samplingWeight φ Γ a b t ε) ∧
      (∀ z, samplingWeight φ Γ a b t ε z ≤ φ z) ∧
      (∃ Cε : ℝ, ∀ z, φ z - Cε ≤ samplingWeight φ Γ a b t ε z) ∧
      (∀ w ∈ Γ, ∀ z ∈ Metric.ball w ε,
        |samplingWeight φ Γ a b t ε z - φ z - t * Real.log (ε ^ 2)| ≤ C₁) ∧
      (∀ z, lap (samplingWeight φ Γ a b t ε) z =
        lap φ z + Real.pi * t * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z
          - Real.pi * t * kernelSum a b Γ z) := by
  obtain ⟨εs, hεs0, hsep⟩ := id hΓ
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le (Real.sqrt b)
  obtain ⟨Cown, hCown0, hown⟩ := exists_abs_sampQ_sub_log_le ha hab
  obtain ⟨Cfar, hCfar0, hfar⟩ := exists_abs_sampQ_far_le ha hab (half_pos hεs0)
  refine ⟨min (Real.sqrt a) (εs / 2), lt_min (Real.sqrt_pos.2 ha) (half_pos hεs0),
    Cown + N * Cfar, fun t ht ε hε ↦ ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hε0, hε1⟩ := hε
  have hεa : ε ^ 2 ≤ a := (Real.le_sqrt hε0.le ha.le).1 (hε1.trans (min_le_left _ _))
  have hεs : ε ≤ εs / 2 := hε1.trans (min_le_right _ _)
  set S : ℂ → ℝ := fun z ↦ ∑' w : Γ, sampQ a b ε (z - w) with hS
  have hψ : samplingWeight φ Γ a b t ε = fun z ↦ φ z + t * S z := rfl
  have hSC : ContDiff ℝ 2 S := (hΓ.contDiff_tsum_sampQ ha hab hε0 hεa).of_le (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hψ]; exact hφ.contDiff.add (contDiff_const.mul hSC)
  · intro z
    rw [hψ]
    have : S z ≤ 0 := tsum_nonpos fun w ↦ sampQ_nonpos hab hε0 hεa _
    have : t * S z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le this
    linarith
  · obtain ⟨CQ, hCQ0, hCQ⟩ := exists_abs_sampQ_le ha hab hε0 hεa
    refine ⟨N * CQ, fun z ↦ ?_⟩
    have hb := hΓ.abs_tsum_le_of_vanish (hN z) hCQ0 (g := fun w ↦ sampQ a b ε (z - w))
      (sampQ_vanish (Γ := Γ) ha hab hε0 hεa z) (fun w _ ↦ hCQ _)
    have h1 : -(N * CQ) ≤ S z := (abs_le.1 hb).1
    have hNC : 0 ≤ (N : ℝ) * CQ := by positivity
    rw [hψ]
    nlinarith
  · intro w hw z hz
    have hb := hΓ.abs_tsum_sampQ_sub_log_le hsep ha hab hN hown hCfar0 hfar hε0 hεa hεs hw hz
    rw [hψ]
    rw [show φ z + t * S z - φ z - t * Real.log (ε ^ 2) = t * (S z - Real.log (ε ^ 2)) by ring,
      abs_mul, abs_of_pos ht0]
    have h0 : 0 ≤ |S z - Real.log (ε ^ 2)| := abs_nonneg _
    calc t * |S z - Real.log (ε ^ 2)| ≤ 1 * |S z - Real.log (ε ^ 2)| := by gcongr
      _ ≤ Cown + N * Cfar := by rw [one_mul]; exact hb
  · intro z
    rw [hψ, lap_add (φ := φ) (ψ := fun z ↦ t * S z) hφ.contDiff.contDiffAt
      (contDiff_const.mul hSC).contDiffAt, lap_const_mul t hSC.contDiffAt,
      hΓ.lap_tsum_sampQ ha hab hε0 hεa]
    ring

theorem volume_ball_eq_ofReal (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr, mul_comm]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]

/-- Comparison of `|h|²e^{-φ}` with `|h e^{-G}|²` when `|φ - φ(w) - 2 Re G| ≤ K`. -/
theorem local_g_bounds {φ : ℂ → ℝ} {G : ℂ → ℂ} {w z : ℂ} {K : ℝ}
    (hG : |φ z - φ w - 2 * (G z).re| ≤ K) (h : ℂ → ℂ) :
    ‖h z‖ ^ 2 * Real.exp (-φ z) ≤
        Real.exp K * Real.exp (-φ w) * ‖h z * Complex.exp (-G z)‖ ^ 2 ∧
      ‖h z * Complex.exp (-G z)‖ ^ 2 ≤
        Real.exp K * Real.exp (φ w) * (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
  have e1 : ‖h z * Complex.exp (-G z)‖ ^ 2 = ‖h z‖ ^ 2 * Real.exp (-2 * (G z).re) := by
    rw [norm_mul, Complex.norm_exp, mul_pow, sq (Real.exp _), ← Real.exp_add, neg_re]
    ring_nf
  have hab := abs_le.1 hG
  rw [e1]
  constructor
  · calc ‖h z‖ ^ 2 * Real.exp (-φ z)
        ≤ ‖h z‖ ^ 2 * Real.exp (K + -φ w + -2 * (G z).re) := by
          gcongr; linarith [hab.1]
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  · calc ‖h z‖ ^ 2 * Real.exp (-2 * (G z).re)
        ≤ ‖h z‖ ^ 2 * Real.exp (K + φ w + -φ z) := by
          gcongr; linarith [hab.2]
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

/-- Step C. -/
theorem local_sampling_estimate {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM : ∀ z, |lap φ z| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℂ, Differentiable ℂ h → ∀ w : ℂ, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∫⁻ z in Metric.ball w ε, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) ≤
        ENNReal.ofReal (C * ε ^ 2 * (‖h w‖ ^ 2 * Real.exp (-φ w))) +
        ENNReal.ofReal (C * ε ^ 4) *
          ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
  set K₀ : ℝ := 16 * M * 1 * 2 with hK₀
  set A : ℝ := Real.exp K₀ with hA
  have hA0 : 0 < A := Real.exp_pos _
  set C : ℝ := 2 * Real.pi * A + 512 * A ^ 2 with hC
  refine ⟨C, by positivity, fun h hh w ε hε ↦ ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  set I₁ := ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) with hI₁
  by_cases htop : I₁ = ⊤
  · rw [htop, ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    simp
  obtain ⟨G, hGd, hG0, hGb⟩ := exists_local_holo_approx (φ := φ) (a := w) (R := 1) (R' := 2)
    (M := M) one_pos one_lt_two hφ.contDiffOn (fun z _ ↦ hM z)
  set g : ℂ → ℂ := fun z ↦ h z * Complex.exp (-G z) with hg
  have hgd : DifferentiableOn ℂ g (Metric.ball w 1) :=
    hh.differentiableOn.mul hGd.neg.cexp
  have hgw : g w = h w := by simp [hg, hG0]
  have hb : ∀ z ∈ Metric.ball w 1, ‖h z‖ ^ 2 * Real.exp (-φ z) ≤
        A * Real.exp (-φ w) * ‖g z‖ ^ 2 ∧
      ‖g z‖ ^ 2 ≤ A * Real.exp (φ w) * (‖h z‖ ^ 2 * Real.exp (-φ z)) :=
    fun z hz ↦ local_g_bounds (hGb z hz) h
  set J := I₁.toReal with hJ
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  have hI₁J : I₁ = ENNReal.ofReal J := (ENNReal.ofReal_toReal htop).symm
  have hgint : ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (‖g z‖ ^ 2) ≤
      ENNReal.ofReal (A * Real.exp (φ w) * J) := by
    calc ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (‖g z‖ ^ 2)
        ≤ ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (A * Real.exp (φ w)) *
            ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
          refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hb z hz).2
      _ = ENNReal.ofReal (A * Real.exp (φ w)) * I₁ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by rw [hI₁J, ← ENNReal.ofReal_mul (by positivity)]
  set D2 : ℝ := 256 / Real.pi * (A * Real.exp (φ w) * J) with hD2
  have hD20 : 0 ≤ D2 := by positivity
  have hderiv : ∀ z ∈ Metric.ball w (1 / 2), ‖deriv g z‖ ≤ Real.sqrt D2 := by
    intro z hz
    have h1 := norm_deriv_sq_le one_pos hgd hz
    have h2 : ENNReal.ofReal (‖deriv g z‖ ^ 2) ≤ ENNReal.ofReal D2 := by
      refine h1.trans ?_
      rw [one_pow, mul_one, hD2, ENNReal.ofReal_mul (by positivity)]
      gcongr
    rw [ENNReal.ofReal_le_ofReal_iff hD20] at h2
    exact Real.le_sqrt_of_sq_le h2
  set Y : ℝ := A * Real.exp (-φ w) * (2 * ‖h w‖ ^ 2 + 2 * ε ^ 2 * D2) with hY
  have hpt : ∀ z ∈ Metric.ball w ε, ‖h z‖ ^ 2 * Real.exp (-φ z) ≤ Y := by
    intro z hz
    have hzw : z ∈ Metric.ball w (1 / 2) := Metric.ball_subset_ball hε1 hz
    have hz1 : z ∈ Metric.ball w 1 := Metric.ball_subset_ball (by norm_num) hzw
    have hmv : ‖g z - g w‖ ≤ Real.sqrt D2 * ‖z - w‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le (fun x hx ↦ ?_) hderiv
        (convex_ball _ _) (Metric.mem_ball_self (by norm_num)) hzw
      exact hgd.differentiableAt (isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by norm_num) hx))
    have hzw' : ‖z - w‖ ≤ ε := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hz).le
    have hgz : ‖g z‖ ≤ ‖h w‖ + Real.sqrt D2 * ε := by
      have := norm_le_norm_add_norm_sub' (g z) (g w)
      rw [hgw] at this hmv
      nlinarith [Real.sqrt_nonneg D2]
    have hgz2 : ‖g z‖ ^ 2 ≤ 2 * ‖h w‖ ^ 2 + 2 * ε ^ 2 * D2 := by
      have hs := Real.sq_sqrt hD20
      have h0 : 0 ≤ ‖g z‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖h w‖ - Real.sqrt D2 * ε), Real.sqrt_nonneg D2]
    calc ‖h z‖ ^ 2 * Real.exp (-φ z) ≤ A * Real.exp (-φ w) * ‖g z‖ ^ 2 := (hb z hz1).1
      _ ≤ Y := by rw [hY]; gcongr
  have hint : ∫⁻ z in Metric.ball w ε, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) ≤
      ENNReal.ofReal (Y * (Real.pi * ε ^ 2)) := by
    calc ∫⁻ z in Metric.ball w ε, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))
        ≤ ∫⁻ z in Metric.ball w ε, ENNReal.ofReal Y :=
          setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal (hpt z hz)
      _ = ENNReal.ofReal Y * ENNReal.ofReal (Real.pi * ε ^ 2) := by
          rw [setLIntegral_const, volume_ball_eq_ofReal w hε0.le]
      _ = _ := by
          rw [← ENNReal.ofReal_mul]
          rw [hY]; positivity
  set X : ℝ := ‖h w‖ ^ 2 * Real.exp (-φ w) with hX
  have hX0 : 0 ≤ X := by positivity
  have hYeq : Y * (Real.pi * ε ^ 2) = 2 * Real.pi * A * ε ^ 2 * X + 512 * A ^ 2 * ε ^ 4 * J := by
    have hexp : Real.exp (-φ w) * Real.exp (φ w) = 1 := by
      rw [← Real.exp_add]; simp
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hpi' : Real.pi * (256 / Real.pi) = 256 := by field_simp
    rw [hY, hD2, hX]
    linear_combination (2 * A ^ 2 * ε ^ 4 * J * (Real.pi * (256 / Real.pi))) * hexp +
      (2 * A ^ 2 * ε ^ 4 * J) * hpi'
  refine hint.trans ?_
  rw [hI₁J, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hYeq, hC]
  have : (2 * Real.pi * A + 512 * A ^ 2) * ε ^ 2 * X + (2 * Real.pi * A + 512 * A ^ 2) * ε ^ 4 * J
      - (2 * Real.pi * A * ε ^ 2 * X + 512 * A ^ 2 * ε ^ 4 * J) =
      512 * A ^ 2 * ε ^ 2 * X + 2 * Real.pi * A * ε ^ 4 * J := by ring
  have : 0 ≤ 512 * A ^ 2 * ε ^ 2 * X + 2 * Real.pi * A * ε ^ 4 * J := by positivity
  linarith

/-- Step E. -/
theorem upper_sampling {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) (hΓ : IsSeparated Γ) :
    ∃ B : ℝ≥0, ∀ h : ℂ → ℂ, MemFock φ h → seqNormSq φ Γ h ≤ (B : ℝ≥0∞) * fockNormSq φ h := by
  obtain ⟨M, hM⟩ := hφ.lap_bdd
  have hM' : ∀ z, |lap φ z| ≤ M := fun z ↦ by
    rw [abs_of_nonneg (hφ.lap_nonneg z)]; exact hM z
  obtain ⟨ε, hε0, hε⟩ := hΓ
  set s : ℝ := min (ε / 2) 1 with hs
  have hs0 : 0 < s := lt_min (by linarith) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hsε : s ≤ ε / 2 := min_le_left _ _
  have hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → 2 * s ≤ dist a b := fun a ha b hb hab ↦ by
    have := hε a ha b hb hab; linarith
  set c : ℝ := Real.exp (64 * M) / (Real.pi * s ^ 2) with hc
  refine ⟨Real.toNNReal c, fun h hh ↦ ?_⟩
  have hhc : Continuous h := hh.1.continuous
  have hF : Measurable (fun z ↦ ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))) :=
    ((continuous_norm.comp hhc).pow 2 |>.mul
      (Real.continuous_exp.comp hφ.contDiff.continuous.neg)).measurable.ennreal_ofReal
  have hsum := tsum_lintegral_ball_le_of_sep (by positivity : 0 < 2 * s) hsep _ hF
  rw [show 2 * s / 2 = s by ring] at hsum
  have hpt : ∀ w : Γ, ENNReal.ofReal (‖h w‖ ^ 2 * Real.exp (-φ w)) ≤ ENNReal.ofReal c *
      ∫⁻ z in Metric.ball (w : ℂ) s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
    intro w
    have key := norm_sq_mul_exp_le hφ.contDiff hM' hh.1 (a := (w : ℂ)) hs0 hs1
    have hps : 0 < Real.pi * s ^ 2 := by positivity
    calc ENNReal.ofReal (‖h w‖ ^ 2 * Real.exp (-φ w))
        = ENNReal.ofReal ((Real.pi * s ^ 2)⁻¹) *
            ENNReal.ofReal (Real.pi * s ^ 2 * (‖h w‖ ^ 2 * Real.exp (-φ w))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, inv_mul_cancel₀ hps.ne',
            one_mul]
      _ ≤ ENNReal.ofReal ((Real.pi * s ^ 2)⁻¹) * (ENNReal.ofReal (Real.exp (64 * M)) *
            ∫⁻ z in Metric.ball (w : ℂ) s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))) := by
          gcongr
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hc, div_eq_mul_inv,
            mul_comm (Real.exp _)]
  calc seqNormSq φ Γ h
      ≤ ∑' w : Γ, ENNReal.ofReal c *
          ∫⁻ z in Metric.ball (w : ℂ) s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) :=
        ENNReal.tsum_le_tsum hpt
    _ = ENNReal.ofReal c * ∑' w : Γ,
          ∫⁻ z in Metric.ball (w : ℂ) s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal c * fockNormSq φ h := by gcongr; exact hsum
    _ = _ := rfl

/-! ### Step B -/

theorem IsSeparated.summable_of_vanish {Γ : Set ℂ} (hΓ : IsSeparated Γ) {z : ℂ} {R : ℝ}
    {g : ℂ → ℝ} (hg : ∀ w ∈ Γ, w ∉ Metric.ball z R → g w = 0) :
    Summable (fun w : Γ ↦ g w) := by
  apply summable_of_hasFiniteSupport
  refine ((hΓ.finite_inter_ball z R).preimage Subtype.val_injective.injOn).subset ?_
  intro w hw
  rw [Function.mem_support] at hw
  exact ⟨w.2, by_contra fun h ↦ hw (hg w w.2 h)⟩

/-- `∫ U B_ε ≤ (πε²/4)⁻¹ c ∑_w ∫_{B(w,ε)} V` when `U ≤ cV` on the balls `B(w, ε)`. -/
theorem IsSeparated.lintegral_mul_kernelSum_le {Γ : Set ℂ} (hΓ : IsSeparated Γ) {U V : ℂ → ℝ}
    (hU : Continuous U) (hU0 : ∀ z, 0 ≤ U z) {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (hUV : ∀ w ∈ Γ, ∀ z ∈ Metric.ball w ε, U z ≤ c * V z) :
    ∫⁻ z, ENNReal.ofReal (U z * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z) ≤
      ENNReal.ofReal ((Real.pi * (ε ^ 2 / 4))⁻¹ * c) *
        ∑' w : Γ, ∫⁻ z in Metric.ball (w : ℂ) ε, ENNReal.ofReal (V z) := by
  have : Countable Γ := hΓ.countable.to_subtype
  have ha := eps_sq_div_four_pos hε
  have hab := eps_sq_div_four_lt hε
  have hβc : Continuous (kernel (ε ^ 2 / 4) (ε ^ 2)) := (contDiff_kernel ha hab).continuous
  have hpt : ∀ z, ENNReal.ofReal (U z * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z) =
      ∑' w : Γ, ENNReal.ofReal (U z * kernel (ε ^ 2 / 4) (ε ^ 2) (z - w)) := by
    intro z
    have hsum : Summable (fun w : Γ ↦ kernel (ε ^ 2 / 4) (ε ^ 2) (z - w)) := by
      apply hΓ.summable_of_vanish (z := z) (R := ε)
        (g := fun w ↦ kernel (ε ^ 2 / 4) (ε ^ 2) (z - w))
      intro w _ hw
      apply kernel_eq_zero ha hab
      rw [Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hw
      exact pow_le_pow_left₀ hε.le hw 2
    rw [kernelSum, ← tsum_mul_left]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun w ↦ mul_nonneg (hU0 z) (kernel_nonneg ha hab _)) (hsum.mul_left _)
  simp_rw [hpt]
  rw [lintegral_tsum (f := fun (w : Γ) z ↦ ENNReal.ofReal (U z * kernel (ε ^ 2 / 4) (ε ^ 2)
    (z - w))) (fun w ↦ ((hU.mul (hβc.comp (continuous_id.sub continuous_const))
    ).measurable.ennreal_ofReal).aemeasurable)]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
  refine lintegral_mono fun z ↦ ?_
  by_cases hz : z ∈ Metric.ball (w : ℂ) ε
  · have h1 := hUV w w.2 z hz
    have hcV : 0 ≤ c * V z := (hU0 z).trans h1
    rw [Set.indicator_of_mem hz, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2 := kernel_le ha hab (z - w)
    have h3 := kernel_nonneg ha hab (z - w)
    calc U z * kernel (ε ^ 2 / 4) (ε ^ 2) (z - w)
        ≤ (c * V z) * (Real.pi * (ε ^ 2 / 4))⁻¹ := mul_le_mul h1 h2 h3 hcV
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hz]
    have : kernel (ε ^ 2 / 4) (ε ^ 2) (z - w) = 0 := by
      apply kernel_eq_zero ha hab
      rw [Metric.mem_ball, not_lt, dist_eq_norm] at hz
      exact pow_le_pow_left₀ hε.le hz 2
    rw [this, mul_zero, ENNReal.ofReal_zero]

/-- **Theorem 1(b).** -/
theorem theorem1b (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseFor φ Γ) : IsSampling φ Γ := by
  sorry

end BOC
