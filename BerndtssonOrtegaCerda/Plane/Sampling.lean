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
  sorry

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

/-- **Theorem 1(b).** -/
theorem theorem1b (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseFor φ Γ) : IsSampling φ Γ := by
  sorry

end BOC
