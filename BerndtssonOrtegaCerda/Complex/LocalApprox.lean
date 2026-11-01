import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# M07 — Local holomorphic approximation of the weight

Substitute for the Riesz decomposition.  See `blueprint/M07_LocalApprox.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- `dz u` is `C¹` on an open set where `u` is `C²`. -/
private theorem contDiffOn_dz_of_contDiffOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 2 u Ω) : ContDiffOn ℝ 1 (dz u) Ω := by
  have h : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have h1 : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z 1) Ω := h.clm_apply contDiffOn_const
  have hI : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z I) Ω := h.clm_apply contDiffOn_const
  exact contDiffOn_const.mul (h1.sub (contDiffOn_const.mul hI))

/-- The support of a `ContDiffBump`, viewed as a complex function, lies in the closed ball of
radius `rOut`. -/
private theorem support_ofReal_bump_subset {a : ℂ} (χ : ContDiffBump a) :
    Function.support (fun z ↦ (χ z : ℂ)) ⊆ closedBall a χ.rOut := by
  intro z hz
  by_contra hz'
  apply hz
  rw [mem_closedBall, not_le] at hz'
  simp [χ.zero_of_le_dist hz'.le]

theorem exists_local_holo_approx {φ : ℂ → ℝ} {a : ℂ} {R R' M : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hφ : ContDiffOn ℝ 2 φ (Metric.ball a R'))
    (hM : ∀ z ∈ Metric.ball a R', |lap φ z| ≤ M) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball a R) ∧ G a = 0 ∧
      ∀ z ∈ Metric.ball a R, |φ z - φ a - 2 * (G z).re| ≤ 16 * M * R * R' := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a (mem_ball_self (hR.trans hRR')))
  set R₂ : ℝ := (R + R') / 2 with hR₂
  have hRR₂ : R < R₂ := by rw [hR₂]; linarith
  have hR₂R' : R₂ < R' := by rw [hR₂]; linarith
  have hsubR : ball a R ⊆ ball a R' := ball_subset_ball hRR'.le
  have hφat : ∀ z ∈ ball a R', ContDiffAt ℝ 2 φ z := fun z hz ↦
    hφ.contDiffAt (isOpen_ball.mem_nhds hz)
  -- Step 1: the cut-off `χ`, equal to `1` on `closedBall a R`, supported in `closedBall a R₂`.
  let χ : ContDiffBump a := ⟨R, R₂, hR, hRR₂⟩
  have hχsupp : Function.support (fun z ↦ (χ z : ℂ)) ⊆ closedBall a R₂ :=
    support_ofReal_bump_subset χ
  have hχ1 : ∀ z ∈ ball a R, χ z = 1 := fun z hz ↦
    χ.one_of_mem_closedBall (ball_subset_closedBall hz)
  -- the right-hand side `f = χ · lap φ`
  set f : ℂ → ℂ := fun z ↦ (lap φ z : ℂ) * (χ z : ℂ) with hf_def
  have hlapc : ContinuousOn (fun z ↦ (lap φ z : ℂ)) (ball a R') :=
    continuous_ofReal.comp_continuousOn (continuousOn_lap isOpen_ball hφ)
  have hχc : Continuous (fun z ↦ (χ z : ℂ)) := continuous_ofReal.comp χ.continuous
  have hχts : tsupport (fun z ↦ (χ z : ℂ)) ⊆ ball a R' :=
    (closure_minimal hχsupp isClosed_closedBall).trans (closedBall_subset_ball hR₂R')
  have hfc : Continuous f := continuous_mul_of_tsupport_subset isOpen_ball hlapc hχc hχts
  have hfcs : HasCompactSupport f :=
    (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_left
  have hfts : tsupport f ⊆ closedBall a R₂ :=
    tsupport_mul_subset_right.trans (closure_minimal hχsupp isClosed_closedBall)
  have hfM : ∀ z, ‖f z‖ ≤ M := by
    intro z
    simp only [hf_def, norm_mul, norm_real, Real.norm_eq_abs]
    by_cases hz : z ∈ ball a R'
    · calc |lap φ z| * |χ z| ≤ M * 1 := by
            gcongr
            · exact hM z hz
            · rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
        _ = M := mul_one M
    · have h0 : χ z = 0 := by
        refine χ.zero_of_le_dist ?_
        rw [mem_ball, not_lt] at hz
        exact hR₂R'.le.trans hz
      simp [h0, hM0]
  have hfeq : ∀ z ∈ ball a R, f z = lap φ z := fun z hz ↦ by
    simp [hf_def, hχ1 z hz]
  -- Step 2: the Cauchy transform `T` of `f`.
  set T : ℂ → ℂ := cauchyTransform f with hT_def
  have hTc : Continuous T := continuous_cauchyTransform hfc hfcs
  have hTb : ∀ w ∈ ball a R, ‖T w‖ ≤ 4 * M * R₂ := fun w hw ↦
    norm_cauchyTransform_le hfc hfM hfts (ball_subset_closedBall (ball_subset_ball hRR₂.le hw))
  have hTsol : IsWeakDbarSol univ T f := isWeakDbarSol_cauchyTransform hfc hfcs
  -- Step 3: `K = dz φ - T` is holomorphic on `ball a R`.
  have hcplx : ContDiffOn ℝ 2 (cplx φ) (ball a R') := ofRealCLM.contDiff.comp_contDiffOn hφ
  have hdz : ContDiffOn ℝ 1 (dz (cplx φ)) (ball a R') :=
    contDiffOn_dz_of_contDiffOn isOpen_ball hcplx
  set K : ℂ → ℂ := dz (cplx φ) - T with hK_def
  have hKsol : IsWeakDbarSol (ball a R) K 0 := by
    have h1 := (isWeakDbarSol_of_contDiffOn isOpen_ball hdz).mono hsubR
    have h2 := hTsol.mono (subset_univ (ball a R))
    refine (h1.sub h2).congr isOpen_ball ?_
    intro z hz
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [dbar_dz_cplx (hφat z (hsubR hz)), hfeq z hz, sub_self]
  have hKc : ContinuousOn K (ball a R) := (hdz.continuousOn.mono hsubR).sub hTc.continuousOn
  have hKd : DifferentiableOn ℂ K (ball a R) :=
    differentiableOn_of_isWeakDbarSol_zero isOpen_ball hKc hKsol
  -- Step 4: a primitive `G` of `K` with `G a = 0`.
  obtain ⟨G, hGa, hG⟩ := hKd.isExactOn_ball.with_val_at a 0
  refine ⟨G, fun z hz ↦ (hG z hz).differentiableAt.differentiableWithinAt, hGa, ?_⟩
  -- Step 5: the mean value inequality for `F = φ - 2 Re G`.
  sorry

/-- Local Bergman inequality for weighted norms [p. 117, "the other inequality is trivial"]. -/
theorem norm_sq_mul_exp_le {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiff ℝ 2 φ) (hM : ∀ z, |lap φ z| ≤ M)
    {h : ℂ → ℂ} (hh : Differentiable ℂ h) {a : ℂ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ENNReal.ofReal (Real.pi * s ^ 2 * (‖h a‖ ^ 2 * Real.exp (-φ a))) ≤
      ENNReal.ofReal (Real.exp (64 * M)) *
        ∫⁻ z in Metric.ball a s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
  sorry

end BOC
