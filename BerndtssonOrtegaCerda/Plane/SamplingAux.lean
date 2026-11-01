import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Potential.Radial

/-!
# Auxiliary lemmas for M12 (Theorem 1(b))

* Scaling of the Laplacian and a family of smooth cut-offs `χ(z/R)` with `|Δχ_R| ≤ C/R²`.
* Step A of `blueprint/M12_SamplingPlane.md`: `∫ |h|² e^{-ψ} Δψ ≥ 0`.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Scaling of the Laplacian -/

/-- `Δ (g(c·)) = c² (Δg)(c·)`. -/
theorem lap_comp_smul {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (c : ℝ) (z : ℂ) :
    lap (fun w ↦ g (c • w)) z = c ^ 2 * lap g (c • z) := by
  have hL : (fun w : ℂ ↦ g (c • w)) = g ∘ (c • ContinuousLinearMap.id ℝ ℂ) := by
    ext w; simp
  simp only [lap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, hL]
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hg _ le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h1 : (fun i : Fin 2 ↦ (c • ContinuousLinearMap.id ℝ ℂ) (![(1 : ℂ), 1] i)) =
      fun i ↦ c • ![(1 : ℂ), 1] i := by
    ext i; simp
  have h2 : (fun i : Fin 2 ↦ (c • ContinuousLinearMap.id ℝ ℂ) (![I, I] i)) =
      fun i ↦ c • ![I, I] i := by
    ext i; simp
  rw [h1, h2, ContinuousMultilinearMap.map_smul_univ, ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    smul_apply, ContinuousLinearMap.id_apply]
  ring

/-! ### A family of smooth cut-offs -/

/-- The base cut-off `χ(z) = cutProfile 1 4 (|z|²)`: `1` on `|z| ≤ 1`, `0` on `|z| ≥ 2`. -/
def baseCutoff (z : ℂ) : ℝ := cutProfile 1 4 (‖z‖ ^ 2)

theorem contDiff_baseCutoff : ContDiff ℝ (⊤ : ℕ∞) baseCutoff :=
  (contDiff_cutProfile (by norm_num)).comp (contDiff_norm_sq ℝ)

theorem baseCutoff_mem_Icc (z : ℂ) : baseCutoff z ∈ Set.Icc (0 : ℝ) 1 :=
  cutProfile_mem_Icc (by norm_num) _

theorem baseCutoff_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : baseCutoff z = 1 := by
  apply cutProfile_of_le (by norm_num)
  nlinarith [norm_nonneg z]

theorem baseCutoff_of_le_norm {z : ℂ} (hz : 2 ≤ ‖z‖) : baseCutoff z = 0 := by
  apply cutProfile_of_ge (by norm_num)
  nlinarith [norm_nonneg z]

theorem hasCompactSupport_baseCutoff : HasCompactSupport baseCutoff := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2)
  intro z hz
  rw [mem_closedBall, dist_zero_right, not_le] at hz
  exact baseCutoff_of_le_norm hz.le

theorem lap_baseCutoff_eq_zero {z : ℂ} (hz : 2 < ‖z‖) : lap baseCutoff z = 0 := by
  have hev : baseCutoff =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    have : {w : ℂ | 2 < ‖w‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz
    filter_upwards [this] with w hw
    exact baseCutoff_of_le_norm (le_of_lt hw)
  rw [lap_congr hev]
  simp [lap]

theorem exists_abs_lap_baseCutoff_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |lap baseCutoff z| ≤ K := by
  have hc : Continuous (lap baseCutoff) := by
    have := continuousOn_lap isOpen_univ
      ((contDiff_baseCutoff.of_le (by simp)).contDiffOn (s := univ))
    exact continuousOn_univ.1 this
  have hs : HasCompactSupport (lap baseCutoff) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2)
    intro z hz
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    exact lap_baseCutoff_eq_zero hz
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun z ↦ (hC z).trans (le_max_left _ _)⟩

/-- `χ_n(z) = χ(z/(n+1))`. -/
def cutoffSeq (n : ℕ) (z : ℂ) : ℝ := baseCutoff (((n : ℝ) + 1)⁻¹ • z)

theorem contDiff_cutoffSeq (n : ℕ) : ContDiff ℝ 2 (cutoffSeq n) :=
  (contDiff_baseCutoff.of_le (by simp)).comp (contDiff_const_smul _)

theorem hasCompactSupport_cutoffSeq (n : ℕ) : HasCompactSupport (cutoffSeq n) :=
  hasCompactSupport_baseCutoff.comp_smul (inv_ne_zero (by positivity))

theorem cutoffSeq_mem_Icc (n : ℕ) (z : ℂ) : cutoffSeq n z ∈ Set.Icc (0 : ℝ) 1 :=
  baseCutoff_mem_Icc _

theorem abs_lap_cutoffSeq_le {K : ℝ} (hK : ∀ z, |lap baseCutoff z| ≤ K) (n : ℕ) (z : ℂ) :
    |lap (cutoffSeq n) z| ≤ ((n : ℝ) + 1)⁻¹ ^ 2 * K := by
  have : lap (cutoffSeq n) z = ((n : ℝ) + 1)⁻¹ ^ 2 * lap baseCutoff (((n : ℝ) + 1)⁻¹ • z) :=
    lap_comp_smul (contDiff_baseCutoff.of_le (by simp)) _ z
  rw [this, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hK _) (by positivity)

theorem tendsto_cutoffSeq (z : ℂ) : Tendsto (fun n ↦ cutoffSeq n z) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
  filter_upwards [eventually_ge_atTop N] with n hn
  symm
  apply baseCutoff_of_norm_le
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos, mul_one]
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-! ### Step A -/

/-- Step A of M12: for `h` entire, `ψ ∈ C²` with bounded Laplacian and `|h|²e^{-ψ} ∈ L¹`,
`∫ |h|² e^{-ψ} Δψ ≥ 0`. -/
theorem integral_normSq_exp_mul_lap_nonneg_aux {h : ℂ → ℂ} {ψ : ℂ → ℝ}
    (hh : Differentiable ℂ h) (hψ : ContDiff ℝ 2 ψ) {L : ℝ} (hL : ∀ z, |lap ψ z| ≤ L)
    (hfin : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-ψ z)) < ∞) :
    0 ≤ ∫ z, ‖h z‖ ^ 2 * Real.exp (-ψ z) * lap ψ z := by
  set U : ℂ → ℝ := fun z ↦ ‖h z‖ ^ 2 * Real.exp (-ψ z) with hUdef
  have hU0 : ∀ z, 0 ≤ U z := fun z ↦ by positivity
  have hhC : ContDiff ℝ 2 h := (hh.contDiff (n := 2)).restrict_scalars ℝ
  have hUC : ContDiff ℝ 2 U :=
    ((contDiff_norm_sq ℝ).comp hhC).mul (Real.contDiff_exp.comp hψ.neg)
  have hUc : Continuous U := hUC.continuous
  have hlapc : Continuous (lap ψ) :=
    continuousOn_univ.1 (continuousOn_lap isOpen_univ hψ.contDiffOn)
  have hUi : Integrable U := by
    refine ⟨hUc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hU0)]
    exact hfin
  have hVi : Integrable (fun z ↦ U z * lap ψ z) := by
    refine (hUi.mul_const L).mono' (hUc.mul hlapc).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hU0 z), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hL z) (hU0 z)
  obtain ⟨K, hK0, hK⟩ := exists_abs_lap_baseCutoff_le
  have key : ∀ n : ℕ, -(((n : ℝ) + 1)⁻¹ ^ 2 * K * ∫ z, U z) ≤
      ∫ z, cutoffSeq n z * (U z * lap ψ z) := by
    intro n
    have hχ := contDiff_cutoffSeq n
    have hχs := hasCompactSupport_cutoffSeq n
    have hIBP : ∫ z, cutoffSeq n z * lap U z = ∫ z, lap (cutoffSeq n) z * U z :=
      integral_mul_lap hχ hχs hUC
    have hlapU : ∀ z, lap U z = ‖deriv h z - h z * dz (cplx ψ) z‖ ^ 2 * Real.exp (-ψ z)
        - U z * lap ψ z := fun z ↦ lap_normSq_mul_exp hh hψ.contDiffAt
    have hlapUc : Continuous (lap U) :=
      continuousOn_univ.1 (continuousOn_lap isOpen_univ hUC.contDiffOn)
    have hlapχc : Continuous (lap (cutoffSeq n)) :=
      continuousOn_univ.1 (continuousOn_lap isOpen_univ hχ.contDiffOn)
    have hi1 : Integrable (fun z ↦ cutoffSeq n z * lap U z) :=
      (hχ.continuous.mul hlapUc).integrable_of_hasCompactSupport hχs.mul_right
    have hi2 : Integrable (fun z ↦ cutoffSeq n z * (U z * lap ψ z)) := by
      refine hVi.norm.mono' (hχ.continuous.mul (hUc.mul hlapc)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      have := cutoffSeq_mem_Icc n z
      rw [norm_mul, Real.norm_of_nonneg this.1]
      exact mul_le_of_le_one_left (norm_nonneg (U z * lap ψ z)) this.2
    have hi3 : Integrable (fun z ↦ lap (cutoffSeq n) z * U z) := by
      refine (hUi.const_mul (((n : ℝ) + 1)⁻¹ ^ 2 * K)).mono'
        (hlapχc.mul hUc).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (hU0 z), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_lap_cutoffSeq_le hK n z) (hU0 z)
    have h1 : -∫ z, cutoffSeq n z * (U z * lap ψ z) ≤ ∫ z, cutoffSeq n z * lap U z := by
      rw [← integral_neg]
      refine integral_mono hi2.neg hi1 fun z ↦ ?_
      have hc := (cutoffSeq_mem_Icc n z).1
      have hpos : 0 ≤ ‖deriv h z - h z * dz (cplx ψ) z‖ ^ 2 * Real.exp (-ψ z) := by positivity
      simp only [hlapU z]
      nlinarith [mul_nonneg hc hpos]
    have h2 : ∫ z, lap (cutoffSeq n) z * U z ≤ ((n : ℝ) + 1)⁻¹ ^ 2 * K * ∫ z, U z := by
      rw [← integral_const_mul]
      refine integral_mono hi3 (hUi.const_mul _) fun z ↦ ?_
      have := abs_lap_cutoffSeq_le hK n z
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans this) (hU0 z)
    linarith
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ z, cutoffSeq n z * (U z * lap ψ z)) atTop
      (𝓝 (∫ z, U z * lap ψ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖U z * lap ψ z‖)
      (fun n ↦ ((contDiff_cutoffSeq n).continuous.mul (hUc.mul hlapc)).aestronglyMeasurable)
      hVi.norm (fun n ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · have := cutoffSeq_mem_Icc n z
      rw [norm_mul, Real.norm_of_nonneg this.1]
      exact mul_le_of_le_one_left (norm_nonneg (U z * lap ψ z)) this.2
    · simpa using (tendsto_cutoffSeq z).mul_const (U z * lap ψ z)
  have hlim2 : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹ ^ 2 * K * ∫ z, U z)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
    simpa using ((h0.pow 2).mul_const K).mul_const (∫ z, U z) |>.neg
  exact le_of_tendsto_of_tendsto' hlim2 hlim1 key

end BOC
