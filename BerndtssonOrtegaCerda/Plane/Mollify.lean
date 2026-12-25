/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Plane.MollifyAux
import BerndtssonOrtegaCerda.Plane.Averaged

/-!
# M24 — mollification of a subharmonic weight with bounded Laplacian

For a weight `φ` with `Δφ = Λ ∈ L^∞` in the sense of distributions (`BddLapWeight φ Λ`), the
mollification `φ_s = φ ∗ k_s` is a smooth weight with `Δφ_s = Λ ∗ k_s`, and `|φ_s - φ| ≤ M s²`.

See `blueprint/M24_GeneralWeights.md`, §2.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BOC

/-- The mollification `f ∗ k_s`, where `k_s` is the smooth radial kernel of radius `s`. -/
def moll (f : ℂ → ℝ) (s : ℝ) (z : ℂ) : ℝ :=
  ∫ w, f w * kernel ((s / 2) ^ 2) (s ^ 2) (z - w)

theorem moll_params {s : ℝ} (hs : 0 < s) : 0 < (s / 2) ^ 2 ∧ (s / 2) ^ 2 < s ^ 2 :=
  ⟨by positivity, by nlinarith⟩

theorem kernel_sub_comm (a b : ℝ) (z w : ℂ) : kernel a b (z - w) = kernel a b (w - z) := by
  simp [kernel, norm_sub_rev]

theorem integral_kernel_sub {a b : ℝ} (ha : 0 < a) (hab : a < b) (z : ℂ) :
    ∫ w, kernel a b (z - w) = 1 := by
  rw [integral_sub_left_eq_self (fun w ↦ kernel a b w) volume z, integral_kernel ha hab]

theorem integrable_mul_of_compactSupport {f g : ℂ → ℝ} (hf : LocallyIntegrable f)
    (hg : Continuous g) (hc : HasCompactSupport g) : Integrable (fun w ↦ f w * g w) := by
  simpa [smul_eq_mul, mul_comm] using hf.integrable_smul_left_of_hasCompactSupport hg hc

theorem continuous_kernel_sub (a b : ℝ) (z : ℂ) : Continuous (fun w ↦ kernel a b (z - w)) :=
  (contDiff_kernel a b).continuous.comp (continuous_const.sub continuous_id)

theorem integrable_mul_kernel {f : ℂ → ℝ} (hf : LocallyIntegrable f) {a b : ℝ} (hab : a < b)
    (z : ℂ) : Integrable (fun w ↦ f w * kernel a b (z - w)) :=
  integrable_mul_of_compactSupport hf (continuous_kernel_sub a b z)
    (hasCompactSupport_sub_left (hasCompactSupport_kernel hab) z)

theorem contDiff_moll {f : ℂ → ℝ} (hf : LocallyIntegrable f) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ (⊤ : ℕ∞) (moll f s) := by
  have heq : moll f s = MeasureTheory.convolution f (kernel ((s / 2) ^ 2) (s ^ 2))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    ext x; simp [moll, MeasureTheory.convolution]
  rw [heq]
  exact (hasCompactSupport_kernel (moll_params hs).2).contDiff_convolution_right (n := (⊤ : ℕ∞))
    (ContinuousLinearMap.lsmul ℝ ℝ) hf (contDiff_kernel _ _)

/-- If `c ≤ f` almost everywhere on `Δ(z,s)`, then `c ≤ f ∗ k_s (z)`. -/
theorem le_moll {f : ℂ → ℝ} (hf : LocallyIntegrable f) {s c : ℝ} (hs : 0 < s) {z : ℂ}
    (h : ∀ᵐ w, w ∈ ball z s → c ≤ f w) : c ≤ moll f s z := by
  obtain ⟨ha, hab⟩ := moll_params hs
  rw [← mul_one c, ← integral_kernel_sub ha hab z, ← integral_const_mul]
  refine integral_mono_ae
    (integrable_mul_kernel (continuous_const (y := c)).locallyIntegrable hab z)
    (integrable_mul_kernel hf hab z) ?_
  filter_upwards [h] with w hw
  by_cases hwz : w ∈ ball z s
  · exact mul_le_mul_of_nonneg_right (hw hwz) (kernel_nonneg ha hab _)
  · have : s ^ 2 ≤ ‖z - w‖ ^ 2 := by
      rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at hwz
      gcongr
    simp [kernel_eq_zero hab this]

/-- If `f ≤ c` almost everywhere on `Δ(z,s)`, then `f ∗ k_s (z) ≤ c`. -/
theorem moll_le {f : ℂ → ℝ} (hf : LocallyIntegrable f) {s c : ℝ} (hs : 0 < s) {z : ℂ}
    (h : ∀ᵐ w, w ∈ ball z s → f w ≤ c) : moll f s z ≤ c := by
  have h1 : -c ≤ moll (fun w ↦ -f w) s z :=
    le_moll hf.neg hs (h.mono fun w hw hwz ↦ neg_le_neg (hw hwz))
  have h2 : moll (fun w ↦ -f w) s z = -moll f s z := by
    simp [moll, neg_mul, integral_neg]
  linarith

/-! ### The test function with `Δχ = k_s - k_t` -/

/-- A test function `χ ≥ 0`, zero off `Δ(0,R)`, whose Laplacian is the difference of two radial
kernels of radius at most `R`, the second one (`p₁`) being the more concentrated; `∫ χ ≤ R²`. -/
theorem exists_profile_test_function {p₁ p₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp₁ : IsProfile p₁ (R ^ 2)) (hp₂ : IsProfile p₂ (R ^ 2))
    (hm : ∀ t, 0 ≤ t → massFn p₂ t ≤ massFn p₁ t) (h1 : ∫ u : ℂ, p₂ (‖u‖ ^ 2) / Real.pi = 1) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ u, 0 ≤ χ u) ∧
      (∀ u, R ≤ ‖u‖ → χ u = 0) ∧
      (∀ u, lap χ u = p₂ (‖u‖ ^ 2) / Real.pi - p₁ (‖u‖ ^ 2) / Real.pi) ∧ ∫ u, χ u ≤ R ^ 2 := by
  obtain ⟨hχ, hχc, hχl⟩ := chi_compactSupport_lap hR hp₁ hp₂
  set χ : ℂ → ℝ := fun u ↦ (sFn p₁ (R ^ 2) (‖u‖ ^ 2) - sFn p₂ (R ^ 2) (‖u‖ ^ 2)) / Real.pi
    with hχdef
  refine ⟨χ, hχ, hχc, fun u ↦ ?_, fun u hu ↦ ?_, hχl, ?_⟩
  · rw [hχdef]
    dsimp only
    rw [sFn_sub_sFn_eq_integral hR hp₁ hp₂]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦ ?_)
    exact div_nonneg (sub_nonneg.2 (hm _ (sq_nonneg τ))) ((norm_nonneg _).trans hτ.1.le)
  · have hu2 : R ^ 2 ≤ ‖u‖ ^ 2 := by gcongr
    rw [hχdef]
    dsimp only
    rw [hp₁.sFn_of_ge hu2, hp₂.sFn_of_ge hu2, sub_self, zero_div]
  · have hsq : ContDiff ℝ 2 (fun w : ℂ ↦ (1 : ℝ) * ‖w‖ ^ 2) :=
      contDiff_const.mul (contDiff_norm_sq ℝ)
    have h2 := integral_mul_lap (hχ.of_le (by simp)) hχc hsq
    rw [integral_congr_ae (ae_of_all _ fun z ↦ by rw [lap_const_mul_normSq, mul_one])] at h2
    simp only [hχl, one_mul] at h2
    rw [h2]
    have hcs : ∀ {p : ℝ → ℝ}, IsProfile p (R ^ 2) →
        Continuous (fun u : ℂ ↦ p (‖u‖ ^ 2) / Real.pi) ∧
          HasCompactSupport (fun u : ℂ ↦ p (‖u‖ ^ 2) / Real.pi) := fun hp ↦
      ⟨(hp.continuous.comp (continuous_norm.pow 2)).div_const _,
        HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun u hu ↦ by
          rw [mem_closedBall_zero_iff, not_le] at hu
          rw [hp.vanish _ (by gcongr), zero_div]⟩
    have hK : ∀ {p : ℝ → ℝ}, IsProfile p (R ^ 2) →
        Integrable (fun u : ℂ ↦ p (‖u‖ ^ 2) / Real.pi * ‖u‖ ^ 2) := fun hp ↦
      ((hcs hp).1.mul (continuous_norm.pow 2)).integrable_of_hasCompactSupport (hcs hp).2.mul_right
    calc ∫ u : ℂ, (p₂ (‖u‖ ^ 2) / Real.pi - p₁ (‖u‖ ^ 2) / Real.pi) * ‖u‖ ^ 2
        ≤ ∫ u : ℂ, p₂ (‖u‖ ^ 2) / Real.pi * R ^ 2 := by
          refine integral_mono (by simp only [sub_mul]; exact (hK hp₂).sub (hK hp₁))
            (((hcs hp₂).1.integrable_of_hasCompactSupport (hcs hp₂).2).mul_const _) fun u ↦ ?_
          have h0 : 0 ≤ p₂ (‖u‖ ^ 2) / Real.pi := div_nonneg (hp₂.nonneg _) Real.pi_pos.le
          have h0' : 0 ≤ p₁ (‖u‖ ^ 2) / Real.pi := div_nonneg (hp₁.nonneg _) Real.pi_pos.le
          have hle : p₂ (‖u‖ ^ 2) / Real.pi * ‖u‖ ^ 2 ≤ p₂ (‖u‖ ^ 2) / Real.pi * R ^ 2 := by
            rcases le_total (‖u‖ ^ 2) (R ^ 2) with h | h
            · exact mul_le_mul_of_nonneg_left h h0
            · simp [hp₂.vanish _ h]
          dsimp only
          nlinarith [mul_nonneg h0' (sq_nonneg ‖u‖)]
      _ = R ^ 2 := by rw [integral_mul_const, h1, one_mul]

/-- The case of the kernels of the plane: a test function `χ ≥ 0`, zero off `Δ(0,s)`, whose
Laplacian is the difference of a kernel of radius `s` and of a more concentrated one. -/
theorem exists_test_function {a s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hta : t ^ 2 ≤ a)
    (hab : a < s ^ 2) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ u, 0 ≤ χ u) ∧
      (∀ u, s ≤ ‖u‖ → χ u = 0) ∧
      (∀ u, lap χ u = kernel a (s ^ 2) u - kernel ((t / 2) ^ 2) (t ^ 2) u) ∧
      ∫ u, χ u ≤ s ^ 2 := by
  obtain ⟨ha', hab'⟩ := moll_params ht
  have ha : 0 < a := (ha'.trans hab').trans_le hta
  exact exists_profile_test_function hs
    (isProfile_of_le (isProfile_planeProfile ha' hab') (hta.trans hab.le))
    (isProfile_planeProfile ha hab) (fun _ h ↦ massFn_planeProfile_le ha' hab' hta hab h)
    (integral_kernel ha hab)

/-! ### L1, L2: comparison of the mollifications, continuity of the weight -/

/-- `|φ_s - φ_t| ≤ M s²` for `t ≤ s/2`. -/
theorem abs_moll_sub_moll_le {φ Λ : ℂ → ℝ} (h : HasWeakLap φ Λ) {M : ℝ}
    (hM : ∀ᵐ z, |Λ z| ≤ M) {s t : ℝ} (ht : 0 < t) (hts : t ≤ s / 2) (z : ℂ) :
    |moll φ s z - moll φ t z| ≤ M * s ^ 2 := by
  have hs : 0 < s := by linarith
  obtain ⟨χ, hχ, hχc, hχ0, -, hχl, hχi⟩ := exists_test_function hs ht (by gcongr) (moll_params hs).2
  obtain ⟨w₀, hw₀⟩ := hM.exists
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hw₀
  have key : moll φ s z - moll φ t z = ∫ w, Λ w * χ (w - z) := by
    rw [← h.2.2 (fun w ↦ χ (w - z)) (hχ.comp (contDiff_id.sub contDiff_const))
      (hχc.comp_homeomorph (Homeomorph.subRight z))]
    unfold moll
    rw [← integral_sub (integrable_mul_kernel h.1 (moll_params hs).2 z)
      (integrable_mul_kernel h.1 (moll_params ht).2 z)]
    congr 1; ext w
    rw [lap_comp_sub, hχl, kernel_sub_comm _ _ z w, kernel_sub_comm _ _ z w]
    ring
  have hχz : Integrable (fun w ↦ χ (w - z)) :=
    (hχ.continuous.integrable_of_hasCompactSupport hχc).comp_sub_right z
  rw [key, ← Real.norm_eq_abs]
  calc ‖∫ w, Λ w * χ (w - z)‖ ≤ ∫ w, M * χ (w - z) := by
        refine norm_integral_le_of_norm_le (hχz.const_mul M) (hM.mono fun w hw ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hχ0 _)]
        exact mul_le_mul_of_nonneg_right hw (hχ0 _)
    _ = M * ∫ w, χ w := by
        rw [integral_const_mul, integral_sub_right_eq_self χ z]
    _ ≤ M * s ^ 2 := mul_le_mul_of_nonneg_left hχi hM0

/-- `φ_{ε_n} → φ` almost everywhere, for a locally integrable `φ`. -/
theorem ae_tendsto_moll {φ : ℂ → ℝ} (hφ : LocallyIntegrable φ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    ∀ᵐ z, Tendsto (fun n ↦ moll φ (ε n) z) atTop (𝓝 (φ z)) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℂ)).ae_tendsto_average_norm_sub hφ]
    with z hz
  have hε' : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hε⟩
  have h1 := (hz.comp (Besicovitch.tendsto_filterAt volume z)).comp hε'
  have h2 := tendsto_integral_smul_of_tendsto_average_norm_sub (μ := volume) (f := φ) (c := φ z)
    (a := fun n ↦ closedBall z (ε n))
    (g := fun n w ↦ kernel ((ε n / 2) ^ 2) (ε n ^ 2) (z - w)) (l := atTop) 4 h1
    (Eventually.of_forall fun n ↦ hφ.integrableOn_isCompact (isCompact_closedBall _ _))
    (tendsto_const_nhds.congr fun n ↦
      (integral_kernel_sub (moll_params (hε n)).1 (moll_params (hε n)).2 z).symm)
    (Eventually.of_forall fun n w hw ↦ ?_) (Eventually.of_forall fun n w ↦ ?_)
  · simpa only [moll, smul_eq_mul, mul_comm] using h2
  · by_contra hwz
    rw [mem_closedBall, not_le, dist_comm, dist_eq_norm] at hwz
    exact hw (kernel_eq_zero (moll_params (hε n)).2 (by have := hε n; gcongr))
  · have hεn := hε n
    rw [abs_of_nonneg (kernel_nonneg (moll_params hεn).1 (moll_params hεn).2 _), measureReal_def,
      Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_complex z hεn.le,
      ENNReal.toReal_ofReal (by positivity)]
    refine (kernel_le (moll_params hεn).1 (moll_params hεn).2 _).trans (le_of_eq ?_)
    field_simp
    norm_num

/-- A weight with bounded Laplacian is continuous, and `|φ_s - φ| ≤ M s²`. -/
theorem continuous_and_abs_moll_sub_le {φ Λ : ℂ → ℝ} (hφ : IsSubharmonic φ)
    (h : HasWeakLap φ Λ) {M : ℝ} (hM : ∀ᵐ z, |Λ z| ≤ M) :
    Continuous φ ∧ ∀ s : ℝ, 0 < s → ∀ z, |moll φ s z - φ z| ≤ M * s ^ 2 := by
  set ε : ℕ → ℝ := fun n ↦ (1 / 2) ^ n with hεdef
  have hε : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨w₀, hw₀⟩ := hM.exists
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hw₀
  have hb : Tendsto (fun n ↦ M * ε n ^ 2) atTop (𝓝 0) := by
    simpa using (hlim.pow 2).const_mul M
  have hdist : ∀ z n m, n ≤ m → dist (moll φ (ε n) z) (moll φ (ε m) z) ≤ M * ε n ^ 2 := by
    intro z n m hnm
    rcases hnm.eq_or_lt with rfl | hlt
    · rw [dist_self]; positivity
    · rw [Real.dist_eq]
      refine abs_moll_sub_moll_le h hM (hε m) ?_ z
      calc ε m ≤ ε (n + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
        _ = ε n / 2 := by simp only [hεdef, pow_succ]; ring
  choose g hg using fun z ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ (hdist z) hb)
  have hgn : ∀ z n, dist (moll φ (ε n) z) (g z) ≤ M * ε n ^ 2 := fun z n ↦
    le_of_tendsto (tendsto_const_nhds.dist (hg z)) ((eventually_ge_atTop n).mono (hdist z n))
  have hgc : Continuous g := by
    have hu : TendstoUniformly (fun n z ↦ moll φ (ε n) z) g atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro η hη
      filter_upwards [hb.eventually (gt_mem_nhds hη)] with n hn z
      rw [dist_comm]
      exact (hgn z n).trans_lt hn
    exact hu.continuous (Frequently.of_forall fun n ↦
      (contDiff_moll hφ.locallyIntegrable (hε n)).continuous)
  have hae : ∀ᵐ z, φ z = g z := (ae_tendsto_moll hφ.locallyIntegrable hε hlim).mono
    fun z hz ↦ tendsto_nhds_unique hz (hg z)
  have heq : φ = g := by
    funext z
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_)
      (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_)
    · obtain ⟨r, hr, hrc⟩ := Metric.isOpen_iff.1 (isOpen_Iio.preimage hgc) z hc
      have hvol : 0 < Real.pi * r ^ 2 := by positivity
      refine (hφ.le_mean z r hr).trans ?_
      rw [setIntegral_congr_ae measurableSet_ball (hae.mono fun w hw _ ↦ hw)]
      have hle : ∫ w in ball z r, g w ≤ ∫ _ in ball z r, c :=
        setIntegral_mono_on (integrableOn_ball_of_continuous hgc z r) integrableOn_const
          measurableSet_ball fun w hw ↦ (hrc hw).le
      rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_complex z hr.le,
        ENNReal.toReal_ofReal hvol.le] at hle
      rwa [inv_mul_le_iff₀ hvol]
    · by_contra hgz
      rw [not_le] at hgz
      have hU : IsOpen (φ ⁻¹' Iio c ∩ g ⁻¹' Ioi c) :=
        (hφ.upperSemicontinuous.isOpen_preimage c).inter (isOpen_Ioi.preimage hgc)
      have hpos := hU.measure_pos volume ⟨z, hc, hgz⟩
      refine hpos.ne' (measure_mono_null (fun w hw ↦ ?_) hae)
      exact ((show φ w < c from hw.1).trans hw.2).ne
  refine ⟨heq ▸ hgc, fun s hs z ↦ ?_⟩
  have hev : ∀ᶠ n in atTop, |moll φ s z - moll φ (ε n) z| ≤ M * s ^ 2 := by
    filter_upwards [hlim.eventually (ge_mem_nhds (half_pos hs))] with n hn
    exact abs_moll_sub_moll_le h hM (hε n) hn z
  rw [congrFun heq z]
  exact le_of_tendsto (tendsto_const_nhds.sub (hg z)).abs hev

/-! ### L3: the Laplacian of the mollification -/

/-- The Laplacian of the mollification falls on the kernel (adapted from MR1655834,
`BD.lap_conv_kernel`). -/
theorem lap_moll_eq_integral {φ : ℂ → ℝ} (hφ : LocallyIntegrable φ) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    lap (moll φ s) z = ∫ w, φ w * lap (kernel ((s / 2) ^ 2) (s ^ 2)) (z - w) := by
  set G : ℂ → ℝ := kernel ((s / 2) ^ 2) (s ^ 2)
  have hc : HasCompactSupport G := hasCompactSupport_kernel (moll_params hs).2
  have hG2 : ContDiff ℝ 2 G := (contDiff_kernel _ _).of_le (by simp)
  set ψ : ℂ → ℝ := fun x ↦ ∫ w, φ w * G (x - w)
  have hψm : moll φ s = ψ := rfl
  have hψ_cd : ContDiff ℝ 2 ψ := hψm ▸ (contDiff_moll hφ hs).of_le (by simp)
  have hG1 : ∀ v : ℂ, ContDiff ℝ 1 (fun u ↦ fderiv ℝ G u v) := fun v ↦
    (hG2.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hGc1 : ∀ v : ℂ, HasCompactSupport (fun u ↦ fderiv ℝ G u v) := fun v ↦
    hc.fderiv_apply (𝕜 := ℝ) v
  have hfd_ψ : ∀ v : ℂ, (fun x ↦ fderiv ℝ ψ x v) = fun x ↦ ∫ w, φ w * fderiv ℝ G (x - w) v :=
    fun v ↦ funext fun x ↦ fderiv_conv_apply hφ (hG2.of_le (by norm_num)) hc x v
  have hψ_da := differentiableAt_fderiv_of_contDiffAt (hψ_cd.contDiffAt (x := z))
  have hG_da : ∀ w, DifferentiableAt ℝ (fderiv ℝ G) (z - w) := fun w ↦
    differentiableAt_fderiv_of_contDiffAt hG2.contDiffAt
  rw [hψm, lap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← fderiv_fderiv_apply_const hψ_da 1 1, ← fderiv_fderiv_apply_const hψ_da I I,
    hfd_ψ 1, hfd_ψ I, fderiv_conv_apply hφ (hG1 1) (hGc1 1) z 1,
    fderiv_conv_apply hφ (hG1 I) (hGc1 I) z I]
  have hi : ∀ v : ℂ,
      Integrable (fun w ↦ φ w * fderiv ℝ (fun u ↦ fderiv ℝ G u v) (z - w) v) := fun v ↦
    integrable_mul_of_compactSupport hφ
      (((hG1 v).continuous_fderiv one_ne_zero).clm_apply continuous_const
        |>.comp (continuous_const.sub continuous_id))
      (hasCompactSupport_sub_left ((hGc1 v).fderiv_apply (𝕜 := ℝ) v) z)
  rw [← integral_add (hi 1) (hi I), ← integral_const_mul]
  congr 1; ext w
  rw [lap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ← fderiv_fderiv_apply_const (hG_da w) 1 1,
    ← fderiv_fderiv_apply_const (hG_da w) I I]
  ring

/-- `Δ(φ ∗ k_s) = Λ ∗ k_s`. -/
theorem lap_moll {φ Λ : ℂ → ℝ} (h : HasWeakLap φ Λ) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    lap (moll φ s) z = moll Λ s z := by
  set G : ℂ → ℝ := kernel ((s / 2) ^ 2) (s ^ 2) with hGdef
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_kernel _ _
  have hc : HasCompactSupport G := hasCompactSupport_kernel (moll_params hs).2
  have hrad : ∀ u, G (-u) = G u := fun u ↦ by simp [hGdef, kernel]
  have hlap_sub := h.2.2 (fun w ↦ G (w - z))
    (hG.comp (contDiff_id.sub contDiff_const)) (hc.comp_homeomorph (Homeomorph.subRight z))
  have heq1 : (fun w ↦ φ w * lap G (z - w)) = fun w ↦ φ w * lap (fun u ↦ G (u - z)) w := by
    ext w
    rw [lap_comp_sub, ← neg_sub z w, lap_even (hG.of_le (by simp)) hrad]
  have heq2 : (fun w ↦ Λ w * G (w - z)) = fun w ↦ Λ w * G (z - w) :=
    funext fun w ↦ by rw [← neg_sub, hrad]
  rw [lap_moll_eq_integral h.1 hs, heq1, hlap_sub, heq2]
  rfl

/-- The mollification of a weight with bounded Laplacian is a `C²` weight of the first version of
the theorems. -/
theorem goodWeight_moll {φ Λ : ℂ → ℝ} (h : HasWeakLap φ Λ) {M : ℝ}
    (hM : ∀ᵐ z, 0 ≤ Λ z ∧ Λ z ≤ M) {s : ℝ} (hs : 0 < s) : GoodWeight (moll φ s) := by
  refine ⟨(contDiff_moll h.1 hs).of_le (by simp), fun z ↦ ?_, M, fun z ↦ ?_⟩ <;>
    rw [lap_moll h hs]
  · exact le_moll h.2.1 hs (hM.mono fun w hw _ ↦ hw.1)
  · exact moll_le h.2.1 hs (hM.mono fun w hw _ ↦ hw.2)

end BOC
