import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Local
import BerndtssonOrtegaCerda.Plane.Averaged

/-!
# M19 (auxiliary) — tools for Theorem 4

See `blueprint/M19_Theorem4.md`.

* bounded perturbations of the weight in the disc;
* differentiation under the integral sign for jointly `C²` compactly supported kernels;
* the invariant convolution with a smooth radial kernel: regularity, commutation with `Δ̃`
  (via Green's identity), boundedness of `φ ∗ K − φ`, comparison with `ξ_r`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Bounded perturbations of the weight in the disc -/

theorem t4_bergmanNormSq_le {φ φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K)
    (f : ℂ → ℂ) : bergmanNormSq φ f ≤ ENNReal.ofReal (Real.exp K) * bergmanNormSq φ' f := by
  unfold bergmanNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
  have h1 := one_sub_normSq_pos hz
  have e : ∀ ψ : ℂ → ℝ, ‖f z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2) =
      (‖f z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * Real.exp (-ψ z) := fun ψ ↦ by ring
  rw [e φ, e φ']
  exact ofReal_mul_exp_le (by positivity) (hK z hz)

theorem t4_diskSeqNormSq_le {φ φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K)
    (Γ : Set ℂ) (c : ℂ → ℂ) :
    diskSeqNormSq φ Γ c ≤ ENNReal.ofReal (Real.exp K) * diskSeqNormSq φ' Γ c := by
  unfold diskSeqNormSq
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z ↦ ?_
  by_cases hz : (z : ℂ) ∈ 𝔻
  · have h1 := one_sub_normSq_pos hz
    have e : ∀ ψ : ℂ → ℝ, ‖c z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖(z : ℂ)‖ ^ 2) =
        (‖c z‖ ^ 2 * (1 - ‖(z : ℂ)‖ ^ 2)) * Real.exp (-ψ z) := fun ψ ↦ by ring
    rw [e φ, e φ']
    exact ofReal_mul_exp_le (by positivity) (hK z hz)
  · have h1 : 1 - ‖(z : ℂ)‖ ^ 2 ≤ 0 := by
      rw [mem_disc_iff_norm_lt_one, not_lt] at hz; nlinarith
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1)]
    exact zero_le

theorem t4_memBergman_of_abs_sub_le {φ φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K)
    {f : ℂ → ℂ} (hf : MemBergman φ' f) : MemBergman φ f :=
  ⟨hf.1, (t4_bergmanNormSq_le hK f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

/-! ### Differentiation under the integral sign for jointly smooth kernels -/

section Param

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The partial derivative of `G : ℂ → ℂ → E` in the first variable. -/
def t4_pd (G : ℂ → ℂ → E) (z ζ : ℂ) : ℂ →L[ℝ] E :=
  (fderiv ℝ (Function.uncurry G) (z, ζ)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)

omit [CompleteSpace E] in
theorem t4_hasFDerivAt_pd {G : ℂ → ℂ → E} (hG : Differentiable ℝ (Function.uncurry G))
    (z ζ : ℂ) : HasFDerivAt (fun z ↦ G z ζ) (t4_pd G z ζ) z :=
  ((hG (z, ζ)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z ζ) :)

omit [CompleteSpace E] in
theorem t4_contDiff_pd {G : ℂ → ℂ → E} {n : ℕ}
    (hG : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (Function.uncurry G)) :
    ContDiff ℝ n (Function.uncurry (t4_pd G)) := by
  have : ContDiff ℝ n (fun p : ℂ × ℂ ↦ fderiv ℝ (Function.uncurry G) p) :=
    hG.fderiv_right le_rfl
  exact this.clm_comp contDiff_const

omit [CompleteSpace E] in
theorem t4_hasCompactSupport_pd {G : ℂ → ℂ → E}
    (hG : HasCompactSupport (Function.uncurry G)) :
    HasCompactSupport (Function.uncurry (t4_pd G)) := by
  have h := (hG.fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : ℂ × ℂ →L[ℝ] E ↦ L.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) (by simp)
  exact h

omit [CompleteSpace E] in
theorem t4_integrable_smul {G : ℂ → E} (hG : Continuous G) {C : ℝ} (hC : ∀ ζ, ‖G ζ‖ ≤ C)
    {h : ℂ → ℝ} (hh : Integrable h) : Integrable (fun ζ ↦ h ζ • G ζ) :=
  (hh.norm.mul_const C).mono' (hh.aestronglyMeasurable.smul hG.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ζ ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC ζ) (norm_nonneg _))

omit [CompleteSpace E] in
theorem t4_continuous_integral {G : ℂ → ℂ → E} (hG : Continuous (Function.uncurry G))
    (hGc : HasCompactSupport (Function.uncurry G)) {h : ℂ → ℝ} (hh : Integrable h) :
    Continuous (fun z ↦ ∫ ζ, h ζ • G z ζ) := by
  obtain ⟨C, hC⟩ := hG.bounded_above_of_compact_support hGc
  refine continuous_of_dominated (bound := fun ζ ↦ ‖h ζ‖ * C) (fun z ↦ ?_) (fun z ↦ ?_)
    (hh.norm.mul_const C) (Filter.Eventually.of_forall fun ζ ↦ ?_)
  · exact hh.aestronglyMeasurable.smul (hG.uncurry_left z).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ζ ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC (z, ζ)) (norm_nonneg _)
  · exact continuous_const.smul (hG.uncurry_right ζ)

omit [CompleteSpace E] in
theorem t4_hasFDerivAt_integral {G : ℂ → ℂ → E} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hGc : HasCompactSupport (Function.uncurry G)) {h : ℂ → ℝ} (hh : Integrable h) (z₀ : ℂ) :
    HasFDerivAt (fun z ↦ ∫ ζ, h ζ • G z ζ) (∫ ζ, h ζ • t4_pd G z₀ ζ) z₀ := by
  have hpd : Continuous (Function.uncurry (t4_pd G)) :=
    (t4_contDiff_pd (G := G) (n := 0) (by simpa using hG)).continuous
  obtain ⟨C, hC⟩ := hpd.bounded_above_of_compact_support (t4_hasCompactSupport_pd hGc)
  have hGcont := hG.continuous
  obtain ⟨C₀, hC₀⟩ := hGcont.bounded_above_of_compact_support hGc
  have hdiff : Differentiable ℝ (Function.uncurry G) := hG.differentiable one_ne_zero
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume) (s := univ)
    (F := fun z ζ ↦ h ζ • G z ζ) (F' := fun z ζ ↦ h ζ • t4_pd G z ζ)
    (bound := fun ζ ↦ ‖h ζ‖ * C) Filter.univ_mem ?_ ?_ ?_ ?_ (hh.norm.mul_const C) ?_
  · exact Filter.Eventually.of_forall fun z ↦
      hh.aestronglyMeasurable.smul (hGcont.uncurry_left z).aestronglyMeasurable
  · exact t4_integrable_smul (hGcont.uncurry_left z₀) (fun ζ ↦ hC₀ (z₀, ζ)) hh
  · exact hh.aestronglyMeasurable.smul (hpd.uncurry_left z₀).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ζ z _ ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC (z, ζ)) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun ζ z _ ↦
      (t4_hasFDerivAt_pd hdiff z ζ).const_smul (h ζ)

end Param

/-- Parametric integrals of a jointly `C²`, compactly supported kernel are `C²`. -/
theorem t4_contDiff_integral {F : ℂ → ℂ → ℝ} (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hFc : HasCompactSupport (Function.uncurry F)) {h : ℂ → ℝ} (hh : Integrable h) :
    ContDiff ℝ 2 (fun z ↦ ∫ ζ, h ζ * F z ζ) := by
  have h1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by norm_num)
  have hF1 : ContDiff ℝ 1 (Function.uncurry (t4_pd F)) :=
    t4_contDiff_pd (n := 1) (by simpa [one_add_one_eq_two] using hF)
  have hF1c := t4_hasCompactSupport_pd hFc
  have hF2 : ContDiff ℝ 0 (Function.uncurry (t4_pd (t4_pd F))) :=
    t4_contDiff_pd (n := 0) (by simpa using hF1)
  have hF2c := t4_hasCompactSupport_pd hF1c
  change ContDiff ℝ 2 (fun z ↦ ∫ ζ, h ζ • F z ζ)
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun z ↦ ∫ ζ, h ζ • t4_pd F z ζ, ?_, fun z ↦ t4_hasFDerivAt_integral h1 hFc hh z⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun z ↦ ∫ ζ, h ζ • t4_pd (t4_pd F) z ζ, ?_,
    fun z ↦ t4_hasFDerivAt_integral hF1 hF1c hh z⟩
  rw [Nat.cast_zero, contDiff_zero]
  exact t4_continuous_integral (contDiff_zero.mp hF2) hF2c hh

/-- Laplacian of a parametric integral of a jointly `C²`, compactly supported kernel. -/
theorem t4_lap_integral {F : ℂ → ℂ → ℝ} (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hFc : HasCompactSupport (Function.uncurry F)) {h : ℂ → ℝ} (hh : Integrable h) (z : ℂ) :
    lap (fun z ↦ ∫ ζ, h ζ * F z ζ) z = ∫ ζ, h ζ * lap (fun z ↦ F z ζ) z := by
  have h1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by norm_num)
  have hF1 : ContDiff ℝ 1 (Function.uncurry (t4_pd F)) :=
    t4_contDiff_pd (n := 1) (by simpa [one_add_one_eq_two] using hF)
  have hF1c := t4_hasCompactSupport_pd hFc
  have hF2 : ContDiff ℝ 0 (Function.uncurry (t4_pd (t4_pd F))) :=
    t4_contDiff_pd (n := 0) (by simpa using hF1)
  have hF2c := t4_hasCompactSupport_pd hF1c
  have hF2cont : Continuous (Function.uncurry (t4_pd (t4_pd F))) := contDiff_zero.mp hF2
  obtain ⟨C, hC⟩ := hF2cont.bounded_above_of_compact_support hF2c
  have hdiff : Differentiable ℝ (Function.uncurry F) := h1.differentiable one_ne_zero
  have hdiff1 : Differentiable ℝ (Function.uncurry (t4_pd F)) := hF1.differentiable one_ne_zero
  have hD1 : fderiv ℝ (fun z ↦ ∫ ζ, h ζ • F z ζ) = fun z ↦ ∫ ζ, h ζ • t4_pd F z ζ :=
    funext fun z ↦ (t4_hasFDerivAt_integral h1 hFc hh z).fderiv
  have hD2 : fderiv ℝ (fderiv ℝ (fun z ↦ ∫ ζ, h ζ • F z ζ)) z =
      ∫ ζ, h ζ • t4_pd (t4_pd F) z ζ := by
    rw [hD1]; exact (t4_hasFDerivAt_integral hF1 hF1c hh z).fderiv
  have hs2 : ∀ ζ, fderiv ℝ (fderiv ℝ (fun z ↦ F z ζ)) z = t4_pd (t4_pd F) z ζ := by
    intro ζ
    have : fderiv ℝ (fun z ↦ F z ζ) = fun z ↦ t4_pd F z ζ :=
      funext fun z ↦ (t4_hasFDerivAt_pd hdiff z ζ).fderiv
    rw [this]; exact (t4_hasFDerivAt_pd hdiff1 z ζ).fderiv
  have hc2 : Continuous (fun ζ ↦ t4_pd (t4_pd F) z ζ) := hF2cont.uncurry_left z
  have happ : ∀ v : ℂ, (∫ ζ, h ζ • t4_pd (t4_pd F) z ζ) v v =
      ∫ ζ, h ζ * t4_pd (t4_pd F) z ζ v v := by
    intro v
    have i1 : Integrable (fun ζ ↦ h ζ • t4_pd (t4_pd F) z ζ) :=
      t4_integrable_smul hc2 (fun ζ ↦ hC (z, ζ)) hh
    have i2 : Integrable (fun ζ ↦ h ζ • t4_pd (t4_pd F) z ζ v) :=
      t4_integrable_smul (hc2.clm_apply continuous_const)
        (fun ζ ↦ (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hC (z, ζ)) (norm_nonneg v))) hh
    rw [ContinuousLinearMap.integral_apply i1]
    simp only [FunLike.coe_smul, Pi.smul_apply]
    rw [ContinuousLinearMap.integral_apply i2]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hint : ∀ v : ℂ, Integrable (fun ζ ↦ h ζ * t4_pd (t4_pd F) z ζ v v) := by
    intro v
    exact t4_integrable_smul ((hc2.clm_apply continuous_const).clm_apply continuous_const)
      (fun ζ ↦ (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hC (z, ζ))
          (norm_nonneg v))) (norm_nonneg v))) hh
  change lap (fun z ↦ ∫ ζ, h ζ • F z ζ) z = _
  rw [lap_eq_fderiv_fderiv, hD2, happ, happ, ← integral_add (hint 1) (hint I),
    ← integral_const_mul]
  congr 1; ext ζ
  rw [lap_eq_fderiv_fderiv, hs2]; ring

end BOC
