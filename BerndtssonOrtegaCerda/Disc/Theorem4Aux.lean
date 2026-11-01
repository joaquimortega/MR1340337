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

/-! ### Geometric helpers -/

/-- If `|φ_z(ζ)|² ≤ τ` then `1 - |ζ|² ≥ (1 - |z|²)(1 - τ)/4`. -/
theorem t4_one_sub_normSq_ge {z ζ : ℂ} (hz : z ∈ 𝔻) (hζ : ζ ∈ 𝔻) {τ : ℝ}
    (h : ‖mobius z ζ‖ ^ 2 ≤ τ) : (1 - ‖z‖ ^ 2) * (1 - τ) / 4 ≤ 1 - ‖ζ‖ ^ 2 := by
  have hw : mobius z ζ ∈ 𝔻 := mobius_mem_disc hz hζ
  have key := one_sub_normSq_mobius hz hw
  rw [mobius_mobius hz hζ] at key
  set w := mobius z ζ
  have hD := norm_one_sub_conj_mul_pos hz hw
  have hDle := norm_one_sub_conj_mul_le z w
  have hz1 := norm_lt_one_of_mem_disc hz
  have hw1 := norm_lt_one_of_mem_disc hw
  have hzw : ‖z‖ * ‖w‖ ≤ 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  have hD2 : ‖1 - conj z * w‖ ^ 2 ≤ 4 := by nlinarith
  have hA : 0 ≤ 1 - ‖z‖ ^ 2 := (one_sub_normSq_pos hz).le
  have hB : (1 - τ) * ‖1 - conj z * w‖ ^ 2 ≤ (1 - ‖w‖ ^ 2) * 4 := by
    rcases le_or_gt 0 (1 - τ) with h0 | h0
    · calc (1 - τ) * ‖1 - conj z * w‖ ^ 2 ≤ (1 - τ) * 4 := mul_le_mul_of_nonneg_left hD2 h0
        _ ≤ (1 - ‖w‖ ^ 2) * 4 := by nlinarith
    · have h3 : (1 - τ) * ‖1 - conj z * w‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h0.le (sq_nonneg _)
      have h4 : 0 ≤ (1 - ‖w‖ ^ 2) * 4 := by
        have := pow_lt_one₀ (norm_nonneg w) hw1 two_ne_zero
        linarith
      linarith
  rw [key, div_le_div_iff₀ (by norm_num) (by positivity)]
  calc (1 - ‖z‖ ^ 2) * (1 - τ) * ‖1 - conj z * w‖ ^ 2
      = (1 - ‖z‖ ^ 2) * ((1 - τ) * ‖1 - conj z * w‖ ^ 2) := by ring
    _ ≤ (1 - ‖z‖ ^ 2) * ((1 - ‖w‖ ^ 2) * 4) := mul_le_mul_of_nonneg_left hB hA
    _ = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) * 4 := by ring

/-- Uniform support bound: for `|z| < R`, the pseudo-hyperbolic disc of radius `√τ` about `z` lies
in a fixed Euclidean disc of radius `ρ₁ < 1`. -/
theorem t4_setup {τ R : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < 1) (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ ρ₁ : ℝ, R < ρ₁ ∧ ρ₁ < 1 ∧ ∀ z ζ : ℂ, ‖z‖ < R → ζ ∈ 𝔻 → ‖mobius z ζ‖ ^ 2 ≤ τ →
      ‖ζ‖ ≤ ρ₁ := by
  refine ⟨1 - (1 - R ^ 2) * (1 - τ) / 8, ?_, ?_, fun z ζ hz hζ h ↦ ?_⟩
  · have e : (1 - R ^ 2) * (1 - τ) = (1 - R) * ((1 + R) * (1 - τ)) := by ring
    have h1 : (1 + R) * (1 - τ) < 8 := by nlinarith
    have h2 : (1 - R) * ((1 + R) * (1 - τ)) < (1 - R) * 8 :=
      mul_lt_mul_of_pos_left h1 (by linarith)
    linarith
  · have : 0 < (1 - R ^ 2) * (1 - τ) := mul_pos (by nlinarith) (by linarith)
    linarith
  · have hz𝔻 : z ∈ 𝔻 := mem_disc_iff_norm_lt_one.2 (hz.trans hR1)
    have h1 := t4_one_sub_normSq_ge hz𝔻 hζ h
    have h2 : (1 - R ^ 2) * (1 - τ) ≤ (1 - ‖z‖ ^ 2) * (1 - τ) :=
      mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z]) (by linarith)
    nlinarith [sq_nonneg (1 - ‖ζ‖)]

theorem t4_contDiffAt_mobius_joint {p : ℂ × ℂ} (hp : 1 - conj p.1 * p.2 ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (fun q : ℂ × ℂ ↦ mobius q.1 q.2) p := by
  have hc0 : ContDiff ℝ n (fun x : ℂ ↦ conj x) := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff
  have hc : ContDiff ℝ n (fun q : ℂ × ℂ ↦ conj q.1) := hc0.comp contDiff_fst
  have hden : ContDiffAt ℝ n (fun q : ℂ × ℂ ↦ 1 - conj q.1 * q.2) p :=
    contDiffAt_const.sub (hc.contDiffAt.mul contDiffAt_snd)
  unfold mobius
  simp_rw [div_eq_mul_inv]
  exact (contDiffAt_fst.sub contDiffAt_snd).mul (hden.inv hp)

theorem t4_continuousOn_invDensity : ContinuousOn invDensity 𝔻 := by
  intro z hz
  have h := one_sub_normSq_pos hz
  unfold invDensity
  exact (continuousAt_const.mul ((continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).pow
    2)).inv₀ (mul_pos Real.pi_pos (pow_pos h 2)).ne' |>.continuousWithinAt

theorem t4_invDensity_pos {ζ : ℂ} (hζ : ζ ∈ 𝔻) : 0 < invDensity ζ := by
  have := one_sub_normSq_pos hζ
  unfold invDensity; positivity

theorem t4_lap_eq {f : ℂ → ℝ} {ζ : ℂ} (hζ : ζ ∈ 𝔻) :
    lap f ζ = Real.pi * (invLap f ζ * invDensity ζ) := by
  have := one_sub_normSq_pos hζ
  unfold invLap invDensity
  field_simp

/-- Cut-off principle: a function `C^n` on an open set, multiplied by a `C^n` function with
topological support in that set, is `C^n` everywhere. -/
theorem t4_contDiff_mul_of_tsupport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} (hΩ : IsOpen Ω) {χ U : X → ℝ} {n : WithTop ℕ∞} (hχ : ContDiff ℝ n χ)
    (hU : ContDiffOn ℝ n U Ω) (hs : tsupport χ ⊆ Ω) : ContDiff ℝ n (fun x ↦ χ x * U x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hχ.contDiffAt.mul (hU.contDiffAt (hΩ.mem_nhds hx))
  · have hx' : x ∉ tsupport χ := fun h ↦ hx (hs h)
    rw [notMem_tsupport_iff_eventuallyEq] at hx'
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hx'] with y hy
    simp [hy]

/-! ### Cut-off functions in the disc -/

/-- A smooth cut-off equal to `1` on `closedBall 0 a` and supported in `closedBall 0 b`. -/
def t4_bump {a b : ℝ} (ha : 0 < a) (hab : a < b) : ContDiffBump (0 : ℂ) := ⟨a, b, ha, hab⟩

theorem t4_bump_eq_one {a b : ℝ} (ha : 0 < a) (hab : a < b) {x : ℂ} (hx : ‖x‖ ≤ a) :
    t4_bump ha hab x = 1 :=
  (t4_bump ha hab).one_of_mem_closedBall (show x ∈ closedBall (0 : ℂ) a by simpa using hx)

theorem t4_bump_eventually_one {a b : ℝ} (ha : 0 < a) (hab : a < b) {x : ℂ} (hx : ‖x‖ < a) :
    ∀ᶠ y in 𝓝 x, t4_bump ha hab y = 1 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
  exact t4_bump_eq_one ha hab (mem_ball_zero_iff.1 hy).le

theorem t4_bump_eq_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) {x : ℂ} (hx : b ≤ ‖x‖) :
    t4_bump ha hab x = 0 := by
  have : x ∉ Function.support (t4_bump ha hab) := by
    rw [(t4_bump ha hab).support_eq]
    simp only [mem_ball, dist_zero_right, not_lt]
    exact hx
  exact Function.notMem_support.1 this

theorem t4_tsupport_bump {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    tsupport (t4_bump ha hab) ⊆ 𝔻 := by
  rw [(t4_bump ha hab).tsupport_eq]
  exact closedBall_subset_ball hb

end BOC
