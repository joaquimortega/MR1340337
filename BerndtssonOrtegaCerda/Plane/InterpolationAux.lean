import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Geometry.Separated
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Potential.DensityTransfer

/-!
# M13 — auxiliary lemmas for Theorem 1(a)

See `blueprint/M13_InterpolationPlane.md`.

* Finite sums over separated sets, and `lap` of finite sums.
* The singular part `∑_{w ∈ Γ} wFun a b (z − w)` of the interpolation weight: smoothness off `Γ`,
  Laplacian, sign, and the two-sided bounds (ii) of the paper.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## Finite sums over separated sets -/

/-- A sum over a separated `Γ` whose nonzero terms all lie in `ball z R` is the finite sum over
`Γ ∩ ball z R`. -/
theorem IsSeparated.tsum_eq_sum_of_ne_zero {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {Γ : Set ℂ} (hΓ : IsSeparated Γ) (g : ℂ → E) {z : ℂ} {R : ℝ}
    (hg : ∀ w ∈ Γ, g w ≠ 0 → w ∈ ball z R) :
    ∑' w : Γ, g w = ∑ w ∈ (hΓ.finite_inter_ball z R).toFinset, g w := by
  rw [tsum_subtype Γ g, tsum_eq_sum (s := (hΓ.finite_inter_ball z R).toFinset)]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Set.Finite.mem_toFinset] at hw
    exact Set.indicator_of_mem hw.1 _
  · intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    by_cases hwΓ : w ∈ Γ
    · rw [Set.indicator_of_mem hwΓ]
      by_contra hne
      exact hw ⟨hwΓ, hg w hwΓ hne⟩
    · exact Set.indicator_of_notMem hwΓ _

/-- `|∑ f| ≤ card · C` when every term satisfies `|f i| ≤ C`. -/
theorem abs_finset_sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) {C : ℝ}
    (h : ∀ i ∈ s, |f i| ≤ C) : |∑ i ∈ s, f i| ≤ s.card * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i ↦ |f i|) C h
  simpa [nsmul_eq_mul] using this

/-- `lap` of a finite sum of `C²` functions. -/
theorem lap_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℝ) {z : ℂ}
    (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) z) :
    lap (fun x ↦ ∑ i ∈ s, F i x) z = ∑ i ∈ s, lap (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := lap_const_mul 0 (φ := fun _ : ℂ ↦ (0 : ℝ)) (z := z) contDiffAt_const
    simpa using h
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ∀ j ∈ s, ContDiffAt ℝ 2 (F j) z := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    rw [lap_add (hF i (Finset.mem_insert_self _ _)) (ContDiffAt.sum fun j hj ↦ hs j hj), ih hs]

/-- `‖a - b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
theorem norm_sub_sq_le (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_sub_le u v
  have h0 := norm_nonneg (u - v)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-! ## The singular part of the interpolation weight -/

section Weight

variable {a b : ℝ}

theorem support_wFun_sub_subset (ha : 0 < a) (hab : a < b) (w : ℂ) :
    Function.support (fun z ↦ wFun a b (z - w)) ⊆ Metric.ball w (Real.sqrt b) := by
  intro z hz
  rw [Metric.mem_ball]
  by_contra h
  apply hz
  apply wFun_eq_zero ha hab
  calc b = Real.sqrt b ^ 2 := (Real.sq_sqrt (by linarith)).symm
    _ ≤ ‖z - w‖ ^ 2 := by rw [← dist_eq_norm]; gcongr; exact not_lt.1 h

theorem contDiffAt_wFun_sub (ha : 0 < a) (hab : a < b) {z w : ℂ} (hzw : z ≠ w) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x ↦ wFun a b (x - w)) z := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (wFun a b) (z - w) :=
    (contDiffOn_wFun ha hab).contDiffAt
      (isOpen_compl_singleton.mem_nhds (by simpa [sub_eq_zero] using hzw))
  exact h1.comp z (contDiffAt_id.sub contDiffAt_const)

theorem IsSeparated.contDiffOn_tsum_wFun {Γ : Set ℂ} (hΓ : IsSeparated Γ) (ha : 0 < a)
    (hab : a < b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ ∑' w : Γ, wFun a b (z - w)) Γᶜ := by
  refine hΓ.contDiffOn_tsum_of_support_subset_ball hΓ.isClosed.isOpen_compl
    (fun w z ↦ wFun a b (z - w)) (fun w _ ↦ support_wFun_sub_subset ha hab w) ?_
  intro w hw z hz
  refine (contDiffAt_wFun_sub ha hab ?_).contDiffWithinAt
  rintro rfl
  exact hz hw

theorem IsSeparated.lap_tsum_wFun {Γ : Set ℂ} (hΓ : IsSeparated Γ) (ha : 0 < a) (hab : a < b)
    {z : ℂ} (hz : z ∉ Γ) :
    lap (fun x ↦ ∑' w : Γ, wFun a b (x - w)) z = -(Real.pi * kernelSum a b Γ z) := by
  rw [lap_congr (hΓ.eventually_tsum_eq_sum_of_support_subset_ball (fun w x ↦ wFun a b (x - w))
    (fun w _ ↦ support_wFun_sub_subset ha hab w) z)]
  have hne : ∀ w ∈ (hΓ.finite_inter_ball z (Real.sqrt b + 1)).toFinset, z ≠ w := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    rintro rfl
    exact hz hw.1
  rw [lap_finset_sum _ (fun w x ↦ wFun a b (x - w))
    fun w hw ↦ (contDiffAt_wFun_sub ha hab (hne w hw)).of_le (by simp)]
  rw [kernelSum, hΓ.tsum_eq_sum_of_support_subset_ball (fun w x ↦ kernel a b (x - w))
    (fun w _ ↦ support_kernel_sub_subset ha hab w) (mem_ball_self one_pos), Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [lap_comp_sub, lap_wFun ha hab (sub_ne_zero.2 (hne w hw))]
  ring

theorem tsum_wFun_sub_nonpos {Γ : Set ℂ} (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : z ∉ Γ) :
    ∑' w : Γ, wFun a b (z - w) ≤ 0 := by
  refine tsum_nonpos fun w ↦ wFun_nonpos ha hab ?_
  rw [sub_ne_zero]
  rintro rfl
  exact hz w.2

/-- Property 5 of the blueprint: away from `Γ` the singular part is bounded below. -/
theorem IsSeparated.exists_tsum_wFun_ge {Γ : Set ℂ} (hΓ : IsSeparated Γ) (ha : 0 < a)
    (hab : a < b) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ z, (∀ w ∈ Γ, η ≤ ‖z - w‖) → -C ≤ ∑' w : Γ, wFun a b (z - w) := by
  obtain ⟨CW, hCW⟩ := exists_wFun_ge ha hab hη
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le (Real.sqrt b)
  refine ⟨N * |CW|, fun z hz ↦ ?_⟩
  have hsupp : ∀ w ∈ Γ, wFun a b (z - w) ≠ 0 → w ∈ ball z (Real.sqrt b) := by
    intro w _ hw
    have := support_wFun_sub_subset ha hab w hw
    rwa [mem_ball, dist_comm] at this
  rw [hΓ.tsum_eq_sum_of_ne_zero (fun w ↦ wFun a b (z - w)) hsupp]
  have hb := abs_finset_sum_le_card_mul (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset
    (fun w ↦ wFun a b (z - w)) (C := |CW|) ?_
  · have hc : ((hΓ.finite_inter_ball z (Real.sqrt b)).toFinset.card : ℝ) ≤ N := by
      rw [← Set.ncard_eq_toFinset_card _ (hΓ.finite_inter_ball z (Real.sqrt b))]
      exact_mod_cast hN z
    have := mul_le_mul_of_nonneg_right hc (abs_nonneg CW)
    linarith [neg_abs_le (∑ w ∈ (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset,
      wFun a b (z - w))]
  · intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    have h1 := hCW (z - w) (hz w hw.1)
    have h2 := wFun_nonpos ha hab (z := z - w) (by
      intro h0; have := hz w hw.1; rw [h0, norm_zero] at this; linarith)
    rw [abs_of_nonpos h2]
    linarith [le_abs_self CW]

/-- Property 4 of the blueprint (the paper's (ii)): near `w₀ ∈ Γ` the singular part is
`log |z − w₀|²` up to a bounded error. -/
theorem IsSeparated.exists_abs_tsum_wFun_sub_log_le {Γ : Set ℂ} (hΓ : IsSeparated Γ)
    (ha : 0 < a) (hab : a < b) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) :
    ∃ C₁ : ℝ, ∀ w₀ ∈ Γ, ∀ z ∈ Metric.ball w₀ ε₀, z ≠ w₀ →
      |∑' w : Γ, wFun a b (z - w) - Real.log (‖z - w₀‖ ^ 2)| ≤ C₁ := by
  obtain ⟨CS, hCS⟩ := exists_abs_sFun_le ha hab (ε₀ ^ 2)
  obtain ⟨CW, hCW⟩ := exists_wFun_ge ha hab hε₀
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le (Real.sqrt b + ε₀)
  refine ⟨CS + N * |CW|, fun w₀ hw₀ z hz hzw ↦ ?_⟩
  have hsupp : ∀ w ∈ Γ, wFun a b (z - w) ≠ 0 → w ∈ ball z (Real.sqrt b + ε₀) := by
    intro w _ hw
    have := support_wFun_sub_subset ha hab w hw
    rw [mem_ball, dist_comm] at this
    rw [mem_ball]
    linarith
  set s := (hΓ.finite_inter_ball z (Real.sqrt b + ε₀)).toFinset with hs
  rw [hΓ.tsum_eq_sum_of_ne_zero (fun w ↦ wFun a b (z - w)) hsupp]
  have hzw₀ : dist z w₀ < ε₀ := hz
  have hw₀s : w₀ ∈ s := by
    rw [hs, Set.Finite.mem_toFinset]
    refine ⟨hw₀, ?_⟩
    rw [mem_ball, dist_comm]
    linarith [Real.sqrt_nonneg b]
  rw [← Finset.add_sum_erase s _ hw₀s]
  have hown : wFun a b (z - w₀) = Real.log (‖z - w₀‖ ^ 2) + sFun a b (‖z - w₀‖ ^ 2) := rfl
  have hS : |sFun a b (‖z - w₀‖ ^ 2)| ≤ CS := by
    apply hCS
    refine ⟨by positivity, ?_⟩
    rw [← dist_eq_norm]
    gcongr
  have hrest := abs_finset_sum_le_card_mul (s.erase w₀) (fun w ↦ wFun a b (z - w))
    (C := |CW|) ?_
  · have hc : ((s.erase w₀).card : ℝ) ≤ N := by
      have h1 : (s.erase w₀).card ≤ s.card := Finset.card_erase_le
      have h2 : s.card ≤ N := by
        rw [hs, ← Set.ncard_eq_toFinset_card _ (hΓ.finite_inter_ball z (Real.sqrt b + ε₀))]
        exact hN z
      exact_mod_cast h1.trans h2
    have := mul_le_mul_of_nonneg_right hc (abs_nonneg CW)
    rw [hown]
    have e : Real.log (‖z - w₀‖ ^ 2) + sFun a b (‖z - w₀‖ ^ 2) +
        ∑ w ∈ s.erase w₀, wFun a b (z - w) - Real.log (‖z - w₀‖ ^ 2) =
        sFun a b (‖z - w₀‖ ^ 2) + ∑ w ∈ s.erase w₀, wFun a b (z - w) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  · intro w hw
    rw [Finset.mem_erase] at hw
    obtain ⟨hww₀, hw⟩ := hw
    rw [hs, Set.Finite.mem_toFinset] at hw
    have hd := hsep w hw.1 w₀ hw₀ hww₀
    have hfar : ε₀ ≤ ‖z - w‖ := by
      rw [← dist_eq_norm]
      have := dist_triangle w z w₀
      rw [dist_comm w z] at this
      linarith
    have h1 := hCW (z - w) hfar
    have h2 := wFun_nonpos ha hab (z := z - w) (by
      intro h0; rw [h0, norm_zero] at hfar; linarith)
    rw [abs_of_nonpos h2]
    linarith [le_abs_self CW]

end Weight

end BOC
