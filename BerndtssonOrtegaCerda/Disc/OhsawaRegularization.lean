/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Plane.Mollify

/-!
# M26 — regularization of a weight with `Δ̃ψ ≥ δ` in the sense of distributions

The tools for Theorem E for general subharmonic weights (`HasInvLapGE ψ δ`), see
`blueprint/M26_GeneralOhsawa.md`, §2.  The mollifications `ψ ∗ k_s` of M24 (`BOC.moll`) are smooth,
satisfy the inequality with a slightly smaller constant on smaller discs, and increase with `s`
(for separated scales).

Adapted from `TesiOrtegaCerda/Chapter3/OhsawaRegularization.lean` of the companion project MR2714969
(formalization of the thesis of the second author), which uses the kernels of another library.
-/

open MeasureTheory Metric Set Filter
open scoped Topology

noncomputable section

namespace BOC

/-- `ψ` cut off outside the closed disc of radius `R`. -/
def cut (ψ : ℂ → ℝ) (R : ℝ) : ℂ → ℝ := (closedBall (0 : ℂ) R).indicator ψ

/-- The cut weight is integrable. -/
theorem integrable_cut {ψ : ℂ → ℝ} (hψ : LocallyIntegrableOn ψ 𝔻) {R : ℝ} (hR : R < 1) :
    Integrable (cut ψ R) :=
  (hψ.integrableOn_compact_subset (closedBall_subset_ball hR)
    (isCompact_closedBall 0 R)).integrable_indicator measurableSet_closedBall

/-- The kernel of the mollification at scale `s` vanishes at distance `s`. -/
theorem mollKernel_eq_zero {s : ℝ} (hs : 0 < s) {u : ℂ} (hu : s ≤ ‖u‖) :
    kernel ((s / 2) ^ 2) (s ^ 2) u = 0 :=
  kernel_eq_zero (moll_params hs).2 (pow_le_pow_left₀ hs.le hu 2)

/-- For the mollification at scale `s ≤ R - |z|` only the values of `ψ` on `|w| ≤ R` count. -/
theorem cut_mul_kernel {ψ : ℂ → ℝ} {R s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ + s ≤ R) (w : ℂ) :
    cut ψ R w * kernel ((s / 2) ^ 2) (s ^ 2) (z - w) =
      ψ w * kernel ((s / 2) ^ 2) (s ^ 2) (z - w) := by
  by_cases hw : w ∈ closedBall (0 : ℂ) R
  · rw [cut, indicator_of_mem hw]
  · have : s ≤ ‖z - w‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hw
      have := norm_sub_norm_le w z
      rw [norm_sub_rev] at this
      linarith
    rw [mollKernel_eq_zero hs this, mul_zero, mul_zero]

/-- Cutting the weight does not change the mollification well inside the disc. -/
theorem moll_cut {ψ : ℂ → ℝ} {R s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ + s ≤ R) :
    moll (cut ψ R) s z = moll ψ s z :=
  integral_congr_ae (Eventually.of_forall fun w ↦ cut_mul_kernel hs hz w)

/-- Support of the translated kernel. -/
theorem tsupport_kernel_sub_subset {s : ℝ} (hs : 0 < s) (z : ℂ) :
    tsupport (fun w ↦ kernel ((s / 2) ^ 2) (s ^ 2) (z - w)) ⊆ closedBall z s := by
  refine closure_minimal (fun w hw ↦ ?_) isClosed_closedBall
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  by_contra h
  exact hw (mollKernel_eq_zero hs (not_le.1 h).le)

/-- The Laplacian of `w ↦ k_s (z - w)` is that of `k_s`, at the point `z - w`. -/
theorem lap_kernel_sub (a b : ℝ) (z w : ℂ) :
    lap (fun w ↦ kernel a b (z - w)) w = lap (kernel a b) (z - w) := by
  rw [funext fun w ↦ kernel_sub_comm a b z w, lap_comp_sub, ← neg_sub z w,
    lap_even ((contDiff_kernel a b).of_le (by simp)) fun u ↦ by simp [kernel]]

/-- The distributional inequality tested against the translated kernel. -/
theorem HasInvLapGE.le_lap_moll_cut {ψ : ℂ → ℝ} {δ : ℝ} (h : HasInvLapGE ψ δ) {R s : ℝ}
    (hR : R < 1) (hs : 0 < s) {z : ℂ} (hz : ‖z‖ + s ≤ R) :
    δ * ∫ w, kernel ((s / 2) ^ 2) (s ^ 2) (z - w) / (1 - ‖w‖ ^ 2) ^ 2 ≤
      lap (moll (cut ψ R) s) z := by
  have hsub : closedBall z s ⊆ closedBall (0 : ℂ) R :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have hts := tsupport_kernel_sub_subset hs z
  have key := h.le_integral (fun w ↦ kernel ((s / 2) ^ 2) (s ^ 2) (z - w))
    ((contDiff_kernel _ _).comp (contDiff_const.sub contDiff_id))
    (hasCompactSupport_sub_left (hasCompactSupport_kernel (moll_params hs).2) z)
    (hts.trans (hsub.trans (closedBall_subset_ball hR)))
    (fun w ↦ kernel_nonneg (moll_params hs).1 (moll_params hs).2 _)
  refine key.trans_eq ?_
  rw [lap_moll_eq_integral (integrable_cut h.locallyIntegrableOn hR).locallyIntegrable hs]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp only [lap_kernel_sub]
  by_cases hw : w ∈ closedBall (0 : ℂ) R
  · rw [cut, indicator_of_mem hw]
  · have h0 : lap (kernel ((s / 2) ^ 2) (s ^ 2)) (z - w) = 0 := by
      have hev : (fun w ↦ kernel ((s / 2) ^ 2) (s ^ 2) (z - w)) =ᶠ[𝓝 w] fun _ ↦ 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ hw (hsub (hts h'))
      rw [← lap_kernel_sub, lap_congr hev]
      simp [lap]
    rw [h0, mul_zero, mul_zero]

/-- Lower bound for the average of `(1 - |w|²)⁻²`. -/
theorem le_integral_kernel_div {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ + s < 1) :
    1 / (1 - ‖z‖ ^ 2 + 2 * s) ^ 2 ≤
      ∫ w, kernel ((s / 2) ^ 2) (s ^ 2) (z - w) / (1 - ‖w‖ ^ 2) ^ 2 := by
  obtain ⟨ha, hab⟩ := moll_params hs
  have hsub : closedBall z s ⊆ 𝔻 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hw
    have := norm_sub_norm_le w z
    linarith
  have hk := continuous_kernel_sub ((s / 2) ^ 2) (s ^ 2) z
  have hint : Integrable fun w ↦ kernel ((s / 2) ^ 2) (s ^ 2) (z - w) / (1 - ‖w‖ ^ 2) ^ 2 := by
    have h0 : IntegrableOn
        (fun w ↦ kernel ((s / 2) ^ 2) (s ^ 2) (z - w) / (1 - ‖w‖ ^ 2) ^ 2) (closedBall z s) :=
      (hk.continuousOn.div ((continuous_const.sub (continuous_norm.pow 2)).pow 2).continuousOn
        fun w hw ↦ pow_ne_zero 2 (one_sub_normSq_pos (hsub hw)).ne').integrableOn_compact
          (isCompact_closedBall z s)
    refine h0.integrable_of_forall_notMem_eq_zero fun w hw ↦ ?_
    rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hw
    rw [mollKernel_eq_zero hs hw.le, zero_div]
  have hint1 : Integrable fun w ↦ kernel ((s / 2) ^ 2) (s ^ 2) (z - w) :=
    hk.integrable_of_hasCompactSupport
      (hasCompactSupport_sub_left (hasCompactSupport_kernel hab) z)
  calc 1 / (1 - ‖z‖ ^ 2 + 2 * s) ^ 2
      = ∫ w, kernel ((s / 2) ^ 2) (s ^ 2) (z - w) * (1 / (1 - ‖z‖ ^ 2 + 2 * s) ^ 2) := by
        rw [integral_mul_const, integral_kernel_sub ha hab, one_mul]
    _ ≤ _ := by
        refine integral_mono (hint1.mul_const _) hint fun w ↦ ?_
        by_cases hw : s ≤ ‖z - w‖
        · simp [mollKernel_eq_zero hs hw]
        have hwD : w ∈ 𝔻 := hsub (by
          rw [mem_closedBall, dist_comm, dist_eq_norm]; exact (not_le.1 hw).le)
        have hpos := one_sub_normSq_pos hwD
        have h2 : ‖z‖ - s ≤ ‖w‖ := by
          have := norm_sub_norm_le z w
          linarith [not_le.1 hw]
        have h3 : 1 - ‖w‖ ^ 2 ≤ 1 - ‖z‖ ^ 2 + 2 * s := by
          rcases le_or_gt s ‖z‖ with h4 | h4
          · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 h4) h2 2, sq_nonneg s]
          · nlinarith [norm_nonneg z, sq_nonneg ‖w‖]
        simp only
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (kernel_nonneg ha hab _) (pow_pos hpos 2)
          (pow_le_pow_left₀ hpos.le h3 2)

/-- The inequality `Δ̃ ≥ δ` for the mollification, with a loss which tends to `1` as `s → 0`. -/
theorem HasInvLapGE.le_invLap_moll_cut {ψ : ℂ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : HasInvLapGE ψ δ)
    {R s : ℝ} (hR : R < 1) (hs : 0 < s) {z : ℂ} (hz : ‖z‖ + s ≤ R) :
    δ * ((1 - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2 + 2 * s)) ^ 2 ≤ invLap (moll (cut ψ R) s) z := by
  have h1 := le_integral_kernel_div hs (hz.trans_lt hR)
  have h2 := (mul_le_mul_of_nonneg_left h1 hδ).trans (h.le_lap_moll_cut hR hs hz)
  rw [invLap]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 - ‖z‖ ^ 2)))
  rw [div_pow]
  ring

/-- The mollifications of a subharmonic weight increase with the (separated) scales. -/
theorem HasInvLapGE.moll_le_moll {ψ : ℂ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : HasInvLapGE ψ δ)
    {s t : ℝ} (ht : 0 < t) (hts : t ≤ s / 2) {z : ℂ} (hz : ‖z‖ + s < 1) :
    moll ψ t z ≤ moll ψ s z := by
  have hs : 0 < s := by linarith
  obtain ⟨χ, hχ, hχc, hχ0, hχs, hχl, -⟩ :=
    exists_test_function hs ht (by gcongr) (moll_params hs).2
  have hts' : tsupport (fun w ↦ χ (w - z)) ⊆ 𝔻 := by
    refine (closure_minimal (fun w hw ↦ ?_) (isClosed_closedBall (x := z) (ε := s))).trans
      (closedBall_subset_ball' (by rw [dist_zero_right]; linarith))
    rw [mem_closedBall, dist_eq_norm]
    by_contra h'
    exact hw (hχs _ (not_le.1 h').le)
  have key := h.le_integral (fun w ↦ χ (w - z)) (hχ.comp (contDiff_id.sub contDiff_const))
    (hχc.comp_homeomorph (Homeomorph.subRight z)) hts' (fun w ↦ hχ0 _)
  have h0 : 0 ≤ ∫ w, χ (w - z) / (1 - ‖w‖ ^ 2) ^ 2 :=
    integral_nonneg fun w ↦ div_nonneg (hχ0 _) (sq_nonneg _)
  have hi : ∀ r : ℝ, 0 < r → r ≤ s →
      Integrable fun w ↦ ψ w * kernel ((r / 2) ^ 2) (r ^ 2) (z - w) := fun r hr hrs ↦
    (integrable_mul_kernel (integrable_cut h.locallyIntegrableOn hz).locallyIntegrable
      (moll_params hr).2 z).congr
      (Eventually.of_forall fun w ↦ cut_mul_kernel hr (by linarith) w)
  have hsub : moll ψ s z - moll ψ t z = ∫ w, ψ w * lap (fun w ↦ χ (w - z)) w := by
    unfold moll
    rw [← integral_sub (hi s hs le_rfl) (hi t ht (by linarith))]
    congr 1; ext w
    rw [lap_comp_sub, hχl, kernel_sub_comm _ _ z w, kernel_sub_comm _ _ z w]
    ring
  have := (mul_nonneg hδ h0).trans key
  linarith

end BOC
