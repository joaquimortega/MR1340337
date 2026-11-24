/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Local
import BerndtssonOrtegaCerda.Disc.Theorem3SamplingAux

/-!
# M18(b) — Theorem 3(b): dense ⇒ sampling in `F²_φ(𝔻)`

See `blueprint/M18_Theorem3.md`, part (b).  The auxiliary lemmas (Step A in the disc, the sampling
weight, the local estimate, the upper bound) are in `Disc/Theorem3SamplingAux.lean`.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- **Theorem 3(b).** -/
theorem theorem3b (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (hd : IsDiskDense φ Γ) : IsDiskSampling φ Γ := by
  obtain ⟨M, hM⟩ := hφ.invLap_bdd
  have h0 : ∀ z ∈ 𝔻, 0 ≤ invLap φ z := fun z hz ↦ t3b_invLap_nonneg hφ hz
  have h0D : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hM0 : 0 ≤ M := (h0 0 h0D).trans (hM 0 h0D)
  have hM' : ∀ z ∈ 𝔻, |invLap φ z| ≤ M := fun z hz ↦ by
    rw [abs_of_nonneg (h0 z hz)]; exact hM z hz
  obtain ⟨t₁, t₂, t₃, t₄, δ, ht₁, ht₁₂, ht₂₃, ht₃₄, ht₄, hδ, hdense⟩ :=
    disc_dense_kernel hΓ hM h0 hd
  set p := discProfile t₁ t₂ t₃ t₄ with hpdef
  have hp : IsProfile p t₄ := isProfile_discProfile ht₁ ht₁₂ ht₂₃ ht₃₄ ht₄
  have hp0 : ∀ t ≤ t₁, p t = 0 := fun t ht ↦ by
    rw [hpdef, discProfile_eq, discIntegrand_eq_zero_of_le ht₁₂ ht, zero_div]
  have hκ : ∀ z ∈ 𝔻, ∑' w : Γ, t3bKappa p (mobius w z) = discKernelSum t₁ t₂ t₃ t₄ Γ z := by
    intro z hz
    unfold discKernelSum
    refine tsum_congr fun w ↦ ?_
    have hn : ‖mobius z w‖ = ‖mobius w z‖ := pseudoHyp_comm z w
    rw [t3b_discKernel_eq ht₁ ht₁₂ ht₂₃ ht₃₄ ht₄
      (norm_lt_one_of_mem_disc (mobius_mem_disc hz (hΓ.1 w.2))), t3bKappa, t3bKappa, hn]
  obtain ⟨B, hB⟩ := t3b_upper hφ hΓ
  obtain ⟨ε₁, hε₁, C₁, hspec⟩ :=
    t3b_weight_spec hφ.contDiffOn hΓ hp ht₄ ht₁ (by linarith) hp0
  obtain ⟨C₂, hC₂, hloc⟩ := t3b_local_estimate hφ.contDiffOn hM'
  obtain ⟨N₁, hN₁⟩ := hΓ.exists_tsum_lintegral_le (s := 1 / 2) (by norm_num)
  have hφc : ContinuousOn φ 𝔻 := hφ.contDiffOn.continuousOn
  -- the parameter `t₀`
  set t₀ : ℝ := (M + δ / 2) / (M + δ) with ht₀
  have hMδ : 0 < M + δ := by linarith
  have ht₀0 : 0 < t₀ := by positivity
  have ht₀1 : t₀ < 1 := by rw [ht₀, div_lt_one hMδ]; linarith
  have hkey : (1 - t₀) * M - t₀ * δ = -(δ / 2) := by
    rw [ht₀]; field_simp; ring
  -- the parameter `ε`
  set η : ℝ := δ / (16 * (Real.exp C₁ * C₂ * ((N₁ : ℝ) + 1))) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨ε, hεη, hεI⟩ := (((tendsto_sq_mul_exp_neg_log ht₀1).eventually (gt_mem_nhds hη0)).and
    (Ioc_mem_nhdsGT (lt_min hε₁ (by norm_num : (0 : ℝ) < 1 / 16)))).exists
  obtain ⟨hε0, hεle⟩ := hεI
  have hεε₁ : ε ≤ ε₁ := hεle.trans (min_le_left _ _)
  have hε16 : ε ≤ 1 / 16 := hεle.trans (min_le_right _ _)
  have hε1 : ε < 1 := by linarith
  obtain ⟨hψC, hψφ, ⟨Cε, hCε⟩, hψloc, hψlap⟩ := hspec t₀ ⟨ht₀0, ht₀1⟩ ε ⟨hε0, hεε₁⟩
  set ψ := t3bWeight φ Γ p t₄ t₀ ε with hψ
  -- bounds on the sums
  have hsb := t3b_sqrt_lt_one ht₄
  obtain ⟨Nκ, hNκ⟩ := hΓ.exists_ncard_le hsb
  obtain ⟨Nβ, hNβ⟩ := hΓ.exists_ncard_le hε1
  obtain ⟨P, hP0, hP⟩ := exists_t3bKappa_le hp
  have hmob1 : ∀ z ∈ 𝔻, ∀ w : Γ, ‖mobius w z‖ ≤ 1 := fun z hz w ↦
    (norm_lt_one_of_mem_disc (mobius_mem_disc (hΓ.1 w.2) hz)).le
  have hsβ : ∀ z ∈ 𝔻, Summable (fun w : Γ ↦ t3bBeta ε (mobius w z)) := fun z hz ↦
    t3b_summable hΓ hε1 hz (g := fun w ↦ t3bBeta ε (mobius w z)) fun w _ h ↦ by
      rw [pseudoHyp_comm] at h; exact t3bBeta_eq_zero hε0 h
  have hsκ : ∀ z ∈ 𝔻, Summable (fun w : Γ ↦ t3bKappa p (mobius w z)) := fun z hz ↦
    t3b_summable hΓ hsb hz (g := fun w ↦ t3bKappa p (mobius w z)) fun w _ h ↦ by
      rw [pseudoHyp_comm] at h; exact t3bKappa_eq_zero hp h
  have hβle : ∀ z ∈ 𝔻, ∑' w : Γ, t3bBeta ε (mobius w z) ≤ Nβ * (4 / ε ^ 2) := by
    intro z hz
    refine (le_abs_self _).trans (t3b_abs_tsum_le hΓ hε1 hNβ hz (C := 4 / ε ^ 2)
      (by positivity) (g := fun w ↦ t3bBeta ε (mobius w z)) (fun w _ h ↦ ?_) fun w hw ↦ ?_)
    · rw [pseudoHyp_comm] at h; exact t3bBeta_eq_zero hε0 h
    · rw [abs_of_nonneg (t3bBeta_nonneg hε0 _)]
      exact t3bBeta_le hε0 (hmob1 z hz ⟨w, hw⟩)
  have hκle : ∀ z ∈ 𝔻, ∑' w : Γ, t3bKappa p (mobius w z) ≤ Nκ * P := by
    intro z hz
    refine (le_abs_self _).trans (t3b_abs_tsum_le hΓ hsb hNκ hz hP0
      (g := fun w ↦ t3bKappa p (mobius w z)) (fun w _ h ↦ ?_) fun w hw ↦ ?_)
    · rw [pseudoHyp_comm] at h; exact t3bKappa_eq_zero hp h
    · rw [abs_of_nonneg (t3bKappa_nonneg hp _)]
      exact hP _ (hmob1 z hz ⟨w, hw⟩)
  have hβ0 : ∀ z, 0 ≤ ∑' w : Γ, t3bBeta ε (mobius w z) := fun z ↦
    tsum_nonneg fun w ↦ t3bBeta_nonneg hε0 _
  have hκ0 : ∀ z, 0 ≤ ∑' w : Γ, t3bKappa p (mobius w z) := fun z ↦
    tsum_nonneg fun w ↦ t3bKappa_nonneg hp _
  have hlapψ : ∀ z ∈ 𝔻, invLap ψ z = invLap φ z + t₀ * ∑' w : Γ, t3bBeta ε (mobius w z) -
      t₀ * ∑' w : Γ, t3bKappa p (mobius w z) := by
    intro z hz
    rw [hψlap z hz, (hsβ z hz).tsum_sub (hsκ z hz)]
    ring
  -- bounds on `Δ̃ψ`
  have hlap_le : ∀ z ∈ 𝔻, invLap ψ z ≤ t₀ * ∑' w : Γ, t3bBeta ε (mobius w z) - δ / 2 := by
    intro z hz
    rw [hlapψ z hz, hκ z hz]
    have h1 := hdense z hz
    have h4 : t₀ * (invLap φ z + δ) ≤ t₀ * discKernelSum t₁ t₂ t₃ t₄ Γ z :=
      mul_le_mul_of_nonneg_left h1 ht₀0.le
    have h5 : (1 - t₀) * invLap φ z ≤ (1 - t₀) * M :=
      mul_le_mul_of_nonneg_left (hM z hz) (by linarith)
    nlinarith
  set L : ℝ := M + Nβ * (4 / ε ^ 2) + Nκ * P with hL
  have hLb : ∀ z ∈ 𝔻, |invLap ψ z| ≤ L := by
    intro z hz
    rw [hlapψ z hz]
    have e1 := hβle z hz
    have e2 := hκle z hz
    have e3 := hβ0 z
    have e4 := hκ0 z
    have e5 := h0 z hz
    have e6 := hM z hz
    have e7 : t₀ * ∑' w : Γ, t3bBeta ε (mobius w z) ≤ 1 * (Nβ * (4 / ε ^ 2)) :=
      mul_le_mul ht₀1.le e1 e3 zero_le_one
    have e8 : t₀ * ∑' w : Γ, t3bKappa p (mobius w z) ≤ 1 * (Nκ * P) :=
      mul_le_mul ht₀1.le e2 e4 zero_le_one
    have e9 : 0 ≤ t₀ * ∑' w : Γ, t3bBeta ε (mobius w z) := mul_nonneg ht₀0.le e3
    have e10 : 0 ≤ t₀ * ∑' w : Γ, t3bKappa p (mobius w z) := mul_nonneg ht₀0.le e4
    have e11 : 0 ≤ (Nβ : ℝ) * (4 / ε ^ 2) := by positivity
    have e12 : 0 ≤ (Nκ : ℝ) * P := by positivity
    rw [abs_le]; constructor <;> linarith
  -- constants
  set Kc : ℝ := t₀ * (4 / ε ^ 2 * Real.exp (C₁ - t₀ * Real.log (ε ^ 2))) with hKc
  have hKc0 : 0 < Kc := by positivity
  have hKc' : Kc = 4 * t₀ * Real.exp C₁ * Real.exp (-(t₀ * Real.log (ε ^ 2))) / ε ^ 2 := by
    rw [hKc, sub_eq_add_neg, Real.exp_add]
    field_simp
  set D : ℝ := Kc * (C₂ * ε ^ 2) with hD
  have hD0 : 0 < D := by positivity
  set E : ℝ := Kc * (C₂ * ε ^ 4 * N₁) with hE
  have hEle : E ≤ δ / 4 := by
    have hf0 : 0 ≤ ε ^ 2 * Real.exp (-(t₀ * Real.log (ε ^ 2))) := by positivity
    have hEeq : E = 4 * t₀ * Real.exp C₁ * C₂ * N₁ *
        (ε ^ 2 * Real.exp (-(t₀ * Real.log (ε ^ 2)))) := by
      rw [hE, hKc']; field_simp
    rw [hEeq]
    calc 4 * t₀ * Real.exp C₁ * C₂ * N₁ * (ε ^ 2 * Real.exp (-(t₀ * Real.log (ε ^ 2))))
        ≤ 4 * 1 * Real.exp C₁ * C₂ * ((N₁ : ℝ) + 1) * η := by
          gcongr
          linarith
      _ = δ / 4 := by rw [hη]; field_simp; norm_num
  -- the sampling constants
  refine ⟨Real.toNNReal (δ / 4 / D), B, Real.toNNReal_pos.2 (by positivity),
    fun h hh ↦ ⟨?_, hB h hh⟩⟩
  have hstepB := t3b_stepB hΓ hh hψC hLb (fun z _ ↦ hψφ z) hCε ht₀0.le hε0 hε1 hδ hlap_le
    hψloc
  have hsum := t3b_sum_local_estimate hΓ hloc hC₂ hN₁ hφc hh.1 ⟨hε0, hε16⟩
  have hmain : ENNReal.ofReal (δ / 2) * bergmanNormSq φ h ≤
      ENNReal.ofReal D * diskSeqNormSq φ Γ h + ENNReal.ofReal E * bergmanNormSq φ h := by
    refine hstepB.trans ?_
    rw [← hKc]
    calc ENNReal.ofReal Kc * ∑' w : Γ, ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < ε},
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2))
        ≤ ENNReal.ofReal Kc * (ENNReal.ofReal (C₂ * ε ^ 2) * diskSeqNormSq φ Γ h +
            ENNReal.ofReal (C₂ * ε ^ 4 * N₁) * bergmanNormSq φ h) := by gcongr
      _ = _ := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hKc0.le,
            ← ENNReal.ofReal_mul hKc0.le]
  have := absorb_ennreal hh.2.ne hδ hEle hD0 hmain
  rw [ENNReal.ofReal] at this
  exact this

end BOC
