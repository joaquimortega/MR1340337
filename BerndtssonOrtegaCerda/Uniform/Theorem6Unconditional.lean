/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Uniform.Theorem6
import OrtegaCerdaMultipliers.Theorem2

/-!
# M23 — Theorem 6 without Theorem G (via the RMI project)

See `blueprint/M23_Theorem6Unconditional.md`.  Auxiliary lemmas carry the prefix `t6u_`; the bridge
lemmas to RMI end in `_oc`.

M22 (`Theorem6Aux.lean`) used Theorem G (Duke 1992, Theorem 4, stated as `TheoremG`) only to
obtain, for the smooth weights `ψ₀ = ψ₀(S)` with `δ ≤ Δ̃ψ₀ ≤ M` uniformly in the finite set
`S ⊆ Γ`, a solution `W` of `∂̄W = g` on `𝔻` with `|W| e^{-ψ₀/2} ≤ C D` a.e., `C` independent of
`S`.  Here that solution comes from the companion project `OrtegaCerdaMultipliers`
(Ortega-Cerdà, *Rev. Mat. Iberoam.* 18 (2002)): `OC.dbar_sup_estimate_C2_uniform`, a corollary of
the uniform form `OC.theorem2_uniform` of its Theorem 2 (a solution operator built from
multipliers, with a constant depending only on the doubling constant and the mass radius of
`Δψ₀`).  Neither the canonical solution nor the harmonic replacement `P_a` is needed any more.

The definitions `𝔻`, `dbar`, `IsWeakDbarSol`, `lap` and `invLap` of the two projects are
textually identical, so the bridge lemmas below hold by `rfl`.  The rest of the argument (the
glued interpolant `f_S`, the Blaschke division, the normal-family limit, the smoothing of the
weight) is that of M22; since the canonical solution is no longer used, the weight need not be
measurable on `ℂ`, which removes the extension by `0` in `theorem6_of_theoremG`.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## The bridge to `OrtegaCerdaMultipliers` -/

theorem disc_eq_oc : 𝔻 = OC.𝔻 := rfl

theorem dbar_eq_oc (f : ℂ → ℂ) : dbar f = OC.dbar f := rfl

theorem isWeakDbarSol_iff_oc {Ω : Set ℂ} {u g : ℂ → ℂ} :
    IsWeakDbarSol Ω u g ↔ OC.IsWeakDbarSol Ω u g := Iff.rfl

theorem lap_eq_oc (φ : ℂ → ℝ) : lap φ = OC.lap φ := rfl

theorem invLap_eq_oc (φ : ℂ → ℝ) : invLap φ = OC.invLap φ := rfl

/-- **The weighted sup estimate for `∂̄`** (RMI's `OC.dbar_sup_estimate_C2_uniform`, from
`OC.theorem2_uniform`), with BOC's definitions, for data smooth on `𝔻` vanishing off a compact
subset of `𝔻` and with `|g| e^{-ψ₀/2} ≤ A / (1 - |z|²)`.  The constant depends only on `δ, M`. -/
theorem t6u_dbar_sup_estimate {δ M : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ₀ : ℂ → ℝ, ContDiffOn ℝ 2 ψ₀ 𝔻 → (∀ z ∈ 𝔻, δ ≤ invLap ψ₀ z) →
      (∀ z ∈ 𝔻, invLap ψ₀ z ≤ M) → ∀ (g : ℂ → ℂ) (L : Set ℂ), ContDiffOn ℝ (⊤ : ℕ∞) g 𝔻 →
      IsCompact L → L ⊆ 𝔻 → (∀ z ∈ 𝔻, g z ≠ 0 → z ∈ L) → ∀ A : ℝ, 0 ≤ A →
      (∀ z ∈ 𝔻, ‖g z‖ * Real.exp (-ψ₀ z / 2) ≤ A / (1 - ‖z‖ ^ 2)) →
      ∃ W : ℂ → ℂ, IsWeakDbarSol 𝔻 W g ∧
        ∀ᵐ z ∂(volume.restrict 𝔻), ‖W z‖ * Real.exp (-ψ₀ z / 2) ≤ C * A := by
  obtain ⟨C, hC0, hC⟩ := OC.dbar_sup_estimate_C2_uniform (M := M) hδ
  refine ⟨C, hC0, fun ψ₀ hψ hlow hup g L hg hL hLD hgL A hA hgb ↦ ?_⟩
  -- extend `g` by `0` off `𝔻`: a smooth function with compact support in `𝔻`
  set F : ℂ → ℂ := 𝔻.indicator g with hF_def
  have hFeq : EqOn g F 𝔻 := fun z hz ↦ (indicator_of_mem hz g).symm
  have hsupp : Function.support F ⊆ L := by
    intro z hz
    rw [hF_def, support_indicator] at hz
    exact hgL z hz.1 hz.2
  have htL : tsupport F ⊆ L := closure_minimal hsupp hL.isClosed
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball (hg.congr fun z hz ↦ (hFeq hz).symm)
      (htL.trans hLD)
  have hFc : HasCompactSupport F := hL.of_isClosed_subset (isClosed_tsupport _) htL
  obtain ⟨W, hWF, hest⟩ := hC ψ₀ hψ hlow hup F hFs hFc (htL.trans hLD)
  have hW : IsWeakDbarSol 𝔻 W g :=
    (isWeakDbarSol_iff_oc.2 hWF).congr isOpen_ball fun z hz ↦ (hFeq hz).symm
  refine ⟨W, hW, hest A fun ζ hζ ↦ ?_⟩
  rw [← hFeq hζ]
  have hz2 := one_sub_normSq_pos hζ
  have hr := norm_lt_one_of_mem_disc hζ
  have hr2 : 1 - ‖ζ‖ ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  calc ‖g ζ‖ * (1 - ‖ζ‖) * Real.exp (-ψ₀ ζ / 2)
      = ‖g ζ‖ * Real.exp (-ψ₀ ζ / 2) * (1 - ‖ζ‖) := by ring
    _ ≤ A / (1 - ‖ζ‖ ^ 2) * (1 - ‖ζ‖ ^ 2) :=
        mul_le_mul (hgb ζ hζ) hr2 (by linarith) (by positivity)
    _ = A := div_mul_cancel₀ _ hz2.ne'

/-! ## The finite step -/

/-- **Finite step** (M22's `t6_finite_step`, with the a.e. bound from RMI instead of Theorem G):
for every finite `S ⊆ Γ` there is a function holomorphic on `𝔻`, interpolating `c` on `S`, with
`|h| e^{-φ/2} ≤ C D` on `𝔻`, where `C` does not depend on `S` (nor on `c`).  Assumes the
pointwise thinness condition; no measurability of the weight is needed. -/
theorem t6u_finite_step {φ : ℂ → ℝ} (hφ : GoodDiskWeight φ) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThin φ Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℂ → ℂ) (D : ℝ), 0 ≤ D →
      (∀ w ∈ Γ, ‖c w‖ ^ 2 * Real.exp (-φ w) ≤ D ^ 2) →
      ∀ S : Finset ℂ, (↑S : Set ℂ) ⊆ Γ → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 ∧
        (∀ w ∈ S, h w = c w) ∧ ∀ z ∈ 𝔻, ‖h z‖ * Real.exp (-φ z / 2) ≤ C * D := by
  obtain ⟨M, hM⟩ := hφ.invLap_bdd
  obtain ⟨t₁, t₂, t₃, t₄, δ, h₁, h₁₂, h₂₃, h₃₄, h₄, hδ, hker⟩ := disc_thin_kernel hΓ hM ht
  have hp := isProfile_discProfile h₁ h₁₂ h₂₃ h₃₄ h₄
  obtain ⟨hΓD, εs, hεs, hsepε⟩ := id hΓ
  set ε₀ : ℝ := min (εs / 2) (1 / 2) with hε₀_def
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  have hε₀1 : ε₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w := fun v hv w hw hne ↦
    le_trans (by linarith [min_le_left (εs / 2) (1 / 2)]) (hsepε v hv w hw hne)
  -- local holomorphic data and cut-off
  have hM' : ∀ z ∈ 𝔻, |invLap φ z| ≤ M := fun z hz ↦ by
    have h0 : 0 ≤ invLap φ z := mul_nonneg (sq_nonneg _) (hφ.lap_nonneg z hz)
    rw [abs_of_nonneg h0]
    exact hM z hz
  obtain ⟨K, hK⟩ := disc_local_holo_approx hφ.contDiffOn hM' hε₀ hε₀1
  have hK' : ∀ w : ℂ, ∃ G : ℂ → ℂ, w ∈ 𝔻 →
      DifferentiableOn ℂ G {z ∈ 𝔻 | pseudoHyp w z < ε₀} ∧ G w = 0 ∧
        ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → |φ z - φ w - 2 * (G z).re| ≤ K := by
    intro w
    by_cases hw : w ∈ 𝔻
    · obtain ⟨G, hG⟩ := hK w hw
      exact ⟨G, fun _ ↦ hG⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose G hGs using hK'
  have hGd : ∀ w ∈ Γ, DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀} :=
    fun w hw ↦ (hGs w (hΓD hw)).1
  have hG0 : ∀ w ∈ Γ, G w w = 0 := fun w hw ↦ (hGs w (hΓD hw)).2.1
  have hGb : ∀ w ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ → |φ z - φ w - 2 * (G w z).re| ≤ K :=
    fun w hw ↦ (hGs w (hΓD hw)).2.2
  obtain ⟨χc, hχs, hχ1, hχ0, hχb, Cχ, hCχ⟩ := exists_cutoff hε₀
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  -- uniform constants: the sup estimate for `∂̄` (RMI) depends only on `δ` and `M`
  obtain ⟨C₂, hC₂⟩ := t6_exists_sum_wFn_ge hp h₄ hΓ (half_pos hε₀)
  obtain ⟨CA, hCA0, hCA⟩ := t6u_dbar_sup_estimate (M := M) hδ
  set p := discProfile t₁ t₂ t₃ t₄ with hp_def
  set Bc : ℝ := Cχ * Real.exp ((K + C₂) / 2) with hBc_def
  have hBc : 0 ≤ Bc := by positivity
  refine ⟨Real.exp (K / 2) + CA * Bc, by positivity, fun c D hD0 hD S hSΓ ↦ ?_⟩
  -- the finite set `S`
  have hSD : (↑S : Set ℂ) ⊆ 𝔻 := hSΓ.trans hΓD
  have hsepS := t6_sep_mono hSΓ hsep
  have hSsep : IsDiskSeparated (↑S : Set ℂ) :=
    ⟨hSD, εs, hεs, fun a ha b hb ↦ hsepε a (hSΓ ha) b (hSΓ hb)⟩
  have hGdS : ∀ w ∈ (↑S : Set ℂ), DifferentiableOn ℂ (G w) {z ∈ 𝔻 | pseudoHyp w z < ε₀} :=
    fun w hw ↦ hGd w (hSΓ hw)
  have hGbS : ∀ w ∈ (↑S : Set ℂ), ∀ z ∈ 𝔻, pseudoHyp w z < ε₀ →
      |φ z - φ w - 2 * (G w z).re| ≤ K := fun w hw ↦ hGb w (hSΓ hw)
  have hDS : ∀ w ∈ (↑S : Set ℂ), ‖c w‖ ^ 2 * Real.exp (-φ w) ≤ D ^ 2 := fun w hw ↦ hD w (hSΓ hw)
  -- the glued interpolant
  set f := t3a_glue (↑S) χc G c with hf_def
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) f 𝔻 := t6_contDiffOn_glue hSD hε₀ hsepS hχs hχ0 hGdS
  have hf1 : ContDiffOn ℝ 1 f 𝔻 := hfs.of_le (by exact_mod_cast le_top)
  have hfc : ∀ w ∈ S, f w = c w := fun w hw ↦
    t3a_glue_apply_of_mem hSD hε₀ hsepS hχ1 hχ0 (fun w hw ↦ hG0 w (hSΓ hw)) hw
  have hfd : ∀ w ∈ (↑S : Set ℂ), DifferentiableOn ℂ f {z ∈ 𝔻 | pseudoHyp w z < ε₀ / 2} :=
    fun w hw ↦ t3a_differentiableOn_glue hSD hε₀ hsepS hχ1 hχ0 hGdS hw
  have hdf0 : ∀ s ∈ S, ∀ᶠ z in 𝓝 s, dbar f z = 0 := by
    intro s hs
    have hsD := hSD hs
    exact Filter.eventually_of_mem
      (t3a_pseudoBall_mem_nhds hsD hsD (by rw [pseudoHyp_self]; positivity)) fun y hy ↦
        dbar_eq_zero_of_differentiableAt
          ((hfd s hs).differentiableAt (t3a_pseudoBall_mem_nhds hsD hy.1 hy.2))
  -- the weights: `ψ₀` smooth, `ψ = ψ₀ + log |B_S|²` with poles
  set ψ₀ := t6_psi0 φ p t₄ S with hψ₀_def
  set ψ := t3a_weight φ ↑S p t₄ with hψ_def
  have hψeq : logPoleWeightDisc ψ₀ S = ψ := t6_logPoleWeightDisc_eq φ p t₄ S
  obtain ⟨-, -, hψφ, -, -⟩ := t3a_weight_spec hφ.contDiffOn hSsep hp h₄ hε₀ hε₀1 hsepS
  have hψ₀s : ContDiffOn ℝ 2 ψ₀ 𝔻 := t6_contDiffOn_psi0 hp hφ.contDiffOn hSD
  have hψ₀inv : ∀ z ∈ 𝔻, δ ≤ invLap ψ₀ z := fun z hz ↦
    t6_invLap_psi0_ge hφ.contDiffOn hΓ h₁ h₁₂ h₂₃ h₃₄ h₄ hker hSΓ hz
  have hψ₀M : ∀ z ∈ 𝔻, invLap ψ₀ z ≤ M := by
    intro z hz
    rw [t6_invLap_psi0 hp hφ.contDiffOn hSD hz]
    have : 0 ≤ ∑ w ∈ S, (1 - ‖mobius w z‖ ^ 2) ^ 2 * p (‖mobius w z‖ ^ 2) :=
      Finset.sum_nonneg fun w _ ↦ mul_nonneg (sq_nonneg _) (hp.nonneg _)
    linarith [hM z hz]
  -- the Blaschke product
  set Bl := t6_blaschke S with hBl_def
  have hBd : DifferentiableOn ℂ Bl 𝔻 := t6_differentiableOn_blaschke hSD
  have hBe : ∀ z ∈ 𝔻, z ∉ S → ‖Bl z‖ * Real.exp (ψ₀ z / 2) = Real.exp (ψ z / 2) :=
    fun z hz hzS ↦ by rw [← hψeq]; exact t6_norm_blaschke_mul_exp hSD ψ₀ hz hzS
  -- the data `g = ∂̄f / B_S`: smooth, compactly supported in `𝔻`
  set g : ℂ → ℂ := fun z ↦ dbar f z / Bl z with hg_def
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) g 𝔻 :=
    t6_contDiffOn_div_blaschke hSD (t6_contDiffOn_dbar isOpen_ball hfs) hdf0
  obtain ⟨L, hL, hLD, hLmem⟩ := t6_exists_compact hSD hε₀1
  have hgL : ∀ z ∈ 𝔻, g z ≠ 0 → z ∈ L := fun z hz h0 ↦ by
    have h0' : dbar f z ≠ 0 := fun h ↦ h0 (by simp [hg_def, h])
    obtain ⟨w, hw, -, hw2⟩ := t3a_dbar_glue_ne_zero hSD hε₀ hsepS hχ1 hχ0 hGdS hz h0'
    exact hLmem z hz w hw hw2
  have hdb : ∀ z ∈ 𝔻, ‖dbar f z‖ * Real.exp (-ψ z / 2) ≤ Bc * D / (1 - ‖z‖ ^ 2) :=
    fun z hz ↦ t6_dbar_glue_bound hΓD hsep hSΓ hε₀ hχs hχ1 hχ0 hCχ hGd hGb (hC₂ S hSΓ) hD0 hD hz
  have hgb : ∀ z ∈ 𝔻, ‖g z‖ * Real.exp (-ψ₀ z / 2) ≤ Bc * D / (1 - ‖z‖ ^ 2) := by
    intro z hz
    have hz2 := one_sub_normSq_pos hz
    by_cases hzS : z ∈ S
    · have : g z = 0 := by simp [hg_def, hBl_def, t6_blaschke_eq_zero hzS]
      rw [this, norm_zero, zero_mul]
      positivity
    · have h1 := hBe z hz hzS
      have hB : ‖Bl z‖ = Real.exp (ψ z / 2) * Real.exp (-ψ₀ z / 2) := by
        rw [← h1, mul_assoc, ← Real.exp_add, show ψ₀ z / 2 + -ψ₀ z / 2 = 0 by ring,
          Real.exp_zero, mul_one]
      have e : ‖g z‖ * Real.exp (-ψ₀ z / 2) = ‖dbar f z‖ * Real.exp (-ψ z / 2) := by
        calc ‖g z‖ * Real.exp (-ψ₀ z / 2)
            = ‖dbar f z‖ / (Real.exp (ψ z / 2) * Real.exp (-ψ₀ z / 2)) *
                Real.exp (-ψ₀ z / 2) := by
              simp only [hg_def, norm_div, hB]
          _ = ‖dbar f z‖ / Real.exp (ψ z / 2) := by field_simp
          _ = ‖dbar f z‖ * Real.exp (-ψ z / 2) := by
              rw [neg_div, Real.exp_neg, div_eq_mul_inv]
      rw [e]
      exact hdb z hz
  -- RMI: a solution `W` of `∂̄W = g` with `|W| e^{-ψ₀/2} ≤ CA · Bc D` a.e.
  obtain ⟨W, hW, hae⟩ := hCA ψ₀ hψ₀s hψ₀inv hψ₀M g L hgs hL hLD hgL (Bc * D) (by positivity) hgb
  -- `W B_S` solves `∂̄(W B_S) = ∂̄f`, so `f − W B_S` is holomorphic
  have hBW : IsWeakDbarSol 𝔻 (fun z ↦ W z * Bl z) (dbar f) :=
    (t6_isWeakDbarSol_mul_holo isOpen_ball hW hBd).congr isOpen_ball fun z hz ↦ by
      show g z * Bl z = dbar f z
      by_cases hzS : z ∈ S
      · rw [show Bl z = 0 from t6_blaschke_eq_zero hzS, mul_zero]
        exact ((hdf0 z hzS).self_of_nhds).symm
      · exact div_mul_cancel₀ _ (t6_blaschke_ne_zero hSD hz hzS)
  have hsol0 : IsWeakDbarSol 𝔻 (fun z ↦ f z - W z * Bl z) 0 :=
    ((isWeakDbarSol_of_contDiffOn isOpen_ball hf1).sub hBW).congr isOpen_ball fun z _ ↦ by simp
  obtain ⟨H, hHd, hHae⟩ := hsol0.exists_holomorphic isOpen_ball
  -- interpolation: `H = c` on `S`
  have hHc : ∀ s ∈ S, H s = c s := by
    intro s hs
    have hsD := hSD hs
    have hs2 := one_sub_normSq_pos hsD
    set r : ℝ := ε₀ / 2 * (1 - ‖s‖ ^ 2) / 2 with hr_def
    have hr : 0 < r := by positivity
    have hsubP : ball s r ⊆ {z ∈ 𝔻 | pseudoHyp s z < ε₀ / 2} :=
      ball_subset_pseudoBall hsD (half_pos hε₀) (by linarith)
    have hsub : ball s r ⊆ 𝔻 := fun z hz ↦ (hsubP hz).1
    have hW0 : IsWeakDbarSol (ball s r) W 0 := (hW.mono hsub).congr isOpen_ball fun z hz ↦ by
      have hz' := hsubP hz
      have h0 : dbar f z = 0 := dbar_eq_zero_of_differentiableAt
        ((hfd s hs).differentiableAt (t3a_pseudoBall_mem_nhds hsD hz'.1 hz'.2))
      simp [hg_def, h0]
    rw [← hfc s hs]
    exact t6_eq_at_node hr hW0 (hf1.continuousOn.mono hsub) (hBd.continuousOn.mono hsub)
      (t6_blaschke_eq_zero hs) (hHd.continuousOn.mono hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub hHae)
  -- the bound
  refine ⟨H, hHd, hHc, ?_⟩
  have hcont : ContinuousOn (fun z ↦ ‖H z‖ * Real.exp (-φ z / 2)) 𝔻 :=
    hHd.continuousOn.norm.mul (hφ.contDiffOn.continuousOn.neg.div_const 2).rexp
  refine t6_le_of_ae_le hcont ?_
  have hnotS : ∀ᵐ z ∂(volume.restrict 𝔻), z ∉ (↑S : Set ℂ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (S.measure_zero volume))
  filter_upwards [hae, hHae, hnotS, ae_restrict_mem measurableSet_ball] with z hz1 hz2 hzS hzD
  have hz2' : H z = f z - W z * Bl z := hz2.symm
  rw [hz2']
  have hfb := t6_glue_bound hSD hε₀ hsepS hχ0 hχb hGbS hD0 hDS hzD (c := c)
  have hWB : ‖W z * Bl z‖ * Real.exp (-φ z / 2) ≤ ‖W z‖ * Real.exp (-ψ₀ z / 2) := by
    have h1 := hBe z hzD hzS
    have h2 := hψφ z ⟨hzD, hzS⟩
    have hx : Real.exp (-ψ₀ z / 2) * Real.exp (ψ₀ z / 2) = 1 := by
      rw [← Real.exp_add, show -ψ₀ z / 2 + ψ₀ z / 2 = 0 by ring, Real.exp_zero]
    have e : ‖W z * Bl z‖ * Real.exp (-φ z / 2) = ‖W z‖ * Real.exp (-ψ₀ z / 2) *
        (‖Bl z‖ * Real.exp (ψ₀ z / 2) * Real.exp (-φ z / 2)) := by
      rw [norm_mul]
      linear_combination (-(‖W z‖ * ‖Bl z‖ * Real.exp (-φ z / 2))) * hx
    rw [e, h1]
    have h3 : Real.exp (ψ z / 2) * Real.exp (-φ z / 2) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by linarith)
    exact mul_le_of_le_one_right (by positivity) h3
  calc ‖f z - W z * Bl z‖ * Real.exp (-φ z / 2)
      ≤ ‖f z‖ * Real.exp (-φ z / 2) + ‖W z * Bl z‖ * Real.exp (-φ z / 2) := by
        rw [← add_mul]
        gcongr
        exact norm_sub_le _ _
    _ ≤ Real.exp (K / 2) * D + CA * (Bc * D) := add_le_add hfb (hWB.trans hz1)
    _ = (Real.exp (K / 2) + CA * Bc) * D := by ring

/-! ## The normal-family limit -/

/-- **Theorem 6 under the pointwise thinness hypothesis** (M22's
`t6_isDiskBFInterpolating_of_thin`, without Theorem G and without measurability of the weight):
the interpolants of the finite steps have a holomorphic cluster point along `Finset Γ` (Montel). -/
theorem t6u_isDiskBFInterpolating_of_thin {φ : ℂ → ℝ} (hφ : GoodDiskWeight φ) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThin φ Γ) : IsDiskBFInterpolating φ Γ := by
  obtain ⟨C, -, hC⟩ := t6u_finite_step hφ hΓ ht
  rintro c ⟨C₀, hC₀⟩
  set D := Real.sqrt (max C₀ 0) with hD_def
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD : ∀ w ∈ Γ, ‖c w‖ ^ 2 * Real.exp (-φ w) ≤ D ^ 2 := fun w hw ↦ by
    rw [hD_def, Real.sq_sqrt (le_max_right _ _)]
    exact (hC₀ w hw).trans (le_max_left _ _)
  have hfam : ∀ T : Finset Γ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 ∧
      (∀ w ∈ T, h w = c w) ∧ ∀ z ∈ 𝔻, ‖h z‖ * Real.exp (-φ z / 2) ≤ C * D := by
    intro T
    have hsub : (↑(T.map (Function.Embedding.subtype (· ∈ Γ))) : Set ℂ) ⊆ Γ := by
      intro z hz
      rw [Finset.coe_map] at hz
      obtain ⟨w, -, rfl⟩ := hz
      exact w.2
    obtain ⟨h, h1, h2, h3⟩ := hC c D hD0 hD _ hsub
    exact ⟨h, h1, fun w hw ↦ h2 w (Finset.mem_map_of_mem _ hw), h3⟩
  choose F hFd hFc hFb using hfam
  set Mf : ℂ → ℝ := fun z ↦ C * D * Real.exp (φ z / 2) with hMf_def
  have hMc : ContinuousOn Mf 𝔻 :=
    continuousOn_const.mul (hφ.contDiffOn.continuousOn.div_const 2).rexp
  have hsplit : ∀ x : ℝ, ∀ z, x = x * Real.exp (-φ z / 2) * Real.exp (φ z / 2) := by
    intro x z
    rw [mul_assoc, ← Real.exp_add]
    have : -φ z / 2 + φ z / 2 = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have hFM : ∀ T, ∀ z ∈ 𝔻, ‖F T z‖ ≤ Mf z := fun T z hz ↦ by
    rw [hsplit ‖F T z‖ z]
    exact mul_le_mul_of_nonneg_right (hFb T z hz) (Real.exp_pos _).le
  obtain ⟨H, hHd, hHM, hHclus⟩ :=
    exists_holomorphic_clusterPt (l := (atTop : Filter (Finset Γ))) isOpen_ball hFd hMc hFM
  refine ⟨H, ⟨hHd, (C * D) ^ 2, fun z hz ↦ ?_⟩, fun w hw ↦ ?_⟩
  · refine t6_sq_le_of_mul_exp_half_le (norm_nonneg _) ?_
    calc ‖H z‖ * Real.exp (-φ z / 2) ≤ Mf z * Real.exp (-φ z / 2) :=
          mul_le_mul_of_nonneg_right (hHM z hz) (Real.exp_pos _).le
      _ = C * D := by
          rw [hMf_def]
          dsimp only
          rw [mul_assoc, ← Real.exp_add]
          have : φ z / 2 + -φ z / 2 = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
  · by_contra hne
    have hpos : 0 < ‖c w - H w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have hev : ∀ᶠ T in (atTop : Filter (Finset Γ)), F T w = c w :=
      (eventually_ge_atTop {⟨w, hw⟩}).mono fun T hT ↦
        hFc T ⟨w, hw⟩ (hT (Finset.mem_singleton_self _))
    obtain ⟨T, hT1, hT2⟩ := ((hHclus w (hΓ.1 hw) _ hpos).and_eventually hev).exists
    rw [hT2] at hT1
    exact lt_irrefl _ hT1

/-! ## Theorem 6 -/

/-- **Theorem 6** (unconditional): a separated sequence in the disc satisfying the hypothesis of
Theorem 4(a) is interpolating for `BF_φ(𝔻)` (corrected definition, NOTEBOOK N-20).  This is
`theorem6_of_theoremG` without the hypothesis `TheoremG`: the weighted sup estimate for `∂̄` comes from
RMI's `OC.theorem2_uniform`. -/
theorem theorem6 (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ)
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThinAvg φ Γ) : IsDiskBFInterpolating φ Γ := by
  -- smoothing (Theorem 4)
  obtain ⟨r, hr, hr1, δ, hδ, hthin⟩ := ht
  obtain ⟨φ', hφ', ⟨C, hC⟩, hclose⟩ := t4_smoothed_weight hφ hr hr1 hδ
  have hthin' : IsDiskThin φ' Γ := by
    refine ⟨r, hr, hr1, δ / 2, by positivity, fun z hz ↦ ?_⟩
    have h := hclose z hz
    change |invLap φ' z - invConvXi (invLap φ) r z| ≤ δ / 2 at h
    exact (hthin z hz).trans_le (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 h).1]))
  exact isDiskBFInterpolating_of_abs_sub_le hΓ.1 hC
    (t6u_isDiskBFInterpolating_of_thin hφ' hΓ hthin')

/-- Alias of `theorem6` (its name before 2026-11-01). -/
theorem theorem6_uncond (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ)
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThinAvg φ Γ) : IsDiskBFInterpolating φ Γ :=
  theorem6 φ hφ Γ hΓ ht

end BOC
