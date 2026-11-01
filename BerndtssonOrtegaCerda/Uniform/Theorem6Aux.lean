import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Disc.Theorem3Interp
import BerndtssonOrtegaCerda.Disc.Theorem4

/-!
# M20(b) — auxiliary lemmas for Theorem 6

See `blueprint/M20_Uniform.md`, §4.  All names carry the prefix `t6_`.

* elementary helpers (`‖x‖ e^{-ψ/2}` versus `‖x‖² e^{-ψ}`, a.e. bounds of continuous functions);
* the weight `ψ_S = logPoleWeightDisc ψ₀ S` with `ψ₀ = φ + ∑_{w ∈ S} S_p(|φ_w|²)`: smoothness,
  invariant Laplacian, lower bound of `η`, upper bound (including Lean's junk values at `S`), and a
  lower bound uniform in `S` away from `S`;
* the local harmonic replacement `P_a` (a Taylor polynomial of `G_a ∘ φ_a`, composed with `φ_a`);
* the uniform estimate obtained from Theorem G applied to the twisted canonical solution;
* the finite-step construction (Ohsawa on `𝔻 ∖ S`, removability, canonical solution);
* the normal-family limit.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## Elementary helpers -/

theorem t6_mul_exp_half_sq (x ψ : ℝ) : (x * Real.exp (-ψ / 2)) ^ 2 = x ^ 2 * Real.exp (-ψ) := by
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem t6_mul_exp_half_le_of_sq_le {x ψ A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A)
    (h : x ^ 2 * Real.exp (-ψ) ≤ A ^ 2) : x * Real.exp (-ψ / 2) ≤ A := by
  rw [← t6_mul_exp_half_sq] at h
  exact (pow_le_pow_iff_left₀ (by positivity) hA two_ne_zero).1 h

theorem t6_sq_le_of_mul_exp_half_le {x ψ A : ℝ} (hx : 0 ≤ x)
    (h : x * Real.exp (-ψ / 2) ≤ A) : x ^ 2 * Real.exp (-ψ) ≤ A ^ 2 := by
  rw [← t6_mul_exp_half_sq]
  exact pow_le_pow_left₀ (by positivity) h 2

/-- A function continuous on `𝔻` and bounded a.e. on `𝔻` is bounded everywhere on `𝔻`. -/
theorem t6_le_of_ae_le {F : ℂ → ℝ} (hF : ContinuousOn F 𝔻) {A : ℝ}
    (h : ∀ᵐ z ∂(volume.restrict 𝔻), F z ≤ A) : ∀ z ∈ 𝔻, F z ≤ A := by
  intro z₀ hz₀
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen (𝔻 ∩ F ⁻¹' Ioi A) := hF.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hne := hopen.measure_ne_zero volume ⟨z₀, hz₀, hlt⟩
  apply hne
  rw [ae_restrict_iff' measurableSet_ball] at h
  rw [← nonpos_iff_eq_zero]
  calc volume (𝔻 ∩ F ⁻¹' Ioi A) ≤ volume {z | ¬(z ∈ 𝔻 → F z ≤ A)} := by
        refine measure_mono fun z hz ↦ ?_
        simp only [mem_ofPred_eq, not_imp, not_le]
        exact ⟨hz.1, hz.2⟩
    _ = 0 := ae_iff.1 h

/-- Covering by countably many pseudo-hyperbolic discs: a property holding a.e. on each
`Δ_ρ(a, r)`, `a ∈ 𝔻`, holds a.e. on `𝔻`. -/
theorem t6_ae_of_forall_pseudoBall {Q : ℂ → Prop} {r : ℝ} (hr : 0 < r)
    (h : ∀ a ∈ 𝔻, ∀ᵐ z ∂(volume.restrict 𝔻), pseudoHyp a z < r → Q z) :
    ∀ᵐ z ∂(volume.restrict 𝔻), Q z := by
  obtain ⟨A, hAc, hAd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hall : ∀ᵐ z ∂(volume.restrict 𝔻), ∀ a ∈ A ∩ 𝔻, pseudoHyp a z < r → Q z :=
    (ae_ball_iff (hAc.mono inter_subset_left)).2 fun a ha ↦ h a ha.2
  filter_upwards [hall, ae_restrict_mem measurableSet_ball] with z hz hzD
  obtain ⟨a, ⟨haD, haz⟩, haA⟩ := hAd.inter_open_nonempty _ (t3a_isOpen_pseudoBall hzD r)
    ⟨z, hzD, by rw [pseudoHyp_self]; exact hr⟩
  exact hz a ⟨haA, haD⟩ (by rw [pseudoHyp_comm]; exact haz)

/-! ## The weight `ψ_S` -/

section Weight

variable {p : ℝ → ℝ} {b : ℝ}

/-- The smooth part `ψ₀ = φ + ∑_{w ∈ S} S_p(|φ_w|²)` of the weight `ψ_S`. -/
def t6_psi0 (φ : ℂ → ℝ) (p : ℝ → ℝ) (b : ℝ) (S : Finset ℂ) (z : ℂ) : ℝ :=
  φ z + ∑ w ∈ S, sFn p b (‖mobius w z‖ ^ 2)

theorem t6_weight_eq_sum (φ : ℂ → ℝ) (p : ℝ → ℝ) (b : ℝ) (S : Finset ℂ) (z : ℂ) :
    t3a_weight φ ↑S p b z = φ z + ∑ w ∈ S, wFn p b (mobius w z) := by
  simp only [t3a_weight]
  rw [Finset.tsum_subtype' S (fun w ↦ wFn p b (mobius w z))]

/-- `ψ_S = logPoleWeightDisc ψ₀ S` is the weight `t3a_weight φ S` of Theorem 3(a). -/
theorem t6_logPoleWeightDisc_eq (φ : ℂ → ℝ) (p : ℝ → ℝ) (b : ℝ) (S : Finset ℂ) :
    logPoleWeightDisc (t6_psi0 φ p b S) S = t3a_weight φ ↑S p b := by
  funext z
  rw [t6_weight_eq_sum]
  simp only [logPoleWeightDisc, t6_psi0, wFn, Finset.sum_add_distrib]
  ring

theorem t6_contDiff_sFn_normSq (hp : IsProfile p b) :
    ContDiff ℝ 2 (fun y : ℂ ↦ sFn p b (‖y‖ ^ 2)) :=
  (hp.contDiff_sFn.comp (contDiff_norm_sq ℝ)).of_le (by simp)

theorem t6_contDiffOn_psi0 (hp : IsProfile p b) {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    {S : Finset ℂ} (hS : (↑S : Set ℂ) ⊆ 𝔻) : ContDiffOn ℝ 2 (t6_psi0 φ p b S) 𝔻 := by
  intro z hz
  refine (hφ z hz).add (ContDiffAt.contDiffWithinAt ?_)
  exact ContDiffAt.sum fun w hw ↦
    (t6_contDiff_sFn_normSq hp).contDiffAt.comp z (contDiffAt_mobius (hS hw) hz)

theorem t6_invLap_psi0 (hp : IsProfile p b) {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    {S : Finset ℂ} (hS : (↑S : Set ℂ) ⊆ 𝔻) {z : ℂ} (hz : z ∈ 𝔻) :
    invLap (t6_psi0 φ p b S) z =
      invLap φ z - ∑ w ∈ S, (1 - ‖mobius w z‖ ^ 2) ^ 2 * p (‖mobius w z‖ ^ 2) := by
  have hterm : ∀ w ∈ S, ContDiffAt ℝ 2 (fun y ↦ sFn p b (‖mobius w y‖ ^ 2)) z := fun w hw ↦
    (t6_contDiff_sFn_normSq hp).contDiffAt.comp z (contDiffAt_mobius (hS hw) hz)
  have hφz : ContDiffAt ℝ 2 φ z := hφ.contDiffAt (isOpen_ball.mem_nhds hz)
  have hsum : ContDiffAt ℝ 2 (fun y ↦ ∑ w ∈ S, sFn p b (‖mobius w y‖ ^ 2)) z :=
    ContDiffAt.sum hterm
  unfold invLap
  rw [show t6_psi0 φ p b S = fun y ↦ φ y + ∑ w ∈ S, sFn p b (‖mobius w y‖ ^ 2) from rfl,
    lap_add hφz hsum, lap_finset_sum S (fun w y ↦ sFn p b (‖mobius w y‖ ^ 2)) hterm, mul_add,
    Finset.mul_sum]
  have h : ∀ w ∈ S, (1 - ‖z‖ ^ 2) ^ 2 * lap (fun y ↦ sFn p b (‖mobius w y‖ ^ 2)) z =
      -((1 - ‖mobius w z‖ ^ 2) ^ 2 * p (‖mobius w z‖ ^ 2)) := by
    intro w hw
    have := invLap_sFn_comp_mobius hp (hS hw) hz
    unfold invLap at this
    rw [this]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib]
  ring

theorem t6_sum_discKernel_le {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {t₁ t₂ t₃ t₄ : ℝ}
    (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃) (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1)
    {S : Finset ℂ} (hS : (↑S : Set ℂ) ⊆ Γ) {z : ℂ} (hz : z ∈ 𝔻) :
    ∑ w ∈ S, (1 - ‖mobius w z‖ ^ 2) ^ 2 * discProfile t₁ t₂ t₃ t₄ (‖mobius w z‖ ^ 2) ≤
      discKernelSum t₁ t₂ t₃ t₄ Γ z := by
  classical
  have hterm : ∀ w ∈ S, (1 - ‖mobius w z‖ ^ 2) ^ 2 * discProfile t₁ t₂ t₃ t₄ (‖mobius w z‖ ^ 2) =
      discKernel t₁ t₂ t₃ t₄ (mobius z w) := by
    intro w hw
    have hlt := pseudoHyp_lt_one hz (hΓ.1 (hS hw))
    rw [t3a_discKernel_eq hlt]
    have e : ‖mobius z w‖ = ‖mobius w z‖ := pseudoHyp_comm z w
    rw [e]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_subtype_of_mem
    (fun w ↦ discKernel t₁ t₂ t₃ t₄ (mobius z w)) (p := (· ∈ Γ)) fun w hw ↦ hS hw]
  exact (summable_discKernel_comp_mobius hΓ h₃₄ (by linarith) h₄ hz).sum_le_tsum _
    fun w _ ↦ discKernel_nonneg h₁ h₁₂ h₂₃ h₃₄ h₄ _

/-- The invariant Laplacian of `ψ₀` keeps the margin `δ` (the sum over `S` is at most the sum over
`Γ`). -/
theorem t6_invLap_psi0_ge {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {t₁ t₂ t₃ t₄ δ : ℝ}
    (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃) (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1)
    (hker : ∀ z ∈ 𝔻, discKernelSum t₁ t₂ t₃ t₄ Γ z ≤ invLap φ z - δ)
    {S : Finset ℂ} (hS : (↑S : Set ℂ) ⊆ Γ) {z : ℂ} (hz : z ∈ 𝔻) :
    δ ≤ invLap (t6_psi0 φ (discProfile t₁ t₂ t₃ t₄) t₄ S) z := by
  have hp := isProfile_discProfile h₁ h₁₂ h₂₃ h₃₄ h₄
  rw [t6_invLap_psi0 hp hφ (hS.trans hΓ.1) hz]
  linarith [t6_sum_discKernel_le hΓ h₁ h₁₂ h₂₃ h₃₄ h₄ hS hz, hker z hz]

theorem t6_lap_ge_of_invLap_ge {ψ : ℂ → ℝ} {δ : ℝ} {z : ℂ} (hz : z ∈ 𝔻)
    (h : δ ≤ invLap ψ z) : δ / (1 - ‖z‖ ^ 2) ^ 2 ≤ lap ψ z := by
  have hz2 := one_sub_normSq_pos hz
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact h

/-- Lower bound for `η = min((1 - |z|) Δψ₀, 1/(1 - |z|))`. -/
theorem t6_eta_ge {δ L : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ 𝔻)
    (hL : δ / (1 - ‖z‖ ^ 2) ^ 2 ≤ L) :
    min (δ / 4) 1 / (1 - ‖z‖) ≤ min ((1 - ‖z‖) * L) (1 / (1 - ‖z‖)) := by
  have hr := norm_lt_one_of_mem_disc hz
  have hr0 := norm_nonneg z
  set r := ‖z‖
  have h1r : 0 < 1 - r := by linarith
  have h2 : 0 < 1 - r ^ 2 := by nlinarith
  refine le_min ?_ ?_
  · calc min (δ / 4) 1 / (1 - r) ≤ δ / 4 / (1 - r) := by gcongr; exact min_le_left _ _
      _ = (1 - r) * (δ / (4 * (1 - r) ^ 2)) := by field_simp
      _ ≤ (1 - r) * (δ / (1 - r ^ 2) ^ 2) := by
          gcongr
          have : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
          nlinarith
      _ ≤ (1 - r) * L := by gcongr
  · gcongr; exact min_le_right _ _

/-- Upper bound for `ψ_S`, including Lean's junk values `log 0 = 0` at the points of `S`. -/
theorem t6_weight_le (hp : IsProfile p b) (φ : ℂ → ℝ) {S : Finset ℂ} (hS : (↑S : Set ℂ) ⊆ 𝔻)
    {z : ℂ} (hz : z ∈ 𝔻) : t3a_weight φ ↑S p b z ≤ φ z + max (sFn p b 0) 0 := by
  classical
  rw [t6_weight_eq_sum]
  have h2 : ∑ w ∈ S, wFn p b (mobius w z) ≤
      ∑ w ∈ S, if w = z then max (sFn p b 0) 0 else 0 := by
    refine Finset.sum_le_sum fun w hw ↦ ?_
    split_ifs with hwz
    · subst hwz
      rw [mobius_self]
      simp [wFn]
    · exact hp.wFn_nonpos (t3a_mobius_ne_zero (hS hw) hz (Ne.symm hwz))
  rw [Finset.sum_ite_eq'] at h2
  split_ifs at h2 <;> linarith [le_max_right (sFn p b 0) 0]

/-- Away from `S`, the singular part `∑_{w ∈ S} wFn(φ_w)` is bounded below uniformly in `S ⊆ Γ`. -/
theorem t6_exists_sum_wFn_ge (hp : IsProfile p b) (hb1 : b < 1) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ S : Finset ℂ, (↑S : Set ℂ) ⊆ Γ → ∀ z ∈ 𝔻, (∀ w ∈ S, η ≤ pseudoHyp w z) →
      -C ≤ ∑ w ∈ S, wFn p b (mobius w z) := by
  classical
  obtain ⟨CW, hCW⟩ := hp.exists_wFn_ge hη
  have hR1 := t3a_sqrt_lt_one hb1
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le hR1
  refine ⟨N * |CW|, fun S hS z hz hfar ↦ ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w ↦ pseudoHyp z w < Real.sqrt b)]
  have h0 : ∑ w ∈ S with ¬pseudoHyp z w < Real.sqrt b, wFn p b (mobius w z) = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [Finset.mem_filter, not_lt] at hw
    apply hp.wFn_eq_zero
    have h1 : Real.sqrt b ≤ ‖mobius w z‖ := by
      have := hw.2
      rw [pseudoHyp_comm] at this
      exact this
    calc b = Real.sqrt b ^ 2 := (Real.sq_sqrt hp.pos.le).symm
      _ ≤ ‖mobius w z‖ ^ 2 := by gcongr
  rw [h0, add_zero]
  set T := S.filter fun w ↦ pseudoHyp z w < Real.sqrt b with hT
  have hcard : (T.card : ℝ) ≤ N := by
    have hsub : (↑T : Set ℂ) ⊆ {w ∈ Γ | pseudoHyp z w < Real.sqrt b} := by
      intro w hw
      rw [hT, Finset.coe_filter] at hw
      exact ⟨hS hw.1, hw.2⟩
    have := Set.ncard_le_ncard hsub (hΓ.finite_pseudoBall hR1 z hz)
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this.trans (hN z hz)
  have hlow : ∀ w ∈ T, -|CW| ≤ wFn p b (mobius w z) := by
    intro w hw
    have := hCW (mobius w z) (hfar w (Finset.mem_filter.1 hw).1)
    linarith [le_abs_self CW]
  have := Finset.card_nsmul_le_sum T (fun w ↦ wFn p b (mobius w z)) _ hlow
  rw [nsmul_eq_mul] at this
  have hCW0 := abs_nonneg CW
  nlinarith

end Weight

end BOC
