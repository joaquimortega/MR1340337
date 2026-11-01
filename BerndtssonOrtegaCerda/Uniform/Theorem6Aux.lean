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

/-! ## Harmonic replacement: the polynomials `P_a` -/

/-- A function holomorphic on `B(0, 7/8)` is within `1/2` of an entire function (a Taylor
polynomial) on `B(0, 5/8)`. -/
theorem t6_exists_poly_approx {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) (7 / 8))) :
    ∃ T : ℂ → ℂ, Differentiable ℂ T ∧ ∀ y ∈ ball (0 : ℂ) (5 / 8), ‖T y - g y‖ < 1 / 2 := by
  have hR : (0 : ℝ≥0) < 3 / 4 := by norm_num
  have hcb : DifferentiableOn ℂ g (closedBall (0 : ℂ) ((3 / 4 : ℝ≥0) : ℝ)) :=
    hg.mono (closedBall_subset_ball (by norm_num))
  have hps := hcb.hasFPowerSeriesOnBall hR
  have hu := hps.tendstoUniformlyOn (r' := 5 / 8) (by
    rw [ENNReal.coe_lt_coe]
    rw [← NNReal.coe_lt_coe]
    norm_num)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨n, hn⟩ := (hu (1 / 2) (by norm_num)).exists
  set q := cauchyPowerSeries g 0 ((3 / 4 : ℝ≥0) : ℝ)
  refine ⟨fun y ↦ q.partialSum n y, ?_, fun y hy ↦ ?_⟩
  · have e : (fun y ↦ q.partialSum n y) = fun y ↦ ∑ k ∈ Finset.range n, y ^ k • q.coeff k := by
      funext y
      simp [FormalMultilinearSeries.partialSum]
    rw [e]
    fun_prop
  · have := hn y (by simpa using hy)
    rw [dist_eq_norm, zero_add] at this
    rw [norm_sub_rev]
    exact this

/-- **Harmonic replacement** (blueprint §4, step 2): for each centre `a ∈ 𝔻` there is a function
`P_a = T ∘ φ_a` holomorphic on `𝔻` (with `T` a polynomial) such that `φ - φ(a) - 2 Re P_a` is
bounded on `Δ_ρ(a, 5/8)`, uniformly in `a`. -/
theorem t6_exists_P {φ : ℂ → ℝ} (hφ : GoodDiskWeight φ) :
    ∃ K : ℝ, ∀ a ∈ 𝔻, ∃ P : ℂ → ℂ, DifferentiableOn ℂ P 𝔻 ∧
      ∀ z ∈ 𝔻, pseudoHyp a z < 5 / 8 → |φ z - φ a - 2 * (P z).re| ≤ K := by
  obtain ⟨M, hM⟩ := hφ.invLap_bdd
  have hM' : ∀ z ∈ 𝔻, |invLap φ z| ≤ M := fun z hz ↦ by
    have h0 : 0 ≤ invLap φ z := mul_nonneg (sq_nonneg _) (hφ.lap_nonneg z hz)
    rw [abs_of_nonneg h0]
    exact hM z hz
  obtain ⟨C, hC⟩ := disc_local_holo_approx hφ.contDiffOn hM' (s := 7 / 8) (by norm_num)
    (by norm_num)
  refine ⟨C + 1, fun a ha ↦ ?_⟩
  obtain ⟨G, hGd, -, hGb⟩ := hC a ha
  have hball : ball (0 : ℂ) (7 / 8) ⊆ 𝔻 := ball_subset_ball (by norm_num)
  have hg : DifferentiableOn ℂ (fun y ↦ G (mobius a y)) (ball (0 : ℂ) (7 / 8)) := by
    refine hGd.comp ((differentiableOn_mobius ha).mono hball) fun y hy ↦ ?_
    have hyD := hball hy
    refine ⟨mobius_mem_disc ha hyD, ?_⟩
    show ‖mobius a (mobius a y)‖ < 7 / 8
    rw [mobius_mobius ha hyD]
    simpa using hy
  obtain ⟨T, hTd, hT⟩ := t6_exists_poly_approx hg
  refine ⟨fun z ↦ T (mobius a z), hTd.comp_differentiableOn (differentiableOn_mobius ha),
    fun z hz hza ↦ ?_⟩
  have hy : mobius a z ∈ ball (0 : ℂ) (5 / 8) := by
    rw [mem_ball, dist_zero_right]
    exact hza
  have h1 := hT _ hy
  rw [mobius_mobius ha hz] at h1
  have h2 := hGb z hz (by linarith)
  have h3 : |(T (mobius a z)).re - (G z).re| ≤ 1 / 2 := by
    rw [← sub_re]
    exact (abs_re_le_norm _).trans h1.le
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-! ## The uniform estimate from Theorem G -/

theorem t6_isCanonicalSol_congr {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} {u f f' : ℂ → ℂ}
    (h : IsCanonicalSol Ω ψ u f) (hf : EqOn f f' Ω) : IsCanonicalSol Ω ψ u f' :=
  ⟨h.1.congr hΩ hf, h.2⟩

theorem t6_contDiffOn_re {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P 𝔻) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ (P z).re) 𝔻 :=
  reCLM.contDiff.comp_contDiffOn ((hP.contDiffOn isOpen_ball).restrict_scalars ℝ)

theorem t6_lap_sub_re {ψ₀ : ℂ → ℝ} (hψ₀ : ContDiffOn ℝ 2 ψ₀ 𝔻) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P 𝔻) {z : ℂ} (hz : z ∈ 𝔻) :
    lap (fun w ↦ ψ₀ w - 2 * (P w).re) z = lap ψ₀ z := by
  have hn := isOpen_ball.mem_nhds hz
  have hre : ContDiffAt ℝ 2 (fun w ↦ (P w).re) z :=
    ((t6_contDiffOn_re hP).contDiffAt hn).of_le (by simp)
  have hre2 : ContDiffAt ℝ 2 (fun w ↦ 2 * (P w).re) z := contDiffAt_const.mul hre
  rw [lap_sub (hψ₀.contDiffAt hn) hre2, lap_const_mul 2 hre]
  have hh := (hP.analyticAt hn).harmonicAt_re
  have h0 : lap (fun w ↦ (P w).re) z = 0 := by
    unfold lap
    rw [hh.2.self_of_nhds]
    simp
  rw [h0]
  ring

/-- Applying Theorem G to the twisted canonical solutions `u e^{-P_a}` (blueprint §4, step 2). -/
theorem t6_ae_bound (hG : TheoremG) {φ : ℂ → ℝ} {K : ℝ}
    (hP : ∀ a ∈ 𝔻, ∃ P : ℂ → ℂ, DifferentiableOn ℂ P 𝔻 ∧
      ∀ z ∈ 𝔻, pseudoHyp a z < 5 / 8 → |φ z - φ a - 2 * (P z).re| ≤ K) :
    ∃ C : ℝ, ∀ (Cj : ℝ) (ψ₀ : ℂ → ℝ) (S : Finset ℂ), (↑S : Set ℂ) ⊆ 𝔻 → ContDiffOn ℝ 2 ψ₀ 𝔻 →
      (∀ z ∈ 𝔻, 0 < lap ψ₀ z) → (∀ z ∈ 𝔻, logPoleWeightDisc ψ₀ S z ≤ φ z + Cj) →
      ∀ (g u : ℂ → ℂ) (B : ℝ) (L : Set ℂ), ContDiffOn ℝ (⊤ : ℕ∞) g 𝔻 → IsCompact L → L ⊆ 𝔻 →
      (∀ z ∈ 𝔻, g z ≠ 0 → z ∈ L) →
      (∀ z ∈ 𝔻, ‖g z‖ * Real.exp (-logPoleWeightDisc ψ₀ S z / 2) ≤
        B * min ((1 - ‖z‖) * lap ψ₀ z) (1 / (1 - ‖z‖))) →
      IsCanonicalSol 𝔻 (logPoleWeightDisc ψ₀ S) u g →
      ∀ᵐ z ∂(volume.restrict 𝔻), ‖u z‖ * Real.exp (-φ z / 2) ≤ C * B * Real.exp (Cj / 2) := by
  obtain ⟨CG, hCG⟩ := hG
  refine ⟨CG * Real.exp K, fun Cj ψ₀ S hSD hψ₀ hlap hle g u B L hg hL hLD hgL hprem hcan ↦ ?_⟩
  refine t6_ae_of_forall_pseudoBall (r := 1 / 8) (by norm_num) fun a ha ↦ ?_
  obtain ⟨P, hPd, hPb⟩ := hP a ha
  set ψ₁ : ℂ → ℝ := fun z ↦ ψ₀ z - 2 * (P z).re with hψ₁_def
  have hw : logPoleWeightDisc ψ₁ S = fun z ↦ logPoleWeightDisc ψ₀ S z - 2 * (P z).re := by
    funext z
    simp only [logPoleWeightDisc, ψ₁]
    ring
  have hcan' := hcan.twist isOpen_ball hPd
  rw [← hw] at hcan'
  set F : ℂ → ℂ := 𝔻.indicator (fun z ↦ g z * Complex.exp (-P z)) with hF_def
  have hFeq : EqOn (fun z ↦ g z * Complex.exp (-P z)) F 𝔻 := fun z hz ↦
    (indicator_of_mem hz (fun z ↦ g z * Complex.exp (-P z))).symm
  have hcanF := t6_isCanonicalSol_congr isOpen_ball hcan' hFeq
  have hψ₁ : ContDiffOn ℝ 2 ψ₁ 𝔻 :=
    hψ₀.sub (contDiffOn_const.mul ((t6_contDiffOn_re hPd).of_le (by simp)))
  have hlap₁ : ∀ z ∈ 𝔻, lap ψ₁ z = lap ψ₀ z := fun z hz ↦ t6_lap_sub_re hψ₀ hPd hz
  -- smoothness and support of the twisted data
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ Complex.exp (-P z)) 𝔻 :=
    (((hPd.contDiffOn isOpen_ball).restrict_scalars ℝ).neg).cexp
  have hsupp : Function.support F ⊆ L := by
    intro z hz
    rw [hF_def, support_indicator] at hz
    refine hgL z hz.1 fun h0 ↦ hz.2 ?_
    simp [h0]
  have htL : tsupport F ⊆ L := closure_minimal hsupp hL.isClosed
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball ((hg.mul hexp).congr fun z hz ↦
      (hFeq hz).symm) (htL.trans hLD)
  have hFc : HasCompactSupport F := hL.of_isClosed_subset (isClosed_tsupport _) htL
  have hprem₁ : ∀ z ∈ 𝔻, ‖F z‖ * Real.exp (-logPoleWeightDisc ψ₁ S z / 2) ≤
      B * min ((1 - ‖z‖) * lap ψ₁ z) (1 / (1 - ‖z‖)) := by
    intro z hz
    rw [hlap₁ z hz, ← hFeq hz, hw]
    have e : ‖g z * Complex.exp (-P z)‖ *
        Real.exp (-(logPoleWeightDisc ψ₀ S z - 2 * (P z).re) / 2) =
        ‖g z‖ * Real.exp (-logPoleWeightDisc ψ₀ S z / 2) := by
      rw [norm_mul, Complex.norm_exp, neg_re, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [e]
    exact hprem z hz
  have hGa := hCG ψ₁ S hSD hψ₁ (fun z hz ↦ (hlap₁ z hz) ▸ hlap z hz) F _ B hFs hFc
    (htL.trans hLD) hprem₁ hcanF
  filter_upwards [hGa, ae_restrict_mem measurableSet_ball] with z hz hzD hza
  set s := supPseudo (logPoleWeightDisc ψ₁ S) z with hs_def
  have hsup : s ≤ φ a + K + Cj := by
    rw [hs_def]
    unfold supPseudo
    have : Nonempty {ζ : ℂ // ζ ∈ 𝔻 ∧ pseudoHyp z ζ < 1 / 2} :=
      ⟨⟨z, hzD, by rw [pseudoHyp_self]; norm_num⟩⟩
    refine ciSup_le fun ζ ↦ ?_
    have hζD := ζ.2.1
    have hzζ := ζ.2.2
    have haζ : pseudoHyp a ζ < 5 / 8 := by
      have := pseudoHyp_triangle ha hzD hζD
      linarith
    have h1 := hle ζ hζD
    have h2 := hPb ζ hζD haζ
    rw [hw]
    rw [abs_le] at h2
    linarith [h2.1]
  have hPz := hPb z hzD (by linarith)
  rw [abs_le] at hPz
  have hE : (P z).re + s / 2 - φ z / 2 ≤ K + Cj / 2 := by linarith [hPz.1]
  have hX0 : 0 ≤ ‖u z * Complex.exp (-P z)‖ * Real.exp (-s / 2) := by positivity
  have heq : ‖u z‖ * Real.exp (-φ z / 2) =
      (‖u z * Complex.exp (-P z)‖ * Real.exp (-s / 2)) *
        Real.exp ((P z).re + s / 2 - φ z / 2) := by
    rw [norm_mul, Complex.norm_exp, neg_re, mul_assoc, mul_assoc, ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  calc (‖u z * Complex.exp (-P z)‖ * Real.exp (-s / 2)) * Real.exp ((P z).re + s / 2 - φ z / 2)
      ≤ (CG * B) * Real.exp (K + Cj / 2) :=
        mul_le_mul hz (Real.exp_le_exp.2 hE) (by positivity) (hX0.trans hz)
    _ = CG * Real.exp K * B * Real.exp (Cj / 2) := by rw [Real.exp_add]; ring

end BOC
