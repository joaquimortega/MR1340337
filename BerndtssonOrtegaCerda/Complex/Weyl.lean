import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.Pompeiu

/-!
# M06 — Weyl's lemma for `∂̄` and an L² removable-singularity theorem

See `blueprint/M06_Weyl.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Auxiliary integrability facts -/

/-- A function locally integrable on `Ω`, times a continuous compactly supported function whose
support lies in `Ω`, is integrable. -/
lemma integrable_mul_of_locallyIntegrableOn {Ω : Set ℂ} {u φ : ℂ → ℂ}
    (hu : LocallyIntegrableOn u Ω) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) : Integrable (fun z ↦ u z * φ z) := by
  have hK : IsCompact (tsupport φ) := hc.isCompact
  have h1 : IntegrableOn u (tsupport φ) := hu.integrableOn_compact_subset hs hK
  have h2 : IntegrableOn (fun z ↦ u z * φ z) (tsupport φ) := h1.mul_continuousOn hφ.continuousOn hK
  exact h2.integrable_of_forall_notMem_eq_zero
    (fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz])

/-- The `∂̄` of a smooth test function on `Ω`, multiplied by `u ∈ L¹_loc(Ω)`, is integrable. -/
lemma integrable_mul_dbar_of_locallyIntegrableOn {Ω : Set ℂ} {u α : ℂ → ℂ}
    (hu : LocallyIntegrableOn u Ω) (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ Ω) : Integrable (fun z ↦ u z * dbar α z) :=
  integrable_mul_of_locallyIntegrableOn hu (continuous_dbar hα) (hasCompactSupport_dbar hc)
    ((tsupport_dbar_subset α).trans hs)

lemma contDiff_one_of_top {α : ℂ → ℂ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) : ContDiff ℝ 1 α :=
  hα.of_le (by exact_mod_cast le_top)

/-! ### Weyl's lemma: the local step -/

/-- **Local Weyl lemma.**  If `∫ u ∂̄α = 0` for all test functions `α` on `Ω` and
`closedBall a R ⊆ Ω`, then `u` agrees a.e. on `ball a (R/2)` with the holomorphic function
`C[u ∂̄χ]`, where `χ` is a cut-off equal to `1` on `closedBall a (R/2)`. -/
lemma weyl_local {Ω : Set ℂ} {u : ℂ → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h : ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = 0)
    {a : ℂ} {R : ℝ} (hR : 0 < R) (hball : closedBall a R ⊆ Ω) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball a (R / 2)) ∧
      ∀ᵐ z ∂(volume.restrict (ball a (R / 2))), u z = H z := by
  -- the cut-off `χ`
  let φ : ContDiffBump a := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  set χ : ℂ → ℂ := fun z ↦ ((φ z : ℝ) : ℂ) with hχdef
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hχ1 : ContDiff ℝ 1 χ := contDiff_one_of_top hχs
  have hχc : HasCompactSupport χ := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχt : tsupport χ ⊆ closedBall a R := by
    have : tsupport χ ⊆ tsupport φ := tsupport_comp_subset Complex.ofReal_zero _
    rw [φ.tsupport_eq] at this
    exact this
  have hχ_one : ∀ z ∈ closedBall a (R / 2), χ z = 1 := fun z hz ↦ by
    simp [χ, φ.one_of_mem_closedBall hz]
  have hdχ_zero : ∀ z ∈ ball a (R / 2), dbar χ z = 0 := by
    intro z hz
    have : χ =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hχ_one y (ball_subset_closedBall hy)
    rw [dbar_congr this]
    simp [dbar]
  have hsub : ball a (R / 2) ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
  -- the function `g = u ∂̄χ` and `H = C[g]`
  set g : ℂ → ℂ := fun z ↦ u z * dbar χ z with hg
  have hgi : Integrable g :=
    integrable_mul_dbar_of_locallyIntegrableOn hu hχ1 hχc (hχt.trans hball)
  have hgc : HasCompactSupport g := (hasCompactSupport_dbar hχc).mul_left
  have hgt : tsupport g ⊆ (ball a (R / 2))ᶜ := by
    refine closure_minimal ?_ isOpen_ball.isClosed_compl
    intro z hz hzb
    apply hz
    simp [g, hdχ_zero z hzb]
  set H := cauchyTransform g with hHdef
  have hH : DifferentiableOn ℂ H (ball a (R / 2)) :=
    differentiableOn_cauchyTransform hgi hgc isOpen_ball
      (Set.subset_compl_iff_disjoint_right.mp hgt)
  refine ⟨H, hH, ?_⟩
  -- a.e. equality via the fundamental lemma of the calculus of variations
  have hloc : LocallyIntegrableOn (fun z ↦ u z - H z) (ball a (R / 2)) :=
    (hu.mono_set hsub).sub (hH.continuousOn.locallyIntegrableOn measurableSet_ball)
  have key := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [key] with z hz hzb
    exact sub_eq_zero.mp (hz hzb)
  intro ψ hψ hψc hψs
  set β : ℂ → ℂ := fun z ↦ ((ψ z : ℝ) : ℂ) with hβdef
  have hβs : ContDiff ℝ (⊤ : ℕ∞) β := Complex.ofRealCLM.contDiff.comp hψ
  have hβ1 := contDiff_one_of_top hβs
  have hβc : HasCompactSupport β := hψc.comp_left Complex.ofReal_zero
  have hβt : tsupport β ⊆ ball a (R / 2) :=
    (tsupport_comp_subset Complex.ofReal_zero ψ).trans hψs
  set B := cauchyTransform β with hBdef
  have hBs : ContDiff ℝ (⊤ : ℕ∞) B := contDiff_cauchyTransform hβs hβc
  have hdB : ∀ z, dbar B z = β z := dbar_cauchyTransform hβs hβc
  -- the test function `χ B`
  set α : ℂ → ℂ := fun z ↦ χ z * B z with hαdef
  have hαs : ContDiff ℝ (⊤ : ℕ∞) α := hχs.mul hBs
  have hαc : HasCompactSupport α := hχc.mul_right
  have hαt : tsupport α ⊆ Ω := (tsupport_mul_subset_left).trans (hχt.trans hball)
  have h0 := h α hαs hαc hαt
  have hdα : ∀ z, dbar α z = dbar χ z * B z + β z := by
    intro z
    rw [dbar_mul (hχ1.differentiable one_ne_zero z)
      ((contDiff_one_of_top hBs).differentiable one_ne_zero z), hdB]
    congr 1
    by_cases hz : β z = 0
    · simp [hz]
    · have : z ∈ ball a (R / 2) := hβt (subset_tsupport _ hz)
      rw [hχ_one z (ball_subset_closedBall this), one_mul]
  -- integrability
  have i_udα := integrable_mul_dbar_of_locallyIntegrableOn hu (contDiff_one_of_top hαs) hαc hαt
  have i_uβ : Integrable (fun z ↦ u z * β z) :=
    integrable_mul_of_locallyIntegrableOn hu hβ1.continuous hβc (hβt.trans hsub)
  have hgB : (fun z ↦ g z * B z) = fun z ↦ u z * dbar α z - u z * β z := by
    ext z; rw [hdα]; simp only [g]; ring
  have i_gB : Integrable (fun z ↦ g z * B z) := by
    rw [hgB]; exact i_udα.sub i_uβ
  have i_Hβ : Integrable (fun z ↦ H z * β z) :=
    integrable_mul_of_tsupport_subset isOpen_ball hH.continuousOn hβ1.continuous hβc hβt
  -- the identity
  have e1 : ∫ z, u z * dbar α z = (∫ z, g z * B z) + ∫ z, u z * β z := by
    rw [← integral_add i_gB i_uβ]
    congr 1
    ext z
    rw [hdα]; simp only [g]; ring
  have e2 : ∫ z, g z * B z = -∫ z, H z * β z := by
    have := integral_mul_cauchyTransform_comm hgi hβ1.continuous hβc
    rw [← hHdef, ← hBdef] at this
    have e : ∫ z, H z * β z = ∫ z, β z * H z := by congr 1; ext z; ring
    rw [e, this, neg_neg]
  have e3 : (fun x ↦ ψ x • (u x - H x)) = fun x ↦ u x * β x - H x * β x := by
    ext x; simp only [β, Complex.real_smul]; ring
  rw [e1, e2] at h0
  show ∫ x, ψ x • (u x - H x) = 0
  rw [e3, integral_sub i_uβ i_Hβ]
  linear_combination h0

theorem weyl_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h : ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ᵐ z ∂(volume.restrict Ω), u z = H z := by
  -- local holomorphic representatives
  have hloc : ∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball x r) ∧
      ∀ᵐ z ∂(volume.restrict (ball x r)), u z = H z := by
    intro x hx
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
    obtain ⟨H, hH, hae⟩ := weyl_local hu h (half_pos hR)
      ((closedBall_subset_ball (half_lt_self hR)).trans hRΩ)
    exact ⟨R / 2 / 2, by positivity, (ball_subset_ball (by linarith)).trans hRΩ, H, hH, hae⟩
  choose! r hr hrΩ H hH hae using hloc
  -- two local representatives agree on the overlap of their balls
  have hagree : ∀ x ∈ Ω, ∀ y ∈ ball x (r x), H y y = H x y := by
    intro x hx y hy
    have hyΩ : y ∈ Ω := hrΩ x hx hy
    have hV : IsOpen (ball x (r x) ∩ ball y (r y)) := isOpen_ball.inter isOpen_ball
    have hyV : y ∈ ball x (r x) ∩ ball y (r y) := ⟨hy, mem_ball_self (hr y hyΩ)⟩
    have e1 : H x =ᵐ[volume.restrict (ball x (r x) ∩ ball y (r y))] H y := by
      have a1 := ae_restrict_of_ae_restrict_of_subset
        (inter_subset_left (s := ball x (r x)) (t := ball y (r y))) (hae x hx)
      have a2 := ae_restrict_of_ae_restrict_of_subset
        (inter_subset_right (s := ball x (r x)) (t := ball y (r y))) (hae y hyΩ)
      filter_upwards [a1, a2] with z h1 h2
      rw [← h1, ← h2]
    have := Measure.eqOn_open_of_ae_eq e1 hV ((hH x hx).continuousOn.mono inter_subset_left)
      ((hH y hyΩ).continuousOn.mono inter_subset_right)
    exact (this hyV).symm
  refine ⟨fun x ↦ H x x, ?_, ?_⟩
  · intro x hx
    have hd : DifferentiableAt ℂ (H x) x := (hH x hx).differentiableAt (ball_mem_nhds x (hr x hx))
    have heq : (fun y ↦ H y y) =ᶠ[𝓝 x] H x := by
      filter_upwards [ball_mem_nhds x (hr x hx)] with y hy using hagree x hx y hy
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt
  · obtain ⟨T, hTΩ, hTc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (f := fun x ↦ ball x (r x)) (s := Ω)
      (fun x hx ↦ mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x hx)))
    refine ae_restrict_of_ae_restrict_of_subset hcover ?_
    rw [ae_restrict_biUnion_iff _ hTc]
    intro x hxT
    have hx := hTΩ hxT
    filter_upwards [hae x hx, ae_restrict_mem measurableSet_ball] with z hz hzb
    rw [hz]
    exact (hagree x hx z hzb).symm

theorem IsWeakDbarSol.exists_holomorphic {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (h : IsWeakDbarSol Ω u 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ᵐ z ∂(volume.restrict Ω), u z = H z :=
  weyl_dbar hΩ h.1 (fun α hα hc hs ↦ by rw [h.2.2 α hα hc hs]; simp)

theorem IsWeakDbarSol.sub {Ω : Set ℂ} {u₁ u₂ g₁ g₂ : ℂ → ℂ} (h₁ : IsWeakDbarSol Ω u₁ g₁)
    (h₂ : IsWeakDbarSol Ω u₂ g₂) : IsWeakDbarSol Ω (u₁ - u₂) (g₁ - g₂) := by
  obtain ⟨hu1, hg1, h1⟩ := h₁
  obtain ⟨hu2, hg2, h2⟩ := h₂
  refine ⟨hu1.sub hu2, hg1.sub hg2, fun α hα hc hs ↦ ?_⟩
  have hα1 := contDiff_one_of_top hα
  have i1 := integrable_mul_dbar_of_locallyIntegrableOn hu1 hα1 hc hs
  have i2 := integrable_mul_dbar_of_locallyIntegrableOn hu2 hα1 hc hs
  have j1 := integrable_mul_of_locallyIntegrableOn hg1 hα1.continuous hc hs
  have j2 := integrable_mul_of_locallyIntegrableOn hg2 hα1.continuous hc hs
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub i1 i2, integral_sub j1 j2, h1 α hα hc hs, h2 α hα hc hs]
  ring

theorem IsWeakDbarSol.mono {Ω Ω' : Set ℂ} {u g : ℂ → ℂ} (h : IsWeakDbarSol Ω u g)
    (hΩ : Ω' ⊆ Ω) : IsWeakDbarSol Ω' u g :=
  ⟨h.1.mono_set hΩ, h.2.1.mono_set hΩ, fun α hα hc hs ↦ h.2.2 α hα hc (hs.trans hΩ)⟩

/-- Change the right-hand side on `Ω` (it only matters there). -/
theorem IsWeakDbarSol.congr {Ω : Set ℂ} (hΩ : IsOpen Ω) {u g g' : ℂ → ℂ}
    (h : IsWeakDbarSol Ω u g) (hg : Set.EqOn g g' Ω) : IsWeakDbarSol Ω u g' := by
  refine ⟨h.1, h.2.1.congr (ae_restrict_of_forall_mem hΩ.measurableSet hg),
    fun α hα hc hs ↦ ?_⟩
  rw [h.2.2 α hα hc hs]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ Ω
  · simp only [hg hz]
  · have : α z = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hs h))
    simp [this]

theorem differentiableOn_of_isWeakDbarSol_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hc : ContinuousOn u Ω) (h : IsWeakDbarSol Ω u 0) : DifferentiableOn ℂ u Ω := by
  obtain ⟨H, hH, hae⟩ := h.exists_holomorphic hΩ
  have heq := Measure.eqOn_open_of_ae_eq hae hΩ hc hH.continuousOn
  exact hH.congr (fun z hz ↦ heq hz)

theorem removable_of_lintegral_div_normSq {u : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : DifferentiableOn ℂ u (Metric.ball a R \ {a}))
    (hL2 : ∫⁻ z in Metric.ball a R, ENNReal.ofReal (‖u z‖ ^ 2 / ‖z - a‖ ^ 2) < ∞) :
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U (Metric.ball a R) ∧ U a = 0 ∧
      ∀ z ∈ Metric.ball a R \ {a}, U z = u z := by
  sorry

end BOC
