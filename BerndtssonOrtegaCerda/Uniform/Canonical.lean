import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Dbar.Duality

/-!
# M20 (infrastructure) — canonical solutions, removability, twisting, normal families

See `blueprint/M20_Uniform.md`, §2.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Auxiliary lemmas for weak solutions -/

/-- A weak solution can be changed on a null subset of the open set `Ω`. -/
theorem c4_isWeakDbarSol_congr_ae {Ω : Set ℂ} (hΩ : IsOpen Ω) {u v g : ℂ → ℂ}
    (h : IsWeakDbarSol Ω u g) (huv : u =ᵐ[volume.restrict Ω] v) : IsWeakDbarSol Ω v g := by
  refine ⟨h.1.congr huv, h.2.1, fun α hα hc hs ↦ ?_⟩
  rw [← h.2.2 α hα hc hs]
  refine integral_congr_ae ?_
  have h' : ∀ᵐ z, z ∈ Ω → u z = v z := (ae_restrict_iff' hΩ.measurableSet).1 huv
  filter_upwards [h'] with z hz
  by_cases hzΩ : z ∈ Ω
  · rw [hz hzΩ]
  · have : dbar α z = 0 := dbar_eq_zero_of_notMem_tsupport (fun h ↦ hzΩ (hs h))
    simp [this]

/-- **Gluing** weak solutions on two open sets (via a smooth cut-off). -/
theorem c4_isWeakDbarSol_union {V W : Set ℂ} (hV : IsOpen V) (hW : IsOpen W) {u g : ℂ → ℂ}
    (hu : LocallyIntegrableOn u (V ∪ W)) (hg : LocallyIntegrableOn g (V ∪ W))
    (h₁ : IsWeakDbarSol V u g) (h₂ : IsWeakDbarSol W u g) : IsWeakDbarSol (V ∪ W) u g := by
  refine ⟨hu, hg, fun α hα hc hs ↦ ?_⟩
  have hK : IsCompact (tsupport α) := hc
  have hC : IsCompact (tsupport α \ W) := hK.diff hW
  have hCV : tsupport α \ W ⊆ V := fun z hz ↦ (hs hz.1).resolve_right hz.2
  obtain ⟨O, hOo, hCO, hOV⟩ := normal_exists_closure_subset hC.isClosed hV hCV
  obtain ⟨O', hO'o, hCO', hO'O⟩ := normal_exists_closure_subset hC.isClosed hOo hCO
  have hdisj : Disjoint Oᶜ (closure O') := disjoint_compl_left_iff_subset.mpr hO'O
  obtain ⟨χ, hχs, -, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := (⊤ : ℕ∞)) hOo.isClosed_compl isClosed_closure hdisj
  set χc : ℂ → ℂ := fun z ↦ (χ z : ℂ) with hχcdef
  have hχcs : ContDiff ℝ (⊤ : ℕ∞) χc := ofRealCLM.contDiff.comp hχs
  set α₁ : ℂ → ℂ := fun z ↦ χc z * α z with hα₁def
  set α₂ : ℂ → ℂ := fun z ↦ (1 - χc z) * α z with hα₂def
  have hα₁ : ContDiff ℝ (⊤ : ℕ∞) α₁ := hχcs.mul hα
  have hα₂ : ContDiff ℝ (⊤ : ℕ∞) α₂ := (contDiff_const.sub hχcs).mul hα
  have hα₁c : HasCompactSupport α₁ := hc.mul_left
  have hα₂c : HasCompactSupport α₂ := hc.mul_left
  have hs₁ : tsupport α₁ ⊆ V := by
    refine (tsupport_mul_subset_left (f := χc) (g := α)).trans ((closure_mono ?_).trans hOV)
    intro z hz
    by_contra hzO
    apply hz
    simp [χc, (hχ0 z).1 hzO]
  have hs₂ : tsupport α₂ ⊆ W := by
    have hsub : Function.support α₂ ⊆ tsupport α ∩ O'ᶜ := by
      intro z hz
      refine ⟨subset_tsupport _ (fun h ↦ hz (by simp [α₂, h])), fun hzO' ↦ hz ?_⟩
      have : χ z = 1 := (hχ1 z).1 (subset_closure hzO')
      simp [α₂, χc, this]
    refine (closure_minimal hsub ((isClosed_tsupport _).inter hO'o.isClosed_compl)).trans ?_
    rintro z ⟨hzK, hzO'⟩
    by_contra hzW
    exact hzO' (hCO' ⟨hzK, hzW⟩)
  have hsum : ∀ z, α₁ z + α₂ z = α z := fun z ↦ by simp only [α₁, α₂]; ring
  have hdsum : ∀ z, dbar α z = dbar α₁ z + dbar α₂ z := by
    intro z
    have e : α = fun w ↦ α₁ w + α₂ w := funext fun w ↦ (hsum w).symm
    rw [e, dbar_add ((contDiff_one_of_top hα₁).differentiable one_ne_zero z)
      ((contDiff_one_of_top hα₂).differentiable one_ne_zero z)]
  have i₁ := integrable_mul_dbar_of_locallyIntegrableOn h₁.1 (contDiff_one_of_top hα₁) hα₁c hs₁
  have i₂ := integrable_mul_dbar_of_locallyIntegrableOn h₂.1 (contDiff_one_of_top hα₂) hα₂c hs₂
  have j₁ := integrable_mul_of_locallyIntegrableOn h₁.2.1 hα₁.continuous hα₁c hs₁
  have j₂ := integrable_mul_of_locallyIntegrableOn h₂.2.1 hα₂.continuous hα₂c hs₂
  calc ∫ z, u z * dbar α z = ∫ z, (u z * dbar α₁ z + u z * dbar α₂ z) := by
        congr 1; ext z; rw [hdsum]; ring
    _ = (∫ z, u z * dbar α₁ z) + ∫ z, u z * dbar α₂ z := integral_add i₁ i₂
    _ = -((∫ z, g z * α₁ z) + ∫ z, g z * α₂ z) := by
        rw [h₁.2.2 α₁ hα₁ hα₁c hs₁, h₂.2.2 α₂ hα₂ hα₂c hs₂]; ring
    _ = -∫ z, g z * α z := by
        rw [← integral_add j₁ j₂]
        congr 2; ext z; rw [← hsum z]; ring

/-- **Existence of the canonical solution.** Any solution in `L²(Ω, e^{-ψ})` can be projected onto
the orthogonal complement of the holomorphic `L²` functions; the result is the canonical solution,
with smaller norm.  (`e^{-ψ}` bounded below on compact subsets of `Ω` makes `L²(Ω, e^{-ψ}) ⊆ L²_loc`,
so that the holomorphic subspace is closed.) -/
theorem exists_canonicalSol {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : Measurable ψ)
    (hloc : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ z ∈ K, c ≤ Real.exp (-ψ z))
    {U f : ℂ → ℂ} (hU : IsWeakDbarSol Ω U f) (hUm : AEStronglyMeasurable U (volume.restrict Ω))
    (hfin : (∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z))) < ∞) :
    ∃ u : ℂ → ℂ, IsCanonicalSol Ω ψ u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z))) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) := by
  sorry

/-- **Removability of finitely many points for the weak `∂̄`-equation** when the right-hand side
vanishes near them and the solution is `L²` against `|z - s|^{-2}` there. -/
theorem IsWeakDbarSol.of_diff_finset {Ω : Set ℂ} (hΩ : IsOpen Ω) {S : Finset ℂ} {U f : ℂ → ℂ}
    (h : IsWeakDbarSol (Ω \ ↑S) U f) (hU : LocallyIntegrableOn U Ω)
    (hf : LocallyIntegrableOn f Ω)
    (hS : ∀ s ∈ S, s ∈ Ω → ∃ r > 0, (∀ z ∈ Metric.ball s r, f z = 0) ∧
      (∫⁻ z in Metric.ball s r, ENNReal.ofReal (‖U z‖ ^ 2 / ‖z - s‖ ^ 2)) < ∞) :
    IsWeakDbarSol Ω U f := by
  classical
  -- local step: `U` solves the equation on a small disc around each `s ∈ S ∩ Ω`
  have hloc : ∀ s ∈ S, s ∈ Ω → ∃ ρ > 0, ball s ρ ⊆ Ω ∧ IsWeakDbarSol (ball s ρ) U f := by
    intro s hsS hsΩ
    obtain ⟨r, hr, hf0, hint⟩ := hS s hsS hsΩ
    have hO : IsOpen (Ω ∩ (↑(S.erase s) : Set ℂ)ᶜ ∩ ball s r) :=
      (hΩ.inter (S.erase s).finite_toSet.isClosed.isOpen_compl).inter isOpen_ball
    have hsO : s ∈ Ω ∩ (↑(S.erase s) : Set ℂ)ᶜ ∩ ball s r :=
      ⟨⟨hsΩ, by simp⟩, mem_ball_self hr⟩
    obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO s hsO
    refine ⟨ρ, hρ, fun z hz ↦ (hρO hz).1.1, ?_⟩
    have hρr : ball s ρ ⊆ ball s r := fun z hz ↦ (hρO hz).2
    have hpunct : ball s ρ \ {s} ⊆ Ω \ ↑S := by
      rintro z ⟨hz, hzs⟩
      refine ⟨(hρO hz).1.1, fun hzS ↦ (hρO hz).1.2 ?_⟩
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_singleton_iff]
      exact ⟨hzS, hzs⟩
    have hopen : IsOpen (ball s ρ \ {s}) := isOpen_ball.sdiff isClosed_singleton
    have h0 : IsWeakDbarSol (ball s ρ \ {s}) U 0 :=
      (h.mono hpunct).congr hopen (fun z hz ↦ hf0 z (hρr hz.1))
    obtain ⟨H, hH, hae⟩ := h0.exists_holomorphic hopen
    have hset : volume.restrict (ball s ρ \ {s}) = volume.restrict (ball s ρ) :=
      Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton s))
    have hae' : ∀ᵐ z ∂(volume.restrict (ball s ρ)), U z = H z := by rwa [← hset]
    have hHint : (∫⁻ z in ball s ρ, ENNReal.ofReal (‖H z‖ ^ 2 / ‖z - s‖ ^ 2)) < ∞ := by
      calc (∫⁻ z in ball s ρ, ENNReal.ofReal (‖H z‖ ^ 2 / ‖z - s‖ ^ 2))
          = ∫⁻ z in ball s ρ, ENNReal.ofReal (‖U z‖ ^ 2 / ‖z - s‖ ^ 2) :=
            lintegral_congr_ae (by filter_upwards [hae'] with z hz; rw [hz])
        _ ≤ ∫⁻ z in ball s r, ENNReal.ofReal (‖U z‖ ^ 2 / ‖z - s‖ ^ 2) := lintegral_mono_set hρr
        _ < ∞ := hint
    obtain ⟨H', hH'd, -, hH'eq⟩ := removable_of_lintegral_div_normSq hρ hH hHint
    have hae'' : H' =ᵐ[volume.restrict (ball s ρ)] U := by
      rw [← hset]
      filter_upwards [hae, ae_restrict_mem hopen.measurableSet] with z hz hzm
      rw [hz, hH'eq z hzm]
    have hH'sol : IsWeakDbarSol (ball s ρ) H' f := by
      have h1 := isWeakDbarSol_of_contDiffOn isOpen_ball
        ((hH'd.contDiffOn (n := 1) isOpen_ball).restrict_scalars ℝ)
      refine h1.congr isOpen_ball (fun z hz ↦ ?_)
      rw [dbar_eq_zero_of_differentiableAt (hH'd.differentiableAt (isOpen_ball.mem_nhds hz)),
        hf0 z (hρr hz)]
    exact c4_isWeakDbarSol_congr_ae isOpen_ball hH'sol hae''
  choose! ρ hρ hρΩ hρsol using hloc
  -- gluing, one point at a time
  have hopen : ∀ T : Finset ℂ, IsOpen (Ω \ (↑S \ ↑T)) := fun T ↦
    hΩ.sdiff (S.finite_toSet.sdiff).isClosed
  have key : ∀ T : Finset ℂ, IsWeakDbarSol (Ω \ (↑S \ ↑T)) U f := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using h
    | insert s T _ ih =>
      by_cases hs : s ∈ S ∧ s ∈ Ω
      · have hsub : Ω \ (↑S \ ↑(insert s T)) ⊆ (Ω \ (↑S \ ↑T)) ∪ ball s (ρ s) := by
          rintro z ⟨hzΩ, hz⟩
          by_cases hzs : z = s
          · subst hzs; exact Or.inr (mem_ball_self (hρ z hs.1 hs.2))
          · refine Or.inl ⟨hzΩ, fun ⟨hzS, hzT⟩ ↦ hz ⟨hzS, ?_⟩⟩
            simp only [Finset.coe_insert, mem_insert_iff, not_or]
            exact ⟨hzs, hzT⟩
        have hUn : (Ω \ (↑S \ ↑T)) ∪ ball s (ρ s) ⊆ Ω :=
          union_subset sdiff_subset (hρΩ s hs.1 hs.2)
        exact (c4_isWeakDbarSol_union (hopen T) isOpen_ball (hU.mono_set hUn) (hf.mono_set hUn)
          ih (hρsol s hs.1 hs.2)).mono hsub
      · refine ih.mono ?_
        rintro z ⟨hzΩ, hz⟩
        refine ⟨hzΩ, fun ⟨hzS, hzT⟩ ↦ hz ⟨hzS, ?_⟩⟩
        simp only [Finset.coe_insert, mem_insert_iff]
        by_cases hzs : z = s
        · exact absurd ⟨hzs ▸ hzS, hzs ▸ hzΩ⟩ hs
        · exact fun h' ↦ h'.elim hzs hzT
  simpa using key S

/-- **Twisting by `e^{-P}`** (paper, p. 125: "`v = u e^{-H/2}` is the canonical solution …"): if `u`
is the canonical solution of `∂̄u = f` for the weight `ψ` and `P` is holomorphic on `Ω`, then
`u e^{-P}` is the canonical solution of `∂̄v = f e^{-P}` for the weight `ψ - 2 Re P`. -/
theorem IsCanonicalSol.twist {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} {u f P : ℂ → ℂ}
    (h : IsCanonicalSol Ω ψ u f) (hP : DifferentiableOn ℂ P Ω) :
    IsCanonicalSol Ω (fun z ↦ ψ z - 2 * (P z).re) (fun z ↦ u z * Complex.exp (-P z))
      (fun z ↦ f z * Complex.exp (-P z)) := by
  obtain ⟨hsol, hum, hfin, horth⟩ := h
  set E : ℂ → ℂ := fun z ↦ Complex.exp (-P z) with hEdef
  have hEd : DifferentiableOn ℂ E Ω := hP.neg.cexp
  have hEc : ContinuousOn E Ω := hEd.continuousOn
  have hEs : ContDiffOn ℝ (⊤ : ℕ∞) E Ω :=
    (hEd.contDiffOn (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hΩ).restrict_scalars ℝ
  -- the norm identity `|e^{-P}|² e^{-(ψ - 2 Re P)} = e^{-ψ}`
  have hnorm : ∀ z, ‖E z‖ ^ 2 * Real.exp (-(ψ z - 2 * (P z).re)) = Real.exp (-ψ z) := by
    intro z
    rw [hEdef, Complex.norm_exp, Complex.neg_re, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the weak equation
    refine ⟨hsol.1.mul_continuousOn hEc hΩ.isLocallyClosed,
      hsol.2.1.mul_continuousOn hEc hΩ.isLocallyClosed, fun α hα hc hs ↦ ?_⟩
    set β : ℂ → ℂ := fun z ↦ E z * α z with hβdef
    have hβs : tsupport β ⊆ tsupport α := tsupport_mul_subset_right
    have hβ : ContDiff ℝ (⊤ : ℕ∞) β :=
      contDiff_of_contDiffOn_of_tsupport_subset hΩ (hEs.mul hα.contDiffOn) (hβs.trans hs)
    have hβc : HasCompactSupport β := hc.mul_left
    have key := hsol.2.2 β hβ hβc (hβs.trans hs)
    have hdβ : ∀ z, dbar β z = E z * dbar α z := by
      intro z
      by_cases hz : z ∈ Ω
      · have h1 : DifferentiableAt ℂ E z := hEd.differentiableAt (hΩ.mem_nhds hz)
        have h2 : DifferentiableAt ℝ α z :=
          (hα.differentiable (by simp)) z
        rw [hβdef, dbar_mul (h1.restrictScalars ℝ) h2, dbar_eq_zero_of_differentiableAt h1]
        ring
      · have hzα : z ∉ tsupport α := fun h' ↦ hz (hs h')
        rw [dbar_eq_zero_of_notMem_tsupport hzα,
          dbar_eq_zero_of_notMem_tsupport (fun h' ↦ hzα (hβs h'))]
        ring
    calc ∫ z, u z * E z * dbar α z = ∫ z, u z * dbar β z := by
          congr 1; ext z; rw [hdβ]; ring
      _ = -∫ z, f z * β z := key
      _ = -∫ z, f z * E z * α z := by
          congr 2; ext z; simp only [hβdef]; ring
  · exact hum.mul (hEc.aestronglyMeasurable hΩ.measurableSet)
  · calc (∫⁻ z in Ω, ENNReal.ofReal (‖u z * E z‖ ^ 2 * Real.exp (-(ψ z - 2 * (P z).re))))
        = ∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z)) := by
          congr 1; ext z; rw [norm_mul, mul_pow, mul_assoc, hnorm]
      _ < ∞ := hfin
  · intro H hH hHfin
    set H' : ℂ → ℂ := fun z ↦ H z * Complex.exp (P z) with hH'def
    have hH'd : DifferentiableOn ℂ H' Ω := hH.mul hP.cexp
    have hH'fin : (∫⁻ z in Ω, ENNReal.ofReal (‖H' z‖ ^ 2 * Real.exp (-ψ z))) < ∞ := by
      calc (∫⁻ z in Ω, ENNReal.ofReal (‖H' z‖ ^ 2 * Real.exp (-ψ z)))
          = ∫⁻ z in Ω, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-(ψ z - 2 * (P z).re))) := by
            congr 1; ext z
            rw [hH'def, norm_mul, Complex.norm_exp, mul_pow, mul_assoc, ← Real.exp_nat_mul,
              ← Real.exp_add]
            congr 3; push_cast; ring
        _ < ∞ := hHfin
    have h0 := horth H' hH'd hH'fin
    rw [← h0]
    congr 1; ext z
    simp only [hH'def, map_mul, ← Complex.exp_conj, Complex.ofReal_exp]
    have : Complex.exp (-P z) * Complex.exp (((-(ψ z - 2 * (P z).re) : ℝ) : ℂ)) =
        Complex.exp (conj (P z)) * Complex.exp (((-ψ z : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp; ring
      · simp
    linear_combination (u z * conj (H z)) * this

/-- **Normal families** (Montel): a family of holomorphic functions on `U` bounded by a continuous
function has, along any non-trivial filter, a holomorphic cluster point (pointwise), with the same
bound. -/
theorem exists_holomorphic_clusterPt {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ}
    (hU : IsOpen U) {F : ι → ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) U) {M : ℂ → ℝ}
    (hM : ContinuousOn M U) (hFM : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M z) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ (∀ z ∈ U, ‖H z‖ ≤ M z) ∧
      ∀ z ∈ U, ∀ ε > 0, ∃ᶠ i in l, ‖F i z - H z‖ < ε := by
  sorry

end BOC
