import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Plane.InterpolationAux
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Disc.Ohsawa
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Local

/-!
# M18(a) — auxiliary lemmas for Theorem 3(a)

See `blueprint/M18_Theorem3.md`, part (a).  Disc analogues of `Plane/InterpolationAux.lean`:

* small geometric facts about pseudo-hyperbolic discs;
* finite sums over pseudo-hyperbolically separated sets;
* the interpolation weight `ψ = φ + ∑_{w ∈ Γ} wFn p b (φ_w z)`: smoothness off `Γ`, invariant
  Laplacian, sign, and the two-sided bounds near and away from `Γ`;
* gluing the local interpolants `c(w) e^{G_w}` with the cut-offs `χ(φ_w z)`;
* integration over unions of pseudo-hyperbolic discs;
* removability at the points of `Γ` and the norm of the final interpolant.

All names carry the prefix `t3a_`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## Geometric helpers -/

theorem t3a_continuousOn_pseudoHyp {w : ℂ} (hw : w ∈ 𝔻) : ContinuousOn (pseudoHyp w) 𝔻 :=
  (differentiableOn_mobius hw).continuousOn.norm

theorem t3a_isOpen_pseudoBall {w : ℂ} (hw : w ∈ 𝔻) (s : ℝ) :
    IsOpen {z ∈ 𝔻 | pseudoHyp w z < s} :=
  (t3a_continuousOn_pseudoHyp hw).isOpen_inter_preimage isOpen_ball isOpen_Iio

theorem t3a_pseudoBall_mem_nhds {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻) {s : ℝ}
    (hzs : pseudoHyp w z < s) : {y ∈ 𝔻 | pseudoHyp w y < s} ∈ 𝓝 z :=
  (t3a_isOpen_pseudoBall hw s).mem_nhds ⟨hz, hzs⟩

theorem t3a_mobius_eq_zero_iff {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻) :
    mobius w z = 0 ↔ z = w := by
  unfold mobius
  rw [div_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h.symm
    · exact absurd h (one_sub_conj_mul_ne_zero_of_mem hw hz)
  · intro h; exact Or.inl h.symm

theorem t3a_mobius_ne_zero {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻) (hzw : z ≠ w) :
    mobius w z ≠ 0 :=
  fun h ↦ hzw ((t3a_mobius_eq_zero_iff hw hz).1 h)

/-- `|φ_w(z)| ≤ |z − w| / (1 − |w|)`. -/
theorem t3a_norm_mobius_le {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻) :
    ‖mobius w z‖ ≤ ‖z - w‖ / (1 - ‖w‖) := by
  have hw1 := norm_lt_one_of_mem_disc hw
  have hz1 := norm_lt_one_of_mem_disc hz
  have hpos : 0 < 1 - ‖w‖ := by linarith
  have h1 := one_sub_mul_le_norm_one_sub_conj_mul w z
  have h2 : 1 - ‖w‖ ≤ ‖1 - conj w * z‖ := by
    have : ‖w‖ * ‖z‖ ≤ ‖w‖ := mul_le_of_le_one_right (norm_nonneg w) hz1.le
    linarith
  unfold mobius
  rw [norm_div, norm_sub_rev w z]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hpos h2

/-- `|φ_w'(z)| ≤ 1 / (1 − |z|²)`. -/
theorem t3a_norm_deriv_mobius_le {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻) :
    ‖deriv (mobius w) z‖ ≤ 1 / (1 - ‖z‖ ^ 2) := by
  rw [norm_deriv_mobius hw hz]
  have := one_sub_normSq_pos hz
  gcongr
  linarith [sq_nonneg ‖mobius w z‖]

theorem t3a_volume_pseudoBall_le {w : ℂ} (hw : w ∈ 𝔻) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    volume {z ∈ 𝔻 | pseudoHyp w z < r} ≤
      ENNReal.ofReal (Real.pi * (r / (1 - r)) ^ 2 * (1 - ‖w‖ ^ 2) ^ 2) := by
  have hw2 := one_sub_normSq_pos hw
  have hr1' : 0 < 1 - r := by linarith
  refine (measure_mono (pseudoBall_subset_ball hw hr hr1)).trans ?_
  rw [volume_ball_complex _ (by positivity)]
  apply le_of_eq
  congr 1
  field_simp

/-- The other points of a `2ε₀`-separated set are at pseudo-distance `> 2ε₀ − r` from any point
of the pseudo-disc of radius `r` around `w`. -/
theorem t3a_lt_pseudoHyp_of_sep {Γ : Set ℂ} (hΓD : Γ ⊆ 𝔻) {ε₀ : ℝ}
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w)
    {w w' : ℂ} (hw : w ∈ Γ) (hw' : w' ∈ Γ) (hne : w' ≠ w) {z : ℂ} (hz : z ∈ 𝔻) {r : ℝ}
    (hzr : pseudoHyp w z < r) : 2 * ε₀ - r < pseudoHyp w' z := by
  have hd := hsep w' hw' w hw hne
  have ht := pseudoHyp_triangle (hΓD hw') hz (hΓD hw)
  rw [pseudoHyp_comm z w] at ht
  linarith

/-! ## Finite sums over pseudo-hyperbolically separated sets -/

/-- A sum over `Γ` whose nonzero terms at `z` all come from the pseudo-disc of radius `R` around
`z` is the finite sum over that pseudo-disc. -/
theorem t3a_tsum_eq_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {R : ℝ} (hR1 : R < 1) {z : ℂ} (hz : z ∈ 𝔻) (g : ℂ → E)
    (hg : ∀ w ∈ Γ, g w ≠ 0 → pseudoHyp z w < R) :
    ∑' w : Γ, g w = ∑ w ∈ (hΓ.finite_pseudoBall hR1 z hz).toFinset, g w := by
  rw [tsum_subtype Γ g, tsum_eq_sum (s := (hΓ.finite_pseudoBall hR1 z hz).toFinset)]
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

/-- Local finiteness: near `z₀ ∈ 𝔻`, a sum over `Γ` of functions `F w` supported (in `𝔻`) in the
pseudo-disc of radius `R < 1` around `w` is a fixed finite sum. -/
theorem t3a_eventually_tsum_eq_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {R : ℝ} (hR1 : R < 1) (F : ℂ → ℂ → E)
    (hF : ∀ w ∈ Γ, ∀ z ∈ 𝔻, F w z ≠ 0 → pseudoHyp w z < R) {z₀ : ℂ} (hz₀ : z₀ ∈ 𝔻) :
    ∃ S : Finset ℂ, (↑S ⊆ Γ) ∧
      ∀ᶠ z in 𝓝 z₀, ∑' w : Γ, F w z = ∑ w ∈ S, F w z := by
  set η : ℝ := (1 - R) / 2 with hη_def
  have hη : 0 < η := by rw [hη_def]; linarith
  have hRη : R + η < 1 := by rw [hη_def]; linarith
  set S := (hΓ.finite_pseudoBall hRη z₀ hz₀).toFinset
  refine ⟨S, fun w hw ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hw
    exact hw.1
  filter_upwards [t3a_pseudoBall_mem_nhds hz₀ hz₀ (by rw [pseudoHyp_self]; exact hη)] with z hz
  obtain ⟨hzD, hzη⟩ := hz
  rw [tsum_subtype Γ (fun w ↦ F w z), tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Set.Finite.mem_toFinset] at hw
    exact Set.indicator_of_mem hw.1 _
  · intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    by_cases hwΓ : w ∈ Γ
    · rw [Set.indicator_of_mem hwΓ]
      by_contra hne
      apply hw
      refine ⟨hwΓ, ?_⟩
      have h1 := hF w hwΓ z hzD hne
      have ht := pseudoHyp_triangle hz₀ hzD (hΓ.1 hwΓ)
      rw [pseudoHyp_comm z w] at ht
      linarith
    · exact Set.indicator_of_notMem hwΓ _

/-- A sum over `Γ` whose terms vanish off the finite set `S ⊆ Γ` is the finite sum over `S`. -/
theorem t3a_tsum_eq_sum_of_vanish {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {Γ : Set ℂ} {S : Finset ℂ} (hS : ↑S ⊆ Γ) (g : ℂ → E) (hg : ∀ w ∈ Γ, w ∉ S → g w = 0) :
    ∑' w : Γ, g w = ∑ w ∈ S, g w := by
  rw [tsum_subtype Γ g, tsum_eq_sum (s := S)]
  · exact Finset.sum_congr rfl fun w hw ↦ Set.indicator_of_mem (hS hw) _
  · intro w hw
    by_cases hwΓ : w ∈ Γ
    · rw [Set.indicator_of_mem hwΓ]; exact hg w hwΓ hw
    · exact Set.indicator_of_notMem hwΓ _

/-- Local finiteness, with the finite set containing the pseudo-disc of radius `R` around `z₀`. -/
theorem t3a_eventually_tsum_eq_sum' {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ) {R : ℝ} (hR1 : R < 1) (F : ℂ → ℂ → E)
    (hF : ∀ w ∈ Γ, ∀ z ∈ 𝔻, F w z ≠ 0 → pseudoHyp w z < R) {z₀ : ℂ} (hz₀ : z₀ ∈ 𝔻) :
    ∃ S : Finset ℂ, (↑S ⊆ Γ) ∧ (∀ w ∈ Γ, pseudoHyp z₀ w < R → w ∈ S) ∧
      ∀ᶠ z in 𝓝 z₀, ∑' w : Γ, F w z = ∑ w ∈ S, F w z := by
  set η : ℝ := (1 - R) / 2 with hη_def
  have hη : 0 < η := by rw [hη_def]; linarith
  have hRη : R + η < 1 := by rw [hη_def]; linarith
  set S := (hΓ.finite_pseudoBall hRη z₀ hz₀).toFinset
  have hSΓ : ↑S ⊆ Γ := fun w hw ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hw
    exact hw.1
  refine ⟨S, hSΓ, fun w hw hwR ↦ ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨hw, by linarith⟩
  filter_upwards [t3a_pseudoBall_mem_nhds hz₀ hz₀ (by rw [pseudoHyp_self]; exact hη)] with z hz
  obtain ⟨hzD, hzη⟩ := hz
  refine t3a_tsum_eq_sum_of_vanish hSΓ (fun w ↦ F w z) fun w hwΓ hw ↦ ?_
  by_contra hne
  apply hw
  rw [Set.Finite.mem_toFinset]
  refine ⟨hwΓ, ?_⟩
  have h1 := hF w hwΓ z hzD hne
  have ht := pseudoHyp_triangle hz₀ hzD (hΓ.1 hwΓ)
  rw [pseudoHyp_comm z w] at ht
  linarith

/-! ## The interpolation weight -/

section Weight

variable {p : ℝ → ℝ} {b : ℝ}

/-- The interpolation weight `ψ = φ + ∑_{w ∈ Γ} wFn p b (φ_w z)` (M17.3). -/
def t3a_weight (φ : ℂ → ℝ) (Γ : Set ℂ) (p : ℝ → ℝ) (b : ℝ) (z : ℂ) : ℝ :=
  φ z + ∑' w : Γ, wFn p b (mobius w z)

theorem t3a_lap_wFn (hp : IsProfile p b) {ζ : ℂ} (hζ : ζ ≠ 0) :
    lap (wFn p b) ζ = -p (‖ζ‖ ^ 2) := by
  have hn : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) ζ := (contDiff_norm_sq ℝ).contDiffAt
  have h1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (‖w‖ ^ 2)) ζ :=
    (Real.contDiffAt_log.2 (by positivity)).comp ζ hn
  have h2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ sFn p b (‖w‖ ^ 2)) ζ :=
    (hp.contDiff_sFn.contDiffAt.of_le (by simp)).comp ζ hn
  show lap (fun w ↦ Real.log (‖w‖ ^ 2) + sFn p b (‖w‖ ^ 2)) ζ = _
  rw [lap_add h1 h2, lap_log_normSq hζ, zero_add]
  exact hp.lap_sFn_normSq ζ

theorem t3a_pseudoHyp_lt_of_wFn_ne_zero (hp : IsProfile p b) {w z : ℂ}
    (h : wFn p b (mobius w z) ≠ 0) : pseudoHyp w z < Real.sqrt b := by
  by_contra h'
  apply h
  apply hp.wFn_eq_zero
  calc b = Real.sqrt b ^ 2 := (Real.sq_sqrt hp.pos.le).symm
    _ ≤ ‖mobius w z‖ ^ 2 := by gcongr; exact not_lt.1 h'

theorem t3a_contDiffAt_wFn_mobius (hp : IsProfile p b) {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻)
    (hzw : z ≠ w) : ContDiffAt ℝ 2 (fun y ↦ wFn p b (mobius w y)) z := by
  have h1 : ContDiffAt ℝ 2 (wFn p b) (mobius w z) :=
    (hp.contDiffOn_wFn.contDiffAt (isOpen_compl_singleton.mem_nhds
      (t3a_mobius_ne_zero hw hz hzw))).of_le (by simp)
  exact h1.comp z (contDiffAt_mobius hw hz)

theorem t3a_invLap_wFn_mobius (hp : IsProfile p b) {w z : ℂ} (hw : w ∈ 𝔻) (hz : z ∈ 𝔻)
    (hzw : z ≠ w) :
    invLap (fun y ↦ wFn p b (mobius w y)) z =
      -((1 - ‖mobius w z‖ ^ 2) ^ 2 * p (‖mobius w z‖ ^ 2)) := by
  have h1 : ContDiffAt ℝ 2 (wFn p b) (mobius w z) :=
    (hp.contDiffOn_wFn.contDiffAt (isOpen_compl_singleton.mem_nhds
      (t3a_mobius_ne_zero hw hz hzw))).of_le (by simp)
  change invLap (wFn p b ∘ mobius w) z = _
  rw [invLap_comp_mobius hw hz h1, invLap, t3a_lap_wFn hp (t3a_mobius_ne_zero hw hz hzw)]
  ring

theorem t3a_sqrt_lt_one (hb1 : b < 1) : Real.sqrt b < 1 := by
  rw [Real.sqrt_lt' one_pos]; simpa using hb1

/-- The singular part, near a point of `𝔻 ∖ Γ`, is a fixed finite sum. -/
theorem t3a_eventually_tsum_wFn (hp : IsProfile p b) (hb1 : b < 1) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {z₀ : ℂ} (hz₀ : z₀ ∈ 𝔻) :
    ∃ S : Finset ℂ, (↑S ⊆ Γ) ∧ (∀ w ∈ Γ, pseudoHyp z₀ w < Real.sqrt b → w ∈ S) ∧
      ∀ᶠ z in 𝓝 z₀, ∑' w : Γ, wFn p b (mobius w z) = ∑ w ∈ S, wFn p b (mobius w z) :=
  t3a_eventually_tsum_eq_sum' hΓ (t3a_sqrt_lt_one hb1) (fun w z ↦ wFn p b (mobius w z))
    (fun _ _ _ _ h ↦ t3a_pseudoHyp_lt_of_wFn_ne_zero hp h) hz₀

theorem t3a_contDiffOn_tsum_wFn (hp : IsProfile p b) (hb1 : b < 1) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) :
    ContDiffOn ℝ 2 (fun z ↦ ∑' w : Γ, wFn p b (mobius w z)) (𝔻 \ Γ) := by
  intro z₀ hz₀
  obtain ⟨S, hSΓ, -, hev⟩ := t3a_eventually_tsum_wFn hp hb1 hΓ hz₀.1
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
  refine ContDiffAt.sum fun w hw ↦ t3a_contDiffAt_wFn_mobius hp (hΓ.1 (hSΓ hw)) hz₀.1 ?_
  rintro rfl
  exact hz₀.2 (hSΓ hw)

theorem t3a_invLap_tsum_wFn (hp : IsProfile p b) (hb1 : b < 1) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {z₀ : ℂ} (hz₀ : z₀ ∈ 𝔻 \ Γ) :
    invLap (fun z ↦ ∑' w : Γ, wFn p b (mobius w z)) z₀ =
      -∑' w : Γ, (1 - ‖mobius w z₀‖ ^ 2) ^ 2 * p (‖mobius w z₀‖ ^ 2) := by
  obtain ⟨S, hSΓ, hSmem, hev⟩ := t3a_eventually_tsum_wFn hp hb1 hΓ hz₀.1
  have hne : ∀ w ∈ S, z₀ ≠ w := by
    rintro w hw rfl
    exact hz₀.2 (hSΓ hw)
  have hvan : ∀ w ∈ Γ, w ∉ S → (1 - ‖mobius w z₀‖ ^ 2) ^ 2 * p (‖mobius w z₀‖ ^ 2) = 0 := by
    intro w hwΓ hwS
    have h1 : Real.sqrt b ≤ pseudoHyp w z₀ := by
      by_contra h
      exact hwS (hSmem w hwΓ (by rw [pseudoHyp_comm]; exact not_le.1 h))
    rw [hp.vanish _ (by
      calc b = Real.sqrt b ^ 2 := (Real.sq_sqrt hp.pos.le).symm
        _ ≤ ‖mobius w z₀‖ ^ 2 := by gcongr; exact h1), mul_zero]
  rw [t3a_tsum_eq_sum_of_vanish hSΓ _ hvan, invLap, lap_congr hev,
    lap_finset_sum S (fun w z ↦ wFn p b (mobius w z))
      fun w hw ↦ t3a_contDiffAt_wFn_mobius hp (hΓ.1 (hSΓ hw)) hz₀.1 (hne w hw),
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have := t3a_invLap_wFn_mobius hp (hΓ.1 (hSΓ hw)) hz₀.1 (hne w hw)
  rw [invLap] at this
  exact this

theorem t3a_tsum_wFn_nonpos (hp : IsProfile p b) {Γ : Set ℂ} (hΓD : Γ ⊆ 𝔻) {z : ℂ}
    (hz : z ∈ 𝔻 \ Γ) : ∑' w : Γ, wFn p b (mobius w z) ≤ 0 := by
  refine tsum_nonpos fun w ↦ hp.wFn_nonpos (t3a_mobius_ne_zero (hΓD w.2) hz.1 ?_)
  rintro h
  exact hz.2 (h ▸ w.2)

/-- Property (v): away from `Γ` the singular part is bounded below. -/
theorem t3a_exists_tsum_wFn_ge (hp : IsProfile p b) (hb1 : b < 1) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ z ∈ 𝔻, (∀ w ∈ Γ, η ≤ pseudoHyp w z) →
      -C ≤ ∑' w : Γ, wFn p b (mobius w z) := by
  obtain ⟨CW, hCW⟩ := hp.exists_wFn_ge hη
  have hR1 := t3a_sqrt_lt_one hb1
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le hR1
  refine ⟨N * |CW|, fun z hz hfar ↦ ?_⟩
  rw [t3a_tsum_eq_sum hΓ hR1 hz (fun w ↦ wFn p b (mobius w z)) fun w _ h ↦ by
    rw [pseudoHyp_comm]; exact t3a_pseudoHyp_lt_of_wFn_ne_zero hp h]
  set S := (hΓ.finite_pseudoBall hR1 z hz).toFinset
  have hb := abs_finset_sum_le_card_mul S (fun w ↦ wFn p b (mobius w z)) (C := |CW|) ?_
  · have hc : (S.card : ℝ) ≤ N := by
      rw [← Set.ncard_eq_toFinset_card _ (hΓ.finite_pseudoBall hR1 z hz)]
      exact_mod_cast hN z hz
    have := mul_le_mul_of_nonneg_right hc (abs_nonneg CW)
    linarith [neg_abs_le (∑ w ∈ S, wFn p b (mobius w z))]
  · intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    have h1 := hCW (mobius w z) (hfar w hw.1)
    have h2 := hp.wFn_nonpos (z := mobius w z) (by
      intro h0
      have := hfar w hw.1
      rw [pseudoHyp, h0, norm_zero] at this
      linarith)
    rw [abs_of_nonpos h2]
    linarith [le_abs_self CW]

/-- Property (ii) of the paper: near `w₀ ∈ Γ` the singular part is `log |φ_{w₀}(z)|²` up to a
bounded error. -/
theorem t3a_exists_abs_tsum_wFn_sub_log_le (hp : IsProfile p b) (hb1 : b < 1) {Γ : Set ℂ}
    (hΓ : IsDiskSeparated Γ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ pseudoHyp v w) :
    ∃ C₁ : ℝ, ∀ w₀ ∈ Γ, ∀ z ∈ 𝔻, pseudoHyp w₀ z < ε₀ → z ≠ w₀ →
      |∑' w : Γ, wFn p b (mobius w z) - Real.log (‖mobius w₀ z‖ ^ 2)| ≤ C₁ := by
  obtain ⟨CS, hCS⟩ := hp.exists_abs_sFn_le 1
  obtain ⟨CW, hCW⟩ := hp.exists_wFn_ge hε₀
  set R : ℝ := max (Real.sqrt b) ε₀ with hR_def
  have hR1 : R < 1 := max_lt (t3a_sqrt_lt_one hb1) hε₀1
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le hR1
  refine ⟨CS + N * |CW|, fun w₀ hw₀ z hz hzw₀ hzw ↦ ?_⟩
  rw [t3a_tsum_eq_sum hΓ hR1 hz (fun w ↦ wFn p b (mobius w z)) fun w _ h ↦ by
    rw [pseudoHyp_comm]
    exact (t3a_pseudoHyp_lt_of_wFn_ne_zero hp h).trans_le (le_max_left _ _)]
  set S := (hΓ.finite_pseudoBall hR1 z hz).toFinset with hS
  have hw₀S : w₀ ∈ S := by
    rw [hS, Set.Finite.mem_toFinset]
    refine ⟨hw₀, ?_⟩
    rw [pseudoHyp_comm]
    exact hzw₀.trans_le (le_max_right _ _)
  rw [← Finset.add_sum_erase S _ hw₀S]
  have hown : wFn p b (mobius w₀ z) =
      Real.log (‖mobius w₀ z‖ ^ 2) + sFn p b (‖mobius w₀ z‖ ^ 2) := rfl
  have hS1 : |sFn p b (‖mobius w₀ z‖ ^ 2)| ≤ CS := by
    apply hCS
    refine ⟨by positivity, ?_⟩
    have := pseudoHyp_lt_one (hΓ.1 hw₀) hz
    rw [pseudoHyp] at this
    nlinarith [norm_nonneg (mobius w₀ z)]
  have hrest := abs_finset_sum_le_card_mul (S.erase w₀) (fun w ↦ wFn p b (mobius w z))
    (C := |CW|) ?_
  · have hc : ((S.erase w₀).card : ℝ) ≤ N := by
      have h1 : (S.erase w₀).card ≤ S.card := Finset.card_erase_le
      have h2 : S.card ≤ N := by
        rw [hS, ← Set.ncard_eq_toFinset_card _ (hΓ.finite_pseudoBall hR1 z hz)]
        exact hN z hz
      exact_mod_cast h1.trans h2
    have := mul_le_mul_of_nonneg_right hc (abs_nonneg CW)
    rw [hown]
    have e : Real.log (‖mobius w₀ z‖ ^ 2) + sFn p b (‖mobius w₀ z‖ ^ 2) +
        ∑ w ∈ S.erase w₀, wFn p b (mobius w z) - Real.log (‖mobius w₀ z‖ ^ 2) =
        sFn p b (‖mobius w₀ z‖ ^ 2) + ∑ w ∈ S.erase w₀, wFn p b (mobius w z) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  · intro w hw
    rw [Finset.mem_erase] at hw
    obtain ⟨hww₀, hw⟩ := hw
    rw [hS, Set.Finite.mem_toFinset] at hw
    have hfar : ε₀ ≤ pseudoHyp w z := by
      have := t3a_lt_pseudoHyp_of_sep hΓ.1 hsep hw₀ hw.1 hww₀ hz hzw₀
      linarith
    have h1 := hCW (mobius w z) hfar
    have h2 := hp.wFn_nonpos (z := mobius w z) (by
      intro h0
      rw [pseudoHyp, h0, norm_zero] at hfar
      linarith)
    rw [abs_of_nonpos h2]
    linarith [le_abs_self CW]

end Weight

/-- `K̃ = (1 − t)² p(t)` for the disc profile, `t = |ζ|² < 1`. -/
theorem t3a_discKernel_eq {t₁ t₂ t₃ t₄ : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    discKernel t₁ t₂ t₃ t₄ ζ = (1 - ‖ζ‖ ^ 2) ^ 2 * discProfile t₁ t₂ t₃ t₄ (‖ζ‖ ^ 2) := by
  have h1 : 1 - ‖ζ‖ ^ 2 ≠ 0 := by
    have : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
    linarith
  unfold discKernel discProfile
  rcases eq_or_ne (discConst t₁ t₂ t₃ t₄) 0 with h | h
  · simp [h]
  · field_simp

end BOC
