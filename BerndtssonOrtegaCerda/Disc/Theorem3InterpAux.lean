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

end BOC
