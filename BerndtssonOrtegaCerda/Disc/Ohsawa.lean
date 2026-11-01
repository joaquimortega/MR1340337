import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Dbar.Duality
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Disc.Geometry

/-!
# M16 — Theorem E (Ohsawa's L²-estimate in the disc) and its proof from the Appendix

See `blueprint/M16_Ohsawa.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Auxiliary facts about `φ₀ = -log(1 - |z|²)` -/

/-- `t ↦ -log(1 - t)`, the radial profile of `φ₀`. -/
theorem ohsawa_contDiffAt_negLog {t : ℝ} (ht : t ≠ 1) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ -Real.log (1 - s)) t :=
  ((Real.contDiffAt_log.2 (sub_ne_zero.2 ht.symm)).comp t
    (contDiffAt_const.sub contDiffAt_id)).neg

theorem ohsawa_deriv_negLog {t : ℝ} (ht : t ≠ 1) :
    deriv (fun s : ℝ ↦ -Real.log (1 - s)) t = (1 - t)⁻¹ := by
  have hne : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
  have h : deriv (fun s : ℝ ↦ -Real.log (1 - s)) t = -(-1 / (1 - t)) :=
    (((hasDerivAt_id t).const_sub 1).log hne).neg.deriv
  rw [h]
  field_simp

theorem ohsawa_deriv_deriv_negLog {t : ℝ} (ht : t ≠ 1) :
    deriv (deriv (fun s : ℝ ↦ -Real.log (1 - s))) t = ((1 - t)⁻¹) ^ 2 := by
  have hne : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
  have hev : deriv (fun s : ℝ ↦ -Real.log (1 - s)) =ᶠ[𝓝 t] fun s ↦ (1 - s)⁻¹ :=
    (eventually_ne_nhds ht).mono fun s hs ↦ ohsawa_deriv_negLog hs
  rw [hev.deriv_eq]
  have h : deriv (fun s : ℝ ↦ (1 - s)⁻¹) t = - -1 / (1 - t) ^ 2 :=
    ((hasDerivAt_id t).const_sub 1).inv hne |>.deriv
  rw [h]
  field_simp

/-- `φ₀ = -log(1 - |z|²)` is smooth on the disc. -/
theorem ohsawa_contDiffAt_phi0 {z : ℂ} (hz : z ∈ 𝔻) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ -Real.log (1 - ‖w‖ ^ 2)) z := by
  have h1 : ‖z‖ ^ 2 ≠ 1 := by
    have : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  exact ContDiffAt.comp (g := fun s : ℝ ↦ -Real.log (1 - s)) (f := fun w : ℂ ↦ ‖w‖ ^ 2) z
    (ohsawa_contDiffAt_negLog h1) (contDiff_norm_sq ℝ).contDiffAt

/-- `lap φ₀ = (1 - |z|²)⁻²` (same content as M15's `lap_neg_log_one_sub_normSq`). -/
theorem ohsawa_lap_phi0 {z : ℂ} (hz : z ∈ 𝔻) :
    lap (fun w : ℂ ↦ -Real.log (1 - ‖w‖ ^ 2)) z = ((1 - ‖z‖ ^ 2)⁻¹) ^ 2 := by
  have h1 : ‖z‖ ^ 2 ≠ 1 := by
    have : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  have h := lap_comp_normSq (F := fun s : ℝ ↦ -Real.log (1 - s)) (ohsawa_contDiffAt_negLog h1)
  rw [h, ohsawa_deriv_negLog h1, ohsawa_deriv_deriv_negLog h1]
  have hne : 1 - ‖z‖ ^ 2 ≠ 0 := sub_ne_zero.2 h1.symm
  field_simp
  ring

/-- `|a - b|² ≤ (1 + 2/δ)|a|² + (1 + δ/2)|b|²`. -/
theorem ohsawa_norm_sub_sq_le {δ : ℝ} (hδ : 0 < δ) (a b : ℂ) :
    ‖a - b‖ ^ 2 ≤ (1 + 2 / δ) * ‖a‖ ^ 2 + (1 + δ / 2) * ‖b‖ ^ 2 := by
  have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 2 / δ * ‖a‖ ^ 2 + δ / 2 * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ =
      2 / δ * (‖a‖ - δ / 2 * ‖b‖) ^ 2 := by
    field_simp
    ring
  have h4 : 0 ≤ 2 / δ * (‖a‖ - δ / 2 * ‖b‖) ^ 2 := by positivity
  nlinarith

theorem ohsawa_apriori {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ 𝔻) {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) (hδψ : ∀ z ∈ Ω, δ ≤ invLap ψ z)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    δ / 2 * ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2) ≤
      (1 + 2 / δ) * ∫ z, ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z) := by
  sorry

theorem ohsawa_on {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ 𝔻) {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) (hδψ : ∀ z ∈ Ω, δ ≤ invLap ψ z)
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hfin : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol Ω U g := by
  sorry

/-- **Theorem E** (Ohsawa), for `C²` weights. -/
theorem theoremE {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ 𝔻)
    (hδψ : ∀ z ∈ 𝔻, δ ≤ invLap ψ z) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict 𝔻))
    (hfin : ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in 𝔻, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol 𝔻 U g := by
  sorry

end BOC
