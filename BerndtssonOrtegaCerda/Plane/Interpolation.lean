import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Geometry.Separated
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Potential.DensityTransfer
import BerndtssonOrtegaCerda.Plane.InterpolationAux

/-!
# M13 — Theorem 1(a): thin ⇒ interpolating in `F²_φ(ℂ)`

See `blueprint/M13_InterpolationPlane.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- The interpolation weight `ψ = φ + ∑_{w ∈ Γ} w_ρ(z − w)`. -/
def interpWeight (φ : ℂ → ℝ) (Γ : Set ℂ) (a b : ℝ) (z : ℂ) : ℝ :=
  φ z + ∑' w : Γ, wFun a b (z - w)

theorem interpWeight_spec {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) (hΓ : IsSeparated Γ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) :
    ContDiffOn ℝ 2 (interpWeight φ Γ a b) Γᶜ ∧
    (∀ z ∉ Γ, lap (interpWeight φ Γ a b) z = lap φ z - Real.pi * kernelSum a b Γ z) ∧
    (∀ z ∉ Γ, interpWeight φ Γ a b z ≤ φ z) ∧
    (∃ C₁ : ℝ, ∀ w ∈ Γ, ∀ z ∈ Metric.ball w ε₀, z ≠ w →
      |interpWeight φ Γ a b z - φ z - Real.log (‖z - w‖ ^ 2)| ≤ C₁) ∧
    (∃ C₂ : ℝ, ∀ z, (∀ w ∈ Γ, ε₀ / 2 ≤ ‖z - w‖) → φ z - C₂ ≤ interpWeight φ Γ a b z) := by
  have hT := hΓ.contDiffOn_tsum_wFun ha hab
  have hopen : IsOpen Γᶜ := hΓ.isClosed.isOpen_compl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hφ.contDiff.contDiffOn.add (hT.of_le (by simp))
  · intro z hz
    have hTz : ContDiffAt ℝ 2 (fun x ↦ ∑' w : Γ, wFun a b (x - w)) z :=
      (hT.contDiffAt (hopen.mem_nhds hz)).of_le (by simp)
    change lap (fun x ↦ φ x + ∑' w : Γ, wFun a b (x - w)) z = _
    rw [lap_add hφ.contDiff.contDiffAt hTz, hΓ.lap_tsum_wFun ha hab hz]
    ring
  · intro z hz
    have := tsum_wFun_sub_nonpos (Γ := Γ) ha hab hz
    simp only [interpWeight]
    linarith
  · obtain ⟨C₁, hC₁⟩ := hΓ.exists_abs_tsum_wFun_sub_log_le ha hab hε₀ hsep
    refine ⟨C₁, fun w hw z hz hzw ↦ ?_⟩
    have := hC₁ w hw z hz hzw
    simp only [interpWeight]
    convert this using 2
    ring
  · obtain ⟨C₂, hC₂⟩ := hΓ.exists_tsum_wFun_ge ha hab (half_pos hε₀)
    refine ⟨C₂, fun z hz ↦ ?_⟩
    have := hC₂ z hz
    simp only [interpWeight]
    linarith

/-- Steps 1–2: a smooth interpolant with controlled `∂̄`. -/
theorem exists_smooth_interpolant {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1 / 2)
    (hsep : ∀ v ∈ Γ, ∀ w ∈ Γ, v ≠ w → 2 * ε₀ ≤ dist v w) :
    ∃ C : ℝ, ∀ c : ℂ → ℂ, ∃ f : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ w ∈ Γ, f w = c w) ∧
      (∀ w ∈ Γ, DifferentiableOn ℂ f (Metric.ball w (ε₀ / 2))) ∧
      (∀ z, dbar f z ≠ 0 → ∃ w ∈ Γ, ε₀ / 2 ≤ ‖z - w‖ ∧ ‖z - w‖ < ε₀) ∧
      fockNormSq φ f ≤ ENNReal.ofReal C * seqNormSq φ Γ c ∧
      ∫⁻ z, ENNReal.ofReal (‖dbar f z‖ ^ 2 * Real.exp (-φ z)) ≤
        ENNReal.ofReal C * seqNormSq φ Γ c := by
  have hΓc : Γ.Countable := (show IsSeparated Γ from ⟨2 * ε₀, by positivity, hsep⟩).countable
  obtain ⟨M, hM⟩ := hφ.lap_bdd
  choose G hGd hG0 hGb using fun w : ℂ ↦
    exists_local_holo_approx (φ := φ) (a := w) (R := ε₀) (R' := 2 * ε₀) (M := M) hε₀
      (by linarith) hφ.contDiff.contDiffOn
      (fun z _ ↦ by rw [abs_of_nonneg (hφ.lap_nonneg z)]; exact hM z)
  obtain ⟨χc, hχs, hχ1, hχ0, hχb, Cχ, hCχ⟩ := exists_cutoff hε₀
  set K := 16 * M * ε₀ * (2 * ε₀)
  set D := (1 + Cχ ^ 2) * Real.exp K with hD_def
  have hD : 0 ≤ D := by positivity
  have hfar : ∀ z, (∀ w ∈ Γ, z ∉ ball w ε₀) → ∀ w ∈ Γ, 3 * ε₀ / 4 ≤ ‖z - w‖ := by
    intro z hz w hw
    have := hz w hw
    rw [mem_ball, dist_eq_norm, not_lt] at this
    linarith
  refine ⟨D * (Real.pi * ε₀ ^ 2), fun c ↦ ⟨glue Γ χc G c, contDiff_glue hε₀ hsep hχs hχ0 hGd,
    fun w hw ↦ glue_apply_of_mem hε₀ hsep hχ1 hχ0 hG0 hw,
    fun w hw ↦ differentiableOn_glue hε₀ hsep hχ1 hχ0 hGd hw,
    fun z hz ↦ dbar_glue_ne_zero hε₀ hsep hχ1 hχ0 hGd hz, ?_, ?_⟩⟩
  · unfold fockNormSq seqNormSq
    refine lintegral_le_of_forall_ball hΓc hε₀.le hD
      (fun z ↦ ‖glue Γ χc G c z‖ ^ 2 * Real.exp (-φ z)) (fun w ↦ ‖c w‖ ^ 2 * Real.exp (-φ w))
      ?_ ?_
    · intro z hz
      simp [glue_eq_zero_of_far hχ0 (hfar z hz)]
    · intro w hw z hz
      refine (glue_bound hε₀ hsep hχ0 hχb hGb hw hz).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hD_def]
      nlinarith [Real.exp_pos K, sq_nonneg Cχ]
  · unfold seqNormSq
    refine lintegral_le_of_forall_ball hΓc hε₀.le hD
      (fun z ↦ ‖dbar (glue Γ χc G c) z‖ ^ 2 * Real.exp (-φ z))
      (fun w ↦ ‖c w‖ ^ 2 * Real.exp (-φ w)) ?_ ?_
    · intro z hz
      by_cases h0 : dbar (glue Γ χc G c) z = 0
      · simp [h0]
      · exfalso
        obtain ⟨w, hw, -, hzw⟩ := dbar_glue_ne_zero hε₀ hsep hχ1 hχ0 hGd h0
        exact hz w hw (by rw [mem_ball, dist_eq_norm]; exact hzw)
    · intro w hw z hz
      refine (dbar_glue_bound hε₀ hsep hχs hχ0 hCχ hGd hGb hw hz).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hD_def]
      nlinarith [Real.exp_pos K, sq_nonneg Cχ]

/-- **Theorem 1(a).** -/
theorem theorem1a (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThin φ Γ) : IsInterpolating φ Γ := by
  sorry

end BOC
