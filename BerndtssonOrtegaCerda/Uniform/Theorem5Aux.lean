import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Plane.Interpolation
import BerndtssonOrtegaCerda.Plane.Averaged

/-!
# M20(a) — auxiliary lemmas for Theorem 5

See `blueprint/M20_Uniform.md`, §3.

* The weight `ψ_S = logPoleWeight ψ₀ S` attached to a finite `S ⊆ Γ`, with
  `ψ₀ = φ + ∑_{w ∈ S} sFun a b (|z - w|²)`: smoothness, Laplacian, and the bounds that are uniform
  in `S`.
* Taylor polynomials, harmonicity of `Re P`, and the twisted application of Theorem F.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## The weight `ψ_S` -/

section Weight

variable {a b : ℝ}

/-- The smooth part `ψ₀ = φ + ∑_{w ∈ S} sFun a b (|z − w|²)` of the weight `ψ_S`. -/
def t5Psi0 (φ : ℂ → ℝ) (a b : ℝ) (S : Finset ℂ) (z : ℂ) : ℝ :=
  φ z + ∑ w ∈ S, sFun a b (‖z - w‖ ^ 2)

/-- `ψ_S = φ + ∑_{w ∈ S} wFun a b (z − w)`, at every point (also at the poles). -/
theorem t5_logPoleWeight_eq (φ : ℂ → ℝ) (a b : ℝ) (S : Finset ℂ) (z : ℂ) :
    logPoleWeight (t5Psi0 φ a b S) S z = φ z + ∑ w ∈ S, wFun a b (z - w) := by
  simp only [logPoleWeight, t5Psi0, wFun, wFn, sFun]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- `ψ_S` is the interpolation weight of Theorem 1(a) for the finite set `S`. -/
theorem t5_logPoleWeight_eq_interpWeight (φ : ℂ → ℝ) (a b : ℝ) (S : Finset ℂ) :
    logPoleWeight (t5Psi0 φ a b S) S = interpWeight φ ↑S a b := by
  funext z
  rw [t5_logPoleWeight_eq, interpWeight, Finset.tsum_subtype' S (fun w ↦ wFun a b (z - w))]

theorem t5_contDiff_sFun_sub (ha : 0 < a) (hab : a < b) (w : ℂ) :
    ContDiff ℝ 2 (fun x : ℂ ↦ sFun a b (‖x - w‖ ^ 2)) :=
  ((contDiff_sFun ha hab).of_le (by simp)).comp
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))

theorem t5_contDiff_psi0 {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (ha : 0 < a) (hab : a < b)
    (S : Finset ℂ) : ContDiff ℝ 2 (t5Psi0 φ a b S) :=
  hφ.add (ContDiff.sum fun w _ ↦ t5_contDiff_sFun_sub ha hab w)

theorem t5_lap_psi0 {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (ha : 0 < a) (hab : a < b)
    (S : Finset ℂ) (z : ℂ) :
    lap (t5Psi0 φ a b S) z = lap φ z - Real.pi * ∑ w ∈ S, kernel a b (z - w) := by
  change lap (fun x ↦ φ x + ∑ w ∈ S, sFun a b (‖x - w‖ ^ 2)) z = _
  rw [lap_add hφ.contDiffAt (ContDiff.sum fun w _ ↦ t5_contDiff_sFun_sub ha hab w).contDiffAt,
    lap_finset_sum S (fun w x ↦ sFun a b (‖x - w‖ ^ 2))
      fun w _ ↦ (t5_contDiff_sFun_sub ha hab w).contDiffAt,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h := lap_comp_sub (fun x ↦ sFun a b (‖x‖ ^ 2)) w z
  rw [h, lap_sFun_normSq ha hab]
  ring

/-- The finite kernel sum over `S ⊆ Γ` is at most the kernel sum over `Γ`. -/
theorem t5_sum_kernel_le {Γ : Set ℂ} (hΓ : IsSeparated Γ) (ha : 0 < a) (hab : a < b)
    {S : Finset ℂ} (hS : ↑S ⊆ Γ) (z : ℂ) :
    ∑ w ∈ S, kernel a b (z - w) ≤ kernelSum a b Γ z := by
  classical
  rw [hΓ.kernelSum_eq_sum ha hab z]
  set T := (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset with hT
  calc ∑ w ∈ S, kernel a b (z - w) = ∑ w ∈ S ∩ T, kernel a b (z - w) := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun w hwS hwT ↦ ?_
        by_contra hne
        apply hwT
        rw [Finset.mem_inter, hT, Set.Finite.mem_toFinset]
        refine ⟨hwS, hS hwS, ?_⟩
        have := support_kernel_sub_subset ha hab w hne
        rwa [mem_ball, dist_comm] at this
    _ ≤ ∑ w ∈ T, kernel a b (z - w) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun w _ _ ↦ kernel_nonneg ha hab _

/-- `Δψ₀ ≥ δ` everywhere, uniformly in `S`. -/
theorem t5_lap_psi0_ge {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {Γ : Set ℂ} (hΓ : IsSeparated Γ)
    (ha : 0 < a) (hab : a < b) {δ : ℝ} (hker : ∀ z, Real.pi * kernelSum a b Γ z ≤ lap φ z - δ)
    {S : Finset ℂ} (hS : ↑S ⊆ Γ) (z : ℂ) : δ ≤ lap (t5Psi0 φ a b S) z := by
  rw [t5_lap_psi0 hφ ha hab]
  have h1 := t5_sum_kernel_le hΓ ha hab hS z
  have h2 := hker z
  nlinarith [Real.pi_pos]

theorem t5_wFun_zero : wFun a b 0 = sFun a b 0 := by
  simp [wFun, wFn, sFun]

/-- The junk-value-proof upper bound `ψ_S ≤ φ + |sFun a b 0|`, valid at every point. -/
theorem t5_sum_wFun_le (ha : 0 < a) (hab : a < b) (S : Finset ℂ) (z : ℂ) :
    ∑ w ∈ S, wFun a b (z - w) ≤ |sFun a b 0| := by
  classical
  by_cases hz : z ∈ S
  · rw [← Finset.add_sum_erase S _ hz, sub_self, t5_wFun_zero]
    have : ∑ w ∈ S.erase z, wFun a b (z - w) ≤ 0 := Finset.sum_nonpos fun w hw ↦
      wFun_nonpos ha hab (sub_ne_zero.2 (Finset.ne_of_mem_erase hw).symm)
    linarith [le_abs_self (sFun a b 0)]
  · have : ∑ w ∈ S, wFun a b (z - w) ≤ 0 := Finset.sum_nonpos fun w hw ↦
      wFun_nonpos ha hab (sub_ne_zero.2 fun h ↦ hz (h ▸ hw))
    linarith [abs_nonneg (sFun a b 0)]

theorem t5_logPoleWeight_le (φ : ℂ → ℝ) (ha : 0 < a) (hab : a < b) (S : Finset ℂ) (z : ℂ) :
    logPoleWeight (t5Psi0 φ a b S) S z ≤ φ z + |sFun a b 0| := by
  rw [t5_logPoleWeight_eq]
  linarith [t5_sum_wFun_le ha hab S z]

/-- Off `Γ`, the finite sum over `S ⊆ Γ` dominates the full sum over `Γ` (all terms are `≤ 0`). -/
theorem t5_tsum_wFun_le_sum {Γ : Set ℂ} (hΓ : IsSeparated Γ) (ha : 0 < a) (hab : a < b)
    {S : Finset ℂ} (hS : ↑S ⊆ Γ) {z : ℂ} (hz : z ∉ Γ) :
    ∑' w : Γ, wFun a b (z - w) ≤ ∑ w ∈ S, wFun a b (z - w) := by
  classical
  have hsupp : ∀ w ∈ Γ, wFun a b (z - w) ≠ 0 → w ∈ ball z (Real.sqrt b) := by
    intro w _ hw
    have := support_wFun_sub_subset ha hab w hw
    rwa [mem_ball, dist_comm] at this
  rw [hΓ.tsum_eq_sum_of_ne_zero (fun w ↦ wFun a b (z - w)) hsupp]
  set T := (hΓ.finite_inter_ball z (Real.sqrt b)).toFinset with hT
  have hne : ∀ w ∈ Γ, z - w ≠ 0 := fun w hw h ↦ hz (sub_eq_zero.1 h ▸ hw)
  have hmemΓ : ∀ w ∈ T ∪ S, w ∈ Γ := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · rw [hT, Set.Finite.mem_toFinset] at h
      exact h.1
    · exact hS h
  calc ∑ w ∈ T, wFun a b (z - w) = ∑ w ∈ T ∪ S, wFun a b (z - w) := by
        refine Finset.sum_subset Finset.subset_union_left fun w hw hwT ↦ ?_
        by_contra hne0
        exact hwT (by
          rw [hT, Set.Finite.mem_toFinset]
          exact ⟨hmemΓ w hw, hsupp w (hmemΓ w hw) hne0⟩)
    _ ≤ ∑ w ∈ S, wFun a b (z - w) := by
        have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w ↦ -wFun a b (z - w))
          (Finset.subset_union_right (s₁ := T) (s₂ := S))
          (fun w hw _ ↦ neg_nonneg.2 (wFun_nonpos ha hab (hne w (hmemΓ w hw))))
        simp only [Finset.sum_neg_distrib] at h
        linarith

/-- On the annuli (away from `Γ`) the weight `ψ_S` is bounded below by `φ − C₂`, with the
constant `C₂` of the full sequence `Γ` (hence uniform in `S`). -/
theorem t5_logPoleWeight_ge {φ : ℂ → ℝ} {Γ : Set ℂ} (hΓ : IsSeparated Γ) (ha : 0 < a)
    (hab : a < b) {η C₂ : ℝ} (hη : 0 < η)
    (hC₂ : ∀ z, (∀ w ∈ Γ, η ≤ ‖z - w‖) → φ z - C₂ ≤ interpWeight φ Γ a b z)
    {S : Finset ℂ} (hS : ↑S ⊆ Γ) {z : ℂ} (hz : ∀ w ∈ Γ, η ≤ ‖z - w‖) :
    φ z - C₂ ≤ logPoleWeight (t5Psi0 φ a b S) S z := by
  have hzΓ : z ∉ Γ := fun h ↦ by have := hz z h; rw [sub_self, norm_zero] at this; linarith
  rw [t5_logPoleWeight_eq]
  have h1 := hC₂ z hz
  have h2 := t5_tsum_wFun_le_sum hΓ ha hab hS hzΓ
  rw [interpWeight] at h1
  linarith

end Weight

end BOC
