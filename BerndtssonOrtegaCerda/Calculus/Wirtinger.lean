import BerndtssonOrtegaCerda.Defs

/-!
# M01 — Wirtinger calculus and integration by parts on `ℂ`

See `blueprint/M01_Wirtinger.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC
/-- `∂f/∂z = ½ (∂f/∂x − i ∂f/∂y)`. -/
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (1 / 2 : ℂ) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)

/-- The complexification of a real function. -/
def cplx (φ : ℂ → ℝ) : ℂ → ℂ := fun z ↦ (φ z : ℂ)

theorem clm_apply_eq_wirtinger (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w = (1 / 2 : ℂ) * (L 1 - I * L I) * w + (1 / 2 : ℂ) * (L 1 + I * L I) * conj w := by
  have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]
  conv_rhs => rw [← Complex.re_add_im w]
  simp only [Complex.real_smul, map_add, map_mul, conj_ofReal, conj_I]
  linear_combination ((w.im : ℂ) * L I) * I_sq

theorem fderiv_apply_eq_dz_dbar {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (w : ℂ) :
    fderiv ℝ f z w = dz f z * w + dbar f z * conj w :=
  clm_apply_eq_wirtinger _ w

theorem differentiableAt_iff_dbar_eq_zero {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔ dbar f z = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real, smul_eq_mul]
  simp only [hf, true_and, dbar]
  constructor
  · intro h
    linear_combination (1 / 2 * I) * h + (1 / 2 * fderiv ℝ f z 1) * I_sq
  · intro h
    have h' : fderiv ℝ f z 1 + I * fderiv ℝ f z I = 0 :=
      (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (-I) * h' + (fderiv ℝ f z I) * I_sq

theorem dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dbar f z = 0 :=
  (differentiableAt_iff_dbar_eq_zero (hf.restrictScalars ℝ)).1 hf

theorem dz_eq_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) : dz f z = deriv f z := by
  have h := (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  simp only [dz, h]
  simp
  linear_combination (-(1/2) * deriv f z) * I_sq

theorem dbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w + g w) z = dbar f z + dbar g z := by
  simp only [dbar, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]; ring

theorem dbar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w - g w) z = dbar f z - dbar g z := by
  simp only [dbar, fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply]; ring

theorem dz_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w + g w) z = dz f z + dz g z := by
  simp only [dz, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]; ring

theorem dz_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w - g w) z = dz f z - dz g z := by
  simp only [dz, fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply]; ring

theorem dbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w * g w) z = dbar f z * g z + f z * dbar g z := by
  simp only [dbar, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

theorem dz_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w * g w) z = dz f z * g z + f z * dz g z := by
  simp only [dz, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

theorem dbar_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ c * f w) z = c * dbar f z := by
  simp only [dbar, fderiv_const_mul hf, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

theorem fderiv_conj_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun w ↦ conj (f w)) z v = conj (fderiv ℝ f z v) := by
  have h : HasFDerivAt (fun w ↦ conj (f w))
      ((conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    (conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  simp

theorem dbar_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ conj (f w)) z = conj (dz f z) := by
  simp only [dbar, dz, fderiv_conj_apply hf, map_mul, map_sub, conj_I, map_div₀, map_one,
    map_ofNat]
  ring

theorem dz_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ conj (f w)) z = conj (dbar f z) := by
  simp only [dbar, dz, fderiv_conj_apply hf, map_mul, map_add, conj_I, map_div₀, map_one,
    map_ofNat]
  ring

theorem fderiv_cplx (φ : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ (cplx φ) z = ofRealCLM.comp (fderiv ℝ φ z) := by
  by_cases hφ : DifferentiableAt ℝ φ z
  · exact (ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
  · have h : ¬ DifferentiableAt ℝ (cplx φ) z := by
      intro h
      apply hφ
      have := (reCLM.differentiableAt (x := cplx φ z)).comp z h
      simpa [Function.comp_def, cplx] using this
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hφ]
    simp

theorem dbar_cplx_eq_conj_dz (φ : ℂ → ℝ) (z : ℂ) : dbar (cplx φ) z = conj (dz (cplx φ) z) := by
  simp only [dbar, dz, fderiv_cplx, ContinuousLinearMap.comp_apply, ofRealCLM_apply, map_mul,
    map_sub, conj_I, map_div₀, map_one, map_ofNat, conj_ofReal]
  ring

theorem dz_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ c * f w) z = c * dz f z := by
  simp only [dz, fderiv_const_mul hf, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

theorem dbar_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dbar f z := by
  simp only [dbar, hf.hasFDerivAt.cexp.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

theorem fderiv_real_eq_two_re_dz {φ : ℂ → ℝ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z) (w : ℂ) :
    fderiv ℝ φ z w = 2 * (dz (cplx φ) z * w).re := by
  have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I := by
    apply Complex.ext <;> simp
  simp only [dz, fderiv_cplx, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem dbar_comp_sub (f : ℂ → ℂ) (a z : ℂ) : dbar (fun w ↦ f (w - a)) z = dbar f (z - a) := by
  simp only [dbar, fderiv_comp_sub]

theorem dz_comp_sub (f : ℂ → ℂ) (a z : ℂ) : dz (fun w ↦ f (w - a)) z = dz f (z - a) := by
  simp only [dz, fderiv_comp_sub]

theorem lap_comp_sub (φ : ℂ → ℝ) (a z : ℂ) : lap (fun w ↦ φ (w - a)) z = lap φ (z - a) := by
  simp only [lap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_comp_sub]

theorem lap_add {φ ψ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    lap (fun w ↦ φ w + ψ w) z = lap φ z + lap ψ z := by
  simp only [lap]
  rw [show (fun w ↦ φ w + ψ w) = φ + ψ from rfl, hφ.laplacian_add hψ]
  ring

theorem lap_const_mul (c : ℝ) {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    lap (fun w ↦ c * φ w) z = c * lap φ z := by
  simp only [lap]
  rw [show (fun w ↦ c * φ w) = c • φ from rfl, InnerProductSpace.laplacian_smul c hφ,
    smul_eq_mul]
  ring

theorem lap_congr {φ ψ : ℂ → ℝ} {z : ℂ} (h : φ =ᶠ[𝓝 z] ψ) : lap φ z = lap ψ z := by
  simp only [lap, (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]

theorem continuousOn_lap {φ : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 2 φ Ω) :
    ContinuousOn (lap φ) Ω := by
  have h1 : ContinuousOn (iteratedFDeriv ℝ 2 φ) Ω := by
    have := hφ.continuousOn_iteratedFDerivWithin (m := 2) le_rfl hΩ.uniqueDiffOn
    exact this.congr (fun x hx ↦ (iteratedFDerivWithin_of_isOpen 2 hΩ hx).symm)
  have : lap φ = fun x ↦ (1 / 4 : ℝ) *
      (iteratedFDeriv ℝ 2 φ x ![1, 1] + iteratedFDeriv ℝ 2 φ x ![I, I]) := by
    ext x
    simp only [lap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  rw [this]
  have hc : ∀ m : Fin 2 → ℂ, ContinuousOn (fun x ↦ iteratedFDeriv ℝ 2 φ x m) Ω := fun m ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) ℝ m).continuous.comp_continuousOn h1
  exact continuousOn_const.mul ((hc _).add (hc _))


theorem dz_cexp' {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dz f z := by
  simp only [dz, hf.hasFDerivAt.cexp.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

/-! ### Second-order Wirtinger calculus -/

section SecondOrder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_fderiv_apply_const {f : ℂ → F} {z : ℂ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) (u v : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ f w u) z v = fderiv ℝ (fderiv ℝ f) z v u := by
  rw [fderiv_clm_apply hf (differentiableAt_const u)]
  simp

end SecondOrder

theorem differentiableAt_dbar {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    DifferentiableAt ℝ (dbar f) z := by
  have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    hf.clm_apply (differentiableAt_const _)
  have hI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w I) z :=
    hf.clm_apply (differentiableAt_const _)
  exact (h1.add (hI.const_mul I)).const_mul _

theorem differentiableAt_dz {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    DifferentiableAt ℝ (dz f) z := by
  have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    hf.clm_apply (differentiableAt_const _)
  have hI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w I) z :=
    hf.clm_apply (differentiableAt_const _)
  exact (h1.sub (hI.const_mul I)).const_mul _

theorem fderiv_dbar_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (v : ℂ) :
    fderiv ℝ (dbar f) z v = (1 / 2 : ℂ) *
      (fderiv ℝ (fderiv ℝ f) z v 1 + I * fderiv ℝ (fderiv ℝ f) z v I) := by
  have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    hf.clm_apply (differentiableAt_const _)
  have hI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w I) z :=
    hf.clm_apply (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1 + I * fderiv ℝ f w I) z :=
    h1.add (hI.const_mul I)
  have : dbar f = fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ f w 1 + I * fderiv ℝ f w I) := rfl
  rw [this, fderiv_const_mul h2, fderiv_fun_add h1 (hI.const_mul I),
    fderiv_const_mul hI]
  simp [fderiv_fderiv_apply_const hf]
  ring

theorem fderiv_dz_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (v : ℂ) :
    fderiv ℝ (dz f) z v = (1 / 2 : ℂ) *
      (fderiv ℝ (fderiv ℝ f) z v 1 - I * fderiv ℝ (fderiv ℝ f) z v I) := by
  have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    hf.clm_apply (differentiableAt_const _)
  have hI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w I) z :=
    hf.clm_apply (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1 - I * fderiv ℝ f w I) z :=
    h1.sub (hI.const_mul I)
  have : dz f = fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ f w 1 - I * fderiv ℝ f w I) := rfl
  rw [this, fderiv_const_mul h2, fderiv_fun_sub h1 (hI.const_mul I),
    fderiv_const_mul hI]
  simp [fderiv_fderiv_apply_const hf]

theorem differentiableAt_fderiv_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℂ → F} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fderiv ℝ f) z :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

theorem dz_dbar_eq_laplacian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dbar f) z = (1 / 4 : ℂ) * Laplacian.laplacian f z := by
  have hd := differentiableAt_fderiv_of_contDiffAt hf
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [dz, fderiv_dbar_apply hd]
  linear_combination (1 / 4 * I) * hs 1 I - (1 / 4 * fderiv ℝ (fderiv ℝ f) z I I) * I_sq

theorem dbar_dz_eq_laplacian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dbar (dz f) z = (1 / 4 : ℂ) * Laplacian.laplacian f z := by
  have hd := differentiableAt_fderiv_of_contDiffAt hf
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [dbar, fderiv_dz_apply hd]
  linear_combination (-(1 / 4) * I) * hs 1 I - (1 / 4 * fderiv ℝ (fderiv ℝ f) z I I) * I_sq

theorem contDiffAt_cplx {n : WithTop ℕ∞} {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ n φ z) :
    ContDiffAt ℝ n (cplx φ) z :=
  ofRealCLM.contDiff.contDiffAt.comp z hφ

theorem laplacian_cplx {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    Laplacian.laplacian (cplx φ) z = (Laplacian.laplacian φ z : ℂ) := by
  have : cplx φ = ofRealCLM ∘ φ := rfl
  rw [this, hφ.laplacian_CLM_comp_left]
  simp

theorem dz_dbar_cplx {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    dz (dbar (cplx φ)) z = (lap φ z : ℂ) := by
  rw [dz_dbar_eq_laplacian (contDiffAt_cplx hφ), laplacian_cplx hφ, lap]
  push_cast; ring

theorem dbar_dz_cplx {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    dbar (dz (cplx φ)) z = (lap φ z : ℂ) := by
  rw [dbar_dz_eq_laplacian (contDiffAt_cplx hφ), laplacian_cplx hφ, lap]
  push_cast; ring

theorem lap_comp_normSq {F : ℝ → ℝ} {z : ℂ} (hF : ContDiffAt ℝ 2 F (‖z‖ ^ 2)) :
    lap (fun w ↦ F (‖w‖ ^ 2)) z = deriv F (‖z‖ ^ 2) + ‖z‖ ^ 2 * deriv (deriv F) (‖z‖ ^ 2) := by
  sorry

theorem lap_log_normSq {z : ℂ} (hz : z ≠ 0) : lap (fun w ↦ Real.log (‖w‖ ^ 2)) z = 0 := by
  sorry

theorem lap_const_mul_normSq (α : ℝ) (z : ℂ) : lap (fun w ↦ α * ‖w‖ ^ 2) z = α := by
  sorry

theorem integral_dbar_eq_zero {A : ℂ → ℂ} (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) :
    ∫ z, dbar A z = 0 := by
  sorry

theorem integral_dz_eq_zero {A : ℂ → ℂ} (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) :
    ∫ z, dz A z = 0 := by
  sorry

theorem integral_mul_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω)
    (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ Ω) :
    ∫ z, u z * dbar α z = -∫ z, dbar u z * α z := by
  sorry

theorem isWeakDbarSol_of_contDiffOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u Ω) : IsWeakDbarSol Ω u (dbar u) := by
  sorry

theorem integral_mul_lap {g U : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hU : ContDiff ℝ 2 U) : ∫ z, g z * lap U z = ∫ z, lap g z * U z := by
  sorry

theorem lap_normSq_mul_exp {h : ℂ → ℂ} {ψ : ℂ → ℝ} {z : ℂ} (hh : Differentiable ℂ h)
    (hψ : ContDiffAt ℝ 2 ψ z) :
    lap (fun w ↦ ‖h w‖ ^ 2 * Real.exp (-ψ w)) z =
      ‖deriv h z - h z * dz (cplx ψ) z‖ ^ 2 * Real.exp (-ψ z)
        - ‖h z‖ ^ 2 * Real.exp (-ψ z) * lap ψ z := by
  sorry

/-- `∂/∂z` of `exp ∘ f`. -/
theorem dz_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dz f z := by
  sorry

/-- The Wirtinger derivatives commute on `C²` functions. -/
theorem dz_dbar_comm {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dbar f) z = dbar (dz f) z := by
  rw [dz_dbar_eq_laplacian hf, dbar_dz_eq_laplacian hf]

/-- Integration by parts for `∂/∂z` (companion of `integral_mul_dbar`). -/
theorem integral_mul_dz {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω)
    (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ Ω) :
    ∫ z, u z * dz α z = -∫ z, dz u z * α z := by
  sorry

end BOC
