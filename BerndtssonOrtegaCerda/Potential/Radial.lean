import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar

/-!
# M10 — Smooth radial kernels and their logarithmic potentials

See `blueprint/M10_RadialPotential.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ## Generic profiles -/

/-- Mass function `m_p(t) = ∫₀ᵗ p` (mass of the radial measure in `{|z|² < t}`). -/
def massFn (p : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, p τ
/-- `g_p(t) = m_p(t)/t`, written smoothly: `∫₀¹ p(tu) du`. -/
def gFn (p : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, p (t * u)
/-- `S_p(t) = −log b + ∫ₜᵇ g_p`; equals `−log t` for `t ≥ b`. -/
def sFn (p : ℝ → ℝ) (b t : ℝ) : ℝ := -Real.log b + ∫ τ in t..b, gFn p τ
/-- The singular potential `w_p(z) = log|z|² + S_p(|z|²)`, with `Δ w_p = πδ₀ − p(|z|²)`. -/
def wFn (p : ℝ → ℝ) (b : ℝ) (z : ℂ) : ℝ := Real.log (‖z‖ ^ 2) + sFn p b (‖z‖ ^ 2)

/-- A profile: the standing hypotheses. -/
structure IsProfile (p : ℝ → ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  smooth : ContDiff ℝ (⊤ : ℕ∞) p
  nonneg : ∀ t, 0 ≤ p t
  vanish : ∀ t, b ≤ t → p t = 0
  /-- `p` is constant near and below `0` (so `z ↦ p(|z|²)` and `gFn p` are smooth). -/
  const_near_zero : ∃ c > 0, ∀ t < c, p t = p 0
  mass : ∫ t in (0 : ℝ)..b, p t = 1

/-! ## Plane instance (parameters `0 < a < b`; `t` stands for `|z|²`) -/

/-- Smooth cut-off: `1` on `(-∞, a]`, `0` on `[b, ∞)`, nonincreasing. -/
def cutProfile (a b t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - a) / (b - a))
/-- `∫₀ᵇ σ ∈ [a, b]`. -/
def profMass (a b : ℝ) : ℝ := ∫ t in (0 : ℝ)..b, cutProfile a b t
def planeProfile (a b : ℝ) (t : ℝ) : ℝ := cutProfile a b t / profMass a b
/-- The smooth radial kernel `ρ(z) = σ(|z|²)/(π ∫σ)`, of total mass 1. -/
def kernel (a b : ℝ) (z : ℂ) : ℝ := planeProfile a b (‖z‖ ^ 2) / Real.pi
def gFun (a b : ℝ) : ℝ → ℝ := gFn (planeProfile a b)
def sFun (a b : ℝ) : ℝ → ℝ := sFn (planeProfile a b) b
def wFun (a b : ℝ) : ℂ → ℝ := wFn (planeProfile a b) b

/-! ## Statements -/

variable {a b : ℝ}

theorem contDiff_cutProfile (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (cutProfile a b) := by
  sorry
theorem cutProfile_of_le (hab : a < b) {t : ℝ} (ht : t ≤ a) : cutProfile a b t = 1 := by
  sorry
theorem cutProfile_of_ge (hab : a < b) {t : ℝ} (ht : b ≤ t) : cutProfile a b t = 0 := by
  sorry
theorem cutProfile_mem_Icc (hab : a < b) (t : ℝ) : cutProfile a b t ∈ Set.Icc (0 : ℝ) 1 := by
  sorry
theorem antitone_cutProfile (hab : a < b) : Antitone (cutProfile a b) := by
  sorry
theorem le_profMass (ha : 0 < a) (hab : a < b) : a ≤ profMass a b := by
  sorry
theorem profMass_le (ha : 0 < a) (hab : a < b) : profMass a b ≤ b := by
  sorry

theorem contDiff_kernel (ha : 0 < a) (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (kernel a b) := by
  sorry
theorem kernel_nonneg (ha : 0 < a) (hab : a < b) (z : ℂ) : 0 ≤ kernel a b z := by
  sorry
theorem kernel_eq_zero (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : b ≤ ‖z‖ ^ 2) :
    kernel a b z = 0 := by
  sorry
theorem integral_kernel (ha : 0 < a) (hab : a < b) : ∫ z, kernel a b z = 1 := by
  sorry
theorem kernel_le_indicator (ha : 0 < a) (hab : a < b) (z : ℂ) :
    kernel a b z ≤ (Real.pi * a)⁻¹ * (Metric.ball (0 : ℂ) (Real.sqrt b)).indicator 1 z := by
  sorry
theorem indicator_le_kernel (ha : 0 < a) (hab : a < b) (z : ℂ) :
    (Real.pi * b)⁻¹ * (Metric.ball (0 : ℂ) (Real.sqrt a)).indicator 1 z ≤ kernel a b z := by
  sorry
theorem kernel_le (ha : 0 < a) (hab : a < b) (z : ℂ) : kernel a b z ≤ (Real.pi * a)⁻¹ := by
  sorry

-- generic profile API
theorem IsProfile.contDiff_gFn {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) :
    ContDiff ℝ (⊤ : ℕ∞) (gFn p) := by
  sorry
theorem IsProfile.gFn_of_ge {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {t : ℝ} (ht : b ≤ t) :
    gFn p t = t⁻¹ := by
  sorry
theorem IsProfile.contDiff_sFn {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) :
    ContDiff ℝ (⊤ : ℕ∞) (sFn p b) := by
  sorry
theorem IsProfile.sFn_of_ge {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {t : ℝ} (ht : b ≤ t) :
    sFn p b t = -Real.log t := by
  sorry
theorem IsProfile.lap_sFn_normSq {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) (z : ℂ) :
    lap (fun w ↦ sFn p b (‖w‖ ^ 2)) z = -p (‖z‖ ^ 2) := by
  sorry
theorem IsProfile.wFn_nonpos {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {z : ℂ} (hz : z ≠ 0) :
    wFn p b z ≤ 0 := by
  sorry
theorem IsProfile.wFn_eq_zero {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {z : ℂ}
    (hz : b ≤ ‖z‖ ^ 2) : wFn p b z = 0 := by
  sorry
theorem IsProfile.contDiffOn_wFn {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (wFn p b) {0}ᶜ := by
  sorry
theorem IsProfile.exists_abs_sFn_le {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) (B : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) B, |sFn p b t| ≤ C := by
  sorry
theorem IsProfile.exists_wFn_ge {p : ℝ → ℝ} {b : ℝ} (hp : IsProfile p b) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ z : ℂ, η ≤ ‖z‖ → -C ≤ wFn p b z := by
  sorry
theorem sFn_le_sFn_of_gFn_le {p₁ p₂ : ℝ → ℝ} {b₁ b₂ : ℝ} (h₁ : IsProfile p₁ b₁)
    (h₂ : IsProfile p₂ b₂) (hg : ∀ τ, 0 ≤ τ → gFn p₂ τ ≤ gFn p₁ τ) {t : ℝ} (ht : 0 ≤ t) :
    sFn p₂ b₂ t ≤ sFn p₁ b₁ t := by
  sorry
-- plane instance
theorem isProfile_planeProfile (ha : 0 < a) (hab : a < b) : IsProfile (planeProfile a b) b := by
  sorry
theorem contDiff_gFun (ha : 0 < a) (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (gFun a b) := by
  sorry
theorem gFun_of_ge (ha : 0 < a) (hab : a < b) {t : ℝ} (ht : b ≤ t) : gFun a b t = t⁻¹ := by
  sorry
theorem contDiff_sFun (ha : 0 < a) (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (sFun a b) := by
  sorry
theorem sFun_of_ge (ha : 0 < a) (hab : a < b) {t : ℝ} (ht : b ≤ t) :
    sFun a b t = -Real.log t := by
  sorry
theorem lap_sFun_normSq (ha : 0 < a) (hab : a < b) (z : ℂ) :
    lap (fun w ↦ sFun a b (‖w‖ ^ 2)) z = -Real.pi * kernel a b z := by
  sorry
theorem exists_abs_sFun_le (ha : 0 < a) (hab : a < b) (B : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) B, |sFun a b t| ≤ C := by
  sorry

theorem contDiffOn_wFun (ha : 0 < a) (hab : a < b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (wFun a b) {0}ᶜ := by
  sorry
theorem wFun_nonpos (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : z ≠ 0) : wFun a b z ≤ 0 := by
  sorry
theorem wFun_eq_zero (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : b ≤ ‖z‖ ^ 2) :
    wFun a b z = 0 := by
  sorry
theorem lap_wFun (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : z ≠ 0) :
    lap (wFun a b) z = -Real.pi * kernel a b z := by
  sorry
theorem exists_wFun_ge (ha : 0 < a) (hab : a < b) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ z : ℂ, η ≤ ‖z‖ → -C ≤ wFun a b z := by
  sorry

theorem sFun_le_sFun {a₁ b₁ a₂ b₂ : ℝ} (h₁ : 0 < a₁) (h₁' : a₁ < b₁) (h₂' : a₂ < b₂)
    (hb : b₁ ≤ a₂) (t : ℝ) : sFun a₂ b₂ t ≤ sFun a₁ b₁ t := by
  sorry
theorem sFun_scale (ha : 0 < a) (hab : a < b) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    sFun (ε ^ 2 * a) (ε ^ 2 * b) t = sFun a b (t / ε ^ 2) - Real.log (ε ^ 2) := by
  sorry
theorem kernel_scale (ha : 0 < a) (hab : a < b) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    kernel (ε ^ 2 * a) (ε ^ 2 * b) z = kernel a b (z / ε) / ε ^ 2 := by
  sorry

end BOC
