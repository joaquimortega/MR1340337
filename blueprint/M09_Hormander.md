# M09 — Hörmander's L²-estimate for ∂̄ on open subsets of ℂ

**Lean file:** `BerndtssonOrtegaCerda/Dbar/Hormander.lean`
**Depends on:** M01 (Wirtinger calculus, integration by parts), M08 (duality). Mathlib: `ContDiffOn`, `HasCompactSupport`, `Continuous.integrable_of_hasCompactSupport`.
**Used by:** M13 (Thm 1(a)), M16 (Thm E).

## Statement in the paper

[p. 115] "We then apply Hörmander's ∂̄-theorem [H], which implies that we can find a solution `U` to `∂̄U = ∂̄f` satisfying `∫ |U|² e^{-ψ} ≤ ∫ |∂̄f|² e^{-ψ}/Δψ`."

[p. 126, (8)–(9)] "if φ is subharmonic in a domain in ℂ we can solve the equation `∂̄u = g` with the estimate (8) `∫|u|²e^{-φ} ≤ ∫ |g|²/Δφ e^{-φ}` … (9) `∫ Δφ |α|² e^φ ≤ ∫ |∂α/∂z|² e^φ` … the usual proof of (8) consists in establishing (9) using integration by parts."

## 1. The a-priori identity (Bochner–Kodaira in one variable)

**Claim.** Let `ψ ∈ C²(Ω)` be real, and `γ ∈ C²_c(ℂ)` with `tsupport γ ⊆ Ω`. Then
**(BK)** `∫ |∂̄γ|² e^{ψ} = ∫ lap ψ |γ|² e^{ψ} + ∫ |∂γ + γ ∂ψ|² e^{ψ}`.
In particular
**(AP1)** `∫ lap ψ |γ|² e^ψ ≤ ∫ |∂̄γ|² e^ψ`.

(AP1) is the conjugate of the paper's (9): replace `α` by `γ̄` and use `|∂_z γ̄| = |∂̄γ|`.

*Proof.* Pointwise on `Ω` (writing `∂ = dz`, `∂̄ = dbar`, and `ψ` for `cplx ψ`), we have the divergence identity
`|∂̄γ|² e^ψ − ψ_{zz̄}|γ|² e^ψ − |∂γ + γ∂ψ|² e^ψ = ∂̄(γ \overline{∂̄γ} e^ψ) − ∂(γ \overline{(∂γ + γ∂ψ)} e^ψ)`.

Verification. Using (W3)–(W5) and `\overline{∂̄ψ} = ∂ψ` (ψ real):
- `∂̄(γ \overline{∂̄γ} e^ψ) = |∂̄γ|²e^ψ + γ \overline{∂(∂̄γ)} e^ψ + γ \overline{∂̄γ} ∂̄ψ e^ψ`;
- `∂(γ \overline{(∂γ + γ∂ψ)} e^ψ) = ∂γ \overline{(∂γ + γ∂ψ)} e^ψ + γ \overline{∂̄(∂γ + γ∂ψ)} e^ψ + γ \overline{(∂γ+γ∂ψ)} ∂ψ e^ψ`. The first term is `|∂γ|² e^ψ + γ̄ ∂γ ∂̄ψ e^ψ`. (Corrected after review: an earlier version wrote `γ∂ψ\overline{∂γ}`, the conjugate of the right term.)
- `∂̄(∂γ + γ∂ψ) = ∂̄∂γ + ∂̄γ ∂ψ + γ ψ_{zz̄}`.

Subtracting and using `∂∂̄γ = ∂̄∂γ` (C²):
- the terms `γ \overline{∂∂̄γ} e^ψ` cancel;
- `γ \overline{∂̄γ}∂̄ψ e^ψ − γ \overline{∂̄γ ∂ψ} e^ψ = 0`, because `\overline{∂ψ} = ∂̄ψ`;
- what remains is `|∂̄γ|²e^ψ − |∂γ|²e^ψ − 2Re(γ∂ψ \overline{∂γ}) e^ψ − |γ|²|∂ψ|² e^ψ − |γ|²ψ_{zz̄}e^ψ`. The middle three terms are `−|∂γ + γ∂ψ|² e^ψ`. ✓

(The implementer should re-derive this with care. A cleaner route: put `β = γ e^ψ` and use the identity `∫|∂̄β − β∂̄ψ|²e^{-ψ} = ∫|∂β|²e^{-ψ} + ∫ψ_{zz̄}|β|²e^{-ψ}`, the conjugate of the classical one. The two forms are equivalent, since `∂̄γ = (∂̄β − β∂̄ψ)e^{-ψ}` and `∂β = (∂γ + γ∂ψ)e^ψ`.)

Both vector fields `A₁ := γ \overline{∂̄γ} e^ψ` and `A₂ := γ \overline{(∂γ + γ∂ψ)} e^ψ` are `C¹`, with compact support in `Ω`: `γ ∈ C²`, `ψ ∈ C²(Ω)`, and they vanish outside `tsupport γ`. Extended by zero they are `C¹` on ℂ. By (W10), `∫ ∂̄A₁ = ∫ ∂A₂ = 0`, which gives (BK). ∎

Lean notes:
- To get global `C¹` of `A₁`: on the open set `Ω` it is `C¹` by products. Near points `x ∉ tsupport γ` it vanishes identically on a neighbourhood. Use `contDiff_iff_contDiffAt` plus `not_mem_tsupport_iff_eventuallyEq`.
- The integrands in (AP1) are continuous with compact support (`lap ψ` is continuous on `Ω`, M01), hence integrable.

## 2. Hörmander's theorem on Ω

**Claim (Theorem H).** Let `Ω ⊆ ℂ` be open, `ψ ∈ C²(Ω)` real, and `Λ` continuous on `Ω` with `0 < Λ ≤ lap ψ` on `Ω`. For every measurable `g` with `I := ∫_Ω |g|² e^{-ψ}/Λ < ∞` there is `U` with
`∫_Ω |U|² e^{-ψ} ≤ I` and `∂̄U = g` weakly on `Ω`.

*Proof.* Apply M08 with `w = e^{-ψ}` and `K = e^{-ψ}/Λ`. Both are continuous and positive on `Ω`. (AP) reads
`∫_Ω Λ|γ|² e^{ψ} ≤ ∫_Ω |∂̄γ|² e^{ψ}`,
which follows from `Λ ≤ lap ψ` and (AP1). ∎

The paper's version has `Δψ` in place of `Λ`, with `ψ` possibly singular. For Thm 1(a) we apply Theorem H on `Ω = ℂ ∖ Γ` with `Λ ≡ δ'` (constant). The singular part of `Δψ` is never needed: vanishing at `Γ` comes from removability (M06, M13).

## Lean statements

```lean
theorem apriori_identity {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    ∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) =
      (∫ z, lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) +
        ∫ z, ‖dz γ z + γ z * dz (cplx ψ) z‖ ^ 2 * Real.exp (ψ z)

theorem apriori_estimate {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    ∫ z, lap ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) ≤ ∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z)

theorem hormander {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ Λ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hΛ : ContinuousOn Λ Ω) (hΛ0 : ∀ z ∈ Ω, 0 < Λ z) (hΛψ : ∀ z ∈ Ω, Λ z ≤ lap ψ z)
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) ∧
      IsWeakDbarSol Ω U g
```

(`apriori_identity` is optional; only `apriori_estimate` is used downstream.)

## Notes from the independent review

* The identity needs `dz_dbar_comm` for the complex-valued `γ` (added to M01). Expect about 15 differentiability side goals in the pointwise identity; prove a helper lemma "`C¹` with support in `Ω`, extended by zero ⇒ `C¹` on ℂ".
* Converting the Bochner integrals in (AP1) into the `∫⁻` form of M08: off `Ω` the integrand is `(junk)·|γ|² = 0`.
