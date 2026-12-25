# Blueprint: Berndtsson – Ortega-Cerdà, *On interpolation and sampling in Hilbert spaces of analytic functions* (Crelle 464, 1995)

This directory is the plan of the Lean 4 / Mathlib formalization (written for Lean/Mathlib v4.35.0; the project now builds with Lean v4.37.0-rc2. The final quality pass split long proofs, merged duplicated auxiliary lemmas and renamed some auxiliary definitions to lowerCamelCase; the code is authoritative). Each module `Mxx_*.md` has three parts:

* a detailed mathematical proof, more detailed than the paper;
* the Lean statements, copied from the scaffold file `BerndtssonOrtegaCerda/...lean`;
* explicit dependencies: which other modules and which Mathlib results each statement uses.

Paper references are written `[p. 113]`, `[(ii) p. 114]`, `[Thm 1]`, etc., and use the journal page numbers.

## 0. Status (2026-12-25)

**All modules M01–M26 are fully proved.** The repository contains no `sorry`, `admit`, `axiom` or `native_decide`.

The main results depend only on `propext`, `Classical.choice` and `Quot.sound`, and are accepted by comparator against the self-contained `Challenge.lean`:
- Hörmander's estimate;
- Theorems 1(a), 1(b), 2(a), 2(b);
- Theorems 1, 2 and 5 for every subharmonic weight with bounded Laplacian (`theorem1a_general` … `theorem5_general`, M24);
- Theorem E, for `C²` weights (`theoremE`, M16) and for every subharmonic weight (`theoremE_general`, M26);
- Theorems 3(a), 3(b), 4(a), 4(b);
- Theorem 5 (`theorem5`), unconditional. M20 proves it from the hypothesis `TheoremF`, and M21 proves `TheoremF` (`theoremF_holds`).
- Theorem 6 (`theorem6`), unconditional, via Theorem 2 of Ortega-Cerdà (2002) (M23). The paper's route, conditional on Theorem G of [Be2] stated for `C²` weights, is `theorem6_of_theoremG` (M20, M22). For every subharmonic weight with bounded invariant Laplacian: `theorem6_general` (M25).

Some modules were split during implementation, with auxiliary files:
- `Plane/SamplingAux`, `Plane/InterpolationAux`;
- `Disc/Local`, `Disc/Theorem3Interp(Aux)`, `Disc/Theorem3Sampling(Aux)`, `Disc/Theorem4Aux`.

The blueprint documents remain the mathematical plan. Where the formal proof took a different route, this is recorded in the module doc ("Implementation note") or in `NOTEBOOK.md` (entries I-xx).

## 1. What is formalized

| Paper | Content | Lean | Module | Priority |
|---|---|---|---|---|
| Thm 1(b) | dense ⇒ sampling in `F²_φ(ℂ)` | `BOC.theorem1b` | M12 | P1 |
| Thm 2(b) | averaged-dense ⇒ sampling | `BOC.theorem2b` | M14 | P1 |
| Thm 1(a) | thin ⇒ interpolating in `F²_φ(ℂ)` | `BOC.theorem1a` | M13 | P2 |
| Thm 2(a) | averaged-thin ⇒ interpolating | `BOC.theorem2a` | M14 | P2 |
| Hörmander's L²-estimate (used on p. 115) | weighted `∂̄` on open `Ω ⊆ ℂ` | `BOC.hormander` | M09 | P2 |
| Thm E (Ohsawa) + Appendix | weighted `∂̄` on the disc | `BOC.theoremE` | M16 | P3 |
| Thm 3(a),(b) | thin/dense ⇒ interpolating/sampling in `F²_φ(𝔻)` | `BOC.theorem3a/b` | M18 | P4 |
| Thm 4(a),(b) | averaged versions in `𝔻` | `BOC.theorem4a/b` | M19 | P4 |
| Thm 5, 6 (§4) | uniform norms | `BOC.theorem5`, `BOC.theorem6` (unconditional; M21, M23), `BOC.theorem6_of_theoremG : TheoremG → …` | M20–M23 | done |
| Thm 1, 2, 5 | every subharmonic `φ` with bounded `Δφ` | `BOC.theorem1a_general`, `BOC.theorem1b_general`, `BOC.theorem2a_general`, `BOC.theorem2b_general`, `BOC.theorem5_general` | M24 | done |
| Thm 6 | every subharmonic `φ` with bounded `Δ̃φ` | `BOC.theorem6_general` | M25 | done |
| Thm E | every subharmonic `ψ` with `Δ̃ψ ≥ δ` | `BOC.theoremE_general` | M26 | done |
| Thm F [Be3] (one variable) | sup estimate for the canonical solution in `ℂ` | `BOC.theoremF_holds` | M21 | done |
| Thm 6 via smooth Thm G | Blaschke division of the nodes | `t6_finite_step` | M22 | done |

Theorems A–D (Seip, Seip–Wallstén) are only *cited* in the paper. They are not formalized. Sanity lemmas (`lap_const_mul_normSq` in M01, `invLap_log_bergman` in M15) check the Laplacian normalisation for the model weights `α|z|²` and `α log 1/(1−|z|²)`.

Theorems F and G are external results: F is from [Be3] (Berndtsson, J. Geom. Anal. 7, 1997), G from [Be2] (Berndtsson, Duke Math. J. 66, 1992). F and G enter as explicit `Prop` hypotheses of the §4 theorems, never as `axiom`s. F is then proved in M21; G is not proved. That way `comparator`'s `permitted_axioms` stays `[propext, Quot.sound, Classical.choice]`.

## 2. Global design decisions

1. **C² weights first.** The paper's Thm 1/2/5 allow any subharmonic `φ` with bounded `Δφ`; that is a `C^{1,α}` class with `Δφ` defined only a.e. M12–M14, M20 and M21 assume `φ ∈ C²(ℂ)` (`BOC.GoodWeight`); M24 deduces the theorems for the class of the paper (`BOC.BddLapWeight`) by mollification. For the disc we assume `φ ∈ C²(𝔻)`, as the paper itself does for Thm 3/4. This makes the pointwise conditions "for all z" in the density definitions meaningful.
   The paper does not say `C²` for Theorem 6 (NOTEBOOK N-31); M22–M23 assume it, and M25 deduces the theorem for the class of the paper (`BOC.BddDiskLapWeight`) by an invariant mollification. Theorem E is for every subharmonic `ψ` in the paper; M16 assumes `ψ ∈ C²`, and M26 removes it (`BOC.HasInvLapGE`).
2. **Paper's Laplacian.** `BOC.lap φ = ¼ Δ_std φ = ∂²φ/∂z∂z̄`. Sanity check (M01): `lap (α‖z‖²) = α`.
3. **`ℝ≥0∞`-valued norms and sums.** These avoid junk values. Counts use `Set.ncard` together with an explicit finiteness clause.
4. **Smooth radial kernels instead of `χ_r`, `ξ_r`.** The paper's auxiliary weight `ψ = φ + πv` with `v = (ν − ν∗χ_r)∗E` is only `C^{1,1}` off `Γ`, because `χ_r` is discontinuous. Hörmander's estimate needs second derivatives of the weight. We therefore replace `χ_r` by a smooth radial kernel `ρ`, and replace the paper's step-function smoothing of `ν` (p. 116) by smooth bumps. The single-radius density hypothesis transfers to `ρ` by a pointwise comparison `ρ ≤ (1+η)χ_r` (thin case) or `ρ ≥ (1−η)χ_r` (dense case); see M11. The same trick is used in the disc (M17).
5. **Potentials by explicit 1-D formulas.** We never convolve with the fundamental solution `E`. The potential of a radial kernel is written via its mass function (M10). The relevant Laplacian identities come from the radial formula `lap (F ∘ ‖·‖²) = F' + tF''` (M01).
6. **One ∂̄-engine.**
   * M08 is an abstract Hilbert-space duality lemma (Hahn–Banach + Riesz), giving weak solutions from an a-priori inequality.
   * M09 is the a-priori identity (Bochner–Kodaira) on an open set `Ω` with `ψ ∈ C²(Ω)`.
   * M06 is Weyl's lemma for `∂̄`, plus an L² removable-singularity lemma.

   For Thm 1(a) we solve on `Ω = ℂ ∖ Γ`, where the weight is `C²`. The vanishing `U(z_j) = 0` then comes from removability (M06). This replaces the paper's singular-weight argument "U(z_j) = 0 since `e^{-ψ} ∼ |z − z_j|^{-2}`". Thm E (M16) reuses M08 and the a-priori identity on `Ω = 𝔻`.
7. **Local "Riesz decomposition" (M07).** We need `G_j` holomorphic with `G_j(z_j) = 0` and `|φ − φ(z_j) − 2 Re G_j| ≤ C` [p. 114]. It is obtained without Green potentials:
   * Take the Cauchy transform `T` of `χ·Δφ` (M05). It satisfies `∂̄T = χΔφ` and `T` is bounded.
   * Then `∂φ/∂z − T` is weakly holomorphic, hence holomorphic (M06).
   * Take its primitive `G` (Mathlib `DifferentiableOn.isExactOn_ball`).
   * The derivative of `φ − 2 Re G` is `2 Re(T dz)`, which is bounded.

## 3. Module graph

```
M00 Defs ─────────────────────────────────────────────────────────────┐
M01 Wirtinger ──┬── M02 Polar ──┬── M03 LocalEstimates                 │
                │               ├── M05 Pompeiu/Cauchy ── M06 Weyl ──┐ │
                │               │                                    │ │
                │               └───────────────── M07 LocalApprox ◄─┘ │
M04 Separated ──┤                                                      │
                ├── M08 Duality ── M09 Hörmander                       │
                └── M10 RadialPotential ── M11 DensityTransfer         │
M12 Sampling(ℂ)       ◄─ M01 M02 M03 M04 M07 M10 M11                   │
M13 Interpolation(ℂ)  ◄─ M01..M11                                      │
M14 Averaged(ℂ)       ◄─ M03 M07 M12 M13                               │
M15 DiscGeometry      ◄─ M01 M02 M04                                   │
M16 Ohsawa (Thm E)    ◄─ M08 M09 M15                                   │
M17 DiscPotential     ◄─ M10 M15                                       │
M18 Thm 3             ◄─ M03 M06 M07 M15 M16 M17                       │
M19 Thm 4             ◄─ M07 M15 M17 M18                               │
M20 §4 (conditional)  ◄─ M13 M18                                       │
M21 Thm F             ◄─ M05 M06 M09 M20                               │
M22 Thm 6 (smooth G)  ◄─ M06 M15 M16 M18 M19 M20                       │
M23 Thm 6             ◄─ M06 M19 M22, OrtegaCerdaMultipliers           │
M24 general weights   ◄─ M01 M02 M10 M12 M13 M14 M20 M21               │
M25 Thm 6, general φ  ◄─ M17 M19 M23 M24                               │
M26 Thm E, general ψ  ◄─ M16 M18 M24                                   │
Main / Challenge / Solution ◄─────────────────────────────────────────┘
```

## 4. Files

| Module | Doc | Lean file |
|---|---|---|
| M00 | `M00_Defs.md` | `BerndtssonOrtegaCerda/Defs.lean` |
| M01 | `M01_Wirtinger.md` | `BerndtssonOrtegaCerda/Calculus/Wirtinger.lean` |
| M02 | `M02_Polar.md` | `BerndtssonOrtegaCerda/Calculus/Polar.lean` |
| M03 | `M03_LocalEstimates.md` | `BerndtssonOrtegaCerda/Complex/LocalEstimates.lean` |
| M04 | `M04_Separated.md` | `BerndtssonOrtegaCerda/Geometry/Separated.lean` |
| M05 | `M05_Pompeiu.md` | `BerndtssonOrtegaCerda/Complex/Pompeiu.lean` |
| M06 | `M06_Weyl.md` | `BerndtssonOrtegaCerda/Complex/Weyl.lean` |
| M07 | `M07_LocalApprox.md` | `BerndtssonOrtegaCerda/Complex/LocalApprox.lean` |
| M08 | `M08_Duality.md` | `BerndtssonOrtegaCerda/Dbar/Duality.lean` |
| M09 | `M09_Hormander.md` | `BerndtssonOrtegaCerda/Dbar/Hormander.lean` |
| M10 | `M10_RadialPotential.md` | `BerndtssonOrtegaCerda/Potential/Radial.lean` |
| M11 | `M11_DensityTransfer.md` | `BerndtssonOrtegaCerda/Potential/DensityTransfer.lean` |
| M12 | `M12_SamplingPlane.md` | `BerndtssonOrtegaCerda/Plane/Sampling.lean` |
| M13 | `M13_InterpolationPlane.md` | `BerndtssonOrtegaCerda/Plane/Interpolation.lean` |
| M14 | `M14_AveragedPlane.md` | `BerndtssonOrtegaCerda/Plane/Averaged.lean` |
| M15 | `M15_DiscGeometry.md` | `BerndtssonOrtegaCerda/Disc/Geometry.lean` |
| M16 | `M16_Ohsawa.md` | `BerndtssonOrtegaCerda/Disc/Ohsawa.lean` |
| M17 | `M17_DiscPotential.md` | `BerndtssonOrtegaCerda/Disc/Potential.lean` |
| M18 | `M18_Theorem3.md` | `BerndtssonOrtegaCerda/Disc/Theorem3.lean` |
| M19 | `M19_Theorem4.md` | `BerndtssonOrtegaCerda/Disc/Theorem4.lean` |
| M20 | `M20_Uniform.md` | `BerndtssonOrtegaCerda/Uniform/Section4.lean` |
| M21 | `M21_TheoremF.md` | `BerndtssonOrtegaCerda/Uniform/TheoremFProof.lean`, `Uniform/Theorem5Unconditional.lean` |
| M22 | `M22_Theorem6Smooth.md` | `BerndtssonOrtegaCerda/Uniform/Theorem6Aux.lean` (finite step) |
| M23 | `M23_Theorem6Unconditional.md` | `BerndtssonOrtegaCerda/Uniform/Theorem6Unconditional.lean` |
| M24 | `M24_GeneralWeights.md` | `BerndtssonOrtegaCerda/Plane/{MollifyAux,Mollify,General,GeneralSanity}.lean`, `BerndtssonOrtegaCerda/Uniform/Theorem5General.lean` |
| M25 | `M25_GeneralDiskWeights.md` | `BerndtssonOrtegaCerda/Disc/GeneralWeight.lean`, `BerndtssonOrtegaCerda/Uniform/Theorem6General.lean` |
| M26 | `M26_GeneralOhsawa.md` | `BerndtssonOrtegaCerda/Disc/{OhsawaRegularization,OhsawaGeneral,OhsawaSanity}.lean` |
| — | — | `BerndtssonOrtegaCerda/Main.lean` (re-exports main theorems) |
| — | — | `Challenge.lean` (self-contained statements), `Solution.lean` |

## 5. Conventions used throughout

* `dz f = ½(∂_x f − i ∂_y f)` and `dbar f = ½(∂_x f + i ∂_y f)`, defined from `fderiv ℝ` (M01, `dbar` in Defs). For real `φ` we write `dz φ` for `dz (fun z ↦ (φ z : ℂ))`.
* `lap φ = dz (dbar φ) = dbar (dz φ)` for `C²` functions (M01).
* "test function on `Ω`": `α : ℂ → ℂ`, `ContDiff ℝ ∞ α`, `HasCompactSupport α`, `tsupport α ⊆ Ω`.
* Constants are explicit where cheap. Elsewhere they are existential (`∃ C, …`), with the dependence stated in the doc.

## 6. Actual module dependencies (generated from the `import` lines of the final Lean files)

The "Depends on" lines in the module docs record the *planned* dependencies. The table below is the actual import graph of the finished development, including the auxiliary files added during implementation. Regenerate it from the `import` lines.

| Lean module | Imports (project modules) | Lines |
|---|---|---|
| `Calculus.Polar` | Defs | 361 |
| `Calculus.Wirtinger` | Defs | 682 |
| `Complex.LocalApprox` | Defs, Calculus.Wirtinger, Complex.Pompeiu, Complex.Weyl | 215 |
| `Complex.LocalEstimates` | Defs, Calculus.Polar | 151 |
| `Complex.Pompeiu` | Defs, Calculus.Wirtinger, Calculus.Polar | 520 |
| `Complex.Weyl` | Defs, Calculus.Wirtinger, Calculus.Polar, Complex.LocalEstimates, Complex.Pompeiu | 381 |
| `Dbar.Duality` | Defs, Calculus.Wirtinger | 375 |
| `Dbar.Hormander` | Defs, Calculus.Wirtinger, Dbar.Duality | 286 |
| `Defs` | — (Mathlib only) | 421 |
| `Disc.GeneralWeight` | Disc.Theorem4Aux, Plane.GeneralSanity | 411 |
| `Disc.Geometry` | Defs, Calculus.Wirtinger, Calculus.Polar, Geometry.Separated | 692 |
| `Disc.Local` | Defs, Calculus.Wirtinger, Complex.LocalEstimates, Complex.LocalApprox, Disc.Geometry | 147 |
| `Disc.Ohsawa` | Defs, Calculus.Wirtinger, Dbar.Duality, Dbar.Hormander, Disc.Geometry | 321 |
| `Disc.OhsawaGeneral` | Disc.Ohsawa, Disc.OhsawaRegularization, Disc.Theorem3SamplingAux | 595 |
| `Disc.OhsawaRegularization` | Disc.Geometry, Plane.Mollify | 187 |
| `Disc.OhsawaSanity` | Calculus.Wirtinger, OrtegaCerdaMultipliers.Potential.Fundamental | 42 |
| `Disc.Potential` | Defs, Calculus.Wirtinger, Calculus.Polar, Potential.Radial, Disc.Geometry | 599 |
| `Disc.Theorem3` | Disc.Theorem3Interp, Disc.Theorem3Sampling | 15 |
| `Disc.Theorem3Interp` | Defs, Calculus.Wirtinger, Complex.LocalEstimates, Complex.Weyl, Complex.LocalApprox, Disc.Geometry, Disc.Ohsawa, Disc.Potential, Disc.Local, Disc.Theorem3InterpAux | 79 |
| `Disc.Theorem3InterpAux` | Defs, Calculus.Wirtinger, Calculus.Polar, Complex.Weyl, Complex.LocalApprox, Potential.Radial, Plane.InterpolationAux, Disc.Geometry, Disc.Ohsawa, Disc.Potential, Disc.Local | 1052 |
| `Disc.Theorem3Sampling` | Defs, Calculus.Wirtinger, Complex.LocalEstimates, Complex.LocalApprox, Disc.Geometry, Disc.Potential, Disc.Local, Disc.Theorem3SamplingAux | 173 |
| `Disc.Theorem3SamplingAux` | Defs, Calculus.Wirtinger, Potential.Radial, Disc.Geometry, Disc.Potential, Disc.Local, Plane.SamplingAux, Plane.Sampling | 1484 |
| `Disc.Theorem4` | Defs, Complex.LocalEstimates, Complex.LocalApprox, Disc.Geometry, Disc.Potential, Disc.Theorem3, Disc.Theorem4Aux | 100 |
| `Disc.Theorem4Aux` | Defs, Calculus.Wirtinger, Calculus.Polar, Complex.LocalEstimates, Disc.Geometry, Disc.Potential, Disc.Local, Plane.Averaged, Disc.Theorem3SamplingAux | 1099 |
| `Geometry.Separated` | Defs, Calculus.Polar | 182 |
| `Main` | Dbar.Hormander, Plane.Sampling, Plane.Interpolation, Plane.Averaged, Disc.Ohsawa, Disc.OhsawaGeneral, Disc.Theorem3, Disc.Theorem4, Uniform.Section4, Uniform.Theorem5Unconditional, Uniform.Theorem5General, Uniform.Theorem6Unconditional, Uniform.Theorem6General | 61 |
| `Plane.Averaged` | Defs, Calculus.Wirtinger, Calculus.Polar, Complex.LocalEstimates, Complex.LocalApprox, Plane.Sampling, Plane.Interpolation | 337 |
| `Plane.General` | Plane.Mollify | 286 |
| `Plane.GeneralSanity` | Plane.Mollify | 128 |
| `Plane.Interpolation` | Defs, Calculus.Wirtinger, Calculus.Polar, Geometry.Separated, Complex.Weyl, Complex.LocalApprox, Dbar.Hormander, Potential.Radial, Potential.DensityTransfer, Plane.InterpolationAux | 166 |
| `Plane.InterpolationAux` | Defs, Calculus.Wirtinger, Calculus.Polar, Geometry.Separated, Complex.Weyl, Complex.LocalApprox, Dbar.Hormander, Potential.Radial, Potential.DensityTransfer | 681 |
| `Plane.Mollify` | Defs, Plane.MollifyAux, Plane.Averaged | 342 |
| `Plane.MollifyAux` | Defs, Calculus.Wirtinger, Calculus.Polar, Potential.Radial | 222 |
| `Plane.Sampling` | Defs, Calculus.Wirtinger, Calculus.Polar, Complex.LocalEstimates, Geometry.Separated, Complex.LocalApprox, Potential.Radial, Potential.DensityTransfer, Plane.SamplingAux | 697 |
| `Plane.SamplingAux` | Defs, Calculus.Wirtinger, Potential.Radial, Potential.DensityTransfer, Geometry.Separated | 375 |
| `Potential.DensityTransfer` | Defs, Geometry.Separated, Potential.Radial | 228 |
| `Potential.Radial` | Defs, Calculus.Wirtinger, Calculus.Polar | 581 |
| `Uniform.Canonical` | Uniform.Defs4, Calculus.Wirtinger, Calculus.Polar, Complex.LocalEstimates, Complex.Weyl, Dbar.Duality | 619 |
| `Uniform.Defs4` | Defs | 18 |
| `Uniform.Section4` | Uniform.Defs4, Uniform.Canonical, Uniform.Theorem5, Uniform.Theorem6 | 22 |
| `Uniform.Theorem5` | Uniform.Defs4, Uniform.Canonical, Plane.Interpolation, Plane.Averaged, Uniform.Theorem5Aux | 83 |
| `Uniform.Theorem5Aux` | Uniform.Defs4, Uniform.Canonical, Plane.Interpolation, Plane.Averaged | 702 |
| `Uniform.Theorem5General` | Plane.General, Uniform.Theorem5Unconditional | 24 |
| `Uniform.Theorem5Unconditional` | Uniform.Theorem5, Uniform.TheoremFProof | 28 |
| `Uniform.Theorem6` | Uniform.Defs4, Uniform.Canonical, Uniform.Theorem6Aux, Disc.Theorem3Interp, Disc.Theorem4 | 80 |
| `Uniform.Theorem6Aux` | Uniform.Defs4, Uniform.Canonical, Disc.Theorem3Interp, Disc.Theorem4 | 1140 |
| `Uniform.Theorem6General` | Disc.GeneralWeight, Uniform.Theorem6Unconditional | 201 |
| `Uniform.Theorem6Unconditional` | Uniform.Theorem6, OrtegaCerdaMultipliers.Theorem2 | 258 |
| `Uniform.TheoremFAux` | Defs, Calculus.Wirtinger, Calculus.Polar, Complex.LocalEstimates, Complex.Pompeiu, Complex.Weyl, Dbar.Hormander, Uniform.Canonical, Plane.SamplingAux | 917 |
| `Uniform.TheoremFProof` | Defs, Calculus.Wirtinger, Calculus.Polar, Complex.LocalEstimates, Complex.Pompeiu, Complex.Weyl, Dbar.Hormander, Uniform.Canonical, Uniform.TheoremFAux | 46 |
