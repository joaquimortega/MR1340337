# Formalization of Berndtsson – Ortega-Cerdà (1995)

A Lean 4 / Mathlib formalization of

> B. Berndtsson, J. Ortega-Cerdà, *On interpolation and sampling in Hilbert spaces of analytic functions*, J. reine angew. Math. **464** (1995), 109–128. [doi:10.1515/crll.1995.464.109](https://doi.org/10.1515/crll.1995.464.109)

Page references ("p. 113") are to the journal pagination. The scanned PDF used during the work is not included in this repository.

## What the paper proves

**Spaces, and sampling and interpolating sequences.** Let `φ` be a subharmonic weight on the plane whose Laplacian `Δφ` is bounded (the paper normalises `Δ = ∂²/∂z∂z̄`, a quarter of the usual Laplacian). The weighted Fock-type space `F²_φ` consists of the entire functions `f` with `∫ |f|² e^{-φ} dm < ∞`. A sequence `Γ ⊂ ℂ` is
- *sampling* if `‖f‖²` is comparable to `∑_{γ∈Γ} |f(γ)|² e^{-φ(γ)}` for every `f ∈ F²_φ`;
- *interpolating* if every datum with `∑ |c_γ|² e^{-φ(γ)} < ∞` is the restriction to `Γ` of some `f ∈ F²_φ`.

**The main theorem.** It gives sufficient conditions in terms of how the points of `Γ` compare with the "mass" of the weight, measured by `Δφ`. Assume `Γ` is uniformly separated. Fix a scale `r`, and count the points of `Γ` in each disc `D(z, r)`.
- If the count stays below `(Δφ(z) − δ) r²` (*thin*), then `Γ` is interpolating.
- If it stays above `(Δφ(z) + δ) r²` (*dense*), then `Γ` is sampling (Theorem 1).
- Theorem 2 replaces the pointwise value `Δφ(z)` by its average over the disc.

These results extend Seip's and Seip–Wallstén's description of sampling and interpolation in the classical Fock space (`φ = α|z|²`) to general weights.

**The other settings.**
- *Disc* (Theorems 3 and 4): weighted Bergman spaces of the unit disc, with the invariant Laplacian `(1 − |z|²)² Δφ` and hyperbolic discs.
- *Uniform norms* (Theorems 5 and 6): the spaces `BF_φ = {f : sup |f|² e^{-φ} < ∞}`, in the plane and in the disc.

**Method.** All the proofs construct the interpolating functions by solving `∂̄u = g` with Hörmander's `L²` estimates. The auxiliary weights carry logarithmic singularities at the points of `Γ`. The disc results also use an `L²` estimate for `∂̄` due to Ohsawa (Theorem E), proved in the paper's Appendix.

## Status

All main results of the paper are formalized without `sorry`.
- Sections 2–3, the Appendix and Theorems 5 and 6 are proved unconditionally.
- Section 4 uses two external results that the paper quotes as black boxes: Theorems F and G of Berndtsson's [Be3] and [Be2].
  - **Theorem F** is proved here in the one-variable form needed (`BOC.theoremF_holds`, blueprint M21).
  - **Theorem G** is not proved. `BOC.theorem6_of_theoremG` (the paper's route) is proved conditionally on it, stated as an explicit `Prop` hypothesis, never as an axiom. As in its source ([Be2], Duke 1992, Theorem 4), `TheoremG` is stated for `C²` weights. Theorem 6 divides out the nodes with a finite Blaschke product, so it only needs this case (blueprint M22).
  - **`BOC.theorem6`** avoids Theorem G (blueprint M23). Theorem 6 only needs some solution of ∂̄ with a uniform weighted sup bound, and Theorem 2 of Ortega-Cerdà, *Multipliers and weighted ∂̄-estimates* (Rev. Mat. Iberoam. 18 (2002)), provides one. That theorem is formalized in the companion project [joaquimortega/MR1949832](https://github.com/joaquimortega/MR1949832). A copy of its library `OrtegaCerdaMultipliers` is vendored here (`OrtegaCerdaMultipliers/`), so this repository builds on its own.

All results depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and are checked by [comparator](https://github.com/leanprover/comparator) against a self-contained statement file:

| Paper | Lean |
|---|---|
| Theorem 1(a),(b): thin ⇒ interpolating, dense ⇒ sampling in `F²_φ(ℂ)`, for every subharmonic `φ` with bounded `Δφ` | `BOC.theorem1a_general`, `BOC.theorem1b_general` (for `φ ∈ C²`: `BOC.theorem1a`, `BOC.theorem1b`) |
| Theorem 2(a),(b): averaged conditions, same weights | `BOC.theorem2a_general`, `BOC.theorem2b_general` (for `φ ∈ C²`: `BOC.theorem2a`, `BOC.theorem2b`) |
| Hörmander's L²-estimate for ∂̄ (used on p. 115), for `ψ ∈ C²` on any open set | `BOC.hormander` |
| Theorem E (Ohsawa) with the Appendix proof, for every subharmonic `ψ` with `Δ̃ψ ≥ δ > 0` | `BOC.theoremE_general` (for `ψ ∈ C²`: `BOC.theoremE`) |
| Theorem 3(a),(b): disc versions | `BOC.theorem3a`, `BOC.theorem3b` |
| Theorem 4(a),(b): averaged disc versions | `BOC.theorem4a`, `BOC.theorem4b` |
| Theorem 5: interpolation for `BF_φ` (uniform norms), same weights as Theorem 2 | `BOC.theorem5_general` (for `φ ∈ C²`: `BOC.theorem5`, and `BOC.theorem5_of_theoremF : TheoremF → …`) |
| Theorem F of [Be3], one-variable case used in Theorem 5 | `BOC.theoremF_holds : TheoremF` |
| Theorem 6: interpolation for `BF_φ(𝔻)` (corrected definition, NOTEBOOK N-20), every subharmonic `φ` with bounded invariant Laplacian | `BOC.theorem6_general` (for `φ ∈ C²`: `BOC.theorem6`, and `BOC.theorem6_of_theoremG : TheoremG → …`) |

**Theorems F and G** (`BOC.TheoremF`, `BOC.TheoremG`, at the end of `Defs.lean`) are formulated so that they are *implied by* the source statements. Assuming them is therefore no stronger than what the paper assumes; see `blueprint/M20_Uniform.md`. `TheoremF` is moreover proved (`blueprint/M21_TheoremF.md`). An independent referee checked `TheoremG` against [Be2] (`blueprint/M22_Theorem6Smooth.md`).

Proving Theorem G would need [Be2]'s estimates for the ∂̄-Neumann kernel. These rely on boundary regularity of the Dirichlet problem, which is not available in Mathlib. The multiplier method of Ortega-Cerdà (2002) needs no boundary regularity.

**Weights.** In the plane the theorems hold for the class of the paper: every subharmonic `φ` whose Laplacian, in the sense of distributions, is a bounded function (`BOC.BddLapWeight φ Λ`, with `Λ = Δφ`). As `Δφ` is then defined only almost everywhere, the pointwise conditions of Theorem 1 are required for almost all `z`, the weakest reading of the paper's "for all z" (NOTEBOOK N-11). These theorems are deduced from the case `φ ∈ C²` by mollification (`blueprint/M24_GeneralWeights.md`). In the disc, Theorem 6 holds for every subharmonic `φ` whose invariant Laplacian, in the sense of distributions, is a bounded function (`BOC.BddDiskLapWeight φ L`, with `L = Δ̃φ`), as in the paper; it is deduced from the case `φ ∈ C²` by an invariant mollification (`blueprint/M25_GeneralDiskWeights.md`). Theorems 3 and 4 are for `φ ∈ C²(𝔻)`, as in the paper. Theorem E holds for every subharmonic `ψ` with `Δ̃ψ ≥ δ` in the sense of distributions (`BOC.HasInvLapGE ψ δ`; the Laplacian may have a singular part, such as logarithmic poles); it is deduced from the case `ψ ∈ C²` by mollification on smaller discs and a weak limit (`blueprint/M26_GeneralOhsawa.md`).

So none of Theorems 1–6 and E is restricted to `C²` weights where the paper does not say it. Of the results that the paper quotes, Hörmander's estimate (`BOC.hormander`) is proved for `C²` weights, and Theorem F for a `C²` weight plus finitely many logarithmic poles: that is what the proofs need.

**Main divergence:** the definition of interpolation in Theorem 6 is corrected, because the printed one fails for every infinite `Γ` (NOTEBOOK N-20).

See `formalization.yaml` for the full list of divergences and techniques, and `NOTEBOOK.md` for the errata and clarifications found in the source. A corrected version of the paper, with these corrections incorporated, is in [`fixed/fixed.pdf`](fixed/fixed.pdf).

## Layout

| Path | Content |
|---|---|
| `blueprint/` | The plan: one Markdown file per module. Each has a detailed proof, the Lean statements and explicit dependencies. Start with `blueprint/README.md`. |
| `BerndtssonOrtegaCerda/Defs.lean` | All definitions appearing in the main statements. Imports only Mathlib. |
| `BerndtssonOrtegaCerda/**.lean` | The formalization (about 18,800 lines; 50 files). |
| `BerndtssonOrtegaCerda/Main.lean` | Re-exports the main theorems. |
| `Challenge.lean`, `Solution.lean`, `comparator/` | The self-contained statement file and the comparator setup (`comparator/README.md`). |
| `NOTEBOOK.md` | Errata, gaps, clarifications and simplifications found in the source (N-xx), and observations from the implementation (I-xx). |
| `fixed/fixed.pdf` | The corrected paper (its TeX source and the version with the changes marked are kept locally). |
| `formalization.yaml` | Metadata in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format. |
| `scripts/` | `make_challenge.py` (regenerates `Challenge.lean`) and `new_worktree.sh` (used during development). |

## Building

```sh
lake exe cache get   # once
lake build
```

Toolchain: Lean v4.37.0-rc2, Mathlib commit `a7bad5a`. The only dependency is Mathlib. `OrtegaCerdaMultipliers/` is a vendored copy of the library of github.com/joaquimortega/MR1949832 in its Lean v4.37 version (from github.com/joaquimortega/MR2714969, see `OrtegaCerdaMultipliers/VENDORED.md`), built as a second library. Only `Uniform/Theorem6Unconditional.lean` and `Disc/OhsawaSanity.lean` import it.

## Quality pass (Tau Ceti filters)

Final pass (November 2026, after the port to Lean/Mathlib v4.36.0; repeated on 25 December 2026 with
the general weights, blueprint M24, M25 and M26, on Lean v4.37.0-rc2) on the project's own library
`BerndtssonOrtegaCerda`; the vendored `OrtegaCerdaMultipliers/` was outside it (it is a
copy of the versions of two companion projects, which had their own passes). Mechanical filters, all passing
on the final tree:

- no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `have _ := h` workarounds
  anywhere in `BerndtssonOrtegaCerda/` (`grep`); axioms of all 21 main results of
  `comparator/config.json`: `propext`, `Classical.choice`, `Quot.sound`;
- `lake build OrtegaCerdaMultipliers BerndtssonOrtegaCerda Challenge Solution` with the Mathlib
  standard linter set on `BerndtssonOrtegaCerda` (`weak.linter.mathlibStandardSet`,
  `unusedVariables.analyzeTactics`, `longFile = 1500`): **0 errors, 0 warnings, 0 infos** (only the
  `sorry` warnings of `Challenge.lean`); every file has the copyright header and a module
  docstring; longest file 1484 lines;
- Mathlib environment linters (`#lint in BerndtssonOrtegaCerda`, 14 linters incl. `docBlame`,
  `unusedArguments`, `defsWithUnderscore`): **0 errors in 1152 declarations**;
- no declaration is longer than 100 lines (61 of 51-100 lines remain).

Not applied (or only partly):

- Tau Ceti requires every file to be a `module`; here only `Defs.lean` is (it must be, for the
  comparator challenge); the proof files use plain `import`.
- No hypothesis of a main theorem was dropped (the frozen statements are kept for fidelity).
- `scripts/make_challenge.py` now accepts the copyright header in front of the `module` line of
  `Defs.lean` (`Challenge.lean` is `Defs.lean` verbatim).

```
Quality pass:
- Q1 Mathlib duplicates: checked — no restatement of a Mathlib lemma among the project lemmas with
  proofs of at most 4 lines (the few `simp`-closable ones are kept as named API).
- Q2 project duplicates: changed — `t6_finite_step` and `t6u_finite_step` shared ~120 identical
  lines; they now share the lemmas `t6_exists_eps`, `t6_exists_local_G`, `t6_glue_props`,
  `t6_g_props`, `t6_norm_g_bound`, `t6_interp_at_nodes`, `t6_bound_of_ae`, `t6_exists_holo_diff`;
  the tsum bounds and summability of the sampling kernels `t3bBeta`/`t3bKappa` (copied between
  `theorem3b` and `t3b_stepB`) are now `t3b_tsum_beta_le`, `t3b_tsum_kappa_le`, `t3b_summable_*`.
- Q3 hypotheses: checked — `unusedArguments` reports nothing; unused `have`/`set ... with`
  bindings were removed throughout; hypotheses of the main theorems are frozen.
- Q4 section variables: checked — no declaration picks up an unused `variable`.
- Q5 proofs: changed — all 13 declarations over 100 lines (up to 228) were split into helper
  lemmas; no declaration now exceeds 100 lines.
```

## License

Apache License 2.0 (see `LICENSE`), the same license as Mathlib.
