# Formalization of Berndtsson – Ortega-Cerdà (1995)

A Lean 4 / Mathlib formalization of

> B. Berndtsson, J. Ortega-Cerdà, *On interpolation and sampling in Hilbert spaces of analytic functions*, J. reine angew. Math. **464** (1995), 109–128. [doi:10.1515/crll.1995.464.109](https://doi.org/10.1515/crll.1995.464.109)

Page references ("p. 113") are to the journal pagination. The scanned PDF used during the work is not included in this repository.

## Status

All main results of the paper are formalized without `sorry`.
- Sections 2–3, the Appendix and Theorems 5 and 6 are proved unconditionally.
- Section 4 uses two external results that the paper quotes as black boxes: Theorems F and G of Berndtsson's [Be3] and [Be2].
  - **Theorem F** is proved here in the one-variable form needed (`BOC.theoremF_holds`, blueprint M21).
  - **Theorem G** is not proved. `BOC.theorem6` is proved conditionally on it, stated as an explicit `Prop` hypothesis, never as an axiom. As in its source ([Be2], Duke 1992, Theorem 4), `TheoremG` is stated for `C²` weights. Theorem 6 divides out the nodes with a finite Blaschke product, so it only needs this case (blueprint M22).
  - **`BOC.theorem6_uncond`** avoids Theorem G (blueprint M23). Theorem 6 only needs some solution of ∂̄ with a uniform weighted sup bound, and Theorem 2 of Ortega-Cerdà, *Multipliers and weighted ∂̄-estimates* (Rev. Mat. Iberoam. 18 (2002)), provides one. That theorem is formalized in the companion project `OrtegaCerdaMultipliers` ([joaquimortega/MR1949832](https://github.com/joaquimortega/MR1949832)), a Lake dependency of this one.

All results depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and are checked by [comparator](https://github.com/leanprover/comparator) against a self-contained statement file:

| Paper | Lean |
|---|---|
| Theorem 1(a),(b): thin ⇒ interpolating, dense ⇒ sampling in `F²_φ(ℂ)` | `BOC.theorem1a`, `BOC.theorem1b` |
| Theorem 2(a),(b): averaged conditions | `BOC.theorem2a`, `BOC.theorem2b` |
| Hörmander's L²-estimate for ∂̄ (used on p. 115) | `BOC.hormander` |
| Theorem E (Ohsawa) with the Appendix proof | `BOC.theoremE` |
| Theorem 3(a),(b): disc versions | `BOC.theorem3a`, `BOC.theorem3b` |
| Theorem 4(a),(b): averaged disc versions | `BOC.theorem4a`, `BOC.theorem4b` |
| Theorem 5: interpolation for `BF_φ` (uniform norms) | `BOC.theorem5_uncond` (and `BOC.theorem5 : TheoremF → …`) |
| Theorem F of [Be3], one-variable case used in Theorem 5 | `BOC.theoremF_holds : TheoremF` |
| Theorem 6: interpolation for `BF_φ(𝔻)` (corrected definition, NOTEBOOK N-20) | `BOC.theorem6_uncond` (and `BOC.theorem6 : TheoremG → …`) |

**Theorems F and G** (`BOC.TheoremF`, `BOC.TheoremG`, at the end of `Defs.lean`) are formulated so that they are *implied by* the source statements. Assuming them is therefore no stronger than what the paper assumes; see `blueprint/M20_Uniform.md`. `TheoremF` is moreover proved (`blueprint/M21_TheoremF.md`). An independent referee checked `TheoremG` against [Be2] (`blueprint/M22_Theorem6Smooth.md`).

Proving Theorem G would need [Be2]'s estimates for the ∂̄-Neumann kernel. These rely on boundary regularity of the Dirichlet problem, which is not available in Mathlib. The multiplier method of Ortega-Cerdà (2002) needs no boundary regularity.

**Main divergence:** weights are assumed `C²`. For Theorems 1–2 the paper allows any subharmonic weight with bounded Laplacian; Theorems 3–4 already assume `C²` in the paper.

See `formalization.yaml` for the full list of divergences and techniques, and `NOTEBOOK.md` for the errata and clarifications found in the source.

## Layout

| Path | Content |
|---|---|
| `blueprint/` | The plan: one Markdown file per module. Each has a detailed proof, the Lean statements and explicit dependencies. Start with `blueprint/README.md`. |
| `BerndtssonOrtegaCerda/Defs.lean` | All definitions appearing in the main statements. Imports only Mathlib. |
| `BerndtssonOrtegaCerda/**.lean` | The formalization (about 15,400 lines; 39 files). |
| `BerndtssonOrtegaCerda/Main.lean` | Re-exports the main theorems. |
| `Challenge.lean`, `Solution.lean`, `comparator/` | The self-contained statement file and the comparator setup (`comparator/README.md`). |
| `NOTEBOOK.md` | Errata, gaps, clarifications and simplifications found in the source (N-xx), and observations from the implementation (I-xx). |
| `formalization.yaml` | Metadata in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format. |
| `scripts/` | `make_challenge.py` (regenerates `Challenge.lean`) and `new_worktree.sh` (used during development). |

## Building

```sh
lake exe cache get   # once
lake build
```

The dependency `OrtegaCerdaMultipliers` is fetched by Lake from [joaquimortega/MR1949832](https://github.com/joaquimortega/MR1949832), pinned in `lakefile.toml`. That repository is private, so git needs GitHub credentials that can read it (e.g. `gh auth setup-git`).

Toolchain: Lean v4.35.0, Mathlib v4.35.0. `lakefile.toml` requires the companion project `OrtegaCerdaMultipliers` as a git dependency (same toolchain and Mathlib). Only `Uniform/Theorem6Unconditional.lean` imports it.

## License

Apache License 2.0 (see `LICENSE`), the same license as Mathlib.
