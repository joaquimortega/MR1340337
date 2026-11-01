# Formalization of Berndtsson – Ortega-Cerdà (1995)

A Lean 4 / Mathlib formalization of

> B. Berndtsson, J. Ortega-Cerdà, *On interpolation and sampling in Hilbert spaces of analytic functions*, J. reine angew. Math. **464** (1995), 109–128. [doi:10.1515/crll.1995.464.109](https://doi.org/10.1515/crll.1995.464.109)

Page references ("p. 113") are to the journal pagination. The scanned PDF used during the work is not included in this repository.

## Status

All main results of Sections 2 and 3 and of the Appendix are formalized without `sorry`. They depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and are checked by [comparator](https://github.com/leanprover/comparator) against a self-contained statement file:

| Paper | Lean |
|---|---|
| Theorem 1(a),(b): thin ⇒ interpolating, dense ⇒ sampling in `F²_φ(ℂ)` | `BOC.theorem1a`, `BOC.theorem1b` |
| Theorem 2(a),(b): averaged conditions | `BOC.theorem2a`, `BOC.theorem2b` |
| Hörmander's L²-estimate for ∂̄ (used on p. 115) | `BOC.hormander` |
| Theorem E (Ohsawa) with the Appendix proof | `BOC.theoremE` |
| Theorem 3(a),(b): disc versions | `BOC.theorem3a`, `BOC.theorem3b` |
| Theorem 4(a),(b): averaged disc versions | `BOC.theorem4a`, `BOC.theorem4b` |

**Not formalized:** Section 4 (Theorems 5, 6, uniform norms). Its proofs rest on external results (Theorems F, G of [Be2], [Be3]) and are only sketched in the paper.

**Main divergence:** weights are assumed `C²`. For Theorems 1–2 the paper allows any subharmonic weight with bounded Laplacian; Theorems 3–4 already assume `C²` in the paper.

See `formalization.yaml` for the full list of divergences and techniques, and `NOTEBOOK.md` for the errata and clarifications found in the source.

## Layout

| Path | Content |
|---|---|
| `blueprint/` | The plan: one Markdown file per module. Each has a detailed proof, the Lean statements and explicit dependencies. Start with `blueprint/README.md`. |
| `BerndtssonOrtegaCerda/Defs.lean` | All definitions appearing in the main statements. Imports only Mathlib. |
| `BerndtssonOrtegaCerda/**.lean` | The formalization (about 12,000 lines; 30 files). |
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

Toolchain: Lean v4.35.0, Mathlib v4.35.0.

## License

Apache License 2.0 (see `LICENSE`), the same license as Mathlib.
