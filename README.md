# Formalization of Berndtsson – Ortega-Cerdà (1995)

Lean 4 / Mathlib formalization of

> B. Berndtsson, J. Ortega-Cerdà, *On interpolation and sampling in Hilbert spaces of analytic functions*, J. reine angew. Math. **464** (1995), 109–128. (`1995ReineAngewMath.pdf` in this folder.)

## Layout

| Path | Content |
|---|---|
| `blueprint/` | The plan: one Markdown file per module. Each has a detailed proof, the Lean statements and explicit dependencies. Start with `blueprint/README.md`. |
| `BerndtssonOrtegaCerda/Defs.lean` | All definitions appearing in the main statements. Imports only Mathlib. |
| `BerndtssonOrtegaCerda/**.lean` | The formalization, one file per blueprint module. |
| `BerndtssonOrtegaCerda/Main.lean` | Re-exports the main theorems. |
| `Challenge.lean`, `Solution.lean`, `comparator/` | The self-contained statement file and the [comparator](https://github.com/leanprover/comparator) setup. |
| `NOTEBOOK.md` | Errata, gaps, clarifications and simplifications found in the source while formalizing. |
| `formalization.yaml` | Metadata in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format. |

## Building

```sh
lake exe cache get   # once
lake build
```

## Checking the main results with comparator

See `comparator/README.md`.
