# M20 — Section 4: uniform norms (conditional on Theorems F and G)

**Lean file:** `BerndtssonOrtegaCerda/Uniform/Section4.lean`
**Status:** stretch goal (priority P5). The scaffold contains the definitions, a precise formulation of the external Theorems F/G *as used*, and the conditional statements of Theorems 5/6.
**Depends on:** M13, M18 (the L² constructions), M06 (Weyl), M03.

## Paper [pp. 124–126]

- **Theorem 5.** "If Γ is a separated sequence which satisfies the hypothesis of Theorem 2(a), then Γ is interpolating for `BF_φ`."
- **Theorem 6.** "Let Γ be a sequence in the disk which satisfies the hypothesis of Theorem 4(a). Then Γ is interpolating for `BF_φ(𝔻)`."

Their proofs use two external results:
- **Theorem F** ([Be3], uniform estimates for the canonical (L²-minimal) solution of `∂̄` in `ℂⁿ`);
- **Theorem G** ([Be2], the disc analogue).

The argument also uses:
1. the observation that `ψ̃` can be replaced by `(ψ−h)~ + h` for harmonic `h`, via the twist `v = u e^{-H/2}`;
2. an approximation of harmonic functions on discs by entire harmonic functions;
3. reduction to finite Γ, followed by "a normal family argument" (Montel).

## Why only conditional

* F and G are deep results from other papers. Formalizing them is a separate project.
* Even granting F and G as stated, the paper applies them to the **singular** weight `ψ = φ + v`, which has logarithmic poles. That requires a version of F for general plurisubharmonic weights, with `i∂∂̄ψ ≥ δ` in the sense of currents, and canonical solutions in `L²(e^{-ψ})` for such weights. Our ∂̄-engine (M08/M09) handles only `C²` weights off a discrete set.
* Step 2 (approximating harmonic functions on a disc by global ones, uniformly *in the estimate*) is asserted without proof.
* The normal-family argument needs Montel's theorem, which Mathlib lacks. It can be replaced by the minimal-norm trick of M13 only in the L² setting; for sup norms one needs a genuine compactness argument (Arzelà–Ascoli + Cauchy estimates).

## Plan of the conditional formalization

1. **Definitions.**
   - `IsCanonicalSol ψ u f`: `u ∈ L²(e^{-ψ})`, `∂̄u = f` weakly on ℂ, and `∫ u \bar H e^{-ψ} = 0` for every entire `H ∈ L²(e^{-ψ})`.
   - `TheoremF_plane`: a `Prop` quantifying over weights `ψ = φ₀ + ∑_{w∈Γ'} log|z − w|²·(…)`, in the class produced by our construction, with `lap ψ ≥ δ` off `Γ'`. It asserts `sup |u| e^{-ψ̃/2} ≤ C sup |f| e^{-ψ/2}`. *Exact form to be fixed when (if) this module is implemented; see the discussion above.*
2. **Theorem 5 (conditional).** `theorem5_of_F : TheoremF_plane → (hypotheses of Thm 2(a)) → IsBFInterpolating φ Γ`.
   - Finite Γ first: the canonical solution of `∂̄u = ∂̄f` satisfies both the L² estimate (so `u(z_j) = 0`, as in M13) and the uniform estimate.
   - Then exhaust Γ, using Arzelà–Ascoli on compacts.
3. **Theorem 6 (conditional, corrected statement).** Uses `IsDiskBFInterpolating` with the **corrected** data condition (see NOTEBOOK).

## Lean statements (scaffold)

```lean
/-- Hypothesis-form of Theorem F ([Be3], uniform estimates for the canonical solution of `∂̄`),
as used in the proof of Theorem 5 (to be refined).

**PLACEHOLDER.**  This is currently defined as `True`, so it carries no information and
`theorem5_of_F` below is, as stated, an *unconditional* claim of Theorem 5.  It must be replaced
by the precise formulation (quantifying over the weights `ψ = φ + v` produced by the
construction of M13, with `lap ψ ≥ δ` off `Γ`, and asserting
`sup |u| e^{-ψ̃/2} ≤ C sup |f| e^{-ψ/2}` for the canonical solution) before §4 is attempted;
see `blueprint/M20_Uniform.md`. -/
def TheoremF_plane : Prop := True

theorem theorem5_of_F (hF : TheoremF_plane) (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ)
    (hΓ : IsSeparated Γ) (ht : IsThinAvg φ Γ) : IsBFInterpolating φ Γ
```

(In the scaffold `TheoremF_plane` is left as an explicit `def … : Prop` with a precise docstring. It is **not** part of the comparator challenge unless §4 is completed.)
