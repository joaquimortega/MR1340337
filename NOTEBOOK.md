# Formalization notebook

**Source:** B. Berndtsson, J. Ortega-Cerdà, *On interpolation and sampling in Hilbert spaces of analytic functions*, J. reine angew. Math. 464 (1995), 109–128.

This notebook records everything noticed in the source while formalizing it:
- mistakes and typos;
- gaps or steps needing clarification;
- possible simplifications or generalizations;
- places where the formalization deliberately diverges.

Page numbers are the journal's.

**Verification.** All claims about what the paper literally prints were first made from a poor GDZ scan. They were then re-checked against 300-dpi renders of the publisher's copy (de Gruyter, doi:10.1515/crll.1995.464.109); see "Verification against the publisher's copy" at the end of the Section-4 entries.

Each entry has a **type**:
- **T** typo;
- **E** erratum (a statement that is false as written);
- **G** gap / implicit step;
- **S** simplification;
- **X** generalization;
- **D** formalization divergence.

Each entry also has a **status**:
- **confirmed** — checked by hand, and by the formalization where indicated;
- **open** — to be re-checked once the corresponding Lean proof is done.

---

## Section 2 (the plane)

### N-01 (T, confirmed) — p. 112, definition of "thin"
The display reads `n(Γ ∩ Δ(z,r))^μ / r² < Δφ(z) − δ`. The exponent `μ` is a stray symbol. The intended condition is `n(Γ ∩ Δ(z,r))/r² < Δφ(z) − δ`, symmetric to the definition of "dense" on p. 111. With `μ` the definition would not reduce to Theorem A for `φ = α|z|²`.

### N-02 (T, confirmed) — p. 115 and eq. (3) on p. 116: a missing factor π
The text says "As before `ψ ≤ φ` but this time we have `Δψ ≤ ν − δ`".
- Since `ψ = πv + φ` and `Δv = ν − ν∗χ_r`, we have `Δψ = πν − πν∗χ_r + Δφ < πν − δ`.
- Accordingly (3) should read `δ ∫|h|²e^{-ψ} ≤ π ∫|h|² e^{-ψ} dν`.

This is harmless, since the constant is absorbed in (4).

### N-03 (G, confirmed; refined after review) — p. 113–116: regularity of the auxiliary weights
(Precisely: for the paper's φ, which is only `C^{1,α}`, the correct statement is "`ψ − φ` is `C^{1,1}` off Γ". Even for smooth `φ` the weight `ψ` is not `C²`.)

- `u_r = (χ_r − δ₀)∗E` is only `C^{1,1}` across `|z| = r`. So `ψ = πv + φ` is `C^{1,1}` off Γ, not `C²`.
- In the sampling part, `ν = t∑(πε²)⁻¹ χ_{Δ(0,ε)}(z − z_j)` has a discontinuous density, so `ψ` is again only `C^{1,1}`.

Two steps then need justification with weak second derivatives:
- Hörmander's theorem with weight ψ (p. 115);
- the integration by parts `∫ g(z/R) ΔU = ∫ R⁻² (Δg)(z/R) U` together with `ΔU ≥ −UΔψ` (p. 116).

Both are standard but not immediate.

**Formalization:** we replace `χ_r` by a smooth radial kernel `ρ`, and the step functions in `ν` by smooth bumps. All weights become `C²` (in fact `C^∞` up to φ). The density hypotheses transfer by pointwise comparison `ρ ≤ (1+η)χ_r` or `ρ ≥ (1−η)χ_r` (blueprint M10, M11).

### N-04 (G, confirmed) — p. 116: "choose t so close to 1 that `πν∗χ_r > Δφ + δ/2` for some large r"
After smoothing `ν` at scale `ε`, `ν∗χ_r(z)` counts points of `Γ ∩ Δ(z, r − ε)` fully but those in the annulus `r − ε < |z − z_j| < r + ε` only partially. So the density at the *same* radius `r` does not directly give the inequality: one has to pass to radius `r + ε`, or similar. The phrase "for some large r" hints at this. It is correct but deserves a line of proof. In our formalization the kernel comparison in M11 makes it explicit.

### N-05 (S, confirmed) — p. 115: "Since `Δ log U ≥ −Δψ` it follows that `ΔU ≥ −UΔψ`"
This uses subharmonicity of `log|h|²` and the chain rule for `log U`, which is delicate at zeros of `h`. There is an exact identity valid everywhere, with no subharmonicity needed:
`Δ(|h|²e^{-ψ}) = |h' − h ∂ψ/∂z|² e^{-ψ} − |h|² e^{-ψ} Δψ`
(Δ = ∂∂̄, h holomorphic, ψ ∈ C² real). It gives `ΔU ≥ −UΔψ` directly (blueprint M01, (W14)). The same holds in the disc with `Δ̃`.

### N-06 (X, confirmed) — Theorems 1 and 2: subharmonicity of φ is not used
The proofs of Theorems 1 and 2 use only that `Δφ` is bounded.
- Thm 1(a): thinness forces `Δφ ≥ δ > 0` anyway.
- Thm 1(b) and Thm 2: no lower bound on `Δφ` is used at all.

So the hypothesis "φ subharmonic" can be dropped: `|Δφ| ≤ M` suffices. Our Lean statements keep `0 ≤ Δφ` (`GoodWeight`), for fidelity to the source.

### N-07 (G, confirmed) — p. 114: uniformity of the constant in the local Riesz decomposition
`|φ − φ(z_j) − 2Re G_j| ≤ C` on `Δ_j` is used with `C` *independent of j*. This holds because the Green potential of `Δφ` on a disc of radius `ε₀` is bounded by `C·sup|Δφ|·ε₀²`, but the paper does not say so.

**Formalization:** we prove `|φ − φ(a) − 2Re G| ≤ 16·M·R·R'` on `B(a,R)` from `|Δφ| ≤ M` on `B(a,R')`. The proof avoids Green potentials:
- the Cauchy transform of `χΔφ` is a bounded `∂̄`-primitive;
- `∂φ/∂z − T` is holomorphic, by Weyl's lemma;
- `G` is its primitive (blueprint M07).

### N-08 (G, confirmed) — p. 115: "Moreover `U(z_j) = 0` for each `z_j` since `e^{-ψ} ∼ 1/|z − z_j|²` near `z_j`"
- `U` is a priori only an `L²_loc` function, so point values need justification. Near `z_j` one has `∂̄U = ∂̄f = 0` (since `f = f_j` on `Δ(z_j, ε₀/2)`), so `U` is holomorphic there (Weyl's lemma). Then `∫|U|²|z−z_j|^{-2} < ∞` forces `U(z_j) = 0`.
- More seriously, Hörmander's theorem is applied with the **singular** weight ψ, which has `Δψ ⊇ π∑δ_{z_j}`. This is fine in Hörmander's general version for subharmonic weights, but requires approximation arguments.

**Formalization:** we solve the ∂̄-equation on `Ω = ℂ∖Γ`, where ψ is `C²`, and recover holomorphy of `h` and `U(z_j) = 0` from an L² removable-singularity lemma (blueprint M06, M13).

### N-09 (G, confirmed) — p. 116–117: independence of the constants from ε and t
The absorption argument needs the constant `C` in (ii') `|ψ − t log ε² − φ| ≤ C` to be independent of `ε` and `t`. In (i') the paper does write `C_ε`, so it is aware of the dependence there; the issue concerns only (ii') and (4). Otherwise `Cε^{2−2t}` need not be small. This is true (scaling of the bump's potential), but the paper does not mention it. Likewise for `C` in (4).

### N-10 (G, minor) — p. 117: Cauchy's estimate
"`sup_{|z−z_j|<ε} |g_j'|² e^{-φ(z_j)} ≤ C ∫_{|z−z_j|<1} |g_j|² e^{-φ(z_j)}`" is valid for `ε ≤ 1/2`, say, with `C` absolute. The final choice "ε small enough" makes this automatic.

### N-10b (T, minor) — p. 115, middle display
"`∫|∂̄f|²e^{-φ} ≤ C′∑|c_j|²e^{-φ(z_j)}|∂̄g(z−z_j)|² ≤ C″A`" lacks an integral sign in the middle term. The same sentence silently uses `ψ ≥ φ − C` on the support of `∂̄f`, i.e. the annuli `ε₀/2 ≤ |z − z_j| ≤ ε₀`. That follows from (ii).

### N-10c (G, minor) — p. 116–117: notation
`G_j` and `g_j = he^{-G_j}` are reused for a Riesz decomposition on `|z − z_j| < 1`, whereas on p. 114 `G_j` lives on a disc of radius `ε₀`. Uniformity in `j` again needs the argument of N-07.

### N-10d (G, minor) — p. 117: "The other inequality is trivial since we have assumed that Γ is separated"
The upper sampling bound `∑|h(z_j)|²e^{-φ(z_j)} ≤ B‖h‖²` also needs `Δφ` bounded. Bounded `Δφ` controls the oscillation of φ on discs, through the local holomorphic approximation (N-07). Separation alone is not enough. Heuristically, for `φ = |z|⁴` the Bergman kernel on the diagonal grows like `Δφ(z) e^{φ(z)} ≍ |z|² e^{φ(z)}`. So normalized peak functions at the points of a lattice make the ratio grow like `|z_j|²`. Our proof (M12 Step E) uses both.

### N-11 (G, minor) — Theorem 1: the meaning of "Δφ(z)" in the density conditions
For a general subharmonic φ with bounded Laplacian, `Δφ` is an `L^∞` density, defined only almost everywhere. The conditions "for all z" in the definitions of thin/dense then need a convention. **Formalization:** `Δφ` is a bounded function `Λ`, given up to null sets, and the conditions are required for almost all `z` (`IsThinAE`, `IsDenseAE`). This is the weakest reading, so it gives the strongest theorem. It is also equivalent, after changing `r` and `δ`, to the condition for all `z` and some representative of `Δφ` (blueprint M24, §1). Theorems 2 and 5 only use averages over discs and need no convention. (Until 2026-12-25 we assumed `φ ∈ C²`; those theorems are kept as the first step.)

---

## Section 3 (the disc)

### N-12 (T, confirmed) — p. 120: definition of ν
"Let `ν(z) = π ∑ (1 − |z_i|²) δ_{z_i}(z)`" should read `π ∑ (1−|z_i|²)² δ_{z_i}`, as on p. 119. Only with the square does `Δ̃(ν∗E) = ν` produce the singularity `log|φ_{z_j}(z)|²` with coefficient 1 at each `z_j`.

### N-13 (T, confirmed) — p. 121 and p. 122: wrong theorem numbers
- p. 121: "If the sequence `z_j` satisfies the hypothesis in Theorem 4(a)" should read "Theorem 3(a)". At this point the paper is proving Theorem 3, whose hypothesis is thinness with respect to `Δ̃φ`.
- p. 122: "The hypothesis on ν from Theorem 4(b)" should read "Theorem 3(b)".

### N-14 (cosmetic, confirmed by referee) — p. 121: `∂g(φ_{z_j}(z))`
(The same unbarred `∂` appears in "`|∂g| ≤ C_{ε₀}`" on pp. 114 and 121.)
One would expect `∂̄g(φ_{z_j}(z))`. Since the cut-off `g` is real, `|∂g| = |∂̄g|`, so the inequality is correct as written. This is notation only.

### N-14b (T, confirmed) — p. 121: "Since `∂̄f` vanishes when `ρ(z, z_j) < ε₀`"
This should be `ε₀/2`: `g ≡ 1` only on `|·| < ε₀/2`, so `∂̄f` is supported in `ε₀/2 ≤ ρ(z,z_j) ≤ ε₀`. The plane analogue on p. 115 correctly says `Δ(z_j, ε₀/2)`.

### N-15 (T, confirmed) — p. 123, first display
"`δ/2 ∫ |h|² e^{-φ}/(1−|z|²) dm ≤ δ/2 ∫ |h|² e^{-ψ} dm ≤ ∫ |h|² e^{-ψ} dν_ε`". Both the middle and the right-hand terms lack the factor `1/(1−|z|²)`. Without it the first inequality is false in general, since `1/(1−|z|²)` is unbounded. The correct chain is
`δ/2 ∫|h|²e^{-φ}/(1−|z|²) ≤ δ/2 ∫|h|²e^{-ψ}/(1−|z|²) ≤ ∫ |h|² e^{-ψ} ν_ε /(1−|z|²) dm`.
This is consistent with the next display ("Taking into account (7)…").

### N-16 (G, confirmed) — p. 122–123: the cut-off argument in the disc
The cut-offs `g_r` need, besides "`Δ̃g_r` uniformly bounded", the gradient bound `|∂̄g_r| ≲ 1/(1−|z|)` on the transition region. The claim `lim ∫ Δ̃((1−|z|²)g_r) U dλ ≤ 0` rests on
`Δ((1−|z|²)g) = −g − 2Re(z̄ ∂̄g) + (1−|z|²)Δg`
together with `U ∈ L¹(dm/(1−|z|²))`. The first term is `≤ 0`; the other two tend to 0 by dominated convergence. A natural choice is `g_r(z) = χ((1−|z|²)/(1−r²))`.

### N-17 (G, confirmed; corrected after review) — p. 120: `Δ̃(φ∗ξ_r) = (Δ̃φ)∗ξ_r`
The justification "since `Δ̃(φ(ϕ)) = (Δ̃φ)∘ϕ`" is incomplete. In `(φ∗ξ_r)(z) = ∫ ξ_r(φ_z(ζ))φ(ζ)dλ(ζ)`, the map `z ↦ φ_z(ζ)` is not holomorphic in `z`. One needs either:
- to write `(φ∗ξ_r)(z) = ∫ ξ_r(η) φ(φ_z η) dλ(η)` and use that `(z,η) ↦ φ_z(η)` is real-analytic, together with an averaging argument over rotations; or
- `|φ_z(ζ)| = |φ_ζ(z)|` and self-adjointness of `Δ̃` with respect to `dλ`, as in our M19, for smooth kernels.

(An earlier version of this entry also claimed that `φ∗ξ_r` need not be `C²`. That is **wrong**, as the M15–M20 referee pointed out: the first representation shows `φ∗ξ_r ∈ C²(𝔻)` whenever `φ ∈ C²(𝔻)`.)

**Formalization:** we use smooth invariant kernels `K̃` close to `ξ_r` in `L¹(λ)` (blueprint M17, M19). The commutation is then a clean integration by parts.

### N-14d (S, minor) — p. 120: the domain of `G_j`
`G_j` is required on `ρ(z,z_j) ≤ 2ε₀`, but `ρ < ε₀` suffices for the gluing.

### N-17b (G, confirmed) — p. 122: "We can choose r and t close enough to one and ε small enough so that `ν_ε ∗ ξ_r > Δ̃φ + δ/2`"
`r` is fixed by the density hypothesis, so it cannot be chosen. Moreover, smoothing `ν` at scale `ε` loses part of the mass of points with `|φ_z(z_i)|` close to `1/2` or to `r`: `ξ_r` jumps there, by `log 4 / c_r` at `1/2`. So the inequality needs an argument of the kind discussed in N-04. **Formalization:** we smooth the *kernel* (`K̃`, M17) rather than `ν`, and use separate small bumps `β_ε`.

### N-17c (T, minor) — p. 123: "`sup_{|z − z_j| < ε}`"
This should be `sup_{ρ(z,z_j) < ε}`.

### N-18 (G, minor) — p. 119: the parameter r
`ξ_r` is defined only for `1/2 < r < 1`. The definitions of thin/dense in the disc implicitly require `r > 1/2`.

### N-19 (G, confirmed) — Theorem E: hypothesis and constant
- Theorem E assumes `Δ̃ψ > δ` (strict); the Appendix assumes `Δψ ≥ δΔφ₀` (non-strict). These coincide, up to strictness, since `Δφ₀ = (1−|z|²)^{-2}`. The formalization uses the non-strict version, which is what the Appendix proves.
- The Appendix's constant is `(1 + 2/δ)/(δ/2) = 2/δ + 4/δ²`, written as `C/δ²`. That holds for `δ ≤ 1`.
- The Appendix uses (9) for the weight `ψ + φ₀`, i.e. Hörmander's estimate for that weight. For `C²` weights, (9) is just integration by parts. For general subharmonic ψ an approximation is needed; the Appendix does not mention it. **Formalization:** `theoremE` for `ψ ∈ C²`, and `theoremE_general` for every subharmonic `ψ` with `Δ̃ψ ≥ δ` (M26, I-24).

---

## Section 4 (uniform norms)

### N-20 (E, confirmed; also checked by an independent referee) — p. 125: definition of interpolation for `BF_φ(𝔻)`
The paper defines:
- `BF_φ(𝔻) = {f ∈ H(𝔻) : sup_𝔻 |f(z)|² e^{-φ} ≤ C}`;
- Γ interpolating if "for any sequence `{c_j}` such that `sup |c_j|² e^{-φ(z_j)} (1 − |z_j|²) ≤ C` there is `f ∈ BF_φ` with `f(z_j) = c_j`".

As written, the property fails for every infinite Γ:
- Take `c_j := e^{φ(z_j)/2}(1−|z_j|²)^{-1/2}`. It satisfies the data condition.
- But any `f` with `f(z_j) = c_j` has `|f(z_j)|² e^{-φ(z_j)} = (1−|z_j|²)^{-1}`, which is unbounded since `|z_j| → 1`.

(If Γ has an accumulation point inside `𝔻`, interpolation fails anyway, by the identity theorem.)

The factor `(1−|z_j|²)` must be dropped: data condition `sup|c_j|²e^{-φ(z_j)} ≤ C`. The referee confirmed this choice in three ways:
- The Theorem G argument, with `η ≍ 1/(1−|z|²)` and `|∂̄f| ≲ |c_j| e^{(φ−φ(z_j))/2}/(1−|z_j|²)`, produces exactly this data condition.
- The sharpness check below holds.
- The alternative fix (putting `(1−|z|²)` into the `BF` norm) amounts to the statement for `φ + log 1/(1−|z|²)`. That is true but not sharp. With this correction, for `φ = α log 1/(1−|z|²)` Theorem 6 reads: `D⁺ < α` implies interpolation in the growth space `sup |f|²(1−|z|²)^α < ∞`. That is Seip's sharp sufficient condition, in the paper's normalization of `D⁺`. **Formalization:** `IsDiskBFInterpolating` uses the corrected condition.

### N-21 (T, minor) — p. 125: mixed exponents
"`sup |u|² e^{-φ} ≤ C sup |∂̄f|² e^{-ψ/2} ≤ C sup |c_j|² e^{-φ}`" mixes `e^{-ψ}` and `e^{-ψ/2}`. Presumably it means `sup|u|e^{-φ/2} ≤ C sup|∂̄f|e^{-ψ/2} ≤ C sup|c_j|e^{-φ(z_j)/2}`, consistent with Theorem F.

### N-22 (G, confirmed) — p. 125: gaps in the proof of Theorem 5
1. Theorem F is applied to the singular weight `ψ = φ + v`. Theorem F as quoted is for arbitrary plurisubharmonic `ψ`, log poles included, so this is *not* a gap in the paper. It is a limitation of our formalization, whose ∂̄-machinery handles only weights that are `C²` off a discrete set.
2. "It is even enough to assume that h is harmonic in `Δ_z`, since any such h can be approximated by functions that are globally defined": the approximation must be uniform enough to pass to the limit in the canonical solution. This is not argued.
3. "By a normal family argument": for sup norms this needs Montel's theorem (Arzelà–Ascoli with Cauchy estimates), together with the observation that the constants do not depend on the number of points.

4. The proof of Theorem 5 (p. 124) writes `v(z) = (ν − ν∗χ_r)∗E`, `ψ = φ + v` and `Δψ = Δφ + ν − ν∗χ_r ≥ δ + ν`.
   - **A slip.** In Section 2, `E = π⁻¹ log|z|²`, and Section 2 uses `ψ = πv + φ`. With `ψ = φ + v` as printed, each pole has coefficient `1/π`, so `e^{-ψ}` is locally integrable at `z_j`, and the claim "u(z_j)=0 from the L² estimate of section 2" (p. 125) would fail. The intended weight is `ψ = φ + πv`, and the Δψ display is then off by the same factor. (Found on re-reading the publisher's copy.)
   - **The pointwise bound.** The display `Δψ ≥ δ + ν` is the hypothesis of Theorem 1(a). Theorem 5, however, assumes the *averaged* hypothesis of Theorem 2(a). The reduction `φ → φ∗χ_r` (as in the proof of Theorem 2) is left implicit. The same holds for Theorem 6 versus Theorem 4(a). The factor `π` is again missing in `Δψ` (cf. N-02).

Section 4 is a sketch. **Formalization:** Theorem 5 fully (M20 + M21); Theorem 6 conditionally on Theorem G (M20, M22).

### N-30 (G, confirmed against [Be2]) — p. 126: Theorem G is quoted for more weights than its source covers
The paper quotes Theorem G for "ψ subharmonic in the disc", and the proof of Theorem 6 applies it, like Theorem F in Theorem 5, to the singular weight `ψ = φ + πv`, which has log poles at the points of Γ.
- **The source covers only smooth weights.** [Be2] (Berndtsson, Duke Math. J. 66 (1992), Theorem 4, p. 241) assumes implicitly `ψ ∈ C²(𝔻)`. The last section of its proof (p. 255) relaxes `C²` up to the boundary to `C²` in the open disc. Log poles are not covered.
- **The gap is easily bridged.** Divide out the nodes with a finite Blaschke product `B_S` (blueprint M22). Solve `∂̄W = ∂̄f_S / B_S` canonically for the smooth weight `ψ₀ = ψ − log|B_S|²` and put `u = B_S W`. Then `|u| e^{-ψ/2} = |W| e^{-ψ₀/2}`, `u` vanishes on `S`, and the data norms match the same way.
- **Two minor differences between the quotation and [Be2]:**
  - [Be2] states `ψ̃(z) = sup_{|ζ−z| < (1−|z|)/2} ψ(ζ)`, a Euclidean disc. The paper uses the pseudo-hyperbolic disc `ρ(z,ζ) < 1/2`, which contains the Euclidean one (`ρ < 1/(2+|z|)` there). [Be2]'s own proof (Prop. 5.4, via the automorphism `F_z`) yields the pseudo-hyperbolic version, so both are correct.
  - [Be2]'s Prop. 5.4 says "smooth", while Theorem 4 says `C²`.
- **Laplacian.** [Be2]'s Δ is `∂²/∂z∂z̄` (p. 243), the same normalisation as in the paper.

---

### Verification against the publisher's copy, and further minor items

All entries above that quote the paper were re-checked against 300-dpi renders of the de Gruyter copy.

**Confirmed verbatim:** N-01, N-02 (the measure ν, not the potential v, in "`Δψ ≤ ν − δ`"), N-10b, N-12, N-13, N-14b, N-15, N-17c, N-20, N-21.

**Removed entry.** An entry claiming that p. 121 reads "`Δ̃φ + v − v∗ξ_r`" (with the potential v) came from the poor scan. The publisher's copy has the measure ν, as it should, and the entry was removed.

New minor items (typographical):
- **N-25 (T) — references.** p. 124 cites "[S1]", but the list has only [S]. p. 118 cites "[St]", but the list has "[Sto]" (Stoll). "Donelly" should be "Donnelly" (p. 110 and the reference [D-F]).
- **N-26 (T) — variable names.** pp. 110 and 117 define `F²_φ = {h ∈ H : ‖f‖²_φ = ∫|f|²e^{-φ} < ∞}`, mixing `h` and `f`.
- **N-27 (T) — wording.**
  - p. 110: "space of space of all sequences", "Seip et el.";
  - p. 118: "morover";
  - pp. 124–125: "A subsequence Γ" should be "A sequence Γ";
  - p. 125: "a function f in `BF_φ`" for the disc space `BF_φ(𝔻)`.
- **N-28 (T) — fonts.** p. 118: `φ_z` and `ϕ_z` alternate for the same automorphism. pp. 122–123: the cut-offs are written `g_r` and then `g`, and their parameter `r → 1` clashes with the fixed `r` of `ξ_r`.
- **N-29 (T?, low confidence) — p. 126.** "[Be3] … requires that `Δ̃φ > 4`" probably means `Δ̃ψ > 4`, the weight in that theorem.

Conventions in the formalization that the paper leaves open (D):
- `ξ_r` is set to 0 on the circles `|ζ| = 1/2` and `|ζ| = r`, where the paper leaves it undefined. This matters only for the point sums `ν∗ξ_r`, for points with `|φ_z(z_i)|` exactly `1/2` or `r`.
- The sampling definitions (pp. 110, 117) say only "constants A and B". We require `A > 0`, which is clearly intended ("injective, with closed range").
- Theorem F's `ψ̃` is the supremum over `|ζ − z| < ε₀/2` in the paper (p. 124). The formal `TheoremF` uses radius 1, which gives a weaker hypothesis (see M20).

## General simplifications discovered while planning

### N-23 (S) — A single ∂̄ engine
Hörmander's estimate (p. 115), Theorem E (p. 121) and the "standard functional analysis argument" (p. 127) all follow from one abstract lemma (Hahn–Banach + Riesz). It turns an a-priori inequality `∫|γ|²/K ≤ ∫|∂̄γ|²/w` on test functions into a weak solution with `∫|U|²w ≤ ∫|g|²K`. Only the a-priori inequality changes:
- (9) for Hörmander;
- the Appendix computation for Theorem E.

### N-24 (S) — Potentials by one-dimensional formulas
All potentials of radial kernels can be written explicitly through the mass function `m(t)` of the kernel: `w(z) = log|z|² + S(|z|²)` with `S' = −m(t)/t`. Then:
- `Δw = πδ₀ − πρ`, where `ρ` is the kernel's probability density, follows from `(tS')' = −m'`;
- `w ≤ 0` follows from `W' = (1 − m)/t ≥ 0` and `W(b) = 0`. This replaces convolution with the fundamental solution and the sub-mean-value argument for `v ≤ 0`. The comparison needed for `v ≤ 0` in the sampling weight reduces to a comparison of mass functions.

---

## Log of issues found *during* the Lean implementation

These are observations made by the implementers while proving the modules. They concern the proofs written for the formalization, not errors in the paper. Some suggest simplifications of the standard arguments.

### I-01 (M01) — Unused regularity
The decomposition `Df(z)w = ∂f·w + ∂̄f·w̄` and `Dφ(z)w = 2Re(∂φ·w)` hold for *every* `f`. When `f` is not differentiable, `fderiv = 0` and both sides vanish. Many Wirtinger identities therefore need no hypotheses.

### I-02 (M05) — The Cauchy transform is antisymmetric without separated supports
For integrable `f` and continuous compactly supported `g`: `∫ g·C[f] = −∫ f·C[g]`. The proof uses the uniform bound `∫_K |w−z|⁻¹ dm(w) ≤ 2π + m(K)`, valid for all `z`. This single Fubini lemma gives both:
- the weak equation `∂̄C[f] = f`;
- the local step of Weyl's lemma, which then works on `B(a,R/2)` instead of `B(a,R/4)`.

### I-03 (M05) — Pompeiu's formula in polar coordinates
Pompeiu's formula `α = C[∂̄α]` was proved directly in Mathlib's polar chart, with angles in `(−π, π)`. The ingredients are:
- the identity `2∂̄α·e^{−iθ} = Dα(e^{iθ}) + i·Dα(ie^{iθ})`;
- FTC in the radius on `(0,∞)`;
- one Fubini swap.

No circle-average derivative and no periodicity bridge are needed.

### I-04 (M06) — Vanishing at the removable point
`U(a) = 0` follows directly from non-integrability: if `U(a) ≠ 0`, then `|U| ≥ |U(a)|/2` near `a`, contradicting `∫|U|²/|z−a|² < ∞`, since `∫ |z−a|^{-2} = ∞`.

### I-05 (M10) — The radial Laplacian formula holds at the origin
`t·g(t) = m(t)` holds for *all* real `t`. So `lap(S(|z|²)) = −p(|z|²)` holds at `z = 0` with no case distinction.

### I-06 (M11) — The density transfer needs only an upper bound on Δφ
The transfer from disc counts to smooth kernels uses only `Δφ ≤ M` (and `M ≥ 0`), not `Δφ ≥ 0`. This confirms N-06.

### I-07 (M09) — A precedence bug in a statement, caught by its proof
The first scaffold version of the Bochner–Kodaira identity read `∫ z, A z + ∫ z, B z`. Lean parses this as `∫ z, (A z + ∫ z', B z')`, which makes the statement false. The implementer proved the parenthesized version, and the statement was corrected. A scan of all statements found no other occurrence. (Formalization lesson, not a paper issue.)

### I-08 (M08/M09) — The duality step needs no weighted measure
The "standard functional analysis argument" (Appendix) is cleanest in the unweighted space `L²(Ω)`:
- the operator is `γ ↦ w^{-1/2}∂̄γ`;
- the solution is `U = w^{-1/2}·conj(u)`, with `u` the Riesz representative.

The identity `∫_Ω |U|²w = ‖u‖²` then holds exactly, and no `withDensity` measure is needed. The Bochner–Kodaira pointwise identity closes by `ring` once conjugation is pushed through. It uses `∂∂̄γ = ∂̄∂γ` and `∂̄∂ψ = Δψ`.

### I-09 (M12) — Theorem 1(b) fully formalized
Confirms N-02, N-04, N-09, N-10 and N-10d. Two implicit points of the paper's argument on pp. 116–117 had to be made explicit:
- **(a)** Passing from `lim_R ∫ g(z/R) ΔU = 0` to `∫ UΔψ ≥ 0` needs `UΔψ ∈ L¹`. This follows from a uniform bound on `Δψ`, available because our weights are built from bounded kernels, plus dominated convergence.
- **(b)** In the absorption, `t` must be fixed *before* `ε`. With `t = t₀ = (M+δ/2)/(M+δ)` one then chooses `ε` with `ε^{2−2t₀}` small. This uses `ε²·e^{−t₀ log ε²} → 0`. The sampling constant is `A = δ/(4D)` with `D` depending only on `M, δ`, the separation and the kernel.

Summing the local estimates over the discs `B(z_j, 1)` uses the bounded overlap provided by separation (M04). The paper leaves this implicit.

### I-10 (M14) — Theorem 2 via differentiation under the integral sign
`φ_r = φ ∗ χ_r` is handled by differentiating twice under the integral sign over the fixed ball, not by convolution lemmas (φ is not compactly supported). `|φ_r − φ| ≤ 128 M r²` follows from the local holomorphic approximation (M07) and the mean value property of `Re G`.

*Mathlib note:* in Mathlib v4.35.0, `ContinuousENorm (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)` fails to synthesize. Lemmas about integrals of second derivatives were therefore stated generically for `ℂ →L[ℝ] E` and then instantiated.

### I-11 (M13) — Theorem 1(a) fully formalized
Confirms N-03, N-06 and N-08. In the paper's step "the right hand side is dominated by some constant times `∫|∂̄f|²e^{-φ}`" (p. 115), one needs the *lower* bound `ψ ≥ φ − C` on the support of `∂̄f`. The paper never states it. It follows from (ii) on the annuli `ε₀/2 ≤ |z − z_j| < ε₀`, together with separation (the other points are at distance `≥ ε₀`). See also N-10b.

The final interpolating function is assembled as follows:
- `h := H` off Γ, where `H` is the holomorphic representative of `f − U` given by Weyl on `Γᶜ`;
- `h(z_j) := c_j`.

`h` is holomorphic across each `z_j` because `f − H` has a removable singularity with value 0 there (L² removability, M06).

### I-12 (M16) — Theorem E fully formalized
Following the Appendix:
- Apply the a-priori estimate (9) to `Φ = ψ + φ₀` and `α = γ(1 − |z|²)`.
- Then use M08's duality with `w = e^{-ψ}/(1−|z|²)` and `K = C_δ e^{-ψ}(1−|z|²)`, where `C_δ = 2/δ + 4/δ²`.

Remarks:
- After the substitution, `∂̄α = (1−|z|²)∂̄γ − zγ`. The cross term only needs `|z|² ≤ 1`, so the paper's inequality (10), `Δφ₀ ≥ |∂φ₀|²`, is used only in the trivial form `|z|² ≤ 1`. This is a mild simplification.
- The Appendix writes `∂/∂z` where the conjugate convention of (9) is meant. This is cosmetic (cf. N-19).

### I-13 (M18a) — Theorem 3(a) fully formalized
The structure parallels Theorem 1(a):
- the weight is `φ + Σ_w wFn(φ_w(z))`;
- the cut-offs `χ(φ_w(z))` glue the local interpolants;
- Ohsawa's estimate (M16) is applied on `Ω = 𝔻 ∖ Γ`;
- Weyl's lemma and L² removability give `U(z_j) = 0`.

The local weighted Bergman inequality in the disc needs no change of variables. It works on the Euclidean ball `B(w, s(1−|w|²)/2)`, which lies inside the pseudo-hyperbolic disc, and compares `1 − |z|²` with `1 − |w|²` there.

### I-14 (M18b) — Theorem 3(b) fully formalized; a simpler cut-off argument than p. 122–123
Confirms N-15: the factor `1/(1−|z|²)` is essential.

N-16 simplifies. Use the radial cut-off `α_s(z) = (1−|z|²) χ((1−|z|²)/s) = s·B((1−|z|²)/s)`, with `B(x) = xχ(x)`. Then
`Δα_s = −B'(x) + |z|² B''(x)/s`, where `x = (1−|z|²)/s`.
Only the one-sided bound `Δα_s ≤ K/(1−|z|²) · 1_{1−|z|² ≤ s}` on `𝔻` is needed. The negative term `−g·U` is handled by its sign, and no separate gradient estimate for the cut-off is required.

Constraints the proof places on `ε`:
- `ε² ≤ t₁` (the inner radius of the smooth kernel), so that `ψ ≤ φ`;
- `ε ≤ ε_s/2`, where `ε_s` is the separation constant, for (7);
- `ε ≤ 1/16`, for the local estimate.

The constant in (7) is uniform in `t ∈ (0,1)` and `ε`, as the absorption requires (cf. N-09).

### I-15 (M19) — Theorem 4 fully formalized; the gap of N-17 made precise
We use `φ' = φ ∗ K̃`, with `K̃` the smooth kernel of M17. Its closeness to `ξ_r` needs no limit argument:
- `0 ≤ K̃ ≤ xiRaw_r / c̃`, and both kernels have λ-mass 1;
- hence `|f∗K̃ − f∗ξ_r| ≤ M(c_r/c̃ − 1)` for `0 ≤ f ≤ M`.

The identity `Δ̃(φ∗K) = (Δ̃φ)∗K` (paper p. 120) needs two steps the paper omits:
1. **Differentiating in `z` under the integral.** `z ↦ φ_z(ζ)` is not holomorphic in `z`. One first uses radiality, `K(φ_z ζ) = K(φ_ζ z)`, so that `Δ̃_z [K(φ_ζ z)] = (Δ̃K)(φ_ζ z)` by Möbius invariance. Dominating the derivatives requires joint `C²` regularity in `(z, ζ)` and compact support of `K` in 𝔻.
2. **Self-adjointness of `Δ̃` with respect to `dλ`.** This is Green's identity, which moves `Δ̃` from the kernel onto `φ`. It needs `K∘φ_z` compactly supported in 𝔻 and `φ ∈ C²`.

For the paper's discontinuous `ξ_r`, step 2 would also need an approximation argument; smoothing the kernel avoids it.

### I-16 (M20) — Formalizing the external Theorems F and G as hypotheses
Theorems 5 and 6 are formalized *conditionally* on `Prop` versions of Theorems F ([Be3]) and G ([Be2]). These versions were designed to be implied by the statements quoted in the paper. They restrict to weights with finitely many log poles and to smooth compactly supported data, and they require pointwise premises but give only a.e. conclusions.

An independent review found that the first version of `TheoremG` was **false**. With `Δψ₀ ≡ 0` allowed, `η ≡ 0`, so the premise `|f|e^{-ψ/2} ≤ B·η` holds with `B < 0`. This forces `C ≤ 0`, which the canonical solution `z̄` of `∂̄u = 1` (for the weight `−log(1−|z|²)`) contradicts. The paper's `sup(|f|/η)e^{-ψ/2}` is always `≥ 0`, so the paper's G does not imply that version.

Fixed by requiring `Δψ₀ > 0`, which makes `η > 0`. Otherwise `theorem6` would have been vacuously true. (Formalization lesson, not a paper issue.)

The paper's "harmonic replacement" step for Theorem 5 (p. 125, N-22.2) turns out to be exact rather than a limit argument. Twisting by `e^{-P}` with `P` a *polynomial* (a Taylor polynomial of the local holomorphic approximation of φ) keeps the weight in the class and leaves `|f|e^{-ψ/2}` and `Δψ₀` unchanged. A countable family of centres then gives the a.e. bound. So N-22.2 is resolved.

### I-17 (M20) — Theorem 5 formalized, conditional on Theorem F
The structure is that of N-22, resolved:
1. **Reduce** the averaged hypothesis to the pointwise one via `φ_r`, as in Theorem 2 (fixing N-22.4).
2. **For each finite `S ⊆ Γ`**, construct:
   - the glued interpolant `f_S`;
   - the weight `ψ_S = φ + Σ_{w∈S} wFun(z−w)`, which has log poles with coefficient 1 (cf. the `ψ = φ + πv` slip in N-22.4);
   - the canonical solution: Hörmander on `ℂ∖S`, then removability of `S`, then orthogonal projection.
3. **Apply Theorem F** to the twisted solution `u_S e^{-P_a}`, where the twist is by a Taylor *polynomial* `P_a` of the local holomorphic approximation of φ. A countable family of centres `a` gives the a.e. bound `|u_S| e^{-φ/2} ≤ C·D`.
4. **Conclude** with a normal-family limit along `Finset Γ`.

Two points the paper leaves implicit:
- At the poles, Lean's junk value of `ψ_S` can exceed `φ` by the bounded constant `|sFun(0)|`.
- All constants must be chosen once for the whole Γ, before `S` varies. The proof compares sums over `S` with sums over Γ, which is possible because all the potentials are `≤ 0`.

### I-18 (M20) — Theorem 6 formalized, conditional on Theorem G
This mirrors Theorem 5 in the disc:
- the smoothing of Theorem 4;
- Ohsawa's estimate on `𝔻∖S`;
- removability, then projection onto the canonical solution;
- Theorem G applied to the solution twisted by `P_a = T ∘ φ_a`, with `T` a Taylor polynomial;
- countably many pseudo-hyperbolic centres;
- a normal-family limit.

The data condition that comes out of the proof is exactly the corrected one of N-20, `sup |c_j|² e^{-φ(z_j)} < ∞`. This independently confirms the erratum.

Points the paper leaves implicit:
- The lower bound `ψ_S ≥ φ − C` on the support of `∂̄f_S` must be uniform in `S`. This needs counting points in pseudo-discs.
- The a.e. bound from Theorem G becomes a bound everywhere only through continuity of `|h|e^{-φ/2}`.


### I-19 (M21) — Theorem F proved for the weights of Theorem 5; Theorem 5 is unconditional
The `TheoremF` hypothesis of `theorem5` is now proved: `theoremF_holds : TheoremF` (`Uniform/TheoremFProof.lean`, blueprint M21). Hence `theorem5_uncond`, which uses only the standard axioms.

In one variable, with weights `ψ = ψ₀ + Σ_{s∈S} log|z−s|²` (`ψ₀ ∈ C²`, `Δψ₀ ≥ δ`), Theorem F has a short proof that uses only tools already in the project:
1. **Twist.** Use the `L¹` twist `e^{η} = (1 + b|z−z₀|²)^{-2}`, `b = δ/8`. Then `Δη ≥ −δ/4` and `|∂̄η|² ≤ δ/8`.
2. **Comparison.** Compare the canonical solution `u` of `∂̄u = f` in `L²(e^{-ψ})` with Hörmander's solution for the weight `ψ + η`. The poles of `S` are removed by `of_diff_finset`, applied to the difference.
3. **Minimality and absorption.** Minimality of `u` gives `∫|u|²e^{η−ψ} ≤ (8/δ)∫|f|²e^{η−ψ}` after absorbing the `u∂̄η` term. This is the idea behind Theorem 4 of [Be3]: Hörmander's estimate for the canonical solution with a twisted weight.
4. **Local bound.** Since `∫e^{η} < ∞` independently of `z₀`, this gives a local `L²` bound on `B(z₀,1)`. A Cauchy transform plus the mean-value property then turns it into a pointwise bound.

The paper quotes F in `n` variables for arbitrary psh weights, which is much more than Theorem 5 needs.

The same argument does **not** give Theorem G in the disc. Twists compatible with `Δψ ≍ δ(1−|z|²)^{-2}` must have hyperbolic slope `≲ √δ`, and then the weighted integral of `e^{η}` over 𝔻 is not `O((1−|z₀|)^k)` (blueprint M21, last section). This is presumably why the paper quotes [Be2] for G, whose proof uses the ∂̄-Neumann kernel instead.

### I-20 (M22) — Theorem 6 rebased on the smooth-weight Theorem G
`TheoremG` (in `Defs.lean`) now assumes `ψ ∈ C²(𝔻)` with `Δψ > 0`, as in its source (N-30), instead of log-pole weights. An independent referee checked the new statement against the Duke scans: it is implied by [Be2, Theorem 4] and is not false or vacuous.

`theorem6` keeps its statement. Its finite step was re-proved by dividing out the nodes with the Blaschke product `B_S` (blueprint M22). Three by-products:
- **No removability.** Ohsawa's estimate is applied on all of `𝔻`, so the removability step (`of_diff_finset`) disappears from Theorem 6. The values at the nodes come from Weyl's lemma on a small ball around each node, where `∂̄W = 0`.
- **A uniform harmonic-replacement constant.** The local holomorphic approximation `disc_local_holo_approx` had to be re-proved with its constant chosen *before* the weight (`t6_disc_local_holo_approx`). The constant must be uniform over the family `ψ₀ = ψ₀(S)`, and the original lemma fixed the weight first.
- **No junk constant.** The final constant no longer involves Lean's junk value of the singular weight at the nodes. The bound uses `|B_S| e^{-ψ_S/2} = e^{-ψ₀/2}` and `ψ_S ≤ φ'` off `S`.

### I-21 (M23) — Theorem 6 without Theorem G, via Ortega-Cerdà (2002)
`theorem6_uncond` (`Uniform/Theorem6Unconditional.lean`) is `theorem6` without the hypothesis `TheoremG`. It uses only the standard axioms.

Duke's Theorem 4 ([Be2]) is replaced by the multiplier method of the second author's later paper. In *Multipliers and weighted ∂̄-estimates* (Rev. Mat. Iberoam. 18 (2002)), Theorem 2 gives a solution of `∂̄u = f` in `𝔻` with `sup |u| e^{-φ} ≲ sup |f| (1−|z|) e^{-φ}`, for weights whose Laplacian is a locally doubling measure. That paper is formalized in the companion project github.com/joaquimortega/MR1949832 (library `OrtegaCerdaMultipliers`). Its uniform form `OC.theorem2_uniform` has a constant that depends only on the doubling constant and the mass radius.

For the weights `ψ₀ = ψ₀(S)` of M22, with `δ ≤ Δ̃ψ₀ ≤ M`, these two quantities depend only on `δ` and `M`, so RMI's bridge `OC.dbar_sup_estimate_C2_uniform` gives an `S`-independent constant. The rest of M22 is unchanged: the glued interpolant `f_S`, the Blaschke division, Weyl's lemma at the nodes and the normal-family limit.

The M22 route needed Theorem G, the canonical solution and harmonic replacement. The new route needs none of these, nor a measurable weight. The canonical solution was only a means to an a.e. bound: any solution with that bound will do.

**Packaging.** The RMI library is vendored in this repository (`OrtegaCerdaMultipliers/`, from github.com/joaquimortega/MR1949832; the versions are in `OrtegaCerdaMultipliers/VENDORED.md`) rather than fetched as a Lake dependency, so that this formalization is self-contained. The RMI repository remains the canonical source.

**Names (final).** `BOC.theorem5` and `BOC.theorem6` are the unconditional results. The routes through the paper's external theorems are `BOC.theorem5_of_theoremF` and `BOC.theorem6_of_theoremG`. The earlier names `theorem5_uncond` and `theorem6_uncond` remain as aliases.

### I-22 (M24) — Theorems 1, 2 and 5 for the weights of the paper
`theorem1a_general`, `theorem1b_general`, `theorem2a_general`, `theorem2b_general` and `theorem5_general` hold for every subharmonic `φ` with bounded distributional Laplacian (`BddLapWeight φ Λ`). They are deduced from the `C²` case.
- **Mollification.** `φ_s = φ ∗ k_s` is smooth, `Δφ_s = (Δφ) ∗ k_s`, and `|φ_s − φ| ≤ M s²`, so both spaces are the same with equivalent norms. The bound follows from testing `Δφ` on `χ ≥ 0` with `Δχ = k_s − k_t`; `∫χ` is computed with `|w|²` as weight, whose Laplacian is 1. No Riesz decomposition is needed.
- **Continuity of `φ`** is not assumed: `φ` is upper semicontinuous with the sub-mean value property, and continuity is proved.
- **Densities.** If the thin (dense) condition holds a.e. at radius `r`, it holds for `(Δφ) ∗ k_s` at every point at radius `r − s` (`r + s`), with `δ/2`. The paper's remark (p. 111) that one large `r` is enough is not used.
- **Theorem 2** follows the paper (p. 112): it is Theorem 1 for the averaged weight `φ_r`, here mollified first.

### N-31 (D) — p. 125: Theorem 6 does not assume `φ ∈ C²`
Theorems 3 and 4 say "of class `C²`". For Theorem 6 the paper says only that `φ` is subharmonic in the disc and that its invariant Laplacian is uniformly bounded. (The hypothesis on `Γ` is "that of Theorem 4(a)", a theorem for `C²` weights, so the paper may mean `C²` here too.) `BOC.theorem6` assumes `φ ∈ C²(𝔻)` (`GoodDiskWeight`). `BOC.theorem6_general` proves the theorem without `C²` (`BddDiskLapWeight φ L`, M25), so nothing is missing with either reading. The hypothesis on `Γ` is `ν∗ξ_r < (Δ̃φ)∗ξ_r − δ` for all `z`; the right side is an integral, so it makes sense for `Δ̃φ ∈ L^∞`.

### I-23 (M25) — Theorem 6 for the weights of the paper
`theorem6_general` holds for every `φ` subharmonic in `𝔻` with bounded distributional invariant Laplacian `L`. It is deduced from the `C²` case with `φ' = φ ∗ K̃`, where `K̃` is the smooth kernel of Theorem 4.
- **No regularity theory.** The `C²` regularity of `φ ∗ K̃` needs only `φ ∈ L¹_loc(𝔻)`, and `Δ̃(φ ∗ K̃) = L ∗ K̃` is the definition of the weak Laplacian, tested on `K̃ ∘ φ_z`.
- **`|φ − φ'| ≤ C`.** For a concentrated invariant kernel `K_ε` there is a radial test function `u ≥ 0` with `Δ̃u = K̃ − K_ε` and `∫u dλ` bounded independently of `ε`; test on `u ∘ φ_z` and let `ε → 0` at the Lebesgue points of `φ`. The bound passes to every point by the sub-mean value property and upper semicontinuity. Neither the continuity of `φ` nor the invariance of subharmonicity under automorphisms is used.
- The same `φ'` would give Theorem 4 for these weights; the paper states it for `C²`, so this is not included.

### I-24 (M26) — Theorem E for every subharmonic weight
`theoremE_general` holds for every `ψ ∈ L¹_loc(𝔻)` with `Δ̃ψ ≥ δ` in the sense of distributions (`HasInvLapGE ψ δ`), with the constant `2/δ + 4/δ²` of `theoremE`. The proof is that of the thesis of the second author (companion project github.com/joaquimortega/MR2714969, `Tesi.Chapter3.theorem3_5`), copied with the mollifications of M24.
- **Approximation.** `ψ_n = ψ ∗ k_{s_n}` on `|z| < r_n ↑ 1` is smooth, decreases to `ψ` a.e., and `Δ̃ψ_n ≥ δ_n → δ`. The monotonicity follows at once from the test function `χ ≥ 0` of M24, with `Δχ = k_s − k_t`.
- **SIMPLIFICATION (one weak limit).** The functions `U_n e^{-ψ_n/2}(1−|z|²)^{-1/2}`, extended by 0, are bounded in the single space `L²(ℂ)`. One weak limit there gives the solution with the sharp constant: no diagonal sequence and no monotone convergence.
- **Logarithmic poles** are allowed (`HasInvLapGE.add_log_normSq`). These are the weights to which Section 3 applies Theorem E. The proof of Theorem 3(a) here still solves on `𝔻 ∖ Γ` with `ohsawa_on` and does not need this.

### I-25 — Port to Lean v4.37.0-rc2 (25 December 2026)
No statement of a main theorem and no definition changed. `BerndtssonOrtegaCerda`: `MemLp` is no longer `eLpNorm < ∞` by definition (three proofs), and two lemmas have new names. `OrtegaCerdaMultipliers` is the v4.37 copy of MR2714969, where some auxiliary statements have fewer hypotheses. For M26, three auxiliary lemmas of M24 (`fderiv_conv_apply`, `lap_moll`, `goodWeight_moll`) no longer assume that the weight is continuous.
