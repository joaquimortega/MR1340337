# M22 — Theorem 6 from the smooth-weight Theorem G (Blaschke division)

**Lean files:**
- `BerndtssonOrtegaCerda/Defs.lean`: the hypothesis `TheoremG`, now for smooth weights.
- `BerndtssonOrtegaCerda/Uniform/Theorem6Aux.lean`: the finite step `t6_finite_step` and its helpers.
- `BerndtssonOrtegaCerda/Uniform/Theorem6.lean`: `theorem6`, unchanged.

**Depends on:**
- M15 (disc geometry, `mobius`, `invLap_comp_mobius`);
- M16 (Ohsawa, `ohsawa_on`);
- M18/M19 (glued interpolant, disc kernel, smoothing `t4_smoothed_weight`);
- M06 (Weyl);
- M20 (`exists_canonicalSol`, `IsCanonicalSol.twist`, `exists_holomorphic_clusterPt`).

This module replaces the version of `TheoremG` with logarithmic poles that was used in M20 §1 and §4. See NOTEBOOK I-20.

## 1. Why `TheoremG` changed

The paper (p. 126) quotes Theorem G for "ψ subharmonic". Its source, Berndtsson [Be2] (Duke Math. J. 66 (1992), Theorem 4, p. 241), assumes implicitly that `ψ ∈ C²(𝔻)`. In §5 (p. 255) the proof is extended from weights `C²` up to the boundary to weights that are only `C²` in the open disc. Weights with logarithmic poles, `ψ₀ + ∑ log|φ_s|²`, are not covered by the statement as written. So the M20 version of `TheoremG` was not implied by its source.

The new statement:

```
TheoremG : ∃ C, ∀ ψ, ContDiffOn ℝ 2 ψ 𝔻 → (∀ z ∈ 𝔻, 0 < lap ψ z) →
  ∀ f u B, ContDiff ℝ ⊤ f → HasCompactSupport f → tsupport f ⊆ 𝔻 →
    (∀ z ∈ 𝔻, ‖f z‖ * exp(−ψ z/2) ≤ B * min((1−‖z‖) lap ψ z, 1/(1−‖z‖))) →
    IsCanonicalSol 𝔻 ψ u f →
    ∀ᵐ z ∂(volume.restrict 𝔻), ‖u z‖ * exp(−supPseudo ψ z/2) ≤ C * B
```

**Independent review of the new statement.** The reviewer read the Duke scans. The statement is implied by Duke's Theorem 4, and on every point checked it is not stronger, false or vacuous:
- **Laplacian.** Duke's Δ is `∂²/∂z∂z̄`, which is `lap` (p. 243).
- **Positivity.** `lap ψ > 0` restricts the class of weights and forces `B ≥ 0`.
- **Data.** Smooth compactly supported `f` is a special case of Duke's measurable `f`.
- **Canonical solution.** Any `u` with `IsCanonicalSol` equals Duke's canonical solution a.e.
- **Sup disc.** Duke's disc `|ζ − z| < (1−|z|)/2` lies inside `{ρ(z,ζ) < 1/2}`, since `ρ < 1/(2+|z|)` on it. So `supPseudo ψ ≥ ψ̃_Duke`, which weakens the conclusion. Duke's proof (Prop. 5.4, via the automorphism `F_z`) in fact yields the pseudo-hyperbolic disc.
- **Not vacuous.** A canonical solution exists by Hörmander plus projection.

## 2. Proof of the finite step (`t6_finite_step`)

Let `φ'`, `p`, `t₄`, `δ` and the glued interpolant `f_S` be as in M20 §4 (step 0 and step 1). The proof uses two weights:
- `ψ₀ := φ' + ∑_{w∈S} sFn p t₄ (|φ_w|²)` (`t6_psi0`). It is `C²` on `𝔻` and satisfies `δ ≤ Δ̃ψ₀ ≤ M` **uniformly in `S`**:
  - the lower bound comes from the disc kernel with margin δ;
  - the upper bound holds because `Δ̃ψ₀ = Δ̃φ'` minus a sum of nonnegative terms.
- `ψ_S := ψ₀ + log|B_S|² = logPoleWeightDisc ψ₀ S`, where `B_S(z) := ∏_{s∈S} φ_s(z)` is the finite Blaschke product (`t6_blaschke`). Off `S`, `ψ_S ≤ φ'` (`t3a_weight_spec`).

**Step 1 (divide out the nodes).** `∂̄f_S` vanishes on a neighbourhood of `S`. So `g := ∂̄f_S / B_S` is smooth on `𝔻`:
- it is identically 0 near `S`;
- off `S` it is `∂̄f_S · B_S⁻¹`, with `B_S ≠ 0` (`t6_contDiffOn_div_blaschke`).

`g` has compact support in `𝔻`. Since `|B_S| e^{ψ₀/2} = e^{ψ_S/2}` off `S` (`t6_norm_blaschke_mul_exp`),

  `|g| e^{-ψ₀/2} = |∂̄f_S| e^{-ψ_S/2}`.

So the premise of G for `(ψ₀, g)` follows from the M20 bound on `|∂̄f_S| e^{-ψ_S/2}`. In that bound η depends only on `lap ψ₀`.

**Step 2 (canonical solution for ψ₀).**
- Ohsawa (`ohsawa_on`) on all of `𝔻` with the weight `ψ₀` gives `W₀` with `∂̄W₀ = g` and `∫|W₀|² e^{-ψ₀} < ∞`. The data integral is finite by `t6_lintegral_lt_top`.
- `exists_canonicalSol` then gives the canonical solution `W`.
- There are no poles, so removability (`of_diff_finset`) is not needed.

**Step 3 (uniform estimate via G and harmonic replacement).** For each centre `a ∈ 𝔻`, take `P_a = T ∘ φ_a` with `T` a Taylor polynomial (`t6_exists_P`).
- The error `K` depends only on the bound `M` for `|Δ̃ψ₀|`, **not on `ψ₀`**. For this, `disc_local_holo_approx` was re-proved with the constant chosen before the weight (`t6_disc_local_holo_approx`).
- `W e^{-P_a}` is canonical for `ψ₀ − 2 Re P_a` (`IsCanonicalSol.twist`). This weight is smooth and has the same `lap`, so G applies.
- On `{ρ(z,a) < 1/8}`, `supPseudo(ψ₀ − 2Re P_a)(z) ≤ ψ₀(z) − 2Re P_a(z) + 2K`.
- Countably many centres (`t6_ae_of_forall_pseudoBall`) give `|W| e^{-ψ₀/2} ≤ C_G e^{K} B` a.e. on `𝔻` (`t6_ae_bound`).

**Step 4 (interpolation).** Put `U := B_S W`.
- `B_S` is holomorphic, so `∂̄U = B_S g = ∂̄f_S` (`t6_isWeakDbarSol_mul_holo`).
- By Weyl, `f_S − U = H_S` a.e. on `𝔻` with `H_S` holomorphic.
- Near each `s ∈ S`, `∂̄W = g = 0`, so `W` is a.e. holomorphic on a small ball (Weyl again), and `B_S(s) = 0`. So `H_S(s) = f_S(s) = c(s)` (`t6_eq_at_node`), with no removability argument.

**Step 5 (the bound).** Off `S`,

  `|U| e^{-φ'/2} ≤ |B_S| |W| e^{-ψ_S/2} · e^{(ψ_S − φ')/2} ≤ |W| e^{-ψ₀/2}`,

using `|B_S| e^{-ψ_S/2} = e^{-ψ₀/2}` and `ψ_S ≤ φ'`. Together with `|f_S| e^{-φ'/2} ≲ D`, this gives `|H_S| e^{-φ'/2} ≤ C'' D` a.e. Continuity then gives it everywhere (`t6_le_of_ae_le_on`).

The constant does not depend on `S`. Unlike M20, where the junk value of `ψ_S` at the poles entered through `ψ_S ≤ φ' + C₀`, here no junk constant appears.

**Step 6.** The normal-family limit (`t6_isDiskBFInterpolating_of_thin`) and the transfer from `φ'` to `φ` are unchanged from M20 §4, step 3.

## 3. Remarks

- **The same device for Theorem 5.** The Blaschke division could replace the log-pole weights in Theorem 5 as well, using `∏(z − s)` in the plane. It is not needed there, because `TheoremF` with log poles is now proved directly (M21).
- **Theorem G itself is not proved.** Duke's proof (§§2–5) estimates the kernel of the ∂̄-Neumann (□-Dirichlet) problem. Every step uses that `K(z,·) e^{-ψ/2}` vanishes on `∂𝔻`, which in the source comes from boundary regularity of the Dirichlet problem. That theory is not in Mathlib.
- **Why the M21 method does not apply.** Twisting Hörmander's estimate, as in M21, does not reach the disc estimate (M21, last section).
