# M21 — A proof of Theorem F for the weights used in Theorem 5

**Lean files:**
- `BerndtssonOrtegaCerda/Uniform/TheoremFProof.lean`: `theorem theoremF_holds : TheoremF`, plus auxiliary lemmas.
- `Uniform/Theorem5Unconditional.lean`: `theorem theorem5_uncond … : IsBFInterpolating φ Γ := theorem5 theoremF_holds …`.

**Depends on:**
- M01, M02, M03;
- M05 (Cauchy transform: continuity, bound `4MR`, weak equation);
- M06 (Weyl);
- M09 (`hormander`);
- M20 (`IsCanonicalSol`, `c4_*` helpers in `Canonical.lean`).

The paper quotes Theorem F from Berndtsson [Be3] (any dimension, any psh weight). The formal `TheoremF` (in `Defs.lean`) is restricted to:
- dimension 1;
- weights `ψ = ψ₀ + ∑_{s∈S} log|z−s|²` with `ψ₀ ∈ C²`, `Δψ₀ ≥ δ`, `S` finite;
- smooth compactly supported data.

For this class there is a short proof using only the tools of the project.

## Statement (as in `Defs.lean`)

```
TheoremF : ∀ δ > 0, ∃ C, ∀ ψ₀ S, ContDiff ℝ 2 ψ₀ → (∀ z, δ ≤ lap ψ₀ z) →
  ∀ f u B, ContDiff ℝ ⊤ f → HasCompactSupport f →
    (∀ z, ‖f z‖ * exp(−ψ z/2) ≤ B) → IsCanonicalSol univ ψ u f →
    ∀ᵐ z, ‖u z‖ * exp(−supBall ψ 1 z / 2) ≤ C * B
```
with `ψ = logPoleWeight ψ₀ S`.

## Proof

Fix `δ > 0` and put `ε := min(δ, √δ/2)`. Then `ε ≤ δ` and `ε²/δ ≤ 1/4`.

**Step 0 (the twist).** For `z₀ ∈ ℂ` let `η(z) := −ε √(1 + |z − z₀|²)`.
- `η` is `C^∞` and `η ≤ −ε < 0`.
- **Laplacian.** By the radial formula (W9) with `F(t) = −ε√(1+t)`: `lap η = −ε(2+t)/(4(1+t)^{3/2}) ∈ [−ε/2, 0]`.
- **Gradient.** `|∂̄η|² = ε²|z−z₀|²/(4(1+|z−z₀|²)) ≤ ε²/4`.
- **Bounds.** `η ≥ −ε√2` on `B(z₀,1)`. `∫_ℂ e^{η} dm = 2π ∫_0^∞ e^{−ε√(1+s²)} s ds ≤ 2π ∫_0^∞ e^{−εs} s ds = 2π/ε²`.

**Step 1 (twisted L² estimate).** Let `u` be the canonical solution of `∂̄u = f` in `L²(e^{-ψ})`. Then
`∫ |u|² e^{η−ψ} ≤ (8/δ) ∫ |f|² e^{η−ψ}`.

*Proof.*
1. **The twisted function.** Put `v := u e^{η}` and `ψ' := ψ + η = logPoleWeight (ψ₀ + η) S`.
   - **Norm.** `∫|v|² e^{-ψ'} = ∫|u|² e^{η−ψ} ≤ ∫|u|² e^{-ψ} < ∞`, since `η ≤ 0`.
   - **Weak equation** (product rule with the smooth `e^{η}`; test against `e^{η}α`): `∂̄v = g := e^{η}(f + u ∂̄η)` weakly on ℂ.
2. **Another solution.** Hörmander (M09) on `Ω = ℂ∖S`, with weight `ψ'` (C² on `Ω`, `lap ψ' = lap ψ₀ + lap η ≥ δ − ε/2 ≥ δ/2`) and `Λ ≡ δ/2`, gives `V` with `∫_Ω |V|² e^{-ψ'} ≤ (2/δ) ∫ |g|² e^{-ψ'}` and `∂̄V = g` on `Ω`.
   - Near `s ∈ S`: `e^{-ψ'} ≥ c|z−s|^{-2} ≥ c'`, so `V ∈ L²(B(s,r))`.
   - **New lemma E1 (L² removability of points for general right-hand sides).** Let `V ∈ L²_loc` near `s` and `g ∈ L¹_loc`, with `∂̄V = g` on `B∖{s}`. Then the equation holds on `B`.
     - Test `α(1 − χ_r)` with `χ_r(z) = χ((z−s)/r)`, where `χ` is a fixed cut-off.
     - `‖∂̄χ_r‖_{L²}` is scale-invariant in dimension 2, hence bounded.
     - So `|∫ V α ∂̄χ_r| ≤ ‖α‖_∞ ‖V‖_{L²(B(s,r))} ‖∂̄χ_r‖_{L²} → 0`.
   - Hence `∂̄V = g` on ℂ.
3. **Minimality.** `V − v` is weakly holomorphic on ℂ and in `L²(e^{-ψ'})`. By Weyl it is a.e. an entire `H` with `∫|H|²e^{-ψ'} < ∞`, hence `∫|H|²e^{-ψ} < ∞` (since `e^{-ψ} ≤ e^{-ψ'}`).
   - Orthogonality of `u`: `∫ v \bar H e^{-ψ'} = ∫ u \bar H e^{-ψ} = 0`.
   - So `‖V‖² = ‖v‖² + ‖H‖² ≥ ‖v‖²` (norms in `L²(e^{-ψ'})`).
4. **Absorption.**
   `‖v‖² ≤ (2/δ) ∫ |f + u∂̄η|² e^{η−ψ} ≤ (4/δ)∫|f|²e^{η−ψ} + (4/δ)(ε²/4)∫|u|²e^{η−ψ}`.
   Since `ε²/δ ≤ 1/4`, the last term is `≤ ½‖v‖²`. As `‖v‖² < ∞`, we conclude `‖v‖² ≤ (8/δ)∫|f|² e^{η−ψ}`. ∎

**Step 2 (local L² bound).**
`∫_{B(z₀,1)} |u|² e^{-ψ} ≤ e^{ε√2} ‖v‖² ≤ e^{ε√2} (8/δ) B² ∫ e^{η} ≤ K₁ B²`, with `K₁ = e^{ε√2}(8/δ)(2π/ε²)`.
This uses `|f|²e^{-ψ} ≤ B²` pointwise.

**Step 3 (pointwise bound).** Let `χ` be a cut-off, `= 1` on `B(z₀,1/2)` and supported in `B(z₀,3/4)`, and `T := C[χf]` (M05).
- **Bound on `T`.** By M05.3, `|T| ≤ 3 sup_{B(z₀,3/4)} |f|`.
- **A holomorphic part.** On `B(z₀,1/2)`, `∂̄(u − T) = 0` weakly, so `u = T + H` a.e. with `H` holomorphic (Weyl).
- Let `z ∈ B(z₀,1/4)`. Then `B(z₀,3/4) ⊆ B(z,1)`, so
  - `sup_{B(z₀,3/4)} ψ ≤ supBall ψ 1 z`;
  - `|f| ≤ B e^{ψ/2} ≤ B e^{supBall ψ 1 z/2}` there;
  - `∫_{B(z₀,3/4)}|u|² ≤ e^{supBall ψ 1 z} K₁ B²`.
- **Mean value.** On `B(z,1/4)` (M03.1): `|H(z)|² ≤ (16/π) ∫_{B(z,1/4)} |H|² ≤ (32/π)(∫_{B(z₀,3/4)}|u|² + ∫_{B(z₀,3/4)} |T|²)`.
- Hence `|u(z)| e^{-supBall ψ 1 z/2} ≤ C(δ) B` for a.e. `z ∈ B(z₀,1/4)`.

Cover ℂ by countably many balls `B(q,1/4)`, `q ∈ ℚ + iℚ`, to conclude a.e. on ℂ.

Notes:
- `supBall ψ 1 z` is a genuine supremum: `ψ` is bounded above on `B(z,1)`, since `ψ₀` is continuous and the log terms are bounded above.
- Junk values of `ψ` at the poles are harmless: all estimates use `ψ(ζ) ≤ supBall ψ 1 z` pointwise.

## Why Theorem G is not proved in the same way

The disc analogue of Step 2 fails.
- Twists `η = −ε d_hyp(z,z₀)` allowed by `|∂̄η|² ≲ Δψ ≍ δ(1−|z|²)^{-2}` need `ε ≲ √δ`.
- With such ε, `∫ e^{η}(1−|z|²)^k dλ` is not `O((1−|z₀|²)^k)`; it loses `(1−|z₀|)^{ε/2−k}` (Forelli–Rudin), with `k = 2` for Hörmander and `k = 1` for Ohsawa.
- This is the "`Δ̃φ > 4`" restriction mentioned on p. 126 of the paper for the higher-dimensional estimate of [Be3]. The paper avoids it by quoting [Be2] (Theorem G), whose one-variable proof uses a different method.
- Theorem 6 therefore remains conditional on `TheoremG`.

## Implementation notes (Lean)

The formal proof (`Uniform/TheoremFAux.lean`, `Uniform/TheoremFProof.lean`) follows the plan above, with two simplifications:
- **Twist.** It uses `η = −2 log(1 + b|z−z₀|²)` with `b = δ/8` instead of `−ε√(1+|z−z₀|²)`.
  - `e^η = (1 + b|z−z₀|²)^{-2}`, so `∫ e^η = π ∫₀^∞ (1+bt)^{-2} dt` is finite and independent of `z₀`.
  - `Δη = −2b/(1+bt)² ≥ −δ/4`, `|∂̄η|² = 4b²t/(1+bt)² ≤ b = δ/8`, and `e^η ≥ (1+b)^{-2}` on `B(z₀,1)`.
- **No lemma E1.** Hörmander's solution `V` is not extended across `S` directly. Instead `V − v` solves `∂̄(V − v) = 0` on `ℂ∖S` and is `L²(|z−s|^{-2})` near each pole (both `V` and `v` are in `L²(e^{-ψ'})`, and `e^{-ψ'} ≳ |z−s|^{-2}`). So `IsWeakDbarSol.of_diff_finset` (M20) applies with right-hand side `0`.

The constant is `C(δ) = √(54 + 64 K₁/π)`, with `K₁ = (1+δ/8)²(8/δ) ∫ e^η` (`tf_K1`).
