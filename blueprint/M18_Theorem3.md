# M18 — Theorem 3: thin ⇒ interpolating, dense ⇒ sampling in `F²_φ(𝔻)`

**Lean files:**
- `BerndtssonOrtegaCerda/Disc/Local.lean`: the shared preliminaries (`disc_local_holo_approx`, `disc_local_bergman`);
- `Disc/Theorem3Interp.lean`: `theorem3a`;
- `Disc/Theorem3Sampling.lean`: `theorem3b`;
- `Disc/Theorem3.lean`: imports both.

The split lets (a) and (b) be implemented in parallel.
**Depends on:**
- M01: (W13) Green, (W14);
- M03;
- M06: Weyl, removability;
- M07: local approximation, used through Möbius maps;
- M15: geometry;
- M16: `ohsawa_on`;
- M17: weights, density transfer.

**Used by:** M19, M20, Main.

## Paper [pp. 119–123]

> **Theorem 3.** Suppose φ is subharmonic in 𝔻 and of class C². Suppose that `Δ̃φ` is uniformly bounded. Then a uniformly separated sequence Γ is (a) interpolating for `F²_φ(𝔻)` if Γ is thin with respect to `Δ̃φ`, and (b) sampling for `F²_φ(𝔻)` if Γ is dense with respect to `Δ̃φ`.

## Preliminaries common to (a) and (b)

**Local holomorphic approximation via Möbius maps.** Fix `w ∈ 𝔻` and put `u := φ ∘ φ_w`, which is `C²` on `𝔻`.
- By G4, `lap u(ζ) = invLap φ(φ_w ζ)/(1−|ζ|²)²`, so `|lap u| ≤ M/(1 − s'²)²` on `ball 0 s'`.
- M07 with `R = s < R' = s' < 1` gives `G̃` holomorphic on `ball 0 s` with `G̃(0) = 0` and `|u − u(0) − 2Re G̃| ≤ C(M, s, s')`.
- Put `G_w := G̃ ∘ φ_w`. It is holomorphic on `Δ_ρ(w, s)`, with `G_w(w) = 0` and `|φ − φ(w) − 2 Re G_w| ≤ C` there.

We use `s = 1/2`, `s' = 3/4` [the paper uses `ρ(z, z_j) ≤ 1/2`, p. 123] and `s = 2ε₀` [p. 120].

**Local L² estimates.** Let `g` be holomorphic on `Δ_ρ(w, 1/2)`. Then `g ∘ φ_w` is holomorphic on `ball 0 (1/2)`. Apply M03 there and transport back with `|φ_w'| ≍ (1−|w|²)⁻¹`. This gives:
- `|g(w)|² (1−|w|²)² ≲ ∫_{Δ_ρ(w,s)} |g|² dm`;
- `(1−|w|²)⁴ sup_{Δ_ρ(w,ε)} |g'|² ≲ ∫_{Δ_ρ(w,1/2)} |g|² dm`, for `ε ≤ 1/4`.

These are the paper's estimates on p. 123 (where `(1−|z_j|²)³ sup|g_j'|² e^{-φ(z_j)} ≤ C∫ |g_j|² e^{-φ(z_j)}/(1−|z_j|²)`).

## (a) Interpolation

Mirror of M13, with these substitutions:
- `ball w ε₀ ↦ Δ_ρ(w, ε₀)`;
- `wFun a b (z − w) ↦ wFn p t₄ (φ_w z)`;
- `lap ↦ invLap`;
- `hormander ↦ ohsawa_on` on `Ω = 𝔻 ∖ Γ` with `δ/2`.

1. **Weight.** `ψ` from M17.3. On `Ω`: `invLap ψ ≥ δ/2`, `ψ ≤ φ`, (ii) near `Γ`, and `ψ ≥ φ − C₂` off `⋃ Δ_ρ(w, ε₀/2)`.
2. **Local interpolants.** `f_w = c(w) e^{G_w}` on `Δ_ρ(w, ε₀)`, with `|f_w|²e^{-φ} ≤ e^K |c(w)|² e^{-φ(w)}`.
3. **Gluing** [p. 121]. `f(z) = ∑_w χ(φ_w(z)) f_w(z)`, with `χ = 1` on `ball 0 (ε₀/2)` and supported in `ball 0 ε₀`.
   - `∂̄f = ∑_w (∂̄χ)(φ_w z) \overline{φ_w'(z)} f_w(z)`.
   - `|φ_w'(z)| ≤ C/(1 − |w|²)` on `Δ_ρ(w, ε₀)` (G3, G7).
   - So `|∂̄f|² e^{-φ} ≤ C ∑_w |c(w)|² e^{-φ(w)} (1−|w|²)⁻² 1_{Δ_ρ(w,ε₀)}`.
4. **Estimates** (`m(Δ_ρ(w,ε₀)) ≤ C(1−|w|²)²`, and `1−|z|² ≍ 1−|w|²` there):
   - `∫_𝔻 |f|² e^{-φ}/(1−|z|²) ≤ C ∑ |c(w)|² e^{-φ(w)}(1 − |w|²)`;
   - `∫_Ω |∂̄f|² e^{-ψ}(1−|z|²) ≤ C ∑ |c(w)|²e^{-φ(w)}(1−|w|²)`.
5. **Ohsawa on Ω** (M16): `U` with `∫_Ω |U|² e^{-ψ}/(1−|z|²) ≤ C ∑|c|²e^{-φ}(1−|w|²)` and `∂̄U = ∂̄f` on `Ω`.
6. **Weyl, removability.**
   - Near `w`: `e^{-ψ}/(1−|z|²) ≥ c|φ_w(z)|^{-2} ≥ c'|z − w|^{-2}`.
   - So `U` extends with `U(w) = 0`, and `h := f − U` is holomorphic on `𝔻` with `h(w) = c(w)`.
7. **Norm.** `∫_𝔻 |h|²e^{-φ}/(1−|z|²) < ∞`, using `ψ ≤ φ`. ∎

## (b) Sampling

Mirror of M12.

1. **Weight** (M17.3). We have:
   - `invLap ψ ≤ ∑_w β_ε(φ_w z) − δ/4`;
   - `ψ ≤ φ` and `ψ ≥ φ − C_ε`;
   - (7) `|ψ − φ − t log ε²| ≤ C₁` on `Δ_ρ(w, ε)`.
2. **Integration by parts in the disc** [p. 122–123]. Let `h ∈ F²_φ(𝔻)` and `U = |h|² e^{-ψ}`. Then `∫_𝔻 U/(1−|z|²) dm < ∞` by (6). Claim:
   `∫_𝔻 (1 − |z|²) U lap ψ dm ≥ 0`.

   *Proof.*
   - Let `g_r(z) = χ((1−|z|²)/(1−r²))`, with `χ` smooth and **nondecreasing**, `χ = 0` on `(−∞, 1/2]` and `χ = 1` on `[1, ∞)`. Then `g_r ∈ C^∞_c(𝔻)` and `g_r ↑ 1` as `r ↑ 1`.
   - (W13) and (W14) are needed in *local* form: `U ∈ C²(𝔻)`, test function `(1−|z|²)g_r` compactly supported in `𝔻`, `h ∈ H(𝔻)`. The proofs of M01 localize via (W11).
   - By (W13) applied to the compactly supported `(1−|z|²) g_r`:
     `∫ (1−|z|²) g_r lap U = ∫ lap((1−|z|²)g_r) U`, where
     `lap((1−|z|²) g_r) = −g_r − 2Re(z̄ ∂̄g_r) + (1−|z|²) lap g_r`.
   - On the transition region `(1−r²)/2 ≤ 1−|z|² ≤ 1−r²`:
     - `|∂̄g_r| ≤ C/(1−r²) ≤ C/(1−|z|²)`;
     - `|lap g_r| ≤ C/(1−r²)² ≤ 4C/(1−|z|²)²`.

     Hence the last two terms are bounded by `C U/(1−|z|²) · 1_{transition}`, and they tend to 0 by dominated convergence.
   - So `limsup ∫(1−|z|²) g_r lap U ≤ 0` (the first term is `≤ 0`).
   - By (W14), `lap U ≥ −U lap ψ`. Hence `∫ (1−|z|²) g_r U lap ψ ≥ −∫(1−|z|²) g_r lap U`.
   - Pass to the limit using `(1−|z|²) U |lap ψ| = U |invLap ψ|/(1−|z|²) ≤ C U/(1−|z|²) ∈ L¹`. ∎
3. **Main inequality.** Write `(1−|z|²) lap ψ = invLap ψ/(1−|z|²)`. Then
   `(δ/4) ∫ U/(1−|z|²) ≤ ∑_w ∫ β_ε(φ_w z) U/(1−|z|²) dm`.
   - `β_ε(ζ) = π(1−|ζ|²)² kernel(ε²/4, ε²)(ζ) ≤ 4(1−|ζ|²)²/ε² ≤ 4/ε²`, supported in `|ζ| < ε`. Use `kernel_le` with `a = ε²/4`.
   - Use (7) and `ψ ≤ φ`:
     `(δ/4)‖h‖² ≤ C ε^{-2-2t} ∑_w ∫_{Δ_ρ(w,ε)} |h|² e^{-φ}/(1−|w|²) dm`.
   - This is the paper's inequality after "Taking into account (7)", p. 123.
4. **Local estimate** (preliminaries; `g_w = h e^{-G_w}`):
   `ε^{-2}∫_{Δ_ρ(w,ε)} |h|² e^{-φ}/(1−|w|²) ≤ C |h(w)|² e^{-φ(w)}(1−|w|²) + C ε² ∫_{Δ_ρ(w,1/2)} |h|² e^{-φ}/(1−|z|²)`.
5. **Absorb.** Use bounded overlap (G9), then choose `t = t₀` and `ε` small. ∎
6. **Upper bound.** By the local estimate and disjointness of `Δ_ρ(w, ε_s/2)`.

## Lean statements

```lean
-- Disc/Local.lean
theorem disc_local_holo_approx {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    (hM : ∀ z ∈ 𝔻, |invLap φ z| ≤ M) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, ∀ w ∈ 𝔻, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z ∈ 𝔻 | pseudoHyp w z < s} ∧ G w = 0 ∧
      ∀ z ∈ 𝔻, pseudoHyp w z < s → |φ z - φ w - 2 * (G z).re| ≤ C
theorem disc_local_bergman {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    (hM : ∀ z ∈ 𝔻, |invLap φ z| ≤ M) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 → ∀ w ∈ 𝔻,
      ENNReal.ofReal (‖h w‖ ^ 2 * Real.exp (-φ w) * (1 - ‖w‖ ^ 2)) ≤
        ENNReal.ofReal C * ∫⁻ z in {z ∈ 𝔻 | pseudoHyp w z < s},
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z) / (1 - ‖z‖ ^ 2))
-- Disc/Theorem3Interp.lean
theorem theorem3a (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (ht : IsDiskThin φ Γ) : IsDiskInterpolating φ Γ
-- Disc/Theorem3Sampling.lean
theorem theorem3b (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (hd : IsDiskDense φ Γ) : IsDiskSampling φ Γ
```

`disc_local_holo_approx`: apply M07 to `u = φ ∘ mobius w` on `ball 0 s` with `R' = (1+s)/2`. Then `|lap u(ζ)| = |invLap φ(mobius w ζ)|/(1−|ζ|²)² ≤ M/(1−R'²)²` (G4), and `C = 16·M/(1−R'²)²·s·R'`. Set `G = G̃ ∘ mobius w`, which is holomorphic on the pseudo-disc because `|mobius w z| = pseudoHyp w z`.

Names of the intermediate lemmas of (a) and (b) are at the implementers' discretion.
