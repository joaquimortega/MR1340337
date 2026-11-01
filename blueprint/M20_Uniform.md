# M20 — Section 4: uniform norms (Theorems 5 and 6, from Theorems F and G)

**Lean files:**
- Statement-level definitions, including `TheoremF` and `TheoremG`: at the end of `BerndtssonOrtegaCerda/Defs.lean`, hence also in `Challenge.lean`. `Uniform/Defs4.lean` only re-exports them.
  - They were first in a separate module. That made comparator reject `TheoremG`: Lean shares auxiliary proof terms within a module, so the single-file challenge produced a different, though equivalent, constant.
- `Uniform/Canonical.lean`: infrastructure.
- `Uniform/Theorem5.lean`.
- `Uniform/Theorem6.lean`.
- `Uniform/Section4.lean`: imports all of the above.

**Depends on:**
- M01, M02, M03;
- M06 (Weyl, removability);
- M07 (`exists_local_holo_approx`);
- M08 (`locallyIntegrableOn_of_lintegral_lt_top`, duality helpers);
- M09 (`hormander`), M16 (`ohsawa_on`);
- M13 and M18a (weights, glued interpolants: `Plane/InterpolationAux`, `Disc/Theorem3InterpAux`);
- M14 and M19 (smoothing the weight).

## 0. The paper [pp. 124–126]

- **Theorem 5.** "If Γ is a separated sequence which satisfies the hypothesis of Theorem 2(a), then Γ is interpolating for `BF_φ`."
- **Theorem 6.** "Let Γ be a sequence in the disk which satisfies the hypothesis of Theorem 4(a). Then Γ is interpolating for `BF_φ(𝔻)`." Here we use the corrected definition, see NOTEBOOK N-20.

Both proofs rest on two external results that the paper quotes:
- **Theorem F** [Be3]. Let ψ be psh in ℂⁿ with `i∂∂̄ψ > δ > 0`, f a ∂̄-closed (0,1)-form, and u the minimal-norm solution of `∂̄u = f` in `L²(e^{-ψ})`. Then `sup |u| e^{-ψ̃/2} ≤ C sup |f| e^{-ψ/2}`.
- **Theorem G** [Be2]. Let ψ be subharmonic in 𝔻, `η = min((1−|z|)Δψ, 1/(1−|z|))`, and u the canonical solution of `∂̄u = f` in `L²_ψ`. Then `sup |u| e^{-ψ̃/2} ≤ C sup (|f|/η) e^{-ψ/2}`, with `ψ̃(z) = sup_{ρ(z,ζ)<1/2} ψ`.

## 1. Formulating F and G as hypotheses (end of `Defs.lean`)

> **Superseded for G (see M22).** [Be2] assumes `ψ ∈ C²`, so the log-pole version of `TheoremG` described below was not implied by its source. `TheoremG` is now stated for `C²` weights with `Δψ > 0`. Theorem 6 divides out the nodes with a finite Blaschke product (M22 §2), which replaces steps 1–2 of §4 below. Everything said here about F still holds, and F is proved in M21.

We formalize Theorems 5 and 6 **conditionally**: `theorem5 : TheoremF → …` and `theorem6 : TheoremG → …`. `TheoremF` is then proved (M21), so Theorem 5 holds unconditionally (`theorem5_uncond`). In `formalization.yaml`, only G remains a literature dependency.

Requirement: `TheoremF` and `TheoremG` must be **implied by** the quoted theorems, so that assuming them is no stronger than what the paper assumes. We achieve this as follows.

* **Class of weights.** Only weights with finitely many logarithmic poles are used:
  - plane: `ψ = ψ₀ + ∑_{s∈S} log|z−s|²`;
  - disc: `ψ = ψ₀ + ∑_{s∈S} log|φ_s(z)|²`;

  with `ψ₀ ∈ C²`, and `Δψ₀ ≥ δ` (plane) or `Δψ₀ ≥ 0` (disc). These are psh/subharmonic with `Δψ = Δψ₀ + π∑δ_s`, so they belong to the classes of F and G.
* **Canonical solution** (`IsCanonicalSol Ω ψ u f`): `u` is a weak solution on `Ω`, lies in `L²(Ω, e^{-ψ})`, and is orthogonal to every `H` holomorphic on `Ω` with `H ∈ L²(Ω, e^{-ψ})`. Weak solutions in `L²` differ by elements of the kernel of `∂̄`, which consists of holomorphic functions (Weyl). So this is exactly the minimal-norm solution.
* **Bounds.** The bound on `f` is required at *every* point, a stronger premise than an essential supremum. The conclusion on `u` is only *a.e.*, a weaker conclusion.
* **Radius of `ψ̃` in F.** We use radius 1; the paper uses `ε₀/2 ≤ 1/2`. A larger ball gives a larger `ψ̃`, hence a weaker conclusion. (F for any fixed radius is in any case equivalent to F for radius 1, by scaling.)
* **Lean junk values.** At a pole `s`, Lean evaluates `Real.log 0 = 0`, so `ψ(s)` is a finite junk value. This can only increase `supBall`/`supPseudo`, which weakens the conclusion. In the premise on `f`, the junk value appears at a null set of points. Changing `f` there changes neither the canonical solution nor the quoted premise.
* **η in G.** We use `Δψ₀` instead of `Δψ` in η. Off `S` they agree. At `S`, `Δψ` has point masses, so our η is smaller, which gives a stronger premise.
* **Constants.** In F, `C` depends only on `δ` and is uniform in `S` and `ψ₀`; in G, `C` is absolute. This matches the quotations.
* **Correction after independent review.** The first version of `TheoremG` allowed `Δψ₀ ≥ 0`. For `Δψ₀ ≡ 0` we get `η ≡ 0`, and the premise then holds with `B < 0`. With `f = u = 0` that forces `C ≤ 0`, and the canonical solution `z̄` of `∂̄u = 1` for `ψ₀ = −log(1−|z|²)` then contradicts the conclusion. So that formal `TheoremG` was **false**, and `theorem6` would have been vacuous.
  - Fix: require `Δψ₀ > 0` on `𝔻`, so `η > 0` and `B ≥ 0` is forced. The application has `Δψ₀ ≥ δ/(1−|z|²)²`.
  - Hardening: F and G are only asserted for data `f` that are smooth with compact support (in `𝔻` for G). The application only uses `e^{-P}∂̄f_S`, which has these properties. This weakens the hypotheses further.

## 2. Infrastructure (`Canonical.lean`)

### 2.1 `exists_canonicalSol`

Let `Ω` be open, `ψ` measurable with `e^{-ψ}` bounded below on compact subsets of `Ω`, and `U ∈ L²(Ω, e^{-ψ})` a weak solution of `∂̄U = f` on `Ω`. Then there is a canonical solution `u` with `‖u‖ ≤ ‖U‖`.

*Proof.*
- Let `H = L²(Ω, e^{-ψ}dm)`, a Hilbert space (`Lp` for `(volume.restrict Ω).withDensity`).
- Let `A ⊆ H` be the classes having a representative holomorphic on `Ω`. It is a submodule.
- **`A` is closed.** On a compact `K ⊆ Ω` with `e^{-ψ} ≥ c_K`, the local mean-value inequality (M03.1) gives `|g(a)|² ≤ (πr²)^{-1} ∫_{B(a,r)} |g|² ≤ (πr²c_K)^{-1} ‖g‖²_H`. Hence `H`-Cauchy sequences in `A` converge locally uniformly, and the limit is holomorphic (`TendstoLocallyUniformlyOn.differentiableOn`).
- Let `u := U − P_A U`, where `P_A` is the orthogonal projection (`orthogonalProjection`; `A` is complete).
- Then `u ⊥ A` and `‖u‖ ≤ ‖U‖`.
- `∂̄u = f` weakly: holomorphic functions are weak solutions of `∂̄ = 0` (M01 (W12)), and `IsWeakDbarSol.sub`.

Local integrability of `u` follows from the lower bound on `e^{-ψ}`.

### 2.2 `IsWeakDbarSol.of_diff_finset`

Suppose `∂̄U = f` weakly on `Ω∖S`, with `S` finite. Near each `s ∈ S ∩ Ω` assume `f = 0` and `∫ |U|²/|z−s|² < ∞`. Then `∂̄U = f` weakly on `Ω`.

*Proof.*
- On a small punctured disc around `s`, `U` is weakly holomorphic, hence a.e. holomorphic (Weyl, M06).
- It is `L²` against `|z−s|^{-2}`, so the singularity is removable (M06).
- Thus `U` is a.e. equal to a holomorphic function on a full disc around `s`, and is a weak solution of `∂̄U = 0 = f` there.
- **Gluing:** weak solutions on the open sets `Ω∖S` and `B(s, r_s)` give a weak solution on their union `Ω`. Split a test function with a smooth partition of unity subordinate to the cover.

### 2.3 `IsCanonicalSol.twist`

This is the paper's step "`v = u e^{-H/2}` is the canonical solution …". Let `P` be holomorphic on `Ω`, `v = u e^{-P}` and `ψ' = ψ − 2Re P`.
- **Same norm:** `|v|² e^{-ψ'} = |u|² e^{-ψ}`, so the map is an isometry.
- **Holomorphic functions correspond:** `H` is holomorphic in `L²(e^{-ψ'})` iff `H e^{P}` is holomorphic in `L²(e^{-ψ})`.
- **Orthogonality transfers:** `∫ v \bar H e^{-ψ'} = ∫ u \overline{(H e^P)} e^{-ψ}`.
- **Weak equation:** `∂̄v = e^{-P} f`, because `e^{-P}α` is again a test function on `Ω`.

### 2.4 `exists_holomorphic_clusterPt` (normal families)

Let `(F_i)` be holomorphic on `U` with `|F_i| ≤ M`, `M` continuous on `U`. Then along any non-trivial filter there is a holomorphic `H`, with `|H| ≤ M`, that is a pointwise cluster point.

*Proof.*
- On a compact `K ⊆ U`, Cauchy's estimate gives a uniform bound on `|F_i'|` on `K`, so the family is equicontinuous on `K`.
- Arzelà–Ascoli (`ArzelaAscoli.isCompact_of_equicontinuous`, compact-open/`UniformOnFun` topology) gives relative compactness.
- Take an ultrafilter `𝒰 ≥ l`. `F_i` converges along `𝒰` locally uniformly to `H`, and `H` is holomorphic (`TendstoLocallyUniformlyOn.differentiableOn`).
- For each `z`, `{i : |F_i z − H z| < ε} ∈ 𝒰`, so this set is frequently in `l`.

(Alternative without Ascoli: use a diagonal argument on a countable dense set together with equicontinuity.)

## 3. Theorem 5 (`Theorem5.lean`)

**Step 0 (reduction to a pointwise hypothesis).**
- Replace `φ` by `φ_r` (M14: `phiAvg`, `abs_phiAvg_sub_le`, `lap_phiAvg`). `IsThinAvg φ Γ` gives `IsThin φ_r Γ`.
- Use `isBFInterpolating_of_abs_sub_le`, which is easy: `e^{-φ}` and `e^{-φ'}` are comparable.
- This also fixes the paper's implicit use of the pointwise hypothesis (N-22.4).

Assume from now on `GoodWeight φ` and `IsThin φ Γ`. Get `(a,b,δ)` from M11 `thin_kernel`, with `π kernelSum ≤ lap φ − δ`. Set `ε₀ = min(ε_s/2, 1/2)`.

**Step 1 (finite subsets).** For each finite `S ⊆ Γ`:
- **Interpolant.** `f_S` is the glued smooth interpolant of the data `c` on `S` (M13 `exists_smooth_interpolant` applied to `S`, or the `glue` API in `Plane/InterpolationAux.lean`).
- **Pointwise bounds.** `|f_S| e^{-φ/2} ≤ C D` and `|∂̄f_S| e^{-φ/2} ≤ C D`, where `D := sup_{w∈Γ} |c(w)| e^{-φ(w)/2}`. `∂̄f_S` vanishes near `S` and is supported in the annuli.
- **Weight.** `ψ_S := φ + ∑_{w∈S} wFun a b (z − w) = logPoleWeight ψ₀ S` with `ψ₀ := φ + ∑_{w∈S} sFun a b (|z−w|²)`. Here `ψ₀ ∈ C²` and `lap ψ₀ = lap φ − π ∑_{w∈S} kernel(z−w) ≥ lap φ − π kernelSum ≥ δ`, since the kernel is `≥ 0`.
- **Bound on `∂̄f_S`.** `|∂̄f_S| e^{-ψ_S/2} ≤ C D` (lower bound of `ψ_S` on the annuli, as in M13 property 5).
- **Canonical solution.**
  - Hörmander (M09) on `Ω = ℂ∖S` gives `U ∈ L²(e^{-ψ_S})`.
  - 2.2 extends the equation across `S`; near `s`, `e^{-ψ_S} ≥ c/|z−s|²`.
  - 2.1 gives the canonical solution `u_S`.
- **`u_S` vanishes on `S`.** By Weyl, `f_S − u_S` is a.e. an entire function `H_S`. Near `w ∈ S`, `∫ |f_S − H_S|²/|z−w|² < ∞`, so `H_S(w) = f_S(w) = c(w)` (removability, M06).

**Step 2 (uniform estimate via F, the paper's harmonic replacement).**
- Fix a countable dense set of centres `a`. For each, M07 gives `G_a` holomorphic on `B(a,3)` with `G_a(a) = 0` and `|φ − φ(a) − 2Re G_a| ≤ K` on `B(a,3)`.
- Take a Taylor polynomial `P_a` of `G_a` with `|P_a − G_a| ≤ 1/2` on `closedBall(a, 2)`, by uniform convergence of the power series on a smaller ball. Then `2 Re P_a` is a global harmonic function, uniformly close to `h_a := 2Re G_a` on `B(a,2)`.
- Apply F to the twisted solution (2.3): weight `ψ_S − 2Re P_a`, which is still `logPoleWeight (ψ₀ − 2Re P_a) S` with the same Laplacian. This gives, for a.e. `z`:
  `|u_S(z)| e^{-Re P_a(z)} e^{-(ψ_S − 2Re P_a)~(z)/2} ≤ C_F · C D`.
- For `|z − a| < 1/2`:
  - `(ψ_S − 2Re P_a)~(z) ≤ sup_{B(a,3/2)} (φ − 2Re P_a) ≤ φ(a) + K + 1`, using `ψ_S ≤ φ` off `S`; take care with the junk values at `S`.
  - `Re P_a(z) ≥ Re G_a(z) − 1/2`.
  - `φ(z) ≥ φ(a) + 2 Re G_a(z) − K`.
- Hence `|u_S(z)| e^{-φ(z)/2} ≤ C' D` for a.e. `z` in `B(a,1/2)`. Countably many centres give it a.e. on ℂ.
- So `|H_S| e^{-φ/2} ≤ |f_S| e^{-φ/2} + |u_S| e^{-φ/2} ≤ C'' D` a.e., hence everywhere by continuity.

**Step 3 (normal families).**
- Apply 2.4 on `U = ℂ`, with `M = C'' D e^{φ/2}`, to the net `S ↦ H_S` along the filter `atTop` on `Finset Γ`.
- The cluster point `H` is entire, satisfies `|H|² e^{-φ} ≤ (C''D)²`, and has `H(w) = c(w)` for all `w ∈ Γ`, since eventually `w ∈ S`. ∎

## 4. Theorem 6 (`Theorem6.lean`)

> The finite step below (Ohsawa on `𝔻∖S`, removability, G for the log-pole weight `ψ_S`) is the original plan. The formal proof now follows M22 §2, which divides out the nodes by `B_S` and applies G to the smooth weight `ψ₀`.

Same scheme in the disc.

**Step 0 (smoothing).** Use M19's `t4_smoothed_weight` to get `φ'` with `|φ − φ'| ≤ K` and `IsDiskThin φ' Γ` (`GoodDiskWeight φ'`). Then `disc_thin_kernel` gives the smooth kernel with margin δ. Finish with `isDiskBFInterpolating_of_abs_sub_le`.

**Step 1 (finite subsets).**
- `f_S`: the disc glued interpolant (`Disc/Theorem3InterpAux`).
- `ψ_S = logPoleWeightDisc ψ₀ S` with `ψ₀ = φ' + ∑ sFn p t₄ (|φ_w(z)|²)`. Here `ψ₀ ∈ C²(𝔻)`, `invLap ψ₀ ≥ δ` (sum over `S` ≤ sum over Γ), so `lap ψ₀ ≥ 0`.
- **η bound.** `η ≥ min(δ/4, 1)/(1−|z|)`, because `(1−|z|) lap ψ₀ ≥ δ(1−|z|)/(1−|z|²)² ≥ δ/(4(1−|z|))`.
- **Premise of G.** `|∂̄f_S| e^{-ψ_S/2}/η ≤ C D`, with `D := sup |c(w)| e^{-φ'(w)/2}`. This uses `|∂̄χ(φ_w)| ≲ (1−|w|²)^{-1}` on the support, and `(1−|z|) ≍ (1−|w|²)` there. It matches the corrected data condition (N-20).
- **Canonical solution.**
  - `ohsawa_on` on `𝔻∖S` gives `U` with `∫|U|² e^{-ψ_S}/(1−|z|²) < ∞`, hence `∫|U|² e^{-ψ_S} < ∞`.
  - 2.2 extends across `S`; 2.1 gives `u_S`.
  - `H_S := f_S − u_S` is a.e. holomorphic on `𝔻` with `H_S(w) = c(w)` on `S`.

**Step 2 (uniform estimate via G).** Countably many centres `a ∈ 𝔻`:
- `disc_local_holo_approx` (with `s = 7/8`) gives `G_a` on the pseudo-disc `Δ_ρ(a, 7/8)`.
- `G_a = G̃_a ∘ φ_a`, with `G̃_a` holomorphic on `B(0, 7/8)`.
- Take a Taylor polynomial `T` of `G̃_a`, close on `closedBall(0, 3/4)`, and set `P_a := T ∘ φ_a`. It is holomorphic on `𝔻`.
- Twist (2.3) with the weight `ψ_S − 2Re P_a`. This is still `logPoleWeightDisc (ψ₀ − 2Re P_a) S`, with the same `lap`, so η is unchanged.
- For `ρ(z,a) < 1/8`: `{ρ(z,ζ) < 1/2} ⊆ {ρ(a,ζ) < 5/8}`, by the triangle inequality (M15).
- Hence `|u_S(z)| e^{-φ'(z)/2} ≤ C' D` a.e., and `|H_S| e^{-φ'/2} ≤ C'' D` on `𝔻`.

**Step 3 (normal families).** Apply 2.4 on `U = 𝔻`, then transfer from `φ'` back to `φ`. ∎

## 5. Lean statements

See the four files. The main ones:

```lean
theorem theorem5 (hF : TheoremF) (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ)
    (hΓ : IsSeparated Γ) (ht : IsThinAvg φ Γ) : IsBFInterpolating φ Γ
theorem theorem6 (hG : TheoremG) (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ)
    (hΓ : IsDiskSeparated Γ) (ht : IsDiskThinAvg φ Γ) : IsDiskBFInterpolating φ Γ
```
