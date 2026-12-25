# M00 — Statement-level definitions

**Lean file:** `BerndtssonOrtegaCerda/Defs.lean`, which imports only `Mathlib`. `Challenge.lean` copies it verbatim.

**Dependencies:** Mathlib only. The definitions use `Laplacian.laplacian` from `Mathlib.Analysis.InnerProductSpace.Laplacian`, together with `fderiv`, `ncard`, `∫⁻`, `∑'` and `LocallyIntegrableOn`.

## Definitions and their sources

| Lean | Paper | Notes |
|---|---|---|
| `lap φ z = ¼ · Δ_std φ z` | p. 111: "Δ = ∂²/∂z∂z̄, a convention which differs from the standard one by a factor 4" | `Laplacian.laplacian` on `ℂ` (real inner product space). Sanity check `lap_const_mul_normSq` in M01. |
| `fockNormSq φ f = ∫⁻ ofReal(‖f‖² e^{-φ})` | p. 110, `‖f‖²_φ = ∫ |f|² e^{-φ}` | `ℝ≥0∞`, so it is `∞` if not integrable. |
| `MemFock φ f` | `F²_φ = {h ∈ H(ℂ); ‖h‖²_φ < ∞}` | `Differentiable ℂ f ∧ fockNormSq φ f < ∞`. |
| `seqNormSq φ Γ c = ∑'_{z∈Γ} ofReal(‖c z‖² e^{-φ z})` | `‖ξ‖² = ∑ |c_j|² e^{-φ(z_j)}` (p. 110) | Sequences are subsets of ℂ; data are functions `c : ℂ → ℂ` read on `Γ`. |
| `IsSampling φ Γ` | p. 110 | `∃ A B : ℝ≥0, 0 < A ∧ ∀ h ∈ F²_φ, A‖h‖² ≤ Σ ≤ B‖h‖²`. |
| `IsInterpolating φ Γ` | p. 110 | Every `c` with `seqNormSq < ∞` is `h|_Γ` for some `h ∈ F²_φ`. |
| `IsSeparated Γ` | p. 111: "inf of the distances between distinct points is strictly positive" | `∃ ε > 0, ∀ a b ∈ Γ, a ≠ b → ε ≤ dist a b`. |
| `IsThin φ Γ` | p. 112 | `∃ r > 0, δ > 0, ∀ z, (Γ ∩ ball z r).Finite ∧ ncard/r² < lap φ z − δ`. The paper's stray exponent `n(Γ∩Δ(z,r))^μ` is a typo; see NOTEBOOK. |
| `IsDenseFor φ Γ` | p. 111 | `∃ r > 0, δ > 0, ∀ z, Infinite ∨ lap φ z + δ < ncard/r²`. |
| `avgLap φ z r` | Thm 2: `(1/πr²) ∫_{|ζ−z|<r} Δφ` | Bochner integral; `Δφ` is continuous for `C²` φ. |
| `IsThinAvg`, `IsDenseAvg` | Thm 2(a),(b) | Same shape as `IsThin`/`IsDenseFor`, with `avgLap`. |
| `GoodWeight φ` | "φ subharmonic in ℂ and Δφ uniformly bounded" | `C²`, `0 ≤ lap φ`, `lap φ ≤ M`. The class of the paper is `BddLapWeight` (M24). |
| `IsSubharmonic φ` | p. 110 | Upper semicontinuous, locally integrable, `φ z ≤` its mean on every disc. |
| `HasWeakLap φ Λ` | `Δφ = Λ` in the sense of distributions | `∫ φ Δχ = ∫ Λ χ` for smooth compactly supported `χ`. |
| `BddLapWeight φ Λ` | Thm 1, 2, 5: "φ subharmonic in ℂ and Δφ uniformly bounded" | Subharmonic, weak Laplacian `Λ`, `0 ≤ Λ ≤ M` a.e. |
| `IsThinAE Λ Γ`, `IsDenseAE Λ Γ` | pp. 111–112, for `Δφ = Λ ∈ L^∞` | As `IsThin`/`IsDenseFor`, for almost all `z`. See M24, §1. |
| `IsThinMean Λ Γ`, `IsDenseMean Λ Γ` | Thm 2(a),(b), for `Δφ = Λ ∈ L^∞` | As `IsThinAvg`/`IsDenseAvg`, for all `z`. |
| `𝔻 = ball 0 1` | `𝔻` | |
| `bergmanNormSq φ f = ∫⁻_𝔻 ofReal(‖f‖² e^{-φ}/(1−‖z‖²))` | p. 117 | |
| `MemBergman`, `diskSeqNormSq`, `IsDiskSampling`, `IsDiskInterpolating` | p. 117 | Data weight `(1 − |z_j|²)`. |
| `mobius z ζ = (z − ζ)/(1 − z̄ζ)` | `φ_z(ζ)` (p. 118) | |
| `pseudoHyp z ζ = ‖mobius z ζ‖` | `ρ(z, ζ)` (p. 117) | |
| `IsDiskSeparated Γ` | p. 117 | Includes `Γ ⊆ 𝔻`. |
| `invLap φ z = (1−‖z‖²)² lap φ z` | `Δ̃` (p. 119) | |
| `invDensity ζ = (π(1−‖ζ‖²)²)⁻¹` | `dλ = dm/π(1−|z|²)²` (p. 118) | |
| `xiRaw`, `xiConst`, `xi` | `ξ_r` (p. 119) | `c_r = ∫ xiRaw dλ`. |
| `nuConvXi Γ r z = ∑'_{w∈Γ} ofReal(ξ_r(φ_z(w)))` | `(ν ∗ ξ_r)(z)` with `ν = π ∑ (1−|z_i|²)² δ_{z_i}` | The factors `π(1−|z_i|²)²` cancel against the density of `dλ`. |
| `IsDiskThin`, `IsDiskDense` | p. 119 | `1/2 < r < 1`. |
| `invConvXi f r z = ∫_𝔻 ξ_r(φ_z ζ) f(ζ) dλ(ζ)` | `(f ∗ ξ_r)(z)` (p. 118) | |
| `IsDiskThinAvg`, `IsDiskDenseAvg` | Thm 4 | |
| `GoodDiskWeight φ` | Thm 3: "φ subharmonic in 𝔻, C², Δ̃φ uniformly bounded" | |
| `IsDiskSubharmonic φ` | p. 125 | Upper semicontinuous and locally integrable on `𝔻`, `φ z ≤` its mean on every disc with closure in `𝔻`. |
| `HasDiskWeakLap φ Λ` | `Δφ = Λ` on `𝔻` in the sense of distributions | `∫_𝔻 φ Δχ = ∫_𝔻 Λ χ` for smooth `χ` with compact support in `𝔻`. |
| `BddDiskLapWeight φ L` | Thm 6: "φ subharmonic in 𝔻 and Δ̃φ uniformly bounded" | Subharmonic, weak Laplacian `L/(1−‖z‖²)²`, `0 ≤ L ≤ M` a.e. on `𝔻` (M25). |
| `IsDiskThinMean L Γ` | hypothesis of Thm 4(a), for `Δ̃φ = L ∈ L^∞` | As `IsDiskThinAvg`, for all `z ∈ 𝔻`. |
| `HasInvLapGE ψ δ` | Thm E: "ψ any subharmonic function in 𝔻 with Δ̃ψ > δ" | `ψ ∈ L¹_loc(𝔻)` and `δ∫χ/(1−‖z‖²)² ≤ ∫ψΔχ` for test functions `χ ≥ 0` (M26). |
| `dbar f z = ½(Df(z)1 + i Df(z) i)` | `∂/∂z̄` | |
| `IsWeakDbarSol Ω u g` | Appendix, p. 126: "∂̄u = g in the sense of distributions" | Requires local integrability, so the Bochner integrals are not junk. Tested against smooth compactly supported `α` with `tsupport α ⊆ Ω`. |
| `MemBF`, `IsBFInterpolating` | p. 124 | |
| `MemDiskBF`, `IsDiskBFInterpolating` | p. 125 | **Corrected** data condition, without the factor `(1−|z_j|²)`; see NOTEBOOK. |

## Fidelity checks (proved in M01 / M15)

1. `lap (fun z ↦ α * ‖z‖^2) z = α` (M01, `lap_const_mul_normSq`). So for `φ = α|z|²` the condition "Γ thin" reads `n(Γ ∩ Δ(z,r))/(πr²) < α/π − δ/π` for one `r`. By the averaging argument on p. 111 this is equivalent to `D⁺(Γ) < α/π` of Theorem A. Only the computation of `lap` is formalized; the equivalence with `D⁺` is not.
2. For `φ = α log 1/(1−|z|²)`: `invLap φ = α`. This matches Theorem C (`D⁺ < α`). Proved in M15 (`invLap_log_bergman`).

## Lean statements

See `BerndtssonOrtegaCerda/Defs.lean`; the file is short and fully documented.
