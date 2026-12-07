# Improved Power Decoding of Algebraic Geometry Codes (`arXiv:2105.00178v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

AI-generated Lean 4 formalization adapted from Sven Puchinger, Johan Rosenkilde, and Grigory Solomatov, *Improved Power Decoding of Algebraic Geometry Codes* (`arXiv:2105.00178v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Scope & Canonical Carriers

- **Canonical function-field and code carriers**: Built directly on `TauCeti.IsFunctionField`, `TauCeti.Place`, `TauCeti.Divisor`, `TauCeti.riemannRochSpace`, `TauCeti.Divisor.dim`, `TauCeti.Divisor.goppaEvalLinearMap`, `TauCeti.Divisor.goppaEvalCode` (`PaperLib.FieldTheory.FunctionField.GoppaCode`), and `TauCeti.IsHermitianCoordinates`.
- **Scope**: Formalizes all mathematical definitions, propositions, lemmas, theorems, corollaries, and concrete curve-family parameter computations in Sections 2–6 of `power-decoding-ag.tex` (`arXiv:2105.00178v2`). The heuristic failure-probability commentary in Section 1 / Section 5 and the Monte-Carlo empirical simulation failure rates (OFR columns of Table 1) are non-deductive heuristics/experiments outside the scope of formal proof; all algebraic curve invariants (`g`, rational place counts) and deterministic code/decoder parameters (`k`, `d*`, `tauMaxBound(s, ℓ)`, and exact generic `decodingRadius`) across all 9 rows of Table 1 are proved formally.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2105_00178`:

- `Papers/arxiv_2105_00178/KeyEquations.lean`: Section 2 pointed AG evaluation codes (`PointedGoppaCode`, `evalCode`, `finrank_evalCode`, `finrank_evalCode_of_degree_lt`, `designedMinDist`, `sub_gamma_le_hammingMinDist`, `IsDecodingSolution`) and Section 3 received-word interpolators (`IsInterpolator`, `gamma_add_rho_nonneg_of_isInterpolator`, `exists_isInterpolator`, `exists_isInterpolator_nonneg`), multiplicity-`s` error locators (`errorPositions`, `errorDivisor`, `IsErrorLocator`, `exists_isErrorLocator`, `not_isErrorLocator_of_lt`), auxiliary divisors (`vDivisor`, `qDivisor`, `wDivisor`), and Gao-style key equations (`key_equations`).
- `Papers/arxiv_2105_00178/LinearSystem.lean`: Section 4 canonical Riemann–Roch bases (`rrBasis`), multiplication matrices (`mulMatrix`), interpolation matrix (`interpMatrix`), linearized key-equation problem (`LinearizedKeyEqSpace`, `IsLinearizedKeyEqSolution`), special solution membership (`specialSolution_isLinearizedKeyEqSolution`), block system matrix `U` (`uBlock`, `leftKernelBlock`, `systemMatrix`, `uBlock_mulVec_packVec`, `systemMatrix_mulVec_packVec_eq_zero_iff`, `linearizedKeyEqEquivKer`), and Algorithm 1 (`powerDecode`, `powerDecode_sound`, `powerDecode_recovers_unique`).
- `Papers/arxiv_2105_00178/DecodingRadius.lean`: Section 5 decoding radius (`decodingRadiusSet`, `decodingRadius`), Riemann–Roch dimension bounds (`dim_vDivisor_ge`, `dim_wDivisor_ge`, `dim_qDivisor_sub_ge`, `dim_qDivisor_eq`, `systemCols_ge`, `systemRows_le`), failure threshold (`lin_sys_fail_of_lam_gt`, `two_le_finrank_ker_of_lam_gt`), closed-form radius bound and exact generic-regime equality (`tauMaxReal`, `tauMaxBound`, `decodingRadius_le_tauMaxBound`, `decodingRadius_eq_tauMaxBound`), and Section 5.1 asymptotic convergence to the Johnson radius `n (1 - √(γ / n))` (`tauMaxReal_asymptotics`, `tauMaxBound_asymptotics`, `decodingRadius_asymptotics`).
- `Papers/arxiv_2105_00178/CurveExtensions.lean`: Shared Artin–Schreier / additive Kummer function-field extension theorems (additive polynomial minimal polynomials, totally ramified infinity fibre count, and degree-1 fibre counts via Hilbert's Theorem 90).
- `Papers/arxiv_2105_00178/Hermitian.lean`: Section 6 Hermitian function field `H_q : y^q + y = x^(q + 1)` over `𝔽_{q²}` (`exists_hermitianFunctionField`, `hermitian_genus_eq`, `hermitian_natCard_degree_one_places`, `hermitian_H4_exists_place_six_le_dim_ten`).
- `Papers/arxiv_2105_00178/Suzuki.lean`: Section 6 Suzuki function field `S_q : y^q + y = x^(q_0)(x^q + x)` (`exists_suzukiFunctionField`, `irreducible_suzukiPoly`, `SuzukiFunctionField`, `suzuki_genus_eq`, `suzuki_natCard_degree_one_places`, `suzuki_q_eq_two_over_gf16_natCard_degree_one_places`, `suzuki_q_eq_eight_over_gf4096_natCard_degree_one_places_gt`).
- `Papers/arxiv_2105_00178/GarciaStichtenoth.lean`: Section 6 Garcia–Stichtenoth function field `T_q : y^q + y = x^q / (x^(q - 1) + 1)` over `𝔽_{q²}` (`exists_garciaStichtenothFunctionField`, `irreducible_garciaStichtenothPoly`, `GarciaStichtenothFunctionField`, `garciaStichtenoth_genus_eq`, `garciaStichtenoth_natCard_degree_one_places`, `garciaStichtenoth_exists_place_dim_fifteen_eq_seven`).
- `Papers/arxiv_2105_00178/Applications.lean`: Section 6 1-point and 2-point code constructions (`exists_onePointGoppaCode`, `exists_twoPointGoppaCode`), Table 1 parameter verifications (`hermitian_H4_table1`, `hermitian_H5_table1`, `suzuki_S1_table1`, `garciaStichtenoth_T4_table1`), and joint non-vacuity witness (`nonvacuous_joint_decoder_instance`).
- `Papers/arxiv_2105_00178/ErrataCounterexamples.lean`: Concrete non-degenerate `PointedGoppaCode` and function-field counterexamples witnessing every discrepancy documented in `## Formalization Notes`.

## Source Correspondence

| Source Reference (`power-decoding-ag.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 2, Problem 2.1 (`power-decoding-ag.tex:77-106`) | `PointedGoppaCode`, `evalCode`, `finrank_evalCode`, `finrank_evalCode_of_degree_lt`, `designedMinDist`, `IsDecodingSolution` | Unconditional `ℓ(G) - ℓ(G - D)` and `γ < n` dimension (`## Formalization Notes` §0) |
| Section 3, Definition 3.1 & Lemma 3.2 (`power-decoding-ag.tex:117-156`) | `IsInterpolator`, `exists_isInterpolator`, `exists_isInterpolator_nonneg` | Clarifies `r ≠ 0 ∨ 1 ≤ g` (`## Formalization Notes` §1) |
| Section 3, Definition 3.3 & Lemma 3.4 (`power-decoding-ag.tex:158-171`) | `IsErrorLocator`, `exists_isErrorLocator`, `not_isErrorLocator_of_lt` | Existence for `λ_s ≥ s \lvert E \rvert + g` and nonexistence below `s \lvert E \rvert` |
| Section 3, Lemma 3.5 (`power-decoding-ag.tex:194-211`) | `vDivisor`, `qDivisor`, `wDivisor`, `mul_pow_mem_vDivisor`, `mul_sub_pow_mul_pow_mem` | Requires `0 ≤ ρ` (`## Formalization Notes` §2) |
| Section 3, Theorem 3.6, Eq. (1) (`power-decoding-ag.tex:247-261`) | `key_equations`, `key_equations_mem`, `key_equations_of_isDecodingSolution` | Gao-style key equations for power decoding |
| Section 4, Problem 4.1 & Eq. (2) (`power-decoding-ag.tex:289-307`) | `LinearizedKeyEqSpace`, `IsLinearizedKeyEqSolution`, `specialSolution_isLinearizedKeyEqSolution` | Linearized key-equation system |
| Section 4, Lemma 4.2 (`power-decoding-ag.tex:358-402`) | `rrBasis`, `mulMatrix`, `uBlock`, `uBlock_mulVec_packVec`, `uBlock_mem_of_mem_linearizedKeyEqSpace` | Explicit block matrix `U_t` |
| Section 4, Corollary 4.3, Eq. (3) (`power-decoding-ag.tex:413-439`) | `leftKernelBlock`, `systemMatrix`, `systemMatrix_mulVec_packVec_eq_zero_iff`, `linearizedKeyEqEquivKer` | Global system `U u = 0` and linear equivalence with `ker U` |
| Section 4, Algorithm 1 (`power-decoding-ag.tex:320-336`) | `decodeFromOneDimSpace`, `powerDecode`, `powerDecode_sound`, `powerDecode_recovers_unique` | Power decoding algorithm |
| Section 5, Definition 5.1 (`power-decoding-ag.tex:462-465`) | `decodingRadiusSet`, `decodingRadius`, `two_le_finrank_of_decodingRadius_lt` | Uniqueness region `ν ≤ ε + 1` (`## Formalization Notes` §5) |
| Section 5, Lemma 5.2 (`power-decoding-ag.tex:472-483`) | `dim_vDivisor_ge`, `dim_wDivisor_ge`, `dim_qDivisor_sub_ge`, `dim_qDivisor_eq` | Includes `t γ` and `2g - 1 ≤ deg(Q_t)` (`## Formalization Notes` §3) |
| Section 5, Lemma 5.3 (`power-decoding-ag.tex:490-497`) | `systemCols_ge`, `systemRows_le` | Row/column bounds for `U` (`## Formalization Notes` §3) |
| Section 5, Lemma 5.4, Eq. (4) (`power-decoding-ag.tex:528-534`) | `lin_sys_fail_of_lam_gt`, `two_le_finrank_ker_of_lam_gt` | Corrected `-(ℓ/2) γ - ℓ/(ℓ+1) + g` and `2 ≤ finrank (ker U)` (`## Formalization Notes` §4) |
| Section 5, Corollary 5.5 (`power-decoding-ag.tex:543-548`) | `tauMaxReal`, `tauMaxBound`, `decodingRadius_le_tauMaxBound`, `decodingRadius_eq_tauMaxBound` | Corrected `- ℓ/(s(ℓ+1))`, unconditional upper bound, and exact generic-regime equality (`## Formalization Notes` §5) |
| Section 5.1, Theorem 5.8 (`power-decoding-ag.tex:566-571`) | `tauMaxReal_asymptotics`, `tauMaxBound_asymptotics`, `decodingRadius_asymptotics` | `O(1/i)` convergence to `n (1 - √(γ / n))` (`## Formalization Notes` §6) |
| Section 6, `H_q`, `S_q`, `T_q` & Table 1 (`power-decoding-ag.tex:581-652`) | `hermitian_*`, `suzuki_*`, `garciaStichtenoth_*`, `*_table1` | Curve coordinates, divisor shapes, genus, rational places, Table 1 parameters, and exact generic `decodingRadius` (`## Formalization Notes` §§6–7) |

## Formalization Notes

The notes below record mathematical typos, missing edge-case hypotheses, and parameter misprints in the compiled LaTeX source `power-decoding-ag.tex` (`arXiv:2105.00178v2`) by Sven Puchinger, Johan Rosenkilde, and Grigory Solomatov, together with the amended Lean statements and concrete formal counterexamples in `Papers/arxiv_2105_00178/ErrataCounterexamples.lean`.

### 0. Section 2 (Code Dimension): Omitted `γ < n` Condition

- **Source location**: `power-decoding-ag.tex:96`, Section 2 (`k = ℓ(G)`).
- **Note**: The dimension of an evaluation AG code `C_L(D, G)` is in general `k = ℓ(G) - ℓ(G - D)`. Equality `k = ℓ(G)` requires the evaluation map `L(G) → k^n` to be injective (guaranteed by `γ < n`, i.e. `deg(G) < deg(D)`). When `γ ≥ n`, `ℓ(G - D)` can be nonzero: on the genus-0 code over `𝔽_5` of length `n = 2` with `G = 2 P_∞` (`γ = 2`), `dim_{𝔽_5} C_L(D, G) = 2 ≠ 3 = ℓ(G)`.
- **Formal repair & counterexample**:
  - `PointedGoppaCode.finrank_evalCode` proves the unconditional formula `Module.finrank k C.evalCode = C.divisorG.dim - (C.divisorG - C.evalDivisor).dim`, and `PointedGoppaCode.finrank_evalCode_of_degree_lt` proves `Module.finrank k C.evalCode = C.divisorG.dim` under `C.gamma < n`.
  - `erratum0_finrank_evalCode_requires_gamma_lt_n` constructs the concrete `n = 2, γ = 2` counterexample.

### 1. Section 3 (Interpolator Existence): Zero Received Word in Genus `g = 0`

- **Source location**: `power-decoding-ag.tex:128-130`, Section 3, Lemma 3.2 (existence claim for an `r`-interpolator `R ∈ L(G + ρ P_∞) \ L(G + (ρ - 1) P_∞)` of degree `ρ ≤ n - γ + 2g - 1`).
- **Note**: When `g = 0` and `r = 0`, any nonzero `R ∈ L(G + ρ P_∞)` vanishing at `P_0, …, P_{n-1}` lies in `L(G + ρ P_∞ - D)`, which forces `0 ≤ deg(G + ρ P_∞ - D) = γ + ρ - n`, i.e. `ρ ≥ n - γ > n - γ + 2g - 1 = n - γ - 1`. Thus `r = 0` admits no interpolator of degree `ρ ≤ n - γ + 2g - 1` when `g = 0` (whereas an interpolator of degree `ρ = n - γ ≥ 0` does exist).
- **Formal repair & counterexample**:
  - `PointedGoppaCode.exists_isInterpolator` assumes `r ≠ 0 ∨ 1 ≤ C.genus`; `PointedGoppaCode.exists_isInterpolator_nonneg` provides `0 ≤ ρ ≤ max 0 (n - γ + 2g)` unconditionally.
  - `erratum1_zero_received_word_genus_zero` proves `¬ C.IsInterpolator 0 ρ R` whenever `C.genus = 0` and `ρ ≤ n - γ + 2g - 1`, and `erratum1_witness_genus_zero_code` instantiates it on a concrete genus-0 code over `𝔽_5` (`n = 2, γ = 1`).

### 2. Sections 3–4 (Lemma 3.5, Theorem 3.6, Lemma 4.2): Nonnegativity `0 ≤ ρ`

- **Source location**: `power-decoding-ag.tex:194-261,289-301,358-402`, Lemma 3.5, Theorem 3.6, Problem 4.1, and Lemma 4.2.
- **Note**: When `ρ < 0`, the divisor inclusions `G ≤ G + ρ P_∞` and `V_t ≤ Q_t` fail (`1 ∉ L(Q_t - V_t) = L(t ρ P_∞)`). On the `[4, 2, 3]` Reed–Solomon code over `𝔽_5` (`n = 4, G = P_∞, γ = 1, g = 0`) with message `f = X`, error `e = (1, 0, -1, -2)`, received word `r = (1, 1, 1, 1) ≠ 0`, interpolator `R = 1` of degree `ρ = -1`, `s = t = 1`, `λ_1 = 3`, and error locator `Λ = X(X - 2)(X - 3)`, all hypotheses (`IsDecodingSolution`, `IsInterpolator`, `IsErrorLocator`) hold while `f - R ∉ L(G + ρ P_∞ - D + E)`, `Λ f - Λ R ∉ L(Q_1 - D)`, and `1 ∉ L(Q_1 - V_1)`. Moreover, for `r = (1, 1, 1, 1) ≠ 0`, no interpolator satisfies `0 ≤ ρ ≤ n - γ + 2g - 1 = 2`, justifying the bound `max 0 (n - γ + 2g)` in `exists_isInterpolator_nonneg`. (Note that `mul_pow_mem_vDivisor` does not involve `ρ` and holds unconditionally.)
- **Formal repair & counterexample**:
  - `PointedGoppaCode.sub_interpolator_mem_riemannRochSpace`, `PointedGoppaCode.mul_sub_pow_mul_pow_mem`, `PointedGoppaCode.key_equations`, `PointedGoppaCode.specialSolution_isLinearizedKeyEqSolution`, `PointedGoppaCode.uBlock_mulVec_packVec`, and `PointedGoppaCode.systemMatrix_mulVec_packVec_eq_zero_iff` state `0 ≤ ρ` explicitly.
  - `erratum2_negative_rho_counterexample` constructs the concrete `[4, 2, 3]` counterexample refuting the unguarded Lemma 3.5, Theorem 3.6, Lemma 4.2, and the upper bound `0 ≤ ρ ≤ n - γ + 2g - 1`.

### 3. Section 5 (Lemma 5.2 & Lemma 5.3): Missing `t γ` Term and `γ ≥ 2g - 2` Threshold

- **Source location**: `power-decoding-ag.tex:472-525`, Lemma 5.2 and Lemma 5.3.
- **Note**:
  1. Lemma 5.2 writes `ℓ(V_t) ≥ λ_s + t - g + 1`, omitting the factor `γ` in `t γ` (whereas the proof of Lemma 5.3 uses `λ_s + t γ - g + 1`). On a nonzero `[2, 1, 2]` genus-0 code over `𝔽_5` (`γ = 0, λ_s = 0, t = 1`), `ℓ(V_1) = 1 < 0 + 1 - 0 + 1 = 2`.
  2. Lemma 5.2 and Lemma 5.3 assume `γ ≥ 2g - 2` to conclude `ℓ(Q_t) = deg(Q_t) - g + 1` via Stichtenoth Theorem 1.5.17. However, non-specialty requires `deg(Q_t) ≥ 2g - 1`: on a nonzero 1-point Hermitian `H_4` code (`g = 6, G = 10 P_∞, γ = 10 = 2g - 2, n = 4`), at `λ_s = 0, ρ = 0, s = ℓ = 2`, `ℓ(Q_1) ≥ 6 ≠ 5` and `systemRows ≥ 14 > 13`, exceeding Lemma 5.3's upper bound.
- **Formal repair & counterexamples**:
  - `PointedGoppaCode.dim_vDivisor_ge` states `λ_s + t γ - g + 1 ≤ ℓ(V_t)`, `PointedGoppaCode.dim_qDivisor_eq` assumes `2g - 1 ≤ λ_s + t(γ + ρ)`, and `PointedGoppaCode.systemRows_le` assumes `0 ≤ γ + ρ` and `2g - 1 ≤ λ_s + (γ + ρ)` (note that `0 ≤ γ + ρ` is strictly weaker than Problem 4.1's standing interpolator hypothesis `C.IsInterpolator r ρ R`, as certified by `PointedGoppaCode.gamma_add_rho_nonneg_of_isInterpolator`).
  - `erratum3a_missing_gamma_in_div_sims` and `erratum3b_canonical_divisor_qDivisor_and_systemRows` formally witness both discrepancies on concrete nonzero `PointedGoppaCode` instances.

### 4. Section 5 (Lemma 5.4): Coefficients of `γ` and `ℓ / (ℓ + 1)`

- **Source location**: `power-decoding-ag.tex:528-534`, Lemma 5.4, Eq. (4).
- **Note**: The source prints
  `λ_s > s (2ℓ - s + 1)/(2(ℓ + 1)) n - (ℓ / s) γ + ℓ / (ℓ + 1) + g`,
  whereas expanding `ν > ε + 1` yields
  `λ_s > s (2ℓ - s + 1)/(2(ℓ + 1)) n - (ℓ / 2) γ - ℓ / (ℓ + 1) + g`
  (the coefficient of `γ` is `-ℓ / 2` rather than `-ℓ / s`, and the sign of `ℓ / (ℓ + 1)` is negative rather than positive). On the `[10, 5, 6]` Reed–Solomon code over `𝔽_{11}` (`n = 10, γ = 4, g = 0`) evaluated at `α_i = i + 1 ∈ 𝔽_{11}ˣ`, with `s = 1, ℓ = 2, ρ = 6, λ_1 = 0`, received word `r = (1, …, 1) ≠ 0`, and `r`-interpolator `R = X^10` of degree `ρ = 6`, `λ_1 = 0 > -2/3` satisfies the printed inequality, yet `systemCols = 15 ≤ 21 = systemRows + 1` and `dim_{𝔽_{11}} ker(U) = 1 < 2`.
- **Formal repair & counterexample**:
  - `PointedGoppaCode.lin_sys_fail_of_lam_gt` and `PointedGoppaCode.two_le_finrank_ker_of_lam_gt` prove both `systemRows + 1 < systemCols` and `2 ≤ dim_k ker(U)` above the corrected threshold assuming only `1 ≤ s ≤ ℓ` and `0 ≤ ρ` (without requiring `deg(Q_t) ≥ 2g - 1`).
  - `erratum4_lin_sys_fail_counterexample` constructs the concrete `[10, 5, 6]` Reed–Solomon counterexample with `r ≠ 0`, `C.IsInterpolator r 6 R`, and `dim_{𝔽_{11}} ker(U) = 1`.

### 5. Section 5 (Definition 5.1 & Corollary 5.5): Inequality Direction, Sign of `ℓ / (s(ℓ + 1))`, and Exact Equality Regime

- **Source location**: `power-decoding-ag.tex:462-465,543-548`, Definition 5.1 and Corollary 5.5 defining `τ_max(ℓ, s)`.
- **Note**:
  1. Definition 5.1 describes `τ_max` as the greatest `τ` for which `ν > ε + 1`, which is the failure region (unbounded above for every code with `1 ≤ s, 1 ≤ ℓ`); the uniqueness region is `ν ≤ ε + 1`.
  2. Corollary 5.5 writes `⌊(2ℓ - s + 1)/(2(ℓ + 1)) n - (ℓ / (2s)) γ + ℓ / (s(ℓ + 1))⌋` with `+ ℓ / (s(ℓ + 1))` instead of `- ℓ / (s(ℓ + 1))` (arising from the sign of `ℓ / (ℓ + 1)` in Lemma 5.4), and claims equality unconditionally, whereas `decodingRadius s l ρ ≤ tauMaxBound s l` holds for all `1 ≤ s ≤ ℓ, 0 ≤ ρ`, exact equality holds in the non-special generic-interpolator regime (`0 ≤ γ`, `n ≤ γ + ρ`, `2g - 1 ≤ s * tauMaxBound + g`), and strict inequality `decodingRadius < tauMaxBound` occurs when `γ + ρ < n` (e.g. genus-0 code over `𝔽_{23}` with `n = 21, γ = 10, s = 1, ℓ = 2, ρ = 0`, where `tauMaxBound = 3` while `decodingRadius < 3`).
- **Formal repair & counterexamples**:
  - `PointedGoppaCode.decodingRadius` maximizes over `ν ≤ ε + 1`, `PointedGoppaCode.decodingRadius_le_tauMaxBound` proves the unconditional upper bound (assuming only `1 ≤ s ≤ ℓ, 0 ≤ ρ`), and `PointedGoppaCode.decodingRadius_eq_tauMaxBound` proves exact equality in the generic non-special regime.
  - `erratum5a_unbounded_failure_region` proves `¬ BddAbove` for `{τ | systemRows + 1 < systemCols}`, and `erratum5b_decodingRadius_corollary_sign_and_strict_lt` proves both `C₁.decodingRadius 2 4 49 = 29 ≠ 30` on `H_4` and `C.decodingRadius 1 2 0 < 3 = C.tauMaxBound 1 2` on the `n = 21, γ = 10` code.

### 6. Section 5.1 (Theorem 5.8) & Table 1 Row 3 (`H_5`)

- **Source location**: `power-decoding-ag.tex:566-575,631`, Theorem 5.8 and Table 1 Row 3 (`H_5`, `n = 125, γ = 55`).
- **Note**:
  1. When `γ = 0`, `s_i = ⌊√(γ / n) i⌋ + 1 = 1`, giving `τ_max_real(1, i) = (n - 1) i / (i + 1) ≤ n - 1`, which stays at distance `≥ 1` from `n (1 - √(γ / n)) = n` as `i → ∞`; thus `0 < γ` is required. When `γ = n > 0`, `s_i = i + 1 > ℓ_i = i` (violating `s_i ≤ ℓ_i` for `decodingRadius`) and `tauMaxBound(i + 1, i) = -1` for all `i ≥ 1` while `n (1 - √(γ / n)) = 0`. Moreover, for the integer-valued floored bound `tauMaxBound`, the `O(1 / i)` error must sit inside the floor `⌊n (1 - √(γ / n)) - O(1 / i)⌋` whenever `n (1 - √(γ / n)) ∉ ℤ` (e.g. `H_4` Row 1 where `64 - 8√15 ∉ ℤ`).
  2. Table 1 Row 3 (`H_5`, `γ = 55, n = 125, s = 2`) prints `ℓ = 5` alongside `τ = 36^+`, whereas `τ_max_bound(2, 5) = 24` and `τ_max_bound(2, 3) = 36` (matching Row 4's `ℓ = 3`).
- **Formal repair & counterexamples**:
  - `PointedGoppaCode.tauMaxReal_asymptotics` and `PointedGoppaCode.tauMaxBound_asymptotics` assume only `0 < γ` and `0 < n` (placing `O(1 / i)` inside the floor for `tauMaxBound`), and `PointedGoppaCode.decodingRadius_asymptotics` connects directly to `C.decodingRadius` under `0 < γ < n` and `0 ≤ ρ` (giving eventual `≤`, and eventual `=` under `n ≤ γ + ρ`).
  - `erratum6_asymptotics_zero_gamma_and_table1_row3` proves the `γ = 0` distance-`≥ 1` lower bound, `erratum6b_asymptotics_gamma_eq_n_and_non_integer_johnson` witnesses the `γ = 0` and `γ = n` failures and the non-integer Johnson-radius obstruction on `H_4`, and `hermitian_H5_table1` proves both `24` (`ℓ = 5`) and `36` (`ℓ = 3`) for Table 1 Row 3.

### 7. Section 6 (Suzuki Function Field `S_q`): Base Field of Rational Place Count

- **Source location**: `power-decoding-ag.tex:604-608`, Section 6 bullet on the Suzuki function field `S_q : y^q + y = x^{q_0}(x^q + x)` over `𝔽_{q^4}` (`q = 2 q_0^2 > 2`).
- **Note**: The text states that `S_q` over `𝔽_{q^4}` has `q^2 + 1` rational places. In fact, `S_q` has `q^2 + 1` rational places over `𝔽_q` (Stichtenoth, *Algebraic Function Fields and Codes*, Proposition 6.4.4 / Example 6.4.5), whereas over `𝔽_{q^4}` it is a maximal curve with `q^4 + 1 + 2 g q^2 = q^4 + 2 q_0 q^2 (q - 1) + 1 > q^2 + 1` rational places (in particular, `25` rational places for `S_1` (`q_0 = 1, q = 2`) over `𝔽_{16}`, which is why Table 1 Rows 5–8 use `n = 24` and `n = 23`, and strictly more than `8^2 + 1 = 65` rational places for `S_8` (`q_0 = 2, q = 8 > 2`) over `𝔽_{8^4}`).
- **Formal repair & counterexample**:
  - `suzuki_natCard_degree_one_places` proves `q^2 + 1` rational places over `𝔽_q`, `suzuki_q_eq_two_over_gf16_natCard_degree_one_places` proves `25` rational places for `S_1` over `𝔽_{16}`, and `suzuki_q_eq_eight_over_gf4096_natCard_degree_one_places_gt` proves `65 < Nat.card {P // P.degree = 1}` for `S_8` (`q = 8 > 2`) over `𝔽_{8^4}`.
  - `erratum7_suzuki_rational_places` bundles all three function fields together with their `TauCeti.IsFunctionField` and `IsSuzukiCoordinates` witnesses.

## Source & Attribution

- **Title**: *Improved Power Decoding of Algebraic Geometry Codes*
- **Authors**: Sven Puchinger, Johan Rosenkilde, Grigory Solomatov
- **Source**: `arXiv:2105.00178v2` (https://arxiv.org/abs/2105.00178), compiled from `power-decoding-ag.tex`.
- **Copyright**: Original paper copyright (c) 2021 the author(s).
- **License & Disclaimer of Warranties**: Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode). As set out in Section 5 of CC BY 4.0, the licensed material and this adaptation are provided as-is and as-available, without warranties of any kind.
- **AI-Generated Adaptation & Non-Endorsement**: All Lean 4 modules under `Papers/arxiv_2105_00178/` and `README.md` constitute an AI-generated formalization adapted from `arXiv:2105.00178v2` (mathematical statements and proofs translated and formalized in Lean 4); no endorsement by the original authors is implied.
