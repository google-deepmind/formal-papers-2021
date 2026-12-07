# The Effective Radius of Self Repelling Elastic Manifolds (`arXiv:2112.13007`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carl Mueller and Eyal Neuman, *"The Effective Radius of Self Repelling Elastic Manifolds"*, `arXiv:2112.13007v2` (published in *The Annals of Applied Probability*, 2023, `doi:10.1214/23-aap1956`).

## Formalization Notes

The items below document minor parameter-domain, exponent, and formula discrepancies identified while formalizing Carl Mueller and Eyal Neuman, *"The Effective Radius of Self Repelling Elastic Manifolds"*, `arXiv:2112.13007v2` (published in *The Annals of Applied Probability*, 2023, `doi:10.1214/23-aap1956`). None of these items affects the main scaling theorem (`Theorem 1.1`).

### 1. Domain Condition `N ≥ 2` in Proposition 3.1(i) (`d = 2`)

- **Source location**: `arXiv:2112.13007v2`, `main.tex` line 668 (Proposition 3.1(i), Section 3), and line 1117 (Section 7).
- **Note**: Proposition 3.1(i) states that for `d = 2` and all `N ≥ 1`, there exist constants `c_1, c_2 > 0` independent of `N, β` such that for all distinct `w, z ∈ S_N^2` and `i = 1, ..., D`,
  $$c_1 \beta^{-1} \le \operatorname{Var}(u^{(i)}(z) - u^{(i)}(w)) \le c_2 \beta^{-1} (\log N)^2.$$
  At `N = 1`, however, `\log 1 = 0`, so the right-hand side vanishes while the left-hand side `c_1 \beta^{-1}` is strictly positive.
- **Formal counterexample**: `Papers.arxiv_2112_13007.not_prop_lem_cov_at_one` in `Papers/arxiv_2112_13007/DGFF.lean` proves that at `N = 1`, `d = 2`, `D = 2`, `β = 1`, no constant `C_2 > 0` can satisfy `Var(u^{(0)}(z) - u^{(0)}(w)) ≤ C_2 (log 1)^2` for distinct points `w ≠ z` in `S_1^2` (since `(log 1)^2 = 0` whereas `1 / 8 ≤ Var`).
- **Amended formalization**: `Papers.arxiv_2112_13007.prop_lem_cov_two` and `Papers.arxiv_2112_13007.variance_dgff_increment_le_two` in `Papers/arxiv_2112_13007/DGFF.lean` assume `2 ≤ N` (where `0 < \log N`), and `Papers.arxiv_2112_13007.variance_dgff_increment_le_two_of_one_le` covers `1 ≤ N` with `(\log N)^2 \vee 1`.

### 2. Domain Condition `N ≥ 2` in Proposition 2.1(i) (`d = 2`)

- **Source location**: `arXiv:2112.13007v2`, `main.tex` line 375 (Proposition 2.1(i), Section 2).
- **Note**: Proposition 2.1(i) states `log Z_N ≥ -C (β + γ) N^2 log N` for `d = 2` without explicitly restricting to `N ≥ 2`. At `N = 1`, however, `log 1 = 0`, so the right-hand side is `0`, whereas `Z_1 < 1` and `log Z_1 < 0` for `γ > 0` (in fact `Z_1 ≤ exp(-9γ)` since `∫ ℓ_1(y, u)^2 dy ≥ 9` by eq. (3.1)).
- **Amended formalization**: `Papers.arxiv_2112_13007.log_partitionFunction_ge_two` in `Papers/arxiv_2112_13007/CollisionAndPartition.lean` includes the mathematically necessary hypothesis `2 ≤ N`. Proposition 2.2(i) (`Papers.arxiv_2112_13007.driftCollisionEnergy_le_two`) holds for all `N ≥ 1` (since `((a^{-1} log 1)^2 ∨ 1) = 1` and `I_1 ≤ 90 γ` at `N = 1`).

### 3. Drift Exponent `(a^{-d} \vee 1)` vs. `(a^{-2} \vee 1)` in Proposition 2.2(ii) (`d ≥ 3`)

- **Source location**: `arXiv:2112.13007v2`, `main.tex` line 624 (Proposition 2.2(ii), Section 2.4), and line 772 (Section 3).
- **Note**: For `d ≥ 3`, Proposition 2.2(ii) states the bound
  $$I_1 \le C \gamma (a^{-2} \vee 1) N^d$$
  uniformly in `a > 0` and `N ≥ 1`. In `d` spatial dimensions, however, the collision probability sum over `z ≠ w ∈ S_N^d` under drift `a > 0` factors across the `d` coordinates and scales as `(a^{-1} \vee 1)^d N^d = (a^{-d} \vee 1) N^d` for small `a > 0`. In Theorem 1.1(ii), Proposition 2.2(ii) is only applied at `a = 1`, where `(1^{-2} \vee 1) = (1^{-d} \vee 1) = 1`.
- **Formal counterexample**: `Papers.arxiv_2112_13007.not_prop_bnd_I_two_exp_in_dim_three` in `Papers/arxiv_2112_13007/Counterexamples.lean` proves in dimension `d = 3` (at `β = 1`, `γ = 1`) that no constant `C > 0` satisfies `I_1 ≤ C (a^{-2} \vee 1) N^3` for all `N ≥ 1` and `a > 0`: taking `N = M^2` and `a = (2 M)^{-1}` yields `I_1 ≥ (1 / 54) M^9`, whereas `C (a^{-2} \vee 1) N^3 = 4 C M^8`.
- **Amended formalization**: `Papers.arxiv_2112_13007.driftCollisionEnergy_le_three` in `Papers/arxiv_2112_13007/CollisionAndPartition.lean` proves the sharp bound
  $$I_1 \le C \gamma ((a^{-1})^d \vee 1) N^d$$
  for all `d ≥ 3`, `N ≥ 1`, `β > 0`, `γ ≥ 0`, and `a > 0`, which yields Proposition 2.1(ii) upon setting `a = 1`.

### 4. Minor Formula and Exponent Adjustments

- **Free-field (`γ = 0`) scaling in Remark 1.3**: Remark 1.3 (Section 1.3, `main.tex` line 336) writes `P_{N,d,D,β}(R_N ≤ K β^{1/2} log N) → 1`, with `β^{1/2}` in place of `β^{-1/2}` (the DGFF has variance proportional to `β^{-1}`). In `Papers/arxiv_2112_13007/EffectiveRadiusBounds.lean`, `dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero_two` (`d = 2`) and `dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero` (`d ≥ 2`) formalize the `K β^{-1/2} log N` bound with `K > 0` independent of `β`, while `dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero_three` (`d ≥ 3`) proves the sharper `K β^{-1/2} √(log N)` scaling.
- **Normalizing constant in eq. (2.5)**: In Section 2.4 (eq. (2.5)), the second equality omits the factor `(2π)^{D N(d)/2}` (restored in Section 4) and writes `d` in place of `D` in the exponent; `Papers.arxiv_2112_13007.dgffNormConst_eq_prod` in `Papers/arxiv_2112_13007/DGFF.lean` records the exact normalizing constant `∏_{k ≠ 0} (√(π / (β λ_k)))^D`.
- **Neumann Laplacian eigenvalues in eq. (4.10)**: In the proof of Lemma 4.1 (Section 4, eq. (4.10)), the paper writes `λ_{j e_1} = λ_j = ((2j - 1)π / (2N + 1))^2`; the exact discrete Neumann Laplacian eigenvalue is `4 sin^2((2j - 1)π / (2(2N + 1)))`, which satisfies the upper bound `λ_{j e_1} ≤ ((2j - 1)π / (2N + 1))^2` proved in `Papers.arxiv_2112_13007.eigVal1D_le_sq_of_pos` (`Papers/arxiv_2112_13007/NeumannLaplacian.lean`) and suffices for `sum_driftCoeff1D_sq_mul_eigVal_le`.

## Source & Attribution

- **Title**: *The effective radius of self repelling elastic manifolds*
- **Author(s)**: Carl Mueller, Eyal Neuman
- **Copyright**: Copyright © 2021-2023 Carl Mueller, Eyal Neuman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13007 (`arXiv:2112.13007v2`); DOI: https://doi.org/10.1214/23-aap1956; The Annals of Applied Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in this formalization reside inside `namespace Papers.arxiv_2112_13007` and are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms:

- **Discrete cube, Dirichlet energy, and Neumann Laplacian** (Section 1.2, Section 2.3): discrete hypercube $S_N^d = [-N, N]^d \cap \mathbb{Z}^d$, discrete Dirichlet energy $H(\mathbf{f}, \mathbf{g})$, discrete Neumann Laplacian $\Delta_{N,d,D}$ (eq. (1.2)), exact discrete cosine-sine eigenbasis $\varphi_{\mathbf{k}}$ (eq. (2.2)), eigenvalues $\lambda_{\mathbf{k}}$ (eq. (2.3)), and mode diagonalization.
- **Discrete Gaussian free field and increment variance bounds** (Proposition 3.1, Section 7): zero-sum Gaussian free field $P_{N,d,D,\beta}$ (eq. (1.3)–(1.5), eq. (2.5)), upper and lower coordinate-increment variance bounds for $d = 2$ and $d \ge 3$ (Proposition 3.1), and a counterexample showing that the $d = 2$ upper bound fails at $N = 1$ (`not_prop_lem_cov_at_one`).
- **Local time, weakly self-avoiding Gibbs measure, and effective radius** (Section 1.2): unit hypercube local time $\ell_N(\mathbf{z}, \mathbf{u})$ (eq. (1.6)), $L^2$ expansion (eq. (3.1)), self-repelling weight and partition function $Z_{N,d,D,\beta,\gamma}$ (eq. (1.7)), Gibbs measure $Q_{N,d,D,\beta,\gamma}$ (eq. (1.8)), and effective radius $R_N(\mathbf{u})$.
- **Cameron–Martin drift shift and partition function lower bounds** (Section 2.4, Section 3, Section 4, Proposition 2.2, Proposition 2.1): linear drift field $\mathbf{a} \cdot \mathbf{x}$, Fourier coefficient bounds (Lemma 4.1), shifted measure $\hat P^{(a)}$ (eq. (2.12)), Jensen bound (eq. (2.15)), relative entropy bound (Proposition 2.2(iii)), discrete Gaussian sum (Lemma 3.2), collision energy bounds (Proposition 2.2(i)-(ii) with the amended exponent $(a^{-d} \vee 1)$ for $d \ge 3$), and partition function lower bounds (Proposition 2.1).
- **Tail estimates and main scaling theorem** (Section 1.3, Section 5, Section 6, Theorem 1.1, Remark 1.3): large-distance tail bounds (Section 5), free-field ($\gamma = 0$) concentration (Remark 1.3), small-distance local-time lower bound (eq. (6.4)) and tail bounds (Section 6), and the main scaling theorem Theorem 1.1 for $d = 2$ and $d \ge 3$.

## Module Map

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1.2 (eq. (1.2)) | `Papers/arxiv_2112_13007/DiscreteCube.lean` | `cube1D`, `cube`, `CubePoint`, `FieldSpace`, `dirichletEnergy`, `neumannLaplacian`, `dirichletBilin_eq_neg_fieldInner_neumannLaplacian` |
| Sections 2.2–2.3 (eq. (2.2), eq. (2.3)) | `Papers/arxiv_2112_13007/NeumannLaplacian.lean` | `eigMode1D`, `eigVal1D`, `eigMode`, `eigVal`, `NonzeroMode`, `dirichletEnergy_eq_sum_eigVal`, `modeSynthesisEquiv` |
| Sections 2.4, 4 (eq. (4.9), Lemma 4.1) | `Papers/arxiv_2112_13007/DriftAndCoefficients.lean` | `driftCoeff1D`, `linearDriftField`, `driftModeShift`, `driftCoeff1D_sq_le`, `sum_driftCoeff1D_sq_mul_eigVal_le` |
| Sections 1.2, 2.2, 3, 7 (Proposition 3.1) | `Papers/arxiv_2112_13007/DGFF.lean` | `dgffMeasure`, `dgffNormConst`, `dgffZeroSumMeasure_eq_withDensity`, `variance_dgff_increment_le_two_log`, `prop_lem_cov_two`, `prop_lem_cov_three`, `not_prop_lem_cov_at_one` |
| Sections 1.2, 3 (eq. (1.6)–(1.8), eq. (3.1)) | `Papers/arxiv_2112_13007/SelfRepellingMeasure.lean` | `unitBox`, `localTime`, `integral_localTime_sq_eq`, `partitionFunction`, `selfRepellingMeasure`, `effectiveRadius` |
| Sections 2.4, 4 (eq. (2.15), Proposition 2.2(iii)) | `Papers/arxiv_2112_13007/PartitionFunctionBound.lean` | `shiftedDgffMeasure`, `neg_add_le_log_partitionFunction`, `driftCollisionEnergy`, `driftTiltEntropy`, `driftTiltEntropy_le` |
| Section 3 (Lemma 3.2) | `Papers/arxiv_2112_13007/CollisionProbability.lean` | `sum_exp_neg_sq_le_three_add_sqrt`, `sum_shifted_box_prob_le` |
| Sections 2.4, 3 (Proposition 2.2(i)-(ii), Proposition 2.1) | `Papers/arxiv_2112_13007/CollisionAndPartition.lean` | `driftCollisionEnergy_le_two`, `driftCollisionEnergy_le_three`, `log_partitionFunction_ge_two`, `log_partitionFunction_ge_three` |
| Sections 1.3, 5, 6 (Theorem 1.1, Remark 1.3) | `Papers/arxiv_2112_13007/EffectiveRadiusBounds.lean` | `dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero_two`, `_three`, `dgffMeasure_effectiveRadius_tendsto_one_of_gamma_zero`, `integral_localTime_sq_ge_of_effectiveRadius_lt`, `theorem_main_two`, `theorem_main_three`, `theorem_main` |
| Section 2.4 (Proposition 2.2(ii) formalization note) | `Papers/arxiv_2112_13007/Counterexamples.lean` | `not_prop_bnd_I_two_exp_in_dim_three` |
