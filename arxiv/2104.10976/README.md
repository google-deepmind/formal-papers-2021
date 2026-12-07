# Formalization of `arXiv:2104.10976`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helge Knutsen, *"Daubechies' Time-Frequency Localization Operator on Cantor Type Sets II"*, Journal of Functional Analysis **282** (2022), 109412 (`arXiv:2104.10976v1`, DOI: `10.1016/j.jfa.2022.109412`).

## Scope

This formalization covers **100%** of the compiled mathematical content of `arXiv:2104.10976v1`:

- Daubechies' 1988 radial spectral theorem for time-frequency localization operators with Gaussian window (proved in full from first principles in `PaperLib.Analysis.Gabor.LocalizationOperator` via the Bargmann–Fock transform and Hermite Hilbert basis, with self-adjointness, compactness, and operator-norm characterization),
- Generalized Cantor set constructions, Cantor functions, and weak subadditivity (Section 2 & Appendix A),
- Relative areas, monotonicity/ordering lemmas, operator-norm eigenvalue reduction, exact first-eigenvalue formula, uniform exponential decay, and radius-condition bounds (Sections 3.1–3.4),
- Reverse canonical alphabet counterexample showing that the canonical asymptote is not universal across alphabets (Section 3.5 & Theorem 3.3 (c)),
- Indexed Cantor set generalizations, positive-measure examples, sufficient exponential decay conditions, and non-vanishing counterexample (Section 4).

All definitions and theorems across both `PaperLib.Analysis.Gabor.LocalizationOperator` and `Papers.arxiv_2104_10976` are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

Four localized indexing, boundary, or display discrepancies in the compiled preprint source (Equation (4.1) scale ordering, Theorem 3.3 (b) at $n = 0$, Lemma 3.7 equality at $n = 0$, and an intermediate display typo in Example 4.1) are documented with counterexamples or clarifications and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Daubechies' time-frequency localization operator on Cantor type sets II*
- **Author(s)**: Helge Knutsen
- **Copyright**: Copyright © 2022 Helge Knutsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.10976v1 (`arXiv:2104.10976v1`); DOI: https://doi.org/10.1016/j.jfa.2022.109412; Journal of Functional Analysis **282** (2022), 109412
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Layout

### Reusable Foundation (`PaperLib`)
- `PaperLib/Analysis/Gabor/LocalizationOperator.lean`: Daubechies' Hermite functions (including Rodrigues iterated-derivative identity), Hilbert basis `Gabor.daubechiesHermiteBasis`, weak localization operator `Gabor.localizationOperator`, radial weights `Gabor.radialLocalizationWeight`, eigenvalues `Gabor.radialLocalizationEigenvalue`, Daubechies' 1988 radial spectral diagonalization, self-adjointness, compactness, and operator-norm formula.

### Paper Modules (`Papers.arxiv_2104_10976`)
- `Papers/arxiv_2104_10976.lean`: Umbrella export importing all eight paper modules.
- `Papers/arxiv_2104_10976/GammaDensity.lean`: Gamma densities $f_k(r) = r^k e^{-r}/k!$, unimodality, reflection asymmetry $f_k(k - t) \le f_k(k + t)$, tail identities, optimal ball comparison, and decreasing-weight integral dominance.
- `Papers/arxiv_2104_10976/CantorSet.lean`: Canonical/reverse canonical alphabets, fixed and nested indexed discrete/continuous/radial Cantor sets, Cantor functions, and weak subadditivity (Lemma 2.2 / Lemma A.1).
- `Papers/arxiv_2104_10976/RelativeAreas.lean`: Relative areas $\mathcal{A}_{k, M, \mathcal{A}}(s, T)$, monotonicity in $T$ (Lemma 3.4), antitone ordering in $k$ (Lemma 3.5), non-canonical comparison (Corollary 3.2), recursive product formulas, and non-shifted weak subadditivity (Lemma 3.6).
- `Papers/arxiv_2104_10976/CantorOperators.lean`: `daubechiesCantorOp`, `indexedDaubechiesCantorOp`, `cantorEigenvalue`, `indexedCantorEigenvalue`, Daubechies' spectral theorem specialization (Theorem 2.1), optimal localization ball (eq. 2.4), Corollary 3.1, Theorem 3.1, and Lemma 3.7 (+ `n = 0` erratum).
- `Papers/arxiv_2104_10976/TailBounds.lean`: Geometric-scale product asymptotics for Proposition 3.1 and Stirling-based upper Gamma tail bounds (Lemma 3.11).
- `Papers/arxiv_2104_10976/ExponentialDecay.lean`: Proposition 3.1, Theorem 3.2 + Remark, and Theorem 3.3 (a)–(b) (+ `n = 0` erratum).
- `Papers/arxiv_2104_10976/CounterexampleAsymptote.lean`: Lemma 3.8, inner radius exclusion and universal bound (eqs. 3.9–3.10), Lemma 3.9 + Remark, Lemma 3.10 (A)–(B), Example 3.1, Proposition 3.2, Proposition 3.3, Theorem 3.3 (c), and unified Theorem 3.3.
- `Papers/arxiv_2104_10976/IndexedCantor.lean`: Section 4 recursion (eq. 4.4) and product / square-root product identities (eqs. 4.5–4.6), Example 4.1, Theorem 4.1, Theorem 4.2, and literal eq. (4.1) counterexamples.

## Paper-to-Lean Correspondence

| Paper Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Theorem 2.1 (`theorem_derivation_spectrum_gaussian_window`, Daubechies 1988, §2.1) | `Gabor.localizationOperator_radial_apply_daubechiesHermiteBasis`, `theorem_derivation_spectrum_gaussian_window` | `PaperLib/Analysis/Gabor/LocalizationOperator.lean`, `CantorOperators.lean` |
| Optimal localization ball (eq. 2.4) | `optimal_localization_ball` | `CantorOperators.lean` |
| Lemma 2.2 & Lemma A.1 (Weak subadditivity) | `cantorFunction_weak_subadditivity`, `cantorFunction_subadditive_canonical` | `CantorSet.lean` |
| Theorem 3.1 (`Theorem_operator_norm_eigenvalue_bound`) | `theorem_operator_norm_eigenvalue_bound`, `opNorm_daubechiesCantorOp_canonical` | `CantorOperators.lean` |
| Theorem 3.2 (`Theorem_operator_norm_exponential_decay`) | `theorem_operator_norm_exponential_decay`, `theorem_operator_norm_exponential_decay_mul` | `ExponentialDecay.lean` |
| Remark after Theorem 3.2 | `remark_canonical_asymptote_precise` | `ExponentialDecay.lean` |
| Theorem 3.3 (`theorem_radius_conditon`) | `theorem_radius_condition`, `theorem_radius_condition_upper`, `theorem_radius_condition_lower_of_one_le`, `theorem_radius_condition_ab_eventually`, `theorem_radius_condition_c` | `ExponentialDecay.lean`, `CounterexampleAsymptote.lean` |
| Lemma 3.4 (`lemma_eigenvalue_increasing_radius`) | `strictMonoOn_relativeAreaCanonicalZero`, `cantorEigenvalue_zero_canonical_mono_radius` | `RelativeAreas.lean`, `CantorOperators.lean` |
| Lemma 3.5 (`lemma_relative_area_canonical_alphabet_ordering`) | `relativeArea_canonical_antitone_k`, `relativeArea_canonical_le_zero` | `RelativeAreas.lean` |
| Corollary 3.1 (`corollary_canonical_alphabet_largest_eigenvalue`) | `corollary_canonical_alphabet_largest_eigenvalue`, `indexed_canonical_alphabet_largest_eigenvalue` | `CantorOperators.lean` |
| Corollary 3.2 (`lemma_relative_area_s_geq_k`) | `relativeArea_le_canonical_of_le`, `relativeArea_le_canonical_zero_of_le` | `RelativeAreas.lean` |
| Lemma 3.6 (`lemma_non_shifted_iterates_weak_subadditivity`) | `setIntegral_cantorSet_inter_Ici_le_shift`, `setIntegral_cantorSet_inter_Icc_le_shift` | `RelativeAreas.lean` |
| Lemma 3.7 (`lemma_first_eigenvalue_formula`) | `lemma_first_eigenvalue_formula`, `lemma_first_eigenvalue_canonical_formula`, `lemma_first_eigenvalue_bound`, `lemma_first_eigenvalue_eq_iff` | `CantorOperators.lean` |
| Proposition 3.1 (`proposition_first_eigenvalue_bounds`) | `proposition_first_eigenvalue_bounds`, `proposition_first_eigenvalue_bounds_mul` | `ExponentialDecay.lean` |
| Lemma 3.8 (Reverse canonical shift) | `discreteCantorSet_reverseCanonical`, `cantorSet_reverseCanonical` | `CounterexampleAsymptote.lean` |
| Inner radius exclusion & universal bound (eqs. 3.9–3.10) | `cantorEigenvalue_reverseCanonical`, `cantorEigenvalue_reverseCanonical_le_floor`, `eigenvalue_universal_bound`, `exists_ge_floor_innerRadius_eq_opNorm_reverseCanonical` | `CounterexampleAsymptote.lean` |
| Lemma 3.9 (`lemma_limit_relative_area`) & Remark | `lemma_limit_relative_area_gt_one`, `lemma_limit_relative_area_one`, `remark_limit_relative_area_eq_zero` | `CounterexampleAsymptote.lean` |
| Lemma 3.10 (`lemma_limit_area_caveat`) | `lemma_limit_area_caveat_A_gt_one`, `lemma_limit_area_caveat_A_one`, `lemma_limit_area_caveat_B`, `lemma_limit_area_caveat_B_mul`, `lemma_limit_area_caveat_B_half` | `CounterexampleAsymptote.lean` |
| Example 3.1 | `example_common_relative_area_upper_bound` | `CounterexampleAsymptote.lean` |
| Lemma 3.11 (`lemma_insignificant_integral`) | `lemma_insignificant_integral`, `lemma_insignificant_integral_Ici` | `TailBounds.lean` |
| Proposition 3.2 (`proposition_significant_and_insignificant_integral_estimate`) | `proposition_significant_and_insignificant_integral_estimate` | `CounterexampleAsymptote.lean` |
| Proposition 3.3 (Reverse-to-canonical quotient limit) | `proposition_reverse_canonical_quotient_tendsto_zero` | `CounterexampleAsymptote.lean` |
| Section 4 Recursion & Product Identities (eqs. 4.4–4.6) | `indexedCantorEigenvalue_succ_zero`, `indexedCantorEigenvalue_zero_canonical_eq_prod`, `indexedCantorEigenvalue_zero_canonical_eq_sqrt_prod`, `indexed_operator_norm_eigenvalue_bound` | `IndexedCantor.lean`, `CantorOperators.lean` |
| Example 4.1 (Positive-measure indexed Cantor set) | `example_positive_measure_fixed_radius`, `example_positive_measure_increasing_radius`, `exists_positive_measure_indexed_cantor_set` | `IndexedCantor.lean` |
| Theorem 4.1 (`theorem_indexed_cantor_set_exponential_decay`) | `theorem_indexed_cantor_set_exponential_decay` | `IndexedCantor.lean` |
| Theorem 4.2 (`theorem_indexed_cantor_set_counterexample`) | `theorem_indexed_cantor_set_counterexample` | `IndexedCantor.lean` |

## Formalization Notes

This section records localized mathematical discrepancies found in the compiled LaTeX source
`Daubechies_time_frequency_localization_operator_on_Cantor_type_sets_part_II.tex` of Helge
Knutsen, *"Daubechies' Time-Frequency Localization Operator on Cantor Type Sets II"*
(`arXiv:2104.10976v1`, DOI `10.1016/j.jfa.2022.109412`). Where a literal statement fails on a
boundary or indexing case, the formalization provides both a formally verified counterexample
(proved under standard Lean axioms) and a verified sharp repair together with all downstream
results.

---

### 1. Section 4, Equation (4.1): Reversed Scale Ordering in Indexed Discrete Cantor Sets

- **Location**: `Daubechies_time_frequency_localization_operator_on_Cantor_type_sets_part_II.tex:775-777` (`arXiv:2104.10976v1`), Equation (4.1), compared with Equation (4.4) (`:821-825`), Equations (4.5)–(4.6) (`:842-847`), and Theorem 4.2 (`:809-815`).
- **Discrepancy**: Equation (4.1) defines the discrete $n$-iterate indexed Cantor set as
  $$\mathcal{C}_n^{(d)}(\{M_j\}_j, \{\mathcal{A}_j\}_j) := \left\{\sum_{j=1}^n a_j \prod_{l=1}^{j-1} M_l \;\middle|\; a_j \in \mathcal{A}_j \text{ for } j = 1, \dots, n\right\}.$$
  When divided by $M_1 \cdots M_n$ in Equation (4.2), digit $a_j$ receives weight $(M_j M_{j+1} \cdots M_n)^{-1}$, so $a_n$ becomes the coarsest scale ($M_n^{-1}$) and $a_1$ the finest scale ($(M_1 \cdots M_n)^{-1}$). Consequently, incrementing $n \mapsto n+1$ prepends a new coarsest scale rather than subdividing existing intervals at scale $(M_1 \cdots M_n)^{-1}$.
  1. The recursive relation (4.4) (`:821-825`) fails already at $n = 2$ for $M_1 = 2$, $M_2 = 3$, $\mathcal{A}_1 = \{0\}$, $\mathcal{A}_2 = \{0, 1\}$, and $R = 1$.
  2. Under the literal Equation (4.1) definition, for *every* sequence of bases $M_j \ge 2$ and alphabets with $|\mathcal{A}_j| / M_j \le \varepsilon < 1$ and radius $\pi R^2(n) = \gamma (M_1 \cdots M_n)^{1/2}$, the operator norm satisfies $\|P_{\mathcal{C}_n(R(n), \{M_j\}_j, \{\mathcal{A}_j\}_j)}\|_{\mathrm{op}} \to 0$ as $n \to \infty$, contradicting Theorem 4.2 (`:809-815`).
- **Formal Counterexamples**:
  - `Papers.arxiv_2104_10976.errata_literal_eq41_recursion_fails_at_n2` (`Papers/arxiv_2104_10976/IndexedCantor.lean`): proves that Equation (4.4) fails at $n = 2$ for the concrete literal construction `literalIndexedCantorEigenvalue`.
  - `Papers.arxiv_2104_10976.errata_literal_eq41_opNorm_tendsto_zero` (`Papers/arxiv_2104_10976/IndexedCantor.lean`): proves universal convergence $\|P_n^{\mathrm{lit}}\|_{\mathrm{op}} \to 0$ under the hypotheses of Theorem 4.2.
- **Sharp Repair**: Replacing the scale weight $\prod_{l=1}^{j-1} M_l$ by the coarse-to-fine nested weight $\prod_{l=j+1}^n M_l$ (implemented in `Papers.arxiv_2104_10976.indexedDiscreteCantorSet` and `indexedCantorSet`) aligns Equation (4.1) with the nested subdivision used throughout Section 4. Under this repaired definition, Equation (4.4) (`indexedCantorEigenvalue_succ_zero`), Equations (4.5)–(4.6) (`indexedCantorEigenvalue_zero_canonical_eq_prod`, `indexedCantorEigenvalue_zero_canonical_eq_sqrt_prod`), Example 4.1 (`example_positive_measure_fixed_radius`, `example_positive_measure_increasing_radius`, `exists_positive_measure_indexed_cantor_set`), Theorem 4.1 (`theorem_indexed_cantor_set_exponential_decay`), and Theorem 4.2 (`theorem_indexed_cantor_set_counterexample`) all hold.

---

### 2. Section 3.1, Theorem 3.3 (b): Uniform Lower Bound at $n = 0$ for Arbitrarily Small $R(0)$

- **Location**: `Daubechies_time_frequency_localization_operator_on_Cantor_type_sets_part_II.tex:295-306` (`arXiv:2104.10976v1`), Theorem 3.3 (b).
- **Discrepancy**: Theorem 3.3 states that when $R(n) \to \infty$ with $\pi R^2(n) \le M^n$ for all $n = 0, 1, 2, \dots$, there exist positive constants $B_L \le B_U$ depending only on $M$ and $|\mathcal{A}|$ such that the canonical lower bound
  $$\|P_{\mathcal{C}_n(R(n), M, \overline{\mathcal{A}})}\|_{\mathrm{op}} \ge B_L \left(\frac{|\mathcal{A}|}{M}\right)^n \left(\pi R^2(n)\right)^{1 - \frac{\ln |\mathcal{A}|}{\ln M}}$$
  holds. At $n = 0$ with $2 \le |\mathcal{A}| \le M$, the left-hand side is $1 - e^{-\pi R^2(0)} \le \pi R^2(0)$, whereas the right-hand side is $B_L (\pi R^2(0))^{1 - d}$ with $d = \frac{\ln |\mathcal{A}|}{\ln M} > 0$. Since $R(0) > 0$ can be chosen arbitrarily small while still satisfying $\pi R^2(0) \le 1 = M^0$ and $R(n) \to \infty$, no constant $B_L > 0$ independent of the sequence $R$ can satisfy the inequality at $n = 0$.
- **Formal Counterexample**:
  - `Papers.arxiv_2104_10976.errata_theorem_radius_condition_lower_n_zero` (`Papers/arxiv_2104_10976/ExponentialDecay.lean`): for every $M > 1$, $2 \le |\mathcal{A}| \le M$, and every $B_L > 0$, constructs a positive sequence $R(n) \to \infty$ with $\pi R^2(n) \le M^n$ for all $n$ that violates the lower bound at $n = 0$.
- **Sharp Repair**: The upper bound (a) holds for all $n \ge 0$ (`theorem_radius_condition_upper`). The lower bound (b) with constant $B_L(M, |\mathcal{A}|) > 0$ holds for every $n$ satisfying $1 \le \pi R^2(n) \le M^n$ (`theorem_radius_condition_lower_of_one_le`), and hence eventually for all sufficiently large $n$ (`∀ᶠ n in Filter.atTop`) whenever $R(n) \to \infty$ (`theorem_radius_condition_ab_eventually`, `theorem_radius_condition`), matching the eventual threshold $N_1$ used by the author in Proposition 3.3 (`:759-762`).

---

### 3. Section 3.4, Lemma 3.7: Equality Characterization at $n = 0$ (and $R = 0$)

- **Location**: `Daubechies_time_frequency_localization_operator_on_Cantor_type_sets_part_II.tex:470-480` (`arXiv:2104.10976v1`), Lemma 3.7 (`lemma_first_eigenvalue_formula`).
- **Discrepancy**: Lemma 3.7 states that
  $$\lambda_0(\mathcal{C}_n(R, M, \mathcal{A})) \le \left(1 - e^{-M^{-n}\pi R^2}\right) \prod_{j=1}^n \frac{1 - e^{-|\mathcal{A}| M^{-j}\pi R^2}}{1 - e^{-M^{-j}\pi R^2}}$$
  "with equality precisely when $\mathcal{A} = \overline{\mathcal{A}} = \{0, 1, \dots, |\mathcal{A}|-1\}$." When $n = 0$, the product over $j \in \{1, \dots, 0\}$ is empty ($= 1$), so both sides equal $1 - e^{-\pi R^2}$ for *every* alphabet $\mathcal{A}$, including non-canonical alphabets such as the mid-third alphabet $\mathcal{A} = \{0, 2\} \subset \{0, 1, 2\}$. (Likewise, at $R = 0$ the prefactor $1 - e^{-M^{-n}\pi R^2}$ vanishes.)
- **Formal Counterexample**:
  - `Papers.arxiv_2104_10976.errata_lemma_first_eigenvalue_eq_n_zero` (`Papers/arxiv_2104_10976/CantorOperators.lean`): exhibits $n = 0$, $R = 1$, $M = 3$, and the non-canonical alphabet $\mathcal{A} = \{0, 2\} \neq \overline{\mathcal{A}} = \{0, 1\}$ for which equality holds in Lemma 3.7.
- **Sharp Repair**: For every $n \ge 1$ and $R \neq 0$, equality in Lemma 3.7 holds if and only if $\mathcal{A} = \overline{\mathcal{A}}$ (`Papers.arxiv_2104_10976.lemma_first_eigenvalue_eq_iff`).

---

### 4. Section 4.2, Example 4.1: Intermediate Display Typo in the Fixed-Radius Lower Bound

- **Location**: Section 4.2, Example 4.1 (`arXiv:2104.10976v1`), fixed-radius positive-measure indexed Cantor set.
- **Discrepancy**: In the lower-bound chain for $\|P_{\mathcal{C}_n(R, \{M_j\}_j, \{\mathcal{A}_j\}_j)}\|_{\mathrm{op}}$, the display writes
  $$\|P_{\mathcal{C}_n(R, \{M_j\}_j, \{\mathcal{A}_j\}_j)}\|_{\mathrm{op}} \ge \int_{\mathcal{C}_n(\pi R^2, \dots)} e^{-r}\,\mathrm{d}r \ge e^{-\pi R^2} |\mathcal{C}_n(\pi R^2, \dots)| \ge e^{-\pi R^2} R \cdot \rho,$$
  carrying over $R \cdot \rho$ from the unit-radius measure bound $|\mathcal{C}_n(R, \dots)| \ge R \cdot \rho$ instead of substituting the interval length $\pi R^2$ to obtain $|\mathcal{C}_n(\pi R^2, \dots)| \ge (\pi R^2) \cdot \rho$. (When $R > 0$ is small, $\pi R^2 < R$.)
- **Repair**: `Papers.arxiv_2104_10976.example_positive_measure_fixed_radius` (`Papers/arxiv_2104_10976/IndexedCantor.lean`) formalizes the corrected lower bound $e^{-\pi R^2} (\pi R^2 \cdot \rho) \le \|P_{\mathcal{C}_n(R, \{M_j\}_j, \{\mathcal{A}_j\}_j)}\|_{\mathrm{op}}$ for all $n \in \mathbb{N}$, yielding the paper's stated conclusion $\liminf_{n \to \infty} \|P_{\mathcal{C}_n(R, \{M_j\}_j, \{\mathcal{A}_j\}_j)}\|_{\mathrm{op}} > 0$ for every $R > 0$ (and analogously for increasing radii in `example_positive_measure_increasing_radius`).
