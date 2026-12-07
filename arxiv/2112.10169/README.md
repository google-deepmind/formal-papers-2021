# On the Weighted Bojanov–Chebyshev Problem and the Sum of Translates Method of Fenton

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Umbrella module**: `Papers.arxiv_2112_10169` (`Papers/arxiv_2112_10169.lean`)
- **Namespace**: `Papers.arxiv_2112_10169`

## Formalization Notes

**Paper**: Bálint Farkas, Béla Nagy, and Szilárd Gy. Révész, *On the weighted Bojanov–Chebyshev Problem and the sum of translates method of Fenton*, `arXiv:2112.10169v3` (*Sbornik: Mathematics* **214** (2023), no. 8, DOI `10.4213/sm9714e`).

**Compiled source**: `vegtelen-revision-arxiv.tex` (lines 1–1885).

During formalization of `arXiv:2112.10169v3`, five localized statement discrepancies were identified. None affects the main equioscillation, homeomorphism, intertwining, or weighted Bojanov–Chebyshev conclusions of the paper, and each is accompanied below by a compiling Lean counterexample satisfying all standing assumptions of the relevant section together with the sharp amended statement.

---

### 1. Characterization of $S = Y$ in Dimension $n = 1$

- **Source location**: `arXiv:2112.10169v3`, Section 2, lines 451–452 (following equation (2.8)).
- **Source statement**: *"In case the kernel $K$ is singular, it follows from (2.8) that the regularity set is an open subset of $S$, and we have $S = Y$ if and only if $X$ has empty interior."*
- **Mathematical note**: For $n \ge 2$, every open subinterval $(c, d) \subseteq (0, 1)$ arises as $\mathrm{rint}\, I_1(\mathbf{y}) = (y_1, y_2)$ for a node tuple $\mathbf{y} \in S_n$, so $Y = S_n \iff \mathrm{int}(X_J) = \emptyset$ holds as stated. For $n = 1$, however, the two relative-interior subintervals induced by $y_1 \in (0, 1)$ are $[0, y_1)$ and $(y_1, 1]$, both of which contain an endpoint of $[0, 1]$. Taking $n = 1$, $K(t) = \log |t|$, $r = (1)$, and the upper semicontinuous $1$-field $J : [0, 1] \to \mathbb{R} \cup \{-\infty\}$ equal to $-\infty$ on $(1/3, 2/3)$ and $0$ on $[0, 1/3] \cup [2/3, 1]$ satisfies all standing hypotheses of Section 2 while having $\mathrm{int}(X_J) = (1/3, 2/3) \ne \emptyset$ and $Y = S_1$.
- **Lean counterexample**: `Papers.arxiv_2112_10169.regularitySet_one_eq_openSimplex_counterexample` (`Papers/arxiv_2112_10169/SumOfTranslates.lean`).
- **Amended statements**: `Papers.arxiv_2112_10169.regularitySet_eq_openSimplex_iff` (proving $Y = S_n \iff \mathrm{int}(X_J) = \emptyset$ for all $n \ge 2$) and `Papers.arxiv_2112_10169.regularitySet_one_eq_openSimplex_iff` (proving $Y = S_1 \iff \forall y \in (0, 1),\; [0, y) \not\subseteq X_J \land (y, 1] \not\subseteq X_J$ for $n = 1$).

---

### 2. Pointwise Strictness at Stationary Interior Nodes in Lemma 4.1

- **Source location**: `arXiv:2112.10169v3`, Section 4, Lemma 4.1, line 820.
- **Source statement**: *"Moreover, if $K$ is strictly concave (and hence by condition `(M)` also strictly monotone), then the inequalities in `(4.1)` and `(4.2)` are strict for all points in the respective intervals where $J(t) \ne -\infty$."*
- **Mathematical note**: When $K$ is singular ($K(0) = -\infty$) and $n \ge 2$, Case 1 of the inductive proof (lines 847–875) keeps an interior coordinate $w_k' = w_k$ fixed whenever two adjacent indices $k, k + 1$ belong to the same partition set $\mathcal{I}$ or $\mathcal{J}$, absorbing $r_k K(\cdot - w_k)$ into an auxiliary field $\widetilde{J}$. At $t = w_k \in I_k(\mathbf{w}') \cap I_{k+1}(\mathbf{w}')$, one can have $J(w_k) \ne -\infty$ while $K(0) = -\infty$ forces $F(\mathbf{w}', w_k) = -\infty = F(\mathbf{w}, w_k)$. Specifically, for $n = 2$, $K = \log |\cdot|$, $J \equiv 0$, $\mathbf{r} = (1, 1)$, $\mathbf{w} = (1/3, 2/3) \in Y$, $\mathcal{I} = \{0, 1\}$, and $\mathcal{J} = \{2\}$, the inclusions $I_0(\mathbf{w}') \subseteq I_0(\mathbf{w})$ and $I_1(\mathbf{w}') \subseteq I_1(\mathbf{w})$ force $w_1' = 1/3$ for every $\mathbf{w}' \in S_2$, giving $F(\mathbf{w}', 1/3) = -\infty = F(\mathbf{w}, 1/3)$ despite $1/3 \in I_0(\mathbf{w}')$ and $J(1/3) = 0 \ne -\infty$.
- **Lean counterexample**: `Papers.arxiv_2112_10169.gen_max_perturbation_stationary_node_counterexample` (`Papers/arxiv_2112_10169/GeneralPerturbation.lean`).
- **Amended statements**: `Papers.arxiv_2112_10169.gen_max_perturbation_strict` and `Papers.arxiv_2112_10169.gen_max_perturbation_regularitySet` (`Papers/arxiv_2112_10169/GeneralPerturbation.lean`), proving pointwise strictness wherever $F(\mathbf{w}, t) \ne -\infty$ (and at all points with $J(t) \ne -\infty$ whenever $K(0) \ne -\infty$), together with the unchanged strict interval-maximum inequalities `(4.3)` for all non-singular intervals $I_k(\mathbf{w})$.

---

### 3. Numerical Minimax and Maximin Value in Example 5.1

- **Source location**: `arXiv:2112.10169v3`, Section 5, Example 5.1 (*Necessity of singularity*), lines 1104 and 1142.
- **Source statement**: For $n = 2$, $J(t) = 8\sqrt{1 - t}$, $K(t) = \sqrt{|t| + 4}$, and unit weights $\mathbf{r} = (1, 1)$, lines 1104 and 1142 state $M(S) = m(S) = M(\overline{S}) = m(\overline{S}) = -4$.
- **Mathematical note**: Evaluating the interval-maxima formulas derived in lines 1117–1125 at the unique extremal and equioscillating boundary configuration $\mathbf{y} = (0, 0) \in \partial S_2$ gives $m_0(0, 0) = m_1(0, 0) = m_2(0, 0) = 8 + \sqrt{4} + \sqrt{4} = 12$ rather than $-4$. All qualitative assertions of Example 5.1 (unique minimax, maximin, and equioscillation attainment on $\overline{S}_2$ at $(0, 0) \in \partial S_2 \setminus S_2$) hold as stated.
- **Lean counterexamples**: `Papers.arxiv_2112_10169.minimaxVal_nonSingularSqrtKernel_openSimplex_ne_neg_four` and `Papers.arxiv_2112_10169.maximinVal_nonSingularSqrtKernel_openSimplex_ne_neg_four` (`Papers/arxiv_2112_10169/ConditionExamples.lean`).
- **Amended statements**: `Papers.arxiv_2112_10169.minimaxVal_nonSingularSqrtKernel_openSimplex`, `Papers.arxiv_2112_10169.maximinVal_nonSingularSqrtKernel_openSimplex`, `Papers.arxiv_2112_10169.maxIntervalMax_nonSingularSqrtKernel_eq_twelve_iff`, and `Papers.arxiv_2112_10169.minIntervalMax_nonSingularSqrtKernel_eq_twelve_iff` (`Papers/arxiv_2112_10169/ConditionExamples.lean`).

---

### 4. Right-Hand Bound in the Section 6.1 Sandwich Formula

- **Source location**: `arXiv:2112.10169v3`, Section 6.1, line 1428.
- **Source statement**: Immediately after showing on line 1425 that for any $\mathbf{x} \ne \mathbf{x}^*$ there exist indices $i, k$ with $M_i(\mathbf{x}) < C_{\mathbf{r}}^w[a, b]$ and $M_k(\mathbf{x}) > C_{\mathbf{r}}^w[a, b]$, line 1428 summarizes this two-sided bound as $\min_{i=0,\ldots,n} M_i(\mathbf{x}) < C_{\mathbf{r}}^w[a, b] < \min_{k=0,\ldots,n} M_k(\mathbf{x})$.
- **Mathematical note**: The second $\min$ on line 1428 is a typographical slip for $\max$: because $\min_{i=0,\ldots,n} M_i(\mathbf{x}) = \min_{k=0,\ldots,n} M_k(\mathbf{x})$, the strict lower bound $\min_i M_i(\mathbf{x}) < C_{\mathbf{r}}^w[a, b]$ precludes $C_{\mathbf{r}}^w[a, b] < \min_k M_k(\mathbf{x})$.
- **Lean counterexample**: `Papers.arxiv_2112_10169.gap_sandwich_display_min_counterexample` (`Papers/arxiv_2112_10169/BojanovApplications.lean`).
- **Formalized statement**: `Papers.arxiv_2112_10169.gap_weighted_intertwining` (`Papers/arxiv_2112_10169/BojanovApplications.lean`), proving $\min_{i=0,\ldots,n} M_i(\mathbf{x}) < C_{\mathbf{r}}^w[a, b] < \max_{k=0,\ldots,n} M_k(\mathbf{x})$ for every $\mathbf{x} \in \overline{S}_n[a, b]$ with $\mathbf{x} \ne \mathbf{x}^*$.

---

### 5. Empty Tuple Index Set When $k - 1 > n$ in Theorem 6.2

- **Source location**: `arXiv:2112.10169v3`, Section 6.2, Theorem 6.2, line 1452.
- **Source statement**: For arbitrary $k, n \in \mathbb{N}$, Theorem 6.2 states $C_{\mathbf{r}}^w(E) \le R_{\mathbf{r}}^w(E) \le C(k, \mathbf{r})\, C_{\mathbf{r}}^w(E)$ with $C(k, \mathbf{r}) := 2^{\max\{r_{i_1} + \ldots + r_{i_{k-1}} : 1 \le i_1 < \ldots < i_{k-1} \le n\}}$.
- **Mathematical note**: When $k - 1 > n$, there is no strictly increasing $(k - 1)$-tuple in $\{1, \ldots, n\}$, whereas in the proof (lines 1473–1490) each of the $k - 1$ open gaps $(b_\ell, a_{\ell+1})$ contains at most one extremal root $w_i \notin E$, so $\{i : w_i \notin E\}$ is a subset of $\{1, \ldots, n\}$ of cardinality at most $k - 1$. On $k = 3$, $n = 1$, $\mathbf{r} = (1)$, $E = [0, 1] \cup [2, 3] \cup [9, 10]$, and $w \equiv 1$, one has $C_{\mathbf{r}}^w(E) = 5$ (attained at $z_1 = 5$) and $R_{\mathbf{r}}^w(E) = 7$ (attained at $x_1 = 3$), so $R_{\mathbf{r}}^w(E) > 1 \cdot C_{\mathbf{r}}^w(E)$ (counterexample to both empty-maximum conventions $2^{-\infty} = 0$ and $2^0 = 1$), while maximizing over subsets of cardinality at most $k - 1$ yields $C(3, \mathbf{r}) = 2^1 = 2$ and $7 \le 2 \cdot 5 = 10$.
- **Lean counterexample**: `Papers.arxiv_2112_10169.twotype_chebyshev_empty_index_counterexample` (`Papers/arxiv_2112_10169/UnionOfIntervals.lean`).
- **Amended statements**: `Papers.arxiv_2112_10169.unionIntervalConst`, `Papers.arxiv_2112_10169.unionIntervalConst_eq_card_eq_of_le` (showing agreement with exact cardinality $|s| = k - 1$ whenever $k - 1 \le n$), `Papers.arxiv_2112_10169.chebyshev_union_of_intervals`, and `Papers.arxiv_2112_10169.chebyshev_union_of_intervals_monic` (`Papers/arxiv_2112_10169/UnionOfIntervals.lean`).

## Source & Attribution

- **Title**: *On the weighted Bojanov–Chebyshev Problem and the sum of translates method of Fenton*
- **Author(s)**: Bálint Farkas, Béla Nagy, Szilárd Gy. Révész
- **Copyright**: Copyright © 2024 Bálint Farkas, Béla Nagy, Szilárd Gy. Révész (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10169 (`arXiv:2112.10169v3`); DOI: https://doi.org/10.4213/sm9714e; *Sbornik: Mathematics* **214** (2023), no. 8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory contains a `sorry`-free Lean 4 formalization of all sections (Sections 1–6) of `arXiv:2112.10169v3`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

The paper develops a general minimax, maximin, equioscillation, homeomorphism, and interval-maximum intertwining theory for weighted sum-of-translates functions
$$F(\mathbf{x}, t) = J(t) + \sum_{j=1}^n r_j K(t - x_j)$$
on $[0, 1]$ with extended-real values in $\mathbb{R} \cup \{-\infty\}$ (`WithBot ℝ`), where $K$ is a concave kernel function on $(-1, 0) \cup (0, 1)$ extended continuously by limits to $[-1, 1]$ and $J$ is an external $n$-field function. Applying this framework to $K(t) = \log |t|$ and $J(t) = \log w(t)$ yields weighted and classical signed Bojanov–Chebyshev extremal theorems for generalized algebraic polynomials (GAPs) $\prod_{j=1}^n |t - x_j|^{r_j}$ on compact intervals $[a, b]$, interval-maximum intertwining across admissible node systems, and sharp two-sided bounds comparing restricted and unrestricted Bojanov–Chebyshev constants on finite unions of compact intervals.

## Section-to-Module Mapping

| Paper section | Module(s) | Main Lean declarations |
|:--- |:--- |:--- |
| Section 1: Introduction, Theorems 1.1 & 1.2 | `BojanovApplications.lean` | `bojanovPoly`, `supNormIcc`, `bojanov_polynomial` (Theorem 1.1), `bojanov_general` (Theorem 1.2) |
| Section 2: Extended reals, kernels, simplices, fields, Proposition 2.1, Remark 2.1 | `ExtendedReal.lean`, `KernelFunction.lean`, `SimplexPartition.lean`, `SumOfTranslates.lean`, `FieldEnvelope.lean` | `realVal`, `posMulWithBot`, `IsKernelFunction`, `IsStrictlyConcaveKernel`, `IsMonotoneKernel`, `IsStrictlyMonotoneKernel`, `IsSingularKernel`, `extendKernel`, `openSimplex`, `closedSimplex`, `nodeInterval`, `weightedPointCount`, `IsFieldFunction`, `pureSumOfTranslates`, `sumOfTranslates`, `intervalMax`, `regularitySet`, `IsEquioscillationPoint`, `diffMap`, `continuousOn_intervalMax`, `minimaxVal_openSimplex_eq_closedSimplex`, `maximinVal_openSimplex_eq_closedSimplex`, `uscEnvelope`, `regularitySet_eq_openSimplex_iff`, `regularitySet_one_eq_openSimplex_iff` |
| Section 2 (Theorem 2.1): Difference homeomorphism theorem | `DifferenceHomeomorphism.lean` | `diffMapHomeomorph`, `locallyLipschitz_diffMapHomeomorph`, `locallyLipschitz_diffMapHomeomorph_symm`, `isProperMap_diffMapRestrict`, `isLocalHomeomorph_diffMapRestrict`, `existsUnique_mem_regularitySet_diffMap_eq`, `isSimplyConnected_regularitySet` |
| Section 3: Perturbation lemmas, Lemmas 3.1 & 3.2, Theorems 3.1 & 3.2, Corollaries 3.1 & 3.2 | `ExtendedReal.lean`, `KernelFunction.lean`, `Equioscillation.lean`, `Intertwining.lean` | `widening_ge_one_le`, `widening_ge_one_lt`, `widening_le_one_le`, `widening_le_one_lt`, `widening_eq_one_le`, `widening_eq_one_lt`, `widening_inside_le`, `widening_inside_lt`, `sSup_lt_sSup_of_lt_on_compact`, `minimax_equioscillation`, `maximin_equioscillation`, `existsUnique_equioscillation_minimax_maximin`, `minimax_eq_maximin_strict`, `sandwich_property_strict`, `exists_equioscillation_minimax_maximin_monotone`, `minimax_eq_maximin_monotone`, `sandwich_property_monotone`, `existsUnique_equioscillation_of_strictlyMonotone` |
| Section 4: Intertwining, Lemma 4.1, Theorem 4.1, Corollaries 4.1–4.3 | `GeneralPerturbation.lean`, `Intertwining.lean` | `exists_pureSumOfTranslates_perturbation`, `gen_max_perturbation_weak`, `gen_max_perturbation_strict`, `gen_max_perturbation_regularitySet`, `eq_of_intervalMax_le`, `intertwining_intervalMax`, `chebyshev_intertwining`, `not_forall_intervalMax_lt_monotone`, `exists_intervalMax_eq_of_maximin_minimax` |
| Section 5: Examples 5.1–5.4 | `ConditionExamples.lean`, `MonotonicityExample.lean` | `nonSingularSqrtKernel`, `minimaxVal_nonSingularSqrtKernel_openSimplex`, `quadPerturbTruncLogKernel`, `maxIntervalMax_quadPerturbTruncLogKernel_eq_minimaxVal_iff`, `stepRightField`, `exists_nonEquioscillating_maximin_truncLogKernel_stepRightField`, `exists_majorization_truncLogKernel_stepRightField`, `tentLogKernel`, `tentEquiDelta`, `exists_equioscillation_continuum_tentLogKernel`, `maxIntervalMax_tentLogKernel_eq_of_isEquioscillationPoint`, `maxIntervalMax_tentLogKernel_eq_minimaxVal_iff`, `exists_distinct_maximin_tentLogKernel`, `exists_strict_majorization_tentLogKernel` |
| Section 6: Applications (Sections 6.1–6.2), Theorems 6.1 & 6.2 | `IntervalPoly.lean`, `BojanovApplications.lean`, `UnionOfIntervals.lean` | `genAlgPoly`, `complexGenAlgPoly`, `weightedSupNorm`, `restrictedBojanovConst`, `unrestrictedBojanovConst`, `weightedPosCount`, `IsLogConcaveWeightOn`, `bojanov_more_general`, `gap_weighted_intertwining`, `unionIntervalSet`, `unionIntervalConst`, `unionIntervalConst_eq_card_eq_of_le`, `chebyshev_union_of_intervals`, `unordered_restricted_le_unionIntervalConst_mul`, `chebyshev_union_of_intervals_monic` |

## Modeling Conventions

- **Extended real values (`WithBot ℝ`)**: The paper's lower-extended real line $\underline{\mathbb{R}} = \mathbb{R} \cup \{-\infty\}$ is modeled directly on Mathlib's `WithBot ℝ` equipped with the order topology and a verified `ContinuousAdd (WithBot ℝ)` instance (`ExtendedReal.lean`), avoiding ad-hoc sentinel values while matching $-\infty + c = -\infty$.
- **Ordered root convention for GAPs**: Following Section 6.1 (lines 1350 and 1366–1370) and the proof of Theorem 6.2 (lines 1466–1476), `restrictedBojanovConst` orders real roots $x_0 \le \dots \le x_{n-1}$ in alignment with the exponent tuple $\mathbf{r} = (r_0, \dots, r_{n-1})$ and `unrestrictedBojanovConst` ($\mathrm{Re}(z_0) \le \dots \le \mathrm{Re}(z_{n-1})$), ensuring $C_{\mathbf{r}}^w(E) \le R_{\mathbf{r}}^w(E)$ for all $E$; the upper bound against $C(k, \mathbf{r})\, C_{\mathbf{r}}^w(E)$ for unordered root tuples $\mathbf{x} \in E^n$ is also exported as `unordered_restricted_le_unionIntervalConst_mul`.
- **Statement discrepancies**: Five localized statement discrepancies in `arXiv:2112.10169v3` (the $n = 1$ case of $S = Y \iff \mathrm{int}(X) = \emptyset$ in Section 2, stationary interior nodes in Lemma 4.1, the numerical constant $12$ vs. $-4$ in Example 5.1, a $\min$/$\max$ display slip on line 1428, and the empty $(k - 1)$-tuple index set when $k - 1 > n$ in Theorem 6.2) are documented with compiling counterexamples and sharp amended statements in `## Formalization Notes`.
