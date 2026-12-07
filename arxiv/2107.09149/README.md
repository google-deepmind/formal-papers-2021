# On the Generating Function for Intervals in Young's Lattice (`arXiv:2107.09149v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"On the Generating Function for Intervals in Young's Lattice"* by Faqruddin Ali Azam and Edward Richmond (`arXiv:2107.09149v1`, `main_v3.tex`). All definitions, intermediate lemmas, propositions, main theorems, worked examples, and homological applications are formalized inside `namespace Papers.arxiv_2107_09149` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional hypotheses.

## Formalization Notes

The notes below record minor statement discrepancies observed in the compiled LaTeX source `main_v3.tex` (`arXiv:2107.09149v1`), together with the adjusted formulations proved in `namespace Papers.arxiv_2107_09149` and the accompanying Lean counterexample or non-equality witnesses. None of these items affect the main theorems of the paper (Theorem 2.1 and Theorem 2.3).

---

### 1. Jump Condition in the Schubert Cell Display (`main_v3.tex`, Section 2.1, line 322)

- **Compiled source statement (`arXiv:2107.09149v1`)**: For a partition $\lambda$ contained in the $k \times (n - k)$ rectangle, line 322 writes
  $$X^\circ_\lambda := \{V \in \mathrm{Gr}(k, n) \mid \dim(V \cap E_{i + \lambda_{k + 1 - i}}) = i,\ \text{for } 1 \le i \le k\}$$
  and states that the sets $X^\circ_\lambda$ form the cells of a CW decomposition of $\mathrm{Gr}(k, \mathbb{C}^n)$.
- **Mathematical note**: Prescribing $\dim(V \cap E_{p_i}) = i$ only at the pivot indices $p_i = i + \lambda_{k + 1 - i}$ omits the jump requirement $\dim(V \cap E_{p_i - 1}) = i - 1$ (equivalently, full determination of the dimension profile $j \mapsto \dim(V \cap E_j)$ for all $0 \le j \le n$; cf. Fulton, *Young Tableaux*, §9.4). Without the jump condition at $E_{p_i - 1}$, the sets overlap for distinct partitions: in $\mathrm{Gr}(1, \mathbb{C}^3)$, the line $V = \mathbb{C} e_1$ satisfies $\dim(V \cap E_1) = 1$ ($\lambda = \emptyset$), $\dim(V \cap E_2) = 1$ ($\lambda = (1)$), and $\dim(V \cap E_3) = 1$ ($\lambda = (2)$).
- **Formalization resolution & Lean witness**: `GrassmannianCW.lean` defines `literalPaperSchubertSet` for the literal display, proves non-disjointness in `erratum_literalPaperSchubertSet_not_disjoint`, and defines `schubertCell` via the full pivot-jump condition ($\dim(V \cap E_{p_i + 1}) = i + 1$ and $\dim(V \cap E_{p_i}) = i$ in 0-based indexing), on which the CW structure `grassmannianCWComplex` and all results of Section 2.1 hold.

---

### 2. Typographical Subscript in Example 3.3 (`main_v3.tex`, Section 3, line 386)

- **Compiled source statement (`arXiv:2107.09149v1`)**: For $\mu = (3, 2, 2, 1)$, $\lambda = (5, 5, 4, 2, 2)$, and $r = 3$, line 386 writes
  $$P_{(3, 2, 2, 1), (5, 5, 4, 2, 2)}(y) = P_{(3, 2, 2, 1), (5, 5, 3, 2, 2)}(y) + P_{(3, 3, 3, 1), (5, 5, 4, 2, 2)}(y).$$
- **Mathematical note**: Since $\lambda_3 = 4$, Lemma 3.2 gives $\overleftarrow{\lambda} = (5, 5, 3, 2, 2)$ and $\overrightarrow{\mu}_i = \max(\mu_i, \lambda_3) = 4$ for $1 \le i \le 3$ with $\overrightarrow{\mu}_4 = \mu_4 = 1$, hence $\overrightarrow{\mu} = (4, 4, 4, 1)$ (matching the shaded cells in rows $1$–$3$ of the third diagram on lines 407–409, though row $4$ on line 410 draws $3$ cells rather than $\lambda_4 = 2$). Writing $(3, 3, 3, 1)$ in place of $(4, 4, 4, 1)$ double-counts every partition in $[(3, 3, 3, 1), (5, 5, 3, 2, 2)]$, including $(3, 3, 3, 1)$ in degree $10$.
- **Formalization resolution & Lean witness**: `Subpartitions.lean` proves the exact identity with $\overrightarrow{\mu} = (4, 4, 4, 1)$ in `skewIntervalPoly_example_sum` and records the inequality against the $(3, 3, 3, 1)$ subscript in `skewIntervalPoly_example_sum_typo_ne`.

---

### 3. First-Summand Specialization in Equation (4.2) at $k = 1, m \ge 1$ (`main_v3.tex`, Section 4, line 638)

- **Compiled source statement (`arXiv:2107.09149v1`)**: Under $X_m := (x^{m+1}, x, \dots, x, 1)$, Equation (4.2) writes
  $$Q_k(X_m) = \frac{x \cdot Q_{k-1}(X_m)}{1 - x^{k+m}} + \sum_{0 \le i < r \le k} \frac{x^{k+m} \cdot Q_{k-r}(X_{r+m}) \cdot Q_i(X_m)}{(1 - x^{k+m})(1 - x^{r+m})}.$$
- **Mathematical note**: In Theorem 2.1, the numerator of the first summand is $x_k \cdot Q_{k-1}$. Under $X_m = (x^{m+1}, x, \dots, x, 1)$, the $k$-th variable $x_k$ maps to $x$ whenever $k \ge 2$ (or $k = 1$ and $m = 0$), whereas for $k = 1$ and $m \ge 1$ the variable $x_1$ maps to $x^{m+1}$. For instance, at $k = 1, m = 1$, $Q_1(X_1)(x) = \frac{2x^2 - x^4}{(1 - x^2)^2}$ evaluates to $7/9$ at $x = 1/2$, while writing $x \cdot Q_0(X_1)$ in the first summand gives $\frac{x + x^2 - x^3}{(1 - x^2)^2}$, which evaluates to $10/9$ at $x = 1/2$.
- **Formalization resolution & Lean witness**: `Poles.lean` proves the general formula with `(if k = 1 then X ^ (m + 1) else X)` for all $k \ge 1, m \ge 0$ (`singleVarRatFunc_recursion_general`), its specialization with `X` whenever `2 ≤ k ∨ (k = 1 ∧ m = 0)` (`singleVarRatFunc_recursion`, `singleVarRatFunc_recursion_of_two_le`), and the $k = 1, m = 1$ witness `erratum_singleVarRatFunc_recursion_one_one_ne`. Notice that at $x = 1$ both $x$ and $x^{m+1}$ evaluate to $1$, so Propositions 4.3 and 4.4 are unaffected.

---

### 4. Auxiliary Closed Form for $Q_2(X_m)$ in the Proof of Proposition 4.3 (`main_v3.tex`, Section 4, line 657)

- **Compiled source statement (`arXiv:2107.09149v1`)**: In the base case $k = 2$ of the proof of Proposition 4.3(2), line 657 displays
  $$Q_2(X_m) = \frac{3x^{m+2} - 2x^{2m+3} - 2x^{2m+4} + x^{3m+6}}{(1 - x)^2 (1 - x^{m+2})^3}.$$
- **Mathematical note**: Substituting $X_m = (x^{m+1}, x, 1)$ into the closed form of $Q_2(x_1, x_2, y)$ (or applying Equation (4.2) at $k = 2$) yields $(1 - x^{m+1})^2$ rather than $(1 - x)^2$ in the denominator, and numerator $3x^{m+2} - x^{2m+3} - 3x^{2m+4} + x^{3m+6}$:
  $$Q_2(X_m) = \frac{3x^{m+2} - x^{2m+3} - 3x^{2m+4} + x^{3m+6}}{(1 - x^{m+1})^2 (1 - x^{m+2})^3}.$$
  Because $\gcd(m + 1, m + 2) = 1$, no complex root $z \neq 1$ can simultaneously satisfy $z^{m+1} = 1$ and $z^{m+2} = 1$, so the pole order of $Q_2(X_m)$ at any $z \neq 1$ is still at most $\max(2, 3) = 3 < 4$, preserving Proposition 4.3(2) in full.
- **Formalization resolution & Lean witness**: `Poles.lean` proves the exact closed form in `singleVarRatFunc_two` and establishes that it differs from the line-657 fraction for every $m \ge 0$ in `erratum_singleVarRatFunc_two_display_ne`; `Singularities.lean` proves Proposition 4.3(2) from `singleVarRatFunc_two`.

---

### 5. Hypothesis $k \ge 2 \lor m = 0$ on the Shifted Coefficient Asymptotic (`main_v3.tex`, Section 4, line 664)

- **Compiled source statement (`arXiv:2107.09149v1`)**: Immediately after Proposition 4.3, line 664 writes
  $$C_{k, n}^m \sim \frac{B(k, m) \cdot n^{2k - 1}}{(2k - 1)!}$$
  without repeating Proposition 4.3(2)'s condition $k \ge 2$ (or $m = 0$).
- **Mathematical note**: When $k = 1$ and $m \ge 1$, Proposition 4.3(1)'s proof notes on line 653 that $Q_1(X_m)(x) = \frac{2x^{m+1} - x^{2m+2}}{(1 - x^{m+1})^2}$ has poles of equal order $2$ at *all* $(m + 1)$-st roots of unity, so $x = 1$ is not a unique dominant pole on the unit circle. In particular, for $k = 1$ and $m = 1$, every partition $\lambda \in \Lambda(1)$ has $|\lambda| + \lambda_1 = 2\lambda_1$ even, so $C_{1, 2n + 1}^1 = 0$ for all $n \ge 0$, whereas $\frac{B(1, 1) \cdot (2n + 1)}{1!} = \frac{2n + 1}{4} > 0$. Downstream (line 697), the paper only invokes this asymptotic at $m = 0$ ($C_{k, n} = C_{k, n}^0$), where $Q_1(X_0)(x) = \frac{2x - x^2}{(1 - x)^2}$ has its sole pole at $x = 1$ and the asymptotic holds for every $k \ge 1$.
- **Formalization resolution & Lean witness**: `Asymptotics.lean` proves `isEquivalent_shiftedSumIntervals` under `2 ≤ k ∨ (k = 1 ∧ m = 0)`, proves `isEquivalent_sumIntervals` for all `1 ≤ k`, and records the $k = 1, m = 1$ parity refutation in `shiftedSumIntervals_one_one_odd` and `erratum_not_isEquivalent_shiftedSumIntervals_one_one`.

---

### 6. Upper-Endpoint Clipping in Lemma 4.5 (`main_v3.tex`, Section 4, lines 719–734)

- **Compiled source statement (`arXiv:2107.09149v1`)**: Given $\lambda \in \Lambda(k)$, $\mu \le \lambda$, and $r > 0$ with $\mu_r < \mu_{r - 1}$ and $\mu_r < \lambda_r$, Lemma 4.5 defines $\bar\lambda_i := \lambda_i$ for $1 \le i < r$ and $\bar\lambda_i := \mu_r$ for $r \le i \le k$, and states $[\mu, \lambda] = [\bar\mu, \lambda] \sqcup [\mu, \bar\lambda]$.
- **Mathematical note**: Unlike Lemma 3.2 (which clips $\hat\mu_i = \max(\mu_i, \lambda_r)$), the literal formula $\bar\lambda_i = \mu_r$ for $r \le i \le k$ can exceed $\lambda_i$ when $\lambda_k < \mu_r$. For example, when $k = 3$, $r = 2$, $\mu = (3, 2, 1) \in \Lambda(3)$, and $\lambda = (3, 3, 1) \in \Lambda(3)$, we have $\mu \le \lambda$, $\mu_2 = 2 < 3 = \mu_1$, and $\mu_2 = 2 < 3 = \lambda_2$, yet $\bar\lambda = (3, 2, 2) \not\le (3, 3, 1) = \lambda$, so $\bar\lambda \in [\mu, \bar\lambda] \setminus [\mu, \lambda]$. In the paper's sole application of Lemma 4.5 (line 759), the upper endpoint is the rectangular partition $\beta_{k, m}(1) = (m + k)^k$, for which $\mu_r < m + k = \lambda_k$ holds automatically.
- **Formalization resolution & Lean witness**: `IntervalDecomp.lean` proves the unconditional interval partition `icc_eq_union_barLowerDiagram_clippedBarUpperDiagram` using the meet-clipped diagram $\min(\lambda_i, \mu_r)$ (`clippedBarUpperDiagram`), proves the exact characterization `icc_eq_union_barLowerDiagram_barUpperDiagram_iff` (`$\mu_r \le \lambda_k$`) for the unclipped `barUpperDiagram`, and records the $k = 3$ witness in `counterexample_icc_barUpperDiagram_literal`.

## Source & Attribution

- **Title**: *On the Generating Function for Intervals in Young's Lattice*
- **Author(s)**: Faqruddin Ali Azam, Edward Richmond
- **Copyright**: Copyright © 2023 Faqruddin Ali Azam, Edward Richmond (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.09149 (`arXiv:2107.09149v1`); DOI: https://doi.org/10.37236/11407; *The Electronic Journal of Combinatorics*, Volume 30, Issue 2 (2023), Paper #P2.16
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2107.09149v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

Every compiled mathematical result in `main_v3.tex` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on shared upstream mathematical carriers:

- **Partitions & Young's lattice**: `YoungDiagram` with distributive lattice intervals `Finset.Icc` (`TauCeti.Combinatorics.Young.Partitions`, `PaperLib.Combinatorics.Young.BoxGeneratingSeries`, `PaperLib.Combinatorics.Young.RowLens`) and bounded Grassmannian shapes `YoungDiagram.BoxDiagram k (n - k)` (`PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell`).
- **Gaussian $q$-analogues & Catalan objects**: `QAnalogue.polyQBinom` (`PaperLib.RingTheory.HabiroRing.QAnalogue`), `TauCeti.qPochhammer`, `DyckWord`, and `catalan` (`Mathlib.Combinatorics.Enumerative.DyckWord`).
- **Formal power series & rational function fields**: `MvPowerSeries`, `MvPowerSeries.HasSubst` (`TauCeti.RingTheory.MvPowerSeries.Substitution`), `FractionRing (MvPolynomial (Fin (k + 1)) K)` (`Mathlib.RingTheory.Localization.FractionRing`), and `RatFunc K` (`Mathlib.FieldTheory.RatFunc.Degree`, `Mathlib.Algebra.Polynomial.PartialFractions`).
- **Asymptotic analysis**: `Asymptotics.IsEquivalent Filter.atTop` (`Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`).
- **Complex Grassmannians, CW complexes & singular homology**: `TauCeti.finiteGrassmannian ℂ k n`, `Topology.CWComplex` (`Mathlib.Topology.CWComplex.Classical.Finite`, `PaperLib.Topology.CWComplex.SubcomplexLattice`, `PaperLib.Topology.Grassmannian.SchubertRank`), and `AlgebraicTopology.singularHomologyFunctor` over `ModuleCat ℤ`.

Minor statement discrepancies in `main_v3.tex` encountered during formalization (together with their verified formulations and concrete counterexamples) are recorded in `## Formalization Notes`.

## Module Architecture

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2107_09149/Defs.lean` | Rank generating polynomials $P_\lambda(y)$, $P_{\mu,\lambda}(y)$, Gaussian polynomial identity $P_{(n^k)}(y) = \binom{n+k}{k}_y$, $\#[\emptyset,(n^k)] \sim n^k / k!$, and multivariate / infinite-variable generating series $Q_k$, $Q_{k,m}$, $Q$ |
| `Papers/arxiv_2107_09149/Staircase.lean` | Partition counts $c_{k,n}$, $c_n$, shifted interval sums $C_{k,n}^m$, $C_{k,n}$, single-variable specialization $Q_k(X_m)$, averages $A_{k,n}$ and $A_{\le k,n}$, Dyck-word bijection for $I_{k,m}$ and $I_k$, and exact values of $G_1, \dots, G_7$ |
| `Papers/arxiv_2107_09149/Subpartitions.lean` | Skew interval poset recursions: Lemma 3.2 (`skewIntervalPoly_eq_add_leftArrow_rightArrow`), Example 3.3, Lemma 3.4 (`iccSubpartitionOrderIso`, `skewIntervalPoly_eq_mul_takeRows_dropRows`), Example 3.5, and Lemma 3.7 (`intervalPoly_eq_rowDecrement_add_sum`) |
| `Papers/arxiv_2107_09149/SubstParam.lean` | Parameter substitution $Z_r = (y^r p_{r+1}, x_{r+2}, \dots, x_k, y)$, exponent bijection `paramZExpMap`, geometric inverse $(1 - y^r p_r)^{-1}$, and partial-sum embedding $\sum_{i=0}^{r-1} Q_i$ |
| `Papers/arxiv_2107_09149/SeriesRecursion.lean` | Generating-series evaluation of Proposition 3.6 (`genSeriesLast_one`) and the three summands of Lemma 3.7, Proposition 3.8 (`genSeriesLast_thirdSummand`), and the $Q_{k,m}$ shift recursion (`genSeriesLast_succ`) |
| `Papers/arxiv_2107_09149/Rationality.lean` | Summation over $m \ge 1$ yielding the $Q_k$ recursion over commutative rings and fields, Proposition 4.1 (`genDenPoly_mul_genSeries_eq_genNumPoly`), and Theorem 2.1 (`genRatFunc_recursion`) |
| `Papers/arxiv_2107_09149/Recursion.lean` | Explicit closed forms for $Q_1(x_1, y)$ and $Q_2(x_1, x_2, y)$ (Example 2.2), $y = 0$ recursion, and finite/infinite partition generating-series product identities |
| `Papers/arxiv_2107_09149/GrassmannianCW.lean` | Standard coordinate flag in $\mathbb{C}^n$, pivot-jump Schubert cells $X^\circ_\lambda$, unitary characteristic maps, and finite `CWComplex` structure on `TauCeti.finiteGrassmannian ℂ k n` |
| `Papers/arxiv_2107_09149/Schubert.lean` | Schubert varieties $X_\lambda = \overline{X^\circ_\lambda}$, rank-locus characterization, Bruhat order closure equivalence $X^\circ_\mu \subseteq X_\lambda \iff \mu \le \lambda$, CW subcomplex structure, Poincaré polynomials of $\mathrm{Gr}(k,\mathbb{C}^n)$ and $X_\lambda$, and geometric/homological interpretations of $A_{\le k, n}$ |
| `Papers/arxiv_2107_09149/DominantPole.lean` | Univariate rational pole orders, reduced evaluation, punctured-neighborhood limits, Lemma 4.2 (`poleOrderAt_sum_le`, `poleOrderAt_sum_eq_sup'_of_pos`), dominant unit-circle pole coefficient asymptotics via partial fractions, and $c_{k,n} \sim \frac{n^{k-1}}{k!(k-1)!}$ |
| `Papers/arxiv_2107_09149/IntervalDecomp.lean` | Falling factorials, combinatorial staircase sum $\widetilde{B}(k,m)$, Lemma 4.5 (`icc_eq_union_barLowerDiagram_clippedBarUpperDiagram`), decomposition $I_{k,m} = \bigsqcup_{r=1}^k [\alpha_{k,m}(r), \beta_{k,m}(r)]$, worked $I_{5,1}$ example, Lemma 4.6 (`staircaseProdEquivAlphaBeta`), and $\widetilde{B}(k,m)$ recursion |
| `Papers/arxiv_2107_09149/Poles.lean` | Multivariate summands $R_{i,r}$, single-variable specialization $X_m = (X^{m+1}, X, \dots, X, 1)$, cleared-denominator bridge $D_k(X_m) Q_k(X_m) = N_k(X_m)$, single-variable recursion (`singleVarRatFunc_recursion_general`, `singleVarRatFunc_recursion`), and closed forms for $Q_1(X_m)$ and $Q_2(X_m)$ |
| `Papers/arxiv_2107_09149/Singularities.lean` | Proposition 4.3 (`poleOrderAt_singleVarRatFunc_one`, `poleOrderAt_singleVarRatFunc_lt_of_ne_one`, `poleOrderAt_singleVarRatFunc_lt_of_two_le`) and Proposition 4.4 (`poleResidueB`, `tendsto_poleResidueB`, `poleResidueB_recursion`) |
| `Papers/arxiv_2107_09149/Asymptotics.lean` | Asymptotics of $C_{k,n}^m$ and $C_{k,n}$, Proposition 4.7 (`tildeB_eq_poleResidueB`), Equation (4.4) (`isEquivalent_avgIntervalCard_poleResidueB`), Theorem 2.3 (`isEquivalent_avgIntervalCard`), Remark 2.6 (`isEquivalent_avgIntervalCardLe`), and Schubert homology asymptotic corollaries |

## Source-to-Lean Correspondence

| Source item (`main_v3.tex`) | Lean declaration(s) (`Papers.arxiv_2107_09149`) |
|:--- |:--- |
| Sec. 1, $P_\lambda(y)$, $P_{(2,1)}(y)$, Eq. (1.1) (`Eq:Gaussian`), $\#[\emptyset, (n^k)] \sim n^k / k!$ | `intervalPoly`, `intervalPoly_two_one`, `intervalPoly_rectDiagram`, `card_Icc_bot_rectDiagram`, `isEquivalent_card_rectDiagram` |
| Sec. 2, $Q_k$, Theorem 2.1 (`T:main1`, `Eq:main_recursion`) | `genSeries`, `genRatFunc`, `genSeries_recursion_commRing`, `genSeries_recursion`, `genRatFunc_recursion` |
| Sec. 2, Example 2.2 ($Q_1$, $Q_2$) | `genRatFunc_one`, `genRatFunc_two`, `genSeries_one_eq_div`, `genSeries_two_eq_div` |
| Sec. 2, Eq. (2.2) (`Eq:y_is_0_recursion`), $c_{k,n}$, $c_n$, $Q = \sum_{k \ge 0} Q_k$ | `genSeriesYZero_recursion`, `genSeriesYZero_eq_prod_inv`, `subst_diagZeroSubst_genSeries_eq_prod_inv`, `fullGenSeries`, `hasSum_fullGenSeries`, `hasProd_fullGenSeriesYZero`, `hasProd_countPartitions_powerSeries` |
| Sec. 2, $C_{k,n}$, $A_{k,n}$, $I_k$, $G_k$, Theorem 2.3 (`T:main2`) | `sumIntervals`, `avgIntervalCard`, `baseStaircaseInterval`, `growthConst`, `growthConstReal`, `isEquivalent_avgIntervalCard` |
| Sec. 2, Example 2.4 ($G_3 = 49/6480$) & Table 1 (`TBL:Gk`, $1 \le k \le 7$) | `growthConst_one`, `growthConst_two`, `growthConst_three`, `growthConst_four`, `growthConst_five`, `growthConst_six`, `growthConst_seven`, `isEquivalent_avgIntervalCard_three` |
| Sec. 2, Remark 2.5 (Dyck bijection for $I_k$) & Remark 2.6 (`Rem:At_most_k`) | `baseStaircaseIntervalEquivDyckWord`, `card_baseStaircaseInterval`, `avgIntervalCardLe`, `isEquivalent_avgIntervalCardLe` |
| Sec. 2.1 (`SS:Grassmannian`), CW structure, Poincaré polynomials, homology rank, $A_{\le k, n}$ interpretations | `schubertCell`, `grassmannianCWComplex`, `schubertVariety`, `schubertCell_subset_schubertVariety_iff`, `schubertVarietySubcomplex`, `poincarePoly_grassmannian_eq_qBinom`, `poincarePoly_schubertVariety`, `card_Icc_bot_eq_finrank_totalHomology`, `avgIntervalCardLe_eq_avg_schubertCellCount`, `avgIntervalCardLe_eq_avg_totalHomologyRank`, `isEquivalent_avg_schubertCellCount`, `isEquivalent_avg_totalHomologyRank` |
| Sec. 3, Lemma 3.2 (`L:sum`), Example 3.3 (`example-sum`) | `skewIntervalPoly_eq_add_leftArrow_rightArrow`, `skewIntervalPoly_example_sum` |
| Sec. 3, Lemma 3.4 (`L:product`), Example 3.5 (`example-product`) | `iccSubpartitionOrderIso`, `skewIntervalPoly_eq_mul_takeRows_dropRows`, `skewIntervalPoly_example_product` |
| Sec. 3, Prop. 3.6 (`P:Q_k1`), Lemma 3.7 (`L:product_sum`), Prop. 3.8 (`P:3rd_summand`) | `genSeriesLast_one`, `intervalPoly_eq_rowDecrement_add_sum`, `genSeriesLast_firstSummand`, `genSeriesLast_secondSummand`, `genSeriesLast_thirdSummand`, `genSeriesLast_succ` |
| Sec. 4, $R_{i,r}$, Eq. (4.1) (`Eq:Main_theorem_summands`), Prop. 4.1 (`P:denominator`) | `summandRir`, `genRatFunc_eq_add_sum_summandRir`, `genSeries_eq_add_sum_summandRir`, `genDenPoly`, `genNumPoly`, `genDenPoly_mul_genSeries_eq_genNumPoly`, `exists_poly_genDenPoly_mul_genSeries` |
| Sec. 4, Lemma 4.2 (`L:pole_sums`) | `poleOrderAt_sum_le`, `poleOrderAt_finSum_le`, `poleOrderAt_sum_eq_sup'_of_pos`, `poleOrderAt_finSum_eq_sup'_of_pos` |
| Sec. 4, $Q_k(X_m)$, Eq. (4.2) (`Eq:single_variable_recursion`), Prop. 4.3 (`P:Q_k^m_singularities`) | `singleVarGenSeries`, `singleVarRatFunc`, `singleVarSummandRir`, `singleVarRatFunc_recursion_general`, `singleVarRatFunc_recursion`, `poleOrderAt_singleVarRatFunc_one`, `poleResidueB_pos`, `poleOrderAt_singleVarRatFunc_lt_of_ne_one`, `poleOrderAt_singleVarRatFunc_lt_of_two_le` |
| Sec. 4, $C_{k,n}^m$, $B(k,m)$, Prop. 4.4 (`P:Bkm_recursion`, Eq. (4.3) `Eq:B_km_recursion`), $c_{k,n}$ asymptotic, Eq. (4.4) (`Eq:A_km_calculation`) | `shiftedSumIntervals`, `isEquivalent_shiftedSumIntervals`, `isEquivalent_sumIntervals`, `poleResidueB`, `tendsto_poleResidueB`, `poleResidueB_recursion`, `isEquivalent_countPartitionsOfLen`, `isEquivalent_avgIntervalCard_poleResidueB` |
| Sec. 4, $\widetilde{B}(k,m)$, Lemma 4.5 (`L:sum2`), Eq. (4.5) (`Eq:Ikm_decomp`), Lemma 4.6 (`L:I2alpha_beta`), Prop. 4.7 (`P:tildeBkm`) | `tildeB`, `icc_eq_union_barLowerDiagram_clippedBarUpperDiagram`, `icc_eq_union_barLowerDiagram_barUpperDiagram_iff`, `staircaseInterval_eq_biUnion_alpha_beta`, `staircaseProdEquivAlphaBeta`, `tildeB_recursion`, `tildeB_eq_poleResidueB` |
