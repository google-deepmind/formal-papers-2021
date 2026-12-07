# Formalization of *Statistical convergence in $g$-metric spaces* (`arXiv:2103.05527`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rasoul Abazari, *Statistical convergence in $g$-metric spaces*
(`arXiv:2103.05527v1`, publication date 2021-02-26), verified unconditionally in Lean under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

This document records verified statement and proof discrepancies found while formalizing Rasoul
Abazari, *Statistical convergence in $g$-metric spaces* (`main.tex`,
`arXiv:2103.05527v1`, publication date `2021-02-26`; all line numbers refer to compiled LaTeX
strictly before `\end{document}` at line 445). Each substantive discrepancy is accompanied by a
compiling Lean counterexample on genuine order-$l$ $g$-metric spaces `(ℝ, GMetric.supDist l)` in
[`Errata.lean`](Papers/arxiv_2103_05527/Errata.lean) together with the sharp repaired formalization in
[`Preliminaries.lean`](Papers/arxiv_2103_05527/Preliminaries.lean), [`MainResults.lean`](Papers/arxiv_2103_05527/MainResults.lean), and
[`Specializations.lean`](Papers/arxiv_2103_05527/Specializations.lean).

### 1. Normalization of $l$-Dimensional Asymptotic Density (Definition 2.3 and Section 2)

- **Source location**: `main.tex` (`arXiv:2103.05527v1`),
  Definition 2.3 (lines 156–164), Definition 2.4 (lines 166–182), Definition 2.5 (lines 245–253),
  Definition 2.6 (lines 254–257), and proofs of Theorem 2.1 (lines 193, 196), Theorem 2.2
  (line 230), and Theorem 2.3 (line 304).
- **Note**: Definition 2.3 sets
  $A(n) = \{i_1, \dots, i_l \le n : (i_1, \dots, i_l) \in A\}$ (all ordered $l$-tuples in
  $\{1, \dots, n\}^l$, of cardinality $n^l$) and defines $\delta_l(A):= \lim_{n \to \infty}
  \frac{l!}{n^l} |A(n)|$. However, lines 193, 196, and 304 bound $|A(n)|$ by $\binom{n - n_0}{l}$
  and $|\{(i_1, \dots, i_l) \in \mathbb{N}^l : i_1, \dots, i_l \le n\}|$ by $\binom{n}{l}$, which
  are the cardinalities of strictly increasing $l$-tuples $1 \le i_1 < \dots < i_l \le n$ rather
  than full boxes $\{1, \dots, n\}^l$. Under the literal $\frac{l!}{n^l}$ scaling on full boxes,
  for every $l \ge 2$:
  1. $\delta_l(\mathbb{N}^l) = l! \neq 1$, precluding the unnormalized complement deduction
     $\delta_l(C(\varepsilon)) = 0 \implies \delta_l(C^c(\varepsilon)) = 1$ at line 230.
  2. Every convergent sequence (even a constant sequence) fails the literal Definition 2.4(i) limit
     $= 1$ (attaining $l!$ instead), giving a counterexample to literal Theorem 2.1 and Theorem 2.3 $(2 \implies 1)$
     and $(3 \implies 1)$.
  3. The square-spike sequence of Example 2.1 attains raw limit $2! = 2 \neq 1$.
  4. At a fixed tolerance $\varepsilon = 1/2$, two distinct limits $0 \neq 1$ can both attain raw
     density $1$ when $l = 4$ using disjoint index sets of $1$-dimensional density $24^{-1/4}$.
- **Lean counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2103_05527.raw_delta_univ_ne_one`: for all $l \ge 2$,
    `Set.univ : Set (Fin l → ℕ)` has raw density $l! \neq 1$.
  - `Papers.arxiv_2103_05527.raw_thm2_1_counterexample`: for all $l \ge 2$, on the genuine
    order-$l$ $g$-metric space `(ℝ, GMetric.supDist l)`, the constant sequence `fun _ ↦ 0`
    converges ordinarily to `0` yet fails `Papers.arxiv_2103_05527.IsRawStatisticallyConvergentTo`.
  - `Papers.arxiv_2103_05527.raw_ex2_1_counterexample`: on `(ℝ, GMetric.supDist 2)`,
    `Filter.squareIndicatorSeq` is classically statistically convergent to `0` yet fails
    `Papers.arxiv_2103_05527.IsRawStatisticallyConvergentTo`.
  - `Papers.arxiv_2103_05527.raw_fixed_eps_nonunique`: on `(ℝ, GMetric.supDist 4)`, a
    Beatty-partitioned sequence with $p = 24^{-1/4}$ attains raw density $1$ at $\varepsilon = 1/2$
    around both $0$ and $1$.
- **Amended formalization (`MainResults.lean`)**: Defining $\delta_l$ via $1 / n^l$ normalization
  on $\{1, \dots, n\}^l$ (`Papers.arxiv_2103_05527.HasTupleDensity`), and proving exact
  equivalence with the $\frac{l!}{n^l}$ normalization on strictly increasing $l$-tuples
  (`Papers.arxiv_2103_05527.HasIncreasingDensity`) for all permutation-invariant sets
  (`Papers.arxiv_2103_05527.isStatisticallyConvergentTo_iff_increasing`,
  `Papers.arxiv_2103_05527.isStatisticallyCauchy_iff_increasing`,
  `Papers.arxiv_2103_05527.isStatisticallyDenseSet_iff_increasing`), restores Theorems 2.1–2.4,
  Example 2.1, and Corollaries 2.1–2.2 unconditionally.

### 2. Order-$2$ $g$-Metric Equivalence and Asymmetric Mustafa–Sims $G$-Metrics (Definition 1.2 and Section 3)

- **Source location**: `main.tex` (`arXiv:2103.05527v1`),
  Definition 1.2 (line 93) and Section 3 (lines 383–384).
- **Note**: Definition 1.2 (line 93) states that an order-$2$ $g$-metric is
  equivalent to an ordinary Mustafa–Sims $G$-metric space (Definition 1.1, lines 65–77), and
  Section 3 (lines 383–384) states that a $G$-metric space is a special case of a $g$-metric space
  with degree $l = 2$, so all results apply to $G$-metric spaces. However, Definition 1.1 allows
  asymmetric $G$-metrics with $G(x, x, y) \neq G(y, y, x)$, whereas axiom `(g3)` of Definition 1.2
  forces $g(x, x, y) = g(y, y, x)$ because $\{x, x, y\} = \{y, y, x\}$ as sets.
- **Lean counterexample (`Errata.lean`)**:
  `Papers.arxiv_2103_05527.mustafaSims_asymmetric_counterexample` (using `GMetric.asymMustafaSims`
  on `Bool`, where $G(0, 0, 1) = 1 \neq 2 = G(1, 1, 0)$) verifies that `GMetric.asymMustafaSims`
  satisfies every axiom of Definition 1.1 (`Papers.arxiv_2103_05527.IsMustafaSimsGMetric`) while
  failing `Papers.arxiv_2103_05527.IsGMetric 2`.
- **Amended formalization (`Preliminaries.lean`, `Specializations.lean`)**:
  `Papers.arxiv_2103_05527.isGMetric_two_iff_mustafaSims` establishes that $G$ induces an
  order-$2$ $g$-metric if and only if $G$ is a symmetric Mustafa–Sims $G$-metric
  ($G(x, x, y) = G(y, y, x)$ for all $x, y$). Nevertheless, Section 3's conclusion—that all
  statistical convergence results of Section 2 apply to Mustafa–Sims $G$-metric spaces—still
  holds unconditionally for **all** (even asymmetric) Mustafa–Sims $G$-metric spaces via the
  induced metric `toMustafaSimsMetricSpace`
  (`Papers.arxiv_2103_05527.mustafaSims_isStatisticallyConvergentTo_iff_metric`,
  `Papers.arxiv_2103_05527.mustafaSims_isStatisticallyCauchy_iff_metric`,
  `Papers.arxiv_2103_05527.mustafaSims_isStatisticallyConvergentTo_of_convergesTo`,
  `Papers.arxiv_2103_05527.mustafaSims_isStatisticallyConvergentTo_unique`,
  `Papers.arxiv_2103_05527.mustafaSims_statisticallyConvergent_tfae`,
  `Papers.arxiv_2103_05527.mustafaSims_statisticallyConvergent_tfae_tuple`,
  `Papers.arxiv_2103_05527.mustafaSims_exists_convergent_subseq_of_isStatisticallyConvergentTo`,
  `Papers.arxiv_2103_05527.mustafaSims_isStatisticallyCauchy_of_isStatisticallyConvergentTo`, and
  `Papers.arxiv_2103_05527.mustafaSims_isComplete_of_isStatisticallyComplete`), with the
  `*_of_symm` specializations and `Papers.arxiv_2103_05527.isStatisticallyComplete_realMaxThreeMetric`
  also provided for symmetric $G$-metrics.

### 3. Sum-of-Pairs Upper Index Typo (Theorem 1.1(4))

- **Source location**: `main.tex` (`arXiv:2103.05527v1`),
  Theorem 1.1(4) (line 107).
- **Note**: Line 107 prints $g(x_0, x_1, \dots, x_l) \le \sum_{i=0}^{n}
  g(x_i, \omega, \dots, \omega)$, using the unbound symbol $n$ (left over from Choi et al.'s
  order-$n$ notation) rather than $l$. When $n < l$, the truncated sum can be strictly smaller than
  $g(x_0, \dots, x_l)$.
- **Lean counterexample (`Errata.lean`)**:
  `Papers.arxiv_2103_05527.raw_thm1_1_part4_counterexample` constructs `v = ![0, 0, 1]` and
  `ω = 0` in `(ℝ, GMetric.supDist 2)` with positive upper index $n = 1 < l = 2$, where
  $\sum_{i=0}^{1} g(v_i, \omega, \omega) = 0 < 1 = g(0, 0, 1)$.
- **Amended formalization (`Preliminaries.lean`)**: `GMetric.IsGMetric.le_sum_pair` and part (4) of
  `Papers.arxiv_2103_05527.structural_inequalities` sum over all `i : Fin (l + 1)` (i.e.,
  $0 \le i \le l$).

### 4. Block-Length Range and Parenthesis Typo (Theorem 1.1(7))

- **Source location**: `main.tex` (`arXiv:2103.05527v1`),
  Theorem 1.1(7) (line 114).
- **Note**: Line 114 omits a closing parenthesis after $(l + 1 - s)$ and leaves
  the block-length restriction $1 \le s \le l$ implicit from the two-value tuple notation
  $(\underbrace{x, \dots, x}_{s \text{ times}}, \omega, \dots, \omega)$. When $s = l + 1$ (or
  $s = 0$), the tuple on the right becomes constant, making the right-hand side vanish while
  $g(x, \omega, \dots, \omega) > 0$ for $x \ne \omega$.
- **Lean counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2103_05527.raw_thm1_1_part7_counterexample` exhibits $x = 1, \omega = 0$ at
    $s = 3 = l + 1$ in `(ℝ, GMetric.supDist 2)`, where the right-hand side is $0 < 1 = g(1, 0, 0)$.
  - `Papers.arxiv_2103_05527.raw_thm1_1_part7_zero_counterexample` exhibits the corresponding
    lower-boundary violation at $s = 0$.
- **Amended formalization (`Preliminaries.lean`)**: `GMetric.IsGMetric.pair_le_mul_twoVal` and part
  (7) of `Papers.arxiv_2103_05527.structural_inequalities` carry the explicit hypothesis
  `1 ≤ s → s ≤ l`.

### 5. Minor Typographical Notes in Definitions and Proofs

- **Definition 1.3(1) (line 121)**: The tuple argument is printed as $g(x, x_1, \dots, x_l)$ rather
  than $g(x, x_{i_1}, \dots, x_{i_l})$ for $i_1, \dots, i_l \ge N$ (matching line 125 and line 189).
  Formalized with the indexed family `(xseq ∘ f)` in `Papers.arxiv_2103_05527.ConvergesTo`.
- **Theorem 2.3 proof (line 291 and lines 298–309)**: The piecewise construction of $y_m$ on
  $(n_k, n_{k+1}]$ contains a garbled line fragment, and lines 298–309 verify $l$-tuple disagreement
  density zero rather than $1$-dimensional equality density $1$. The formalization proves the sharp
  $1$-dimensional Fast–Fridy decomposition directly and establishes equivalence with the $l$-tuple
  agreement and disagreement forms (`Papers.arxiv_2103_05527.exists_convergent_eq_tupleDensity_one_iff`,
  `Papers.arxiv_2103_05527.statisticallyConvergent_tfae`, and
  `Papers.arxiv_2103_05527.statisticallyConvergent_tfae_tuple`).
- **Theorem 2.4 proof (line 340)** and **Corollary 2.2 proof (lines 369, 371)**: Line 340 opens
  with "statistical $g$-Cauchy sequence" instead of "statistically convergent sequence" (and leaves
  the selection of $i_\varepsilon$ implicit); line 369 has a doubled parenthesis in
  $\frac{\epsilon}{2l(l+1))}$, and line 371 prints $x_{i_{n_1}}, \dots, x_{i_{n_l}}$ instead of
  $x_{n_{i_1}}, \dots, x_{n_{i_l}}$. These do not affect the theorem statements, which are proved
  cleanly in `MainResults.lean`.

## Source & Attribution

- **Title**: *Statistical convergence in $g$-metric spaces*
- **Author**: Rasoul Abazari
- **Source**: https://arxiv.org/abs/2103.05527 (`arXiv:2103.05527`, publication date `2021-02-26`;
  staged source `main.tex`)
- **Copyright**: Copyright © 2021 Rasoul Abazari (retained under the Creative Commons license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties as
  specified in Section 5 of the license.
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are
  an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement of this formalization or adaptation by the original
  author is implied.

## Scope

Every definition, theorem, proposition, example, and corollary in the compiled source strictly prior
to `\end{document}` in `main.tex` (`arXiv:2103.05527v1`, lines
1–445) is formalized inside `namespace Papers.arxiv_2103_05527` on canonical types
(`(Fin (l + 1) → X) → ℝ` for order-$l$ $g$-metrics, `GMetric.supDist` on metric spaces and
$\mathbb{R}$, and `Fin l → ℕ` for multidimensional asymptotic density).

Two substantive statement normalizations and minor typographical adjustments from the preprint are
documented with compiling Lean counterexamples on `(ℝ, GMetric.supDist l)` and `Bool` in
[Formalization Notes](#formalization-notes):

- **Multidimensional density normalization (Definition 2.3 and Section 2)**: The preprint defines
  $\delta_l(A) = \lim_{n \to \infty} \frac{l!}{n^l} |A(n)|$ on full Cartesian boxes
  $\{1, \dots, n\}^l$, which yields $\delta_l(\mathbb{N}^l) = l! \neq 1$ for $l \ge 2$, whereas
  its proofs of Theorems 2.1 and 2.3 count strictly increasing $l$-tuples of cardinality
  $\binom{n}{l}$. The repaired formalization uses $1 / n^l$ box normalization
  (`Papers.arxiv_2103_05527.HasTupleDensity`) and proves its exact equivalence with the $l! / n^l$
  strictly increasing $l$-tuple normalization (`Papers.arxiv_2103_05527.HasIncreasingDensity`)
  for every permutation-invariant predicate
  (`Papers.arxiv_2103_05527.isStatisticallyConvergentTo_iff_increasing`,
  `Papers.arxiv_2103_05527.isStatisticallyCauchy_iff_increasing`,
  `Papers.arxiv_2103_05527.isStatisticallyDenseSet_iff_increasing`).
- **Order-$2$ $g$-metric equivalence and Mustafa–Sims $G$-metrics (Definition 1.2 and Section 3)**:
  Definition 1.2 (line 93) and Section 3 (lines 383–384) describe general Mustafa–Sims $G$-metrics
  as equivalent to order-$2$ $g$-metrics; because `(g3)` forces $g(x, x, y) = g(y, y, x)$,
  order-$2$ $g$-metrics correspond precisely to symmetric Mustafa–Sims $G$-metrics
  (`Papers.arxiv_2103_05527.isGMetric_two_iff_mustafaSims`), while asymmetric Mustafa–Sims
  $G$-metrics fail to be order-$2$ $g$-metrics
  (`Papers.arxiv_2103_05527.mustafaSims_asymmetric_counterexample`). Nevertheless, all Section 2
  statistical convergence results hold unconditionally for **all** (even asymmetric) Mustafa–Sims
  $G$-metric spaces (`Papers.arxiv_2103_05527.mustafaSims_*`).
- **Minor Section 1 and proof typography**: Theorem 1.1(4) sums over `Fin (l + 1)` rather than the
  unbound symbol $n$; Theorem 1.1(7) carries the implicit range $1 \le s \le l$ and missing closing
  parenthesis; and Definition 1.3(1) uses indexed coordinates $(x_{i_1}, \dots, x_{i_l})$.

## Section-to-Module Mapping

| Source Section / Items | Lean Module | Key Declarations (`Papers.arxiv_2103_05527.*`) |
|:--- |:--- |:--- |
| Section 1, Def. 1.1–1.3, Thm. 1.1 (lines 58–129) | `Preliminaries.lean` | `IsMustafaSimsGMetric`, `IsGMetric`, `isGMetric_one_iff`, `isGMetric_two_iff_mustafaSims`, `structural_inequalities`, `ConvergesTo`, `IsCauchySeq`, `IsComplete`, `realMaxThreeMetric`, `supDist_one_real_eq`, `convergesTo_ex2_1_iff` |
| Section 2, Def. 2.1–2.7, Thm. 2.1–2.4, Ex. 2.1, Cor. 2.1–2.2 (lines 132–380) | `MainResults.lean` | `HasAsymptoticDensity`, `HasTupleDensity`, `HasIncreasingDensity`, `IsStatisticallyConvergentTo`, `IsStatisticallyCauchy`, `IsStatisticallyDenseSet`, `IsStatisticallyDenseSubseq`, `IsStatisticallyComplete`, `isStatisticallyConvergentTo_of_convergesTo`, `ex2_1_isStatisticallyConvergentTo`, `ex2_1_not_convergesTo`, `isStatisticallyConvergentTo_unique`, `statisticallyConvergent_tfae`, `statisticallyConvergent_tfae_tuple`, `exists_convergent_subseq_of_isStatisticallyConvergentTo`, `isStatisticallyCauchy_of_isStatisticallyConvergentTo`, `isComplete_of_isStatisticallyComplete` |
| Section 3 specializations & witnesses (lines 382–385) | `Specializations.lean` | `supDist_statisticallyConvergent_iff`, `supDist_statisticallyCauchy_iff`, `metricSpace_statisticallyConvergent_iff`, `metricSpace_statisticallyCauchy_iff`, `metricSpace_statisticallyComplete_iff`, `isStatisticallyConvergentTo_one_iff`, `isStatisticallyComplete_supDist_real`, `mustafaSims_isStatisticallyConvergentTo_of_convergesTo`, `mustafaSims_isStatisticallyConvergentTo_unique`, `mustafaSims_statisticallyConvergent_tfae`, `mustafaSims_statisticallyConvergent_tfae_tuple`, `mustafaSims_exists_convergent_subseq_of_isStatisticallyConvergentTo`, `mustafaSims_isStatisticallyCauchy_of_isStatisticallyConvergentTo`, `mustafaSims_isComplete_of_isStatisticallyComplete`, `statisticallyConvergent_tfae_of_symm`, `isStatisticallyConvergentTo_unique_of_symm`, `isStatisticallyCauchy_of_isStatisticallyConvergentTo_of_symm`, `isComplete_of_isStatisticallyComplete_of_symm`, `isStatisticallyComplete_realMaxThreeMetric`, `intended_domain_joint_witness`, `intended_domain_symm_gmetric_witness`, `intended_domain_asym_mustafaSims_witness` |
| Source discrepancy counterexamples | `Errata.lean` | `HasRawDensity`, `IsRawStatisticallyConvergentTo`, `raw_delta_univ_ne_one`, `raw_thm2_1_counterexample`, `raw_ex2_1_counterexample`, `raw_fixed_eps_nonunique`, `mustafaSims_asymmetric_counterexample`, `raw_thm1_1_part4_counterexample`, `raw_thm1_1_part7_counterexample`, `raw_thm1_1_part7_zero_counterexample` |
