# Identifiability of Covariance Kernels in the Gaussian Process Regression Model

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jaehoan Kim and Jaeyong Lee, *"Identifiability of Covariance Kernels in the Gaussian Process Regression Model"* (`arXiv:2108.04715`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

## Formalization Notes

Source analyzed: `identifiability.tex` (`arXiv:2108.04715`, published in *Journal of the Korean Data & Information Science Society*, vol. 32, no. 6, 2021, 1373–1392).

### 1. Theorem 1, Lemma 3.1, and the Subtractive Branch of Lemma 3.5 (`identifiability.tex`, lines 169–173, 240–250, 535–561)

#### Discrepancies in the compiled text

1. **Zero-vs.-positive convention for $\mathbb{N}$ in Lemma 3.1 and Theorem 1 (lines 172, 241–249)**:
   Theorem 1 and Lemma 3.1 assume there exist $\alpha, \beta \in X = \{|x_i - x_j| : 1 \le i, j \le n\}$ with $\alpha/p \in \mathbb{N}$ and $\beta/p \notin \mathbb{N}$.
   - If $0 \in \mathbb{N}$, then $\alpha = 0 \in X$ satisfies $\alpha/p \in \mathbb{N}$ for every nonempty design. Taking $x = (0, 1)$ and $p = 4$ gives $X = \{0, 1\}$, $\alpha = 0$, $\beta = 1$, yet neither $\{0, mp, q, mp+q\}$ nor $\{0, q, mp-q, mp\}$ ($m \in \mathbb{Z}_{>0}$, $q > 0$) is a subset of $X$ (`counterexample_lemma1_zero_in_nat`).
   - If $0 \notin \mathbb{N}$ (so $\mathbb{N} = \mathbb{Z}_{>0}$), requiring only $\beta/p \notin \mathbb{N}$ permits $\beta = 0$. Taking $x = (0, 1)$ and $p = 1$ gives $\alpha = 1$, $\beta = 0$, and no positive $q \in X$ with $q/p \notin \mathbb{N}$ (`counterexample_lemma1_zero_not_in_nat`).
   - Thus the intended convention is $\alpha > 0$ with $\alpha/p \in \mathbb{Z}_{>0}$ and $\beta/p \notin \mathbb{Z}$ (equivalently $\beta \neq kp$ for all $k \in \mathbb{N}_0$).

2. **Non-identifiability at $|X| = 3$ (Theorem 1, lines 169–173)**:
   Even when $\alpha > 0$ ($\alpha/p \in \mathbb{Z}_{>0}$) and $\beta/p \notin \mathbb{Z}$, a three-distance design cannot contain four distinct distances and Theorem 1 does not hold in general. On $x = (0, 1, 2)$ with $p = 2$, we have $X = \{0, 1, 2\}$, $\alpha = 2$, and $\beta = 1$, yet distinct positive parameters
   $$
   (\sigma_1, l_1, \tau_1, s_1) = \Bigl(1,\; \frac{1}{\sqrt{\log 2}},\; 1,\; \sqrt{\frac{2}{\log 2}}\Bigr), \quad
   (\sigma_2, l_2, \tau_2, s_2) = \Bigl(\frac{9\sqrt{3}}{16},\; \frac{1}{\sqrt{\log 3}},\; \frac{\sqrt{269}}{16},\; \sqrt{\frac{2}{\log(269/175)}}\Bigr)
   $$
   produce identical $3 \times 3$ summed Gram matrices (`counterexample_thm1_three_distances`).

3. **Failure of the subtractive branch $\{0, q, mp - q, mp\}$ in Lemma 3.5 and Theorem 1 even for $|X| = 4$ (lines 535–561)**:
   In the subtractive case of Lemma 3.1 (`{0, q, mp - q, mp} ⊆ X` with $0 < q < mp$), the proof of Lemma 3.5 asserts (lines 549–551) that $\frac{1}{h(-x; p, l)} = h(x; p - x, l)$ for $h(x; p, l) = \frac{\exp(-(x+p)^2/l^2) - \exp(-x^2/l^2)}{\exp(-p^2/l^2) - 1}$, and concludes that the feature vectors $\{v(0), v(q), v(mp-q), v(mp)\}$ are linearly independent for $l_1 \neq l_2$ and $s_1 \neq s_2$.
   In fact, that ratio identity does not hold: for $p = 3$, $m = 1$, $q = 1$, letting $t_i = \exp(-1/l_i^2) \in (0, 1)$, the resulting $2 \times 2$ determinant vanishes whenever
   $$
   \frac{t_1^4 - t_1}{t_1^9 - 1} = \frac{t_1}{1 + t_1^3 + t_1^6} = \frac{t_2}{1 + t_2^3 + t_2^6} = \frac{t_2^4 - t_2}{t_2^9 - 1}.
   $$
   Since $t \mapsto t / (1 + t^3 + t^6)$ is non-injective on $(0, 1)$, taking $t_1 = 1/2$ yields a distinct $t_2 \in (3/4, 1)$ with the same ratio. On $x = (0, 1, 3)$ (and also on $x = (0, 1, 2, 3)$) with $p = 3$, we have $X = \{0, 1, 2, 3\}$ ($|X| = 4$, $\alpha = 3$, $\beta = 1$), yet:
   - the four feature vectors $v(0), v(1), v(2), v(3)$ are linearly dependent (`counterexample_lemma5_and_thm1_four_distances`), and
   - two distinct positive parameter tuples produce identical summed Gram matrices (`counterexample_lemma5_and_thm1_four_distances`, `counterexample_thm1_four_points_four_distances`).

#### Formalized counterexamples and adjusted formulations

- **Counterexamples**: `counterexample_lemma1_zero_in_nat`, `counterexample_lemma1_zero_not_in_nat`, `counterexample_thm1_three_distances`, `counterexample_lemma5_and_thm1_four_distances`, and `counterexample_thm1_four_points_four_distances` in `Papers/arxiv_2108_04715/ExamplesAndErrata.lean`.
- **Amended statements** in `Papers/arxiv_2108_04715/RBFPeriodic.lean`:
  - `exists_four_distance_pattern`: proves Lemma 3.1 under $\alpha > 0$ with $\alpha/p \in \mathbb{Z}_{>0}$ and $\beta/p \notin \mathbb{N}_0$.
  - `exists_add_distance_pattern_of_lt`: proves that if there additionally exists $\gamma \in X$ with $\gamma > \alpha$, then the additive pattern $\{0, mp, q, mp + q\} \subseteq X$ ($m > 0$, $q > 0$, $q/p \notin \mathbb{N}_0$) always holds.
  - `linearIndependent_rbfPeriodicVec`: proves Lemma 3.5 unconditionally along the additive pattern $\{0, mp, q, mp + q\}$.
  - `identifiable_rbfPeriodic_of_add_pattern`, `identifiable_rbfPeriodic_of_lt_max`, and `identifiable_rbfPeriodic_gaussianProcessLaw`: prove Theorem 1 unconditionally under either $\{0, mp, q, mp + q\} \subseteq X$ or the sharpened condition $\exists \alpha, \beta, \gamma \in X$ with $\alpha > 0$, $\alpha/p \in \mathbb{Z}_{>0}$, $\beta/p \notin \mathbb{N}_0$, and $\gamma > \alpha$.

### 2. Section 4.2 Octahedron Example: Coordinate Scale and Lengthscale Ordering (`identifiability.tex`, lines 1125–1129)

#### Discrepancies in the compiled text

1. **Factor-of-2 scaling between coordinates and lengthscales (lines 1125–1128)**:
   Section 4.2 sets the six observation points in $\mathbb{R}^3$ to $(\pm 1, \pm 1, 0)$ and $(0, 0, \pm\sqrt{2})$ (`octahedronPoints`), whose adjacent squared distances are $4$ and antipodal squared distances are $8$ (so $X = \{0, 2, 2\sqrt{2}\}$). Evaluating the literal RBF parameters at $x_0 = (1, 1, 0)$ and $x_1 = (1, -1, 0)$ ($\|x_0 - x_1\|^2 = 4$) gives summed $(0, 1)$ Gram entries $159/64$ and $128/125$, which are neither equal to each other nor equal to the printed off-diagonal entry $1104$ (`counterexample_sec4_2_literal`).
   The printed $6 \times 6$ matrix $G$ (lines 1136–1144) corresponds to squared distances $\{0, 1, 2\}$, obtained either by scaling the coordinates by $1/2$ to $(\pm 1/2, \pm 1/2, 0), (0, 0, \pm 1/\sqrt{2})$ or by doubling all four lengthscales to $2/\sqrt{\log k}$.

2. **Typographical subscript and lengthscale ordering (lines 1127–1128)**:
   Line 1128 repeats `l_{11}` and `l_{12}` in place of `l_{21}` and `l_{22}`, and the printed lengthscales satisfy $1/\sqrt{\log 16} < 1/\sqrt{\log 4}$ and $1/\sqrt{\log 25} < 1/\sqrt{\log 9}$, reversing the identifiability convention $l_{11} < l_{12}$ and $l_{21} < l_{22}$ relative to $\sigma_{i1}, \sigma_{i2}$.

#### Formalized counterexample and amended statements

- **Counterexample**: `counterexample_sec4_2_literal` in `Papers/arxiv_2108_04715/ExamplesAndErrata.lean`.
- **Amended statements**: `example_sec4_2_repaired_halfScale` (half-scaled vertices `halfOctahedronPoints`, squared distances $\{0, 1, 2\}$, sorted lengthscales $l_{11} < l_{12}$ and $l_{21} < l_{22}$) and `example_sec4_2_repaired_doubledLengthscales` (unscaled `octahedronPoints` with doubled sorted lengthscales $2/\sqrt{\log k}$) in `Papers/arxiv_2108_04715/ExamplesAndErrata.lean`.

## Source & Attribution

- **Title**: *Identifiability of Covariance Kernels in the Gaussian Process Regression Model*
- **Author(s)**: Jaehoan Kim, Jaeyong Lee
- **Copyright**: Copyright © 2021 Jaehoan Kim, Jaeyong Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04715 (`arXiv:2108.04715v3`); DOI: https://doi.org/10.7465/jkdi.2021.32.6.1373; Journal of the Korean Data & Information Science Society, vol.32, no.6 (2021), 1373-1392
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

All definitions, intermediate lemmas, main identifiability theorems, Gaussian process law realizations, numerical examples, and formalization repairs are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Covariance kernels & Gaussian process realizations (`Kernels.lean`)**: Defines the RBF kernel `rbfKernel` (via `RadialBasis.gaussianKernel`), the periodic kernel `periodicKernel`, their Gram matrices `rbfGramMatrix` and `periodicGramMatrix`, and the pairwise distance sets `distanceSet` / `distanceFinset`. Proves positive-semidefiniteness (`ProbabilityTheory.IsCovarianceKernel`) via Schoenberg's theorem (`TauCeti.IsConditionallyNegDef`) for both kernels and their mixtures, and proves that equality of centered canonical Gaussian process laws (`ProbabilityTheory.gaussianProcessLaw`) implies equality of the summed Gram matrices.
- **2-RBF mixed kernel identifiability (`CalculusAux.lean`, `TwoRBF.lean`)**: Formalizes Lemmas 3.6–3.9 and Theorem 2 (`identifiable_twoRBF`, `identifiable_twoRBF_euclidean`, `identifiable_twoRBF_gaussianProcessLaw`) on `EuclideanSpace ℝ (Fin d)` and general real inner-product / seminormed spaces whenever the pairwise distance set has cardinality at least `4` and `l₁₁ < l₁₂`, `l₂₁ < l₂₂`.
- **RBF-periodic mixed kernel identifiability (`CalculusAux.lean`, `RBFPeriodic.lean`)**: Formalizes Lemmas 3.1–3.5 and Theorem 1. Because the literal statement of Theorem 1 (and the subtractive branch of Lemma 3.5) admits counterexamples at `|X| = 2, 3, 4` when the only positive period multiple is the maximum distance (see `## Formalization Notes`), Lemma 3.1 is proved both in its disjunction form (`exists_four_distance_pattern`) and in its sharpened additive form (`exists_add_distance_pattern_of_lt`), and Theorem 1 is proved under the additive four-distance hypothesis (`identifiable_rbfPeriodic_of_add_pattern`) as well as under the hypothesis that `distanceSet x` contains a positive multiple `α = k * p`, a larger distance `γ > α`, and a non-multiple `β` of `p` (`identifiable_rbfPeriodic_of_lt_max`, `identifiable_rbfPeriodic_gaussianProcessLaw`).
- **Numerical examples & verified discrepancies (`ExamplesAndErrata.lean`)**: Formalizes Section 4.1.1 (`nonidentifiable_rbfPeriodic_arithmetic`, `example_sec4_1_1`), Section 4.1.2 (`example_sec4_1_2_no_period_multiple`, `example_sec4_1_2`, proving exact existence via the intermediate value theorem matching the paper's four-distance construction), Section 4.2 (`example_sec4_2_repaired_halfScale`, `example_sec4_2_repaired_doubledLengthscales`), and compiling counterexamples for the two verified discrepancies in `## Formalization Notes`.

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (kernels, Gram matrices, GP laws) | `Papers/arxiv_2108_04715/Kernels.lean` | `rbfKernel`, `periodicKernel`, `rbfGramMatrix`, `periodicGramMatrix`, `distanceSet`, `distanceFinset`, `isCovarianceKernel_rbfPeriodic`, `isCovarianceKernel_twoRBF`, `kernel_eq_of_gaussianProcessLaw_eq` |
| Section 3.1–3.2 (Lemmas 3.2, 3.3, 3.4, 3.6, 3.9) | `Papers/arxiv_2108_04715/CalculusAux.lean` | `det_two_exp_vectors_ne_zero`, `linearIndependent_two_exp_vectors`, `strictAntiOn_invExpRatio`, `strictMonoOn_rbfRatio₁`, `strictMonoOn_rbfRatio₂`, `det_rbfShift_ne_zero`, `det_rpowDiffMatrix_ne_zero`, `det_rpowSubOneMatrix_ne_zero` |
| Section 3.1 & Theorem 1 (Lemmas 3.1, 3.5) | `Papers/arxiv_2108_04715/RBFPeriodic.lean` | `exists_four_distance_pattern`, `exists_add_distance_pattern_of_lt`, `rbfPeriodicVec`, `linearIndependent_rbfPeriodicVec`, `identifiable_rbfPeriodic_of_add_pattern`, `identifiable_rbfPeriodic_of_lt_max`, `identifiable_rbfPeriodic_gaussianProcessLaw` |
| Section 3.2 & Theorem 2 (Lemmas 3.7, 3.8) | `Papers/arxiv_2108_04715/TwoRBF.lean` | `exists_three_pos_distances_of_card_ge_four`, `fourRBFVec`, `linearIndependent_fourRBFVec`, `threeRBFVec`, `linearIndependent_threeRBFVec`, `identifiable_twoRBF`, `identifiable_twoRBF_euclidean`, `identifiable_twoRBF_gaussianProcessLaw` |
| Section 4 & Formalization notes counterexamples | `Papers/arxiv_2108_04715/ExamplesAndErrata.lean` | `nonidentifiable_rbfPeriodic_arithmetic`, `example_sec4_1_1`, `example_sec4_1_2`, `octahedronPoints`, `halfOctahedronPoints`, `counterexample_sec4_2_literal`, `example_sec4_2_repaired_halfScale`, `example_sec4_2_repaired_doubledLengthscales`, `counterexample_lemma1_zero_in_nat`, `counterexample_lemma1_zero_not_in_nat`, `counterexample_thm1_three_distances`, `counterexample_lemma5_and_thm1_four_distances`, `counterexample_thm1_four_points_four_distances` |
| Umbrella export | `Papers/arxiv_2108_04715.lean` | Re-exports all five modules above |
