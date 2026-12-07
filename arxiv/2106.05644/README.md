# Optimal Non-Convex Exact Recovery in Stochastic Block Model via Projected Power Method (`arXiv:2106.05644v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peng Wang, Huikang Liu, Zirui Zhou, and Anthony Man-Cho So, *Optimal Non-Convex Exact Recovery in Stochastic Block Model via Projected Power Method* (`arXiv:2106.05644v1`).

## Formalization Notes

**Paper**: Peng Wang, Huikang Liu, Zirui Zhou, Anthony Man-Cho So, *Optimal Non-Convex Exact Recovery in Stochastic Block Model via Projected Power Method*, `arXiv:2106.05644v1` (https://arxiv.org/abs/2106.05644).

The notes below record statement discrepancies identified in the compiled LaTeX source (`PPM.tex`) under the standing assumptions of the paper, together with their mechanized counterexamples and amended formulations proved under standard Lean axioms.

---

### 1. Proposition 2 (Eq. (10), `PPM.tex` lines 408–413; proof lines 1223–1231)

- **Compiled statement**: For any $C \in \mathbb{R}^{n \times K}$, Problem (6) ($\mathcal{T}(C) = \operatorname{arg\,min}\{\|H - C\|_F : H \in \mathcal{H}\}$) satisfies the set equality
  $$\mathcal{T}(C) = \operatorname{arg\,max}\{\langle C, H \rangle : H \in \mathcal{P}\},$$
  where $\mathcal{H} = \{H \in \{0, 1\}^{n \times K} : H \mathbf{1}_K = \mathbf{1}_n,\; H^\top \mathbf{1}_n = (n / K) \mathbf{1}_K\}$ and $\mathcal{P} = \{H \in \mathbb{R}^{n \times K} : H \mathbf{1}_K = \mathbf{1}_n,\; H^\top \mathbf{1}_n = (n / K) \mathbf{1}_K,\; H \ge 0\}$.
- **Note**: Because $\|H\|_F = \sqrt{n}$ for every $H \in \mathcal{H}$, minimizing $\|H - C\|_F$ over $\mathcal{H}$ is equivalent to maximizing $\langle C, H \rangle$ over $\mathcal{H}$, and since $\mathcal{H}$ is the set of extreme points of the compact transportation polytope $\mathcal{P}$ (Lemma 1), the maximum value of $\langle C, H \rangle$ over $\mathcal{P}$ agrees with its maximum over $\mathcal{H}$. However, the solution sets need not be equal when multiple vertices of $\mathcal{P}$ tie for optimality: $\mathcal{T}(C) \subseteq \mathcal{H}$ contains only $\{0, 1\}$-valued matrices, whereas $\operatorname{arg\,max}_{H \in \mathcal{P}} \langle C, H \rangle$ is an optimal face of $\mathcal{P}$ and therefore contains every convex combination of optimal vertices.
- **Counterexample under standing assumptions**: Let $n \ge 2$ and $K \ge 2$ with $K \mid n$, and take $C = 0 \in \mathbb{R}^{n \times K}$ (which also arises as $C = A H$ on the empty-graph realization $A = 0$ in the symmetric SBM whenever $p, q < 1$). The constant matrix $M \in \mathbb{R}^{n \times K}$ with entries $M_{ik} = 1 / K$ satisfies $M \ge 0$, $M \mathbf{1}_K = \mathbf{1}_n$, and $M^\top \mathbf{1}_n = (n / K) \mathbf{1}_K$, so $M \in \operatorname{arg\,max}_{H \in \mathcal{P}} \langle 0, H \rangle = \mathcal{P}$, whereas $0 < 1 / K < 1$ implies $M \notin \mathcal{H}$ and hence $M \notin \mathcal{T}(0)$. This disproof is formalized as `Papers.arxiv_2106_05644.ppmProjection_zero_ne_lpArgmax_zero` in `Papers/arxiv_2106_05644/Projection.lean`.
- **Amended formulations**: In `Papers/arxiv_2106_05644/Projection.lean`, we prove:
  1. `Papers.arxiv_2106_05644.ppmProjection_eq_discrete_inter_lpArgmax`: unconditionally for every $C \in \mathbb{R}^{n \times K}$, $\mathcal{T}(C) = \mathcal{H} \cap \operatorname{arg\,max}_{H \in \mathcal{P}} \langle C, H \rangle$;
  2. `Papers.arxiv_2106_05644.ppmProjection_eq_extremePoints_lpArgmax`: unconditionally for every $C \in \mathbb{R}^{n \times K}$, $\mathcal{T}(C) = \mathrm{ext}(\operatorname{arg\,max}_{H \in \mathcal{P}} \langle C, H \rangle)$; and
  3. `Papers.arxiv_2106_05644.ppmProjection_eq_lpArgmax_of_subset` and `Papers.arxiv_2106_05644.lpArgmax_eq_singleton_of_gap`: whenever $\operatorname{arg\,max}_{H \in \mathcal{P}} \langle C, H \rangle \subseteq \mathcal{H}$—in particular whenever $C$ satisfies the strict block-gap condition of Lemma 3—literal set equality $\mathcal{T}(C) = \operatorname{arg\,max}_{H \in \mathcal{P}} \langle C, H \rangle$ holds. Downstream proofs (Lemma 2, Lemma 3, Proposition 3, Lemma 8, Theorem 2, and Theorem 1) remain unaffected.

---

### 2. Lemma 4 (`PPM.tex` lines 452–457; proof lines 1378–1472)

- **Compiled statement**: Let $\Delta = A - \mathbb{E}[A]$. Suppose $\varepsilon \in (0, 1 / \sqrt{K})$ and $H \in \mathcal{H}$ satisfy $\|H - H^* Q\|_F \le \varepsilon \sqrt{n}$ for some $Q \in \Pi_K$. Then
  $$\|A(H - H^* Q)\|_F \le \left(\frac{4 \varepsilon n}{\sqrt{K}}(p - q) + \|\Delta\|\right)\|H - H^* Q\|_F.$$
- **Note**: Neither Definition 2 (line 292, which assumes only $p, q \in [0, 1]$) nor the statement of Lemma 4 includes the assortative assumption $q \le p$ (or writes $|p - q|$ in place of $p - q$). In the proof (`PPM.tex` lines 1428–1432), pulling the scalar $p - q$ outside the Frobenius norm $\|\mathbb{E}[A](H - H^* Q)\|_F = |p - q| \cdot \|m (U \otimes \mathbf{1}_m) U^\top Q (Z - I)\|_F$ drops the absolute value. Whenever $p < q$, the term $\frac{4 \varepsilon n}{\sqrt{K}}(p - q)$ is strictly negative; when $A = \mathbb{E}[A]$ ($\|\Delta\| = 0$) and $H \neq H^* Q$, the literal right-hand side is negative while the left-hand side $\|A(H - H^* Q)\|_F$ is nonnegative (and strictly positive whenever $\mathbb{E}[A](H - H^* Q) \neq 0$).
- **Counterexamples under standing assumptions**:
  1. **Deterministic witness** (`Papers.arxiv_2106_05644.lem_contra_false_of_lt_deterministic` in `Papers/arxiv_2106_05644/McapAndMle.lean`): take $n = 16$, $K = 2$, $p = 1/4 < q = 1/2$, balanced $H^* \in \mathbb{H}_{16,2}$, $Q = I_2$, $\varepsilon = 1/2 \in (0, 1/\sqrt{2})$, $H \in \mathcal{H}$ obtained from $H^*$ by swapping vertices $0$ and $8$ (so $\|H - H^*\|_F = 2 \le \frac{1}{2}\sqrt{16}$), and $A = \mathbb{E}[A]$. Then $\|\Delta\| = 0$ and the literal bound gives a strictly negative right-hand side strictly smaller than $\|A(H - H^* Q)\|_F \ge 0$.
  2. **Probability-`1` symmetric SBM witness** (`Papers.arxiv_2106_05644.lem_contra_false_of_lt_sbm` in `Papers/arxiv_2106_05644/McapAndMle.lean`): for $n = 16$, $K = 2$, $p = 0 < q = 1$, there exists a genuine symmetric SBM probability space $(\Omega, P, H^*, A)$ (`IsSymmetricSBM P 0 1 H* A`) on which $A = \mathbb{E}[A]$ $P$-almost surely, so the literal `(p - q)` inequality fails with probability $1$.
- **Amended formulations**: In `Papers/arxiv_2106_05644/ContractionAndTail.lean`, we prove both sound forms:
  1. `Papers.arxiv_2106_05644.frobenius_norm_mul_sub_le_of_isBalanced_abs`: holds unconditionally for arbitrary $p, q \in \mathbb{R}$ with $|p - q|$ in place of $p - q$; and
  2. `Papers.arxiv_2106_05644.frobenius_norm_mul_sub_le_of_isBalanced`: holds with the signed factor $p - q$ under the additional assortative assumption `q ≤ p`.
  In the logarithmic sparsity regime Eq. (4) with $\alpha, \beta > 0$ and $\sqrt{\alpha} - \sqrt{\beta} > \sqrt{K}$ (used by Proposition 3, Theorem 2, Theorem 1, and Corollary 1), we automatically have $q < p$, so all downstream contraction and recovery results hold without modification.

## Source & Attribution

- **Title**: *Optimal Non-Convex Exact Recovery in Stochastic Block Model via Projected Power Method*
- **Author(s)**: Peng Wang, Huikang Liu, Zirui Zhou, Anthony Man-Cho So
- **Copyright**: Copyright © 2021 Peng Wang, Huikang Liu, Zirui Zhou, Anthony Man-Cho So (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.05644 (`arXiv:2106.05644v1`, submitted 2021-06-10); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: Formalizes all definitions, lemmas, propositions, theorems, and corollaries in Sections 1–3 and Appendices A–C of `PPM.tex`, including:
  - discrete maximum-likelihood (Problem (MLE)), total unimodularity (Appendix A), clustering matrices (Definition 1, Eq. (1)), transportation polytope extreme points (Lemma 1), symmetric SBM (Definition 2, Eq. (3)), and partial recovery initialization (Eq. (7));
  - LP reformulation (Proposition 2 repaired + `C = 0` counterexample), KKT closed-form characterization (Lemma 2), permutation equivariance (Lemma 9), strict-gap Lipschitz perturbation (Lemma 3), bipartite-subgraph MCAP equivalence (Appendix A, Proposition 1), and an explicit $O(K^2 n \log n)$ assignment solver (`solvePpmProjection`);
  - Frobenius contraction (Lemma 4 repaired for $|p - q|$ and $q \le p$, with deterministic and probability-`1` SBM counterexamples when $p < q$), spectral concentration via Lei–Rinaldo (Lemma 5), binomial-difference Chernoff bound (Lemma 6), and block-gap concentration (Lemma 7);
  - contraction rate (Proposition 3), one-step convergence (Lemma 8), explicit and asymptotic exact recovery (Theorem 2, Theorem 1), constructive sparse matrix multiplication and PPM solver (`runPpmSolver`), finite-sample and asymptotic $O((K^2 + 3\alpha + 3(K - 1)\beta) n \log^2 n / \log\log n)$ time complexity (Corollary 1), and intended-domain joint non-vacuity witnesses (`exists_sbm_recovery_instance`, `exists_intended_sbm_recovery_instance`).
- **Experimental and discussion sections**: Section 4 (Figures 1–3, Tables 1–2) reports MATLAB numerical experiments and empirical plots, and Section 5 discusses open future directions; these contain no mathematical theorem statements and are out of scope.
- **Statement discrepancies**: Two literal statement discrepancies in the source preprint—tied optimal faces in Proposition 2 and the omitted assortativity condition $q \le p$ in Lemma 4—are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2106_05644/`)
- `Papers/arxiv_2106_05644/Defs.lean`: Clustering and balanced clustering matrices, transportation polytope, projection operator, partial recovery, PPM trajectories, and `IsSymmetricSBM` with canonical product-measure witness `exists_isSymmetricSBM`.
- `Papers/arxiv_2106_05644/ContractionAndTail.lean`: Frobenius contraction bound (Lemma 4), binomial-difference Chernoff tail (Lemma 6), and block-gap concentration (Lemma 7).
- `Papers/arxiv_2106_05644/Projection.lean`: Polytope extreme points (Lemma 1), repaired Proposition 2 and counterexample, KKT characterization (Lemma 2), permutation equivariance (Lemma 9), perturbation bound (Lemma 3), and `solvePpmProjection`.
- `Papers/arxiv_2106_05644/Concentration.lean`: Spectral norm concentration (Lemma 5) via `SparseBernoulliNorm` and `ppmGoodEvent`.
- `Papers/arxiv_2106_05644/SparseSolver.lean`: Column-degree and total-`nnz` Bernstein concentration (`colNnzCard_tail_le`, `matrixNnzCard_tail_le`), sparse adjacency-list multiplication `sparseMulAdjWithCost`, and constructive solver `runPpmSolver`.
- `Papers/arxiv_2106_05644/Recovery.lean`: Contraction proposition (Proposition 3), one-step convergence (Lemma 8), and exact recovery Theorems 2 and 1 (`thm_2`, `thm_1`).
- `Papers/arxiv_2106_05644/McapAndMle.lean`: Discrete MLE formulation (Problem (MLE)), total unimodularity (Appendix A), bipartite-subgraph MCAP equivalence (Appendix A, Proposition 1), and deterministic/SBM counterexamples to literal Lemma 4 for $p < q$.
- `Papers/arxiv_2106_05644/TimeComplexity.lean`: `partialRecoveryCond`-phrased Theorem 1 (`thm_1_partialRecovery`) and explicit/asymptotic time complexity guarantees (`coro_time_explicit`, `coro_time`).
- `Papers/arxiv_2106_05644/NonVacuity.lean`: Parametric and `(K = 3, α = 20, β = 1)` intended-domain joint non-vacuity witnesses (`exists_sbm_recovery_instance`, `exists_intended_sbm_recovery_instance`).

### Supporting `PaperLib` Modules
- `PaperLib/Optimization/IntegerProgramming/BipartiteIncidence.lean`: Total unimodularity of complete bipartite incidence matrices and integrality of extreme points of unit transportation polytopes.
- `PaperLib/Optimization/Combinatorial/MinCostAssignment.lean`: Balanced assignment problem, complementary slackness, and dual-potential characterization.
- `PaperLib/Optimization/Combinatorial/AssignmentSolver.lean`: Constructive $O(K^2 n \log n)$ Hungarian/augmenting-path solver (`solveFin`) with exact cost/potential/step-count specification.
- `PaperLib/Probability/RandomMatrix/SparseMatrixDiscrepancy.lean` & `PaperLib/Probability/RandomMatrix/SparseBernoulliNorm.lean`: Lei–Rinaldo spectral norm concentration for centered symmetric Bernoulli random matrices.
- `PaperLib/Probability/Concentration/Bennett.lean` & `PaperLib/LinearAlgebra/Matrix/NonnegCyclic.lean`: Bennett/Bernstein concentration inequalities and entrywise nonnegative cyclic matrix identities.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2106_05644
```
