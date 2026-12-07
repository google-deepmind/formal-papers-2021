# Parallel and Flexible Dynamic Programming via the Randomized Mini-Batch Operator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the theoretical results from Matilde Gargiani, Andrea Martinelli, Max Ruts Martinez, and John Lygeros, *"Parallel and Flexible Dynamic Programming via the Randomized Mini-Batch Operator"*.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Matilde Gargiani, Andrea Martinelli, Max Ruts Martinez, and John Lygeros, *"Parallel and Flexible Dynamic Programming via the Randomized Mini-Batch Operator"* (`arXiv:2110.02901v1`, `mini_batch_operator.tex`).

### 1. Exact Shift Equivariance in Lemma 3.2

- **Source location**: `mini_batch_operator.tex`, Section III-B1, Lemma 3.2 (lines 327–386; in particular Eq. (17) and lines 351–355).
- **Note**: Lemma 3.2 states that for any $J : \mathcal{S} \to \mathbb{R}$, stationary policy $\mu$, $r \in \mathbb{R}$, $i \in \mathcal{S}$, and $k \ge 1$,
  $$(B^k(J + r e))(i) = (B^k J)(i) + \alpha^k r \quad \text{and} \quad (B_\mu^k(J + r e))(i) = (B_\mu^k J)(i) + \alpha^k r,$$
  where $e$ is the all-ones function on $\mathcal{S}$. In the inductive step over $i$ (lines 351–355), states $j \in \mathcal{M}_m(i)$ already carry the updated shift $\alpha r$, while states $j \in \mathcal{S} \setminus \mathcal{M}_m(i)$ carry the unupdated shift $r$. Factoring out $\alpha$ yields
  $$\alpha r \sum_{j \in \mathcal{S} \setminus \mathcal{M}_m(i)} p_{ij}(u) + \alpha^2 r \sum_{j \in \mathcal{M}_m(i)} p_{ij}(u),$$
  which differs from $\alpha r$ whenever $\alpha \in (0, 1)$, $r \neq 0$, and $\sum_{j \in \mathcal{M}_m(i)} p_{ij}(u) > 0$.
- **Compiling Lean counterexamples**: In `Papers/arxiv_2110_02901/ConvergenceAndComparison.lean`, `Papers.arxiv_2110_02901.exists_miniBatchOp_add_const_ne` and `Papers.arxiv_2110_02901.exists_policyMiniBatchOp_add_const_ne` construct a two-state deterministic MDP ($n = 2$, single control, $\alpha = 1/2 \in (0, 1)$, $g \equiv 0$, $J \equiv 0$, $r = 1$, $k = 1$, transitions $1 \mapsto 1$ and $2 \mapsto 1$) with batch size $m = 1$. Every standing assumption of the paper is satisfied, yet at state $2$ ($\mathcal{M}_1(2) = \{1\}$),
  $$(B_1^1(J + e))(2) = \frac{1}{4} \neq \frac{1}{2} = (B_1^1 J)(2) + \alpha^1 \cdot 1.$$
- **Amended statements and downstream impact**: For $r \ge 0$ and $0 \le \alpha \le 1$, $\alpha^2 r \le \alpha r$ yields the sharp one-sided shift inequalities
  $$(B_m^k(J + r e))(i) \le (B_m^k J)(i) + \alpha^k r \quad \text{and} \quad (B_m^k J)(i) - \alpha^k r \le (B_m^k(J - r e))(i),$$
  together with the lower bound $(B_m J)(i) + \alpha^i r \le (B_m(J + r e))(i)$ (1-based $i \in \{1, \dots, n\}$) and exact equality when $\mathcal{M}_m(i) = \emptyset$ (e.g., $m = n$, or $k = 1$ with $i \le m$). These are proved in `ConvergenceAndComparison.lean` (`iterate_miniBatchOp_add_const_le`, `sub_const_le_iterate_miniBatchOp`, `add_const_pow_le_miniBatchOp`, `iterate_miniBatchOp_of_le_add_const`, and policy counterparts). Crucially, Proposition 3.3 ($\alpha$-contractivity in $\|\cdot\|_\infty$) remains completely valid because its proof applies Lemma 3.2 only with $r = \max_{i \in \mathcal{S}} |J(i) - J'(i)| \ge 0$ in the directions above. (Two minor typographical slips in intermediate displays—$(B^k J')(i) + \alpha^k c$ on line 410 of Proposition 3.3 and missing $\max_{j \in \mathcal{S}}$ on line 478 of Proposition 3.5—also do not affect their conclusions.)

### 2. Non-Dividing Batch Sizes in Theorem 3.6

- **Source location**: `mini_batch_operator.tex`, Section III-B2, Theorem 3.6 (lines 488–547; in particular Eq. (23) and the claim $\mathcal{M}_m(i) \subseteq \mathcal{M}_{m'}(i)$ on line 514).
- **Note**: Theorem 3.6 asserts that if $J : \mathcal{S} \to \mathbb{R}$ satisfies $J(i) \le (TJ)(i) \le J^*(i)$ for all $i \in \mathcal{S}$, then for *any* integers $1 \le m' \le m \le n$,
  $$(B_m^k J)(i) \le (B_{m'}^k J)(i) \le J^*(i), \quad \forall i \in \mathcal{S},\; k = 1, 2, \dots$$
  The proof asserts on line 514 that $1 \le m' \le m \le n$ implies $\mathcal{M}_m(i) \subseteq \mathcal{M}_{m'}(i)$ for all $i \in \mathcal{S}$. By Eq. (10), $\mathcal{M}_m(i) = \{1, \dots, m \lfloor (i - 1) / m \rfloor\}$. Across all $1 \le m' \le m$ and $n \ge 1$, the inclusion $\mathcal{M}_m(i) \subseteq \mathcal{M}_{m'}(i)$ holds for every $i \in \mathcal{S}$ if and only if **$m' \mid m$ or $n \le m$** (proved as an exact equivalence in `MiniBatchOperator.lean`, `updatedSet_subset_updatedSet_iff`). Whenever $1 \le m' < m < n$ and $m' \nmid m$, taking $i = m + 1 \in \mathcal{S}$ gives $m \in \mathcal{M}_m(m + 1)$ while $m \notin \mathcal{M}_{m'}(m + 1)$.
- **Compiling Lean counterexample**: In `Papers/arxiv_2110_02901/ConvergenceAndComparison.lean`, `Papers.arxiv_2110_02901.exists_miniBatchOp_comparison_counterexample` constructs a four-state deterministic MDP ($n = 4$, $m' = 2$, $m = 3$, single control, $\alpha = 1/2 \in (0, 1)$, $g \equiv 0$, $J \equiv -1$, transitions $1 \mapsto 1$, $2 \mapsto 2$, $3 \mapsto 4$, $4 \mapsto 3$). Every standing and local hypothesis holds ($J^* \equiv 0$ and $J(i) = -1 \le -1/2 = (TJ)(i) \le 0 = J^*(i)$ for all $i$), yet at state $4$ for $k = 1$:
  - $\mathcal{M}_3(3) = \emptyset \implies (B_3 J)(3) = -\frac{1}{2}$, and $\mathcal{M}_3(4) = \{1, 2, 3\} \ni 3 \implies (B_3 J)(4) = \frac{1}{2}(B_3 J)(3) = -\frac{1}{4}$;
  - $\mathcal{M}_2(4) = \{1, 2\} \not\ni 3 \implies (B_2 J)(4) = \frac{1}{2}J(3) = -\frac{1}{2}$.
Hence $(B_2^1 J)(4) = -\frac{1}{2} < -\frac{1}{4} = (B_3^1 J)(4)$, violating Eq. (23).
- **Amended statements and downstream impact**: Adding the sharp condition $m' \mid m \lor m = n$ (for $1 \le m' \le m \le n$) restores the full conclusion for all $i \in \mathcal{S}$ and $k \ge 1$ (`iterate_miniBatchOp_le_of_dvd`, `iterate_miniBatchOp_le_of_dvd_of_le_optCost`, and `iterate_policyMiniBatchOp_le_of_dvd` in `ConvergenceAndComparison.lean`). Moreover, **Corollary 6.1 remains completely valid for all $1 \le m \le n$ without any divisibility hypothesis** (`iterate_bellmanOp_le_miniBatchOp_le_gaussSeidelOp`), because comparing $B_n = T$ with $B_m$ satisfies $m = n$ on the larger batch size and comparing $B_m$ with $B_1 = F$ satisfies $1 \mid m$.

## Source & Attribution

- **Title**: *Parallel and Flexible Dynamic Programming via the Randomized Mini-Batch Operator*
- **Author(s)**: Matilde Gargiani, Andrea Martinelli, Max Ruts Martinez, John Lygeros
- **Copyright**: Copyright © 2021 Matilde Gargiani, Andrea Martinelli, Max Ruts Martinez, John Lygeros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02901 (`arXiv:2110.02901v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable theoretical definitions and theorems in Sections 2 and 3, together with the Modified Policy Iteration scheme (Algorithm 1) and its mini-batch variant (`MB-MPI`), are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2110_02901`.

- **Covered**: Finite-state discounted cost Markov decision processes $(\mathcal{S}, \mathcal{U}, P, g, \alpha)$ with state-dependent nonempty admissible action subsets $\mathcal{U}(i) \subseteq \mathcal{U}$, discounted infinite-horizon trajectory cost limits, Bellman operators $T_\mu$ and $T$, Gauss-Seidel operators $F_\mu$ and $F$, randomized mini-batch operators $B_m$ and $B_{\mu, m}$ (both in ascending order and under arbitrary per-iteration state permutations), monotonicity, repaired shift bounds, $\alpha$-contractivity in $\|\cdot\|_\infty$, fixed-point characterization, convergence of mini-batch value iteration and modified policy iteration, repaired batch-size comparison under divisibility/endpoint conditions, and the Bellman/mini-batch/Gauss-Seidel sandwich inequality.
- **Outside formal proof scope**: Section 4 reports empirical GPU runtime experiments on OpenAI Gym environments; its timing benchmarks are not formal mathematical claims, though a concrete four-state stochastic grid-world MDP is formalized to witness joint satisfiability of all main hypotheses.
- **Source discrepancies**: Two statements in the preprint require amended hypotheses or inequalities (exact shift equivariance in Lemma 3.2 and batch-size comparison for non-dividing batch sizes in Theorem 3.6). Both are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Overview

| Module | Source Section | Key Declarations (`Papers.arxiv_2110_02901`) |
|:--- |:--- |:--- |
| [MDPBackground.lean](Papers/arxiv_2110_02901/MDPBackground.lean) | Section 2 | `AdmissiblePolicy`, `policyBellmanOp`, `bellmanOp`, `policyCost`, `optCost`, `finiteHorizonCost`, `tendsto_finiteHorizonCost_policyCost`, `exists_policyCost_eq_optCost`, `optCost_eq_inf'_policyCost`, `gaussSeidelSet`, `gaussSeidelOp`, `policyGaussSeidelOp` |
| [MiniBatchOperator.lean](Papers/arxiv_2110_02901/MiniBatchOperator.lean) | Section 3.1 | `updatedSet`, `mem_updatedSet_oneBased_iff`, `updatedSet_subset_updatedSet_iff`, `miniBatchOp`, `policyMiniBatchOp`, `miniBatchOp_self`, `miniBatchOp_one`, `permMiniBatchOp`, `reindexedMiniBatchSeq` |
| [ConvergenceAndComparison.lean](Papers/arxiv_2110_02901/ConvergenceAndComparison.lean) | Section 3.2 | `iterate_miniBatchOp_mono`, `iterate_miniBatchOp_add_const_le`, `exists_miniBatchOp_add_const_ne`, `max_abs_iterate_miniBatchOp_sub_le`, `contractingWith_miniBatchOp`, `miniBatchOp_optCost`, `eq_optCost_of_miniBatchOp_eq`, `tendsto_iterate_miniBatchOp_optCost`, `tendsto_reindexedMiniBatchSeq_optCost`, `iterate_miniBatchOp_le_of_dvd`, `exists_miniBatchOp_comparison_counterexample`, `iterate_bellmanOp_le_miniBatchOp_le_gaussSeidelOp` |
| [ModifiedPolicyIterationAndWitnesses.lean](Papers/arxiv_2110_02901/ModifiedPolicyIterationAndWitnesses.lean) | Section 2.3 & Section 4 | `miniBatchMPIStep`, `miniBatchMPI`, `miniBatchMPI_monotone_and_sandwiched`, `tendsto_miniBatchMPI_optCost`, `tendsto_miniBatchMPI_policyCost`, `exists_optimal_miniBatchMPI`, `gridWorldP`, `gridWorld_subharmonic_zero`, `gridWorld_miniBatchMPI_converges` |

## Statement-to-Declaration Correspondence

| Paper Item (`mini_batch_operator.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Eq. (1)–(5): MDP cost, Bellman equations | `finiteHorizonCost`, `tendsto_finiteHorizonCost_policyCost`, `policyBellmanOp_policyCost`, `bellmanOp_optCost`, `exists_policyCost_eq_optCost`, `optCost_eq_inf'_policyCost` | Formalized |
| Eq. (6)–(9): Bellman operators $T_\mu, T$ & convergence | `policyBellmanOp`, `bellmanOp`, `contractingWith_bellmanOp`, `tendsto_iterate_policyBellmanOp_policyCost`, `tendsto_iterate_bellmanOp_optCost` | Formalized |
| Algorithm 1: Modified Policy Iteration & MB-MPI | `bellmanMPI`, `gaussSeidelMPI`, `miniBatchMPI`, `tendsto_miniBatchMPI_optCost`, `exists_optimal_miniBatchMPI` | Formalized |
| Section 2.4: Gauss-Seidel operators $F_\mu, F$ | `gaussSeidelSet`, `gaussSeidelOp`, `policyGaussSeidelOp`, `contractingWith_gaussSeidelOp`, `tendsto_iterate_gaussSeidelOp_optCost` | Formalized |
| Eq. (10)–(12): $\mathcal{M}_m(i)$, $B_m$, $B_{\mu, m}$, & $m \in \{1, n\}$ | `updatedSet`, `miniBatchOp`, `policyMiniBatchOp`, `miniBatchOp_self`, `miniBatchOp_one`, `policyMiniBatchOp_self`, `policyMiniBatchOp_one`, `permMiniBatchOp`, `reindexedMiniBatchSeq` | Formalized |
| Lemma 3.1: Monotonicity of $B^k, B_\mu^k$ | `miniBatchOp_mono`, `iterate_miniBatchOp_mono`, `policyMiniBatchOp_mono`, `iterate_policyMiniBatchOp_mono` | Formalized |
| Lemma 3.2: Shift property of $B^k, B_\mu^k$ | `iterate_miniBatchOp_add_const_le`, `sub_const_le_iterate_miniBatchOp`, `add_const_pow_le_miniBatchOp`, `iterate_miniBatchOp_of_le_add_const`, `exists_miniBatchOp_add_const_ne` | Repaired (see `## Formalization Notes`) |
| Proposition 3.3: $\alpha$-contractivity in $\|\cdot\|_\infty$ | `norm_iterate_miniBatchOp_sub_le`, `max_abs_iterate_miniBatchOp_sub_le`, `contractingWith_miniBatchOp`, `max_abs_iterate_policyMiniBatchOp_sub_le`, `contractingWith_policyMiniBatchOp` | Formalized |
| Lemma 3.4: Existence & uniqueness of fixed points | `miniBatchOp_optCost`, `eq_optCost_of_miniBatchOp_eq`, `existsUnique_fixedPt_miniBatchOp`, `policyMiniBatchOp_policyCost`, `existsUnique_fixedPt_policyMiniBatchOp` | Formalized |
| Proposition 3.5: Convergence of $B^k J, B_\mu^k J$ | `tendsto_iterate_miniBatchOp_optCost`, `tendsto_iterate_miniBatchOp_optCost_apply`, `tendsto_iterate_policyMiniBatchOp_policyCost`, `tendsto_reindexedMiniBatchSeq_optCost` | Formalized |
| Theorem 3.6: Batch-size comparison for $B_m^k J$ | `iterate_miniBatchOp_le_of_dvd`, `iterate_miniBatchOp_le_of_dvd_of_le_optCost`, `iterate_policyMiniBatchOp_le_of_dvd`, `exists_miniBatchOp_comparison_counterexample` | Repaired (see `## Formalization Notes`) |
| Corollary 6.1: $T^k J \le B_m^k J \le F^k J \le J^*$ | `iterate_bellmanOp_le_miniBatchOp_le_gaussSeidelOp`, `iterate_bellmanOp_le_miniBatchOp_le_gaussSeidelOp_of_le_optCost`, `iterate_policyBellmanOp_le_miniBatchOp_le_gaussSeidelOp` | Formalized |
