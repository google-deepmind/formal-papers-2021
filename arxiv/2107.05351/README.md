# Optimality-Based Clustering: An Inverse Optimization Approach (`arXiv:2107.05351v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of **Zahed Shahmoradi** and **Taewoo Lee**, *Optimality-Based Clustering: An Inverse Optimization Approach* (`arXiv:2107.05351v3`; published in *Operations Research Letters*, DOI `10.1016/j.orl.2021.12.012`), from the compiled source paper.

Every theorem is proved in **Lean under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. All declarations in this formalization live inside `namespace Papers.arxiv_2107_05351.OptimalityClustering`.

## Formalization Notes

The notes below record compiled-source statement discrepancies identified during formalization of Zahed Shahmoradi and Taewoo Lee, *Optimality-Based Clustering: An Inverse Optimization Approach* (`arXiv:2107.05351v3`; DOI `10.1016/j.orl.2021.12.012`), based on the compiled LaTeX source. Every discrepancy is accompanied by a machine-checked counterexample in [`Errata.lean`](Papers/arxiv_2107_05351/Errata.lean) satisfying all standing well-posedness assumptions (`ClusteringProblem.IsWellPosed`) and a formal repair in the main modules (`Papers.arxiv_2107_05351.OptimalityClustering`).

---

### 1. Minimax vs. Joint Minimization in KKT Reformulation (Eq. (4))

- **Source location**: Section 3.1, Eq. (4).
- **Note**: Model `SC(K, L)` (Eq. (3)) minimizes the worst-case instability over optimal sets $\mathcal{X}^{k*}(\mathbf{c}^\ell)$, i.e., $\min_{(\mathbf{c}^\ell, \mathcal{G}^\ell)} \max_{\ell, k \in \mathcal{G}^\ell} \sup_{\mathbf{x}^k \in \mathcal{X}^{k*}(\mathbf{c}^\ell)} d(\hat{\mathbf{x}}^k, \mathbf{x}^k)$. When rewriting $\mathbf{x}^k \in \mathcal{X}^{k*}(\mathbf{c}^\ell)$ via KKT conditions in Eq. (4), the paper minimizes *jointly* over $\{(\mathbf{c}^\ell, \mathcal{G}^\ell)\}$ and $\{(\mathbf{x}^k, \mathbf{y}^k)\}$. Whenever $\mathcal{X}^{k*}(\mathbf{c}^\ell)$ is not a singleton, joint minimization can select the *closest* optimal solution $\mathbf{x}^k$ to $\hat{\mathbf{x}}^k$ rather than the *farthest* one, yielding a strictly smaller objective value than `SC`.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2107_05351.OptimalityClustering.eqStabClustCEProblem` (one decision maker on $[0, 1]^2$, $L = 1$, observed point $\hat{\mathbf{x}}^0 = (1/2, 1)$), proved well-posed in `eqStabClustCEProblem_isWellPosed`. Theorem `eq_StabClust_literal_counterexample` proves for $\ell^1$ distance that `scLiteralKKTOptVal eqStabClustCEProblem 1 = 0` (witnessed by $\mathbf{c} = (0, -1)$, $\mathbf{x}^0 = (1/2, 1)$), whereas `1 / 2 ≤ scOptVal eqStabClustCEProblem 1`.
- **Formal repair (`Models.lean`)**: `Papers.arxiv_2107_05351.OptimalityClustering.scKKTWorstObj` takes the supremum of `scKKTObj` over all KKT-feasible pairs $(\mathbf{x}, \mathbf{y})$ matching $(\mathcal{G}, \mathbf{c})$, and `Papers.arxiv_2107_05351.OptimalityClustering.scKKTWorstObj_eq_scObj` establishes exact equality with `scObj`.

---

### 2. Cluster-Dependent Active Subset in Common-DMP Structure (Corollary 3)

- **Source location**: Section 4, Corollary 3, and proof in Appendix C.
- **Note**: The literal statement of Corollary 3 asserts a *single* cluster-independent active constraint index set $\mathcal{I}^* \subseteq \mathcal{I}$ of cardinality $n$ such that $\mathbf{c}^{\ell*} \in \mathrm{cone}_+(\{\mathbf{a}^i\}_{i \in \mathcal{I}^*})$ for every $\ell \in \mathcal{L}$. However, the proof in Appendix C constructs a *cluster-dependent* active set $\mathcal{I}^{\ell*} = \{i \in \mathcal{I} \mid {\mathbf{a}^i}' \bar{\mathbf{x}}^{q^*_\ell} = b_i\}$ for each cluster $\ell \in \mathcal{L}$. When distinct clusters concentrate near different vertices of a common polyhedron, no single size-$n$ subset can support all cluster cost vectors simultaneously.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2107_05351.OptimalityClustering.sameBoxProblem` (`[0, 1]^2`, $K = L = 2$, $\hat{\mathbf{x}}^0 = (1, 0)$, $\hat{\mathbf{x}}^1 = (0, 1)$), proved well-posed in `sameBoxProblem_isWellPosed`. Theorem `corollary_same_constraints_literal_counterexample` proves that for every $1 \le p$, `scOptVal sameBoxProblem p = 0` forces $\mathbf{c}^{\ell_0}$ and $\mathbf{c}^{\ell_1}$ into opposite-sign coordinate quadrants, so any subset $I \subseteq \mathrm{Fin}\ 4$ containing both in its strict conic hull must contain all four box constraints (`4 ≤ I.card ≠ 2`).
- **Formal repair (`SolutionStructure.lean`)**: `Papers.arxiv_2107_05351.OptimalityClustering.corollary_same_constraints` returns a cluster-indexed family `I : L → Finset m₀` of size-$n$ linearly independent active subsets with $\mathbf{c}^\ell \in \mathrm{cone}_+(\{\mathbf{a}^i\}_{i \in I(\ell)})$ for each $\ell \in \mathcal{L}$.

---

### 3. Binary Constraint-Selector Dimension (Eq. (7k))

- **Source location**: Section 4.1, Eq. (7k).
- **Note**: Constraint (7k) states $\mathbf{v}^k \in \{0, 1\}^n$ instead of $\mathbf{v}^k \in \{0, 1\}^{m_k}$, even though `v^k_i` indexes the $m_k$ constraints $i \in \mathcal{I}^k = \{1, \ldots, m_k\}$ in Eqs. (7c)–(7e). Under the paper's standing assumption that each $\mathcal{X}^k$ is bounded, full-dimensional, and irredundant (Section 2.2), any nonempty polytope in $\mathbb{R}^n$ ($n \ge 1$) requires at least $n + 1$ facets, so $m_k \ge n + 1 > n$ always holds.
- **Formal separation (`Errata.lean`)**: Theorems `Papers.arxiv_2107_05351.OptimalityClustering.scLB_constraint_dim_mismatch` (via `DecisionProblem.IsWellPosed.card_add_one_le_rows`) and `Papers.arxiv_2107_05351.OptimalityClustering.example1_constraint_dim_mismatch` (`Fintype.card (Fin 2) < Fintype.card (Fin 4)`).
- **Formal repair (`MIPFormulations.lean`)**: `IsMIPLBFeasible` and `IsMIPUBFeasible` type `v : (k : K) → m k → Bool`.

---

### 4. Exactness Conditions in `SC-LB` and Active-Row Linear Independence in `SC-UB` (Proposition 4(ii), Eq. (8), Proposition 5)

- **Source location**: Sections 4.1–4.2 (Proposition 4, Eq. (8), Proposition 5), and proofs in Appendix C.

There are two distinct issues in the literal strict-conic criteria:

1. **Pooled vs. per-decision-maker strict conic membership (Proposition 4(ii))**:
   - **Note**: Proposition 4(ii) assumes $\tilde{\mathbf{c}}^\ell \in \mathrm{cone}_+(\{\mathbf{a}^{ki}\}_{i,k : \tilde{v}^k_i = 1,\, \tilde{u}_{k\ell} = 1})$, pooling active rows across all decision makers $k$ assigned to cluster $\ell$. Yet the proof in Appendix C invokes $\mathbf{c}^{\ell*} \in \mathrm{cone}_+(\{\mathbf{a}^{ki}\}_{i \in \tilde{\mathcal{I}}_k})$ for *each individual* $k \in \mathcal{G}^{\ell*}$. When decision makers have different constraint matrices $\mathbf{A}^k$, a single vector can lie in the pooled strict conic hull without lying in every individual decision maker's active strict conic hull, leaving an optimal face $\mathcal{X}^{k*}(\mathbf{c}^{\ell*})$ of positive dimension.
   - **Counterexample (`Errata.lean`)**: `Papers.arxiv_2107_05351.OptimalityClustering.pooledConeCEProblem` (well-posed 2D two-DM single-cluster instance on $[0, 1]^2$ and $[0, 1] \times [-1, 0]$ with $\hat{\mathbf{x}}^0 = \hat{\mathbf{x}}^1 = (0, 0)$). Because $n = 2 \le 3$, per-$k$ active-row linear independence holds automatically; nevertheless, theorem `prop4_pooled_cone_literal_counterexample` proves that for every sufficient big-$M$ triple `(M₁, M₂, M₃)`, there exists an optimal `SC-LB` solution with $\mathbf{c}^0 = (1, 0)$ satisfying `IsPooledStrictConic` and achieving `mipLBOptVal = 0 < 1 ≤ scOptVal`.

2. **Omitted per-DM active-row linear independence for $n \ge 4$ (Proposition 4(ii), Eq. (8), Proposition 5)**:
   - **Note**: Constraints (7d)–(7e) select $n$ active constraints at $\mathbf{x}^k$, and Eq. (8c) enforces $\lambda^k_i \ge v^k_i \hat\alpha > 0$. However, when $n \ge 4$, $n$ active facets meeting at a vertex of an irredundant full-dimensional polytope can be *linearly dependent* (rank $< n$), allowing both per-$k$ strict conic multipliers $\lambda^k_i > 0$ on those $n$ rows and a non-singleton optimal face $\mathcal{X}^{k*}(\mathbf{c}^\ell)$ containing points far from $\hat{\mathbf{x}}^k$. Consequently, neither per-$k$ strict conic membership alone in Proposition 4(ii) nor the literal constraints of Eq. (8) guarantee $\rho^* \le \beta^*$ in dimensions $n \ge 4$. Conversely, in dimensions $n \le 3$, irredundancy of $\mathrm{DMP}_k$ forces any $n$ active rows at a feasible point to be linearly independent (`linearIndependent_of_irredundant_active_card_le_three`), so the literal formulation suffices whenever $n \le 3$.
   - **Counterexample (`Errata.lean`)**: `Papers.arxiv_2107_05351.OptimalityClustering.depPolytopeDM` and `depPolytopeProblem`, modeling the well-posed 4D polytope $\{|x_0| \le x_2,\ |x_1| \le x_2,\ x_2 \le 1,\ 0 \le x_3 \le 1\}$ with observed point $\hat{\mathbf{x}}^0 = (0, 0, 0, 1/2)$ (`depPolytopeProblem_isWellPosed`). At the apex $(0, 0, 0, 1/2)$, the four pyramidal facets $\{0, 1, 2, 3\}$ are all active, linearly dependent of rank $3$, and support strictly positive conic multipliers $(1/2, 1/2, 1/2, 1/2)$ for $\mathbf{c}^0 = (0, 0, 1, 0)$, leaving $x_3 \in [0, 1]$ free. Theorem `depPolytope_literal_counterexample` proves for all sufficient `(M₁, M₂, M₃)` and all `0 < α ≤ 1 / 2` that this solution is simultaneously optimal for `SC-LB`, per-$k$ strictly conic, `IsPooledStrictConic`, and feasible for literal `SC-UB`, while `mipLBOptVal = mipUBLiteralOptVal = 0 < 1 / 2 ≤ scOptVal`.

- **Formal repairs (`MIPFormulations.lean`, `MIPBounds.lean`)**:
  - `scOptVal_le_mipObj_of_strictConic_linearIndep` and `proposition_strict_MIP_eq` require both per-$k$ strict conic membership (`∀ ℓ k, u k ℓ = true → c ℓ ∈ strictConicHull ℝ (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1)`) and per-$k$ active-row linear independence (`∀ k, LinearIndependent ℝ (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1)`).
  - `IsMIPUBFeasible` adds per-$k$ active-row linear independence on top of `IsMIPUBLiteralFeasible`, yielding `proposition_strict_MIP_ub`.
  - `proposition_strict_MIP_eq_of_card_le_three` and `proposition_strict_MIP_ub_literal_of_card_le_three` establish that the active-row linear-independence condition holds automatically whenever `Fintype.card n ≤ 3`, so the literal `n`-row-count formulation of `SC-UB` (`IsMIPUBLiteralFeasible`) is valid as an upper bound (without extra linear-independence constraints) in dimensions $n \le 3$.

## Source & Attribution

- **Title**: *Optimality-Based Clustering: An Inverse Optimization Approach*
- **Author(s)**: Zahed Shahmoradi, Taewoo Lee
- **Copyright**: Copyright © 2021 Zahed Shahmoradi, Taewoo Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.05351 (`arXiv:2107.05351v3`); DOI: https://doi.org/10.1016/j.orl.2021.12.012; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered (Sections 2–4, Appendix A, and Appendix C)**:
  - Decision-making problems (`DMP_k(c)`), well-posedness (boundedness, irredundancy, and row-$L^1$ normalization), $\ell^p$ distances, the $L^1$ unit sphere, and binary $L^1$ unit-sphere linearization.
  - Centroid clustering, the initial optimality-based clustering formulation, pointwise and cluster instability, the stability-driven clustering model `SC(K, L)`, its KKT minimax reformulation, illustrative Example 1, two-stage heuristics (`CI(K, L)` and `IC(K, L)`), and worst-case stability comparisons (`models_compare`).
  - Corner-point and active-cone solution structure (`theorem_corner_point`), common-DMP strict conic structure (`corollary_same_constraints`), the mixed-integer lower- and upper-bound formulations `SC-LB` and `SC-UB`, compactness-based attainment, exactness theorems (`proposition_strict_MIP_lb`, `proposition_strict_MIP_eq`, `proposition_strict_MIP_ub`), automatic per-$k$ active-row linear independence under irredundancy for dimension `n ≤ 3`, and existence of sufficiently small `\hat\alpha > 0` for exact `SC-UB` feasibility in common-DMP instances.
  - Appendix A stopping criterion (`SC-LB = SC-UB` certificate and safety of `SC-UB` whenever bounds differ) and clusterwise single-cluster (`Unit`) warm-start composition.
  - Well-posed counterexamples in [`Errata.lean`](Papers/arxiv_2107_05351/Errata.lean) establishing the necessity of each statement repair documented in `## Formalization Notes`.
- **Outside formal scope**:
  - Section 5 and Appendix B empirical numerical experiments, Gurobi solver timings, random synthetic tables, and NHANES food-preference datasets.
  - Uncompiled `%`-commented draft blocks in the source LaTeX.
- **Feasibility note for `SC-UB`**: Strict-conic upper-bound feasibility requires a sufficiently small margin parameter `\hat\alpha > 0` (`exists_pos_alpha_mipUB_exact_of_same_constraints`); taking `\alpha` too large renders `SC-UB` infeasible even on well-posed unit-box instances (`unitBox_mipUB_infeasible_of_half_lt_alpha` for `\alpha > 1 / 2`).

## Section-to-Module Map

All paper declarations below are scoped inside `Papers.arxiv_2107_05351.OptimalityClustering`:

| Paper section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| Supporting free-variable LP & polyhedral extreme-basis theory | [`PaperLib.Optimization.LinearProgramming.FreeVariableDuality`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/LinearProgramming/FreeVariableDuality.lean) | `freeIneq_weak_duality`, `exists_isFreeIneqPrimalOptimal_and_isFreeIneqDualOptimal_of_feasible`, `exists_isExtreme_and_isMaxOn_freeIneqOptSet_of_convexOn`, `exists_basis_active_and_dual_of_mem_extremePoints_optSet`, `strictConicHull`, `freeIneqOptSet_eq_singleton_of_strictConicHull_basis`, `card_add_one_le_rows_of_nonempty_isBounded` |
| Sec. 2 (`DMP_k`, Eq. (1)) | [`Defs.lean`](Papers/arxiv_2107_05351/Defs.lean) | `DecisionProblem`, `ClusteringProblem`, `DecisionProblem.IsWellPosed`, `ClusteringProblem.IsWellPosed`, `lpDist`, `unitSphereL1`, `conicHull`, `IsClusterPartition`, `IsL1Decomp` |
| Sec. 2–3 (Example 1, Eqs. (2)–(6), Prop. 1) | [`Models.lean`](Papers/arxiv_2107_05351/Models.lean) | `centroidClusteringObj`, `IsOptClustFeasible`, `optClustObj`, `pointInstability`, `clusterInstability`, `IsSCFeasible`, `scObj`, `scOptVal`, `IsOptimalSC`, `exists_isOptimalSC`, `IsSCKKTFeasible`, `scKKTWorstObj_eq_scObj`, `example1Problem`, `IsCIClustering`, `IsICClustering`, `models_compare` |
| Sec. 4 & App. C (Thm. 2, Cor. 3) | [`SolutionStructure.lean`](Papers/arxiv_2107_05351/SolutionStructure.lean) | `scKKTObj_eq_scObj_of_forall_eq_pointInstability`, `theorem_corner_point`, `corollary_same_constraints`, `sameBoxProblem`, `example1_corner_point_witness`, `sameBox_same_constraints_witness` |
| Sec. 4.1–4.2 & App. A (Eqs. (7)–(8), App. A) | [`MIPFormulations.lean`](Papers/arxiv_2107_05351/MIPFormulations.lean) | `IsSufficientBigM`, `exists_isSufficientBigM`, `mipObj`, `IsMIPLBFeasible`, `mipLBOptVal`, `IsOptimalMIPLB`, `IsPooledStrictConic`, `IsMIPUBLiteralFeasible`, `IsMIPUBFeasible`, `mipUBOptVal`, `IsOptimalMIPUB`, `ClusteringProblem.subproblem` |
| Sec. 4.1–4.2 & App. C (Props. 4–5) | [`MIPBounds.lean`](Papers/arxiv_2107_05351/MIPBounds.lean) | `proposition_strict_MIP_lb`, `IsOptimalMIPLB.mipObj_le_scOptVal`, `exists_isOptimalMIPLB`, `scOptVal_le_mipObj_of_strictConic_linearIndep`, `proposition_strict_MIP_eq`, `linearIndependent_of_irredundant_active_card_le_three`, `proposition_strict_MIP_eq_of_card_le_three`, `exists_isOptimalMIPUB`, `proposition_strict_MIP_ub`, `proposition_strict_MIP_ub_literal_of_card_le_three`, `exists_pos_alpha_mipUB_exact_of_same_constraints` |
| App. A & non-vacuity witnesses | [`SolutionApproaches.lean`](Papers/arxiv_2107_05351/SolutionApproaches.lean) | `scOptVal_le_mipObj_of_isMIPUBFeasible`, `scOpt_eq_of_mipLBOpt_eq_mipUBOpt`, `isMIPLBFeasible_of_clusterwise`, `isMIPUBFeasible_of_clusterwise`, `exists_clusterwise_isMIPLBFeasible_of_partition`, `example1_sufficientBigM`, `sameBox_mipExact_witness`, `sameBox_mipSandwich_witness`, `unitBox_mipUB_infeasible_of_half_lt_alpha` |
| Compiled-source discrepancy counterexamples | [`Errata.lean`](Papers/arxiv_2107_05351/Errata.lean) | `eq_StabClust_literal_counterexample`, `corollary_same_constraints_literal_counterexample`, `scLB_constraint_dim_mismatch`, `prop4_pooled_cone_literal_counterexample`, `depPolytope_literal_counterexample` |
| Umbrella export | [`../arxiv_2107_05351.lean`](Papers/arxiv_2107_05351/) | Public re-export of all seven paper modules |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2107_05351
lake exe axioms --module Papers.arxiv_2107_05351
```
