# Traversing the Local Polytopes of ReLU Neural Networks (`arXiv:2111.08922v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three minor discrepancies identified while formalizing compiled `main.tex` (`arXiv:2111.08922v2`) in Lean 4, together with compiling counterexamples and amended formulations.

### 1. Prefix Recomputation in Algorithm 3 (``, `main.tex:417`)

- **Source statement**: In `HIERARCHICAL_TRAVERSE(x, l)` (`main.tex:417`), at every recursive call `HIERARCHICAL_TRAVERSE(x̂, l + 1)` (`main.tex:449`) with `x̂ ∈ R_{\hat{c}} ∩ B^{l-1}`, line 417 recomputes the full code `c` of `x̂` via the point encoder `C(x̂)` (`eq:polytope_encoding_l`) and then reads `c^{1:l}` on line 424.
- **Note**: Because the point encoder `C(·)` tie-breaks zero pre-activations `0 ≤ ŵ^T x + b̂` to bit `1` (`true`), any witness `x̂` lying on the shared boundary between a level-$l$ polytope with bit `0` and its neighbor with bit `1` is re-encoded with prefix bit `1` instead of retaining the caller's active prefix `p^{1:l}`. Consequently, all level-$(l+1)$ sub-polytopes inside the level-$l$ polytope with bit `0` are skipped whenever the witness point lies on that shared boundary.
- **Counterexample and formalization**:
  - `literalAlgo3Traverse` and `exists_literalAlgo3_misses_nonempty_polytope` in [`PolytopeTraversal.lean`](Papers/arxiv_2111_08922/PolytopeTraversal.lean) exhibit a 2-hidden-layer network on $\mathbb{R}$ ($P = 1, L = 2$, $W^{(1)} = [1], b^{(1)} = [-1]$, $W^{(2)} = [1], b^{(2)} = [0]$, $W^{(3)} = [1], b^{(3)} = [0]$) on $B = [1, 2]$ starting at $x_0 = 1$: the level-2 polytope $c = ([0], [1])$ contains $x = 1 \in B$, yet $c \notin \mathrm{literalAlgo3Traverse}$.
  - Passing the caller's active prefix `p` directly into the recursive call (`algo3HierarchicalTraverse`, `algo3_covers_all_nonempty`) restores Theorem 2 (``).

### 2. Threshold Sign in Binary Counterfactual Constraint (``, `main.tex:520`)

- **Source statement**: For binary classification with log-odds threshold $\gamma$ (class $1$ when $(\hat{w}^o)^T x + \hat{b}^o > \gamma$ and class $0$ otherwise) and initial predicted class $\hat{y}_0 \in \{0, 1\}$, equation `(15)` (``, `main.tex:520`) writes the counterfactual constraint as
  $$(-1)^{\hat{y}_0}\bigl((\hat{w}^o)^T x + \hat{b}^o\bigr) > \gamma.$$
- **Note**: When $\hat{y}_0 = 1$ and $\gamma \neq 0$, multiplying both sides of $(\hat{w}^o)^T x + \hat{b}^o < \gamma$ by $-1$ yields $-(\hat{w}^o)^T x - \hat{b}^o > -\gamma$, not $> \gamma$. Thus `(15)` shifts the decision threshold from $\gamma$ to $-\gamma$ whenever $\hat{y}_0 = 1$ and $\gamma \neq 0$ (agreeing with class flipping only when $\hat{y}_0 = 0$ or $\gamma = 0$).
- **Counterexample and formalization**:
  - `exists_binary_boundary_proj_erratum` in [`CounterfactualGeneration.lean`](Papers/arxiv_2111_08922/CounterfactualGeneration.lean) constructs 1D counterexamples for $\hat{y}_0 = 1$: for $\gamma = 1$, $x = 1/2$ flips class ($1/2 < 1$) yet fails $-x > 1$; for $\gamma = -1$, $x = 1/2$ satisfies $-1/2 > -1$ without flipping class ($1/2 > -1$).
  - `repairedBinaryCounterfactualSet` in [`CounterfactualGeneration.lean`](Papers/arxiv_2111_08922/CounterfactualGeneration.lean) uses the sign-consistent condition `if ŷ₀ then localAffineScalar d θ h1 c x < γ else γ < localAffineScalar d θ h1 c x` and proves its convexity (`convex_repairedBinaryCounterfactualSet`).

### 3. Boundary-Touching Polytopes in Local Monotonicity Verification (`main.tex:555`)

- **Source statement**: Section 5.3 (`main.tex:555`) states that after traversing all local polytopes intersecting a bounded convex domain $B$, *"if the local models are all monotonically increasing or all monotonically decreasing, the network is monotonic on the checked domain. If there is a disagreement in the direction, the network is not monotonic."*
- **Note**: The sufficiency direction holds: if every polytope intersecting $B$ has a nonnegative (respectively nonpositive) slope in coordinate $j$, then the network is monotone on $B$. However, the converse fails when a closed local polytope $R_c$ intersects $B$ only along a lower-dimensional boundary face containing no line segment parallel to coordinate $j$: the local affine weight $\hat{w}^o_{c,j}$ on $R_c$ can have the opposite sign without affecting monotonicity of the network restricted to $B$.
- **Counterexample and formalization**:
  - `exists_monotone_with_disagreeing_boundary_polytope` in [`VerificationApplications.lean`](Papers/arxiv_2111_08922/VerificationApplications.lean) constructs $f(x_0, x_1) = 2\,\mathrm{ReLU}(-x_0 - x_1) + \mathrm{ReLU}(x_0)$ on $B = [0, 1]^2$ starting at $x_0 = (0, 0)$: on $B$, $-x_0 - x_1 \le 0$ so $f(x_0, x_1) = x_0$ is monotone increasing in $x_0$ (`IsCoordMonotoneOn f B 0 true`), yet the code $c = (\mathrm{true}, \mathrm{true})$ intersects $B$ at $(0, 0)$ and has local weight $\hat{w}^o_{c, 0} = -1 < 0$.
  - `isCoordMonotoneOn_of_hierarchicalTraverse` formalizes the valid sufficiency theorem, and `isCoordMonotoneOn_iff_segment_slopes` gives an exact necessary and sufficient characterization restricted to polytopes containing two points of $B$ differing strictly in coordinate $j$.

## Source & Attribution

- **Title**: *Traversing the Local Polytopes of ReLU Neural Networks: A Unified Approach for Network Verification*
- **Author(s)**: Shaojie Xu, Joel Vaughan, Jie Chen, Aijun Zhang, Agus Sudjianto
- **Copyright**: Copyright © 2021 Shaojie Xu, Joel Vaughan, Jie Chen, Aijun Zhang, Agus Sudjianto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08922 (`arXiv:2111.08922v2`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all mathematical definitions, algorithms, lemmas, propositions, and theorems in Sections 2–5 and the Appendix of `arXiv:2111.08922v2`. Section 6 (*Case Studies*) reports empirical Python/SciPy benchmarks on ACAS Xu and MNIST and is outside the scope of formal proof.
- **Statement notes**: Three minor statement/algorithm discrepancies in the preprint (prefix propagation in Algorithm 3, the threshold sign for $\hat{y}_0 = 1$ in the binary counterfactual constraint, and boundary-touching polytopes in local monotonicity verification) are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Modules

- [`Papers/arxiv_2111_08922.lean`](Papers/arxiv_2111_08922/) (`Papers.arxiv_2111_08922`): Top-level module re-exporting all formalization files.
- [`Papers/arxiv_2111_08922/LocalPolytopes.lean`](Papers/arxiv_2111_08922/LocalPolytopes.lean) (Sections 2.1, 2.2, 3, and Appendix Lemma 1):
  - One-hidden-layer ReLU networks (`oneHiddenLayerNN`, `oneHiddenParams`, `oneHiddenLayerNN_eq_realize`), activation codes (`oneHiddenCode`, `oneHiddenCode_unique_of_strict`), local polytopes (`oneHiddenPolytope`), zero-masked local affine models (`oneHiddenLayerNN_eq_localLinear_of_mem`), boundary continuity (`oneHidden_localLinear_eq_on_inter`), and the equivalence with $L = 1$ multilayer networks (`oneHiddenCodeEquiv`, `oneHiddenPolytope_eq_localPolytope`).
  - Multilayer recursive effective weights and biases (`multilayer_eff_base`, `multilayer_eff_step`), nested local polytopes (`multilayer_localPolytope_step`), local linear readout (`multilayer_local_linear_model`), continuity across intersections (`multilayer_localLinear_eq_on_inter`), and global space partitioning (`iUnion_localPolytope_eq_univ`).
  - Redundant inequalities (`redundantIneq_of_flipped_empty`, duplicate-inequality sharpness `exists_redundant_not_flipped_empty`), boundary hyperplanes and one-adjacency (`IsConstraintBoundary`, `IsConstraintOneAdjacent`, `isConstraintBoundary_signedAffine_iff`, `isOneAdjacent_signedAffine_iff`), and non-adjacency across distinct level-1 parent polytopes (`exists_nonLevelOneAdjacent_boundary_sharing`).
- [`Papers/arxiv_2111_08922/PolytopeTraversal.lean`](Papers/arxiv_2111_08922/PolytopeTraversal.lean) (Sections 4.1, 4.2, 4.3, and Appendix Theorem 1):
  - Explicit FIFO queue and checked-set breadth-first traversal (`algo1Traverse`, `algo1Checked`), invariant proofs (`algo1_visited_subset_checked`, `algo1_checked_iff_visited_or_empty`, `algo1_neighbors_checked`), the Appendix simultaneous $K$-bit redundancy connectivity proof (`oneHiddenPolytope_union_subset_relaxed`, `oneHidden_exists_oneAdjacent_closer`), Theorem 1 (`algo1_covers_all_nonempty`, `algo1_point_coverage`), and $2^M$ cardinality bounds (`card_algo1Traverse_le`, `card_algo1Checked_le`).
  - Hyperplane pre-screening (`oneHiddenPrescreen`) and bounded BFS traversal (`algo1BoundedTraverse`, `algo1Bounded_covers_all_nonempty`, `algo1Hypercube_covers_all_nonempty`, `card_algo1BoundedTraverse_le`).
  - Prefix-passing hierarchical BFS traversal (`algo3HierarchicalTraverse`), Theorem 2 (`algo3_covers_all_nonempty`, `algo3_point_coverage`), and the Algorithm 3 prefix-recomputation counterexample (`exists_literalAlgo3_misses_nonempty_polytope`).
- [`Papers/arxiv_2111_08922/VerificationApplications.lean`](Papers/arxiv_2111_08922/VerificationApplications.lean) (Sections 5.1 and 5.3):
  - Continuous local adversarial range decomposition (`sSup_abs_scalarNet_sub_eq_max`, `sSup_scalarNet_eq_sup'_hierarchicalTraverse`, `sInf_scalarNet_eq_inf'_hierarchicalTraverse`, compact attainment `exists_isMaxOn_and_isMinOn_hierarchicalTraverse`), binary logistic attack equivalence (`isMaxOn_sigmoid_scalarNet_iff`, `isMinOn_sigmoid_scalarNet_iff`), and categorical softmax attack reformulation, local convexity, and global hierarchical traversal decomposition and attainment (`isMinOn_softmax_iff_isMaxOn_sum_exp`, `convexOn_local_multiclass_attack`, `sInf_softmax_eq_inf'_hierarchicalTraverse`, `exists_isMinOn_softmax_hierarchicalTraverse`).
  - Local coordinatewise monotonicity (`IsCoordMonotoneOn`, `isCoordMonotoneOn_sigmoid_iff`, `isCoordMonotoneOn_of_hierarchicalTraverse`, `isCoordMonotoneOn_iff_segment_slopes`, `exists_monotone_with_disagreeing_boundary_polytope`).
- [`Papers/arxiv_2111_08922/CounterfactualGeneration.lean`](Papers/arxiv_2111_08922/CounterfactualGeneration.lean) (Section 5.2 and Joint Witness):
  - Binary counterfactual threshold discrepancy and repaired convex formulation (`exists_binary_boundary_proj_erratum`, `repairedBinaryCounterfactualSet`, `convex_repairedBinaryCounterfactualSet`), categorical class region convexity (`convex_classRegion_inter_localPolytope`), $L_\infty \le L_p$ ball inclusion (`norm_sub_apply_le_piLp`, `piLp_ball_subset_linf_box`), dynamic shrinking-region BFS soundness (`dynamic_shrinking_bfs_covers`, `dynamic_hierarchical_shrinking_covers`), global $L_p$ counterfactual optimality and infimum-reduction theorems (`isMinOn_binaryCounterfactual_of_dynamicHierarchicalTraverse`, `sInf_binaryCounterfactual_eq_sInf_dynamicHierarchicalTraverse`, `isMinOn_multiclassCounterfactual_of_dynamicHierarchicalTraverse`, `sInf_multiclassCounterfactual_eq_sInf_dynamicHierarchicalTraverse`), and the joint Section 5 witness (`exists_joint_verification_witness`).
