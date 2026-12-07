# Efficient algorithm for approximating Nash equilibrium of distributed aggregative games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gehui Xu, Guanpu Chen, Hongsheng Qi, and Yiguang Hong, *Efficient algorithm for approximating Nash equilibrium of distributed aggregative games* (`arXiv:2108.12142v1`, `arXiv math.OC (2021)`, `eps_NE.tex`), inside `namespace Papers.arxiv_2108_12142` and exported via [`Papers/arxiv_2108_12142.lean`](Papers/arxiv_2108_12142/).

## Source & Attribution

- **Title**: *Efficient algorithm for approximating Nash equilibrium of distributed aggregative games*
- **Author(s)**: Gehui Xu, Guanpu Chen, Hongsheng Qi, Yiguang Hong
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2108.12142v1 (`arXiv:2108.12142v1`); arXiv math.OC (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, algorithms, appendices, and concrete game witnesses in this formalization are proved **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external axiomatized theorems.

- **Formalized mathematical scope**: Section 2 (game model, VI and Laplacian preliminaries, Standing Assumption 1, Nash–VI characterization), Section 3 and Appendix A (polyhedral strategy sets, approximate game, normal-vector stability, inscribed-polytope Hausdorff rate, Theorem 1), Section 4 and Appendices B–C (QP equivalence, Algorithm 1 invariance and ODE reformulation, equilibrium characterization, weighted quadratic Lyapunov certificate, global exponential convergence, global trajectory existence, perturbation bound, ultimate boundedness, and Theorem 2), and Section 5.1 (4-player Nash–Cournot ellipsoid ring game witness).
- **Out of theorem scope**: Section 5.2 empirical runtime benchmarks (`Tables 1–4`), numerical simulation plots (`Fig. 1–3`), and empirical complexity remarks (Remark 1 computational-timing commentary, while the Section 4 QP projection equivalence itself is formalized).
- **Statement discrepancies**: Five mathematical discrepancies identified in the source text are documented with compiling counterexamples on genuine domains and sharp repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv_2108_12142/`)

| Module | Source Coverage | Main Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2108_12142/Defs.lean) | Sections 2 & 4 (Game (1), Definitions 1–2, Equation (3), Assumption 1, gain condition, Algorithm 1 dynamics, perturbation term & error bound) | `piLpUpdate`, `aggTerm`, `aggPayoff`, `IsAggNashEquilibrium`, `IsAggEpsNashEquilibrium`, `aggPseudoGrad`, `aggExtendedMap`, `aggEllipsoid`, `IsAggGameAssumption`, `AggGainCondition`, `aggStepX`, `aggSystemRHS`, `aggAlgorithmRHS`, `aggPerturbationTerm`, `aggErrorBoundDelta` |
| [`Model.lean`](Papers/arxiv_2108_12142/Model.lean) | Section 2 (Lemmas 1–3) & Section 4 gain algebra | `aggExtendedMap_aggConsensusVec`, `vi_iff_hilbertProjection`, `vi_nonempty_and_isCompact`, `vi_subsingleton_of_stronglyMonotone`, `isWeightBalanced_iff_posSemidef_outLaplacian_add_transpose`, `isStronglyConnected_iff_rootMultiplicity_outLaplacian_zero_of_balanced`, `counterexample_lemma_p4_part2`, `isAggNashEquilibrium_iff_vi`, `existsUnique_isAggNashEquilibrium`, `aggUniqueNE`, `exists_aggGainCondition` |
| [`Approximation.lean`](Papers/arxiv_2108_12142/Approximation.lean) | Section 3 & Appendix A (Equations (4)–(5), Lemmas 4–5, Theorem 1) | `polyhedronStrategySet`, `existsUnique_approxGame_ne`, `counterexample_lemma_l1_degenerate`, `norm_unitNormal_sub_le_of_hausdorffDist_le`, `tendsto_unitNormal_of_hausdorffDist_tendsto`, `exists_inscribedPolytope_hausdorffDist_rate`, `exists_inscribedPolytope_tendsto_hausdorffDist`, `approxGameNE_isAggEpsNashEquilibrium_of_hausdorffDist`, `tendsto_approxGameNE_of_inscribedPolytopes`, `exists_inscribedPolytope_isAggEpsNashEquilibrium` |
| [`Algorithm.lean`](Papers/arxiv_2108_12142/Algorithm.lean) | Section 4 (QP projection equivalence, Algorithm 1, $(\boldsymbol{x}, \boldsymbol{\sigma})$ reformulation, Lemma 6) | `eq_hilbertProjection_iff_isMinOn_qp`, `eq_hilbertProjection_polyhedron_iff_isMinOn_qp`, `aggInvariantSet`, `mem_piLpStrategySet_of_hasDerivWithinAt_aggStepX`, `consensusMean_of_aggAlgorithmRHS`, `hasDerivWithinAt_aggAlgorithmRHS_iff_aggSystemRHS`, `hasDerivWithinAt_aggAlgorithmRHS_iff_phi`, `aggSystemRHS_eq_zero_iff`, `aggAlgorithmRHS_eq_zero_iff_of_consensusMean`, `spurious_aggAlgorithmRHS_eq_zero_without_invariant`, `exists_nonzero_equilibrium_off_aggInvariantSet` |
| [`Convergence.lean`](Papers/arxiv_2108_12142/Convergence.lean) | Section 4 (Lyapunov decay certificate, Lemma 7) & global ODE flow | `subsystem_x_dissipation`, `subsystem_σ_dissipation`, `aggSystem_weightedQuadLyapunov_certificate`, `aggSystem_weightedQuadLyapunov_certificate_of_aggGainCondition`, `aggSystem_exp_convergence`, `aggAlgorithm_exp_convergence`, `exists_global_traj_aggSystemRHS`, `exists_global_traj_aggAlgorithmRHS` |
| [`PerturbationBound.lean`](Papers/arxiv_2108_12142/PerturbationBound.lean) | Section 2, Section 4 & Appendix B (ellipsoid curvature, perturbation vector field, Lemma 8) | `hasOuterBallSupport_aggEllipsoid`, `mul_hausdorffDist_le_two_of_hasOuterBallSupport`, `norm_aggPerturbationTerm_le_aggErrorBoundDelta`, `norm_aggPerturbationTerm_le_aggErrorBoundDelta_hausdorffDist`, `norm_aggPerturbationTerm_le_on_closedBall`, `counterexample_lemma_t3_without_outerBallSupport` |
| [`LyapunovAccuracy.lean`](Papers/arxiv_2108_12142/LyapunovAccuracy.lean) | Section 4 & Appendix C (Lemma 9, Theorem 2) | `aggSystem_perturbed_ultimate_bound_weightedQuad`, `aggSystem_perturbed_max_bound_weightedQuad`, `aggSystem_perturbed_ultimate_bound_of_lyapunov`, `norm_aggUniqueNE_sub_le_of_perturbed_lyapunov`, `counterexample_lemma_l7_open_ball`, `approxGameNE_regret_le_of_lyapunov`, `approxGameNE_isAggEpsNashEquilibrium_of_lyapunov`, `approxGameNE_isAggEpsNashEquilibrium_of_hasOuterBallSupport`, `approxGameNE_epsNE_of_hasOuterBallSupport_hausdorffDist` |
| [`Witnesses.lean`](Papers/arxiv_2108_12142/Witnesses.lean) | Section 5.1 (4-player Cournot ellipsoid ring game) | `directedRing4`, `directedRing4_symOutLaplacianGap_eq`, `cournot4Axes`, `cournot4Omega`, `cournot4Diamond`, `cournot4ApproxSet`, `cournot4PayoffFn`, `cournot4_isAggGameAssumption`, `cournot4_aggGainCondition`, `cournot4_joint_main_theorems_witness`, `cournot4_theorem2_witness` |

### Supporting Reusable Modules (`PaperLib/`)

- `PaperLib.Analysis.ODE.PerturbedLyapunov`: smooth weighted quadratic Lyapunov constructions, coupled small-gain exponential stability, and finite-time / ultimate boundedness for perturbed ODE systems.
- `PaperLib.Combinatorics.Digraph.OutLaplacianGap`: weighted out-Laplacian spectral gap, weight-balance characterization, and algebraic simplicity of the zero eigenvalue for strongly connected digraphs.
- `PaperLib.Geometry.Convex.InscribedApprox`: inscribed polytopes, Hausdorff-distance approximation rates, uniform outer-ball support curvature, and projection perturbation bounds on curved convex bodies.
- `PaperLib.Optimization.GameTheory.HausdorffVI`: product strategy sets `piLpStrategySet`, Hilbert projection inequalities, and quantitative Hausdorff stability of strongly monotone variational inequalities and Nash equilibria.

## Formalization Notes

This section records five verified statement discrepancies identified in Gehui Xu, Guanpu Chen, Hongsheng Qi, and Yiguang Hong, *Efficient algorithm for approximating Nash equilibrium of distributed aggregative games* (`arXiv:2108.12142v1`, `eps_NE.tex`), together with compiling counterexamples satisfying the stated assumptions and the corresponding sharp repaired theorems proved under standard Lean axioms:

1. Missing weight-balance hypothesis in the converse of Lemma 2(2) (`eps_NE.tex:650`).
2. Missing positive facet-inradius / inward-point condition in Lemma 4 and Appendix A (`eps_NE.tex:810-814, 1955-2031`).
3. Omitted conserved consensus-mean / zero-sum invariant subspace in Lemma 6 and the Section 4 Lyapunov decay inequality (`eps_NE.tex:1128-1143, 1416-1423`).
4. Missing uniform outer-ball support curvature assumption in Lemma 8 and Appendix B (`eps_NE.tex:1472-1480, 2050-2137`), inherited by formalized Theorem 2.
5. Non-compact open-ball domain and boundary initial condition in Lemma 9 and Appendix C (`eps_NE.tex:1485-1522, 2138-2179`), together with `T ≥ 0` and `0 < δ` refinements.

---

### 1. Lemma 2(2) (`eps_NE.tex:646-652`): Strong Connectivity and Simplicity of Zero Eigenvalue

- **Source statement**: Considering an arbitrary directed graph $\mathcal{G}$, Lemma 2(2) (`eps_NE.tex:650`) states: *"$\mathcal{G}$ is strongly connected if and only if zero is a simple eigenvalue of $L$."*
- **Discrepancy**: Without weight balance, the backward direction fails. A directed acyclic network with a unique sink/root spanning tree can have zero as a simple eigenvalue of the out-Laplacian $L$ without being strongly connected.
- **Compiling counterexample**: [`counterexample_lemma_p4_part2`](Papers/arxiv_2108_12142/Model.lean) exhibits the 2-vertex single-arc matrix `Matrix.unbalancedArcFin2` ($0 \to 1$ on `Fin 2`), proving that it is a nonnegative weight matrix (`IsNonnegWeightMatrix`) whose out-Laplacian satisfies `charpoly.rootMultiplicity 0 = 1`, yet it is neither weight-balanced nor strongly connected.
- **Repaired formulation**:
  - [`rootMultiplicity_charpoly_outLaplacian_zero_of_isStronglyConnected`](Papers/arxiv_2108_12142/Model.lean) proves the unconditional forward direction ($0$ is a simple root of $L.\mathrm{charpoly}$ whenever $\mathcal{G}$ is strongly connected).
  - [`isStronglyConnected_iff_rootMultiplicity_outLaplacian_zero_of_balanced`](Papers/arxiv_2108_12142/Model.lean) proves the biconditional equivalence under weight balance (`IsWeightBalanced`), which holds throughout the paper under Standing Assumption 1.

---

### 2. Lemma 4 and Appendix A (`eps_NE.tex:810-814, 1955-2031`): Normal Stability under Vertex Insertion

- **Source statement**: For two inscribed polyhedra $\mathcal{D}_{s_1}^1$ and $\mathcal{D}_{s_2}^2 = \operatorname{conv}(\mathcal{D}_{s_1}^1 \cup \{w_0\})$ of a compact convex set $\Omega \subseteq \mathbb{R}^n$, Lemma 4 (`eps_NE.tex:810-814`) states that for any row $B_i^2$ of $B^2$, there exists a row $B_{j(i)}^1$ of $B^1$ with $\|B_i^2 - B_{j(i)}^1\| \to 0$ as $H(\mathcal{D}_{s_1}^1, \mathcal{D}_{s_2}^2) \to 0$. Appendix A (`eps_NE.tex:1966-1973`) bounds $\sin \tau_i = \eta / \|w_0 - k_0\|$, treating the chord/facet-boundary distance $\|w_0 - k_0\|$ and arc curvature $\gamma_i$ as bounded away from degeneration independently of $\eta$.
- **Discrepancy**: When an added vertex $w_0$ approaches an existing boundary edge or ridge simultaneously with $\eta \to 0$, the facet inradius $\|w_0 - k_0\|$ can vanish faster than or proportionally to $\eta$, allowing a newly created outward facet normal to remain bounded away from every outward normal of $\mathcal{D}_{s_1}^1$.
- **Compiling counterexample**: [`counterexample_lemma_l1_degenerate`](Papers/arxiv_2108_12142/Approximation.lean) constructs `degenerateTriangle` and `degenerateQuad α` ($\alpha \in (0, \pi/2)$) inscribed in the planar closed unit disk `Metric.closedBall 0 1`, with unit outward normals sharing the first two rows and `Metric.hausdorffDist degenerateTriangle (degenerateQuad α) ≤ Real.sin α → 0` as $\alpha \to 0^+$, yet row `2` of `degenerateNormalB2 α` stays at Euclidean distance at least `1 / 2` from every row of `degenerateNormalB1` for all $\alpha \in (0, \pi / 4)$.
- **Repaired formulation**:
  - [`norm_unitNormal_sub_le_of_hausdorffDist_le`](Papers/arxiv_2108_12142/Approximation.lean) and [`tendsto_unitNormal_of_hausdorffDist_tendsto`](Papers/arxiv_2108_12142/Approximation.lean) prove quantitative stability and convergence of unit outward normals under a positive facet-inradius lower bound `0 < c` and an inward point $v_0 - \delta n_1 \in \mathcal{D}_2$ (which holds automatically when $0 < c$ scales away from degeneracy).
  - Moreover, Theorem 1 ([`approxGameNE_isAggEpsNashEquilibrium_of_hausdorffDist`](Papers/arxiv_2108_12142/Approximation.lean)) is proved unconditionally under Standing Assumption 1 via quantitative Hausdorff-distance continuity of strongly monotone variational inequalities (`HausdorffVI`), without invoking Lemma 4.

---

### 3. Lemma 6 and Section 4 Lyapunov Decay (`eps_NE.tex:1128-1143, 1416-1423`): Invariant Subspace Restriction

- **Source statements**:
  - Lemma 6 (`eps_NE.tex:1128-1143`) states that under Assumption 1, the equilibrium of Algorithm 1 is $(\boldsymbol{x}^*(\mathcal{D}_s), \mathbf{1}_N \otimes \mathcal{Q}(\boldsymbol{x}^*(\mathcal{D}_s)))$.
  - The Section 4 nominal Lyapunov decay condition (`eps_NE.tex:1416-1423`) states that the nominal $(\boldsymbol{x}, \boldsymbol{\sigma})$ system admits a Lyapunov function satisfying $\dot{V}_{\boldsymbol{\Omega}} \le -a_3 \|\boldsymbol{z} - \boldsymbol{z}^*(\boldsymbol{\Omega})\|^2$ without explicitly restricting $\boldsymbol{\sigma}$ to the conserved subspace $\sum_{i=1}^N \sigma_i = 0$.
- **Discrepancy**: Without the conserved consensus-mean invariant $\frac{1}{N}\sum_{i=1}^N \zeta_i = \mathcal{Q}(\boldsymbol{x})$ induced by the initialization $\boldsymbol{\zeta}(0) = \boldsymbol{q}(\boldsymbol{x}(0))$ and weight balance (equivalently $\sum_{i=1}^N \sigma_i = 0$, formalized as `aggInvariantSet`), the autonomous vector fields `aggAlgorithmRHS` (Algorithm 1) and `aggSystemRHS` (the $(\boldsymbol{x}, \boldsymbol{\sigma})$ reformulation) have a line/subspace of non-equilibrium stationary points with arbitrary consensus offset. Consequently, no differentiable Lyapunov function can satisfy $\dot{V}_{\boldsymbol{\Omega}} \le -a_3 \|\boldsymbol{z} - \boldsymbol{z}^*(\boldsymbol{\Omega})\|^2$ on an unrestricted neighborhood of $\boldsymbol{z}^*(\boldsymbol{\Omega})$ in $\boldsymbol{\Omega} \times \mathbb{R}^{MN}$.
- **Compiling counterexamples**: [`spurious_aggAlgorithmRHS_eq_zero_without_invariant`](Papers/arxiv_2108_12142/Algorithm.lean) and [`exists_nonzero_equilibrium_off_aggInvariantSet`](Papers/arxiv_2108_12142/Algorithm.lean) construct an explicit 2-player game satisfying Standing Assumption 1 in which `aggAlgorithmRHS` vanishes at consensus offsets away from `aggUniqueNE` and `aggSystemRHS` vanishes at points `z` with `z.fst ∈ piLpStrategySet Ω` arbitrarily close to `z*(Ω)` (`0 < ‖z - z*(Ω)‖ < r`).
- **Repaired formulation**: [`consensusMean_of_aggAlgorithmRHS`](Papers/arxiv_2108_12142/Algorithm.lean) establishes the conserved mean identity along initialized trajectories, [`aggAlgorithmRHS_eq_zero_iff_of_consensusMean`](Papers/arxiv_2108_12142/Algorithm.lean) and [`aggSystemRHS_eq_zero_iff`](Papers/arxiv_2108_12142/Algorithm.lean) prove the exact equilibrium characterization on the invariant manifold, and [`aggSystem_weightedQuadLyapunov_certificate`](Papers/arxiv_2108_12142/Convergence.lean) proves the Section 4 Lyapunov decay inequality globally on `aggInvariantSet`.

---

### 4. Lemma 8 and Appendix B (`eps_NE.tex:1472-1480, 2050-2137`): Outer-Ball Curvature Hypothesis

- **Source statement**: Under Assumption 1 alone (which assumes only that each $\Omega_i$ is compact and convex), Lemma 8 (`eps_NE.tex:1472-1480`) asserts a uniform perturbation bound
  $$\|e(\boldsymbol{z})\| \le \delta(\boldsymbol{H}) = (1 + c_3)\sqrt{\sum_{i=1}^N \left(\frac{2}{\nu_i}\arccos(1 - \nu_i h_i) + h_i\right)^2}$$
  for constants $\nu_i > 0$ depending only on $\Omega_i$. (The expression $\arccos(1 - \nu_i h_i)$ also implicitly uses $\nu_i h_i \le 2$.)
- **Discrepancy**: On compact convex sets with flat facets or corners (zero boundary curvature), inscribed polytopes at small Hausdorff distance $\eta \to 0^+$ can rotate a facet normal so that Hilbert projections of points arbitrarily far outside $\Omega_i$ differ by $\Omega(1)$ uniformly in $\eta$. Thus no uniform-in-state bound depending only on $\boldsymbol{H}$ holds on `aggInvariantSet Ω` under Assumption 1 without a curvature condition on $\Omega_i$.
- **Compiling counterexample**: [`counterexample_lemma_t3_without_outerBallSupport`](Papers/arxiv_2108_12142/PerturbationBound.lean) constructs a 2-player game on $\Omega_i = [0, 1]^2$ (`Convex.unitSquareFinTwo`) satisfying Standing Assumption 1, together with inscribed quadrilaterals `Convex.slantedUnitSquareFinTwo η` ($\eta \in (0, 1]$) at Hausdorff distance $\le \eta$, exhibiting `z ∈ aggInvariantSet Ω` with `1 / 2 ≤ ‖aggPerturbationTerm ... z‖` for all $\eta \in (0, 1]$ and $\beta_1 \ne 0$, strictly exceeding $\delta(\eta)$ for every positive $\nu$ and sufficiently small $\eta$.
- **Repaired formulation**:
  - [`norm_aggPerturbationTerm_le_aggErrorBoundDelta`](Papers/arxiv_2108_12142/PerturbationBound.lean) proves the Lemma 8 perturbation bound globally whenever `z.fst ∈ piLpStrategySet Ω` and each $\Omega_i$ satisfies uniform outer-ball support `Convex.HasOuterBallSupport (ν i) (Ω i)` with `ν i * h_i ≤ 2` (which always holds for exact Hausdorff distance `h_i` by [`mul_hausdorffDist_le_two_of_hasOuterBallSupport`](Papers/arxiv_2108_12142/PerturbationBound.lean), and holds for all positive-semiaxis ellipsoids by [`hasOuterBallSupport_aggEllipsoid`](Papers/arxiv_2108_12142/PerturbationBound.lean)).
  - Formalized Theorem 2 ([`approxGameNE_isAggEpsNashEquilibrium_of_hasOuterBallSupport`](Papers/arxiv_2108_12142/LyapunovAccuracy.lean) and [`approxGameNE_epsNE_of_hasOuterBallSupport_hausdorffDist`](Papers/arxiv_2108_12142/LyapunovAccuracy.lean)) inherits this `Convex.HasOuterBallSupport (ν i) (Ω i)` hypothesis from Lemma 8's curvature-dependent $\delta(\boldsymbol{H})$ bound (and is verified directly on the 4-player Cournot ellipsoid game in [`Witnesses.lean`](Papers/arxiv_2108_12142/Witnesses.lean)).
  - [`norm_aggPerturbationTerm_le_on_closedBall`](Papers/arxiv_2108_12142/PerturbationBound.lean) proves an unconditional $O(\sqrt{\|\boldsymbol{H}\|})$ perturbation bound on any bounded neighborhood `Metric.closedBall z*(Ω) r` under Standing Assumption 1 alone, without any curvature hypothesis.

---

### 5. Lemma 9 and Appendix C (`eps_NE.tex:1485-1522, 2138-2179`): Open-Ball Domain Compactness and Boundary Initial States

- **Source statement**: Lemma 9 (`eps_NE.tex:1485-1496`) introduces $\Xi = \{\boldsymbol{z} \in \boldsymbol{\Omega} \times \mathbb{R}^{MN} \mid \|\boldsymbol{z} - \boldsymbol{z}^*(\boldsymbol{\Omega})\| < r\}$ as *"a compact set"* on which $V_{\boldsymbol{\Omega}}$ satisfies the Section 4 Lyapunov decay inequality and $\|e(\boldsymbol{z})\| \le \delta(\boldsymbol{H}) < (a_3/a_4)\sqrt{a_1/a_2}\,\mu r$, and concludes the transient and ultimate-boundedness estimates for all initial states satisfying the non-strict bound $\|\boldsymbol{z}(t_0) - \boldsymbol{z}^*(\boldsymbol{\Omega})\| \le \sqrt{a_1 / a_2}\,r$. (Appendix C at `eps_NE.tex:2171` also writes $\|\boldsymbol{z}(t_0)\|$ in place of $\|\boldsymbol{z}(t_0) - \boldsymbol{z}^*\|$.)
- **Discrepancy**: Defined with a strict inequality `< r`, neither $\boldsymbol{\Omega} \times \mathbb{R}^{MN} \cap B_r(\boldsymbol{z}^*)$ nor `aggInvariantSet Ω ∩ Metric.ball z*(Ω) r` is closed or compact when $M, N \ge 1$ (and for $N = 2, M = 1$, sequences of consensus-error vectors converge to norm $r$ outside $\Xi$). Moreover, when $a_1 = a_2$, a boundary initial point satisfying $\|\boldsymbol{z}(t_0) - \boldsymbol{z}^*(\boldsymbol{\Omega})\| = \sqrt{a_1/a_2}\,r = r$ does not belong to the open ball $\Xi$, so hypotheses posed solely on `Metric.ball z*(Ω) r` need not control $V_{\boldsymbol{\Omega}}$ at $\boldsymbol{z}(t_0)$.
- **Compiling counterexample**: [`counterexample_lemma_l7_open_ball`](Papers/arxiv_2108_12142/LyapunovAccuracy.lean) exhibits a concrete 2-player game satisfying Standing Assumption 1 with $r = 1/2$ and a function `V_open` satisfying the Section 4 Lyapunov decay inequality with `a₁ = a₂ = 1 / 2`, `a₃ = 1 / 2`, `a₄ = 1` on `aggInvariantSet Ω ∩ Metric.ball z*(Ω) r`, proving simultaneously that `{z | z.fst ∈ piLpStrategySet Ω ∧ ‖z - z*(Ω)‖ < r}` and `aggInvariantSet Ω ∩ Metric.ball z*(Ω) r` are not compact and that a boundary state `z₀ ∈ aggInvariantSet Ω` satisfies `‖z₀ - z*(Ω)‖ ≤ √(a₁ / a₂) * r` while failing both `z₀ ∈ Metric.ball z*(Ω) r` and `a₁ * ‖z₀ - z*(Ω)‖ ^ 2 ≤ V_open z₀`.
- **Repaired formulation**:
  - [`aggSystem_perturbed_ultimate_bound_of_lyapunov`](Papers/arxiv_2108_12142/LyapunovAccuracy.lean) proves the abstract Lyapunov ultimate boundedness result on `aggInvariantSet Ω ∩ Metric.ball z*(Ω) r` under the strict initial condition `‖z(t₀) - z*(Ω)‖ < √(a₁ / a₂) r`, refining the entry time to `T ≥ 0` (with `0 < T` whenever the initial state lies outside the ultimate sublevel set) and assuming `0 < δ`.
  - [`aggSystem_perturbed_ultimate_bound_weightedQuad`](Papers/arxiv_2108_12142/LyapunovAccuracy.lean) proves the non-strict boundary formulation `‖z(t₀) - z*(Ω)‖ ≤ √(a₁ / a₂) r` on the closed neighborhood `aggInvariantSet Ω ∩ Metric.closedBall z*(Ω) r` using `ODE.weightedQuadLyapunov` with the same `T ≥ 0` (`0 < T` outside the ultimate sublevel set) and `0 < δ` refinements, while [`aggSystem_perturbed_max_bound_weightedQuad`](Papers/arxiv_2108_12142/LyapunovAccuracy.lean) provides an unconditional `max`-envelope bound valid for all `0 ≤ δ` (including `δ = 0`).
