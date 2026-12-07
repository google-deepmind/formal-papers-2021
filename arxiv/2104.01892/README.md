# Universal Rigidity on the Line, Point Order

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Universal rigidity on the line, point order*
- **Author(s)**: Bryan Chen, Robert Connelly, Anthony Nixon, Louis Theran
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2104.01892 (`arXiv:2104.01892v1`); arXiv math.CO (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Lean 4 formalization of *Universal rigidity on the line, point order* (`arXiv:2104.01892v1`, source file `icms.tex`) verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero open-conjecture hypotheses.

The paper answers Question 2.5 of Jordán and Nguyen (2015) in the negative: even for $\mathbb{Q}$-generic $1$-dimensional bar-joint frameworks on the same graph and with the exact same linear vertex ordering along $\mathbb{R}$, both **universal rigidity** and **super-stability** depend on the metric coordinates of the realization rather than on the vertex ordering alone. The formalization covers all numbered theorems, lemmas, and corollaries of the paper (`thm:super`, `affine`, `thm:con83`, `thm:global`, `cor:global`), the main negative counterexample for the $6$-vertex triangular prism $T = K_3 \square K_2$ (`Papers.arxiv_2104_01892.jordan_nguyen_negative_prism`) and its extension to the infinite $(6 + k)$-vertex chain family $G_k$ (`Papers.arxiv_2104_01892.jordan_nguyen_negative_chain`), and the mathematical claims and separating examples of Section 1 and Section 3 Remarks 1–4 and 6 (excluding only the literature comparison in Section 3 Remark 5 citing `[CGT17]` on projective transformations and the open questions in Section 5).

Notably, the main Section 4 super-stability and universal rigidity results are proved directly under standard Lean axioms without needing to invoke the Gortler–Thurston theorem: following the First Proof, we construct an explicit $6$-parameter open ball of strictly convex planar Desargues lifts (`prismDesarguesLift x`) projecting directly onto `lineConfig x` (realizing the $6$-dimensional convex neighborhood and projection step of the Second Proof as well, so universal rigidity also follows directly via `cor_universal_projection`), establish super-stability in $\mathbb{R}^2$ via Connelly's convex-polygon theorem, upgrade directly to super-stability in $\mathbb{R}^1$ via the rank-sum stress-matrix kernel argument (`flatTriangleStress`), and extend the construction inductively to `prismChainGraph k`.

## Module Structure

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| [`Papers/arxiv_2104_01892.lean`](Papers/arxiv_2104_01892/Umbrella.lean) | Top-level exports and main Jordán–Nguyen counterexample theorems `jordan_nguyen_negative_prism`, `jordan_nguyen_negative_chain` | Abstract, Section 1 |
| [`Papers/arxiv_2104_01892/Basic.lean`](Papers/arxiv_2104_01892/Basic.lean) | Real-line configurations `lineConfig`, `SameLineOrder`, stretched $n$-cycles ($n \ge 3$), alternating $4$-cycle planar flexibility, `triangularPrism`, `prismChainGraph k` | Section 1 |
| [`Papers/arxiv_2104_01892/Projections.lean`](Papers/arxiv_2104_01892/Projections.lean) | Super-stability theorem, affine stress-kernel lemma, Connelly's convex-polygon theorem, orthogonal projection invariance of global/universal/local/infinitesimal rigidity, Remarks 1–6 (4-cycle trapezoid, 8-vertex Y-Snelson framework, vertical $K_2$ sharpness, affine invariance, projection-stress test) | Sections 2–3 |
| [`Papers/arxiv_2104_01892/NonRigidity.lean`](Papers/arxiv_2104_01892/NonRigidity.lean) | Flexible alternating prism family (`prismFlexOrigin` + 4-bar linkage + intermediate-value planar realization) and $(6 + k)$-vertex chain extension | Section 4 (Universally flexible example), Section 1 |
| [`Papers/arxiv_2104_01892/Rigid.lean`](Papers/arxiv_2104_01892/Rigid.lean) | Super-stable / universally rigid alternating prism family (`prismRigidOrigin` + open-ball `prismDesarguesLift` + closed-form Desargues stress + flat-triangle kernel lift) and $(6 + k)$-vertex chain extension | Section 4 (Universally rigid example), Section 1 |

## Source Correspondence

| Source Reference | Description | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1 (Stretched cycles, Fig. 1) | Stretched $n$-cycles ($n \ge 3$) are super-stable and universally rigid; generic witnesses exist | `isSuperStable_stretchedCycle`, `isUniversallyRigid_stretchedCycle`, `exists_isGenericConfig_stretchedCycle` |
| Section 1 (Alternating $4$-cycles) | Alternating $4$-cycles are continuously flexible in $\mathbb{R}^2$ and fail universal rigidity; generic witnesses exist | `not_isUniversallyRigid_altCycle4Config`, `not_isLocallyRigid_cycleGraph_four_planar_of_altOrder`, `exists_isGenericConfig_altCycle4` |
| Section 1 (Jordán–Nguyen Question 2.5, prism) | Negative answer via generic alternating prism realizations with the same line order | `jordan_nguyen_negative_prism` |
| Section 1 (Infinite family extension) | Negative answer extended to $(6 + k)$-vertex chain graphs $G_k$ for all $k \in \mathbb{N}$ | `jordan_nguyen_negative_chain` |
| Section 2 (`thm:super`) | Super-stability in $\mathbb{R}^d$ implies universal rigidity | `thm_super_stable` |
| Section 2 (`affine`) | Maximal-rank stress forces equilibrium realizations to be affine images | `lemma_affine_stress` |
| Section 2 (`thm:con83`) | Connelly's PSD rank-$(n - 3)$ theorem and universal rigidity for strictly convex polygons | `thm_connelly_convex_polygon`, `thm_connelly_convex_polygon_isUniversallyRigid` |
| Section 3 (`thm:global`) | Global rigidity is preserved under orthogonal projections | `thm_global_projection`, `thm_global_projection_subspace` |
| Section 3 (`cor:global`) | Universal rigidity is preserved under orthogonal projections | `cor_universal_projection`, `cor_universal_projection_subspace` |
| Section 3, Remark 1 | Universal rigidity of a 1D projection need not lift to global or local rigidity in 2D | `remark1_proj_universallyRigid_lift_not_globallyRigid` |
| Section 3, Remark 2 (Fig. 2) | 8-vertex Y-Snelson framework in $\mathbb{R}^3$: super-stable in $\mathbb{R}^3$, universally rigid but not super-stable in $\mathbb{R}^2$ | `isSuperStable_ySnelsonConfig3`, `isUniversallyRigid_ySnelsonConfig2`, `not_isSuperStable_ySnelsonConfig2`, `remark2_ySnelson_universallyRigid_not_superStable` |
| Section 3, Remark 3 | Local rigidity and (under full affine span) infinitesimal rigidity descend under orthogonal projections | `remark3_local_infinitesimal_projections`, `remark3_sharpness_verticalK2` |
| Section 3, Remark 4 | Universal rigidity is invariant under arbitrary (possibly singular) linear and affine maps | `remark4_linear_invariance`, `remark4_affine_invariance`, `remark4_affineEquiv_invariance_iff` |
| Section 3, Remark 5 | Projective invariance of super-stability vs non-invariance of universal rigidity (`[CGT17]`) | Literature discussion documented in [`Projections.lean`](Papers/arxiv_2104_01892/Projections.lean) |
| Section 3, Remark 6 | Projection-stress test for universal rigidity via higher-dimensional super-stable lift | `remark6_projection_stress_test`, `remark6_ySnelson_witness` |
| Section 4 (Universally flexible example, Fig. 3) | Open-ball planar flex and generic non-universally-rigid prism & chain realizations | `not_isGloballyRigid_planar_prism_of_ball`, `exists_isGenericConfig_not_isUniversallyRigid_prism`, `not_isGloballyRigid_planar_prismChainGraph_of_ball`, `exists_isGenericConfig_not_isUniversallyRigid_prismChainGraph` |
| Section 4 (Universally rigid example, Fig. 1–2) | Open-ball Desargues lift, rank-4 PSD stress, and generic super-stable prism & chain realizations | `isSuperStable_prismDesarguesLift_of_ball`, `isSuperStable_prism_of_ball`, `exists_isGenericConfig_isSuperStable_prism`, `isSuperStable_prismChainGraph_of_ball`, `exists_isGenericConfig_isSuperStable_prismChainGraph` |
