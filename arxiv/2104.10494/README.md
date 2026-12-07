# On the embeddability of countably branching bundle graphs into dual spaces (`arXiv:2104.10494v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual spaces* (`arXiv:2104.10494v1`), covering Introduction Theorems A, B, and C together with Sections 1–5.

## Source & Attribution

- **Title**: *On the embeddability of countably branching bundle graphs into dual spaces*
- **Author(s)**: Yoël Perreau
- **Copyright**: Copyright © 2021 Yoël Perreau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.10494 (`arXiv:2104.10494v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied. See below for details.

## Module Map

### Shared `PaperLib/` Modules
- `PaperLib/Analysis/BanachLocalTheory/AsymptoticConvexity.lean`: finite-codimensional and weak$^*$-closed finite-codimensional subspaces, asymptotic uniform convexity (`AUC`, `AUC^*`, $p$-`AUC^*`), asymptotic midpoint uniform convexity (`AMUC`, `AMUC^*`), `UKK^*`, symmetric `UKK^*`, and concrete witnesses ($\ell_2$, $\ell_1$, finite-dimensional spaces).
- `PaperLib/Analysis/BanachLocalTheory/SzlenkIndex.lean`: weak$^*$ and weak Szlenk derivations (`szlenkDeriv`, `szlenkIter`, `szlenkIndex`, `weakSzlenkIndex`), the point of continuity property (`HasPCP`), and weakly compactly generated spaces (`IsWCG`).
- `PaperLib/Analysis/BanachLocalTheory/LpBlockNondistortability.lean`: normalized block bases, James's finite block non-distortability of $c_0$ and $\ell_1$ (proved under standard Lean axioms), and the Krivine–Rosenthal finite block non-distortability theorem for $1 \le p < \infty$.
- `PaperLib/Combinatorics/SimpleGraph/BundleGraph.lean`: countably branching bundle graphs (`BundleGraph`), shortest-path metric space, height, non-triviality (`IsNonTrivial`), edge replacement (`replace`), iterates (`iterated`), and the countably branching diamond graph (`diamondGraph`).
- `PaperLib/Analysis/BanachLocalTheory/SzlenkRenorming.lean`: equivalence `IsWeakStarAUC ↔ IsUKKStar`, `IsWeakStarAUC → szlenkIndex ≤ ω`, and the Knaust–Odell–Schlumprecht / Godefroy–Kalton–Lancien / Lancien–Procházka–Raja $p$-`AUC^*` renorming theorem.
- `PaperLib/Analysis/SequenceSpace/JamesTreeSpace.lean`: the dyadic James tree space `SequenceSpace.JamesTreeSpace` (`JT`), completeness, separability, non-separability of `StrongDual ℝ JT`, and Girardi's `AUC` theorem for `JT^*`.
- `PaperLib/Analysis/BanachLocalTheory/BundleGraphEmbedding.lean`: countably branching trees (`CountableTreeSeq`), compatible linear orderings, $D$-basic sequences (`IsBasicSequenceWith`), good $\ell_p$-trees (`IsGoodLpTree`, `HasAlmostIsometricGoodLpTrees`), `EquiBiLipschitzEmbeds`, unconditional base/sharpness witnesses, and the Baudier et al. obstruction and Swift embedding theorems.
- `PaperLib/Dynamics/FixedPoints/KuratowskiMeasure.lean`: Kuratowski measure of non-compactness (`Dynamics.kuratowskiMeasure`) used in the approximate-midpoint characterization of `AMUC` (Section 3.2).
- `PaperLib/Topology/MetricSpace/BiLipschitzDistortion.lean`: scale-invariant bi-Lipschitz distortion (`Metric.IsBiLipschitzDistortion`) used in the bundle-graph embeddability and stability theorems (Section 4.2).

### Paper Modules (`Papers/arxiv_2104_10494/`)
- `Papers/arxiv_2104_10494/Defs.lean`: paper-level tree predicates, full subtree embeddings, weak and weak$^*$ asymptotic structure games, unconditionality, property `(*)`, approximate midpoints, $c_0$-spreading models, coarse-Lipschitz embeddings, and renorming predicates.
- `Papers/arxiv_2104_10494/SubspaceApprox.lean`: finite-codimensional weak and weak$^*$ subspace approximation, sphere perturbation, and finite-dimensional $\ell_1$-bound helpers.
- `Papers/arxiv_2104_10494/AsymptoticTrees.lean`: Section 1 compatible linear orderings, tree Ramsey extraction, tree reformulations of weak and weak$^*$ asymptotic structure, James and Krivine–Rosenthal wrappers, and unconditional finite tree equivalences.
- `Papers/arxiv_2104_10494/AsymptoticLp.lean`: Section 1.3 extraction of exact asymptotic $\ell_p^n$ spaces from bounded trees.
- `Papers/arxiv_2104_10494/SzlenkTrees.lean`: Section 2.1 Szlenk and weak-Szlenk tree characterizations and almost biorthogonal tree constructions.
- `Papers/arxiv_2104_10494/SzlenkAsymptotic.lean`: Sections 2.2–2.3 extraction of $\ell_\infty^n \in \{X^*\}_n^{w^*}$ and $\ell_1^n \in \{X\}_n$ from $\mathrm{Sz}(X) > \omega$, and property `(*)` characterizations.
- `Papers/arxiv_2104_10494/MidpointConvexity.lean`: Section 3.1 `AUC^*`/`UKK^*` and `AMUC^*`/symmetric `UKK^*` equivalences, the Szlenk-index renorming equivalence (`szlenkIndex_le_omega_tfae`), and the $\ell_2$ counterexample (`not_exists_unbounded_pWeakStarAUC_equiv_lp_two`).
- `Papers/arxiv_2104_10494/MidpointMeasures.lean`: Section 3.1 Proposition 3.7 (`AMUC^* → ¬(*)`), Section 3.2 Kuratowski measure characterization of `AMUC`, `AMUC ↔ AMUC^*` on dual spaces, the James tree space `JT^*` separation example, and Section 3.3 Proposition 3.12.
- `Papers/arxiv_2104_10494/RenormingSummary.lean`: Introduction Theorem C (`theorem_C_tfae`), Section 3.1 Theorem 3.8 renorming TFAE, `AMUC` implies weak Szlenk index $\le \omega$ and PCP (Corollary 3.13), and `AMUC`/`AUC` renorming equivalence in duals of separable spaces with weak$^*$ unconditional asymptotic structure (Proposition 3.14).
- `Papers/arxiv_2104_10494/GoodLpTrees.lean`: Section 4.1 tree Mazur basic-sequence extraction, good $\ell_p$-trees from asymptotic structure, and the parallel-edge counterexample (`parallel_edge_counterexample_to_naive_nontrivial`).
- `Papers/arxiv_2104_10494/C0Spreading.lean`: Section 4.3 Proposition 4.11 and Theorem 4.12 on $c_0$-spreading models, asymptotic $\ell_\infty^n$, good $\ell_\infty$-trees, and bundle-graph embeddability.
- `Papers/arxiv_2104_10494/WcgQuotient.lean`: Section 5.1 separable quotients preserving countable Szlenk-index lower bounds for WCG spaces and transport of weak$^*$ unconditionality to quotients and duals of reflexive spaces.
- `Papers/arxiv_2104_10494/Embeddability.lean`: Introduction Theorems A and B (`theorem_A_embed_bundleGraph_strongDual`, `theorem_B_iff`), Section 4.1 good $\ell_p$-tree corollaries, Section 4.2 metric characterization and coarse-Lipschitz stability of `AUC`-renormability, and Section 5.1 WCG and reflexive extensions (`section51_wcg_tfae`, `section51_reflexive_tfae`).

## Scope Summary

Every compiled definition, proposition, lemma, theorem, and corollary of `arXiv:2104.10494v1` is formalized and proved completely (`sorry`-free) under standard Lean axioms, building on published background results (including James and Krivine–Rosenthal finite block nondistortability, the Szlenk-index renorming theorem, Girardi's theorem for `JT^*`, Baudier et al.'s `AMUC` obstruction, and Swift's bundle-graph embedding theorem) proved under standard Lean axioms in `PaperLib`.

Two minor repairable source discrepancies in `arXiv:2104.10494v1` (the $t > 0$ vs. $t \in (0, 1]$ domain in Theorem 3.4(3) and the naive non-triviality clause in Section 4.2) are formally disproved under standard Lean axioms (`Papers.arxiv_2104_10494.not_exists_unbounded_pWeakStarAUC_equiv_lp_two` and `Papers.arxiv_2104_10494.parallel_edge_counterexample_to_naive_nontrivial`) and detailed in [Formalization Notes](#formalization-notes). Sections 5.2 and 5.3 consist of open questions and remarks.

## Formalization Notes

### Statement Discrepancies

1. **Unbounded $t > 0$ domain in the $p$-$\mathrm{AUC}^*$ renorming clause** (`cbbg_in_dual_spaces.tex:508`, `arXiv:2104.10494v1`, Section 3.1, Theorem 3.4(3)):
   - **Discrepancy**: Item (3) of Theorem 3.4 defines $p$-$\mathrm{AUC}^*$ ($1 \le p < \infty$) by requiring a constant $c > 0$ such that $\bar{\delta}^*_X(t) \ge c t^p$ for *all* $t > 0$. Because the triangle inequality yields $\bar{\delta}^*_X(t) \le t$ for every infinite-dimensional Banach space $X$, this inequality fails for sufficiently large $t$ whenever $p > 1$; moreover, for $p = 1$, a Hilbert-space orthogonality construction rules out the bound on every Banach space isomorphic to $\ell_2(\mathbb{N}, \mathbb{R})$ even though $\mathrm{Sz}(\ell_2) \le \omega$.
   - **Formal counterexample** (proved under standard Lean axioms): `Papers.arxiv_2104_10494.not_exists_unbounded_pWeakStarAUC_equiv_lp_two` (`Papers/arxiv_2104_10494/MidpointConvexity.lean`).
   - **Repair**: Restrict the power-type lower bound to $t \in (0, 1]$ (`AsymptoticConvexity.IsPWeakStarAUC`), matching the standard convention in the renorming literature. With this restriction, the full three-way equivalence holds in `Papers.arxiv_2104_10494.szlenkIndex_le_omega_tfae`.

2. **Naive non-triviality condition for countably branching bundle graphs** (`cbbg_in_dual_spaces.tex:787`, `arXiv:2104.10494v1`, Section 4.2):
   - **Discrepancy**: Section 4.2 defines a non-trivial countably branching bundle graph as one obtained using at least one countably-branching composition (identifying all bottoms and all tops of countably many copies; labelled "series composition" in the preprint's inverted series/parallel terminology). Applying that operation directly to a single edge (`SimpleGraph.BundleGraph.parallel .edge`) collapses every parallel copy onto the same pair of endpoints, yielding a finite 2-vertex graph whose iterates `((parallel .edge).iterated n)` are all isometric to the single edge and therefore equi-bi-Lipschitz embed into the $\mathrm{AUC}^*$ (hence $\mathrm{AMUC}$) Hilbert space $\ell_2(\mathbb{N}, \mathbb{R})$, violating Baudier et al.'s non-embeddability theorem (Section 4.2, `cbbg_in_dual_spaces.tex:793–798`) and the equivalences of Theorem B and Sections 4.2/5.1.
   - **Formal counterexample** (proved under standard Lean axioms): `Papers.arxiv_2104_10494.parallel_edge_counterexample_to_naive_nontrivial` (`Papers/arxiv_2104_10494/GoodLpTrees.lean`), backed by `SimpleGraph.BundleGraph.fintype_vert_parallel_edge` and `SimpleGraph.BundleGraph.equiBiLipschitz_parallel_edge_lp_two`.
   - **Repair**: Characterize non-triviality by requiring an infinite vertex set (`SimpleGraph.BundleGraph.IsNonTrivial`, i.e., `Infinite G.Vert`), which holds for the countably branching diamond graph (`diamondGraph`) and is closed under edge replacement (`replace`) and iteration (`iterated`). All downstream embeddability and characterization theorems hold under this sharp hypothesis.

### Conventions & Indexing Clarifications

- **Positivity guard in Proposition 2.4** (`cbbg_in_dual_spaces.tex:330, 347`, `Papers/arxiv_2104_10494/SzlenkTrees.lean`): `exists_almostBiorthogonal_weakNull_tree_of_omega_lt_szlenkIndex` includes the implicit positivity hypothesis `0 < δ`, which is used in the proof (`L347`, "fix $\delta > 0$") and matches Proposition 2.2 (`L305`).
- **Infinite-dimensionality guard in Section 3.1 Remark 3** (`cbbg_in_dual_spaces.tex:461–465`, `Papers/arxiv_2104_10494/MidpointConvexity.lean`): `weakStarAucModulusAt_eq_iInf_ge_one` and `weakStarAmucModulusAt_eq_iInf_ge_one` include `¬ FiniteDimensional ℝ X` so that every finite-codimensional weak$^*$-closed subspace $Y \in \mathrm{cof}^*(X^*)$ has a nonempty unit sphere (matching `PaperLib`'s `AsymptoticConvexity` modulus convention and avoiding Mathlib's empty-infimum totalization `sInf ∅ = 0`).
- **Canonical-basis convention for $c_0$-spreading models** (`cbbg_in_dual_spaces.tex:857–870`, `Papers/arxiv_2104_10494/Defs.lean`): `HasC0SpreadingModel` formalizes equivalence of the fundamental spreading sequence $(e_i)$ to the canonical unit vector basis of $c_0$, matching standard Banach-space usage and how Section 4.3 uses it (e.g., `L870`, where a $c_0$-spreading model is always generated by a weakly null sequence).
- **0-indexed tree weight in Section 4.3** (`cbbg_in_dual_spaces.tex:885`, `Papers/arxiv_2104_10494/C0Spreading.lean`): under $0$-indexed natural numbers the weight $\phi(s) = |s| + \sum_{i=1}^{|s|} s_i$ satisfies $\phi(s|_1) = 1 + s_1 \ge 1$ when $s_1 = 0$; adding the tree height $n$ via $\phi(s) = n + |s| + \sum_{i=1}^{|s|} s_i$ ensures $n \le \phi(s|_1) < \dots < \phi(s|_n)$ as needed for condition $(\Box)$.
