# On the Set of Points at Which an Increasing Continuous Singular Function Has a Nonzero Finite Derivative

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *On the set of points at which an increasing continuous singular function has a nonzero finite derivative* by Marta Kossaczká and Luděk Zajíček (`arXiv:2111.14519v2`, submitted 2021-11-29, updated 2021-12-07). All statements and proofs are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the set of points at which an increasing continuous singular function has a nonzero finite derivative*
- **Author(s)**: Marta Kossaczka, Ludek Zajicek
- **Copyright**: Copyright © 2021 Marta Kossaczka, Ludek Zajicek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.14519v2 (`arXiv:2111.14519v2`, updated 2021-12-07); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Following Kossaczká and Zajíček, a function $f : [0, 1] \to \mathbb{R}$ is *singular* if it is continuous, nonconstant, and has derivative $0$ almost everywhere with respect to Lebesgue measure.

**Theorem 1.1** (`Papers.arxiv_2111_14519.exists_strictMonoOn_isSingularOn_iff_subset_isBoldfaceSigma0_null`): For any subset $A \subseteq [0, 1]$, the following two conditions are equivalent:

1. There exists a strictly increasing continuous singular function $f$ on $[0, 1]$ having a nonzero finite derivative (with respect to $[0, 1]$) at every point of $A$.
2. $A$ is contained in a Lebesgue-null $F_\sigma$ set.

The proof proceeds through:
- **Necessity**: extending $f$ continuously to $\mathbb{R}$, representing $f'$ on its interior differentiability locus $E_f \subseteq (0, 1)$ as a pointwise limit of continuous difference quotients (a Baire class 1 function), and deducing that $\{x \in E_f : f'(x) > 0\} = E_f \cap H$ for a Lebesgue-null $F_\sigma$ set $H \subseteq [0, 1]$.
- **Singular Cantor Functions (Lemma 2.2)**: constructing a nondecreasing singular function $\varphi$ on $[a_1, a_2]$ fixing both endpoints and having derivative $0$ on a prescribed Lebesgue-null $F_\sigma$ subset $H \subseteq [a_1, a_2]$ via a homeomorphic Cantor subset inside a residual null $G_\delta$ set disjoint from $H$.
- **Quadratic Infinite Partitions**: decomposing each connected component $(a, b)$ of $(0, 1) \setminus F$ by a bi-infinite strictly increasing sequence $(p_z)_{z \in \mathbb{Z}}$ satisfying $p_{z+1} - p_z < \min\{(p_z - a)^2, (b - p_{z+1})^2\}$.
- **Local Flat Singular Approximation (Lemma 2.3)**: gluing scaled singular Cantor functions on each subinterval $[p_z, p_{z+1}]$ to produce a nondecreasing singular function $g$ on $[0, 1]$ fixing a closed null set $\{0, 1\} \subseteq F \subseteq [0, 1]$, having zero derivative on a null $F_\sigma$ set $M \subseteq (0, 1) \setminus F$, and satisfying $|g(x) - x| \le \operatorname{dist}^2(x, F)$.
- **Sufficiency**: exhausting a dense $F_\sigma$ null superset $M = \bigcup_{n=0}^\infty F_n$ by closed null sets $\{0, 1\} \subseteq F_0 \subseteq F_1 \subseteq \dots$, applying Lemma 2.3 to each pair $(F_n, M \setminus F_n)$, and summing $f(x) = \sum_{n=0}^\infty 2^{-(n+1)} g_n(x)$, applying Fubini's theorem on termwise differentiation of monotone series for almost-everywhere vanishing of $f'$.

## Section-to-Module Mapping

| Source Location | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2 (Notation 2.1) | `Papers/arxiv_2111_14519/SingularDefs.lean` | `IsSingularOn`, `isSingularOn_Icc_iff_ae_hasDerivAt`, `isSingularOn_cantorFunction` |
| Section 2 (Fubini monotone series) | `Papers/arxiv_2111_14519/FubiniMonotoneSeries.lean` | `ae_hasDerivAt_tsum_of_monotone`, `ae_hasDerivAt_tsum_zero_of_monotone_of_ae_hasDerivAt_zero` |
| Section 2, Lemma 2.2 | `Papers/arxiv_2111_14519/NullCantorLemma.lean` | `exists_monotone_singularOn_Icc_of_isBoldfaceSigma0`, `exists_singularOn_Icc_endpoints_eq` |
| Section 2, Equation (1) | `Papers/arxiv_2111_14519/InfinitePartition.lean` | `IsInfinitePartition`, `IsPartitionOrdering`, `exists_isInfinitePartition_sub_sq` |
| Section 2, Lemma 2.3 | `Papers/arxiv_2111_14519/LocalFlatLemma.lean` | `exists_monotone_singularOn_Icc_eqOn_id_infDist_sq`, `exists_singularOn_Icc_eqOn_id_infDist_sq` |
| Section 1, Theorem 1.1 & Section 2 | `Papers/arxiv_2111_14519/MainTheorem.lean` | `exists_strictMonoOn_isSingularOn_iff_subset_isBoldfaceSigma0_null` |
| Paper entry module | `Papers/arxiv_2111_14519.lean` | Re-exports all modules under `Papers.arxiv_2111_14519` |
