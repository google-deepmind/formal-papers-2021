# Coarse Selectors of Graphs (`arXiv:2104.10654`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Protasov, *Coarse selectors of graphs* (`arXiv:2104.10654`), proved
completely under standard Lean axioms.

## Overview

For a connected simple graph $\Gamma$ equipped with its path-metric coarse structure, this
formalization establishes Protasov's characterization of graphs admitting coarse selectors
(**Theorem 1**):

1. $\Gamma$ admits a bornologous coarse selector;
2. $\Gamma$ admits a coarse $2$-selector;
3. $\Gamma$ is either bounded or coarsely equivalent to $\mathbb{N}$ or $\mathbb{Z}$.

It further establishes the application to unbounded geodesic metric spaces $X$ (**Theorem 2**):
$X$ admits a coarse $2$-selector if and only if $X$ is coarsely equivalent to $\mathbb{N}$ or
$\mathbb{Z}$, and any unbounded geodesic metric space admitting a linear order compatible with its
coarse structure is coarsely equivalent to $\mathbb{N}$ or $\mathbb{Z}$.

## Module Structure

- [`Papers/arxiv_2104_10654.lean`](Papers/arxiv_2104_10654/): top-level umbrella module
  re-exporting all formalization modules below.
- [`Papers/arxiv_2104_10654/CoarseHyperballean.lean`](Papers/arxiv_2104_10654/CoarseHyperballean.lean): coarse asymorphisms
  (`IsAsymorphism`), large-subspace characterization of coarse equivalence, and the hyperballean
  coarse structure (`NonemptySet`, `expRel`).
- [`Papers/arxiv_2104_10654/CoarseSelectors.lean`](Papers/arxiv_2104_10654/CoarseSelectors.lean): coarse
  $\mathcal{F}$-selectors (`IsSelector`, `HasBornologousSelector`, `HasTwoSelector`), compatible
  linear orders and interval coarse spaces (`IsCompatibleLinearOrder`, `IsIntervalCoarseSpace`),
  minimum selectors, and coarse non-equivalence of $\mathbb{N}$ and $\mathbb{Z}$
  (`not_isCoarselyEquivalent_nat_int`).
- [`Papers/arxiv_2104_10654/GraphCoarse.lean`](Papers/arxiv_2104_10654/GraphCoarse.lean): path-metric coarse structures on
  connected simple graphs (`Γ.WithGraphDist`), bridges to canonical ray and line graphs
  (`SimpleGraph.natLineGraph`, `SimpleGraph.intLineGraph`), quasi-isometry / coarse-equivalence
  bridges, and Theorem 1 implications `(i) → (ii)` and `(iii) → (i)`.
- [`Papers/arxiv_2104_10654/SelectorClaims.lean`](Papers/arxiv_2104_10654/SelectorClaims.lean): connected graph
  distance characterizations of closed vertex balls (`SimpleGraph.metricBall`), geodesic vertex
  paths, the tournament relation `twoSelectorRel`, minimal modulus `twoSelectorModulus`, and
  Section 2 Claims 1–3 (including the `r ≤ p` side condition and the `2(p + r)` strengthened
  radius).
- [`Papers/arxiv_2104_10654/Claim3Counterexample.lean`](Papers/arxiv_2104_10654/Claim3Counterexample.lean): explicit
  $29$-vertex connected simple graph showing that Claim 3's literal $p + r$ endpoint-ball radius
  fails when $p < r$.
- [`Papers/arxiv_2104_10654/InductiveRay.lean`](Papers/arxiv_2104_10654/InductiveRay.lean): inductive two-sided chain
  states (`RayArm`, `RayStage`), splice lemma (`exists_arm_splice`), and inductive extension step
  (`RayStage.exists_step`).
- [`Papers/arxiv_2104_10654/RayLimit.lean`](Papers/arxiv_2104_10654/RayLimit.lean): countable iteration and pointwise
  stabilization (`RayLimit`, `exists_rayLimit`) into a single coarsely dense $p$-step ray or two
  separated coarsely dense $p$-step rays.
- [`Papers/arxiv_2104_10654/GeodesicReduction.lean`](Papers/arxiv_2104_10654/GeodesicReduction.lean): arc-length
  isometric-embedding characterization of geodesic metric spaces and Zorn maximal $2$-separated
  net reduction (`exists_connected_simpleGraph_isCoarselyEquivalent`).
- [`Papers/arxiv_2104_10654/MainTheorems.lean`](Papers/arxiv_2104_10654/MainTheorems.lean): Case 1 and Case 2 ray
  asymorphisms (`RayLimit.isCoarselyEquivalent_natLineGraph`,
  `RayLimit.isCoarselyEquivalent_intLineGraph`), **Theorem 1** (`theorem_one_tfae`,
  `theorem_one_tfae_nat_or_int`), and **Theorem 2** (`theorem_two_i`, `theorem_two_ii`).
- [Formalization Notes](#formalization-notes): source notes and counterexample details for
  Section 2, Claim 3 and the disjunction wording in Theorem 1(iii) / Theorem 2.

## Source Correspondence

| Source (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1, coarse spaces, asymorphisms, hyperballeans, selectors (`main.tex:89-174`) | `IsAsymorphism`, `NonemptySet`, `IsSelector`, `HasBornologousSelector`, `HasTwoSelector` |
| Section 1, graph path-metric coarse space and $\mathbb{N}, \mathbb{Z}$ graphs (`main.tex:177-188`) | `instCoarseSpaceWithGraphDist`, `SimpleGraph.natLineGraph`, `SimpleGraph.intLineGraph`, `isCoarselyEquivalent_withGraphDist_iff_isQuasiIsometric` |
| Section 1, Theorem 1 (`main.tex:193-209`) | `theorem_one_tfae`, `theorem_one_tfae_nat_or_int`, `theorem_one_iff_nat_or_int` |
| Section 1, compatible linear orders and interval coarse spaces (`main.tex:212-235`) | `IsCompatibleLinearOrder`, `IsIntervalCoarseSpace`, `IsIntervalCoarseSpace.isCompatibleLinearOrder` |
| Section 1, Theorem 2 (`main.tex:241-253`) | `theorem_two_i`, `theorem_two_ii`, `theorem_two_ii_of_intervalCoarseSpace` |
| Section 2, `(i) ⇒ (ii)` and `(iii) ⇒ (i)` (`main.tex:260-266`) | `hasTwoSelector_of_hasBornologousSelector`, `hasBornologousSelector_of_bounded_or_coarselyEquivalent` |
| Section 2, tournament relation $\prec$ and minimal modulus $r$ (`main.tex:272-300`) | `twoSelectorRel`, `twoSelectorModulus`, `IsGeodesicVertexPath`, `SimpleGraph.metricBall` |
| Section 2, Claim 1 (`main.tex:306-310`) | `twoSelectorRel_of_dist_le_of_notMem_metricBall` |
| Section 2, Claim 2 (`main.tex:322-349`) | `dist_le_add_twoSelectorModulus_of_geodesicVertexPath` |
| Section 2, Claim 3 (`main.tex:369-381`) | `le_or_le_add_of_twoSelectorModulus_le`, `le_or_le_add_of_ball_two_mul_disjoint`, `claim3_counterexample_of_lt_modulus` |
| Section 2, inductive construction & Case 1 / Case 2 (`main.tex:384-457`) | `RayArm`, `RayStage`, `RayStage.exists_step`, `RayLimit`, `exists_rayLimit`, `RayLimit.isCoarselyEquivalent_natLineGraph`, `RayLimit.isCoarselyEquivalent_intLineGraph` |
| Section 3, Proof of Theorem 2 (`main.tex:462-487`) | `isGeodesicSpace_iff_exists_isometry_Icc`, `exists_connected_simpleGraph_isCoarselyEquivalent`, `theorem_two_i`, `theorem_two_ii` |

## Source & Attribution

- **Title**: *Coarse selectors of graphs*
- **Author(s)**: Igor Protasov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2104.10654 (`arXiv:2104.10654v2`); arXiv math.GN (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Discrepancies and Resolutions (`arXiv:2104.10654`)

This note records two mathematical discrepancies identified while formalizing Igor Protasov,
*Coarse selectors of graphs*, `arXiv:2104.10654` (`main.tex`).

### 1. Endpoint-Ball Radius vs. Step Bound in Section 2, Claim 3 (`main.tex:369-381`)

### Statement in source

In Section 2 (`main.tex:369-381`), Claim 3 considers a sequence $z_0, \dots, z_m$ in a connected
graph $\Gamma$ with $d(z_i, z_{i+1}) \le p$ for a positive integer $p > 0$, sets
$P = \{z_0, \dots, z_m\}$ and $q = 2(r + p) + 1$ (where $r$ is the minimal modulus of a coarse
$2$-selector $f$), takes $v \in V$ with $d(v, P) > p + r$ and $d(v, P) = d(v, z_j)$, and assumes
\[
  B(z_0, p + r) \cap \{z_{q+1}, \dots, z_m\} = \emptyset
  \quad\text{and}\quad
  B(z_m, p + r) \cap \{z_0, \dots, z_{m-q}\} = \emptyset,
\]
concluding that either $j \le q$ or $j \ge m - q$.

### Discrepancy and counterexample

Without assuming $r \le p$, the literal radius $p + r$ in the endpoint-ball disjointness hypotheses
is insufficient when $p < r$. Specifically, when reducing to Claim 2 on a geodesic path
$w_0, \dots, w_t$ from $v$ to $z_j$, ruling out $w_s \in B(z_0, r)$ uses geodesic minimality to
obtain $d(w_s, z_j) \le d(w_s, z_0) \le r$ (since $d(v, w_s) + d(w_s, z_j) = d(v, z_j) \le
d(v, z_0) \le d(v, w_s) + d(w_s, z_0)$), giving $d(z_0, z_j) \le d(z_0, w_s) + d(w_s, z_j) \le
r + r = 2r$, which contradicts $d(z_0, z_j) > p + r$ when $r \le p$, but can hold with
$p + r < d(z_0, z_j) \le 2r$ when $p < r$.

In `Papers/arxiv_2104_10654/Claim3Counterexample.lean`
(`Papers.arxiv_2104_10654.claim3_counterexample_of_lt_modulus`), we construct an explicit
$29$-vertex connected simple graph $\Gamma$, a linear-order coarse $2$-selector $f$ of minimal
modulus $r = 2$, a $1$-step chain $z_0, \dots, z_{16}$ ($p = 1 < r$, $q = 7$, $m = 16$), and a
vertex $v$ at distance $4 > p + r$ from $P$ where $z_8$ achieves the minimum distance
$d(v, P) = d(v, z_8) = 4$ (with $d(v, z_i) = 4$ for $0 \le i \le 8$ and $d(v, z_i) = i - 4 > 4$
for $9 \le i \le 16$, so $q < 8 < m - q$), while $B(z_0, 3) \cap \{z_8, \dots, z_{16}\} = \emptyset$
and $B(z_{16}, 3) \cap \{z_0, \dots, z_9\} = \emptyset$.

### Resolution

1. **Assuming $r \le p$**: Claim 3 holds verbatim under the additional hypothesis $r \le p$
   (`Papers.arxiv_2104_10654.le_or_le_add_of_twoSelectorModulus_le` and
   `Papers.arxiv_2104_10654.le_or_sub_le_of_twoSelectorModulus_le` in
   `Papers/arxiv_2104_10654/SelectorClaims.lean`). In the main inductive construction of Section 2
   (`main.tex:386`), the paper sets $p = 2r + 1$, so $r \le p$ is always satisfied there.
2. **Arbitrary $p > 0$**: Replacing the endpoint-ball radius $p + r$ in the disjointness hypotheses
   by $2(p + r)$ makes Claim 3 hold for all $p > 0$ without requiring $r \le p$
   (`Papers.arxiv_2104_10654.le_or_le_add_of_ball_two_mul_disjoint`).

### 2. Disjunction Wording in Theorem 1(iii) (`main.tex:206-208`) and Theorem 2 (`main.tex:246-252`)

### Statement in source

In Section 1, Theorem 1(iii) (`main.tex:206-208`) states that $\Gamma$ is `"either bounded or
coarsely equivalent to \mathbb{N} and \mathbb{Z}"`, and Theorem 2(i)–(ii) (`main.tex:246-252`)
likewise writes `"coarsely equivalent to \mathbb{N} and \mathbb{Z}"`. By contrast, the abstract
(`main.tex:50`) and Section 3 (`main.tex:485-486`) state `"coarsely equivalent to \mathbb{N} or
\mathbb{Z}"`.

### Discrepancy and resolution

Because $\mathbb{N}$ and $\mathbb{Z}$ are not coarsely equivalent
(`Papers.arxiv_2104_10654.not_isCoarselyEquivalent_nat_int` in
`Papers/arxiv_2104_10654/CoarseSelectors.lean`, and
`Papers.arxiv_2104_10654.not_isCoarselyEquivalent_both_nat_and_int` in
`Papers/arxiv_2104_10654/GraphCoarse.lean`), no coarse space is coarsely equivalent to both
$\mathbb{N}$ and $\mathbb{Z}$. Both theorems hold with the disjunction (`or`), as formalized in
`Papers.arxiv_2104_10654.theorem_one_tfae_nat_or_int`, `Papers.arxiv_2104_10654.theorem_two_i`,
and `Papers.arxiv_2104_10654.theorem_two_ii` (`Papers/arxiv_2104_10654/MainTheorems.lean`).
