# Condition (C) for Acyclic Collective Preferences in Guilbaud Voting Systems (`arXiv:2106.07646v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Labib Haddad, *"Comments on Sen's restricted preferences and rational choice"*, `arXiv:2106.07646v1` (`main.tex`).

### 1. Second-Rank Characterization in $\mathbb{Z}/6\mathbb{Z}$ (`main.tex`, line 184)

- **Compiled source statement**: In Section *"The problem"* (`main.tex`, line 184), after introducing the $\mathbb{Z}/6\mathbb{Z}$ labeling `1: a > b > c`, `2: a > c > b`, `3: c > a > b`, `4: c > b > a`, `5: b > c > a`, `6 (= 0): b > a > c` and noting that rankings $p$ and $p + 3$ are opposite, the text states:
  > *"Thus, in particular, the same candidate occupies the second rank in two different rankings, $p$ and $q$, if and only if we have $p + q = 3$, i.e., when the two rankings $p$ and $q$ are opposite."*
- **Note**: In $\mathbb{Z}/6\mathbb{Z}$, opposite rankings are related by $q = p + 3$ (equivalently $p - q = 3$, since $-3 \equiv 3 \pmod 6$), not $p + q = 3$. Because $p + q = 3$ pairs $\{1, 2\}$, $\{0, 3\}$, and $\{4, 5\}$, both directions of the stated equivalence fail for distinct profiles $p \neq q$:
  1. Profiles $p = 1$ (`a > b > c`) and $q = 4$ (`c > b > a`) are distinct and share the second-rank candidate $b$, yet $1 + 4 = 5 \neq 3$ in $\mathbb{Z}/6\mathbb{Z}$.
  2. Profiles $p = 1$ (`a > b > c`) and $q = 2$ (`a > c > b`) are distinct and satisfy $1 + 2 = 3$ in $\mathbb{Z}/6\mathbb{Z}$, yet have different second-rank candidates ($b \neq c$).
- **Lean formalization (`Papers/arxiv_2106_07646/CyclicRankings.lean`)**:
  - Counterexamples: `Papers.arxiv_2106_07646.errata_secondCand_one_eq_four_and_add_ne_three` and `Papers.arxiv_2106_07646.errata_add_eq_three_secondCand_one_ne_two`.
  - Sharp characterization: `Papers.arxiv_2106_07646.secondCand_eq_iff_sub_eq_three` (`secondCand p = secondCand q ↔ p - q = 3` for `p ≠ q`) and `Papers.arxiv_2106_07646.secondCand_eq_iff_eq_add_three` (`secondCand p = secondCand q ↔ q = p + 3` for `p ≠ q`).

## Source & Attribution

- **Title**: *Comments on Sen's restricted preferences and rational choice*
- **Author(s)**: Labib Haddad
- **Copyright**: Copyright © 2021 Labib Haddad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07646 (`arXiv:2106.07646v1`); arXiv math.HO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, constructions, proofs, and remarks in Labib Haddad's note *"Comments on Sen's restricted preferences and rational choice"* (`arXiv:2106.07646v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2106_07646`.

In a **Guilbaud voting system** $(A, \mathcal{E})$, an assembly $A$ is equipped with a family $\mathcal{E} \subseteq \mathcal{P}(A)$ of *efficient coalitions* satisfying self-duality (`C1`: $K \in \mathcal{E} \iff K^c \notin \mathcal{E}$) and monotonicity (`C2`: $K \in \mathcal{E} \land K \subseteq L \implies L \in \mathcal{E}$). When three candidates $\{a, b, c\}$ are compared pairwise by dichotomous votes of $(A, \mathcal{E})$, the six strict linear rankings are indexed by $\mathbb{Z}/6\mathbb{Z}$ (`1: a > b > c`, `2: a > c > b`, `3: c > a > b`, `4: c > b > a`, `5: b > c > a`, `6 = 0: b > a > c`). Letting $K(p)$ denote the coalition of voters with profile $p \in \mathbb{Z}/6\mathbb{Z}$ and $K(p, q, r) = K(p) \cup K(q) \cup K(r)$, Haddad proves that **Condition (C)** — the existence of $p \in \mathbb{Z}/6\mathbb{Z}$ such that both $K(p, p + 1, p + 2) \in \mathcal{E}$ and $K(p + 1, p + 2, p + 3) \in \mathcal{E}$ — is necessary and sufficient for the collective pairwise preference of $(A, \mathcal{E})$ to be one of the six linear orders rather than a Condorcet cycle.

## Module Map

- [`Papers/arxiv_2106_07646.lean`](Papers/arxiv_2106_07646/): root export module importing all four submodules below.
- [`Papers/arxiv_2106_07646/GuilbaudVoting.lean`](Papers/arxiv_2106_07646/GuilbaudVoting.lean): defines `IsGuilbaudFamily` (`C1`, `C2`), proves basic coalition properties (emptiness exclusion, `Set.univ` membership, pairwise non-disjointness), constructs odd strict majority (`majorityFamily`), general finite majority with a casting vote (`castingVoteMajorityFamily`), dictatorship (`dictatorFamily`), and ultrafilter families (`isGuilbaudFamily_ultrafilter`), defines `prefDigraph` and `collectivePref`, proves `isTournament_collectivePref`, and bridges odd majority aggregation to `Digraph.majorityAdj`.
- [`Papers/arxiv_2106_07646/CyclicRankings.lean`](Papers/arxiv_2106_07646/CyclicRankings.lean): constructs the bijection `zmodSixEquivLinearOrder : ZMod 6 ≃ LinearOrder (Fin 3)` (and `rankingVia` for arbitrary three-element candidate types), proves neighbor-swap (`ranking_succ_same_top_or_bottom`) and opposite-order (`ranking_add_three_lt_iff`) properties, establishes the sharp second-rank characterization (`secondCand_eq_iff_sub_eq_three`) together with counterexamples to the compiled $p + q = 3$ typo (`## Formalization Notes`), and classifies three-element tournaments into linear rankings vs. directed $3$-cycles (`IsCyclicThree`).
- [`Papers/arxiv_2106_07646/ConditionC.lean`](Papers/arxiv_2106_07646/ConditionC.lean): defines `coalition`, `coalition₂`, `coalition₃`, `ConditionCAt`, `ConditionC`, and `ConditionCVia`; formalizes Haddad's Case 1 (odd $p$) and Case 2 (even $p$) sufficiency proof (`collectivePref_eq_succ_or_add_two_of_conditionCAt`), candidate-relabeling necessity (`conditionC_of_collectivePref_eq_ranking`), the main equivalences (`conditionC_iff_exists_ranking`, `conditionC_iff_isTrans`, `conditionC_iff_not_isCyclicThree`, `conditionCVia_iff_isTrans`), and odd and casting-vote majority specializations.
- [`Papers/arxiv_2106_07646/Witnesses.lean`](Papers/arxiv_2106_07646/Witnesses.lean): instantiates the framework on concrete voter profiles (three-voter Condorcet cycle and linear majority, four-voter even majority failure vs. casting-vote majority, and dictatorships) and formalizes the comparison with Sen's triplewise value-restriction (`IsSenValueRestricted`, `conditionC_of_isSenValueRestricted`, and the five-voter strict separation witness `exists_majority_conditionC_not_isSenValueRestricted`).

## Scope & Notes

- **Axioms**: Every theorem in this formalization is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Note**: One arithmetic slip in the $\mathbb{Z}/6\mathbb{Z}$ second-rank characterization in `arXiv:2106.07646v1` (`p + q = 3` instead of `p - q = 3`, i.e., `q = p + 3`) is documented with compiling counterexamples and its sharp equivalence in `## Formalization Notes`.
