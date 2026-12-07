# An Axiomatic Derivation of Condorcet-Consistent Social Decision Rules (`arXiv:2111.14417v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An axiomatic derivation of Condorcet-consistent social decision rules* by Aurelien Mekuko Yonta, Matias Núñez, Issofa Moyouwou, and Nicolas Gabriel Andjiga (`arXiv:2111.14417v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Source**: Aurelien Mekuko Yonta, Matias Núñez, Issofa Moyouwou, and Nicolas Gabriel Andjiga, *An axiomatic derivation of Condorcet-consistent social decision rules*, `arXiv:2111.14417v1` (2021), https://arxiv.org/abs/2111.14417.

### Section 4, Rule $C_4$ (`001_11_2021_Condorcet_Axiomatic_Derivation.tex`, lines 946–957)

- **Compiled statement**: Under the standing assumptions of Section 2 ($n = \lvert N \rvert \ge 2$ voters, $m = \lvert A \rvert \ge 3$ alternatives, weak-order profiles $R \in W^N$, and nonempty-valued social decision rules $C : W^N \to 2^A \setminus \{\emptyset\}$), Section 4 defines the fourth independence example by
  \[
    \forall R \in W^N,\quad C_4(R) = \{x \in A \mid \forall y \in A,\ \exists i \in N,\ x \succ_{R_i} y\},
  \]
  describing $C_4(R)$ as the set of Pareto optimal alternatives in $R$ and asserting that $C_4$ satisfies TC, TA, TN, and TR while failing Condorcet consistency (and TM).
- **Discrepancy and Lean counterexamples**:
  1. Because strict preference $\succ_{R_i}$ is irreflexive, instantiating $y = x$ in $\{x \in A \mid \forall y \in A,\ \exists i \in N,\ x \succ_{R_i} y\}$ yields the empty set on every profile $R \in W^N$ (`Papers.arxiv_2111_14417.literalStrictParetoSet_eq_empty` in `Papers/arxiv_2111_14417/Independence.lean`), violating the nonemptiness requirement $C_4(R) \ne \emptyset$ of a social decision rule.
  2. Even if the universal quantification is restricted to $y \ne x$, on $N = \mathrm{Fin}\ 2$ ($n = 2 \ge 2$) and $A = \mathrm{Fin}\ 3$ ($m = 3 \ge 3$) at the universal-indifference profile $R \in W^N$ where all voters rank all alternatives as tied, no voter has a strict preference and $\{x \in A \mid \forall y \ne x,\ \exists i \in N,\ x \succ_{R_i} y\} = \emptyset$ (`Papers.arxiv_2111_14417.literalStrictParetoNe_universalIndiff_fin_eq_empty` in `Papers/arxiv_2111_14417/Independence.lean`).
- **Resolution**: Replacing $\succ_{R_i}$ with weak preference $\succcurlyeq_{R_i}$ gives the weak Pareto correspondence
  \[
    C_4(R) = \{x \in A \mid \forall y \in A,\ \exists i \in N,\ x \succcurlyeq_{R_i} y\}
    = \{x \in A \mid \neg \exists y \in A,\ \forall i \in N,\ y \succ_{R_i} x\}
  \]
  (`GameTheory.weakParetoSDR`), which is nonempty on every profile $R \in W^N$ and satisfies TC, TA, TN, TS, and TR while failing TM and Condorcet consistency whenever $n \ge 2$ and $m \ge 3$ (`Papers.arxiv_2111_14417.exists_sdr_drop_topMonotone`).

### Section 4, Rule $C_5$ (`001_11_2021_Condorcet_Axiomatic_Derivation.tex`, lines 958–974)

- **Compiled statement**: Under the same standing assumptions ($n \ge 2$, $m \ge 3$), Section 4 defines the fifth independence example by the displayed piecewise formula (lines 962–969)
  \[
    \forall R \in W^N,\quad C_5(R) =
    \begin{cases}
      A \setminus \{x, y\} & \text{if } R = R^{\{x, y\}}, \\
      A & \text{otherwise},
    \end{cases}
  \]
  and then writes in prose (lines 971–973): *"Note that $C_5(R)$ is the set of all alternatives ranked first or second by at least one voter. It can be easily checked that $C_5$ satisfies TC, TA, TN and TM but fails to be Condorcet-consistent."*
- **Discrepancy and Lean counterexamples**:
  1. The prose identification with alternatives ranked first or second by at least one voter disagrees with the displayed formula $C_5(R)$ in both directions:
     - On $N = \mathrm{Fin}\ 2$ and $A = \mathrm{Fin}\ 3$ with the unanimous linear profile $R_i = (0 \succ 1 \succ 2)$, we have $R = R^{\{0, 1\}}$ (`x = 0 ≠ 1 = y`), so the displayed formula yields $C_5(R) = \{2\}$, which is the exact complement of the set $\{0, 1\}$ of alternatives ranked first or second by at least one voter (`Papers.arxiv_2111_14417.complementTwoProfileSDR_ne_topTwoRanked_finThree` in `Papers/arxiv_2111_14417/RationalityIndependence.lean`).
     - Even off the $2$-profile set $W_2^N$, on $N = \mathrm{Fin}\ 2$ and $A = \mathrm{Fin}\ 4$ with $R_0 = (0 \succ 1 \succ 2 \succ 3)$ and $R_1 = (0 \succ 2 \succ 1 \succ 3)$, we have $R \notin W_2^N$, so the displayed formula yields $C_5(R) = A$, which contains $3$, whereas alternative $3$ is ranked fourth by both voters (`Papers.arxiv_2111_14417.complementTwoProfileSDR_ne_topTwoRanked_nonTwoProfile_finFour` in `Papers/arxiv_2111_14417/RationalityIndependence.lean`).
     (Moreover, the literal rule "ranked first or second by at least one voter" would return $\{x, y\}$ on $R^{\{x, y\}}$, satisfying TR rather than refuting it.)
  2. In the case condition $R = R^{\{x, y\}}$ of line 964, $\{x, y\}$ must be read as an unordered two-element pair ($x \ne y$): on $N = \mathrm{Fin}\ 2$ and $A = \mathrm{Fin}\ 3$ with $R_i = (0 \succ 1 \succ 2)$, both $R = R^{\{0, 0\}}$ and $R = R^{\{0, 1\}}$ hold simultaneously while $A \setminus \{0\} = \{1, 2\} \ne \{2\} = A \setminus \{0, 1\}$ (`Papers.arxiv_2111_14417.topShiftProfile_diag_not_distinct_pair_finThree`).
- **Resolution**: Formalizing the displayed piecewise rule with explicit $x \ne y$ (`Papers.arxiv_2111_14417.complementTwoProfileSDR` in `Papers/arxiv_2111_14417/RationalityIndependence.lean`, where `pair_eq_of_eq_topShiftProfile` guarantees uniqueness of $\{x, y\}$) satisfies TC, TA, TN, TS, and TM while failing Condorcet consistency and TR whenever $n \ge 2$ and $m \ge 3$ (`Papers.arxiv_2111_14417.exists_sdr_drop_topRational`).

## Source & Attribution

- **Title**: *An axiomatic derivation of Condorcet-consistent social decision rules*
- **Author(s)**: Aurelien Mekuko Yonta, Matias Núñez, Issofa Moyouwou, Nicolas Gabriel Andjiga
- **Copyright**: Copyright © 2021 Aurelien Mekuko Yonta, Matias Núñez, Issofa Moyouwou, Nicolas Gabriel Andjiga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.14417 (`arXiv:2111.14417v1`); arXiv cs.GT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, propositions, independence constructions, and characterization theorems from Sections 2–5 of `arXiv:2111.14417v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without additional axioms or open-conjecture hypotheses:

- **Shared social-choice carriers (`PaperLib/Optimization/GameTheory/SocialChoice.lean`)**: Weak-order preferences (`GameTheory.WeakOrderPref`), unrestricted and restricted social decision rules (`GameTheory.SocialDecisionRule`, `GameTheory.RestrictedSDR`), pairwise majority vote counts and Condorcet winners (`GameTheory.strictPrefCount`, `GameTheory.BeatsMajority`, `GameTheory.IsCondorcetWinner`, `GameTheory.condorcetWinners`, `GameTheory.condorcetDomain`, `GameTheory.IsCondorcetConsistent`, `GameTheory.IsCondorcetConsistentOn`), positional scoring rules (`GameTheory.altRank`, `GameTheory.IsScoringVector`, `GameTheory.positionalScore`, `GameTheory.scoringWinners`), weak Pareto optimality (`GameTheory.weakParetoSet`, `GameTheory.weakParetoSDR`), and Maskin monotonicity (`GameTheory.IsMaskinShift`, `GameTheory.IsMaskinMonotone`, `GameTheory.IsMaskinMonotoneOn`).
- **Section 2 & Remark 1 (`Papers/arxiv_2111_14417/Defs.lean`)**: Partition concatenation (`lexSplitPref`), top-shift and bottom-shift profiles (`topShiftProfile`, `bottomShiftProfile`), linear-order profiles and $L$-scoring rules (`IsLinearProfile`, `IsLScoringSDR`), the nice set (`niceSet`), weak top consistency (`IsWeakTopConsistent`), top consistency (`IsTopConsistent`), $2$-profiles (`IsTwoProfile`), top neutrality/anonymity/symmetry (`IsTopNeutral`, `IsTopAnonymous`, `IsTopSymmetric`), additional support and top monotonicity (`IsAdditionalSupport`, `IsTopMonotone`), top rationality (`IsTopRational`), Remark 1 on `CW(R^{\{x, y\}})` (`condorcetWinners_topShiftProfile_cases`, `condorcetWinners_topShiftProfile_nonempty`, `apply_topShiftProfile_eq_condorcetWinners`), and the restricted Condorcet-domain counterparts (`niceSetOn`, `IsWeakTopConsistentOn`, `IsTopConsistentOn`, `IsTopNeutralOn`, `IsTopAnonymousOn`, `IsTopSymmetricOn`, `IsTopMonotoneOn`, `IsTopRationalOn`).
- **Section 3.1 (`Papers/arxiv_2111_14417/TopConsistency.lean`)**: Every Condorcet-consistent SDR satisfies top consistency (`isTopConsistent_of_isCondorcetConsistent`, Proposition 1), whereas for $\lvert A \rvert \ge 3$ and $\lvert N \rvert \ge 2$ with $\lvert N \rvert \ne 3$, every $L$-scoring SDR fails top consistency (`not_isTopConsistent_of_isLScoringSDR`, Proposition 2).
- **Sections 3.2 & 3.3 (`Papers/arxiv_2111_14417/Characterization.lean`)**: Consequences of top monotonicity and top rationality (`topShiftProfile_subset_pair_of_isTopMonotone_of_isTopRational`, Proposition 3; `apply_topShiftProfile_eq_of_eqOn_pair`, Proposition 4), inclusion of Condorcet winners (`mem_of_isCondorcetWinner_of_axioms`, Proposition 5), and the unrestricted characterization $C \text{ is Condorcet-consistent} \iff \text{TC} \wedge \text{TS} \wedge \text{TM} \wedge \text{TR}$ (`isCondorcetConsistent_iff`, Theorem 1).
- **Section 4 (`Papers/arxiv_2111_14417/Independence.lean`, `Papers/arxiv_2111_14417/RationalityIndependence.lean`)**: Logical independence of TC (even weakened to WTC), TA, TN, TM, and TR for $\lvert N \rvert \ge 2$ and $\lvert A \rvert \ge 3$ via rules $C_1$–$C_5$ (`independence_of_axioms`), together with documented statement discrepancies and Lean counterexamples for the printed strict-preference formula of $C_4$ and the prose characterization of $C_5$ (see `## Formalization Notes`).
- **Section 5 (`Papers/arxiv_2111_14417/MaskinMonotonicity.lean`)**: Maskin monotonicity of Condorcet-consistent rules on the Condorcet domain $W_*^N$ (`isMaskinMonotoneOn_of_isCondorcetConsistentOn`, Proposition 6), failure of Maskin monotonicity on the unrestricted domain $W^N$ for $\lvert N \rvert \ge 3$, $\lvert N \rvert \ne 4$, and $\lvert A \rvert \ge 3$ (`not_isMaskinMonotone_of_isCondorcetConsistent`, Proposition 7), derivation of TC from WTC and MM (`isTopConsistent_of_isWeakTopConsistent_of_isMaskinMonotone`, `isTopConsistentOn_of_isWeakTopConsistentOn_of_isMaskinMonotoneOn`, Proposition 8), and the Condorcet-domain characterization $C \text{ is Condorcet-consistent on } W_*^N \iff \text{WTC} \wedge \text{TS} \wedge \text{TM} \wedge \text{TR} \wedge \text{MM}$ (`isCondorcetConsistentOn_condorcetDomain_iff`, Theorem 2).

## Module Map

- `Papers/arxiv_2111_14417.lean`: Top-level entry module re-exporting all modules of the paper formalization.
- `Papers/arxiv_2111_14417/Defs.lean`: Notations, top-shift profiles, Remark 1, and unrestricted/Condorcet-domain axioms.
- `Papers/arxiv_2111_14417/TopConsistency.lean`: Section 3.1 (Propositions 1 and 2).
- `Papers/arxiv_2111_14417/Characterization.lean`: Sections 3.2 and 3.3 (Propositions 3–5 and Theorem 1).
- `Papers/arxiv_2111_14417/Independence.lean`: Section 4 (Independence of `TC`/`WTC`, `TA`, `TN`, and `TM` via rules $C_1$–$C_4$).
- `Papers/arxiv_2111_14417/RationalityIndependence.lean`: Section 4 (Rule $C_5$ for `TR`, `C₅` counterexamples, and `independence_of_axioms`).
- `Papers/arxiv_2111_14417/MaskinMonotonicity.lean`: Section 5 (Propositions 6–8 and Theorem 2).
- `## Formalization Notes`: Statement discrepancy notes and counterexamples for Section 4, Rules $C_4$ and $C_5$.
