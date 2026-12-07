# A New Upper Bound for the Ramsey Number of Fans

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vojtěch Dvořák and Harry Metrebian, *"A new upper bound for the Ramsey number of fans"* (`arXiv:2109.07935v1`).

## Formalization Notes

All formal theorem, lemma, observation, and claim statements in `septemberv1.tex` (`arXiv:2109.07935v1`) hold unconditionally as stated. Below we record one proof-step discrepancy in Section 2 (with a compiling counterexample and adjusted formulation in `Papers/arxiv_2109_07935/Errata.lean`) and one minor wording typo in Section 4.3.

### 1. Proof of Lemma 2.3 (`septemberv1.tex`, line 166, `arXiv:2109.07935v1`)

#### Source Claim

Inside the proof of Lemma 2.3 (`septemberv1.tex`, lines 160–174), `H` is a graph on $2k$ vertices partitioned into a $k$-clique $A$ and an independent set $B$ of size $k$, with
$$d = \max_{v \in A} |N(v) \cap B| \ge \max_{w \in B} |\overline{N(w)} \cap A|, \qquad d \ge \frac{k}{2},$$
and $z \in A$ chosen so that $|N(z) \cap B| = d$. Assuming there is no matching of deficiency at most $d - k/2$ from $N(z) \cap B$ to $A \setminus \{z\}$, line 166 invokes Hall's theorem (Theorem 2.1) to assert that there exists $U \subseteq N(z) \cap B$ satisfying
$$|N(U) \cap A| < |U| - \left(d - \frac{k}{2}\right).$$

#### Discrepancy Explanation

Hall's theorem is applied with target set $A \setminus \{z\}$ rather than $A$. This directly gives a nonempty subset $U \subseteq N(z) \cap B$ satisfying
$$|N(U) \cap (A \setminus \{z\})| < |U| - \left(d - \frac{k}{2}\right).$$
However, every vertex $u \in U \subseteq N(z) \cap B$ is adjacent to $z \in A$, and $U$ is nonempty (since $d - k/2 \ge 0$), so $z \in N(U) \cap A$ always contributes $+1$ to $|N(U) \cap A|$ relative to $|N(U) \cap (A \setminus \{z\})|$. Consequently, the strict inequality on $N(U) \cap A$ can fail when equality holds after adding $z$. Notice that Lemma 2.3 itself remains completely valid as stated (`Papers.arxiv_2109_07935.bipartite_clique_indep_fan` in `Coverability.lean`).

#### Compiling Counterexample (`Papers/arxiv_2109_07935/Errata.lean`)

- Graph `Papers.arxiv_2109_07935.erratumGraphFin8` on `Fin 8` ($k = 4$, $d = 2$, $z = 0$) with $4$-clique `A₈ = {0, 1, 2, 3}`, $4$-element independent set `B₈ = {4, 5, 6, 7}`, and bipartite cross-edges $\{0, 1\} \times \{4, 5\}$ and $\{2, 3\} \times \{6, 7\}$.
- Every standing and local hypothesis of lines 156–166 is verified (`erratumGraphFin8_isClique_A`, `erratumGraphFin8_isIndepSet_B`, `erratumGraphFin8_card_neighborsIn_B_eq_two`, `erratumGraphFin8_compl_card_neighborsIn_A_le_two`, and `erratumGraphFin8_no_low_deficiency_matching`, since $N(0) \cap B_8 = \{4, 5\}$ has only $\{1\}$ as neighbors inside $A_8 \setminus \{0\}$).
- `Papers.arxiv_2109_07935.erratum_line166_counterexample` proves that no subset $U \subseteq N(0) \cap B_8$ satisfies $|N(U) \cap A_8| + (2 - 4/2) < |U|$, because $0 \in N(U) \cap A_8$ forces $|N(U) \cap A_8| \ge |U|$ (`erratumGraphFin8_card_le_card_neighborsIn_A`).

#### Sharp Amended Statement

- `Papers.arxiv_2109_07935.repaired_line166_inequality`: establishes existence of nonempty $U \subseteq N(z) \cap B$ with
  $$|N(U) \cap (A \setminus \{z\})| + (d - \lfloor k/2 \rfloor) < |U| \qquad \text{and} \qquad |N(U) \cap A| + (d - \lfloor k/2 \rfloor) \le |U|.$$
- `Papers.arxiv_2109_07935.repaired_line166_inequality_two_mul`: scaled-by-$2$ form capturing rational $k/2$ without parity assumptions, yielding $|N(U) \cap A| + (d - \lceil k/2 \rceil) \le |U|$ and $|N(U) \cap A| \le \lceil k/2 \rceil$.

### 2. Minor Wording Note in Section 4.3 (`septemberv1.tex`, line 389, `arXiv:2109.07935v1`)

At `septemberv1.tex` line 389 (end of Subsection 4.3, subcase $|S(v_2, A)| < |A \setminus C(v_2, A)|$), the proof text writes `"We construct a black fan centred at a_2"`, whereas the blades explicitly described in the next sentence—pairing $S(v_2, A) \setminus \{a_2\}$ with $A \setminus C(v_2, A)$ and pairing vertices inside the independent set $C \cap S(v_1, A)$ around $a_2 \in C \cap S(v_2, A)$—consist entirely of non-edges of $G$ and thus form a white fan (`friendshipGraph n ⊑ Gᶜ`), completely analogous to the construction at line 376. The formalization constructs this white fan directly in `Papers.arxiv_2109_07935.case_mid_unbalanced_deg` (`CasesLowAndMid.lean`).

## Source & Attribution

- **Title**: *A new upper bound for the Ramsey number of fans*
- **Authors**: Vojtěch Dvořák, Harry Metrebian
- **Copyright**: Copyright © 2021–2023 the authors (Vojtěch Dvořák and Harry Metrebian), retained under the Creative Commons Attribution 4.0 International License.
- **Source**: [arXiv:2109.07935](https://arxiv.org/abs/2109.07935) (formalized version: `arXiv:2109.07935v1`, `septemberv1.tex`); published in *European Journal of Combinatorics* ([DOI: 10.1016/j.ejc.2022.103680](https://doi.org/10.1016/j.ejc.2022.103680)).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original source work and this adapted formalization are provided without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2109_07935/*.lean`) and `README.md` constitute an AI-generated formalization adapted from the source preprint (`arXiv:2109.07935v1`), translating its definitions, lemmas, claims, and proofs into Lean 4.
- **Non-Endorsement Notice**: Adaptation and distribution under CC BY 4.0 do not imply any endorsement by or affiliation with the original authors or copyright holders.

## Mathematical Scope

This formalization provides an unconditional proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the main upper bound and every supporting lemma, observation, and claim in `arXiv:2109.07935v1`:

$$R(F_n) \le \frac{31}{6} n + 15 \qquad \text{for every } n \ge 1,$$

where $F_n = K_1 \vee n K_2$ is realized as `SimpleGraph.friendshipGraph n` and $R(F_n)$ as `SimpleGraph.edgeRamseyNumber₂ (friendshipGraph n) (friendshipGraph n)`.

- All results are proved directly from finite combinatorics, Hall's deficiency theorem, and the Gallai–Edmonds structure theorem, with zero extra axioms or open-conjecture hypotheses.
- The auxiliary Lin–Li bound $R(n K_2, F_n) \le 3n$ cited in Section 4.1 is proved unconditionally inside `HallAndMatching.lean` (`Papers.arxiv_2109_07935.linLi_matching_or_friendship`).
- The introductory lower bound $R(F_n) > 4n$ (`Papers.arxiv_2109_07935.four_mul_add_one_le_edgeRamseyNumber₂_friendshipGraph`) and the exact small-order evaluation $R(F_1) = 6$ (`Papers.arxiv_2109_07935.edgeRamseyNumber₂_friendshipGraph_one`) are also proved. Background historical bounds mentioned only in Section 1 and Section 5 prose (such as $R(nK_3) = 5n$, $R(B_n) \le 4n + 2$, and Chen–Yu–Zhao's $\frac{9}{2}n - 5 \le R(F_n) \le \frac{11}{2}n + 6$) are literature context rather than results proved in this paper.

## Module & Section Correspondence

| Source (`septemberv1.tex`, `arXiv:2109.07935v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Lower bound ($R(F_n) > 4n$) | `MainTheorem.lean` | `Papers.arxiv_2109_07935.four_mul_add_one_le_edgeRamseyNumber₂_friendshipGraph` |
| Section 1, Theorem 1.1 | `MainTheorem.lean` | `Papers.arxiv_2109_07935.ramsey_friendship_upper_bound`, `Papers.arxiv_2109_07935.ramsey_friendship_upper_bound_rat`, `Papers.arxiv_2109_07935.ramsey_friendship_upper_bound_real` |
| Section 2, Theorem 2.1 | `HallAndMatching.lean` | `Papers.arxiv_2109_07935.hall_matching_deficiency_iff`, `Papers.arxiv_2109_07935.hall_isMatchOn_deficiency_iff` |
| Section 2, Lemma 2.2 | `HallAndMatching.lean` | `Papers.arxiv_2109_07935.crucial_lemma`, `Papers.arxiv_2109_07935.exists_monochromatic_clique_of_not_friendshipGraph` |
| Section 4.1, Lin–Li bound $R(nK_2, F_n) \le 3n$ | `HallAndMatching.lean` | `Papers.arxiv_2109_07935.linLi_matching_or_friendship` |
| Section 2, Lemma 2.3 | `Coverability.lean` | `Papers.arxiv_2109_07935.bipartite_clique_indep_fan`, `Papers.arxiv_2109_07935.nat_ceil_three_fourths_sub_three_halves` |
| Section 2, Proof step line 166 (formalization note) | `Errata.lean` | `Papers.arxiv_2109_07935.erratumGraphFin8`, `Papers.arxiv_2109_07935.erratum_line166_counterexample`, `Papers.arxiv_2109_07935.repaired_line166_inequality` |
| Section 2, Sets $S(v, A), C(v, A)$ & Observation 2.4 | `Coverability.lean` | `Papers.arxiv_2109_07935.fanWitnessS`, `Papers.arxiv_2109_07935.fanWitnessC`, `Papers.arxiv_2109_07935.fanWitnessC_card_le` |
| Section 2, Definition 2.5 & Observation 2.6 | `Coverability.lean` | `Papers.arxiv_2109_07935.IsGreedyCoveringSeq`, `Papers.arxiv_2109_07935.IsTCoverable`, `Papers.arxiv_2109_07935.exists_isTCoverable`, `Papers.arxiv_2109_07935.le_of_isTCoverable_of_card_gt` |
| Subsections 4.3–4.4, shared 3-coverable extraction | `Coverability.lean` | `Papers.arxiv_2109_07935.exists_black_clique_T_of_coverable3`, `Papers.arxiv_2109_07935.IsRemovalIndepSet`, `Papers.arxiv_2109_07935.exists_white_clique_C_large`, `Papers.arxiv_2109_07935.exists_max_isRemovalIndepSet` |
| Subsection 4.1 (`d ≥ 11n/4 + 5`) | `CasesLowAndMid.lean` | `Papers.arxiv_2109_07935.case_very_unbalanced_deg` |
| Subsection 4.2 (`d < 11n/4 + 5`, `t ≥ 4`) | `CasesLowAndMid.lean` | `Papers.arxiv_2109_07935.case_high_coverability` |
| Subsection 4.3 (`8n/3 + 6 ≤ d < 11n/4 + 5`) | `CasesLowAndMid.lean` | `Papers.arxiv_2109_07935.claim_betterthantrivdegs`, `Papers.arxiv_2109_07935.claim_twothirds`, `Papers.arxiv_2109_07935.claim_s1s2`, `Papers.arxiv_2109_07935.claim_Texists`, `Papers.arxiv_2109_07935.claim_Cislarge`, `Papers.arxiv_2109_07935.case_mid_unbalanced_deg` |
| Subsection 4.4 (`d < 8n/3 + 6`, big 3-coverable) | `CaseBalancedThree.lean` | `Papers.arxiv_2109_07935.claim_fivesix`, `Papers.arxiv_2109_07935.claim_s1new`, `Papers.arxiv_2109_07935.claim_Texistsagain`, `Papers.arxiv_2109_07935.claim_Cislargeagain`, `Papers.arxiv_2109_07935.case_balanced_three_coverable` |
| Subsection 4.5 (`d < 8n/3 + 6`, big cliques 2-coverable) | `MainTheorem.lean` | `Papers.arxiv_2109_07935.claim_twocliqq`, `Papers.arxiv_2109_07935.claim_notalldisjoint`, `Papers.arxiv_2109_07935.claim_lastclaim`, `Papers.arxiv_2109_07935.case_balanced_two_coverable` |
| Small-order evaluations and witness bounds | `MainTheorem.lean` | `Papers.arxiv_2109_07935.edgeRamseyNumber₂_friendshipGraph_one`, `Papers.arxiv_2109_07935.exists_nontrivial_friendshipGraph_ramsey_witness` |
