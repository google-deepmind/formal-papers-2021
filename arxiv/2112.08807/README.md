# On $d$-Panconnected Tournaments with Large Semidegrees (`arXiv:2112.08807`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samvel Kh. Darbinyan and Gregory Z. Gutin, *"On $d$-panconnected tournaments with large semidegrees"*, `arXiv:2112.08807` (staged 2022-08-01 post-referee revision `arXiv:2112.08807v1`; published in *Discrete Mathematics*, DOI: https://doi.org/10.1016/j.disc.2022.112931).

## Scope

- **Axioms**: Every definition, lemma, proposition, theorem, corollary, remark, sharpness witness, and counterexample in `Papers.arxiv_2112_08807` and the companion `PaperLib.Combinatorics.Digraph` modules is proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** megatheorem axioms, **zero** conditional/conjecture hypotheses, and **zero** `sorry`s.
- **Canonical carriers**: Stated directly on universe-polymorphic `Digraph V` carriers (`PaperLib.Combinatorics.Digraph.{Basic,DirectedPathCycle,Tournament,Panconnectivity,TournamentRegularity}`), including `Digraph.IsTournament`, `Digraph.IsRegularTournament`, `Digraph.IsAlmostRegularTournament`, `Digraph.irregularity`, `Digraph.HasDirectedPathOfLength`, `Digraph.HasDirectedCycleOfArc`, `Digraph.IsDStronglyPanconnected`, `Digraph.IsStronglyPanconnected`, `Digraph.IsDArcPancyclic`, and `Digraph.IsArcPancyclic`.
- **Formalization notes**: Three minor statement discrepancies in `main.tex` (`arXiv:2112.08807v1`) are documented with compiling counterexamples in `## Formalization Notes`.

## Formalization Notes

The notes below record three statement discrepancies encountered while formalizing the compiled source `main.tex` (Samvel Kh. Darbinyan and Gregory Z. Gutin, *"On $d$-panconnected tournaments with large semidegrees"*, `arXiv:2112.08807v1`, updated 2022-08-01; DOI `10.1016/j.disc.2022.112931`), together with their repaired Lean 4 formulations and compiling counterexamples on `Digraph` under standard Lean axioms. All three items apply to the staged `arXiv:2112.08807v1` source (`NOTICE` records `arXiv ID: 2112.08807` and `Publication Date: 2022-08-01`).

### 1. Theorem 1.6 (`main.tex` L136–138) and Abstract `(b)` (`main.tex` L58): Exceptional Family `{G - S | G ∈ \cal G}` vs. `\cal G`

- **Compiled source statement**: Theorem 1.6 (`main.tex` L136–138; cf. Abstract `(b)` at L58) states that if $T$ is an $m$-irregular tournament of order $p$ with $p + m \ge 11$ and $m \le \frac{1}{5}(p - 3)$, then $T$ is strongly panconnected *"or belongs to the family $\mathcal{G}$ of tournaments defined in Section 3"*.
- **Note**: In Section 3 (`main.tex` L238), every tournament $G \in \mathcal{G}$ is **regular** ($i(G) = 0$) of order $6k + 3$ with a distinguished $k$-element subset $S \subset V(G)$, whereas as noted in Remark 3 (`main.tex` L242–243, citing Thomassen [17]), it is the deleted $k$-irregular subtournaments $G - S$ ($G \in \mathcal{G}$) of order $p = 5k + 3$ and irregularity $m = k = \frac{1}{5}(p - 3)$ that fail to be $3$-strongly panconnected. In the proof of Theorem 1.6 (`main.tex` L140–146), it is the regular super-tournament $\hat{T}$ of order $p + m = 6k + 3$ (obtained via Moon's theorem) that belongs to $\mathcal{G}$, so $T = \hat{T} - S$ belongs to $\{G - S \mid G \in \mathcal{G}\}$ rather than $\mathcal{G}$ whenever $m \ge 1$.
- **Compiling counterexamples**: For $k = 2$, `Papers.arxiv_2112_08807.familyGMinusSWitnessTwo` on `Fin 13` (`Papers/arxiv_2112_08807/SharpnessWitnesses.lean`) is a tournament of order $p = 13$ with irregularity $m = 2$, satisfying $p + m = 15 \ge 11$ and $5m + 3 = 13 \le p$, yet it is neither strongly panconnected nor regular (hence not in $\mathcal{G}$):
  - `Papers.arxiv_2112_08807.theorem_1_6_literal_eq_false`
  - `Papers.arxiv_2112_08807.theorem_1_6_literal_le_false`
- **Formalization**: `Papers.arxiv_2112_08807.theorem_1_6` and `Papers.arxiv_2112_08807.theorem_1_6_eq` (`Papers/arxiv_2112_08807/PanconnectedTheorems.lean`) state the exceptional branch using `Papers.arxiv_2112_08807.IsFamilyGMinusS T` ($\{G - S \mid G \in \mathcal{G}\}$).

### 2. Remark 2 (`main.tex` L149–152): Semidegree Reformulation Order Condition and Exceptional Family

- **Compiled source statement**: Remark 2 (`main.tex` L149–152) reformulates Theorem 1.6 in terms of semidegrees: if every vertex of a tournament $T$ of order $p$ has outdegree and indegree between $\frac{1}{3}(p + 1)$ and $\frac{2}{3}(p - 2)$ (respectively, between $\frac{1}{5}(2p - 1)$ and $\frac{1}{5}(3p - 4)$), *"then the assertion of Theorem 1.6 holds"*.
- **Note**:
  1. Inheriting the wording of Theorem 1.6, the literal conclusion writes $\mathcal{G}$ instead of $\{G - S \mid G \in \mathcal{G}\}$, which fails on `familyGMinusSWitnessTwo` ($p = 13$, outdegrees and indegrees in $[5, 7]$) even when $p + i(T) \ge 11$ holds.
  2. Unlike Theorem 1.6, the displayed italicized sentence in Remark 2 does not repeat the order hypothesis $p + i(T) \ge 11$. At $p = 5$, the regular cyclic tournament `Digraph.cycTournamentFinFive` ($i(T) = 0$, $d^+(v) = d^-(v) = 2$ for every vertex $v$) satisfies both semidegree intervals ($\frac{5 + 1}{3} = 2 \le 2 \le 2 = \frac{2(5 - 2)}{3}$ and $\frac{9}{5} \le 2 \le \frac{11}{5}$), yet it is neither $4$-strongly panconnected, nor $3$-strongly panconnected, nor in $\{G - S \mid G \in \mathcal{G}\}$ (whose members have order $5k + 3 \ge 8$).
- **Compiling counterexamples**:
  - `Papers.arxiv_2112_08807.remark_2_literal_false` (`Papers/arxiv_2112_08807/SharpnessWitnesses.lean`, at $p = 13$ with $p + i(T) = 15 \ge 11$)
  - `Papers.arxiv_2112_08807.remark_2_first_branch_without_order_false` (`Papers/arxiv_2112_08807/SmallOrders.lean`, at $p = 5$)
  - `Papers.arxiv_2112_08807.remark_2_second_branch_repaired_family_without_order_false` (`Papers/arxiv_2112_08807/SmallOrders.lean`, at $p = 5$)
- **Formalization**: `Papers.arxiv_2112_08807.remark_2` (`Papers/arxiv_2112_08807/PanconnectedTheorems.lean`) retains Theorem 1.6's order hypothesis `11 ≤ Fintype.card V + T.irregularity` and states the second branch with `Papers.arxiv_2112_08807.IsFamilyGMinusS T`.

### 3. Lemma 3.1(v) (`main.tex` L226) and Case 11.2 (`main.tex` L702): Two-Sided Semidegree Bound

- **Compiled source statement**: Lemma 3.1(v) (`main.tex` L226) states: *"Let $T$ be a non-regular tournament. If for all $v \in V(T)$, $d^-(v) < \frac{1}{2}(p + 1)$ (or $d^+(v) < \frac{1}{2}(p + 1)$), then $T$ is almost regular."* This one-sided version is invoked on `main.tex` L702 inside Case 11.2 of the proof of Theorem 1.5.
- **Note**: On even order $p = 2m$, the strict inequality $d^-(v) < \frac{1}{2}(2m + 1) = m + \frac{1}{2}$ is equivalent to $d^-(v) \le m$, which bounds indegrees from above without bounding them from below (equivalently, without bounding $d^+(v) = 2m - 1 - d^-(v)$ from above). For $p = 4$ ($m = 2$), the tournament `Digraph.finFourSourceOverCycThree` on `Fin 4` consisting of a source dominating a directed $3$-cycle has indegree sequence $(0, 2, 2, 2)$ — every vertex satisfies $2 d^-(v) \le 4 < 5 = p + 1$ — yet its outdegree sequence is $(3, 1, 1, 1)$ and its irregularity is $3 \ne 1$. Dualizing reverses indegree and outdegree. Both upper bounds ($d^-(v) < \frac{1}{2}(p + 1)$ **and** $d^+(v) < \frac{1}{2}(p + 1)$ for all $v \in V(T)$) are needed to force almost regularity.
- **Compiling counterexamples**:
  - `Papers.arxiv_2112_08807.lemma_3_1_v_literal_inDegree_false` (`Papers/arxiv_2112_08807/Preliminaries.lean`)
  - `Papers.arxiv_2112_08807.lemma_3_1_v_literal_outDegree_false` (`Papers/arxiv_2112_08807/Preliminaries.lean`)
- **Formalization**: `Papers.arxiv_2112_08807.lemma_3_1` (`Papers/arxiv_2112_08807/Preliminaries.lean`) states part `(v)` with both `∀ v, 2 * T.inDegree v < Fintype.card V + 1` and `∀ v, 2 * T.outDegree v < Fintype.card V + 1` (matching `Digraph.IsTournament.isAlmostRegularTournament_of_forall_two_mul_lt_card_add_one`), while Claim 11 (`main.tex` L684–715, Case 11.2) is proved directly under standard Lean axioms without appealing to one-sided Lemma 3.1(v), via the indegree-deficit identity $\sum_{u \in V(T^1)} (t - d^-(u, V(T^1))) = t$ on $T^1$ of even order $2t$ combined with Proposition 1(i).

## Source & Attribution

- **Title**: *On d-panconnected tournaments with large semidegrees*
- **Author(s)**: Samvel Kh. Darbinyan, Gregory Z. Gutin
- **Copyright**: Copyright © 2022 Samvel Kh. Darbinyan, Gregory Z. Gutin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.08807 (`arXiv:2112.08807`, staged 2022-08-01 revision `arXiv:2112.08807v1`); DOI: https://doi.org/10.1016/j.disc.2022.112931; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Reusable `PaperLib` Foundations

- `PaperLib/Combinatorics/Digraph/Panconnectivity.lean`: fixed-length simple directed paths (`Digraph.HasDirectedPathOfLength`), arc-pinned directed cycles (`Digraph.HasDirectedCycleOfArc`), path–cycle equivalence, $d$-strong panconnectivity (`Digraph.IsDStronglyPanconnected`, `Digraph.IsStronglyPanconnected`), $d$-arc pancyclicity (`Digraph.IsDArcPancyclic`, `Digraph.IsArcPancyclic`), the bridge from $d$-strong panconnectivity to $(d + 1)$-arc pancyclicity, inductive path extension (`Digraph.isDStronglyPanconnected_of_extend`), and canonical witnesses (`Digraph.cycTournamentFinFive`).
- `PaperLib/Combinatorics/Digraph/TournamentRegularity.lean`: tournament irregularity (`Digraph.irregularity`), regular and almost regular tournaments (`Digraph.IsRegularTournament`, `Digraph.IsAlmostRegularTournament`), parity (`Digraph.IsTournament.odd_card_add_irregularity`), semidegree dichotomies, arc $3$-cycles in regular tournaments, and Moon's theorem (`Digraph.IsTournament.exists_regular_super_tournament_on_sum`, `Digraph.IsTournament.exists_regular_super_tournament`) proved constructively via Hakimi's outdegree realization criterion.

## Paper Module & Theorem Map (`namespace Papers.arxiv_2112_08807`)

| Module | Source correspondence (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2112_08807/Defs.lean` | Section 2 terminology & notation (L187–206) | `DominatesSet`, `outNeighborFinset`, `inNeighborFinset`, `twoStepOutFinset`, `twoStepInFinset`, `IsRegularOn`, `pathSlice`, `hasDirectedPathOfLength_induce_compl_of_blocks` |
| `Papers/arxiv_2112_08807/FamilyG.lean` | Section 3 Definition of $\mathcal{G}$, observation (L240), Remark 3 (L242–243) | `IsFamilyGPartition`, `IsFamilyGTournament`, `IsFamilyGMinusS`, `iso_isFamilyGTournament_iff`, `iso_isFamilyGMinusS_iff`, `IsFamilyGMinusS.exists_card_and_irregularity`, `IsFamilyGPartition.not_hasDirectedPathOfLength_three`, `IsFamilyGMinusS.not_isStronglyPanconnected` |
| `Papers/arxiv_2112_08807/PathSurgeryLemmas.lean` | Section 3 Lemmas 3.3 & 3.4 (, L318–390) | `exists_isDirectedPathFromTo_subset_of_blocks`, `lemma_3_3`, `lemma_3_4` |
| `Papers/arxiv_2112_08807/Preliminaries.lean` | Section 3 Lemmas 3.1 & 3.2 (, L214–282) | `lemma_3_1`, `lemma_3_1_v_literal_inDegree_false`, `lemma_3_1_v_literal_outDegree_false`, `exists_hasDirectedPathOfLength_three_or_isFamilyGPartition`, `lemma_3_2_i`, `lemma_3_2_ii`, `lemma_3_2` |
| `Papers/arxiv_2112_08807/SmallOrders.lean` | Small-order base cases ($p \le 5$, $p = 7$, $p = 8$), $\mathcal{G} - S$ arc $4$-cycles, Remark 2 $p = 5$ order witnesses | `isArcPancyclic_of_card_le_five`, `isStronglyPanconnected_of_card_eq_seven`, `IsFamilyGMinusS.hasDirectedCycleOfArc_four`, `IsFamilyGMinusS.isDArcPancyclic_four_of_isDStronglyPanconnected_four`, `isDArcPancyclic_four_of_card_eq_eight`, `remark_2_first_branch_without_order_false`, `remark_2_second_branch_repaired_family_without_order_false` |
| `Papers/arxiv_2112_08807/SharpnessWitnesses.lean` | Remark 3 odd-$n$ (L164–177), Lemma 3.2(ii) sharpness (L285–298), Remark 4 (L830–836), literal  disproofs | `cycRegTournament`, `familyGWitnessOne`, `familyGMinusSWitnessOne`, `familyGWitnessTwo`, `familyGMinusSWitnessTwo`, `theorem_1_6_literal_eq_false`, `theorem_1_6_literal_le_false`, `remark_2_literal_false`, `remark3Tournament11_sharpness`, `remark4Tournament9_sharpness`, `lemma32iiSharpness11_sharpness`, `lemma32iiOrderSharpness9_sharpness`, `theorem_1_5_joint_nonvacuity` |
| `Papers/arxiv_2112_08807/CompanionSharpness.lean` | Remark 3 even-$n$ order $13$ (L164–166), Lemma 3.2(ii) order $7$ (L283–289) & `(b)` order $15$ (L300–314) | `remark3InNeighbors13`, `remark3Tournament13`, `remark3Tournament13_sharpness`, `lemma32iiOrderSharpness7`, `lemma32iiOrderSharpness7_sharpness`, `lemma32iiSharpness15InNeighbors`, `lemma32iiSharpness15`, `lemma32iiSharpness15_sharpness` |
| `Papers/arxiv_2112_08807/BoundaryClaims.lean` | Section 4 Claims 1–4, canonical pivot $\alpha$ & eq. (12), Facts 1–2, Proposition 1 (L395–548) | `pathComplement`, `claim_1`, `claim_2`, `claim_3`, `claim_4`, `fact_1`, `sectionFourAlpha`, `sectionFourAlpha_spec`, `fact_2`, `sectionFourB`, `proposition_1` |
| `Papers/arxiv_2112_08807/CaseOneSetsBM.lean` | Section 4 Case I sets $B, M$, Claims 5–9, Proposition 2 (L551–660) | `claim_5`, `claim_6`, `three_le_alpha_of_caseI`, `claim_7`, `sectionFourM`, `proposition_2`, `claim_8`, `claim_9`, `sectionFourM_nonempty` |
| `Papers/arxiv_2112_08807/CaseOneSetsWF.lean` | Section 4 Case I sets $W, F$, offset $s$, Claims 10–13 (L661–769) | `sectionFourW`, `sectionFourS`, `claim_10`, `claim_11`, `sectionFourF`, `claim_12`, `claim_13` |
| `Papers/arxiv_2112_08807/MainProof.lean` | Section 4 Cases I.1, I.2, II & Theorem 1.5 (L121–123, L772–828) | `right_four_dominates_pathComplement`, `three_le_sectionFourAlpha`, `case_one_contradiction`, `case_two_contradiction`, `regular_compl_path_extend`, `theorem_1_5` |
| `Papers/arxiv_2112_08807/PanconnectedTheorems.lean` | Section 1 Theorems 1.1–1.3, Corollary 1.4, Remark 1, Theorem 1.6, Remark 2, consequences `(i)–(iii)` (L86–161) | `isStronglyPanconnected_of_card_eq_nine`, `theorem_1_3`, `remark_1`, `theorem_1_6_eq`, `theorem_1_6`, `remark_2`, `alspach_regular_isArcPancyclic`, `alspach_reid_roselle_regular_isStronglyPanconnected`, `jacobsen_almostRegular_isDArcPancyclic_four`, `darbinyan_almostRegular_isStronglyPanconnected`, `theorem_1_1`, `theorem_1_2`, `corollary_1_4` |
| `Papers/arxiv_2112_08807.lean` | Top-level paper export module | Re-exports all modules in `Papers/arxiv_2112_08807/` |
