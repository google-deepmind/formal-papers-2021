# The Curious Case of the Diamond Network (`arXiv:2107.02144v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the paper *"The Curious Case of the
Diamond Network"* by Allison Beemer and Alberto Ravagnani (`arXiv:2107.02144v1`), proved under standard
Lean axioms.

## Formalization Notes

The notes below record a statement note encountered while formalizing Allison Beemer and Alberto
Ravagnani, *"The Curious Case of the Diamond Network"* (`arXiv:2107.02144v1`, file `BR.tex`).

---

### 1. Theorem II.8 (``, `BR.tex` lines 301–309): Pairwise Incomparability (Antichain Condition) on Edge-Cuts

#### Source Location
- **Version**: `arXiv:2107.02144v1`
- **File and lines**: `BR.tex`, Section II, lines 301–309, Theorem II.8 (*The Singleton Cut-Set
  Bound*, ``).
- **Cited background reference**: A. Ravagnani and F. R. Kschischang, *"Adversarial network
  coding"*, IEEE Transactions on Information Theory, vol. 65, no. 1, pp. 198–219, 2018 (`[8]` /
  `\cite{RK18}`).

#### Description of the Discrepancy
Before stating Theorem II.8 (``), `BR.tex` (line 301) summarizes the notion of an
edge-cut from Ravagnani and Kschischang `[8]` as:

> *"Recall that an edge-cut between source $S$ and terminal $T$ is a set of edges whose removal
> would separate $S$ from $T$."*

Theorem II.8 then states that for any network $\mathcal{N}$ with edge set $\mathcal{E}$ and an
adversary $\mathbf{A}$ corrupting up to $t \ge 0$ edges from $\mathcal{U} \subseteq \mathcal{E}$,
$$\mathrm{C}_1(\mathcal{N}, \mathbf{A}) \le \min_{T \in \mathbf{T}} \min_{\mathcal{E}'}
  \left( |\mathcal{E}' \setminus \mathcal{U}| + \max\{0, |\mathcal{E}' \cap \mathcal{U}| - 2t\}
  \right),$$
where $\mathcal{E}' \subseteq \mathcal{E}$ ranges over all edge-cuts between $S$ and $T$.

In the underlying framework of `[8]` (Section IV.B), cut-sets used to factor the network channel
via the intermediate transfer map $\Omega[\mathcal{N}, \mathbf{A}, \mathcal{F}, \mathcal{E}' \to
\mathrm{in}(T)]$ are required to be pairwise incomparable under the edge-precedence partial order
$\preccurlyeq$ (an antichain cut-set: no directed path in $(\mathcal{V}, \mathcal{E})$ starts at an
edge $e_1 \in \mathcal{E}'$ and ends at a distinct edge $e_2 \in \mathcal{E}'$).

If $\mathcal{E}'$ is instead allowed to range over arbitrary (or even inclusion-minimal)
disconnecting edge sets containing comparable edges $e_1 \prec e_2$ with $e_1 \in \mathcal{E}' \cap
\mathcal{U}$ and $e_2 \in \mathcal{E}' \setminus \mathcal{U}$, a signal passing through the
vulnerable edge $e_1$ can branch directly to $T$ while also forwarding a copy to $\mathrm{src}(e_2)$,
where an intermediate node can compare it against an uncorrupted path from $S$ and send a 1-bit
corruption-location flag across the invulnerable edge $e_2$. This allows the one-shot capacity to
exceed $|\mathcal{E}' \setminus \mathcal{U}| + \max\{0, |\mathcal{E}' \cap \mathcal{U}| - 2t\}$.

#### Counterexample on Genuine Carriers (`Papers/arxiv_2107_02144/SingletonCutSetErratum.lean`)
In `Papers/arxiv_2107_02144/SingletonCutSetErratum.lean`, we construct a 4-vertex, 8-edge
communication network `counterexampleNetwork : AdversarialNetwork Node4 (Fin 8)` satisfying all
standing assumptions (A)–(F) of Definition II.1 (`counterexampleNetwork_isSingleSource`, with
`S = Node4.S`, $\mathbf{T} = \{\mathrm{Node4.T}\}$, intermediate vertices $V_1, V_2$):
- Edges out of $S$: $e_0 : S \to V_1$, $e_1 : S \to V_2$, $e_2 : S \to V_2$.
- Edge from $V_1$ to $V_2$: $e_3 : V_1 \to V_2$.
- Edges from $V_1$ to $T$: $e_4 : V_1 \to T$, $e_5 : V_1 \to T$.
- Edges from $V_2$ to $T$: $e_6 : V_2 \to T$, $e_7 : V_2 \to T$.
- Adversary `counterexampleAdversary : RestrictedAdversary (Fin 8)`: $t = 1$ corruption among the
  vulnerable edge set $\mathcal{U} = \{e_0, e_6\}$.
- Disconnecting edge set `counterexampleCut`: $\mathcal{E}' = \{e_0, e_6, e_7\}$.
  - `counterexampleCut_isDisconnecting` and `counterexampleCut_minimal` prove that $\mathcal{E}'$
    is an inclusion-minimal disconnecting edge set between $S$ and $T$ (note that $e_0 \prec e_7$
    via the path $S \xrightarrow{e_0} V_1 \xrightarrow{e_3} V_2 \xrightarrow{e_7} T$).
  - `singletonCutValue_counterexampleCut` shows that the Singleton cut value of $\mathcal{E}'$ is
    $$|\mathcal{E}' \setminus \mathcal{U}| + \max\{0, |\mathcal{E}' \cap \mathcal{U}| - 2t\}
      = |\{e_7\}| + \max\{0, |\{e_0, e_6\}| - 2\} = 1 + 0 = 1.$$
  - Over the alphabet $\mathcal{A} = \mathrm{Bool} \times \mathrm{Bool}$ ($|\mathcal{A}| = 4 \ge 2$),
    `counterexampleOuterCode_isUnambiguous` and `nonAntichainCounterexample_capacity_gt_cutValue`
    establish an explicit unambiguous outer code $C$ of size $|C| = 8$, yielding
    $$\mathrm{C}_1(\mathcal{N}, \mathbf{A}) \ge \log_4(8) = \frac{3}{2} > 1.$$

#### Amended Statement (`Papers/arxiv_2107_02144/SingletonCutSetErratum.lean`)
- `IsEdgeCut` defines an edge-cut $\mathcal{E}'$ between `N.source` and `t` as a disconnecting edge
  set (`IsDisconnectingEdgeSet`) whose edges are pairwise incomparable under `edgePrecedes`
  ($\forall e_1, e_2 \in \mathcal{E}',\; e_1 \preccurlyeq e_2 \to e_1 = e_2$).
- `card_le_pow_singletonCutValue_of_isEdgeCut` and `oneShotCapacity_le_singletonCutValue_of_isEdgeCut`
  prove Theorem II.8 under standard Lean axioms for all antichain edge-cuts `IsEdgeCut` (see also
  `AdversarialNetwork.singleton_cut_set_bound` for forward vertex cuts `IsForwardCut`).
- In Section VI (`Papers/arxiv_2107_02144/TwoLevelNetworks.lean`),
  `IsTwoLevelNetwork.isEdgeCut_twoLevelPartitionCut` and
  `IsTwoLevelNetwork.twoLevelCutSetBound_le_singletonCutValue` prove that in any two-level network,
  every 2-partition cut is an antichain edge-cut (`IsEdgeCut`) and minimizes the Singleton cut
  value over *all* disconnecting edge sets (`IsDisconnectingEdgeSet`), so all results in Sections
  III–VI hold without modification.

## Source & Attribution

- **Title**: *The Curious Case of the Diamond Network*
- **Author(s)**: Allison Beemer, Alberto Ravagnani
- **Copyright**: Copyright © 2021 Allison Beemer, Alberto Ravagnani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.02144 (`arXiv:2107.02144v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, examples, propositions, corollaries, claims, and theorems from Sections II–VI of
`arXiv:2107.02144v1` (`BR.tex`) are formalized on shared `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`DirectedMultigraph`, `InformationTheory.AdversarialNetwork`,
`InformationTheory.RestrictedAdversary`, `AdversarialNetwork.transferChannel`,
`AdversarialNetwork.oneShotCapacity`, `TauCeti.reedSolomonCode`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) without external megatheorems or conditional
hypotheses:

1. **Adversarial Communication Networks & The Singleton Cut-Set Bound (Section II)**:
   - Single-source communication networks $\mathcal{N} = (\mathcal{V}, \mathcal{E}, S, \mathbf{T})$
     modeled as `InformationTheory.AdversarialNetwork` instances on finite directed acyclic
     multigraphs `DirectedMultigraph` satisfying reachability conditions (A)–(F) (Definition II.1,
     `IsSingleSourceNetwork`), edge precedence $e_1 \preccurlyeq e_2$ (`edgePrecedes`), compatible
     linear orders (`IsCompatibleOrder`, `exists_compatibleLinearOrder`), network codes $\mathcal{F}$
     (Definition II.2, `AdversarialNetwork.NetworkCode`), edge-set precedence (Definition II.3,
     ``, `IsEdgeSetPreceding`), and the adversarial transfer channel
     $\Omega[\mathcal{N}, \mathbf{A}, \mathcal{F}, \mathcal{U} \to \mathcal{U}'](\mathbf{x})$
     (Notation II.4, ``, `AdversarialNetwork.transferChannel`, `orderedTransferSet`).
   - Exact characterization of the transfer set in the 5-edge network of Example II.5 (``,
     Figure 1 ``) as the permuted Hamming ball of radius $1$
     (`transferSet_exampleNetwork`).
   - Outer codes, unambiguous decodability (Definition II.6, `IsOuterCode`, `IsGoodOuterCode`,
     `AdversarialNetwork.IsUnambiguousCode`), one-shot capacity
     $\mathrm{C}_1(\mathcal{N}, \mathbf{A})$ (Definition II.7, `AdversarialNetwork.oneShotCapacity`,
     `oneShotCapacity_eq_sSup`), and the Singleton Cut-Set Bound (Theorem II.8, ``,
     `oneShotCapacity_le_singletonCutValue_of_isEdgeCut`, together with
     `AdversarialNetwork.singleton_cut_set_bound` on forward vertex cuts), plus a formalization note
     and counterexample for non-antichain disconnecting edge sets (see `## Formalization Notes`).
2. **The Diamond Network: Achievability and Converse (Sections III–IV)**:
   - The 4-vertex, 5-edge Diamond Network $(\mathcal{D}, \mathbf{A}_{\mathcal{D}})$ (Example III.1,
     ``, Figure 2 ``, `diamondNetwork`, `diamondAdversary`) and its
     Singleton Cut-Set Bound $\mathrm{C}_1(\mathcal{D}, \mathbf{A}_{\mathcal{D}}) \le 1$
     (Corollary III.2, ``, `oneShotCapacity_diamondNetwork_le_one`).
   - The reserved-symbol three-times repetition scheme achieving rate
     $\log_{|\mathcal{A}|}(|\mathcal{A}| - 1)$ (Proposition III.3, ``,
     `logb_card_sub_one_le_oneShotCapacity_diamondNetwork`).
   - Minimum Hamming distance $3$ and Claims A, B, and C (``, ``,
     ``, `hammingDist_eq_three_of_isUnambiguous_diamondNetwork`,
     `claimA_card_proj_eq_card`, `claimB_injOn_fV1_proj`,
     `claimC_at_most_one_lowerTransfer_card_le_one`), the quadratic converse inequality
     $|C|^2 + |C| - 1 - |\mathcal{A}|^2 \le 0$ and cardinality bound $|C| \le |\mathcal{A}| - 1$
     (Proposition IV.1, ``, `diamondNetwork_quadratic_converse`,
     `card_le_card_sub_one_of_isUnambiguous_diamondNetwork`), and the exact capacity theorem
     $\mathrm{C}_1(\mathcal{D}, \mathbf{A}_{\mathcal{D}}) = \log_{|\mathcal{A}|}(|\mathcal{A}| - 1)
     < 1$ (Theorem IV.2, `maxCodeCard_diamondNetwork`, `oneShotCapacity_diamondNetwork`,
     `oneShotCapacity_diamondNetwork_lt_one`).
3. **The Mirrored Diamond Network (Section V)**:
   - The 4-vertex, 6-edge Mirrored Diamond Network $(\mathcal{S}, \mathbf{A}_{\mathcal{S}})$
     (Figure 3 ``, `mirroredDiamondNetwork`, `mirroredDiamondAdversary`) and its
     four-times repetition scheme with a simultaneously transmissible alarm symbol $* \in
     \mathcal{A}$, proving $\mathrm{C}_1(\mathcal{S}, \mathbf{A}_{\mathcal{S}}) = 1$
     (Proposition V.1, ``, `maxCodeCard_mirroredDiamondNetwork`,
     `oneShotCapacity_mirroredDiamondNetwork`).
4. **Two-Level Networks (Section VI)**:
   - Two-level networks $\mathcal{N} = (\mathcal{V}, \mathcal{E}, S, \{T\})$ in which every directed
     path from $S$ to $T$ has length $2$ (Definition VI.1, `IsTwoLevelNetwork`) and the
     2-partition Singleton Cut-Set Bound
     $$\mathrm{C}_1(\mathcal{N}, \mathbf{A}) \le \min_{\mathcal{V}_1, \mathcal{V}_2} \left(
       \sum_{V_i \in \mathcal{V}_1} \mathrm{deg}^+(V_i) +
       \max\left\{0, \sum_{V_i \in \mathcal{V}_2} \mathrm{deg}^-(V_i) - 2t\right\} \right)$$
     for adversaries restricted to up to $t$ first-level edges (Theorem VI.2,
     ``, `IsTwoLevelNetwork.oneShotCapacity_le_twoLevelCutSetBound`).
   - Damming intermediate vertices
     $\mathrm{deg}^+(V_i) + 1 \le \mathrm{deg}^-(V_i) \le \mathrm{deg}^+(V_i) + 2t - 1$
     (Definition VI.3, `IsDamming`, exemplified in `diamondNetwork_isDamming_V2` and
     `mirroredDiamondNetwork_isDamming`) and achievability of the Singleton Cut-Set Bound over
     sufficiently large alphabets via Reed–Solomon MDS codes (`TauCeti.reedSolomonCode`) whenever no
     intermediate vertex is damming (Theorem VI.4, ``,
     `IsTwoLevelNetwork.oneShotCapacity_twoLevel_of_no_damming`,
     `IsTwoLevelNetwork.exists_alphabet_oneShotCapacity_twoLevel_of_no_damming`).
   - Non-necessity of the non-damming condition (`BR.tex` lines 673–674,
     `mirroredDiamondNetwork_achieves_cutSetBound_with_all_damming`) and a concrete non-damming
     witness over $\mathbb{F}_5$ (`oneShotCapacity_nonDammingExampleNetwork_zmod5`).

## Section-to-Module Mapping

| Paper Section (`BR.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II: Preliminaries (``) | `Papers/arxiv_2107_02144/Preliminaries.lean` | `IsSingleSourceNetwork`, `edgePrecedes`, `IsCompatibleOrder`, `IsEdgeSetPreceding`, `orderedTransferSet`, `IsOuterCode`, `IsGoodOuterCode`, `oneShotCapacity_eq_sSup`, `transferSet_exampleNetwork` |
| Section II: Theorem II.8 & Antichain Note (``) | `Papers/arxiv_2107_02144/SingletonCutSetErratum.lean` | `singletonCutValue`, `IsDisconnectingEdgeSet`, `IsEdgeCut`, `card_le_pow_singletonCutValue_of_isEdgeCut`, `oneShotCapacity_le_singletonCutValue_of_isEdgeCut`, `counterexampleNetwork`, `nonAntichainCounterexample_capacity_gt_cutValue` |
| Section III: The Diamond Network: Achievability (``) | `Papers/arxiv_2107_02144/DiamondNetwork.lean` | `diamondNetwork`, `diamondAdversary`, `oneShotCapacity_diamondNetwork_le_one`, `diamondAchievNetCode`, `diamondAchievOuterCode`, `diamondAchievOuterCode_isUnambiguous`, `logb_card_sub_one_le_oneShotCapacity_diamondNetwork` |
| Section IV: The Diamond Network: The Converse (``) | `Papers/arxiv_2107_02144/DiamondNetwork.lean` | `hammingDist_eq_three_of_isUnambiguous_diamondNetwork`, `claimA_card_proj_eq_card`, `claimB_injOn_fV1_proj`, `claimC_at_most_one_lowerTransfer_card_le_one`, `diamondNetwork_quadratic_converse`, `card_le_card_sub_one_of_isUnambiguous_diamondNetwork`, `maxCodeCard_diamondNetwork`, `oneShotCapacity_diamondNetwork`, `oneShotCapacity_diamondNetwork_lt_one` |
| Section V: The Mirrored Diamond Network (``) & Section VI remarks | `Papers/arxiv_2107_02144/MirroredDiamond.lean` | `three_le_hammingDist_of_isUnambiguous_diamondNetwork`, `mirroredDiamondNetwork`, `mirroredDiamondAdversary`, `mirroredDiamondAchievNetCode`, `mirroredDiamondAchievOuterCode_isUnambiguous`, `maxCodeCard_mirroredDiamondNetwork`, `oneShotCapacity_mirroredDiamondNetwork`, `diamondNetwork_isDamming_V2`, `mirroredDiamondNetwork_achieves_cutSetBound_with_all_damming`, `oneShotCapacity_nonDammingExampleNetwork_zmod5` |
| Section VI: Two-Level Networks (``) — Cut-Set Bound & Damming | `Papers/arxiv_2107_02144/TwoLevelNetworks.lean` | `IsTwoLevelNetwork`, `twoLevelPartitionCut`, `twoLevelCutSetBound`, `IsTwoLevelNetwork.oneShotCapacity_le_twoLevelCutSetBound`, `IsDamming`, `twoLevelCutSetBound_eq_of_no_damming` |
| Section VI: Theorem VI.4 (``) — Reed–Solomon Achievability | `Papers/arxiv_2107_02144/TwoLevelAchievability.lean` | `IsTwoLevelNetwork.maxCodeCard_twoLevel_of_no_damming`, `IsTwoLevelNetwork.oneShotCapacity_twoLevel_of_no_damming`, `IsTwoLevelNetwork.exists_alphabet_oneShotCapacity_twoLevel_of_no_damming` |
| Paper Umbrella | `Papers/arxiv_2107_02144.lean` | Re-exports all modules above |
