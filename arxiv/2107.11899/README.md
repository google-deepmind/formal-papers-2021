# On characters of wreath products (`arXiv:2107.11899v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ron M. Adin and Yuval Roichman, *On characters of wreath products* (`arXiv:2107.11899v3`). All statements and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms.

## Formalization Notes

### 1. Parity of Arbitrary Distinct-Value Transposition Paths on Row-Color Words (Section 3, Observation 3.8)

- **Source location**: `main.tex`, lines 946–949 (`arXiv:2107.11899v3`, Section 3, Observation 3.8).
- **Source statement**: Observation 3.8 states that $\mathrm{sign}_r^{(k)}(\lambda) = -1$ if and only if the length of some (equivalently, each) sequence of transpositions switching two distinct values that transforms $a^{(k)}(\lambda)$ into $a^{(k)}(\varnothing)$ is odd.
- **Note**: When $k > r$, the row-color word $a^{(k)}(\lambda) \in \{0, \dots, r-1\}^k$ necessarily contains repeated entries. In the presence of repeated entries, non-adjacent transpositions of two distinct values can change the inversion count by an even integer rather than an odd integer, so arbitrary distinct-value transposition paths between $a^{(k)}(\lambda)$ and $a^{(k)}(\varnothing)$ do not all have the same length parity.
- **Concrete counterexample**: For $r = 2$, $\lambda = (3, 1) \vdash 4$ (which has an empty $2$-core), and $k = 3$, one has $a^{(3)}(\lambda) = (1, 0, 0)$, $a^{(3)}(\varnothing) = (0, 1, 0)$, and $\mathrm{sign}_2^{(3)}(\lambda) = -1$. However, $(1, 0, 0) \mapsto (0, 0, 1) \mapsto (0, 1, 0)$ is a valid sequence of $2$ distinct-value transpositions (even length), whereas $(1, 0, 0) \mapsto (0, 1, 0)$ has length $1$ (odd). Formally verified on genuine carriers in `Papers.arxiv_2107_11899.counterexample_distinctSwap_parity` (`Papers/arxiv_2107_11899/RowColorSign.lean`).
- **Formalization**: The parity characterization holds unconditionally when restricted to **adjacent** transpositions of distinct values (`Papers.arxiv_2107_11899.IsDistinctAdjSwap`, which suffices for Lemma 3.9 and Observation 5.3) and also holds for arbitrary distinct-value transpositions (`Papers.arxiv_2107_11899.IsDistinctSwap`) whenever the word has pairwise distinct entries (`List.Nodup`). Both sharp forms are formalized in `Papers.arxiv_2107_11899.neg_one_pow_eq_of_adjSwapPathLen` and `Papers.arxiv_2107_11899.neg_one_pow_eq_of_swapPathLen_nodup` (`Papers/arxiv_2107_11899/RowColorSign.lean`).

### 2. Extension to $n = 0$ (Theorems 3.1 and 4.2)

- Theorems 3.1 and 4.2, stated in `arXiv:2107.11899v3` for a positive integer $n$, also hold identically at $n = 0$ and are formalized for all $n \in \mathbb{N}$.

## Source & Attribution

- **Title**: *On characters of wreath products*
- **Author(s)**: Ron M. Adin, Yuval Roichman
- **Copyright**: Copyright © 2022 Ron M. Adin, Yuval Roichman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11899 (`arXiv:2107.11899v3`); DOI: https://doi.org/10.5070/c62257894; *Combinatorial Theory* 2(2) (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verified**: Every compiled definition, observation, lemma, proposition, theorem, corollary, and concrete example in `main.tex` (`arXiv:2107.11899v3`), including:
  - Theorem 1.1 (`lubeck_prasad_hyperoctahedral_character_identity`, Lübeck–Prasad character identity for the hyperoctahedral group $B_n \cong \mathbb{Z}_2 \wr S_n$).
  - Theorem 2.2 (`TauCeti.WreathProduct.character_spechtKerberFDRepOfSize_cyclic`, Murnaghan–Nakayama rule for $\mathbb{Z}_r \wr S_n$), Observation 2.3 (`isBoundaryPeelingStep_iff_isRimHook`), Example 2.4 (`example_peeling_steps`), Definition 2.5 & Observation 2.6 (`boundaryBalance`, `anchorIndex`, `existsUnique_boundaryBalance_eq_zero`), Definition 2.8 & Remark 2.9 (`phiQuotient`, interlaced $r$-quotient map $\varphi_r$, padding independence, injectivity, cardinality scaling, and peeling bijection), Theorem 2.11 (`character_spechtKerberFDRepOfSize_cyclic_inr_compositionPerm_eq_sum_boundaryPeeling`, boundary-peeling Murnaghan–Nakayama rule), and Example 2.13 (`example_peelingAlgorithm_r3`).
  - Theorem 3.1 (`character_spechtKerberFDRepOfSize_cyclic_eq_rSign_mul_spechtCharValue`, main character identity for $\mathbb{Z}_r \wr S_n$, holding for all $n \in \mathbb{N}$), Observation 3.2 (`getElem_paddedBoundarySeq_betaNumber`), Definition 3.3 (`rowColorSeq`), Lemma 3.5 (`perm_rowColorSeq_of_hasEmptyCore`), Definition 3.7 (`rInvNum`, `rSignK`), Observation 3.8 (repaired parity characterizations `neg_one_pow_eq_of_adjSwapPathLen` and `neg_one_pow_eq_of_swapPathLen_nodup`, together with counterexample `counterexample_distinctSwap_parity` documented in `## Formalization Notes`), Lemma 3.9 (`rSignK_eq_rSign`), and Proposition 3.10 (`onePeelingSign_eq_rSign_mul_rPeelingSign`).
  - Theorem 4.1 (`stembridge_murnaghan_nakayama_wreath`, Stembridge's Murnaghan–Nakayama rule for $G \wr S_n$) and Theorem 4.2 (`character_spechtKerberFDRepOfSize_commGroup_eq_rSign_mul_spechtCharValue`, extension to arbitrary finite abelian groups $G$ of order $r$).
  - Definition 5.1 (`rowColorDist`), Observation 5.3 (`rSign_eq_neg_one_pow_rowColorDist`), and Corollary 5.4 (`rSign_two_eq_neg_one_pow_oddPartsCount_div_two`, Ayyer's odd-parts parity formula at $r = 2$).
- **Open Research Question**: Question 5.5 asks whether a closed formula analogous to Corollary 5.4 exists for $r > 2$; as an open question rather than a mathematical assertion, it is not formalized as a theorem.

## Module Architecture

### Paper Formalization (`Papers.arxiv_2107_11899`)

- `Papers/arxiv_2107_11899/BoundarySequence.lean` — $0/1$ boundary sequences $\partial(\lambda)$, $k$-padded boundary sequences, anchor balance and unique anchor index, rim-hook peelings via boundary swaps, row-length cyclic shifts, and intermediate-zero rim-hook height formulas.
- `Papers/arxiv_2107_11899/BoundaryQuotient.lean` — Interlaced $r$-quotient $\varphi_r$, padding independence, injectivity, size identity $|\varphi_r(\boldsymbol{\lambda})| = r |\boldsymbol{\lambda}|$, rim-hook peeling bijection, and $r$-ribbon tileability.
- `Papers/arxiv_2107_11899/RowColorSign.lean` — Empty $r$-core predicate, row-color sequences $a^{(k)}(\lambda)$, cyclic-shift invariance, $r$-inversion sign $\mathrm{sign}_r^{(k)}(\lambda)$, adjacent transposition parity, counterexample and adjusted formulations for Observation 3.8, and $k$-independence of $\mathrm{sign}_r(\lambda)$.
- `Papers/arxiv_2107_11899/RowColorDistance.lean` — Minimal adjacent-transposition distance $d_r(\lambda, \varnothing)$, parity relation $\mathrm{sign}_r(\lambda) = (-1)^{d_r(\lambda, \varnothing)}$, and Ayyer's $r = 2$ odd-parts formula $\mathrm{sign}_2(\lambda) = (-1)^{\mathrm{odd}(\lambda)/2}$.
- `Papers/arxiv_2107_11899/PeelingAlgorithm.lean` — Equivalence between $r$-ribbon tileability and empty $r$-cores, padded boundary peeling sequences, modular zero counts, bijection with $r$-partite ribbon tableaux, boundary-peeling Murnaghan–Nakayama rule (Theorem 2.11), and the $r = 3$ benchmark verification (Example 2.13).
- `Papers/arxiv_2107_11899/MainIdentities.lean` — Composition scaling, single-step sign ratio, Proposition 3.10, Theorem 3.1, Stembridge's Murnaghan–Nakayama rule (Theorem 4.1), Theorem 4.2 for finite commutative groups, Theorem 1.1 for $B_n \cong \mathbb{Z}_2 \wr S_n$, and the $r = 2, n = 2$ intended-domain witness.

### Reusable Representation-Theoretic Prerequisites (`PaperLib`)

- `PaperLib.RepresentationTheory.WreathProduct.Conjugacy` — Conjugacy classes, cycle words, ordered cycle decompositions, and colored cycle types of $G \wr S_n$.
- `PaperLib.RepresentationTheory.WreathProduct.RibbonTableau` — Skew-shape rim hooks, $r$-partite Young diagrams, and $r$-partite ribbon tableaux.
- `PaperLib.RepresentationTheory.WreathProduct.Irreducible.Parabolic` — Young parabolic subgroups $G \wr \mathfrak{S}_{\mathbf{n}}$ and block permutation decompositions.
- `PaperLib.RepresentationTheory.WreathProduct.Irreducible.Classification` — Specht–Kerber irreducible representations of $G \wr S_n$ and Frobenius reciprocity / Mackey decomposition.
- `PaperLib.RepresentationTheory.WreathProduct.Irreducible.CharacterFormula` — Character values of Specht–Kerber representations on general wreath-product elements.
- `PaperLib.RepresentationTheory.WreathProduct.MurnaghanNakayama.Basic` — Stembridge's Murnaghan–Nakayama rule (Theorem 4.1) for $G \wr S_n$ over an arbitrary finite group $G$.
- `PaperLib.RepresentationTheory.WreathProduct.MurnaghanNakayama.AbelianCyclic` — Specialization of the Murnaghan–Nakayama rule to finite abelian groups and cyclic groups $\mathbb{Z}_r$ (Theorem 2.2).
