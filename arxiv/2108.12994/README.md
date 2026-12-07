# On the Chromatic Vertex Stability Number of Graphs (`arXiv:2108.12994v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the chromatic vertex stability number of graphs* by Saieed Akbari,
Arash Beikmohammadi, Sandi Klavžar, and Nazanin Movarraei (`arXiv:2108.12994v2`), inside
`namespace Papers.arxiv_2108_12994` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

- **Title**: *On the chromatic vertex stability number of graphs*
- **Authors**: Saieed Akbari, Arash Beikmohammadi, Sandi Klavžar, Nazanin Movarraei
- **Source**: https://arxiv.org/abs/2108.12994 (`arXiv:2108.12994v2`)

None.

## Source & Attribution

- **Title**: *On the chromatic vertex stability number of graphs*
- **Author(s)**: Saieed Akbari, Arash Beikmohammadi, Sandi Klavžar, Nazanin Movarraei
- **Copyright**: Copyright © 2022 Saieed Akbari, Arash Beikmohammadi, Sandi Klavžar, Nazanin Movarraei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.12994 (`arXiv:2108.12994`, formalized from `arXiv:2108.12994v2`); DOI: https://doi.org/10.1016/j.ejc.2021.103504; *European Journal of Combinatorics* 102 (2022), 103504
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All proved results in `Papers/arxiv_2108_12994/` and the companion classical Nordhaus–Gaddum
  module `PaperLib/Combinatorics/SimpleGraph/NordhausGaddum.lean` are verified under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external
  megatheorems.
- Section 3's open question (Problem 3.2, asking whether
  $\chi(G) \ge \Delta(G) / 2 + 1 \implies \mathrm{vs}_\chi(G) = \mathrm{ivs}_\chi(G)$ for every
  finite non-edgeless simple graph) is formalized as the `Prop` definition
  `Papers.arxiv_2108_12994.HalfDeltaIndepVertexStabilityProblem` together with its natural-number
  and canonical `Fin n` equivalences; no proved theorem in the paper assumes this open problem.
- See `## Formalization Notes` for source notes (`None.`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2108_12994/Defs.lean` | Definitions of $\mathrm{vs}_\chi(G)$, $\mathrm{ivs}_\chi(G)$, and $\mathrm{es}_\chi(G)$ on `SimpleGraph V`, attained-minimum characterizations, isomorphism invariance, general bounds, evaluations on $K_n$ and odd cycles, and the $\chi(G) = 3$ bipartization characterization (Section 1). |
| `Papers/arxiv_2108_12994/CriticalDegree.lean` | Petersen graph evaluations ($\Delta(P) = 3$, $\mathrm{vs}_\chi(P) = \mathrm{ivs}_\chi(P) = 3$), connected Brooks-equality classification (Lemma 2.1), maximum-degree stabilizing vertex existence (Lemma 2.2), and $P_3$ uniqueness (Sections 1–2). |
| `Papers/arxiv_2108_12994/BrooksStability.lean` | Brooks-equality branch ($\chi(G) = \Delta(G) + 1$) and low-degree branch ($\chi(G) = \Delta(G) \le 2$) of Theorem 1.1 (Section 2). |
| `Papers/arxiv_2108_12994/StabilizingClaims.lean` | Claims 1–4 and 6–8, reinserted component $H_u$, and alternating component $P$ degree bounds (Section 2). |
| `Papers/arxiv_2108_12994/AlternatingComponent.lean` | Claim 5 (unique internal edge), Case 1 path-component recoloring, and Subcase 2.1 clique cycle-shift argument (Section 2). |
| `Papers/arxiv_2108_12994/KempeCycleSwitch.lean` | Subcase 2.2 Kempe color-switching on $H_u - u$ when $\Delta(G) = 3$ and $H_u \cong C_{2r+1}$, corresponding to Figure 1 (Section 2). |
| `Papers/arxiv_2108_12994/MainTheorem.lean` | Strong-induction assembly of Theorem 1.1 ($\chi(G) \in \{\Delta(G), \Delta(G) + 1\} \implies \mathrm{vs}_\chi(G) = \mathrm{ivs}_\chi(G)$) and concrete witnesses (Sections 1–2). |
| `Papers/arxiv_2108_12994/SmallChromatic.lean` | Remark 3.1 construction $G_{n, k}$ and Problem 3.2 (`HalfDeltaIndepVertexStabilityProblem`) (Section 3). |
| `Papers/arxiv_2108_12994/SharpnessConstructions.lean` | Sharpness graphs $H_k, G_k$ at $\chi(G_k) = (\Delta(G_k) + 1)/2$ and unbounded-ratio graphs $H'_k, G'_k$ achieving $\mathrm{ivs}_\chi(G'_k) / \mathrm{vs}_\chi(G'_k) > r$ (Section 3). |
| `Papers/arxiv_2108_12994/EdgeStability.lean` | Theorem 4.1 ($\chi(G) > \Delta(G)/2 + 1 \implies \mathrm{vs}_\chi(G) = \mathrm{es}_\chi(G)$), threshold sharpness wedge graphs, and Proposition 4.2 ($\mathrm{vs}_\chi(G) + \mathrm{vs}_\chi(\overline{G}) \le n(G) + 1$) (Section 4). |
