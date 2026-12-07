# Online Matching with High Probability (`arXiv:2112.07228`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Online Matching with High Probability** by Milena Mihail and
Thorben Tröbst (`arXiv:2112.07228`), covering all 3 main theorems, all 9 lemmas, Algorithms 1–5,
and the Figure 1 non-concentration example completely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Online Matching with High Probability*
- **Author(s)**: Milena Mihail, Thorben Tröbst
- **Copyright**: Copyright © 2021 Milena Mihail, Thorben Tröbst (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.07228 (`arXiv:2112.07228v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

- `Mathlib.MeasureTheory.Constructions.UnitInterval` (`unitInterval`, probability measure `volume`,
  `unitInterval.measurePreserving_coe`) and `Mathlib.MeasureTheory.Constructions.Pi` (`Measure.pi`,
  `measurePreserving_piCongrLeft`, `measurePreserving_piEquivPiSubtypeProd`).
- `Mathlib.Combinatorics.SimpleGraph.Matching` (`SimpleGraph.Subgraph.IsMatching`).
- `TauCeti.Probability.McDiarmid.Basic` (`TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences`,
  `TauCeti.Probability.coe_sum_toNNReal_sq_div_four`) and `TauCeti.MeasureTheory.Integral.Pi`
  (`TauCeti.lintegral_pi_update`, `TauCeti.integral_integral_update_pi`).
- `CslibFrontier.Algorithms.Online.BipartiteMatching.Basic` and
  `CslibFrontier.Algorithms.Online.BipartiteMatching.Ranking` (`graphOfArrivals`, `DetAlg`,
  `RandAlg`, `minByKey`, `rankingByKey`, `rankingDet`, `rankingAlg`, `deleteOffline`,
  `rankingByKey_monotone_choice`, `rankingByKey_dominance`, `ranking_competitive_ratio`).

## Formalized Results

All declarations live in `namespace Papers.arxiv_2112_07228` and are re-exported by
`Papers.arxiv_2112_07228`.

| Paper item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Lemma 1 (`lem:mcdiarmid`, L101–112) | `McDiarmid` | `mcdiarmid_inequality`, `mcdiarmid_lower_tail` |
| Theorem 1 (`thm:obm_concentration`, L88–95) | `OnlineBipartiteMatching` | `obm_concentration`, `obm_concentration_perm`, `obm_concentration_witness` |
| Lemma (`lem:bounded_diffs`, L166–170) | `OnlineBipartiteMatching` | `obm_bounded_diffs` |
| Lemma (`lem:ranking_minus_j`, L181–206) | `OnlineBipartiteMatching` | `obm_ranking_minus_j` |
| Theorem 2 (`thm:fom_concentration`, L117–124) | `FullyOnlineMatching` | `fom_concentration`, `fom_concentration_of_competitive`, `fom_concentration_witness` |
| Lemma (`lem:bounded_diffs_2`, L258–262) | `FullyOnlineMatching.Basic` | `fom_bounded_diffs` |
| Lemma (`lem:ranking_minus_j_2`, L267–279) | `FullyOnlineMatching.Basic` | `fom_ranking_minus_j`, `fom_ranking_minus_j_general` |
| Figure 1 (`fig:bad_concentration`, L314–329) | `VertexWeightedMatching` | `bad_concentration_example` |
| Lemma (`lem:ranking_minus_j_3`, L357–405) | `VertexWeightedMatching` | `eps_ranking_minus_j` |
| Lemma (`lem:bounded_diffs_3`, L407–421) | `VertexWeightedMatching` | `eps_bounded_diffs` |
| Lemma (`lem:dual_feasible`, L423–446) | `VertexWeightedMatching` | `eps_dual_feasible` |
| Lemma (`lem:ranking_competitive`, L448–461) | `VertexWeightedMatching` | `eps_ranking_competitive` |
| Theorem 3 (`thm:ovwbm_concentration`, L132–141) | `VertexWeightedMatching` | `ovwbm_concentration`, `exists_ovwbm_concentration`, `ovwbm_concentration_witness` |

## Modeling Notes

- **Continuous ranks & tie-breaking**: The uniform distribution $\Delta^\iota$ on $[0, 1]^\iota$ is
  modeled by `uniformCube ι := Measure.pi (fun _ : ι => (volume : Measure unitInterval))`. On the
  measure-zero set where ties occur among ranks or scores, algorithms break ties consistently using
  a fixed bijection `ord : S ≃ Fin (Fintype.card S)`. For Online Bipartite Matching,
  `integral_obmRankingSize_eq_expectedMatchingSize` and `obm_concentration_perm` establish exact
  distributional equivalence between Algorithm 2 (`[0, 1]^S`) and Algorithm 1 (uniform random
  permutations `Cslib.Algorithms.Online.BipartiteMatching.rankingAlg`).
- **Fully Online Matching competitive ratio $\rho$**: `fomCompetitiveRatio` is defined as the
  infimum of $\mathbb{E}[|M(H)|] / |M^*|$ over all finite FOM instances $H$ and nonempty matchings
  $M^*$, with `half_le_fomCompetitiveRatio` and `fomCompetitiveRatio_le_one` proved directly from
  greedy maximality (`card_le_two_mul_fomRankingSize`). `fom_concentration_of_competitive` also
  applies to any sharper competitive-ratio bound (such as $\rho > 0.521$ or bipartite
  $\rho = W(1) \approx 0.567$).
- **All $\epsilon > 0$ in Section 4**: In `eps_ranking_minus_j`, noting that matching seller $j$
  in $G$ contributes $+w_j$ yields $w(M) = w(M_{-j}) + w_j - w_{j'}$ and
  $w_{j'} - w_j \le \frac{1 - e^{-1}}{e^\epsilon - 1} w_j \le \frac{2}{\epsilon} w_j$ for every
  $\epsilon > 0$ (without restricting $\epsilon \le 1$). Similarly, `eps_dual_feasible` uses the
  exact utility definition $u_i = w_j (1 - e^{x_j - 1 - \epsilon})$ and establishes the bound for
  all $\epsilon > 0$ across all three threshold cases.
