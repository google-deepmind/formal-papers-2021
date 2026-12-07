# Computing Betweenness Centrality in Link Streams (`arXiv:2102.06543`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Frédéric Simard, Clémence Magnien, and Matthieu Latapy,
*"Computing Betweenness Centrality in Link Streams"* (`arXiv:2102.06543`,
DOI: `10.7155/jgaa.00620`).

All declarations live in `namespace Papers.arxiv_2102_06543` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Computing Betweenness Centrality in Link Streams*
- **Author(s)**: Frédéric Simard, Clémence Magnien, Matthieu Latapy
- **Copyright**: Copyright © 2021 Frédéric Simard, Clémence Magnien, Matthieu Latapy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.06543 (`arXiv:2102.06543v1`); DOI: https://doi.org/10.7155/jgaa.00620
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

- **`PaperLib.Combinatorics.SimpleGraph.Centrality.Betweenness`**: static snapshot shortest-path
  counts `spCountAt` ($\sigma_t$) and `spCountRight` ($\sigma^+_t$) directly reuse
  `PaperLib.SimpleGraph.shortestPathCount`.
- **`Mathlib`**: `SimpleGraph` / `SimpleGraph.edist` / `SimpleGraph.Walk`, `MeasureTheory`
  (2D Lebesgue integrals for node-pair contributions and $d$-dimensional Lebesgue volume of
  ordered polytopes), `Finset`, `Sym2`, and `ENat`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2102_06543.lean` | Umbrella module re-exporting the entire package. |
| `Papers/arxiv_2102_06543/Defs.lean` | Link streams (`LinkStream V`), snapshots $G_t, G^+_t, G^-_t$, temporal paths, shortest / fastest / shortest-fastest paths, and size bounds ($\lvert\mathcal{T}\rvert \le 2\overline{m}$). |
| `Papers/arxiv_2102_06543/Volumes.lean` | Dimensional volumes (`Volume`), algebraic operations (`⊞`, `⊠`, `⧸`, `⊟`), sliding sets (`SlidingSet V`), and Definition 1 (iterated integral / ordered polytope volume). |
| `Papers/arxiv_2102_06543/PathMeasure.lean` | Decomposition-independent path-set volumes (`pathSetVolume`), Definitions 2–4, and the counterexample + sharp repair for Definition 4. |
| `Papers/arxiv_2102_06543/Latency.lean` | Latency pairs (`IsLatencyPair`), ordered latency lists (`latencyList`), Algorithm 2 (`latencyListsAlgo`), and Theorem 2. |
| `Papers/arxiv_2102_06543/VSP.lean` | Proposition 1 (`sp_isFiniteDisjointUnion_slidingSet`), shortest-path volumes (`spVolume`), and Lemma 1 (`volume_spOpen_eq`). |
| `Papers/arxiv_2102_06543/VSPAlgo.lean` | Lemma 2 (`volume_sp_step`), Algorithm 1 (`vspAlgo`), and Theorem 1 (`vspAlgo_eq_spVolume`). |
| `Papers/arxiv_2102_06543/Contribution.lean` | Shortest-fastest-path volumes, contributions `pairContribution` and `nodePairContribution`, Lemma 3, and Lemma 4. |
| `Papers/arxiv_2102_06543/ContributionSum.lean` | Centered latency-pair lists `LP`, Lemma 5 (`sfpSet_eq_biUnion_centeredLatencyPairs`), and Lemma 6 (`nodePairContribution_eq_sum`). |
| `Papers/arxiv_2102_06543/ContributionAlgo.lean` | Algorithm 3 (`prevListAlgo`), Lemma 7 (`prevListAlgo_spec`), dual `nextListAlgo` / `nextListAlgo_spec`, Algorithm 4 (`contributionAlgo`), and Theorem 3. |
| `Papers/arxiv_2102_06543/Betweenness.lean` | Betweenness centrality (`betweenness`), Algorithm 5 (`betweennessAlgo`, `betweennessAlgo_eq_betweenness`), latency-list size bound, and non-degenerate 3-vertex witness (`witnessStream_nondegenerate`). |

## Main Results (1:1 Map to `main.tex`)

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2102_06543.*`) |
| :--- | :--- |
| Section 2 preliminaries (lines 133–170) | `LinkStream`, `LinkStream.snapshot`, `LinkStream.snapshotRight`, `LinkStream.snapshotLeft`, `LinkStream.card_eventTimes_le`, `TemporalSeq`, `LinkStream.IsPath`, `LinkStream.IsShortestPath`, `LinkStream.IsFastestPath`, `LinkStream.IsShortestFastestPath`, `LinkStream.pairContribution`, `LinkStream.nodePairContribution`, `LinkStream.betweenness` |
| Proposition 1 (lines 193–220) | `LinkStream.sp_isFiniteDisjointUnion_slidingSet` |
| Definition 1: volumes (lines 245–258) | `SlidingSet.iterIntegral`, `SlidingSet.dim`, `SlidingSet.size`, `SlidingSet.volume`, `SlidingSet.size_eq_volume_orderedPolytope` |
| Definition 2: addition `⊞` (`def:plusvol`, lines 262–265) | `Volume.add`, `pathSetVolume_union`, `pathSetVolume_finset_biUnion` |
| Definition 3: product `⊠` (`def:timesvol`, lines 267–270) | `Volume.mul`, `SlidingSet.volume_concat`, `pathSetVolume_concat` |
| Definition 4: quotient `⧸` & difference `⊟` (`def:divvol`, lines 272–275) | `Volume.div`, `Volume.sub`, `pathSetVolume_dim_le_of_subset`, `pathSetVolume_sdiff_of_ne`, `volume_sdiff_eq_vol_counterexample` (see Formalization Notes) |
| Lemma 1 (`lem:tower`, lines 293–309) | `LinkStream.volume_spOpen_eq` |
| Lemma 2 (`lem:pred`, `lem:vsp-step`, lines 311–354) | `LinkStream.volume_sp_step` |
| Algorithm 1 (`alg:vsp`, lines 359–395) | `LinkStream.vspAlgo` |
| Theorem 1 (lines 397–409) | `LinkStream.vspAlgo_eq_spVolume` |
| Algorithm 2 (`algo:latency-lists`, lines 435–459) | `LinkStream.latencyListsAlgo` |
| Theorem 2 (lines 461–477) | `LinkStream.latencyListsAlgo_eq_latencyList` |
| Lemma 3 (`lem:uniquelatsfp`, lines 496–515) | `LinkStream.unique_latencyPair_through`, `LinkStream.unique_latencyPair_nonzero_contribution` |
| Lemma 4 (`lem:minsmina`, lines 522–537) | `LinkStream.mem_contribBounds_of_pairContribution_ne_zero` |
| Lemma 5 (`lem:partition`, lines 544–554) | `LinkStream.sfpSet_eq_biUnion_centeredLatencyPairs` |
| Algorithm 3 (`alg:prevlist`, lines 557–587) & dual `NextList` (lines 685–691) | `LinkStream.prevListAlgo`, `LinkStream.nextListAlgo` |
| Lemma 6 (`lem:contrib:sum`, `eq:sumcontrib`, lines 591–636) | `LinkStream.nodePairContribution_eq_sum` |
| Lemma 7 (`lem:prevlist`, lines 642–683) & dual `NextList` spec (lines 690–691) | `LinkStream.prevListAlgo_spec`, `LinkStream.nextListAlgo_spec` |
| Algorithm 4 (`alg:contrib`, lines 693–726) | `LinkStream.contributionAlgo` |
| Theorem 3 (`theo:contrib`, lines 730–784) | `LinkStream.contributionAlgo_eq_nodePairContribution` |
| Algorithm 5 (`alg:bet`, lines 793–808) & Section 6 size bound (line 810) | `LinkStream.betweennessAlgo`, `LinkStream.betweennessAlgo_eq_betweenness`, `LinkStream.betweenness_nonneg`, `LinkStream.length_latencyList_le` |
| Concrete intended-domain witness | `LinkStream.witnessStream`, `LinkStream.witnessStream_nondegenerate` |

## Formalization Notes

- **Set-difference formula in Definition 4 (`def:divvol`, `main.tex:272-275`, `arXiv:2102.06543`)**:
  Definition 4 states that for finite disjoint unions of sliding sets $S' \subseteq S$ with
  $|S| = (s, d)$ and $|S'| = (s', d')$, the volume of $S \setminus S'$ equals
  $(s, d) \minusvol (s', d') = (s, d) \plusvol (-s', d')$. When $|S'| = |S|$ and $d \ge 1$
  (for example, $S' = S$ with $S$ a non-empty 1-dimensional sliding set, or when $S \setminus S'$
  is strictly lower-dimensional than $S$), $(s, d) \plusvol (-s, d) = (0, d)$ carries a non-zero
  dimension $d$ rather than the normalized empty-set volume $(0, 0)$ (or the strictly smaller
  dimension of $S \setminus S'$). This boundary case is witnessed by the compiling theorem
  `Papers.arxiv_2102_06543.volume_sdiff_eq_vol_counterexample` (under standard Lean axioms),
  which constructs a 1-dimensional sliding set $S$ with $|S| = (1, 1)$ such that
  $|S \setminus S| = (0, 0) \neq (0, 1) = |S| \minusvol |S|$. Under the sharp hypothesis
  $|S'| \neq |S|$, the formula holds unconditionally and is proved as
  `Papers.arxiv_2102_06543.pathSetVolume_sdiff_of_ne`. Similarly, the `\KwOut` specification in
  Algorithm 3 (`main.tex:560`) writes $f_k = \sigma((s_{k+1}, u), (a, w)) \minusvol \sigma((s, u), (a, w))$,
  which coincides with the exact cumulative sum
  $f_k = \bigplusvol_{h=k+1}^{-1} \sigma((s_h, u), (a_h, w))$ established in Lemma 7
  (`lem:prevlist`, `main.tex:646`) whenever $k < -1$ and avoids the $k = -1$ equal-volume edge case;
  our `prevListAlgo_spec` formalizes the exact cumulative sum of Lemma 7.
