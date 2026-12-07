# Multiple Twins in Permutations (`arXiv:2107.06974`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński,
*Multiple twins in permutations* (`arXiv:2107.06974`).

## Source & Attribution

- **Title**: *Multiple twins in permutations*
- **Author(s)**: Andrzej Dudek, Jaroslaw Grytczuk, Andrzej Rucinski
- **Copyright**: Copyright © 2021 Andrzej Dudek, Jaroslaw Grytczuk, Andrzej Rucinski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.06974 (`arXiv:2107.06974v5`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable compiled results, examples, definitions, and concluding conjectures in Sections 1–4
of `arXiv:2107.06974` are formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.
In Section 3.2, the paper assumes for convenience that the block size $a$ is an integer dividing
$n$; the formalization proves the same theorem for arbitrary $n \in \mathbb{N}$ by taking
$a = \lfloor r!^{1/(2r-1)} n^{(r-1)/(2r-1)} \rfloor$ and $q = \lfloor n / a \rfloor$.

The concluding conjectures in Section 4 (`TwinLengthOrderConjecture` and `FullSquareConjecture`)
are stated as `Prop` predicates, accompanied by equivalence and conditional results proved under standard
Lean axioms.

## Section-to-Module Mapping

| Source section / result | Module | Key declarations |
|:--- |:--- |:--- |
| Sections 1, 2.1, 4 (definitions & Examples 2.2–2.3) | `Defs.lean` | `AreRTwins`, `ContainsRTwins`, `twinLength`, `minTwinLength`, `IsRSquare`, `squareNumber`, `minSquareNumber`, `AreNarrowRTwins`, `AreRTwins.concat`, `example_concat_len_six`, `example_blocks_len_three` |
| Section 2.1 (Lemma 2.1 / Bukh–Zhou) & Sections 1, 4 (Erdős–Szekeres baselines) | `BukhZhou.lean` | `IsCommonSubseq`, `lemma_bukh_zhou`, `erdos_szekeres_twinLength`, `erdos_szekeres_squareNumber` |
| Section 2.2 (deterministic lower bound) | `LowerBound.lean` | `exists_narrowRTwins_of_subseq`, `containsRTwins_of_iterated_narrow`, `minTwinLength_lower_bound_explicit`, `minTwinLength_lower_bound`, `minTwinLength_two_lower_bound` |
| Section 3.1 (first-moment upper bound) | `RandomUpper.lean` | `orderedDisjointSubsets`, `unorderedDisjointSubsets`, `uniformMeasure_real_areRTwinsOnFamily`, `integral_rTwinFamilyCount_eq`, `uniformMeasure_containsRTwins_upper_bound`, `aas_twinLength_upper`, `minTwinLength_le_of_two_le`, `minTwinLength_upper_bound` |
| Section 3.2 (Azuma inequality & block bipartite graph) | `RandomLowerGraph.lean` | `thm_azuma`, `blockFin`, `blockCount`, `bipEdges`, `IsBipMatching`, `bipMatchingNum`, `bipMatchingNum_le_twinLength`, `isTranspositionLipschitz_bipMatchingNum`, `greedy_bipMatchingNum`, `bipMatchingNum_ge_sub_badDeg` |
| Section 3.2 (probability bounds & a.a.s. lower bound) | `RandomLower.lean` | `prob_blockCount_eq_ge_real`, `leftDeg_le_div`, `card_leftDeg_ge_le`, `mul_prob_leftDeg_eq_le`, `blockSize`, `numBlocks`, `eventually_integral_bipMatchingNum_ge`, `aas_twinLength_lower` |
| Theorems 1.1–1.2, Conjectures 4.1–4.2, small-size checks | `Main.lean` | `thm_ulbounds`, `thm_rg1`, `TwinLengthOrderConjecture`, `twinLengthOrderConjecture_iff_lower`, `FullSquareConjecture`, `tendsto_minSquareNumber_sq_div_of_fullSquareConjecture`, `minSquareNumber_one_eq_one`, `minSquareNumber_four_eq_one` |
| Umbrella export | `Papers/arxiv_2107_06974.lean` | Publicly re-exports all seven modules |
