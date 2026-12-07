# Norm hypergraphs (`arXiv:2101.00715v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Cosmin Pohoata and Dmitriy Zakharov, *Norm
hypergraphs* (`arXiv:2101.00715v1`, `math.CO`, submitted 2021-01-03).

## Source & Attribution

- **Title**: *Norm hypergraphs*
- **Author(s)**: Cosmin Pohoata, Dmitriy Zakharov
- **Copyright**: Copyright © 2021 Cosmin Pohoata, Dmitriy Zakharov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.00715v1 (`arXiv:2101.00715v1`); arXiv math.CO (submitted 2021-01-03)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, and main theorems from the compiled source
(`main.tex`, Sections 1–2 up to `\end{document}`) are formalized in
`namespace Papers.arxiv_2101_00715` and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Post-`\end{document}` draft fragments and commented
sections in `main.tex` are excluded as non-compiled source.

## Module Map

- **`Papers/arxiv_2101_00715.lean`**: top-level umbrella re-exporting all five submodules.
- **`Papers/arxiv_2101_00715/KollarRonyaiSzabo.lean`** (Section 2, Lemma 1):
  factored polynomial system solution set `krsSolutionSet`, cardinality upper bound
  `card_solutions_krs_le_factorial`, finiteness `finite_krsSolutionSet`, set-cardinality bound
  `ncard_krsSolutionSet_le_factorial`, rectangular version `card_solutions_krs_rect_le_factorial`,
  and rational permutation sharpness witness `ncard_krsSolutionSet_diagonal_eq_factorial`.
- **`Papers/arxiv_2101_00715/GaloisSeparation.lean`** (Section 2.1, Lemma 2 and Equation `(3)`):
  pairwise `(d - 1)`-basis property `IsPairwiseBasis` and finite-field tower instantiation
  (`BaseField`, `ExtField`, `exists_isPairwiseBasis_extField`), Galois linear form
  `galoisLinearForm`, Galois-separated edge family predicate `IsGaloisSeparated`, automatic
  non-vanishing `linearCombo_ne_zero_of_isGaloisSeparated`, orbit-transversal existence bound
  `exists_isGaloisSeparated_card_ge`, and unlabelled `K^{(d)}_{s_1, …, s_d}` embedding reduction
  `not_embeds_completeMultipartite_partiteHypergraph_of_extension_bound`.
- **`Papers/arxiv_2101_00715/TuranInterpolation.lean`** (Section 1, Equation `(1)`,
  and prime-to-all-`N` asymptotic interpolation): Erdős's upper bound
  `singleTuranNumber_completeMultipartite_isBigO` and monotone-part specialization
  `singleTuranNumber_completeMultipartite_isBigO_of_monotone`, together with Bertrand's-postulate
  vertex-count interpolation (`exists_free_hypergraph_family_rpow_isBigO_of_prime_family` and
  `rpow_isBigO_singleTuranNumber_of_prime_family`).
- **`Papers/arxiv_2101_00715/NormHypergraph.lean`** (Section 2, Equation `(2)`,
  and Section 2.1, Equations `(4)`–`(8)`): norm-slice hypergraph `normSliceEdges` /
  `normSliceHypergraph`, multiplicative-unit pigeonhole lower bound
  `exists_units_card_normSliceHypergraph_ge`, `K^{(d)}_{s_1, …, s_d}`-freeness
  `not_embeds_completeMultipartite_normSliceHypergraph`, prime-indexed construction
  `exists_normSlice_free_hypergraph_of_prime`, sharp `Θ`-bound
  `singleTuranNumber_completeMultipartite_isTheta_of_factorial_bound`, and concrete `3`-uniform
  witness `singleTuranNumber_tripartite_two_two_isTheta`.
- **`Papers/arxiv_2101_00715/ProjectiveNormHypergraph.lean`** (Abstract, Section 1 Theorems 1–2,
  and Section 2.2, Equations `(9)`–`(12)`): projectivized norm hypergraph `projNormEdges` /
  `projNormHypergraph`, exact edge count `card_edges_projNormHypergraph`, projectivized
  `K^{(d)}_{s_1, …, s_d}`-freeness `not_embeds_completeMultipartite_projNormHypergraph`,
  prime-family construction `exists_projNorm_free_hypergraph_of_prime`, Theorem 2
  `exists_completeMultipartite_free_hypergraph_rpow_isBigO`, abstract `Θ`-bound
  `singleTuranNumber_completeMultipartite_isTheta_of_proj_factorial_bound`, Theorem 1
  `exists_threshold_singleTuranNumber_completeMultipartite_isTheta`, Alon–Rónyai–Szabó `d = 2`
  recovery `singleTuranNumber_bipartite_isTheta_of_factorial_bound`, and intended-domain witnesses
  `singleTuranNumber_bipartite_three_three_isTheta` (`K_{3, 3}`) and
  `singleTuranNumber_tripartite_two_two_721_isTheta` (`K^{(3)}_{2, 2, 721}`).

## Formalization Notes

- **Standing uniformity convention (`d ≥ 2`)**: Throughout the source paper, `d`-uniform
  complete `d`-partite hypergraphs `K^{(d)}_{s_1, …, s_d}` are considered for uniformities
  `d ≥ 2` (matching Section 1). In Lean, the hypothesis `hd : 2 ≤ d` is stated explicitly in the
  corresponding theorems.
- **Explicit finite-field threshold in Lemma 2**: Lemma 2 in Section 2.1 asserts the asymptotic
  existence of a Galois-separated family `ℱ ⊆ 𝔽_q^d` with `|ℱ| ≫ q^d` as `p → ∞`. The
  formalization (`exists_isGaloisSeparated_card_ge`) makes this quantitative for arbitrary finite
  Galois extensions `Fq ⊂ Fq'` under the explicit threshold `2 * d * (d - 2) ≤ Fintype.card Fq`,
  yielding `|ℱ| ≥ |Fq|^d / (2 (d - 1)^d)`. In the paper's constructions (`q = p^m` or
  `q = p^{m - 1}` with `m = ∏_{i < d - 1} s_i ≥ 2^{d - 1}`), this threshold is discharged
  unconditionally for every prime `p` via `two_mul_sub_two_le_pow_pred`.
- **Non-vanishing linear combinations for `d = 2`**: For `d ≥ 3`, Galois separation automatically
  implies `∑ j, x_j α_j ≠ 0` for every `x ∈ ℱ` (`linearCombo_ne_zero_of_isGaloisSeparated`). For
  `d = 2`, the Galois group `Gal(𝔽_q / 𝔽_q)` is trivial so `IsGaloisSeparated` holds vacuously;
  accordingly, `exists_isGaloisSeparated_card_ge` explicitly records the non-vanishing property
  `∀ x ∈ ℱ, ∑ j, algebraMap Fq Fq' (x j) * α j ≠ 0` (filtering out zero-sum pairs in the `d = 2`
  branch), and the intermediate edge-count helpers `exists_units_card_normSliceHypergraph_ge` and
  `card_edges_projNormHypergraph` take this non-vanishing condition as an explicit hypothesis.
