# Arithmetic-Geometric Spectral Radius of Trees and Unicyclic Graphs (`arXiv:2105.03884v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ruiling Zheng and Xian'an Jin, *"Arithmetic-Geometric Spectral Radius of
Trees and Unicyclic Graphs"* (`arXiv:2105.03884v1`).

## Formalization Notes

The notes below record statement discrepancies observed while formalizing Ruiling Zheng and Xian'an Jin,
*"Arithmetic-Geometric Spectral Radius of Trees and Unicyclic Graphs"* (`arXiv:2105.03884v1`).

### 1. Omitted no-isolated-vertices hypothesis in Lemma 2.7

- **Source location**: Section 2, Lemma 2.7 (`arXiv:2105.03884v1`, lines 261–267), citing Zheng,
  Tian, and Cui [16].
- **Note**: Lemma 2.7 states that for any graph $G$ of order $n \ge 2$ and size $m$,
  $$\rho_{ag}(G) \le \frac{1}{2}\left(\sqrt{n-1} + \frac{1}{\sqrt{n-1}}\right)\sqrt{2m - n + 1},$$
  with equality if and only if $G \cong S_n$, without assuming that $G$ has no isolated vertices
  (or is connected). Without ruling out isolated vertices, the expression $2m - n + 1$ can be
  negative and both the upper bound and the equality characterization fail:
  1. For $G = K_3 \sqcup 2 K_1$ ($n = 5$, $m = 3$), $\rho_{ag}(G) = 2$, whereas the right-hand
     side evaluates to $\frac{1}{2}\left(2 + \frac{1}{2}\right)\sqrt{2} = \frac{5\sqrt{2}}{4}
     \approx 1.768 < 2$.
  2. For $G = K_3 \sqcup K_1$ ($n = 4$, $m = 3$), $\rho_{ag}(G) = 2$ and the right-hand side
     equals $\frac{1}{2}\left(\sqrt{3} + \frac{1}{\sqrt{3}}\right)\sqrt{3} = 2$, so equality
     holds even though $G \not\cong S_4$.
- **Lean formalization**:
  - Counterexamples on `Fin 5` and `Fin 4` in [`Lemmas.lean`](Papers/arxiv_2105_03884/Lemmas.lean):
    `exists_not_agSpectralRadius_le_zhengTianCui_with_isolated_vertex` and
    `exists_agSpectralRadius_eq_zhengTianCui_not_iso_starGraph`.
  - Sharp amended theorems in [`Lemmas.lean`](Papers/arxiv_2105_03884/Lemmas.lean) assuming `∀ v, 1 ≤ G.degree v` (or
    `G.Connected`): `agSpectralRadius_le_zhengTianCui_of_one_le_degree`,
    `agSpectralRadius_eq_zhengTianCui_iff_iso_starGraph_of_one_le_degree`,
    `connected_agSpectralRadius_le_zhengTianCui`, and
    `connected_agSpectralRadius_eq_zhengTianCui_iff_iso_starGraph`.

### 2. Non-strict vs. strict lower bound at $n = 2$ in Theorem 3.1

- **Source location**: Section 3, Theorem 3.1 (`arXiv:2105.03884v1`, lines 273–276 and display
  (3) on line 293), contrasted with the Abstract (line 84) and Introduction (line 183).
- **Note**: While the Abstract (line 84) and Introduction (line 183) state the non-strict
  inequality $2\cos\frac{\pi}{n+1} \le \rho_{ag}(P_n)$ for all $n \ge 2$, the body of
  Theorem 3.1 (lines 276 and 293) writes a strict inequality
  $2\cos\frac{\pi}{n+1} < \rho_{ag}(P_n)$ for all $n \ge 2$. At $n = 2$, $P_2 \cong K_2$ is
  $1$-regular, so $A_{ag}(P_2) = A(P_2)$ and
  $$\rho_{ag}(P_2) = 1 = 2\cos\frac{\pi}{3}.$$
  Strict inequality $2\cos\frac{\pi}{n+1} < \rho_{ag}(P_n)$ holds for all $n \ge 3$.
- **Lean formalization**:
  - Exact equality at $n = 2$ in [`Trees.lean`](Papers/arxiv_2105_03884/Trees.lean):
    `agSpectralRadius_pathGraph_two_eq_two_mul_cos`.
  - Non-strict bound for all $n \ge 2$ and strict bound for all $n \ge 3$ in
    [`Trees.lean`](Papers/arxiv_2105_03884/Trees.lean): `two_mul_cos_le_agSpectralRadius_pathGraph`,
    `two_mul_cos_lt_agSpectralRadius_pathGraph`, and `agSpectralRadius_bounds_of_isTree`.

### 3. Minor variable-symbol typos in Theorem 4.1 and Section 3 Case 1

- **Source location**: Abstract (`arXiv:2105.03884v1`, line 94), Section 1 (line 195), Section 3
  Case 1 (line 301), and Section 4 Theorem 4.1 (line 620).
- **Note**: In the equality conditions of Theorem 4.1 (lines 94, 195, and 620), the unicyclic
  graph $G$ is written as $T$ ("$T \cong C_n$" and "$T \cong S_n + e$"); symmetrically, in
  Section 3 Case 1 (line 301), the tree $T$ is written as $G$ ("$v_p v_q$ is an edge of $G$").
- **Lean formalization**: Formalized with the intended graph variable ($G$ in
  [`Unicyclic.lean`](Papers/arxiv_2105_03884/Unicyclic.lean) and $T$ in [`Trees.lean`](Papers/arxiv_2105_03884/Trees.lean)).

## Source & Attribution

- **Title**: *Arithmetic-Geometric Spectral Radius of Trees and Unicyclic Graphs*
- **Author(s)**: Ruiling Zheng, Xian'an Jin
- **Copyright**: Copyright © 2021 Ruiling Zheng, Xian'an Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.03884 (`arXiv:2105.03884v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, auxiliary lemmas, and main theorems of `arXiv:2105.03884v1` are formalized in
Lean 4 inside `namespace Papers.arxiv_2105_03884` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Two minor statement refinements required for formal soundness are documented in
`## Formalization Notes` together with compiling counterexamples and sharp amended theorems:

1. **Lemma 2.7** explicitly includes the standing no-isolated-vertices hypothesis
   `∀ v, 1 ≤ G.degree v` (or `G.Connected`), without which graphs such as $K_3 \sqcup 2 K_1$
   violate the stated inequality and graphs such as $K_3 \sqcup K_1$ attain equality without
   being isomorphic to $S_n$.
2. **Theorem 3.1** proves $2\cos\frac{\pi}{n+1} \le \rho_{ag}(P_n)$ for all $n \ge 2$ (as stated
   in the Abstract and Introduction), with equality at $n = 2$ ($\rho_{ag}(P_2) = 1 =
   2\cos\frac{\pi}{3}$) and strict inequality $2\cos\frac{\pi}{n+1} < \rho_{ag}(P_n)$ for all
   $n \ge 3$.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 1 (Introduction & Definitions) | [`Defs.lean`](Papers/arxiv_2105_03884/Defs.lean) | `agIndex`, `agMatrix`, `agSpectralRadius`, Perron–Frobenius positivity and irreducibility, `agSpectralRadius_cycleGraph`, `agSpectralRadius_starGraph`, `isUnicyclic_starPlusEdgeGraph` |
| Section 2 (Lemmas 2.1–2.7) | [`Lemmas.lean`](Papers/arxiv_2105_03884/Lemmas.lean) | `realSpectralRadius_le_of_pos_mulVec_le_smul`, `le_realSpectralRadius_of_nonneg_smul_le_mulVec`, `realSpectralRadius_mono_of_nonneg`, `realSpectralRadius_submatrix_le_of_nonneg`, `adjSpectralRadius_doubleStar`, `two_le_adjSpectralRadius_of_isUnicyclic`, `adjSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic`, `eval_charpoly_adjMatrix_pathGraph_eq_sub_pow`, `agSpectralRadius_le_zhengTianCui_of_one_le_degree`, `connected_agSpectralRadius_le_zhengTianCui` |
| Section 3 (Theorem 3.1) | [`Trees.lean`](Papers/arxiv_2105_03884/Trees.lean) | `agSpectralRadius_le_half_of_isTree`, `agSpectralRadius_eq_half_iff_iso_starGraph_of_isTree`, `two_mul_cos_le_agSpectralRadius_pathGraph`, `two_mul_cos_lt_agSpectralRadius_pathGraph`, `agSpectralRadius_pathGraph_le_of_isTree`, `agSpectralRadius_eq_pathGraph_iff_iso_of_isTree`, `agSpectralRadius_bounds_of_isTree`, `exists_isTree_strict_agSpectralRadius_bounds_fin_five` |
| Section 4 & Appendix 1 (Theorem 4.1) | [`Unicyclic.lean`](Papers/arxiv_2105_03884/Unicyclic.lean) | `two_le_agSpectralRadius_of_isUnicyclic`, `agSpectralRadius_cycleGraph_le_of_isUnicyclic`, `agSpectralRadius_eq_two_iff_iso_cycleGraph_of_isUnicyclic`, `agSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic`, `agSpectralRadius_eq_starPlusEdgeGraph_iff_iso_of_isUnicyclic`, `agSpectralRadius_starPlusEdgeGraph_lt_half_of_seven_le`, `agSpectralRadius_bounds_of_isUnicyclic`, `exists_isUnicyclic_strict_agSpectralRadius_bounds_fin_seven` |
