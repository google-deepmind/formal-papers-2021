# Formalization of `arXiv:2112.13563v1`: *Extension of Isometries in Real Hilbert Spaces*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Extension of isometries in real Hilbert spaces*
- **Author(s)**: Soon-Mo Jung
- **Copyright**: Copyright © 2021 Soon-Mo Jung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13563 (`arXiv:2112.13563v1`, submitted 2021-12-27; arXiv math.FA (2021))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2112_13563.lean` and `Papers/arxiv_2112_13563/*.lean`) and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes Soon-Mo Jung, *"Extension of isometries in real Hilbert spaces"* (`arXiv:2112.13563v1`, compiled `main.tex` lines 1–3975) in Lean 4 (`v4.36.0`, `module` system) inside `namespace Papers.arxiv_2112_13563`.

- **Axiomatic foundation**: Every declaration in `Papers/arxiv_2112_13563/` and its supporting shared modules (`PaperLib.Analysis.SequenceSpace.WeightedHilbert`, `PaperLib.Analysis.Normed.Mankiewicz`, and `PaperLib.Analysis.Normed.LocalMankiewicz`) is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Open-problem background in Section 1**: Problem 1.1 (`prob:tingley`, Tingley's 1987 unit-sphere isometry extension problem) is stated in the paper as a motivating open question rather than an assumed hypothesis. It is formalized via `NormedSpace.HasMazurUlamProperty` (with equivalence `tingleyProblem_statement_iff` for pairs of real Banach spaces and the unconditional `ℝ` base case `tingleyProblem_real_case : NormedSpace.HasMazurUlamProperty.{0, v} ℝ` via `NormedSpace.hasMazurUlamProperty_real`); none of the paper's theorems assume Tingley's problem.
- **Statement discrepancies and sharp repairs**: Five compiled results — Lemma 3.2 (`lem:doolset`), Theorem 6.2 (`thm:3.7`), Lemma 8.1 (`lem:8.1`), Theorem 8.3 (`thm:3.17`), and Theorem 9.1 (`thm:9.1`) — require coordinate-product closure (`IsCoordProd` on `E` or `genSpanTwo E₁ p`, and `IsCoordProdFin` in $\mathbb{R}^n$) for their forward coordinate-characterization and orthonormal expansion steps. Both the sharp repaired statements (verified jointly non-vacuous on infinite- and finite-dimensional witnesses) and compiling counterexamples on the bounded diagonal two-point set $\{0, e_0 + e_1\}$ are proved under standard Lean axioms; see [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2112_13563/Errata.lean).

## Section-to-Module Mapping

| Paper section (`arXiv:2112.13563v1`) | Source items (`main.tex`) | Lean module | Key declarations |
| :--- | :--- | :--- | :--- |
| Section 1 (Introduction) | Theorems 1.1 (`thm:tietze`), 1.2 (`thm:clm`), 1.3 (`thm:mankiewicz`), Problem 1.1 (`prob:tingley`) | [`Intro.lean`](Papers/arxiv_2112_13563/Intro.lean) | `tietze_extension_Icc`, `continuousLinearMap_extend_closure`, `mankiewicz_affine_extension`, `tingleyProblem_statement_iff`, `tingleyProblem_real_case` |
| Section 2 (Preliminaries) & Section 3 (First-order generalized linear span) | Remarks 2.1 (`rem:new2.1`), 2.2 (`rem:2.1`), Definitions 2.1 (`def:1.1`), 2.2 (`def:2.3`), 3.1 (`def:gls`), 3.2 (`def:Lambda`), Lemmas 3.1 (`lem:2018-9-18`), 3.2 (`lem:doolset`), 3.3 (`lem:new2`) | [`Prelims.lean`](Papers/arxiv_2112_13563/Prelims.lean) | `MaSpace`, `unitCube`, `IsDaIsometry`, `AreDaIsometric`, `translation`, `genSpan`, `genSpanSubmodule`, `indexSet`, `IsCoordProd`, `add_smul_basisVec_mem_genSpan`, `notMem_indexSet_of_forall_coord_eq`, `notMem_indexSet_iff_forall_coord_eq_of_isCoordProd`, `inner_translatedMap_eq` |
| Section 3 remark & Section 4 (First-order extension of isometries) | Unboundedness remark (`lines 431–437`), Definition 4.1 (`def:ext`), Lemma 4.1 (`lem:3.2`), Theorem 4.2 (`thm:new3`) | [`FirstOrderExt.lean`](Papers/arxiv_2112_13563/FirstOrderExt.lean) | `not_isBounded_genSpan`, `ssubset_genSpan`, `firstOrderExt_well_defined`, `firstOrderExt`, `inner_translated_firstOrderExt_eq`, `isDaIsometryOn_firstOrderExt`, `firstOrderExtLinearIsometry`, `firstOrderExt_linear_extension_thm` |
| Section 5 (Second-order generalized linear span) | Definition 5.1 (`def:6.1`), Remarks 5.1 (`rem:31`), 5.2 (`rem:new3.1`), Lemmas 5.1 (`lem:6.1`), 5.2 (`lem:3.8`), 5.3 (`lem:setahob`) | [`HigherOrderSpans.lean`](Papers/arxiv_2112_13563/HigherOrderSpans.lean) | `genSpanIter`, `extIter`, `genSpanTwo`, `extTwo`, `genSpanIter_eq_of_pos`, `extIter_eq_of_pos`, `genSpanTwo_eq_closure`, `genSpanIter_eq_two_of_two_le`, `completeSpace_genSpanTwoSubmodule`, `add_smul_basisVec_mem_genSpanTwo` |
| Section 6 (Basic cylinders and basic intervals) | Definition 6.1 (`def:basic`), Theorems 6.1 (`thm:set9`), 6.2 (`thm:3.7`), 6.3 (`thm:setten`), 6.4 (`thm:setsib`) | [`CylindersAndIntervals.lean`](Papers/arxiv_2112_13563/CylindersAndIntervals.lean) | `BasicInterval`, `IsBasicCylinder`, `IsBasicInterval`, `IsTranslatedBasic`, `genSpan_eq_series_of_isTranslatedBasic`, `series_subset_genSpanTwo`, `genSpanTwo_eq_series_of_isCoordProd`, `subset_genSpan_subset_genSpanTwo_of_isTranslatedBasic`, `isNonDegenerate_genSpanTwo_iff_eq_univ` |
| Section 7 (Second-order extension of isometries) | Theorems 7.1 (`thm:setahob`), 7.2 (`thm:setyol`), 7.3 (`thm:new4`), 7.4 (`thm:2018-11-7`) | [`SecondOrderExt.lean`](Papers/arxiv_2112_13563/SecondOrderExt.lean) | `extTwoLinearIsometry`, `extTwo_linear_extension_thm`, `extIter_eq_extTwo_of_two_le`, `hasSum_translated_extIter_of_isTranslatedBasic`, `genSpanIter_image_eq`, `genSpanTwo_image_eq` |
| Section 8 (Extension to entire space), Section 10 (Discussion) & Section 11 (Conclusion) | Definition 8.1 (`def:3.5`), Lemmas 8.1 (`lem:8.1`), `lines 3157–3214`, 8.2 (`lem:8.2`), Theorem 8.3 (`thm:3.17`), Section 10 orthogonal decomposition | [`WholeSpaceExt.lean`](Papers/arxiv_2112_13563/WholeSpaceExt.lean) | `tildeIntervalSet`, `wholeSpaceExt`, `extTwoImageHilbertBasis`, `indexSet_genSpanTwo_tildeIntervalSet`, `wholeSpaceExtRangeHilbertBasis`, `wholeSpaceExt_extension_thm`, `wholeSpaceExt_univ_extension_thm`, `wholeSpaceExtRangeSubmodule_eq_sup_orthogonal_inf`, `combined_orthonormal_hilbertBasis_wholeSpaceExtRange`, `wholeSpaceExt_witness_joint_nonvacuity` |
| Section 9 (Applications) | Euclidean subspace identification (`lines 3612–3641`), Theorem 9.1 (`thm:9.1`) | [`FiniteDimApp.lean`](Papers/arxiv_2112_13563/FiniteDimApp.lean) | `finExtendWeight`, `finEmb`, `inner_finEmb_eq_sum`, `norm_finEmb_eq_sqrt`, `wholeSpaceExtFin`, `wholeSpaceExtFin_extension_thm`, `wholeSpaceExt_finEmbedded_extension_thm`, `wholeSpaceExtFin_witness_joint_nonvacuity` |
| Statement-discrepancy counterexamples | Counterexamples for `lem:doolset`, `thm:3.7`, `lem:8.1`, `thm:3.17`, `thm:9.1` | [`Errata.lean`](Papers/arxiv_2112_13563/Errata.lean) | `errata_lem_doolset`, `errata_thm_3_7`, `errata_lem_8_1`, `errata_thm_3_17`, `errata_geomHalfWeight_counterexamples`, `errata_thm_9_1` |
| Umbrella re-export | Re-exports all modules under `namespace Papers.arxiv_2112_13563` | [`Papers/arxiv_2112_13563.lean`](Papers/arxiv_2112_13563/) | — |

## Verification

From the repository root, build and verify the umbrella module and its axiom footprint with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2112_13563
```

## Formalization Notes

This document records statement discrepancies and their repairs encountered while formalizing Soon-Mo Jung, *"Extension of isometries in real Hilbert spaces"*, `arXiv:2112.13563v1` (submitted 2021-12-27; compiled `main.tex`, lines 1–3975).

All five items below stem from a single underlying geometric phenomenon: the index set $\Lambda(E)$ (`def:Lambda`, Definition 3.2) detects coordinate-parallel steps $x, x + \alpha e_i \in E$ ($\alpha \ne 0$), which need not detect coordinates that vary only diagonally across $E$ unless $E$ (or $\mathrm{GS}^2(E, p)$) satisfies coordinate-product closure. Every counterexample below is formalized on the genuine weighted Hilbert carrier `MaSpace a ha` (`SequenceSpace.WeightedLp 2 a ha ℝ`, instantiated explicitly on the square-summable geometric weight $a_n = 2^{-(n+1)}$) or `EuclideanSpace ℝ (Fin 2)` in [`Errata.lean`](Papers/arxiv_2112_13563/Errata.lean), satisfying all standing and local hypotheses of the corresponding statement in `arXiv:2112.13563v1`.

*(Index convention note: `main.tex` indexes sequences over $\mathbb{N} = \{1, 2, \ldots\}$, whereas Lean indexes sequences over `ℕ = {0, 1, ...}` via shifting by $1$; thus $\{e_1, e_2\}$ in `main.tex` corresponds to `{basisVec a ha 0, basisVec a ha 1}` in Lean.)*

---

### 1. Section 3, Lemma 3.2 (`lem:doolset`, `main.tex` lines 544–580): Forward Direction of $i \notin \Lambda(E) \iff \forall x \in \mathrm{GS}(E, p),\, x_i = p_i$

### Compiled source statement (`arXiv:2112.13563v1`)

Lemma 3.2 states that for any bounded subset $E \subseteq M_a$, any $p = (p_1, p_2, \ldots) \in E$, and any coordinate index $i$:

$$i \notin \Lambda(E) \iff \forall x = (x_1, x_2, \ldots) \in \mathrm{GS}(E, p), \quad x_i = p_i.$$

### Discrepancy

The $(\Leftarrow)$ implication holds unconditionally for every $E \subseteq M_a$ and $p \in E$. However, in the $(\Rightarrow)$ proof (`main.tex` lines 555–570), the argument infers from $i \notin \Lambda(E)$ that every $x \in E$ must satisfy $x_i = p_i$. By Definition 3.2 (`def:Lambda`), $i \in \Lambda(E)$ requires two elements of $E$ that differ *exclusively* in coordinate $i$ ($x \in E$ and $x + \alpha e_i \in E$ with $\alpha \ne 0$). For the bounded two-point diagonal subset

$$E = \{0, e_0 + e_1\} \subseteq [0, 1]^{\mathbb{N}} \cap M_a, \qquad p = 0 \in E,$$

the two elements $0$ and $e_0 + e_1$ differ simultaneously in coordinates $0$ and $1$, so $\Lambda(E) = \emptyset$; in particular $0 \notin \Lambda(E)$, yet $x = e_0 + e_1 \in E \subseteq \mathrm{GS}(E, 0)$ has $0$-th coordinate $x_0 = 1 \ne 0 = p_0$.

### Counterexample and repaired statements

- **Counterexample (`Papers/arxiv_2112_13563/Errata.lean`)**:
  - `Papers.arxiv_2112_13563.errata_lem_doolset` (and `errata_geomHalfWeight_counterexamples` for $a_n = 2^{-(n+1)}$ with $\sum_n a_n^2 = 1/3 < \infty$) proves that $E = \{0, e_0 + e_1\} \subseteq I^\omega$ is bounded, contains at least two elements, contains $0$, and satisfies $0 \notin \Lambda(E)$, while $e_0 + e_1 \in \mathrm{GS}(E, 0)$ satisfies $(e_0 + e_1)_0 \ne 0$.
- **Repaired statements (`Papers/arxiv_2112_13563/Prelims.lean`)**:
  - `Papers.arxiv_2112_13563.notMem_indexSet_of_forall_coord_eq` proves the $(\Leftarrow)$ direction unconditionally.
  - `Papers.arxiv_2112_13563.notMem_indexSet_iff_forall_coord_eq_of_isCoordProd` proves the full equivalence under coordinate-product closure `IsCoordProd E` ($\forall x, y \in E,\, \forall i,\, x + (y_i - x_i) e_i \in E$), which holds automatically for all basic cylinders, basic intervals, and their translations (`IsTranslatedBasic.isCoordProd` in `CylindersAndIntervals.lean`, covering the paper's applications of Lemma 3.2 to $J$ and $\hat{J}$).

---

### 2. Section 6, Theorem 6.2 (`thm:3.7`, `main.tex` lines 2002–2109): Coordinate-Series Characterization of $\mathrm{GS}^2(E, p)$

### Compiled source statement (`arXiv:2112.13563v1`)

Theorem 6.2 states that if a bounded subset $E \subseteq M_a$ contains at least two elements and $p \in E$, then

$$\mathrm{GS}^2(E, p) = \left\{ u \in M_a : u - p = \sum_{i \in \Lambda(\mathrm{GS}^2(E, p))} \alpha_i e_i \text{ for some } \alpha_i \in \mathbb{R} \right\}.$$

### Discrepancy

The $(\supseteq)$ inclusion holds unconditionally whenever $p \in E$. For the $(\subseteq)$ inclusion, the proof (`main.tex` lines 2046–2056) applies the forward direction of Lemma 3.2 to $\mathrm{GS}^2(E, p)$ to conclude that $u_i = p_i$ for every $u \in \mathrm{GS}^2(E, p)$ and $i \notin \Lambda(\mathrm{GS}^2(E, p))$. On the bounded two-point diagonal set $E = \{0, e_0 + e_1\} \subseteq I^\omega$ with $p = 0$, one has $\mathrm{GS}(E, 0) = \mathrm{GS}^2(E, 0) = \mathbb{R}(e_0 + e_1)$, which contains no nonzero multiple of any single basis vector $e_i$. Hence $\Lambda(\mathrm{GS}^2(E, 0)) = \emptyset$, so the series set on the right-hand side reduces to $\{0\}$, whereas $e_0 + e_1 \in \mathrm{GS}^2(E, 0)$.

### Counterexample and repaired statements

- **Counterexample (`Papers/arxiv_2112_13563/Errata.lean`)**:
  - `Papers.arxiv_2112_13563.errata_thm_3_7` proves on $E = \{0, e_0 + e_1\} \subseteq I^\omega$ that $E$ is bounded and nontrivial with $0 \in E$ and $\Lambda(\mathrm{GS}^2(E, 0)) = \emptyset$, refuting the $(\subseteq)$ inclusion.
- **Repaired statements (`Papers/arxiv_2112_13563/CylindersAndIntervals.lean`)**:
  - `Papers.arxiv_2112_13563.series_subset_genSpanTwo` proves the $(\supseteq)$ inclusion unconditionally.
  - `Papers.arxiv_2112_13563.genSpanTwo_eq_series_of_isCoordProd` and `genSpanTwo_eq_forall_coord_of_isCoordProd` prove the exact series and coordinate characterizations under `IsCoordProd (genSpanTwo E p)`.

---

### 3. Section 8, Lemma 8.1 (`lem:8.1`, `main.tex` lines 3057–3150): Completeness of Image Orthonormal System in $\mathrm{GS}^2(E_2, q) - q$

### Compiled source statement (`arXiv:2112.13563v1`)

Lemma 8.1 states that if $E_1 \subseteq I^\omega$ is bounded, contains at least two elements, and is $d_a$-isometric to $E_2 \subseteq I^\omega$ via a surjective $d_a$-isometry $f : E_1 \to E_2$ with $p \in E_1$ and $q = f(p)$, then

$$\left\{ \frac{1}{a_i} (T_{-q} \circ F_2 \circ T_p)(e_i) \right\}_{i \in \Lambda(\mathrm{GS}^2(E_1, p))}$$

is a complete orthonormal sequence in $\mathrm{GS}^2(E_2, q) - q$.

### Discrepancy

Orthonormality of the family holds unconditionally. However, the completeness step (`main.tex` lines 3100–3109, Equation `eq:2021-11-30`) invokes Theorem 6.2 (`thm:3.7`) to expand an arbitrary $x - p \in \mathrm{GS}^2(E_1, p) - p$ along $\{e_i\}_{i \in \Lambda(\mathrm{GS}^2(E_1, p))}$. Taking $E_1 = E_2 = \{0, e_0 + e_1\} \subseteq I^\omega$, $f = \mathrm{id}$, and $p = q = 0$, the index set $\Lambda(\mathrm{GS}^2(E_1, 0))$ is empty, whereas $\mathrm{GS}^2(E_2, 0) - 0$ contains the nonzero vector $e_0 + e_1$, which is orthogonal to the empty family; thus the orthogonal complement of the span is nonzero.

### Counterexample and repaired statements

- **Counterexample (`Papers/arxiv_2112_13563/Errata.lean`)**:
  - `Papers.arxiv_2112_13563.errata_lem_8_1` proves that on $E_1 = E_2 = \{0, e_0 + e_1\}$ with $f = \mathrm{id}$ and $p = 0$, the vector $e_0 + e_1 \in \mathrm{GS}^2(E_2, 0) - 0$ is nonzero and orthogonal to all vectors indexed by $\Lambda(\mathrm{GS}^2(E_1, 0))$, so the orthogonal complement of their span is not `⊥`.
- **Repaired statements (`Papers/arxiv_2112_13563/WholeSpaceExt.lean`)**:
  - `Papers.arxiv_2112_13563.orthonormal_extTwo_translated_basisVec` proves orthonormality without `IsCoordProd`.
  - `Papers.arxiv_2112_13563.orthogonal_span_extTwo_translated_basisVec_eq_bot` and `extTwoImageHilbertBasis` prove completeness and construct the `HilbertBasis` of `genSpanTwoSubmodule E₂ (f p) (hf.1 hp)` under `IsCoordProd (genSpanTwo E₁ p)`.

---

### 4. Section 8, Theorem 8.3 (`thm:3.17`, `main.tex` lines 3325–3588): Extension Property $G_2|_{\mathrm{GS}^2(E_1, p)} = F_2$

### Compiled source statement (`arXiv:2112.13563v1`)

Theorem 8.3 states that under the standing assumptions of Definition 8.1 (`def:3.5`) — bounded $E_1 \subseteq I^\omega$ with at least two elements, surjective $d_a$-isometry $f : E_1 \to E_2 \subseteq I^\omega$, $q = f(p)$, $\mathbb{N} \setminus \Lambda(\mathrm{GS}^2(E_1, p)) \ne \emptyset$, $\Lambda(\mathrm{GS}^2(E_1, p)) \subseteq \Lambda \subseteq \mathbb{N}$, and orthonormal $\{a_i^{-1} e'_i\}_{i \in \Lambda}$ agreeing with $a_i^{-1} (T_{-q} \circ F_2 \circ T_p)(e_i)$ on $\Lambda(\mathrm{GS}^2(E_1, p))$ — the map $G_2 : \mathrm{GS}^2(\tilde{J}, p) \to M_a$ is a $d_a$-isometry, $T_{-q} \circ G_2 \circ T_p$ is linear on $\mathrm{GS}^2(\tilde{J}, p) - p$, and $G_2$ extends $F_2$.

### Discrepancy

Parts (a)–(c) of the proof ($G_2$ is a $d_a$-isometry and $T_{-q} \circ G_2 \circ T_p$ preserves inner products and is linear on $\mathrm{GS}^2(\tilde{J}, p) - p$) hold unconditionally because $\tilde{J}$ is a basic cylinder or basic interval. However, part (d) (`main.tex` lines 3508–3530) invokes Theorem 6.2 (`thm:3.7`) to identify $\mathrm{GS}^2(E_1, p)$ with $\mathrm{GS}(\hat{J}, p)$. On $E_1 = E_2 = \{0, e_0 + e_1\} \subseteq I^\omega$ with $p = q = 0$ and $f = \mathrm{id}$, we have $\Lambda(\mathrm{GS}^2(E_1, 0)) = \emptyset$, so choosing $e'_i = -e_i$ satisfies orthonormality of $\{a_i^{-1} e'_i\}_{i \in \Lambda}$ and vacuously matches $(T_{-q} \circ F_2 \circ T_p)(e_i)$ on $\Lambda(\mathrm{GS}^2(E_1, 0)) = \emptyset$. Yet at $u = e_0 + e_1 \in E_1 \subseteq \mathrm{GS}^2(E_1, 0)$, $F_2(e_0 + e_1) = f(e_0 + e_1) = e_0 + e_1$, whereas $G_2(e_0 + e_1)$ equals $0$ for $\Lambda = \emptyset$, $-e_0$ for strict intermediate $\Lambda = \{0\}$, and $-e_0 - e_1$ for $\Lambda = \mathbb{N}$ (note also that for $\Lambda = \emptyset$ or $\Lambda = \{0\}$, $e_0 + e_1 \notin \mathrm{GS}^2(\tilde{J}, 0)$).

### Counterexample and repaired statements

- **Counterexample (`Papers/arxiv_2112_13563/Errata.lean`)**:
  - `Papers.arxiv_2112_13563.errata_thm_3_17` (and `errata_geomHalfWeight_counterexamples`) proves that all unguarded hypotheses of Theorem 8.3 hold on $E_1 = E_2 = \{0, e_0 + e_1\}$ with $e'_i = -e_i$, while `wholeSpaceExt Λ 0 0 e' (e₀ + e₁) ≠ extTwo E₁ 0 id (e₀ + e₁)` for $\Lambda \in \{\emptyset, \{0\}, \mathbb{N}\}$.
- **Repaired statements (`Papers/arxiv_2112_13563/WholeSpaceExt.lean`)**:
  - `Papers.arxiv_2112_13563.isDaIsometryOn_wholeSpaceExt` and `wholeSpaceExt_translated_isLinearMap` prove the $d_a$-isometry and linearity properties of $G_2$ unconditionally.
  - `Papers.arxiv_2112_13563.wholeSpaceExt_extension_thm` and `wholeSpaceExt_univ_extension_thm` prove the full domain inclusion $\mathrm{GS}^2(E_1, p) \subseteq \mathrm{GS}^2(\tilde{J}, p)$ and extension identity $G_2|_{\mathrm{GS}^2(E_1, p)} = F_2$ (and $G_2|_{E_1} = f$) under `IsCoordProd (genSpanTwo E₁ p)`, certified jointly non-vacuous in infinite dimensions by `wholeSpaceExt_witness_joint_nonvacuity`.

---

### 5. Section 9, Theorem 9.1 (`thm:9.1`, `main.tex` lines 3662–3683): Finite-Dimensional Extension on $[0, 1]^n$

### Compiled source statement (`arXiv:2112.13563v1`)

Theorem 9.1 specializes Theorem 8.3 to bounded subsets $E_1, E_2 \subseteq [0, 1]^n$ containing at least two elements in $\mathbb{R}^n$ with the standard Euclidean metric.

### Discrepancy

For $n \ge 2$, Theorem 9.1 inherits the exact same requirement as Theorem 8.3: on $E_1 = E_2 = \{0, e_0 + e_1\} \subseteq [0, 1]^2$ in $\mathbb{R}^2$ with $p = q = 0$, $f = \mathrm{id}$, and $e'_i = -e_i$, the index set $\Lambda(\mathrm{GS}^2(E_1, 0))$ is empty, and for $\Lambda \in \{\emptyset, \{0\}, \{0, 1\}\}$ the finite-dimensional map $G_2$ evaluates at $e_0 + e_1$ to $0$, $-e_0$, and $-e_0 - e_1$, respectively, rather than $F_2(e_0 + e_1) = e_0 + e_1$.

### Counterexample and repaired statements

- **Counterexample (`Papers/arxiv_2112_13563/Errata.lean`)**:
  - `Papers.arxiv_2112_13563.errata_thm_9_1` refutes the unguarded statement in `EuclideanSpace ℝ (Fin 2)` across $\Lambda \in \{\emptyset, \{0\}, \mathrm{univ}\}$.
- **Repaired statements (`Papers/arxiv_2112_13563/FiniteDimApp.lean`)**:
  - `Papers.arxiv_2112_13563.wholeSpaceExtFin_extension_thm` and `wholeSpaceExt_finEmbedded_extension_thm` prove the repaired finite-dimensional extension theorem under `IsCoordProdFin (genSpanTwoFin E₁ p)` (and `IsCoordProd (genSpanTwo (emb '' E₁) (emb p))`), certified jointly non-vacuous in `EuclideanSpace ℝ (Fin 2)` by `wholeSpaceExtFin_witness_joint_nonvacuity`.
