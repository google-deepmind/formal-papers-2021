# Extended double covers of non-symmetric association schemes of class 2

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Takuya Ikuta and Akihiro Munemasa, *"Extended double covers of non-symmetric association schemes of class $2$"*, `arXiv:2109.14810v2` (arXiv submission date September 29, 2021; v2 manuscript dated February 18, 2022). Every sound definition, lemma, theorem, construction, and remark in `main.tex` (Sections 1–4) is formalized under standard Lean axioms (with two missing-`i` display typos in Eqs. (26)–(27) and $Q$ repaired and proved), while two compiled claims — Section 1's `"and self-dual"` (`main.tex:162-165`) and Section 1/4 Remark 6's Eq. (3) eigenmatrix claim (`main.tex:148-157, 450-451`) — are formally refuted under all standing hypotheses (with no downstream results omitted; see `## Refuted Claims and Repairs` and `## Formalization Notes`).

## Formalization Notes

Formalization target: Takuya Ikuta and Akihiro Munemasa, *"Extended double covers of non-symmetric association schemes of class $2$"*, `arXiv:2109.14810v2` (`main.tex`, manuscript dated February 18, 2022). Every discrepancy below concerns compiled statements in `main.tex`; each repair and refutation is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing `i` in Eqs. (26)–(27) (`main.tex:403-404`, `arXiv:2109.14810v2`)

- **Compiled statement**: In the proof of Theorem 4, Eqs. (26) and (27) write
  $$E_1 = \frac{1}{4}\left(C_0 - \frac{1}{\sqrt{m}}(C_1 - C_2) - C_3\right), \qquad E_2 = \frac{1}{4}\left(C_0 + \frac{1}{\sqrt{m}}(C_1 - C_2) - C_3\right),$$
  omitting the imaginary unit `i` (`Complex.I`).
- **Disproof under all standing hypotheses**: In `Papers/arxiv_2109_14810/MainResults.lean`, the literal formulas `Papers.arxiv_2109_14810.edcLiteralIdempotentOne` and `Papers.arxiv_2109_14810.edcLiteralIdempotentTwo` are proved non-idempotent ($E_1^2 \ne E_1$ and $E_2^2 \ne E_2$) for every non-symmetric class-2 association scheme `A` in `Papers.arxiv_2109_14810.not_idempotent_edcLiteralIdempotentOne` and `Papers.arxiv_2109_14810.not_idempotent_edcLiteralIdempotentTwo`, with concrete `[Nontrivial]` witness `Papers.arxiv_2109_14810.exists_edc_hanaki_as08` (`Witnesses.lean`).
- **Formalization**: Inserting `i` gives $E_{1,2} = \frac{1}{4}(C_0 \mp \frac{i}{\sqrt{m}}(C_1 - C_2) - C_3)$, defined in `Papers.arxiv_2109_14810.edcIdempotent`, proved to form a primitive idempotent basis (`isPrimitiveIdempotentBasis_edcIdempotent`) with first eigenmatrix Eq. (2) (`firstEigenmatrix_edcAdj`).

### 2. Missing `i` in Section 4 displayed second eigenmatrix $Q$ (`main.tex:410-416`, `arXiv:2109.14810v2`)

- **Compiled statement**: Immediately following Eqs. (25)–(28), the displayed second eigenmatrix $Q$ writes $\mp \frac{m+1}{2\sqrt{m}}$ and $\pm \frac{m+1}{2\sqrt{m}}$ in rows `1` and `2` (columns `1` and `2`), again omitting the factor `i`.
- **Disproof under all standing hypotheses**: `Papers.arxiv_2109_14810.edcEigenmatrix_mul_edcLiteralSecondEigenmatrix_ne` (`MainResults.lean`) proves that for every $m \ge 1$, `edcEigenmatrix m * edcLiteralSecondEigenmatrix m ≠ (2 * (m + 1)) • 1`.
- **Formalization**: `Papers.arxiv_2109_14810.edcSecondEigenmatrix` multiplies the `(1, 1), (1, 2), (2, 1), (2, 2)` entries by `i`, matching `secondEigenmatrix (edcAdj A) (edcIdempotent A)` in `secondEigenmatrix_edcAdj` and satisfying `edcEigenmatrix_mul_edcSecondEigenmatrix`.

### 3. Section 1 `"and self-dual"` claim (`main.tex:162-165`, `arXiv:2109.14810v2`)

- **Compiled statement**: Section 1 states that `"The extended double cover is a non-symmetric fission of a cocktail party graph, and self-dual."`
- **Note**: While the cocktail-party fission statement holds (`isSymmAssociationScheme_edcSymmetrization` and `edcSymmetrizationIsoCocktailParty` in `FissionAndSelfDuality.lean`), the extended double cover on $2(m + 1)$ points ($m \equiv 3 \pmod 4$, hence $m \ge 3$) has valencies $(k_0, k_1, k_2, k_3) = (1, m, m, 1)$ and multiplicities $(m_0, m_1, m_2, m_3) = (1, (m+1)/2, (m+1)/2, m)$ (`multiplicity_edcIdempotent`). Since $m \ge 3$ forces $(m + 1)/2 \notin \{1, m\}$, no ordering of any primitive idempotent basis can satisfy $m_i = k_i$, nor $P = Q$ or $P = \overline{Q}$.
- **Disproofs under all standing hypotheses**:
  - `Papers.arxiv_2109_14810.not_isFormallySelfDual_edcIdempotent` (`FissionAndSelfDuality.lean`): `edcIdempotent A` is not formally self-dual for any non-symmetric class-2 scheme `A`.
  - `Papers.arxiv_2109_14810.not_exists_perm_valency_eq_multiplicity_edcAdj` (`FissionAndSelfDuality.lean`): for every primitive idempotent basis `E'` and every bijection `σ`, `valency (edcAdj A) i = multiplicity (E' (σ i))` cannot hold for all `i`.
  - `Papers.arxiv_2109_14810.not_exists_perm_firstEigenmatrix_eq_secondEigenmatrix_edcAdj` (`FissionAndSelfDuality.lean`): for every basis `E'` and every permutation `σ`, `P ≠ Q` and `P ≠ Q.map star`.
  - Standing-hypothesis `[Nontrivial]` non-vacuity witness: `Papers.arxiv_2109_14810.exists_edc_hanaki_as08` (`Witnesses.lean`, `8` vertices from `ZMod 3`).
- **Downstream impact**: No subsequent theorem in Sections 2–4 relies on self-duality; all remaining claims are formalized.

### 4. Section 1 & Section 4 Remark 6 Eq. (3) eigenmatrix claim (`main.tex:148-157, 427-451, 460-463`, `arXiv:2109.14810v2`)

- **Compiled statement**: For a symmetric class-2 association scheme $\{A_0, A_1, A_2\}$ on $m$ points with $k = 2\mu$ (meaning $k_1 = 2 p_{1,1}^2$), Remark 6 asserts that $D_1$ (`taylorAdj A 1`) is the adjacency matrix of a Taylor graph `"and its first eigenmatrix is given by (3)"` (`main.tex:148-157, 450-451`), which displays middle eigenvalues $\pm\sqrt{m}$.
- **Note**: The scheme $\{D_0, D_1, D_2, D_3\}$ is always a symmetric class-3 association scheme (`isSymmAssociationScheme_taylorAdj`) and $D_1$ is always a Taylor graph (`isTaylorGraph_taylorGraph` in `TaylorAnalogue.lean`). However, its exact first eigenmatrix (`taylorGeneralEigenmatrix`, `exists_primitiveIdempotentBasis_taylorAdj` in `TaylorSpectrum.lean`) has middle eigenvalues $\theta_{\pm} = \frac{(k_1 - k_2) \pm \sqrt{(k_1 - k_2)^2 + 4m}}{2}$, the roots of $t^2 - (k_1 - k_2)t - m = 0$. Consequently, Eq. (3) is realized if and only if $k_1 = k_2$ (`exists_primitiveIdempotentBasis_eq_taylorLiteralEigenmatrix_iff`, positively witnessed on $12$ vertices from the $5$-cycle by `exists_taylorGraph_cycleFive`). When $k_1 \ne k_2$, Eq. (3) fails for every primitive idempotent basis and every row/column permutation.
- **Disproofs under all standing hypotheses**:
  - `Papers.arxiv_2109_14810.not_exists_perm_firstEigenmatrix_eq_taylorLiteral_of_valency_ne` (`TaylorSpectrum.lean`): basis- and permutation-independent refutation whenever `valency A 1 ≠ valency A 2`.
  - `Papers.arxiv_2109_14810.not_exists_perm_firstEigenmatrix_eq_taylorLiteral_kneserSixTwo` (`TaylorSpectrum.lean`): concrete standing-hypothesis counterexample from the $15$-point Kneser/Johnson association scheme (`kneserSixTwoAdj`, $\mathrm{KG}(6, 2) = \overline{T(6)}$ with $k_1 = 6 = 2\mu$ and $k_2 = 8$), giving a $32$-vertex Taylor graph with intersection array `(15, 8, 1; 1, 8, 15)` whose first eigenmatrix never matches Eq. (3).
- **Downstream impact**: No subsequent theorem in Section 4 depends on Eq. (3).

## Source & Attribution

- **Title**: *Extended double covers of non-symmetric association schemes of class $2$*
- **Author(s)**: Takuya Ikuta, Akihiro Munemasa
- **Copyright**: Copyright © 2021 Takuya Ikuta, Akihiro Munemasa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.14810v2 (`arXiv:2109.14810v2`); arXiv math.CO (submitted 2021-09-29; v2 manuscript dated 2022-02-18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, repairs, witnesses, and refutations reside inside `namespace Papers.arxiv_2109_14810` and rely strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on canonical `Mathlib` and `PaperLib` carriers for association schemes, Bose–Mesner algebras, eigenmatrices, Delsarte formal self-duality, digraphs, and distance-regular / Taylor / Kneser / cocktail-party graphs.

- Every sound compiled definition, equation, lemma, theorem, construction, and remark in `main.tex` (Sections 1–4) is proved.
- Two display equations omitting the imaginary unit `i` (Eqs. (26)–(27) at `main.tex:403-404` and Section 4's displayed second eigenmatrix `Q` at `main.tex:410-416`) have both their literal forms formally refuted and their amended forms proved (`MainResults.lean`, `## Formalization Notes`).
- Two compiled claims in the paper do not hold as stated across their standing hypotheses and are formally refuted (see `## Refuted Claims and Repairs` below and `## Formalization Notes`):
  1. Section 1's claim that the extended double cover is `"self-dual"` (`main.tex:162-165`).
  2. Section 1 / Section 4 Remark 6's claim that the symmetric Taylor-graph construction always has first eigenmatrix Eq. (3) (`main.tex:148-157, 427-451`), which is proved to hold if and only if $k_1 = k_2$.

Contextual bibliography citations in Section 1 mentioning S. Y. Song (1995) and Ikuta–Munemasa (2019) on complex Hadamard matrices are background remarks rather than claims proved in this paper.

## Refuted Claims and Repairs

- **Section 1 `"and self-dual"` claim (`main.tex:162-165`, `arXiv:2109.14810v2`)**: `"and self-dual"` is refuted under all standing hypotheses across every primitive idempotent basis and ordering by `Papers.arxiv_2109_14810.not_isFormallySelfDual_edcIdempotent`, `Papers.arxiv_2109_14810.not_exists_perm_valency_eq_multiplicity_edcAdj`, and `Papers.arxiv_2109_14810.not_exists_perm_firstEigenmatrix_eq_secondEigenmatrix_edcAdj` (`FissionAndSelfDuality.lean`), with `[Nontrivial]` standing-hypothesis non-vacuity witness `Papers.arxiv_2109_14810.exists_edc_hanaki_as08` (`Witnesses.lean`); see `## Formalization Notes`. Downstream results not formalized (depend on refuted Section 1 self-duality claim): None (all theorems, lemmas, definitions, and remarks in Sections 2–4 are independent and formalized).
- **Section 1 & Section 4 Remark 6 Eq. (3) claim (`main.tex:148-157, 427-451, 460-463`, `arXiv:2109.14810v2`)**: the Eq. (3) eigenmatrix claim is refuted whenever $k_1 \ne k_2$ across every primitive idempotent basis and permutation by `Papers.arxiv_2109_14810.not_exists_perm_firstEigenmatrix_eq_taylorLiteral_of_valency_ne` and concretely via $\mathrm{KG}(6, 2) = \overline{T(6)}$ on $32$ vertices by `Papers.arxiv_2109_14810.not_exists_perm_firstEigenmatrix_eq_taylorLiteral_kneserSixTwo` (`TaylorSpectrum.lean`), alongside the sharp iff characterization `Papers.arxiv_2109_14810.exists_primitiveIdempotentBasis_eq_taylorLiteralEigenmatrix_iff` and positive $12$-vertex $C_5$ realization `Papers.arxiv_2109_14810.exists_taylorGraph_cycleFive`; see `## Formalization Notes`. Downstream results not formalized (depend on refuted Remark 6 Eq. (3) claim): None (all other claims in Section 4 are independent and formalized).

## Module Overview

- `Papers/arxiv_2109_14810.lean`: Root module re-exporting all eight submodules.
- `Papers/arxiv_2109_14810/Preliminaries.lean`: Section 2 and Section 1 Eq. (1). Defines `paperIntersectionMatrix`, proves Eq. (5) (`intersectionNumber_eq_sum`), establishes $k_1 = k_2 = m_1 = m_2 = (m-1)/2$, $m \equiv 3 \pmod 4$ (`card_eq_four_mul_intersectionNumber_add_three`), Eqs. (6)–(10), and the primitive idempotent basis realizing Eq. (1) (`exists_primitiveIdempotentBasis_nonsymmClassTwo`).
- `Papers/arxiv_2109_14810/ExtendedDoubleCover.lean`: Section 3. Defines `EDCVertex`, `rectAllOnes`, `fromBlocks4`, and the extended double cover `{C₀, C₁, C₂, C₃}` (`edcAdj`, Definition 1), proves explicit block forms Eqs. (15)–(16), proves Remark 2 (`edcDigraphIso`, `iso_matrixDigraph_edcAdj_one_two`), and proves all multiplication identities of Lemma 3 (Eqs. (17)–(21)).
- `Papers/arxiv_2109_14810/MainResults.lean`: Section 4 through Theorem 4. Proves `edcAdj A` is a non-symmetric commutative class-3 association scheme (`isAssociationScheme_edcAdj`, `isCommAssociationScheme_edcAdj`, `not_isSymmAssociationScheme_edcAdj`), verifies Eqs. (22)–(24), constructs the repaired idempotents `edcIdempotent` (Eqs. (25)–(28)), proves `firstEigenmatrix_edcAdj` (Eq. (2)), `secondEigenmatrix_edcAdj`, and `multiplicity_edcIdempotent`, and provides a counterexample to the literal `i`-less formulas (`not_idempotent_edcLiteralIdempotentOne`, `not_idempotent_edcLiteralIdempotentTwo`, `edcEigenmatrix_mul_edcLiteralSecondEigenmatrix_ne`).
- `Papers/arxiv_2109_14810/FissionAndSelfDuality.lean`: Section 1 (`main.tex:162-165`). Defines `edcSymmetrization` (`{C₀, C₁ + C₂, C₃}`), proves it is a symmetric class-2 scheme whose nontrivial graph is isomorphic to `SimpleGraph.cocktailPartyGraph (Fintype.card X + 1)` (`edcSymmetrizationIsoCocktailParty`), and proves the basis-independent non-self-duality theorems.
- `Papers/arxiv_2109_14810/Doubling.lean`: Section 4 (Definition 7, Eq. (4), Theorem 8). Defines `DoublingVertex` (`2m + 1` points) and `doublingAdj`, proves `doublingAdj A` is a non-symmetric class-2 scheme realizing Eq. (4) (`exists_primitiveIdempotentBasis_doublingAdj`), defines the explicit vertex permutation `edcDoublingEquiv` matching `[5,6,3,2,1,7,4,8]`, and proves Eqs. (29)–(32) (`submatrix_edcAdj_doublingAdj`, `reindex_edcAdj_doublingAdj`, `isAssociationScheme_edcDoublingBlock`).
- `Papers/arxiv_2109_14810/Witnesses.lean`: Section 4 (`main.tex:422-425, 494-496`). Constructs Paley schemes `paleySevenAdj` (`ZMod 7`) and `paleyElevenAdj` (`ZMod 11`), proves `A₁` and `A₂` of `paleySevenAdj` define isomorphic digraphs (`iso_paleySevenAdj_one_two`) whereas their doublings define non-isomorphic digraphs via an out-neighborhood diamond invariant (`not_iso_doubling_paleySeven`), and instantiates Theorem 4 on `8`, `16`, and `24` vertices corresponding to Hanaki's `as08[6]`, `as16[11]`, and `as24[14]` (`exists_edc_hanaki_as08`, `exists_edc_hanaki_as16`, `exists_edc_hanaki_as24`).
- `Papers/arxiv_2109_14810/TaylorAnalogue.lean`: Section 4 Taylor-graph remark (`main.tex:427-449`). Defines `taylorAdj` (`{D₀, D₁, D₂, D₃}`), proves it is a symmetric class-3 association scheme whenever `A` is a symmetric class-2 scheme with $k_1 = 2\mu$ (`isSymmAssociationScheme_taylorAdj`), and proves $D_1$ defines a Taylor graph (`isTaylorGraph_taylorGraph`, `isAntipodal_taylorGraph`).
- `Papers/arxiv_2109_14810/TaylorSpectrum.lean`: Section 1 Eq. (3) (`main.tex:148-157`) and Section 4 (`main.tex:450-451, 460-463`). Computes the exact first eigenmatrix `taylorGeneralEigenmatrix` (`exists_primitiveIdempotentBasis_taylorAdj`), establishes the sharp iff characterization `exists_primitiveIdempotentBasis_eq_taylorLiteralEigenmatrix_iff`, provides the $12$-vertex $C_5$ realization (`exists_taylorGraph_cycleFive`), and proves the general and $32$-vertex $\mathrm{KG}(6, 2)$ refutations (`not_exists_perm_firstEigenmatrix_eq_taylorLiteral_of_valency_ne`, `not_exists_perm_firstEigenmatrix_eq_taylorLiteral_kneserSixTwo`).

## Notation Notes on `main.tex`

- At `main.tex:435`, the `(3, 1)` block of $D_1$ is written as `0^\top` rather than `0` (matching the column vector `0` in `(2, 1)` of $D_2$, of size $m \times 1$).
- In Section 3 (`main.tex:304` and `main.tex:322`), the same TeX label `eq:0713-4` appears on both the display of $C_3$ (Eq. (16)) and the $C_1^2 = C_2^2$ identity in Lemma 3 (Eq. (17)); both equations are formalized unambiguously in `ExtendedDoubleCover.lean`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2109_14810'
lake exe axioms --module 'Papers.arxiv_2109_14810'
```
