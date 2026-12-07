# Formalization of `arXiv:2103.02995v2` (Gray–Ruškuc)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robert D. Gray and Nik Ruškuc, *"ON GROUPS OF UNITS OF SPECIAL AND ONE-RELATOR INVERSE MONOIDS"*, covering Sections 1–8 (every theorem, proposition, lemma, corollary, definition, example, and Figure 1) of `main.tex` (`arXiv:2103.02995v2`).

## Formalization Notes

Formalizing R. D. Gray and N. Ruškuc, *"ON GROUPS OF UNITS OF SPECIAL AND ONE-RELATOR INVERSE MONOIDS"* (`arXiv:2103.02995v2`, `main.tex`), surfaced three statement discrepancies under the standing assumptions of the preprint. Each item below cites the exact compiled location in `arXiv:2103.02995v2`, gives a compiling Lean 4 counterexample satisfying all stated hypotheses, and records the corresponding repaired formalization.

---

### 1. Non-invertibility of `a` and `b` in Example 4.2

- **Source location**: `main.tex` L1685–1693 (Example 4.2, `arXiv:2103.02995v2`).
- **Note**: For the special monoid presentation
  $$\mathrm{Mon}\langle a, b, c, d \mid ab = 1, cabd = 1, cdd = 1 \rangle,$$
  after correctly deducing $c = 1$ and $d = 1$ (so $d$ is invertible), the text writes: *"From this it follows that all the letters here are invertible"*. However, substituting $c = d = 1$ simplifies the relations to $ab = 1$, leaving the bicyclic monoid $\mathrm{Mon}\langle a, b \mid ab = 1 \rangle$, where $a$ is only right-invertible and $b$ is only left-invertible; neither $a$ nor $b$ is a two-sided unit.
- **Counterexample and formalization (`Papers/arxiv_2103_02995/BenoisAlgorithm.lean`)**:
  `Papers.arxiv_2103_02995.adjan_fails_multiRelator_example` establishes `c = 1 ∧ d = 1`, `IsUnit d`, and simultaneously `¬ IsUnit a ∧ ¬ IsUnit b` in `SpecialMonoid SpecialMonoid.adjanCounterexampleRels` (with `SpecialMonoid.adjanCounterexample_not_isUnit_zero_and_one` in `PaperLib.GroupTheory.Semigroup.SpecialMonoid` mapping onto `Semigroup.BicyclicMonoid`). The intended contrast with Adjan's algorithm remains valid on `cdd` and `d`: `cdd ∈ adjanCode R` is invertible (`= 1`) while not minimally invertible, and `d` is invertible without Adjan's algorithm splitting `cdd`.

---

### 2. One-letter alphabet boundary case in Lemma 3.10

- **Source location**: `main.tex` L1170–1186 (Lemma 3.10, `arXiv:2103.02995v2`).
- **Note**: Lemma 3.10 assumes that $r(x_1, \ldots, x_n) \in F_X$ is cyclically reduced and contains every letter of $X = \{x_1, \ldots, x_n\}$, and that each $p_i \in F_A$ contains a private letter $a_i \in A_i \setminus \bigcup_{j \neq i} A_j$, concluding that every $a_i$ appears in any cyclic reduction of $r(p_1, \ldots, p_n)$. When $|X| = 1$ (so $n = 1$) and $p_1$ is not cyclically reduced, the private letter $a_1$ can cancel during cyclic reduction of $r(p_1)$. Specifically, for $X = \{x_1\}$, $r = x_1$, $A = \{a, b\}$, and $p_1 = b a b^{-1}$ with private letter $a_1 = b$, the word $r(p_1) = b a b^{-1}$ cyclically reduces to $a$, which does not contain $b$. (In the proof at L1192–1197, when $k = 1$, adjacent cyclically shifted factors $p_{i_1}^{\alpha_1}$ satisfy $i_1 = i_k$.)
- **Counterexample and amended statements**:
  - **Counterexample**: `Papers.arxiv_2103_02995.lettersappear_single_letter_counterexample` (`Papers/arxiv_2103_02995/MarkerSubstitutions.lean`).
  - **Repairs**: `mem_letterSet_conj_of_private_markers` holds unconditionally whenever $|X| \ge 2$ (`[Nontrivial β]`), and `mem_letterSet_conj_of_private_markers_cyclicallyReduce` holds for arbitrary alphabets `β` whenever each private marker $a_i$ occurs in the cyclic reduction of $p_i$.

---

### 3. Omitted-generator boundary case in Theorem 3.8 and Theorem 3.11 condition `(i)`

- **Source location**: `main.tex` L1130–1139 (Theorem 3.8) and L1322–1338 (Theorem 3.11, condition `(i)`, `arXiv:2103.02995v2`).
- **Note**: Theorem 3.8 and condition `(i)` of Theorem 3.11 omit the requirement that the pieces $p_i$ (or their private / type-`(i)` markers) survive cyclic reduction. When a one-relator word $r \in F_X$ does not mention all generators of $X$, a non-cyclically-reduced piece $p_i$ can lose its private marker upon cyclic reduction of $r(p_1, \ldots, p_n)$. Concretely, take $X = \{x_1, x_2\}$, $r = x_1$, $A = \{a, b, c\}$, $p_1 = a c a^{-1}$ (private marker $a$), and $p_2 = b c b^{-1}$ (private marker $b$). Then every private-marker and raw poset condition holds, yet in $\mathrm{Gp}\langle a, b, c \mid a c a^{-1} = 1\rangle$ the relator forces $c = 1$, so $p_2 = b c b^{-1} = 1$ while $x_2$ has infinite order in $\mathrm{Gp}\langle x_1, x_2 \mid x_1 = 1\rangle \cong \mathbb{Z}$.
- **Counterexample and amended statements**:
  - **Counterexample**: `Papers.arxiv_2103_02995.markers_counterexample_not_cyclicallyReduced` (`Papers/arxiv_2103_02995/PosetMarkers.lean`).
  - **Repairs (`OmittedMarkers.lean` and `PosetMarkers.lean`)**: Both theorems are proved unconditionally for relators whose cyclic reduction involves all generators of $X$ (`freeForSubstitutionFreeGroup_of_private_markers_of_all_mem`, `freeForSubstitutionFreeGroup_of_poset_markers_of_all_mem`) or at least two generators (`freeForSubstitutionFreeGroup_of_private_markers_of_nontrivial_support`, `freeForSubstitutionFreeGroup_of_poset_markers_of_nontrivial_support`), and for *all* one-relator presentations whenever each private or type-`(i)` marker appears in `cyclicallyReduce (p i)` (in particular whenever the pieces $p_i$ are cyclically reduced: `freeForOneRelator_of_private_markers_cyclicallyReduce`, `freeForOneRelator_of_poset_markers`, `freeForOneRelator_of_poset_markers_raw_cyclicallyReduce`; note that type-`(ii)` single-occurrence markers automatically persist under cyclic reduction by `mem_letterSet_cyclicallyReduce_of_count_eq_one`).

## Source & Attribution

- **Title**: *ON GROUPS OF UNITS OF SPECIAL AND ONE-RELATOR INVERSE MONOIDS*
- **Author(s)**: Robert D. Gray, Nik Ruškuc
- **Copyright**: Copyright © 2023 Robert D. Gray, Nik Ruškuc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02995 (`arXiv:2103.02995v2`); DOI: https://doi.org/10.1017/s1474748023000439; Journal of the Institute of Mathematics of Jussieu
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

All declarations in `Papers/arxiv_2103_02995/*.lean` reside strictly inside `namespace Papers.arxiv_2103_02995`.

- In Section 7.4 (Theorems 7.7–7.8), Baumslag's one-relator coherence conjecture is passed explicitly as the canonical `Prop` assumption `Group.OneRelatorCoherenceConjecture` (`PaperLib.GroupTheory.OneRelator.Coherence`).
- Two peer-reviewed literature results are imported as registered `PaperLib` `@[megatheorem]` declarations in `ApplicationsCoherence.lean`: `PaperLib.SpecialInverseMonoid.isEUnitary_of_isCyclicallyReduced` (Ivanov–Margolis–Meakin 2001) and `PaperLib.Group.isCoherent_of_isOneRelatorGroup_of_isOfFinOrder` (Louder–Wilton / Wise 2020); all other modules use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 8 poses seven open problems (`main.tex` L3182–3225); the affirmative power-relator facts stated in prose (`main.tex` L3192–3194) are formalized in `ApplicationsCoherence.lean`, while the open questions themselves remain open conjectures.
- Three statement discrepancies observed in `arXiv:2103.02995v2` are documented—together with compiling counterexamples and amended versions—in `## Formalization Notes`.

## Module Map

Library modules live under `Papers/arxiv_2103_02995/` (`namespace Papers.arxiv_2103_02995`).

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Basic.lean` | §1–§2, §3 opening | Minimal invertible piece factorisations (`PieceFactorisation`), Lemma 2.2, classical theorems (Theorems 1.1–1.3), and Section 3 motivating example |
| `Sandwiched.lean` | §3 (Fig. 1, Thm. 3.1) | Commutative diagram (Figure 1), `SandwichedGroup`, and Theorem 3.1 |
| `ChangePresentation.lean` | §3 (Thm. 3.2–Cor. 3.7) | Presentation change (Theorem 3.2), Remarks 3.3–3.5, sharpness counterexample, `FreeForSubstitution` (Definition 3.6), Corollary 3.7 |
| `MarkerSubstitutions.lean` | §3 (Lem. 3.9–3.10) | `letterSet`, `cyclicallyReduce`, two-relator embedding (Lemma 3.9), marker persistence (Lemma 3.10), single-letter counterexample |
| `PrivateMarkers.lean` | §3 (Thm. 3.8, full support) | Unconditional freeness of private-marker families and full-support Theorem 3.8 |
| `FreeSplitSubst.lean` | §3 (Thm. 3.8 helper) | Free-group splitting substitution injectivity (`freeSplit_lift_injective`) |
| `OmittedMarkers.lean` | §3 (Thm. 3.8, general) | Omitted-generator extension of Theorem 3.8 via free-product normal forms and Magnus's Freiheitssatz |
| `PosetMarkers.lean` | §3 (Thm. 3.11–Cor. 3.13) | Non-cyclically-reduced counterexample, `HasPosetMarkers`, Theorem 3.11, Remark 3.12, Corollary 3.13 |
| `FreeSubstitutions.lean` | §3 (`F1`–`F3`, Thm. 3.14–Cor. 3.15) | Conditions `(F1)`–`(F3)`, Theorem 3.14, Corollary 3.15 |
| `BenoisAlgorithm.lean` | §4 (Part 1) | Adjan overlap examples, Theorem 4.1, Example 4.2 counterexample, Benois piece decomposition (Lemmas 4.3–4.4) |
| `BenoisClosure.lean` | §4 (Part 2) | Partial free-reduction closure `benoisSclo`, Theorem 4.5, Lemmas 4.7–4.17, `IsIOverlapFree`, O'Hare monoid pieces (Example 4.21) |
| `Examples.lean` | §3 & §5 | Motivating unit presentation, §5.1 O'Hare unit group `U(O) ≃* F₂ ≇ H`, §5.2 `BS(2,3)` and Higman/Pride counterexample (Proposition 5.1) |
| `Construction.lean` | §6 (`M_{Q,W}`) | Setup `(M1)`–`(M5)`, Lemmas 6.1–6.2, Theorem 6.3 (`(i)`–`(vi)`) |
| `Applications.lean` | §7.1–§7.2 | Non-one-relator unit group (Theorem 7.1), Campbell positive one-relator example (Theorem 7.2: `U` f.p., `R(M)` not f.p.) and modified idempotent variant (Remark 7.3) |
| `ApplicationsCoherence.lean` | §7.2–§7.4, §8 | Commutator right-unit remark (Remark 7.4), positive presentation with non-f.p. units (Theorem 7.5, Grunewald Example 7.6), coherence equivalences (Theorems 7.7–7.9), power-relator theorems |

## Shared Reusable Modules

- **Group theory (`PaperLib`)**: `PaperLib.GroupTheory.OneRelator.{Defs, Magnus, MagnusHelpers, Coherence, Homology}`, `PaperLib.GroupTheory.Torsion.OneRelator.TorsionCoherence`, `PaperLib.GroupTheory.FreeGroup.SubgroupDevissage`, `PaperLib.GroupTheory.Pushout.Amalgamated`.
- **Semigroups and inverse monoids (`PaperLib`)**: `PaperLib.GroupTheory.Semigroup.{AdjanComputable, AdjanMakanin, AdjanMinimalPieces, Benois, Bicyclic, FinitelyPresented, GrayEUnitary, ImmEUnitary, InversePresentation, MakaninUnitPresentation, SpecialInverseUnits, SpecialMonoid}`.
- **Upstream (`TauCeti`)**: `TauCeti.GroupTheory.{PresentedGroup, FreeGroup.Conjugacy.Basic, FreeGroup.CyclicallyReduced, FreeGroup.Nielsen}`.
