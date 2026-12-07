# Closure Operators, Topologies, and Poset Topoi (`arXiv:2107.11301v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record compiled mathematical statement discrepancies found in Eduardo Ochs, *Each closure operator induces a topology and vice-versa ("version for children")* (`arXiv:2107.11301v1`, `2020clops-and-tops.tex`), together with Lean 4 counterexamples and amended statements.

### 1. Theorem 2.3.1 (Section 2.3, ll. 1618–1621): Typographical Domain/Codomain Mix-Up

- **Compiled source statement (`2020clops-and-tops.tex`, ll. 1617–1621)**:
  > Let $\mathcal{E}$ be a topos with inclusions, with a closure operator $\overline{(\cdot)}$. If $C \subseteq D \subseteq E$ in it, then the closure of $m : C \hookrightarrow D$ can be calculated from the closures of $c : C \hookrightarrow D$ and $d : D \hookrightarrow E$ --- and we have $\overline{m} = d^{-1}(\overline{c})$ and $\mathrm{dom}(m) = \overline{C} \cap D$.

- **Note**:
  Two typographical substitutions appear in the theorem text:
  1. $c$ is written as $c : C \hookrightarrow D$ instead of $c : C \hookrightarrow E$ (contrast line 1626 in the proof, the commutative diagram on lines 1638–1666, and Theorem 2.3.2 on lines 1695–1696, all of which take $c : C \hookrightarrow E$).
  2. The second displayed equation writes $\mathrm{dom}(m) = \overline{C} \cap D$ instead of $\mathrm{dom}(\overline{m}) = \overline{C} \cap D$ (contrast line 1640 $C^D = \overline{C} \cap D$ and Theorem 2.3.2 on lines 1690–1691, where $\overline{m} : C^D \to D$ has domain $\overline{C} \cap D$).

- **Counterexample in Lean**:
  `Papers.arxiv_2107_11301.InclusionClosureOperator.exists_counterexample_thm_2_3_1_literal` (`Papers/arxiv_2107_11301/ClosureTopologies.lean`, lines 372–410) constructs an explicit witness in `SubsetSet.{0}` (the inclusion-equipped topos of sets satisfying all standing axioms `Inc1`–`Inc7` via `SubsetSet.inclusionStructure`) with ambient object $X = \mathrm{Bool}$, strictly nested subsets $C = \bot < D < \top$, and the top closure operator $c = \top$, proving `C.obj ≠ (c.cl X C ⊓ D).obj` while the corrected identity `(c.cl D.obj ⟨C.obj, hCD.le⟩).obj = (c.cl X C ⊓ D).obj` holds.

- **Amended Lean theorems (`Papers/arxiv_2107_11301/ClosureTopologies.lean`)**:
  - `Papers.arxiv_2107_11301.InclusionClosureOperator.cl_subset_eq_pullbackSubset`: proves $\overline{m} = d^{-1}(\overline{c})$ for $C \le D \le X$ with $c : C \hookrightarrow X$ and $d : D \hookrightarrow X$.
  - `Papers.arxiv_2107_11301.InclusionClosureOperator.cl_subset_obj_eq_interObj`: proves $\mathrm{dom}(\overline{m}) = \overline{C} \cap D$ as a strict object equality in the ambient category.

## Source & Attribution

- **Title**: *Each closure operator induces a topology and vice-versa ("version for children")*
- **Author(s)**: Eduardo Ochs
- **Copyright**: Copyright © 2021 Eduardo Ochs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11301v1 (`arXiv:2107.11301v1`); arXiv math.CT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, constructions, lemmas, theorems, conjectures, `TODO` claims, and concrete two-column graph examples from Sections 1–4.12 of Eduardo Ochs, *Each closure operator induces a topology and vice-versa ("version for children")* (`arXiv:2107.11301v1`, `2020clops-and-tops.tex`, stopping before Section 4.13 which consists solely of a three-line prose `TODO` placeholder with no mathematical definitions or statements).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using Mathlib and `PaperLib` canonical carriers (`CategoryTheory.Subobject.Classifier`, `CategoryTheory.Subobject.UniversalSubobjectClosure`, `CategoryTheory.Subobject.LawvereTierneyModality`, `Nucleus`, `LowerSet`, `Order.PFilter`, `Topology.WithLowerSet`, `GrothendieckTopology`). In addition to all proved statements of Sections 1–4.12, the formalization proves the four results left unproved in the source preprint:

- **Conjecture 4.11.1** (`(nuc ↦ j) = (nuc ↦ J);(J ↦ j)`): `Papers.arxiv_2107_11301.Pentagon.conjecture_4_11_1` (proved for all preorders).
- **Conjecture 4.11.2** (`(clop ↦ nuc) = (clop ↦ j);(j ↦ J);(J ↦ nuc)`): `Papers.arxiv_2107_11301.Pentagon.conjecture_4_11_2` (proved for all preorders).
- **Section 4.10 step `(e) → (f)`** (`TODO`, l. 4138): `Papers.arxiv_2107_11301.InclusionClosureOperator.toModality_app_eq_toNucleus_inf`.
- **Section 4.12 topmost-class characterization** (`TODO`, ll. 4588–4593): `Papers.arxiv_2107_11301.mem_grothendieckOfModality_iff_equivModalityAt_top` and `Papers.arxiv_2107_11301.mem_grothendieck_iff_equivModalityAt_top`, establishing $J(u) = [\top]_{\sim_{j(u)}}$ for all preorders.

See `## Formalization Notes` for the single typographical statement discrepancy in Theorem 2.3.1 (together with its compiling counterexample and amended version). Note also that line 3863 of `2020clops-and-tops.tex` prints `MD4` as an obvious typographical slip for `MD3` (defined on lines 3872–3875 and proved in Theorem 4.9.1).

## Module Overview

| Source Section | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| §1, §1.1 | `Inclusions.lean` | Subobject equivalence/containment, `Fin 4` example, pullback comprehension $\sigma$, `InclusionStructure` (`Inc1`–`Inc7`), `ToposWithInclusions`, `SubsetObj`, `InclusionOver`, `SubsetObj.orderIsoSubobject`, `InclusionOver.equivalenceMonoOver` |
| §1.2, §1.3 | `PresheafInclusions.lean` | `SubsetPresheaf.{w} C ≌ (C ⥤ Type w)`, literal inclusions (`IncSC`), terminal truth object $1_\top$, `SubsetSet`, internal $\wedge$ and $\to$ via equalizers, `Type` and `Bool` truth tables |
| §2–§2.4 | `ClosureTopologies.lean` | `InclusionClosureOperator` (`C1`–`C5`), `orderIsoUniversalClosure`, Theorem 2.2.1 (`ModalityOps.toInclusionClosure`), restriction Theorems 2.3.1 & 2.3.2 (`cl_subset_eq_pullbackSubset`, `cl_subset_obj_eq_interObj`), counterexample to the literal Theorem 2.3.1 slip, dense/closed Theorems 2.4.1 & 2.4.2 |
| §3 (infra) | `MonoClosure.lean` | `MonoEquiv`, `MonoLe`, `ArrowIso`, intersection pullbacks (`interPullbackObj`), `MonoClosureOperator` (`MC1`–`MC5`), restriction steps, `IsDenseMono` / `IsClosedMono`, dense–closed factorization |
| §3 | `GeneralTopos.lean` | Product-truth projections (`truthProdId`, `idProdTruth`), `MonoClosureOperator.ofLawvereTierney` / `toLawvereTierney` bijection, `MonoOver`-level lifting, Sierpiński $\neg\neg$ separation |
| §2.5, §2.6 | `TopologyBijection.lean` | Truth-closure $J := \overline{1_\top}$, Theorem 2.5.1 ($\chi_{\overline{S}} = j \circ \chi_S$), Theorem 2.5.2 (`LT1`–`LT3`), `InclusionClosureOperator.orderIsoModality`, `SubsetSet` separation |
| §4 intro, §4.1, §4.2 | `PosetTopos.lean` | Poset–sieve–downset dictionary, `posetTerminal`, Heyting algebra `LowerSet D` isomorphism (`subfunctorPosetTerminalOrderIsoLowerSet`), element poset `PosetElements`, $\mathsf{Po}/\mathsf{Ob}$ order isomorphism |
| §4.3–§4.5 | `PosetClassifier.lean` | `posetClassifier` $\Omega(u) = \mathsf{Set.Iic}({\downarrow}u)$, truth subfunctor $1_\top$, `cstLowerSet`/`cstIso`, `posetChi`, `posetSubobjectClassifier`, `posetSubsetPresheafClassifier`, `posetSubsetPresheafInclusionStructure` |
| §4.6–§4.8 | `PosetGrothendieck.lean` | Canonical topology $J_{\mathrm{can}}$ on `TopologicalSpace.Opens X`, `PosetGrothendieckSubfunctor`, `orderIsoGrothendieckTopology`, Theorem 4.8.1 (`juPFilter`, principality on finite posets), `LittleN` computations |
| §4.9, §4.10 | `PosetNuclei.lean` | Induced nucleus `toNucleus` (`M1`–`M3`), down-set modality `downModality` (`MD1`–`MD3`), Lemma 4.10.1 ($R^S = R^* \cap S$), Theorem 4.10.2(a)–(j) ($j_u(R) = R^* \cap {\downarrow}u$) |
| §4.11 | `BijectionPentagon.lean` | All five bijection pairs across $\mathsf{Pts}(\mathbf{D})$, $\mathsf{Nucs}(\mathbf{D})$, $\mathsf{GrTops}(\mathbf{D})$, $\mathsf{LTTops}(\mathbf{D})$, $\mathsf{Clops}(\mathbf{D})$, well-foundedness sharpness on `OrderDual ℕ`, Conjectures 4.11.1 & 4.11.2, `pentagon_commutes`, `LittleN` pentagon |
| §4.12 | `ValidFourTuples.lean` | Lower-set interior `lowerInterior`, question-mark relations `equivQ`/`equivNuc`, topmost class theorem ($J(u) = [\top]_{\sim_{j(u)}}$), `IsValidFourTuple`, `twoColumnPreorder`, `TspecPAQ`, `ArtDecoN` |

## Verification

- Module root: `Papers.arxiv_2107_11301` (`roots = []`, `globs = ["Papers.arxiv_2107_11301.+"]`, modules under `Papers/arxiv_2107_11301/`).
- Namespace: every declaration across all files in `Papers/arxiv_2107_11301/` is enclosed inside `namespace Papers.arxiv_2107_11301`.
- Axioms: only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
