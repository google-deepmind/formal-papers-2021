# Fine-grained Meta-Theorems for Vertex Integrity (`arXiv:2109.10333`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Michael Lampis and Valia Mitsou, *Fine-grained Meta-Theorems for Vertex Integrity* (`arXiv:2109.10333`, *Logical Methods in Computer Science* 20(4:18), 2024).

All paper-specific definitions, reductions, algorithms, and theorems are formalized under `namespace Papers.arxiv_2109_10333` and re-exported by [`Papers/arxiv_2109_10333.lean`](Papers/arxiv_2109_10333/), built on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. Textbook-general vertex-integrity definitions and characterizations live in [`PaperLib/Combinatorics/SimpleGraph/VertexIntegrity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/VertexIntegrity.lean) (`namespace PaperLib`).

## Source & Attribution

- **Title**: *Fine-grained Meta-Theorems for Vertex Integrity*
- **Author(s)**: Michael Lampis, Valia Mitsou
- **Copyright**: Michael Lampis and Valia Mitsou
- **Source**: https://arxiv.org/abs/2109.10333 (`arXiv:2109.10333v2`); DOI: https://doi.org/10.46298/lmcs-20(4:18)2024; Logical Methods in Computer Science, Volume 20, Issue 4 (December 3, 2024) lmcs:9398
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Cslib.Complexity.ETH` (Exponential Time Hypothesis, `CslibFrontier.Computability.Complexity.FineGrained`), passed explicitly as a `Prop` hypothesis to `Papers.arxiv_2109_10333.thm_hard1`, `Papers.arxiv_2109_10333.thm_hard2`, and `Papers.arxiv_2109_10333.ETH.not_decidableInTimeO_Clique_noq`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`PaperLib/.../VertexIntegrity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/VertexIntegrity.lean) | Textbook-general `IsVertexIntegritySeparator`, `HasVertexIntegrityLe`, monotonicity, isomorphism invariance, and `HasVertexIntegrityLe.card_component_le` |
| [`Defs.lean`](Papers/arxiv_2109_10333/Defs.lean) | MSO/FO syntax (`MSOFormula`), labeled-colored graph triplets (`Triplet`), semantics (`Models`, `ModelsGraph`), component types (`SameType`), `IsFO`, `IsPrenex`, `foCount`, `msoCount`, Lemma 9 (`iso_models_iff`), Observation 7 (`sameType_unlabeled_of_disjoint`), and `ofMathlibFO` bridge to `Mathlib.ModelTheory.FirstOrder` |
| [`Pumping.lean`](Papers/arxiv_2109_10333/Pumping.lean) | Section 3 pumping lemmas: Lemma 12 (`fo_many_components_aux`, `fo_many_components`, `fo_many_components_zero_counterexample`), Lemma 14 (`mso_many_components_aux`, `mso_many_components`, `mso_many_components_q1_zero_counterexample`), and component-type bound `card_componentSig_le` |
| [`Prenex.lean`](Papers/arxiv_2109_10333/Prenex.lean) | Concrete prenex FO/MSO binary encoding (`PrenexQuant`, `QFreeToken`, `PrenexMSO`, `encPrenexMSO`), RPN evaluator (`evalTokens`), and flat base-radix carry-accumulator evaluator (`evalPrenex`) |
| [`PrenexTime.lean`](Papers/arxiv_2109_10333/PrenexTime.lean) | Multi-tape Turing-machine complexity upper bound `PrenexMSO.computableInO_evalPrenex` for brute-force prenex FO/MSO evaluation |
| [`PrenexConvert.lean`](Papers/arxiv_2109_10333/PrenexConvert.lean) | General prenex-normal-form conversion (`toPrenexFresh`, `models_toPrenexFresh_iff`) and quantifier-renaming lemmas (`renamePrenexFO`) |
| [`Algorithms.lean`](Papers/arxiv_2109_10333/Algorithms.lean) | Section 3 concrete model-checking problems (`FOModelChecking`, `MSOModelChecking`), vertex-integrity separator budget (`sepBudget`), and kernelizations `foKernel` / `msoKernel` (Lemmas 13 and 15) with correctness (`foKernel_models_iff`, `msoKernel_models_iff`) and size bounds |
| [`AlgorithmTime.lean`](Papers/arxiv_2109_10333/AlgorithmTime.lean) | Multi-tape Turing-machine upper bounds for Section 3: `computableInPolyTime_foKernel`, `computableInPolyTime_msoKernel`, **Theorem 10** (`thmFOalg`), and **Theorem 11** (`thmMSOalg`) |
| [`ReductionGraph.lean`](Papers/arxiv_2109_10333/ReductionGraph.lean) | Section 4 compressed graph construction `H(G)` (`redParam`, `RedVert`, `redGraph`), Lemma 16 Properties 1–2 (`redGraph_vertexIntegrity_le`, `card_redVert`, `redGraph_distinguish_W`), `NoSepDegOne`, `noSepDegOne_of_pow_two`, and automorphism witness `exists_automorphism_swapping_S_and_leaf` |
| [`ReductionFormulas.lean`](Papers/arxiv_2109_10333/ReductionFormulas.lean) | Section 4 FO formulas (`phiAtLeastLeaves`, `phiHasDegOne`, `phiS`, `phiW`, `phiY1`, `phiY2`, `phiWY`, `phiAdj`) and exact semantic characterizations (Lemma 16 Properties 3–5: `models_phiS_iff`, `models_phiW_iff`, `models_phiY1_iff`, `models_phiY2_iff`, `models_phiWY_iff`, `models_phiAdj_iff`) plus `literal_phiS_contains_leaves` |
| [`Section4Formulas.lean`](Papers/arxiv_2109_10333/Section4Formulas.lean) | `phiClique` (`φ_C(q)`), `phiThreeCol` (`φ_{Col}`), first-orderness, substitution helpers, and base-independence congruence lemmas (`models_phiW_congr`, `models_phiAdj_congr`) |
| [`ReductionEncode.lean`](Papers/arxiv_2109_10333/ReductionEncode.lean) | Power-of-two padding (`padPowTwo`), concrete `Cslib.Complexity.Graph` encoding `redGraphOfGraph`, isomorphism `redGraphOfGraphIso`, and separator budget bound `redGraphOfGraph_sepBudget_le` |
| [`ReductionEncodeTime.lean`](Papers/arxiv_2109_10333/ReductionEncodeTime.lean) | Multi-tape Turing-machine polynomial-time certificate `computableInPolyTime_redGraphOfGraph` |
| [`CliqueReduction.lean`](Papers/arxiv_2109_10333/CliqueReduction.lean) | Block-coloring reduction `threeColoringToClique` from `ThreeColoring` to `Clique`, correctness (`threeColoringToClique_mem_iff`), size bounds, and polynomial-time helper predicates |
| [`CliqueLowerBound.lean`](Papers/arxiv_2109_10333/CliqueLowerBound.lean) | Self-contained ETH lower bound for $k$-Clique (Cygan et al. Theorem 14.21): `decidableInSubexpTime_ThreeColoring_of_clique_noq` and `ETH.not_decidableInTimeO_Clique_noq` |
| [`PrenexClique.lean`](Papers/arxiv_2109_10333/PrenexClique.lean) | Concrete prenex encodings `phiCliquePrenex` and `phiThreeColPrenex`, quantifier counts, and exact semantic equivalences `models_phiThreeColPrenex_iff` and `models_phiCliquePrenex_of_two_le` |
| [`LowerBoundsTime.lean`](Papers/arxiv_2109_10333/LowerBoundsTime.lean) | Concrete reduction `cliqueToFOMC`, base instances `trivialYesFOMC` / `trivialNoFOMC`, and polynomial-time certificates `computableInPolyTime_phiCliquePrenex` and `computableInPolyTime_cliqueToFOMC` |
| [`LowerBounds.lean`](Papers/arxiv_2109_10333/LowerBounds.lean) | Section 4 semantic equivalences (`models_phiThreeCol_iff`, `models_phiClique_iff`), reduction correctness (`redGraphOfGraph_models_phiThreeCol_iff`, `cliqueToFOMC_mem_iff`), **Theorem 17** (`thm_hard1_transfer_clique`, `thm_hard1`), **Theorem 18** (`thm_hard2_transfer_threeColoring`, `thm_hard2`), and non-vacuity witnesses (`witness_phiThreeCol_triangle`, `witness_phiClique_triangle`) |

## Result Coverage (1:1 with Compiled `vimeta.tex`)

| Source Item (`vimeta.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Section 2: Vertex integrity `ι(G)` (`vimeta.tex:265-269`) | `PaperLib.SimpleGraph.IsVertexIntegritySeparator`, `PaperLib.SimpleGraph.HasVertexIntegrityLe` | Proved |
| Section 2: MSO/FO syntax, triplets, types (`vimeta.tex:310-360`) | `MSOFormula`, `Triplet`, `Models`, `ModelsGraph`, `SameType`, `ofMathlibFO` (`Defs.lean`) | Proved |
| Observation 7 (`vimeta.tex:352-354`) | `sameType_unlabeled_of_disjoint` (`Defs.lean`) | Proved |
| Lemma 9 (`vimeta.tex:424-427`) | `iso_models_iff` (`Defs.lean`) | Proved |
| Theorem 10 (`vimeta.tex:473-476`) | `thmFOalg` (`AlgorithmTime.lean`; see Formalization Notes) | Proved |
| Theorem 11 (`vimeta.tex:478-482`) | `thmMSOalg` (`AlgorithmTime.lean`; see Formalization Notes) | Proved |
| Lemma 12 (`vimeta.tex:492-497`) | `fo_many_components_aux`, `fo_many_components` (`Pumping.lean`; see Formalization Notes) | Repaired (`q = 0`) |
| Lemma 13 (`vimeta.tex:534-539`) | `foKernel_models_iff`, `foKernel_size_le`, `computableInPolyTime_foKernel` (`Algorithms.lean`, `AlgorithmTime.lean`) | Proved |
| Lemma 14 (`vimeta.tex:573-579`) | `mso_many_components_aux`, `mso_many_components` (`Pumping.lean`; see Formalization Notes) | Repaired (`q₁ = 0`) |
| Lemma 15 (`vimeta.tex:635-640`) | `msoKernel_models_iff`, `msoKernel_size_le`, `computableInPolyTime_msoKernel` (`Algorithms.lean`, `AlgorithmTime.lean`) | Proved |
| Lemma 16 (`vimeta.tex:747-780`) Properties 1–2 | `redGraph_vertexIntegrity_le`, `card_redVert`, `redGraph_distinguish_W` (`ReductionGraph.lean`), `redGraphOfGraph_sepBudget_le` (`ReductionEncode.lean`) | Proved |
| Lemma 16 (`vimeta.tex:747-780`) Property 3 (`φ_S`, `φ_W`, `φ_{Y1}`, `φ_{Y2}`) | `models_phiS_iff`, `models_phiW_iff`, `models_phiY1_iff`, `models_phiY2_iff` (`ReductionFormulas.lean`; see Formalization Notes) | Repaired (`φ_S`) |
| Lemma 16 (`vimeta.tex:747-780`) Properties 4–5 (`φ_{WY}`, `φ_{adj}`) | `models_phiWY_iff`, `models_phiAdj_iff` (`ReductionFormulas.lean`; see Formalization Notes) | Proved |
| Theorem 17 (`vimeta.tex:847-850`) | `models_phiClique_iff`, `cliqueToFOMC_mem_iff`, `thm_hard1_transfer_clique`, `thm_hard1` (`LowerBounds.lean`) | Proved |
| Theorem 18 (`vimeta.tex:904-907`) | `models_phiThreeCol_iff`, `redGraphOfGraph_models_phiThreeCol_iff`, `thm_hard2_transfer_threeColoring`, `thm_hard2` (`LowerBounds.lean`) | Proved |

## Formalization Notes

During formalization of `arXiv:2109.10333` (`vimeta.tex`), the following boundary cases, formula clarifications, and concrete complexity-model details were resolved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Boundary cases `q = 0` in Lemma 12 (`vimeta.tex:492-497`) and `q₁ = 0` in Lemma 14 (`vimeta.tex:573-579`)**: Both pumping lemmas delete a set `C₁` from a family of `q + 1` (resp. `2^{k q₂} q₁ + 1`) disjoint same-type sets, relying on Observation 7 (`vimeta.tex:352-354`) to ensure `C₁` is unlabeled. When `q = 0` (resp. `q₁ = 0`), the family has size `1`, so `C₁` need not be unlabeled and deleting it can falsify a quantifier-free atomic formula. The formalization commits compiling counterexamples `fo_many_components_zero_counterexample` and `mso_many_components_q1_zero_counterexample` (`Pumping.lean`), proves both lemmas in full generality with the explicit `IsUnlabeled` hypothesis (`fo_many_components_aux`, `mso_many_components_aux`), and proves the hypothesis-free versions for all `q ≥ 1` / `q₁ ≥ 1` (`fo_many_components`, `mso_many_components`), which cover all non-trivial applications in `foKernel` and `msoKernel`.
2. **Literal formula `φ_S` and minor formula typos in Lemma 16 (`vimeta.tex:762-767`, `vimeta.tex:808`, `vimeta.tex:817`, `vimeta.tex:832`)**: The literal formula `φ_S(x_1) := ¬φ_1(x_1)` written on `vimeta.tex:808` checks only that `x_1` has no attached leaves, which is also satisfied by every leaf vertex of `H(G)` itself (`literal_phiS_contains_leaves` in `ReductionFormulas.lean`). Moreover, on `G = \overline{K_3}` (`n = 3, m = 0, k = 2`), the separator vertex `s_4` (`sep 3`) in `S` has degree `1` in `H(G)` (unique neighbor `wVert 2 0`) and admits a graph automorphism swapping `s_4` (`sep 3`) with the leaf `wLeaf 2 0` (`exists_automorphism_swapping_S_and_leaf` in `ReductionGraph.lean`), so no FO formula can distinguish `S` from leaves without ruling out degree-`1` separator vertices. The formalization repairs `φ_S` by conjoining `¬phiHasDegOne` under the sharp condition `NoSepDegOne` (`models_phiS_iff` in `ReductionFormulas.lean`), proves `NoSepDegOne` holds unconditionally whenever `n = 2^r` with `r ≥ 2` (`noSepDegOne_of_pow_two`), and applies polynomial-time power-of-two vertex padding (`padPowTwo` in `ReductionEncode.lean`) so all downstream reductions (`thm_hard1`, `thm_hard2`) hold unconditionally for every input graph `G`. In addition, two minor typographical slips in the proof of Lemma 16 are corrected in `ReductionFormulas.lean`: in `φ_{WYα}(x_1, x_2)` (`vimeta.tex:817`), the inner `φ_{Y1}(x_4)` is corrected to `φ_{Yα}(x_4)` so the `α = 2` branch targets `Y_j^2`, and in `φ_{adj}(x_1, x_2)` (`vimeta.tex:832`), the scope of `∃ x_3 ∃ x_4` is extended across the full conjunction (including `φ_{WY}(x_1, x_3) ∧ φ_{WY}(x_2, x_4) ∧ ∃ x_5 (¬φ_S(x_5) ∧ x_3 ∼ x_5 ∧ x_4 ∼ x_5)`), matching the prose explanation immediately following the display.
3. **Concrete multi-tape Turing-machine complexity terms in Theorems 10–11 (`vimeta.tex:473-482`)**: In `thmFOalg` and `thmMSOalg` (`AlgorithmTime.lean`), the concrete multi-tape TM running-time bounds make explicit a polynomial factor `(|φ| + 1)^D` in the formula size `|φ|` alongside the `(|(G, S, φ)| + 1)^E` polynomial term (with separator `S` given in the input as noted in Section 2, `vimeta.tex:286-288`). In `thmMSOalg`, the outer exponent is written `max q₁ 1` rather than `q₁` so that the bound `O((2^(2^(C*(k^2 + k*q₂ + 1))) * (q₁ + 1))^(max q₁ 1) * (|φ| + 1)^D + (|(G, S, φ)| + 1)^E)` remains valid in the boundary case `q₁ = 0, q₂ ≥ 1` (where raising to `q₁ = 0` would collapse the double-exponential set-quantifier factor to `1`).
