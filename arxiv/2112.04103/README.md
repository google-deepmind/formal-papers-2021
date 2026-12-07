# Nonlinear Mixed Jordan Triple $*$-Derivations on $*$-Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Dongfang Zhang and Changjing Li, *"Nonlinear mixed Jordan triple $*$-derivations on $*$-algebras"* (`arXiv:2112.04103v1`, 2021-12-07).

## Source & Attribution

- **Title:** Nonlinear mixed Jordan triple $*$-derivations on $*$-algebras
- **Authors:** Dongfang Zhang, Changjing Li (School of Mathematics and Statistics, Shandong Normal University)
- **Copyright:** Copyright © 2021 Dongfang Zhang and Changjing Li (retained under the source license; no separate copyright line is embedded in `main.tex`).
- **Source:** [https://arxiv.org/abs/2112.04103](https://arxiv.org/abs/2112.04103) (`arXiv:2112.04103`, `math.OA`, 2021-12-07; version metadata not separately tagged in the staged source bundle).
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2112_04103.lean` and `Papers/arxiv_2112_04103/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating and formalizing its definitions, theorems, corollaries, and proofs into Lean 4.
- **Non-Endorsement Notice:** No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, the main characterization theorem (Theorem 2.1), and all four corollaries (Corollaries 3.1–3.4) from `main.tex` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Cited external structural inputs—including Šemrl's theorem on additive derivations of standard operator algebras and the existence of annihilation-faithful projections in von Neumann algebras without type $\mathrm{I}_1$ central summands—are proved in full rather than assumed.

## Module Mapping

| Source section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 1 | `Papers/arxiv_2112_04103/Defs.lean` | `StarAlgebra.skewLieProd`, `StarAlgebra.jordanStarProd`, derivation predicates, sufficiency of additive $*$-derivations, inner $*$-derivation constructors, Peirce helpers, $M_2(\mathbb{C})$ witnesses |
| Section 2 & Corollary 3.1 | `Papers/arxiv_2112_04103/MainTheorem.lean` | `StarAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_isAdditiveStarDerivation`, `StarAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_of_isPrimeRing`, $M_2(\mathbb{C})$ specialization |
| Section 3 (vNa prerequisites) | `Papers/arxiv_2112_04103/VonNeumannStructure.lean` | `VonNeumannAlgebra.HasNoTypeIOneCentralSummand`, `VonNeumannAlgebra.exists_proj_fulfilling_annihilation_of_hasNoTypeIOneCentralSummand`, `VonNeumannAlgebra.isPrimeRing_of_isFactor`, `VonNeumannAlgebra.exists_nontrivial_starProjection_of_isFactor` |
| Section 3 (Šemrl prerequisite) | `Papers/arxiv_2112_04103/OperatorDerivation.lean` | `ContinuousLinearMap.IsStandardOperatorAlgebra`, `ContinuousLinearMap.isPrimeRing_of_isStandardOperatorAlgebra`, `ContinuousLinearMap.exists_inner_of_isAdditiveDerivation_of_isStandardOperatorAlgebra`, `ContinuousLinearMap.exists_skewAdjoint_inner_of_isAdditiveStarDerivation_of_isStandardOperatorAlgebra`, $\ell^2(\mathbb{N}, \mathbb{C})$ witnesses |
| Section 3 (Corollaries 3.1–3.4) | `Papers/arxiv_2112_04103/Corollaries.lean` | `StarAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_of_prime`, `VonNeumannAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_of_hasNoTypeIOneCentralSummand`, `VonNeumannAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_of_isFactor`, `ContinuousLinearMap.isNonlinearMixedJordanTripleStarDerivation_iff_isLinearStarDerivation`, `ContinuousLinearMap.exists_skewAdjoint_inner_of_isNonlinearMixedJordanTripleStarDerivation`, `ContinuousLinearMap.isNonlinearMixedJordanTripleStarDerivation_tfae`, joint non-vacuity witnesses |
| Umbrella | `Papers/arxiv_2112_04103.lean` | Re-exports all modules of the formalization |
