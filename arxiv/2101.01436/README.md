# Isoperiodic Dynamics in Rank 1 Affine Invariant Orbifolds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All definitions, Propositions 1–4, and Theorem A from the source paper are formalized faithfully without discrepancies or mathematical divergences.

## Source & Attribution

- **Title**: *Isoperiodic Dynamics in Rank 1 Affine Invariant Orbifolds*
- **Author(s)**: Florent Ygouf
- **Copyright**: Copyright © 2021 Florent Ygouf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01436v1 (`arXiv:2101.01436v1`); DOI: https://doi.org/10.1093/imrn/rnab153; *International Mathematics Research Notices*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Florent Ygouf's paper proving the closed/dense-and-ergodic dichotomy for the $\mathcal{M}$-isoperiodic (Rel / kernel) foliation on the unit-area locus $\mathcal{M}_1$ of any rank-$1$ affine invariant orbifold (Theorem A).

- **Reusable mathematical prerequisites in `PaperLib`**:
  - `PaperLib.MeasureTheory.Group.MeasurableOrbit`: Varadarajan–Miller closed stabilizer theorem, standard Borel coset spaces $G / H$, Lusin–Souslin orbit embedding, Borel measurability of orbits, and homogeneous lifting for essentially transitive invariant measures (proved under standard Lean axioms).
  - `PaperLib.Probability.Kernel.EquivariantCondExp`: standard Borel structure on `ProbabilityMeasure Ω`, universal standard-Borel factorization through `condExpProba`, and Mackey–Zimmer averaged equivariant conditional probabilities (proved under standard Lean axioms).
  - `PaperLib.Dynamics.HomogeneousTeichmullerRigidity.FiniteCovolumeSubgroup`: classification of closed finite-covolume subgroups $H \le \mathrm{SL}(2, \mathbb{R})$ (discrete finite-covolume lattice or $\mathrm{SL}(2, \mathbb{R})$) via $\mathrm{Ad}(\mathrm{SL}(2, \mathbb{R}))$ irreducibility and Furstenberg's projective measure lemma (proved under standard Lean axioms).

## Axioms

Every definition, Propositions 1–4, the leaf-space quotient homeomorphism, the main dichotomy `Papers.arxiv_2101_01436.rankOne_isoperiodic_dichotomy`, the multi-branch period-chart orbifold and affine-measure specializations (`rankOne_isoperiodic_dichotomy_of_isRankOnePeriodSubmanifold`, `rankOne_isoperiodic_dichotomy_of_isAffineInvariantMeasure`), all supporting library modules in `PaperLib`, and all concrete non-vacuity and branch witnesses are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Only the optional orbit-closure specialization `Papers.arxiv_2101_01436.rankOne_isoperiodic_dichotomy_of_orbitClosure` additionally invokes `Dynamics.eskinMirzakhaniMohammadi_orbitClosure` (`PaperLib/Dynamics/HomogeneousTeichmullerRigidity/EskinMirzakhaniMohammadi.lean`, backed by the `PaperLib` megatheorem `PaperLib.Dynamics.eskinMirzakhaniMohammadi_uniformParabolicEquidistribution`) to supply the affine invariant measure supported on an $\mathrm{SL}_2(\mathbb{R})$-orbit closure.

## Paper Module Map

All declarations in `Papers/arxiv_2101_01436/` live inside `namespace Papers.arxiv_2101_01436`.

| Module | Summary |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2101_01436/Defs.lean) | Absolute period projections, standard symplectic form, Definition 1 (`mIsoperiodicLeaf`, `mIsoperiodicSetoid`, `mIsoperiodicLeaf_smul`), `IsTransitiveFoliation`, `IsRankOneIsoperiodicOrbifold`, multi-branch `IsRankOnePeriodSubmanifold`, `LeafSpace`, `leafStabilizer`, `leafSaturation`, `leafSaturatedMeasurableSpace` ($\mathcal{A}_{\mathrm{sat}}$), and `IsFoliationErgodic`. |
| [`RankOneIsoperiodic.lean`](Papers/arxiv_2101_01436/RankOneIsoperiodic.lean) | Proposition 1, leaf-space quotient homeomorphism (`leafSpaceHomeomorph`), Hausdorff closed-leaf criterion, multi-branch period-chart local transversality, and direct bridge from `Dynamics.IsAffineInvariantSubmanifold`. |
| [`LeafSpaceMeasure.lean`](Papers/arxiv_2101_01436/LeafSpaceMeasure.lean) | Saturation and $\mathcal{A}_{\mathrm{sat}}$ properties, conditional probability map $\pi$ (`leafCondExpProba`), Proposition 2, pushforward invariance, Proposition 3, orbit measurability, and Proposition 4. |
| [`MainTheorem.lean`](Papers/arxiv_2101_01436/MainTheorem.lean) | Proof of Theorem A: `rankOne_isoperiodic_dichotomy`, `rankOne_isoperiodic_dichotomy_of_isRankOnePeriodSubmanifold`, `rankOne_isoperiodic_dichotomy_of_isAffineInvariantMeasure`, and `rankOne_isoperiodic_dichotomy_of_orbitClosure`. |
| [`RelativePeriodModel.lean`](Papers/arxiv_2101_01436/RelativePeriodModel.lean) | Concrete $3$-complex-dimensional relative-period cone `TorusRelPeriodCone` ($g = 1, d = 3$) with $2$-dimensional relative-period leaves satisfying `IsRankOnePeriodSubmanifold`, leaf separation witnesses, and negative orbifold witness. |
| [`Witnesses.lean`](Papers/arxiv_2101_01436/Witnesses.lean) | Concrete non-vacuity and branch separation witnesses for both branches of Theorem A, including the genus-$1$ torus stratum `Dynamics.TorusStratum` ($\mathcal{H}(0)$) with its singleton isoperiodic foliation and Masur–Veech measure. |

## Source Correspondence

| Source location (`isoperiodic_in_rank_1.tex`) | Lean declaration(s) (in `Papers.arxiv_2101_01436`) | Module |
|:--- |:--- |:--- |
| Definition 1 (`lines 42–46`) | `mIsoperiodicLeaf`, `mIsoperiodicSetoid`, `isConnected_mIsoperiodicLeaf` | `Defs` |
| Theorem A (`lines 48–50`) | `rankOne_isoperiodic_dichotomy`, `rankOne_isoperiodic_dichotomy_of_isRankOnePeriodSubmanifold`, `rankOne_isoperiodic_dichotomy_of_isAffineInvariantMeasure`, `rankOne_isoperiodic_dichotomy_of_orbitClosure` | `MainTheorem` |
| Foliation ergodicity & saturation (`lines 52–53, 70, 80`) | `leafSaturation`, `isOpen_leafSaturation`, `isLeafSaturated_leaf_iff_inter`, `leafSaturatedMeasurableSpace`, `IsFoliationErgodic` | `Defs`, `LeafSpaceMeasure` |
| Proposition 1 (`lines 66–68`) | `mIsoperiodicLeaf_smul`, `IsRankOneIsoperiodicOrbifold.exists_smul_mem_leaf`, `IsRankOnePeriodSubmanifold.exists_smul_mem_mIsoperiodicLeaf` | `Defs`, `RankOneIsoperiodic` |
| Conditional probability map $\pi$ (`lines 72–80`) | `leafCondExpProba`, `measurable_leafCondExpProba`, `leafCondExpProba_eq_of_mem` | `LeafSpaceMeasure` |
| Proposition 2 (`lines 82–98`) | `exists_measurable_comp_leafCondExpProba_ae_eq` | `LeafSpaceMeasure` |
| Pushforward invariance (`lines 100–101`) | `smulInvariantMeasure_map_leafCondExpProba` | `LeafSpaceMeasure` |
| Proposition 3 (`lines 102–122`) | `exists_equivariant_leafCondExpProba` | `LeafSpaceMeasure` |
| Orbit measurability (`line 124`) | `measurableSet_orbit_mapSMulProb` | `LeafSpaceMeasure` |
| Proposition 4 (`lines 126–132`) | `exists_equivariant_leafCondExpProba_orbit_conull`, `isEssentiallyTransitive_map_leafCondExpProba` | `LeafSpaceMeasure` |
| Leaf-space quotient homeomorphism (`line 144`) | `LeafSpace`, `leafStabilizer`, `leafSpaceHomeomorph`, `t2Space_leafSpace_of_discreteTopology_leafStabilizer`, `isClosed_leaf_of_discreteTopology_leafStabilizer` | `Defs`, `RankOneIsoperiodic` |
| Proof of Theorem A (`lines 138–149`) | `rankOne_isoperiodic_dichotomy` and stratum specializations | `MainTheorem` |
