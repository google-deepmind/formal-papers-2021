# A Textbook Case of Pentagram Rigidity (`arXiv:2108.07604v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Richard Evan Schwartz, *A Textbook Case of Pentagram Rigidity* (`arXiv:2108.07604v3`, `math.DS`).

## Source & Attribution

- **Title**: *A Textbook Case of Pentagram Rigidity*
- **Author(s)**: Richard Evan Schwartz
- **Copyright**: Copyright © 2021 Richard Evan Schwartz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07604 (`arXiv:2108.07604v3`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Formalizes all definitions, constructions, invariant formulas, special orbits, cubic-pencil nonsingularity, Weierstrass birational equivalence, complex uniformization, real smooth two-loop decomposition (`IsSmoothProjectiveLoop`), orbit-exit lemmas, and `Theorem 1.2` (``) of `arXiv:2108.07604v3`.
- Formalizes `Conjecture 1.1` (`1intro.tex:44-48`) as the predicate `Papers.arxiv_2108_07604.PentagramRigidityConjecture`.
- Documents and repairs three minor typographical or hypothesis omissions in the source TeX (each accompanied by a formal counterexample and repaired statement under standard Lean axioms; see [Formalization Notes](#formalization-notes)):
  1. **Omitted initial convexity in Parts (1) and (2) of `Theorem 1.2`** (`1intro.tex:63-70`): the full two-sided equivalence `theorem_octa` holds as stated, whereas Parts (1) and (2) require `IsProjectivelyConvexPolygon (P 0)` (used in `3proof.tex:169, 186, 281-294`), proved as `theorem_octa_part1` and `theorem_octa_part2`, with non-convex counterexamples `theorem_octa_part1_literal_counterexample` and `theorem_octa_part2_literal_counterexample`.
  2. **Sign typo in `\Psi(x, y)`** (`2back.tex:84`, `3proof.tex:77`): `psiPrinted` uses `x^2 - y^2 - 1` instead of `x^2 + y^2 - 1` (`psiPrinted_not_t3Map_invariant`).
  3. **Swapped coordinates in `D(x, y)`** (`3proof.tex:93`): `dualMapPrinted` swaps the first and second coordinates (`dualMapPrinted_not_involution`).

## Module Map

| Module | Contents & Key Declarations | Source Correspondence |
| :--- | :--- | :--- |
| [`MinorTorus.lean`](Papers/arxiv_2108_07604/MinorTorus.lean) | Minor subsets of `UnitAddCircle` and `UnitAddTorus (Fin n)` (`IsMinorUnitCircle`, `IsMinorTorus`, `minor_orbit_exits_unitAddCircle`, `minor_orbit_exits_torus`) | `Lemma 2.1` (`2back.tex:212-258`, ``) |
| [`ProjectivePolygon.lean`](Papers/arxiv_2108_07604/ProjectivePolygon.lean) | `ℙ K (Fin 3 → K)`, standard affine patch `affineToRP2`, projective duality `dualProjEquiv`, similarity embeddings `similarityToGL3`, `IsProjectivelyConvexPolygon`, `IsPonceletPolygon` | `1intro.tex:7-17`, `2back.tex:4-75`, `3proof.tex:6-17` |
| [`OctagonConvexity.lean`](Papers/arxiv_2108_07604/OctagonConvexity.lean) | Canonical `4`-fold symmetric octagons `octaParam`, semidisk `convexOctaRegion`, and convexity equivalence `isProjectivelyConvexPolygon_octaParam_iff` | `3proof.tex:34-47, 300-316` |
| [`OctagonSymmetry.lean`](Papers/arxiv_2108_07604/OctagonSymmetry.lean) | `HasFourFoldRotationalSymmetry`, `HasEightFoldDihedralVertexSymmetry`, `HasEightFoldDihedralEdgeSymmetry`, `IsRegularOctagon`, normal form `exists_octaParam_of_fourFold_convex`, `isRegularOctagon_iff_convex_and_dihedral` | `1intro.tex:59-70`, `3proof.tex:6-48, 151-193, 280-290` |
| [`PentagramMap.lean`](Papers/arxiv_2108_07604/PentagramMap.lean) | `(n, k)`-pentagram steps `rawPentagramStep`, `rawPentagramInvStep`, `IsPentagramOrbit`, convex invertibility, `PentagramRigidityConjecture` | `Conjecture 1.1` (`1intro.tex:18-54`) |
| [`PentagramDynamics.lean`](Papers/arxiv_2108_07604/PentagramDynamics.lean) | Rational formulas `t3Map`, `t3InvMap`, similarity actions `octaPentagramStep_octaParam`, `rawPentagramInvStep_octaParam`, duality involution `dualMap`, `t3Map_eq_dualMap_sigma2_sq`, invariant `psi`, `psi_t3Map` | `2back.tex:83`, `3proof.tex:49-131` |
| [`SpecialOrbits.lean`](Papers/arxiv_2108_07604/SpecialOrbits.lean) | Coordinate axes, diagonal `\Delta` (`tendsto_t3Map_diag_pos`, `exists_t3InvMap_exit_diag`), unit circle `S^1` (`exists_forward_exit_circle`), `\Psi = \pm 2` orbits, and degree-10 anti-diagonal fixed-point polynomial `antiDiagFixedPoly` | `3proof.tex:141-211, 236-246` |
| [`CubicPencil.lean`](Papers/arxiv_2108_07604/CubicPencil.lean) | Cubic family `cubicV`, nonsingularity (`cubicCurveNonsingular_of_ne`), Weierstrass model `octaWeierstrass`, birational map `affineToWeierstrass`, translation law, complex uniformization `exists_octaWeierstrass_uniformization` | `First Statement` (`2back.tex:76-210`) |
| [`RealCubicEmbedding.lean`](Papers/arxiv_2108_07604/RealCubicEmbedding.lean) | Real Weierstrass curve `octaWeierstrassReal`, complex conjugation `conjPoint`, clopen components `IsIdentityComponentPoint` (`W_λ^0`) and `IsBoundedOvalPoint` (`W_λ^1`) swapped by `octaRealTZero` | `2back.tex:97-115, 160-184` |
| [`RealCubicConnected.lean`](Papers/arxiv_2108_07604/RealCubicConnected.lean) | Circle homeomorphism `idCompHomeoUnitAddCircle`, connectedness of `W_λ^0` and `W_λ^{0,+}`, subgroup `identityComponentSubgroup`, `two_smul_octaRealShiftPoint_mem_identityComponentSubgroup` | `2back.tex:107-111, 160-210`, `3proof.tex:255-274, 318-339` |
| [`RealCubicHomeo.lean`](Papers/arxiv_2108_07604/RealCubicHomeo.lean) | Real cubic `realCubicSet`, 3-chart homeomorphism `wToEHomeo : W_λ(ℝ) ≃ₜ E_λ ∩ ℝℙ²`, two-loop `ρ`-invariant smooth decomposition `realCubicComp0`, `realCubicComp1`, `IsSmoothProjectiveLoop`, `second_statement_real_cubic` | `Second Statement` (`2back.tex:93-115, 160-184`) |
| [`TorusAutomorphisms.lean`](Papers/arxiv_2108_07604/TorusAutomorphisms.lean) | Continuity of `conjPointContinuousAddEquiv`, `GL₂(ℤ)` action on `UnitAddTorus (Fin 2)`, integral involution classification and diagonalization | `2back.tex:186-210` |
| [`RealCubicUniformization.lean`](Papers/arxiv_2108_07604/RealCubicUniformization.lean) | Flat circle uniformization `identityComponentEquivUnitAddCircle` and minor-subset property `isMinorUnitCircle_idCompPosY` for `W_λ^{0,+}` | `2back.tex:186-258`, `3proof.tex:255-274, 318-338` |
| [`CubicOrbitExit.lean`](Papers/arxiv_2108_07604/CubicOrbitExit.lean) | Projection `projToIdComp`, translation law `wToEHomeo_symm_t3Map`, `antiDiag_not_both_fixed_by_t3Map_sq`, `lemma_3_1_not_id`, `lemma_3_2_nontriv_translation`, forward/backward orbit exit from `convexOctaRegion` | `Lemma 3.1`, `Lemma 3.2` (`3proof.tex:214-275, 318-338`) |
| [`MainTheorem.lean`](Papers/arxiv_2108_07604/MainTheorem.lean) | Main theorem `theorem_octa`, repaired one-sided parts `theorem_octa_part1` & `theorem_octa_part2`, literal counterexamples, and non-vacuity witnesses | `Theorem 1.2` (`1intro.tex:57-71`, `3proof.tex:277-340`) |

## Formalization Notes

All discrepancies listed below refer to compiled LaTeX in Richard Evan Schwartz, *A Textbook Case of Pentagram Rigidity*, `arXiv:2108.07604v3` (`math.DS`), and are verified with explicit Lean 4 counterexamples and repairs proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Omitted Initial Convexity Hypothesis in `Theorem 1.2`, Parts (1) and (2)

- **Source location**: `1intro.tex`, lines 63–70 (`Theorem 1.2`, ``).
- **Discrepancy**: While the headline equivalence of `Theorem 1.2` (`P_0` is regular iff `P_j` is convex for all `j ∈ ℤ`) holds verbatim under `HasFourFoldRotationalSymmetry (P 0)` (`Papers.arxiv_2108_07604.theorem_octa`), the numbered characterizations (1) and (2) state only that `P_0` is an `8`-gon with `4`-fold rotational symmetry, omitting the hypothesis that `P_0` itself is projectively convex (`IsProjectivelyConvexPolygon (P 0)`). Non-convex `4`-fold symmetric octagons can have `8`-fold dihedral vertex symmetry or `8`-fold dihedral edge symmetry without `P_0` (at `j = 0`) being projectively convex.
- **Counterexamples (standard Lean axioms)**:
  - Part (1): `Papers.arxiv_2108_07604.theorem_octa_part1_literal_counterexample` (`MainTheorem.lean`) exhibits `P₀ = octaParam (1 / 4) (1 / 4)`, which satisfies `HasFourFoldRotationalSymmetry P₀` and `HasEightFoldDihedralVertexSymmetry P₀` yet fails `IsProjectivelyConvexPolygon (pentagramOrbit 3 P₀ 0)`.
  - Part (2): `Papers.arxiv_2108_07604.theorem_octa_part2_literal_counterexample` (`MainTheorem.lean`) exhibits `P₀ = octaParam (3 / 5) (-4 / 5)`, which satisfies `HasFourFoldRotationalSymmetry P₀` and `HasEightFoldDihedralEdgeSymmetry P₀` yet fails `IsProjectivelyConvexPolygon (pentagramOrbit 3 P₀ 0)`.
- **Repair**: Adding `IsProjectivelyConvexPolygon (P 0)` (assumed implicitly in the proofs at `3proof.tex:169, 186, 281-294`) makes both one-sided statements true, proved as `Papers.arxiv_2108_07604.theorem_octa_part1` and `Papers.arxiv_2108_07604.theorem_octa_part2`. Both cases genuinely differ from the full two-sided theorem, as witnessed by `theorem_octa_part1_forward_only_witness` (`octaParam (3 / 4) (3 / 4)`) and `theorem_octa_part2_backward_only_witness` (`octaParam (3 / 5) (4 / 5)`).

### 2. Sign Typo in the Printed Formula for `\Psi(x, y)`

- **Source location**: `2back.tex`, line 84 (``), and `3proof.tex`, line 77.
- **Discrepancy**: `2back.tex:83` defines `(x - y)(x^2 + y^2 - 1)/(xy) = \lambda` (which homogenizes to `V(x, y, z) = 0` in `2back.tex:94`), whereas `2back.tex:84` prints `(x - y)(x^2 - y^2 - 1) - \lambda xy = 0` and `3proof.tex:77` prints `\Psi(x, y) = (x - y)(x^2 - y^2 - 1)/(xy)`.
- **Counterexample (standard Lean axioms)**: `Papers.arxiv_2108_07604.psiPrinted_not_t3Map_invariant` (`MainTheorem.lean`) proves that `psiPrinted (x, y) = (x - y)(x^2 - y^2 - 1)/(xy)` is not preserved by `t3Map` at `(1 / 2, 3 / 4) ∈ convexOctaRegion`.
- **Repair**: Using `psi x y = (x - y)(x^2 + y^2 - 1)/(xy)` matching `2back.tex:83` and `2back.tex:94` restores all invariance and symmetry equations (`psi_t3Map`, `psi_dualMap`, `psi_dualMap_sigma2` in `PentagramDynamics.lean`).

### 3. Swapped Coordinate Order in the Formula for `D(x, y)`

- **Source location**: `3proof.tex`, line 93.
- **Discrepancy**: `3proof.tex:93` (`Equation (13)`) prints `D(x, y)` with the two coordinates exchanged relative to the projective duality involution sending `P(x, y)` to `(P^*)^{\#}`.
- **Counterexample (standard Lean axioms)**: `Papers.arxiv_2108_07604.dualMapPrinted_not_involution` (`PentagramDynamics.lean`) proves that `dualMapPrinted (dualMapPrinted (2 / 3, 2 / 3)) ≠ (2 / 3, 2 / 3)` (while `(2 / 3, 2 / 3) ∈ convexOctaRegion`).
- **Repair**: Swapping the two coordinates defines `dualMap` (`PentagramDynamics.lean`), which satisfies `dualMap_dualMap`, `psi_dualMap`, `t3Map_eq_dualMap_sigma2_sq` (`T_3 = (D ∘ σ₂)²`), and `t3Map_dualMap_t3Map` (`D T_3 D^{-1} = T_3^{-1}`).
