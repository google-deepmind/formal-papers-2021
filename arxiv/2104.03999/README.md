# Lean 4 Formalization of `arXiv:2104.03999`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *S-limit shadowing is generic for continuous Lebesgue measure-preserving circle maps*
- **Author(s)**: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA, SERGE TROUBETZKOY
- **Copyright**: Copyright © 2021 JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA, SERGE TROUBETZKOY (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.03999 (`arXiv:2104.03999v1`); DOI: https://doi.org/10.1017/etds.2021.112; Ergodic Theory and Dynamical Systems (source TeX staged from `main.tex`; local `NOTICE` specifies no `vN` version suffix)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, remarks, lemmas,
theorems, corollaries, and open questions in `main.tex` (1,212 lines),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All generic topological shadowing predicates and implications (`IsPeriodicPseudoOrbit`,
`IsAsymptoticPseudoOrbit`, `IsAsymptoticDeltaPseudoOrbit`, `HasPeriodicShadowing`,
`HasLimitShadowing`, `HasSLimitShadowing`, and `HasSLimitShadowing.hasShadowingProperty` /
`HasSLimitShadowing.hasLimitShadowing`) live in `PaperLib/Dynamics/Topological/LimitShadowing.lean`.
All paper-specific results live inside `namespace Papers.arxiv_2104_03999`, stated in both the
minimal normalized arc-length circle model `UnitAddCircle` (`ℝ / ℤ`) and the complex unit circle
`Circle` (`{z ∈ ℂ : |z| = 1}`) equipped with the uniform chordal metric `chordalUniformDist` ($\rho$),
connected via the bi-Lipschitz conjugation homeomorphism `circleConjHomeo`. Open Problem
Question A on Lebesgue measure-preserving interval maps is represented as the
explicit predicate `IntervalLMPGenericSLimitQuestion : Prop`.

## Module Map

- `PaperLib/Dynamics/Topological/LimitShadowing.lean`: metric-space periodic, limit, and s-limit
  shadowing definitions, general implications on pseudometric and compact metric spaces, and
  separation witnesses.
- `Papers/arxiv_2104_03999/Defs.lean`: `IsGeneric`, canonical spaces (`CircleMap`, `CircleLMP`,
  `IntervalMap`, `IntervalLMP`), Remark 7, lifts/representatives (`liftToCircle`,
  `liftRep`), Remark 8 (`surjective_iff_liftRep_image_Ico`), `qPiSet`, `InTildeF0`,
  `outerHomeo`, `LambdaEquivOn`, and oriented affine interval maps.
- `Papers/arxiv_2104_03999/CircleMeasureMaps.lean`: Lemma 9 (completeness and Baireness
  of `CircleMap` and `CircleLMP`), Lemma 10 (`measurePreserving_circleMap_iff_liftRep`),
  Lemma 11 slope-sum criteria, and Lemma 16 (`lambdaEquivOn_orientAffineMap_comp`).
- `Papers/arxiv_2104_03999/PeriodicLift.lean`: $1$-equivariant lift extensions, piecewise affine
  differentiability/turning-point criteria, and dense avoidance in `qPiSet` and `ℚ`.
- `Papers/arxiv_2104_03999/ZigzagChain.lean`: $\mathbb{Q}_\pi$-valued meshes and zigzag vertex
  chains avoiding critical/zero preimages.
- `Papers/arxiv_2104_03999/DenseFamily.lean`: Lemma 12 (`dense_inTildeF0`: density of
  $\tilde{\mathcal{F}}_0(\mathbb{R})$ in $\tilde{\mathcal{F}}(\mathbb{R})$).
- `Papers/arxiv_2104_03999/OuterHomeo.lean`: explicit piecewise structure, continuity, and strict
  monotonicity of `outerHomeo` and `hCompLift`.
- `Papers/arxiv_2104_03999/OuterHomeoProps.lean`: Lemma 13 items `(i)–(iv)`.
- `Papers/arxiv_2104_03999/OuterHomeoRat.lean`: Lemma 13 items `(v)–(viii)`.
- `Papers/arxiv_2104_03999/DenseC0LMP.lean`: Lemma 14 (`dense_inC0LMP`: density of
  $C_{\tilde\lambda,0}(\mathbb{S}^1)$ in $C_{\tilde\lambda}(\mathbb{S}^1)$) with an
  unconditional $L^\infty$ closeness bound on `outerHomeo`.
- `Papers/arxiv_2104_03999/SpecialMaps.lean`: odd full-lap maps $\beta[2n+1, \bar x]$
  and 5-part maps $\Psi[\varepsilon, a', d, e, h']$ with Lemma 17 (`measurePreserving_psiMap`).
- `Papers/arxiv_2104_03999/ShadowingEngine.lean`: `MarkedCirclePartition`, conditions `(C1)–(C6)`,
  Lemma 18 (`exists_tracing_of_isPseudoOrbit`), periodic pseudo-orbit tracing, the switching
  lemma, and the Baire tree genericity engine (`isGeneric_sLimitShadowing_on_closed`).
- `Papers/arxiv_2104_03999/PerturbationLifts.lean`: `MarkedPartitionInQPi`, `IsNicePALift`, lift
  gluing, and circle-arc covering criteria.
- `Papers/arxiv_2104_03999/BetaPerturbation.lean`: coarse $\mathbb{Q}_\pi$ subdivisions and Stage-1
  $\beta$-perturbations.
- `Papers/arxiv_2104_03999/SpecialPerturbations.lean`: Section 3.3 two-stage perturbations
  `g ↦ σ ↦ θ` (`exists_specialPerturbation_of_isNicePALift`).
- `Papers/arxiv_2104_03999/ChordalMetric.lean`: `unitCircleHomeo`, `circleVolume`, exact chordal
  formula and bi-Lipschitz equivalence, Lemma 9 under the chordal uniform metric $\rho$
  (`completeSpace_circleEuclideanLMP`), and shadowing/genericity transfer across `circleConjHomeo`.
- `Papers/arxiv_2104_03999/GenericSLimitShadowing.lean`: Theorem 1,
  Corollary 2, Theorem 3, Corollary 4 (in both `UnitAddCircle` and chordal `Circle` models), and
  Question A (`IntervalLMPGenericSLimitQuestion`).
- `Papers/arxiv_2104_03999/Results.lean` and `Papers/arxiv_2104_03999.lean`: consolidated exports,
  chordal Lemma 18, and non-vacuity witnesses.

## Main Theorems

- **Theorem 1**:
  - `Papers.arxiv_2104_03999.isGeneric_sLimitShadowing_circleLMP`
  - `Papers.arxiv_2104_03999.isGeneric_sLimitShadowing_circleEuclideanLMP`
- **Corollary 2**:
  - `Papers.arxiv_2104_03999.isGeneric_limitShadowing_circleLMP`,
    `Papers.arxiv_2104_03999.isGeneric_periodicShadowing_circleLMP`,
    `Papers.arxiv_2104_03999.isGeneric_shadowing_circleLMP`
  - `Papers.arxiv_2104_03999.isGeneric_limitShadowing_circleEuclideanLMP`,
    `Papers.arxiv_2104_03999.isGeneric_periodicShadowing_circleEuclideanLMP`,
    `Papers.arxiv_2104_03999.isGeneric_shadowing_circleEuclideanLMP`
- **Theorem 3**:
  - `Papers.arxiv_2104_03999.isGeneric_sLimitShadowing_circleMap`
  - `Papers.arxiv_2104_03999.isGeneric_sLimitShadowing_circleEuclideanMap`
- **Corollary 4**:
  - `Papers.arxiv_2104_03999.isGeneric_limitShadowing_circleMap`
  - `Papers.arxiv_2104_03999.isGeneric_limitShadowing_circleEuclideanMap`
- **Question A**:
  - `Papers.arxiv_2104_03999.IntervalLMPGenericSLimitQuestion`

## Formalization Notes

- **No-wraparound bounds in Lemma 18 (`SatisfiesPerturbationConditions`)**: Beyond conditions
  `(C1)–(C6)` and `P.mesh < ε`, `SatisfiesPerturbationConditions` includes three explicit
  quantitative no-wraparound bounds (`eta_lt : η < 1 / 16`, `mesh_lt : P.mesh < min ε (1 / 4)`,
  and `lift_span_lt`, bounding the real-lift image span of each partition arc by `< 1 / 4`) so
  that circle-arc coverings lift uniquely to `ℝ` via `nearestCircleLift`. All three bounds are
  discharged automatically by the Section 3.3 perturbation construction
  (`exists_specialPerturbation_of_isNicePALift`), and Theorems 1 and 3 and Corollaries 2 and 4
  remain unconditional.
