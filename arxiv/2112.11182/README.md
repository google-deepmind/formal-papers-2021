# A Machine-Checked Direct Proof of the Steiner–Lehmus Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ariel Kellison's constructive neutral-geometry proof of the Steiner–Lehmus theorem (`arXiv:2112.11182`). Every definition, axiom, auxiliary theorem, main theorem, and constructive real / Euclidean plane soundness model in the paper is formalized without `sorry`.

## Source & Attribution

- **Title**: *A Machine-Checked Direct Proof of the Steiner-Lehmus Theorem*
- **Author(s)**: Ariel Kellison
- **Copyright**: Copyright © 2021 Ariel Kellison (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.11182 (`arXiv:2112.11182v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2112_11182`:

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2112_11182.Defs` | Section 2 (`Stable`, `DecidableProp`, `not_stable`, `not_not_em`), Section 3 (`Segment`, `ConstructiveGeoSpace`, all apartness/order/betweenness/angle/parallelism relations), Section 4 (`ConstructiveEuclideanPlane`: Axioms `U1`–`U13` and `C1`–`C5`). |
| `Papers.arxiv_2112_11182.OrderAndBetweenness` | Segment order and equivalence API, `collinear_cases` (`thm:colcases`), `geo_intersection_unicity` (`lem:consuni`), `geo_left_out` (`lem:leftout2`), `left_convex` (`lem:outleft`), `strict_between_left_right` (`lem:lefttoright`), `outer_pasch_strict` (`lem:SOP`). |
| `Papers.arxiv_2112_11182.Constructions` | Segment addition/subtraction, inner five-segment, `geo_extend_exists` (`lem:SE`), `euclid_prop10` (`thm:E10`), `vert_angles_congruent` (`thm:E15`), `euclid_prop4` (`thm:E4`), `euclid_prop5` (`thm:E5`), `euclid_prop6` (`thm:E6`), `euclid_prop27` (`thm:E27`). |
| `Papers.arxiv_2112_11182.Angles` | Strict angle order (`angleLt_irrefl`, `angleLt_trans`), exterior angle theorem (`exterior_angle_lt`), angle copying, `euclid_prop18` (`thm:E18`), `euclid_prop25` (`thm:E25`), `hp_angle_sum_lt4` (`lem:anglesumineq`). |
| `Papers.arxiv_2112_11182.SteinerLehmus` | Section 5 main results: `parallelogram_exists` (`lem:parallelogram`) and `steiner_lehmus` (`thm:SL`). |
| `Papers.arxiv_2112_11182.ConstructiveReals` | Section 6 Bickford constructive reals (`ConstructiveReal`, `crGt`, `rat_gt_decidable`) with constructive arithmetic (`crAdd`, `crNeg`, `crSub`, `crMul`, `crSq`, `crAbs`, `crMin`, `crMax`, `crSqrt`, `crInvAt`). |
| `Papers.arxiv_2112_11182.ConstructiveRealAlgebra` | Multivariate polynomial reflection (`CRPoly`), constructive order, field-inverse, square-root, and absolute-value algebra on `ConstructiveReal` without classical `ℝ`. |
| `Papers.arxiv_2112_11182.ConstructiveModel` | Constructive distance `crDist`, determinant `crDet`, `constructiveRealGeoSpace`, affine interpolation, and Axioms `U1`–`U3`, `U6`, `U8`–`U10` over `ConstructiveReal × ConstructiveReal`. |
| `Papers.arxiv_2112_11182.ConstructiveModelPlane` | Constructive Axioms `U4`–`U5`, `U7`, `U11`–`U13`, and `C1`–`C5`, `constructiveRealPlaneModel`, and constructive witnesses `cr_steiner_lehmus_witness` and `cr_steiner_lehmus_conclusion_nontrivial`. |
| `Papers.arxiv_2112_11182.Model` | Classical comparison bridge (`ConstructiveReal.toReal`, `ConstructiveReal.ofReal`, `crGt_iff_toReal_gt`), Euclidean plane model (`coordMatrix`, `detLeft`, `euclideanPlaneModel`), and `ℝ²` witnesses (`steiner_lehmus_witness`, `steiner_lehmus_conclusion_nontrivial`). |

## Paper-to-Lean Correspondence

### Section 2: Constructive Proof, Stability, and Decidability

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2112_11182.*`) |
| :--- | :--- |
| Definition `def:stable` (L101–103) | `Stable` |
| Theorem `thm:negstable` (L104–106) | `not_stable` |
| Theorem (L109–111) | `not_not_em` |
| Definition `def:decidable` (L115–117) | `DecidableProp` |

### Section 3: Constructive Geometric Primitives and Relations

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2112_11182.*`) |
| :--- | :--- |
| Segments & primitive relations (L129–157) | `Segment`, `ConstructiveGeoSpace` (`segGt`, `left`), `segGtPair`, `leftSeg` |
| Definition `def:papart` (L159–160) | `ptApart` |
| Definition `def:lenapart` (L163–164) | `segApart` |
| Definition (Non-strict order, L166–168) | `segGe` |
| Definition `def:lsep` (L172–173) | `ptSegApart` |
| Definition `def:eq` (L179–181) | `ptEquiv` |
| Definition `def:col` (L184–187) | `col` |
| Definition `def:bet` (L189–191) | `bet` |
| Theorem `thm:colcases` (L194–198) | `collinear_cases` |
| Definition (Strict betweenness, L203–204) | `sbet` |
| Definition `def:cong` (L206–208) | `segCong` |
| Definition `def:out` (L210–213) | `out` |
| Definition `def:anglecong` (L220–224) | `angleCong` |
| Definition `def:anglesum` (L227–232) | `angleSum` |
| Definition `def:angleineq` (L241–249) | `angleLt` |
| Definition (Parallel segments, L270–274) | `parallel` |

### Section 4: Construction Postulates and Axioms

All 13 universally quantified axioms (`U1`–`U13`, `main.tex:285-353`) and all 5 construction postulates (`C1`–`C5`, `main.tex:358-409`) are formalized 1-to-1 as fields `axU1`–`axU13` and `axC1`–`axC5` of `ConstructiveEuclideanPlane`.

### Section 5 & Section 5 (Auxiliary Theorems): Main Results

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2112_11182.*`) |
| :--- | :--- |
| Lemma `lem:parallelogram` (L423–431) | `parallelogram_exists` |
| Theorem `thm:SL` (Steiner–Lehmus, L447–453) | `steiner_lehmus` |
| Theorem `lem:SE` (`geo-extend-exists`, L475–478) | `geo_extend_exists` |
| Theorem `thm:E4` (`Euclid-Prop4`, L480–490) | `euclid_prop4` |
| Theorem `thm:E5` (`Euclid-Prop5`, L493–500) | `euclid_prop5` |
| Theorem `thm:E6` (`Euclid-Prop6`, L502–509) | `euclid_prop6` |
| Theorem `thm:E10` (`Euclid-Prop10`, L512–519) | `euclid_prop10` |
| Theorem `thm:E15` (`vert-angles-congruent`, L521–527) | `vert_angles_congruent` |
| Theorem `thm:E18` (`Euclid-Prop18`, L529–534) | `euclid_prop18` |
| Theorem `thm:E25` (`Euclid-Prop25`, L536–544) | `euclid_prop25` |
| Theorem `thm:E27` (`Euclid-Prop27`, L548–555) | `euclid_prop27` |
| Lemma `lem:consuni` (`geo-intersection-unicity`, L557–562) | `geo_intersection_unicity` |
| Lemma `lem:outleft` (`left-convex`, L564–569) | `left_convex` |
| Lemma `lem:leftout2` (`geo-left-out`, L571–576) | `geo_left_out` |
| Lemma `lem:lefttoright` (`strict-between-left-right`, L578–585) | `strict_between_left_right` |
| Theorem `lem:SOP` (`outer-pasch-strict`, L587–592) | `outer_pasch_strict` |
| Lemma `lem:anglesumineq` (`hp-angle-sum-lt4`, L595–610) | `hp_angle_sum_lt4` |

### Section 6: Soundness Models and Intended-Domain Witnesses

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2112_11182.*`) |
| :--- | :--- |
| Definition `def:consR` (L615–617) | `ConstructiveReal`, `crGt`, `rat_gt_decidable`, `crGt_iff_toReal_gt` |
| Constructive distance & orientation (L620–626) | `crDist`, `crDet`, `constructiveRealGeoSpace` |
| Euclidean plane orientation (L620–626) | `coordMatrix`, `detLeft`, `euclideanGeoSpace` |
| Soundness of Axioms U1–U13 and C1–C5 (L613, L628–631) | `constructiveRealPlaneModel`, `euclideanPlaneModel` |
| Joint non-vacuity and nontriviality witnesses | `cr_steiner_lehmus_witness`, `cr_steiner_lehmus_conclusion_nontrivial`, `steiner_lehmus_witness`, `steiner_lehmus_conclusion_nontrivial` |

## Formalization Notes

- **Direct constructive Section 6 soundness proof**: In `ConstructiveReals`, `ConstructiveRealAlgebra`, `ConstructiveModel`, and `ConstructiveModelPlane`, Bickford's scaled regular rational Cauchy reals `ConstructiveReal`, constructive distance `crDist`, determinant orientation `crDet`, `constructiveRealGeoSpace`, and all 18 axioms of `constructiveRealPlaneModel` are formalized and verified directly over `ConstructiveReal × ConstructiveReal` without routing through Mathlib's classical `ℝ`, `Real.sqrt`, or `euclideanPlaneModel`.
- **Axiom behavior under Lean 4's core rational type**: All axiomatic geometry modules (`Defs` through `SteinerLehmus`) use only `propext` (with zero `Classical.choice` and zero `Quot.sound`). The constructive Section 6 development avoids `ℝ` and classical choice in its definitions and proofs; however, Lean 4 core's `Init.Data.Rat.normalize` transitively invokes `Classical.choice` and `Quot.sound`, so kernel axiom inspection of Section 6 declarations (`ConstructiveModel`, `ConstructiveModelPlane`, `Model`) reports the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The classical `ℝ²` comparison bridge and `euclideanPlaneModel` are preserved in `Model`.

