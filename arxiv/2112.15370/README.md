# Subresultant of several univariate polynomials (`arXiv:2112.15370v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Hoon Hong and Jing Yang, *Subresultant of several univariate
polynomials* (`arXiv:2112.15370v4`), proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms.

## Formalization Notes

Formalization target: Hoon Hong and Jing Yang, *Subresultant of several univariate polynomials*, `arXiv:2112.15370v4` (`paper.tex`).

None.

## Source & Attribution

- **Title**: *Subresultant of several univariate polynomials*
- **Author(s)**: Hoon Hong, Jing Yang
- **Copyright**: Copyright © 2021 Hoon Hong, Jing Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.15370 (`arXiv:2112.15370v4`); arXiv cs.SC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Hypotheses

All definitions, lemmas, theorems, remarks, and worked examples from `paper.tex` (`arXiv:2112.15370v4`) are formalized under standard Lean axioms inside `namespace Papers.arxiv_2112_15370`, generalizing $\mathbb{C}$ from the paper to natural algebraic hypotheses:

- **Universal root-polynomial constructions (`[CommRing R]`)**: `deltaZero`, `subresultantEpsilon`, `subresVandermondeQuot`, `subresultantPolyOfRoots`, `subresultantOfRoots`, and the worked example `example_subresultantPolyOfRoots_one_one` hold over arbitrary commutative rings `R` (with `a₀₃ ≠ 0` in the example).
- **Algebraically closed base field (`[Field K] [IsAlgClosed K]`)**: `subresultantPoly`, `subresultant`, the parametric GCD theory (`lem_part_a`, `lem_part_b`, `thm_gcd`), the coefficient formulas (`thm_coefficients_sylvester`, `thm_coefficients_barnett`, `thm_coefficients_bezout`), and the binary specialization bridge (`binary_subresultantPoly_eq_subresultant`, `binary_subresultant_eq_psc` to `TauCeti`'s `Polynomial.subresultant` and `Polynomial.psc` for $i < \min(d_0, d_1)$) hold over any algebraically closed field `K`, retaining the paper's standing nonvanishing and degree hypotheses `F 0 ≠ 0`, `∑ i, δ i ≤ (F 0).natDegree`, `δ ≠ 0` (for the coefficient formulas), and `∀ i, (F i.succ).natDegree ≤ (F 0).natDegree` (for the Bézout formula). Notice that `thm_gcd` and the coefficient formulas also hold uniformly for any `t : ℕ` (the paper states `t ≥ 1`). Joint non-vacuity of the main hypotheses and conclusions is verified explicitly over `AlgebraicClosure ℚ` (`nonvacuity_binary_sylvester_algebraicClosure_rat`, `nonvacuity_coefficients_algebraicClosure_rat`, `nonvacuity_thm_gcd_algebraicClosure_rat`, and `nonvacuity_thm_multiplicity_algebraicClosure_rat`).
- **Characteristic zero for parametric multiplicity (`[Field K] [IsAlgClosed K] [CharZero K]`)**: Section 4 results (`DerivMultiplicity` and `ParametricMultiplicity`, including `subresultant_ones_derivTuple_ne_zero`, `lem_icdeg`, `thm_multiplicity`, `multPartition_eq_conjugate`, and `example_parametric_multiplicity_deg_five`) additionally require `[CharZero K]` and `H ≠ 0`, capturing the characteristic-zero property of $\mathbb{C}$ needed for iterated derivatives $H^{(k)}$ and nonvanishing of $s_{(1,\dots,1)}(H^{(0)}, \dots, H^{(t)})$. (Note that `thm_multiplicity_of_isMax` states its conclusion even without an explicit `Antitone δ` assumption, while `thm_multiplicity` maximizes over antitone partitions.)
- **Decidable equality in nested-`if` worked examples**: `example_parametric_gcd_deg_two` and `example_parametric_multiplicity_deg_five` include `[DecidableEq K]` for their explicit nested `if ... ≠ 0` branching formulas.

## Module Architecture

### Reusable Library Modules (`PaperLib/`)

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib/Algebra/Polynomial/VandermondeQuotient.lean` | Regularity of the generic Vandermonde determinant over arbitrary commutative rings, ascending polynomial Vandermonde quotients via `TauCeti.bialternantQuotient` (`PaperLib/RepresentationTheory/ClassicalGroups/WeylCharacter/Bialternant.lean`), uniqueness, symmetry, base-change functoriality, degree vanishing, and block-column Vandermonde elimination. |
| `PaperLib/Algebra/Polynomial/DescBezoutMatrix.lean` | Descending-column order-$n$ Bézout matrices $\mathrm{Bez}_n(A, B)$, bilinearity, skew-symmetry, persymmetry, bivariate divided-difference generating identity, root-vector Vieta evaluation, common-root singularity, and companion-matrix row congruences. |

### Paper Modules (`Papers/arxiv_2112_15370/`)

| Module | Mathematical Content |
|:--- |:--- |
| `Papers/arxiv_2112_15370.lean` | Top-level export module importing all 14 paper submodules. |
| `Papers/arxiv_2112_15370/Defs.lean` | Degree parameters `deltaZero` ($\delta_0$) and `subresultantEpsilon` ($\varepsilon$), block row equivalences, numerator evaluation matrix `subresNumMatrix`, universal Vandermonde quotient `subresVandermondeQuot`, symmetry, functoriality, vanishing for $\delta_0 < 0$, and degree bound. |
| `Papers/arxiv_2112_15370/RootSubresultant.lean` | Root-based `subresultantPolyOfRoots`, `subresultantPoly`, `subresultant`, $\delta = 0$ identities, binary degree bound, worked example `example_subresultantPolyOfRoots_one_one`, and graded lexicographic order `glexLT`/`glexLE`/`GlexTuple`. |
| `Papers/arxiv_2112_15370/MatrixDefs.lean` | Companion matrix `companionOfPoly`, shift matrix `shiftSubmatrix`, extended matrices `sylvesterSubresMatrix`, `barnettSubresMatrix`, `bezoutSubresMatrix`, equivalent matrix `subresEquivMatrix`, and companion evaluation lemmas. |
| `Papers/arxiv_2112_15370/GenericLift.lean` | Generic split lift `genericBasePoly`, `genericTuple`, and Vandermonde-regularity cancellation (`generic_cancel_vandermonde_and_eval`) avoiding distinct-root assumptions. |
| `Papers/arxiv_2112_15370/SylvesterFormula.lean` | Sylvester-type determinantal coefficient formulas `thm_coefficients_sylvester_of_nonneg` and `thm_coefficients_sylvester`. |
| `Papers/arxiv_2112_15370/BinarySpecialization.lean` | Classical binary specialization bridge (`binary_subresultantPoly_eq_subresultant`, `binary_subresultant_eq_psc` to `TauCeti`'s `Polynomial.subresultant` and `Polynomial.psc`) and joint non-vacuity witness over `AlgebraicClosure ℚ`. |
| `Papers/arxiv_2112_15370/BarnettBezoutFormulas.lean` | Barnett-type (`thm_coefficients_barnett`) and Bézout-type (`thm_coefficients_bezout`) determinantal formulas, worked degree-4 example `example_subresultantPoly_two_one`, and joint non-vacuity witness. |
| `Papers/arxiv_2112_15370/IncrementalGcd.lean` | Monic incremental GCD chain `incrementalGcd`, `polyTupleGcd`, `incrementalCofactor`, `icdeg`, divisibility, coprimality, and degree-sum identities. |
| `Papers/arxiv_2112_15370/CoherentDeformation.lean` | Coherent root ordering along incremental cofactors (`factorFamily`, `coherentRoots`) and generic deformation `deformedTuple` / `deformedNumMatrix`. |
| `Papers/arxiv_2112_15370/GcdNonvanishing.lean` | Vandermonde block decomposition, `lem_part_a` ($s_\theta(F) \ne 0$ and $\gcd(F) = S_\theta(F)/s_\theta(F)$ at $\theta = \mathrm{icdeg}(F)$), and `subresultantPoly_icdeg_eq`. |
| `Papers/arxiv_2112_15370/ParametricGcd.lean` | Vanishing above $\mathrm{icdeg}(F)$ (`lem_part_b`), `maxSubresTuple`, main theorem `thm_gcd` (`thm_gcd_of_isMax`), degree-2 worked formula `example_parametric_gcd_deg_two`, and joint non-vacuity witness. |
| `Papers/arxiv_2112_15370/ConjugatePartition.lean` | Multiplicity partition `multPartition`, `multList`, `conjugateList`, `example_conjugateTuple`, bridge to `Nat.Partition.conjugate`, `exists_unique_antitone_conjugate_of_multPartition`, and `lexLT`/`glexLT` equivalence. |
| `Papers/arxiv_2112_15370/DerivMultiplicity.lean` | Derivative tuple `derivTuple`, $s_{(1,\dots,1)}(F) \ne 0$, explicit GCD/cofactor factorization, `lem_icdeg` ($\mathrm{mult}(H) = \overline{\mathrm{icdeg}(F)}$), and worked particular case `example_icdeg_particular_case`. |
| `Papers/arxiv_2112_15370/ParametricMultiplicity.lean` | `validMultPartitions`, `maxMultPartition`, main theorem `thm_multiplicity` (`thm_multiplicity_of_isMax`, `multPartition_eq_conjugate`), degree-5 worked formula `example_parametric_multiplicity_deg_five`, and joint non-vacuity witness. |

## Paper-to-Lean Correspondence

| Paper Item (`paper.tex`) | Primary Lean Declaration(s) |
|:--- |:--- |
| Section 2, `def:roots` ($S_\delta$, $s_\delta$, $\delta_0$, $\varepsilon$) | `deltaZero`, `subresultantEpsilon`, `subresVandermondeQuot`, `subresultantPolyOfRoots`, `subresultantPoly`, `subresultant` |
| Section 2, Binary specialization remark | `binary_subresultant_degree_le`, `natDegree_subresultantPoly_lt`, `binary_subresultantPoly_eq_subresultant`, `binary_subresultant_eq_psc` |
| Section 2, Worked example $S_{(1,1)}(F_0, F_1, F_2)$ | `example_subresultantPolyOfRoots_one_one` |
| Section 3 (`sec:application_parametric_gcd`), `notation:gcd` | `incrementalGcd`, `polyTupleGcd`, `incrementalCofactor`, `icdeg` |
| Section 3, `thm:gcd` & $\succ_{\mathrm{glex}}$ remarks | `glexLT`, `GlexTuple`, `subresultant_zero_ne_zero`, `maxSubresTuple`, `thm_gcd` |
| Section 3, Degree-2 parametric GCD example | `example_parametric_gcd_deg_two` |
| Section 3, `lem:part_a` | `lem_part_a`, `subresultantPoly_icdeg_eq` |
| Section 3, `lem:part_b` | `lem_part_b` |
| Section 4 (`sec:application_parametric_multiplicity`), Multiplicity & Conjugate | `multPartition`, `multList`, `conjugateList`, `partitionOfTuple_conjugate_parts_sort` |
| Section 4, Conjugate example $(3, 2, 0, 0, 0)$ | `example_conjugateTuple` |
| Section 4, `thm:multiplicity` & $s_{(1,\dots,1)} \ne 0$ remark | `subresultant_ones_derivTuple_ne_zero`, `maxMultPartition`, `thm_multiplicity`, `multPartition_eq_conjugate` |
| Section 4, Degree-5 parametric multiplicity example | `example_parametric_multiplicity_deg_five` |
| Section 4, `lem:icdeg` & particular case | `lem_icdeg`, `example_icdeg_particular_case` |
| Section 5 (`sec:expression_in_coefficients`), `notation:matrices` | `companionOfPoly`, `Polynomial.descBezoutMatrix`, `shiftSubmatrix` |
| Section 5, `def:extended_matrix` | `sylvesterSubresMatrix`, `barnettSubresMatrix`, `bezoutSubresMatrix` |
| Section 5, `thm:coefficients` (parts 1–3) & $\delta = 0$ remark | `thm_coefficients_sylvester`, `thm_coefficients_barnett`, `thm_coefficients_bezout`, `subresultantPoly_zero` |
| Section 5, Worked example $S_{(2,1)}(F_0, F_1, F_2)$ | `example_subresultantPoly_two_one` |
| Section 5, `lem:equiv` | `subresEquivMatrix`, `det_subresEquivMatrix_eq_det_numMatrix` |
| Section 5, `lem:deltaA_linear_map`, `lem:deltaA_polynomial_version`, `rem:companion_matrix` | `dvd_vandermondeRow_mul_companionOfPoly_sub`, `dvd_vandermondeRow_mul_aeval_companionOfPoly_sub`, `vandermondeRow_vecMul_aeval_companionOfPoly_of_isRoot` |
| Section 5, `lem:v_iM_j` & `eqs:ej_exclude_i` | `Polynomial.vecMul_descBezoutMatrix_eq_coeff`, `Polynomial.vecMul_descBezoutMatrix_eq_esymm`, `Polynomial.esymm_erase_eq_sum_alt` |

## Verification

From the repository root, verify the build, linter, module-system compliance, and axiom usage with:

```bash
lake build PaperLib.Algebra.Polynomial.VandermondeQuotient PaperLib.Algebra.Polynomial.DescBezoutMatrix
lake exe runLinter --no-build PaperLib.Algebra.Polynomial.VandermondeQuotient PaperLib.Algebra.Polynomial.DescBezoutMatrix
lake exe module-system 'Papers.arxiv_2112_15370' PaperLib.Algebra.Polynomial.VandermondeQuotient PaperLib.Algebra.Polynomial.DescBezoutMatrix
lake exe axioms --module 'Papers.arxiv_2112_15370'
```
