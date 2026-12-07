# On Local Minimizers of Quadratically Constrained Nonconvex Homogeneous Quadratic Optimization with at Most Two Constraints (`arXiv:2107.05816v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mengmeng Song, Hongying Liu, and Yong Xia, *On Local Minimizers of Quadratically Constrained Nonconvex Homogeneous Quadratic Optimization with at Most Two Constraints* (`arXiv:2107.05816v2`, `HCDT_20200429.tex`).

## Source & Attribution

- **Title**: *On Local Minimizers of Quadratically Constrained Nonconvex Homogeneous Quadratic Optimization with at Most Two Constraints*
- **Author(s)**: Mengmeng Song, Hongying Liu, Yong Xia
- **Copyright**: Copyright © 2021 Mengmeng Song, Hongying Liu, Yong Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.05816 (`arXiv:2107.05816v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Section 5 Conjectures 1 and 2 are stated as explicit named `Prop` predicates (`Matrix.AtMostFourStrictLocalNonGlobalMinHomogQCQP` and `Matrix.NonStrictLocalNonGlobalMinHomogQCQPConjecture`, where Conjecture 2 explicitly includes the omitted non-global Hessian indefiniteness assumption `¬ (A₀ + α • A₁ + β • A₂).PosSemidef`) in `PaperLib.Optimization.Conic.HomogQCQPConjectures` and passed as explicit `(hconj : ...)` hypothesis binders in [`Applications.lean`](Papers/arxiv_2107_05816/Applications.lean) (`conjecture55_atMostFour_strictLocalNonGlobalMin`, `conjecture58_nonStrict_localNonGlobalMin_sufficient`), alongside [`conjecture58_literal_false_fin_three`](Papers/arxiv_2107_05816/Applications.lean) refuting the unguarded literal statement.

## Mathematical Scope

- **Completeness:** Every compiled definition, lemma, proposition, theorem, corollary, observation, and example in `HCDT_20200429.tex` (`arXiv:2107.05816v2`) is formalized on `EuclideanSpace ℝ n` with zero `sorry`s using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization Notes:** Three localized numerical/formulation discrepancies in Section 5 (Examples 1 and 2, and Conjecture 2) are verified with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

### `PaperLib` Foundations

- `PaperLib.Optimization.Conic.FinslerMore`: Peng–Yuan null-cone spanning (`Matrix.span_quadForm_eq_zero_eq_top`), Finsler's lemma (`Matrix.finsler_iff`), 2D cone separation, Moré's global optimality characterization (`Matrix.isGlobalMin_inhomogQuad_eq_zero_iff`, `Matrix.isGlobalMin_quadForm_eq_one_iff`), and simultaneous congruence diagonalization of definite pencils (`Matrix.exists_simultaneous_congruence_diag_of_pencil_posDef`).
- `PaperLib.Optimization.Conic.BrickmanPolyak`: Brickman's sphere joint-range convexity (`Matrix.convex_image_sphere_quadFormPair`), Polyak's joint numerical range convexity (`Matrix.convex_range_quadFormTriple`), and Polyak's global optimality conditions for `(QQ2)` and `(QQ2ee)` (`Matrix.isGlobalMin_homogQCQP_ineq_iff_of_pencil_posDef`, `Matrix.isGlobalMin_homogQCQP_eq_iff`).
- `PaperLib.Optimization.Conic.HomogQCQPConjectures`: open Conjectures 1 and 2, unconditional `A₂ = 0` base cases, antipodal symmetry, tangent-null-curve non-strictness theorem (`Matrix.not_isStrictLocalMinOn_of_tangent_null_curve`), conditional consequences, and the `Fin 3` necessity counterexample `Matrix.not_nonStrictLocalNonGlobalMin_without_not_posSemidef_fin_three`.

### `Papers.arxiv_2107_05816` Modules

All paper declarations live inside `namespace Papers.arxiv_2107_05816`, exported via [`Papers/arxiv_2107_05816.lean`](Papers/arxiv_2107_05816/).

| Module | Source section (`HCDT_20200429.tex`) | Key declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2107_05816/Defs.lean) | Sec. 1–2 (`(QQ2)`–`(ETLS)`, Lemma 2.8, Lemma 2.9) | `quadForm`, `qq2FeasibleSet`, `qq2EqFeasibleSet`, `qq1FeasibleSet`, `HasPencilPosDef`, `HasSlaterQQ2`, `qq2Program`, `charnesCooper`, `exists_kkt_secondOrder_of_isLocalMinOn_qq2`, `isStrictLocalMinOn_qq2_of_ssoc` |
| [`Preliminaries.lean`](Papers/arxiv_2107_05816/Preliminaries.lean) | Sec. 2 (Lemma 2.1–Theorem 2.7) | `span_quadForm_eq_zero_eq_top`, `finsler_iff`, `s_lemma_inhomog_iff`, `s_lemma_homog_iff`, `isGlobalMinOn_inhomogQuad_eq_zero_iff`, `isGlobalMinOn_qq2_iff_of_hasPencilPosDef`, `isGlobalMinOn_qq2Eq_iff`, `isCompact_qq2EqFeasibleSet_iff`, `isCompact_qq2FeasibleSet_iff` |
| [`SingleConstraint.lean`](Papers/arxiv_2107_05816/SingleConstraint.lean) | Sec. 3.1 (Lemma 3.1–Corollary 3.6) | `isGlobalMinOn_qq1_iff`, `isGlobalMinOn_of_isLocalMinOn_qq1`, `isGlobalMinOn_of_isLocalMinOn_qq1Ineq`, `isGlobalMinOn_of_isLocalMinOn_qq2_of_lt`, `isGlobalMinOn_of_isLocalMinOn_rayleighQuotient`, `isGlobalMinOn_of_isLocalMinOn_tlsObj`, `isGlobalMinOn_of_isLocalMinOn_tlsPrimal` |
| [`LICQAndNecessary.lean`](Papers/arxiv_2107_05816/LICQAndNecessary.lean) | Sec. 3.2 & 4.1 (Lemma 3.7, Theorem 3.8, Theorem 4.1, Theorem 4.2) | `exists_quadForm_sub_neg_and_pos`, `isGlobalMinOn_of_isLocalMinOn_qq2_of_not_hasLICQ`, `hasLICQ_of_isLocalNonGlobalMinOn_qq2`, `exists_kkt_strictComplementarity_of_isLocalNonGlobalMinOn_qq2`, `exists_kkt_unique_negEigenvalue_of_isLocalNonGlobalMinOn_qq2`, `exists_kkt_atMostOne_negEigenvalue_of_isLocalMinOn_qq2` |
| [`StrictLocalCurve.lean`](Papers/arxiv_2107_05816/StrictLocalCurve.lean) | Sec. 4.2 Cases (b)–(c) (Theorem 4.3) | `not_isLocalMinOn_of_tangent_null_eigenvector_zero`, `not_isLocalMinOn_of_tangent_null_eigenvector_ne_zero` |
| [`StrictLocalMinimizers.lean`](Papers/arxiv_2107_05816/StrictLocalMinimizers.lean) | Sec. 4.2 (Theorem 4.3, Corollary 4.4) | `isStrictLocalNonGlobalMinOn_qq2_iff`, `not_isStrictLocalMinOn_qq2_iff_of_kkt`, `not_isStrictLocalMinOn_qq2_iff`, `exists_qq2_strictLocalNonGlobalMin_witness_fin_three` |
| [`Applications.lean`](Papers/arxiv_2107_05816/Applications.lean) | Sec. 4.3 Theorem 4.5 `(TRS)` & Sec. 5 Conjectures 1, 2 | `isStrictLocalNonGlobalMinOn_of_isLocalNonGlobalMinOn_trs`, `isLocalNonGlobalMinOn_trs_iff`, `exists_trs_localNonGlobalMin_witness_fin_two`, `conjecture55_atMostFour_strictLocalNonGlobalMin`, `conjecture58_nonStrict_localNonGlobalMin_sufficient`, `conjecture58_literal_false_fin_three` |
| [`ApplicationsETLS.lean`](Papers/arxiv_2107_05816/ApplicationsETLS.lean) | Sec. 4.3 (Beck et al. regularity condition, Lemma 4.6, Theorem 4.7 `(ETLS)`) | `HasBeckConditionETLS`, `beckAugMatrix`, `hasBeckConditionETLS_iff_eigenvalue`, `ne_zero_inr_of_isLocalMinOn_etlsHomog`, `isStrictLocalNonGlobalMinOn_etls_iff_charnesCooper`, `isStrictLocalNonGlobalMinOn_etls_iff`, `exists_etls_strictLocalNonGlobalMin_witness_fin_two` |
| [`DiscussionTRSAndGCDT.lean`](Papers/arxiv_2107_05816/DiscussionTRSAndGCDT.lean) | Sec. 5 (Theorem 5.1, Observation 1, Example 1) | `trs_homog_strictGlobalMin_not_ssoc_iff`, `gcdtProgram`, `exCdt_strictLocalNonGlobalMin`, `exCdt_licq_kkt_not_ssoc`, `obs52_gcdt_strictLocalNonGlobalMin_not_ssoc` |
| [`DiscussionExamples.lean`](Papers/arxiv_2107_05816/DiscussionExamples.lean) | Sec. 5 (Example 2) | `ex54_decimal_typo_infeasible`, `ex54_qq2_not_localNonGlobalMin_branchI`, `ex54_equality_globalMin`, `ex54_perturbed_qq2_globalMin`, `ex54_equality_four_strictLocalNonGlobalMin`, `ex54_perturbed_qq2_four_strictLocalNonGlobalMin` |
| [`DiscussionExample57.lean`](Papers/arxiv_2107_05816/DiscussionExample57.lean) | Sec. 5 (Observation 2, Example 3) | `ex57_eqFeasibleSet_eq_union`, `ex57_c1_inter_c2`, `ex57_c2_strictMono_abs`, `ex57_c2_max`, `ex57_eq_globalMin`, `ex57_globalMin`, `ex57_eq_c1_localNonGlobalMin_nonStrict`, `ex57_c1_localNonGlobalMin_nonStrict`, `ex57_eq_infinite_localNonGlobalMin`, `ex57_infinite_localNonGlobalMin`, `obs56_qq2_nonStrict_and_infinite_localNonGlobalMin` |

## Verification

```bash
lake build --no-ansi -q \
  PaperLib.Optimization.Conic.FinslerMore \
  PaperLib.Optimization.Conic.BrickmanPolyak \
  PaperLib.Optimization.Conic.HomogQCQPConjectures \
  Papers.arxiv_2107_05816
lake exe runLinter --no-build \
  PaperLib.Optimization.Conic.FinslerMore \
  PaperLib.Optimization.Conic.BrickmanPolyak \
  PaperLib.Optimization.Conic.HomogQCQPConjectures \
  Papers.arxiv_2107_05816
lake env .lake/build/bin/module-system \
  PaperLib.Optimization.Conic.FinslerMore \
  PaperLib.Optimization.Conic.BrickmanPolyak \
  PaperLib.Optimization.Conic.HomogQCQPConjectures \
  Papers.arxiv_2107_05816
```

## Formalization Notes

Formalization notes recording discrepancies between compiled statements in `HCDT_20200429.tex` (`arXiv:2107.05816v2`) and the verified mathematical claims.

### 1. Example 1 (`HCDT_20200429.tex:1234`)

- **Compiled claim**: For `q₀(x) := x₁² + 2 x₁ - 10 (x₃ + 1/4)²` and `x* = (-1, 0, 0)ᵀ`, the displayed comparison writes `q₀(x*) = -1 > -45/8 = q₀((0, 0, -1)ᵀ)`.
- **Discrepancy**: Evaluating `q₀` at `x* = (-1, 0, 0)ᵀ` gives `(-1)² + 2(-1) - 10(1/4)² = -13/8` rather than `-1` (the constant `-5/8` was omitted at `x*`). The strict inequality `-13/8 > -45/8` and strict local non-global minimality of `x*` still hold.
- **Verified witness & repair**: [`exCdt_strictLocalNonGlobalMin`](Papers/arxiv_2107_05816/DiscussionTRSAndGCDT.lean) proves `exCdtObj exCdtStar = -13 / 8` (distinct from `-1`), `exCdtObj !₂[0, 0, -1] = -45 / 8`, and `IsStrictLocalNonGlobalMinOn exCdtObj exCdtFeasibleSet exCdtStar`, and [`exCdt_licq_kkt_not_ssoc`](Papers/arxiv_2107_05816/DiscussionTRSAndGCDT.lean) verifies LICQ, unique KKT multipliers `(0, 5)`, and failure of strict complementarity and SSOC.

### 2. Example 2 (`HCDT_20200429.tex:1263-1279`)

- **Compiled claim**: Presenting the displayed problem in Example 2 as an instance of `(QQ2)` with `q₀(x) = x₁ x₂ + 3 x₂ x₃`, `x₁² + x₂² + x₃² = 1`, and `-20 x₁² + 10 x₃² = 1`, the text states that `±x^I(t₁)` and `±x^{II}(t₂)` are all four strict local non-global minimizers and `x^{II}(t₃)` is the global minimizer with `t₁ = -0.6640`, `t₂ = -0.3394`, `t₃ = 0.3611`.
- **Discrepancies**:
  1. At `t₁ = -0.6640`, `0.9 - 3 t₁² = -0.422688 < 0`, so `x^I(t₁)` does not have a real second coordinate; `t₁ = -0.6640` is a decimal-point slip for the root `t₁* ∈ (-0.07, -0.06)` (`t₁* ≈ -0.06636`) of `(9 - 60 t²) √(0.1 + 2 t²) + 45 t - 360 t³ = 0`.
  2. When interpreted literally as an instance of `(QQ2)` with the inequality constraint `-20 x₁² + 10 x₃² ≤ 1` (`qq2FeasibleSet ex54A₁ ex54A₂`), **no** feasible point with `0 < x₂` and `0 < x₃` (including `±x^I(t₁*)`) can be a local non-global minimizer of `q₀`, because KKT stationarity forces a strictly negative multiplier `β < 0` on the inequality constraint, contradicting strict complementarity (`β > 0`).
- **Verified counterexamples & repairs**:
  - [`ex54_decimal_typo_infeasible`](Papers/arxiv_2107_05816/DiscussionExamples.lean) proves `9 / 10 - 3 * (-0.6640 : ℝ) ^ 2 < 0`.
  - [`ex54_qq2_not_localNonGlobalMin_branchI`](Papers/arxiv_2107_05816/DiscussionExamples.lean) proves that for every `x` with `0 < x 1` and `0 < x 2`, `¬ IsLocalNonGlobalMinOn (quadForm ex54A₀) (qq2FeasibleSet ex54A₁ ex54A₂) x`.
  - [`ex54_equality_globalMin`](Papers/arxiv_2107_05816/DiscussionExamples.lean) and [`ex54_perturbed_qq2_globalMin`](Papers/arxiv_2107_05816/DiscussionExamples.lean) prove that `±x^{II}(t₃*)` (`t₃* ∈ (0.360, 0.362)`, `t₃* ≈ 0.3611`) are the unique global minimizers on both `qq2EqFeasibleSet ex54A₁ ex54A₂` and `qq2FeasibleSet ex54A₁ ex54A₂`.
  - [`ex54_equality_four_strictLocalNonGlobalMin`](Papers/arxiv_2107_05816/DiscussionExamples.lean) proves both existence and exhaustiveness of the four strict local non-global minimizers `±x^I(t₁*)`, `±x^{II}(t₂*)` (`t₁* ∈ (-0.07, -0.06)`, `t₂* ∈ (-0.342, -0.338)`) on `qq2EqFeasibleSet ex54A₁ ex54A₂`.
  - [`ex54_perturbed_qq2_four_strictLocalNonGlobalMin`](Papers/arxiv_2107_05816/DiscussionExamples.lean) shows that shifting the objective by `-(1 / 2) • ex54A₂` (`ex54A₀' = ex54A₀ - (1 / 2) • ex54A₂`, which preserves objective differences on `q₂(x) = 1` and shifts `β` by `+1 / 2 > 0`) gives a genuine `(QQ2)` instance satisfying `(C1)`–`(C2)` whose exact set of local (and strict local) non-global minimizers consists of those four points.

### 3. Conjecture 2 (`HCDT_20200429.tex:1312-1318`)

- **Compiled claim**: Conjecture 2 asserts that a feasible point `x*` of `(QQ2)` is a non-strict local non-global minimizer whenever:
  - `(i)` there exist `α ∈ ℝ` and `β > 0` satisfying Eqs. (2.2)–(2.4) (`(A₀ + α A₁ + β A₂) x* = 0`, `q₁(x*) = 1`, `q₂(x*) = 1`) and Eq. (2.16) (the second-order necessary condition of Lemma 2.8 on the tangent subspace `{v | vᵀ A₁ x* = 0 ∧ vᵀ A₂ x* = 0}`); and
  - `(ii)` there exists a nonzero vector `v̄` satisfying Eqs. (4.9)–(4.11) (`v̄ᵀ A₁ x* = 0`, `v̄ᵀ A₂ x* = 0`, `v̄ᵀ (A₀ + α A₁ + β A₂) v̄ = 0`, `v̄ᵀ (A₂ - A₁) v̄ = 0`).
- **Discrepancy**: The literal statement omits the Lagrangian Hessian indefiniteness condition `A₀ + α A₁ + β A₂ ⋡ 0` (`¬ (A₀ + α • A₁ + β • A₂).PosSemidef`). Note that Eqs. (2.2)–(2.4) in Theorem 2.5 (`HCDT_20200429.tex:210-212`) do not include the fourth, unnumbered display line `A₀ + α A₁ + β A₂ ⪰ 0` (`HCDT_20200429.tex:213`). Without `A₀ + α A₁ + β A₂ ⋡ 0`, the literal hypotheses allow `A₀ + α A₁ + β A₂ = 0 ⪰ 0`, in which case `x*` is a **global** minimizer (`IsMinOn`) by Polyak's sufficient condition (Theorem 2.5) and therefore cannot be a local non-global minimizer, even when `n ≥ 3`, Polyak's `(C1)`–`(C2)` hold, and LICQ holds at `x*`.
- **Verified counterexamples & repair**:
  - [`conjecture58_literal_false_fin_three`](Papers/arxiv_2107_05816/Applications.lean) constructs the explicit `Fin 3` instance `A₁ = 1`, `A₂ = !![1, 0, 1; 0, 1, 0; 1, 0, 0]`, `A₀ = -A₂`, `x* = !₂[1, 0, 0]`, `(α, β) = (0, 1)`, `v̄ = !₂[0, 1, 0]`, verifying `(C1)`–`(C2)` (with Slater point `!₂[0, 0, 1]`), LICQ, `β > 0`, `(i)`, and `(ii)`, while proving `IsMinOn` and `¬ IsLocalNonGlobalMinOn`.
  - [`Matrix.not_nonStrictLocalNonGlobalMin_without_not_posSemidef_fin_three`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Conic/HomogQCQPConjectures.lean) refutes the universe-polymorphic literal conjecture statement (without `¬ (A₀ + α • A₁ + β • A₂).PosSemidef`) via the same `Fin 3` counterexample.
  - [`Matrix.NonStrictLocalNonGlobalMinHomogQCQPConjecture`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Conic/HomogQCQPConjectures.lean) and [`conjecture58_nonStrict_localNonGlobalMin_sufficient`](Papers/arxiv_2107_05816/Applications.lean) include `¬ (A₀ + α • A₁ + β • A₂).PosSemidef` to state the repaired conjecture faithfully.
