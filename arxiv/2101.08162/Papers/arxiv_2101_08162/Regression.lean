module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Clark, Alex Gonye, Steven J Miller,
   "Lessons from the German Tank Problem", arXiv:2101.08162 (v2),
   https://arxiv.org/abs/2101.08162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import «Papers».arxiv_2101_08162.KnownMinimum
public import «Papers».arxiv_2101_08162.UnknownMinimum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Regression and Functional Form Analysis for the German Tank Problem

This module formalizes Appendix A (``) of Clark, Gonye, and Miller,
*Lessons from the German Tank Problem* (`arXiv:2101.08162v2`), connecting the combinatorial
German Tank Problem formulas to ordinary least squares (OLS), forward vs. inverse regression,
log-linearization, and asymptotic functional-form identification.

## Main declarations

- `Papers.arxiv_2101_08162.olsErrorSum`: Sum of squared residuals
  $E(a, b) = \sum_{i} (y_i - (a x_i + b))^2$ with partial derivatives `olsErrorSum_deriv_a`
  and `olsErrorSum_deriv_b`, normal-equation equivalence
  `olsGramMatrix_mulVec_eq_iff_deriv_eq_zero`, and `olsErrorSum_eq_olsObjective`.
- `Papers.arxiv_2101_08162.olsGramMatrix`, `det_olsGramMatrix_pos_iff`, and
  `general_linear_basis_regression`: The $2 \times 2$ normal-equation Gram matrix, its determinant
  identity $\det G = |\iota|\sum x_i^2 - (\sum x_i)^2 = |\iota|^2 \mathrm{Var}(x) =
  \frac{1}{2}\sum_{i,j}(x_i - x_j)^2$, invertibility iff at least two $x_i$ differ, closed-form
  matrix-inverse solution `inv_olsGramMatrix_mulVec_eq`, and multivariate basis-function OLS.
- `Papers.arxiv_2101_08162.knownMinExpectedMax_linear_in_N`,
  `group_averaged_ols_recovers_estimator`, and `group_averaged_ols_witness`: Forward regression
  $\mathbb{E}[M \mid N, k] = \frac{k}{k + 1}N + \frac{k}{k + 1}$ and recovery of slope
  $1 + 1/k$ and intercept $-1$ from group-averaged expectations.
- `Papers.arxiv_2101_08162.log_gtp_functional_form`, `log_gtp_functional_form_exp`,
  `abs_log_one_add_div_sub_le`, and `log_slope_sub_one_eq`: Log-linearization of
  $N = C m^a (1 + b/k)$ (and $C = e^c$), the $O(k^{-2})$ approximation
  $\log(1 + b/k) \approx b/k$, and $\log(a(k) - 1) = -\log k$.
- `Papers.arxiv_2101_08162.erratum_term2_sign_discrepancy`,
  `erratum_fig_lsfkis5_caption_slope`, and `erratum_fig_avekNm_caption_slope`: Counterexamples
  documenting three typographical discrepancies in `GTPv10.tex` (`README.md#formalization-notes`).

## Source correspondence

- `GTPv10.tex`: Appendix A (``, lines
  497–586), Subsections A.1–A.4.

## Formalization Notes

See `README.md#formalization-notes` for three typographical discrepancies in `GTPv10.tex`
(line 455 sign in $T_2 = T_{21} + T_{22}$, line 554 figure caption `.883` for $5/6$, and line 563
figure caption `1.5` for $2$ when $k = 1$), each verified by a counterexample below.
-/

public section

namespace Papers.arxiv_2101_08162

open Finset Matrix ProbabilityTheory

/-! ### Ordinary least squares theory and $2 \times 2$ normal equations (Subsection A.1) -/

section OLS

variable {ι : Type*} [Fintype ι]

/-- Sum of squared residuals $E(a, b) = \sum_{i \in \iota} (y_i - (a x_i + b))^2$ from
Subsection A.1 (`GTPv10.tex:509`). -/
@[expose] def olsErrorSum (x y : ι → ℝ) (a b : ℝ) : ℝ :=
  ∑ i : ι, (y i - (a * x i + b)) ^ 2

lemma olsErrorSum_def (x y : ι → ℝ) (a b : ℝ) :
    olsErrorSum x y a b = ∑ i : ι, (y i - (a * x i + b)) ^ 2 := rfl

/-- At `(olsSlope x y, olsIntercept x y)`, `olsErrorSum` coincides with
`ProbabilityTheory.olsRSS x y`. -/
theorem olsErrorSum_eq_olsRSS (x y : ι → ℝ) :
    olsErrorSum x y (olsSlope x y) (olsIntercept x y) = olsRSS x y := by
  rw [olsErrorSum_def, olsRSS_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [olsResidual_apply, olsFitted_apply, olsPredict_apply]
  ring

/-- Partial derivative with respect to slope $a$:
$\frac{\partial E}{\partial a}(a, b) = -2 \sum_{i} x_i (y_i - (a x_i + b))$ (`GTPv10.tex:509`). -/
theorem olsErrorSum_deriv_a (x y : ι → ℝ) (a b : ℝ) :
    HasDerivAt (fun a' ↦ olsErrorSum x y a' b)
      (-2 * ∑ i : ι, x i * (y i - (a * x i + b))) a := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun a' ↦ (y i - (a' * x i + b)) ^ 2)
        (-2 * (x i * (y i - (a * x i + b)))) a := by
    intro i _
    have h1 : HasDerivAt (fun a' ↦ y i - (a' * x i + b)) (-x i) a := by
      simpa using ((hasDerivAt_id a).mul_const (x i) |>.add_const b).const_sub (y i)
    have h2 : HasDerivAt (fun a' ↦ (y i - (a' * x i + b)) ^ 2)
        ((2 : ℝ) * (y i - (a * x i + b)) ^ (2 - 1) * (-x i)) a :=
      HasDerivAt.pow h1 2
    convert h2 using 1
    ring
  have hsum := HasDerivAt.sum hterm
  convert hsum using 1
  · ext a'
    simp [olsErrorSum_def]
  · rw [Finset.mul_sum]

/-- Partial derivative with respect to intercept $b$:
$\frac{\partial E}{\partial b}(a, b) = -2 \sum_{i} (y_i - (a x_i + b))$ (`GTPv10.tex:509`). -/
theorem olsErrorSum_deriv_b (x y : ι → ℝ) (a b : ℝ) :
    HasDerivAt (fun b' ↦ olsErrorSum x y a b')
      (-2 * ∑ i : ι, (y i - (a * x i + b))) b := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun b' ↦ (y i - (a * x i + b')) ^ 2)
        (-2 * (y i - (a * x i + b))) b := by
    intro i _
    have h1 : HasDerivAt (fun b' ↦ y i - (a * x i + b')) (-1) b := by
      simpa using ((hasDerivAt_id b).const_add (a * x i)).const_sub (y i)
    have h2 : HasDerivAt (fun b' ↦ (y i - (a * x i + b')) ^ 2)
        ((2 : ℝ) * (y i - (a * x i + b)) ^ (2 - 1) * (-1)) b :=
      HasDerivAt.pow h1 2
    convert h2 using 1
    ring
  have hsum := HasDerivAt.sum hterm
  convert hsum using 1
  · ext b'
    simp [olsErrorSum_def]
  · rw [Finset.mul_sum]

/-- The $2 \times 2$ normal-equation Gram matrix
$\begin{pmatrix} \sum x_i^2 & \sum x_i \\ \sum x_i & |\iota| \end{pmatrix}$
(`GTPv10.tex:509`). -/
@[expose] def olsGramMatrix (x : ι → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    Fin.cases
      (Fin.cases (∑ i : ι, x i ^ 2) (fun _ ↦ ∑ i : ι, x i) c)
      (fun _ ↦ Fin.cases (∑ i : ι, x i) (fun _ ↦ (Fintype.card ι : ℝ)) c)
      r

lemma olsGramMatrix_def (x : ι → ℝ) :
    olsGramMatrix x =
      Matrix.of fun r c ↦
        Fin.cases
          (Fin.cases (∑ i : ι, x i ^ 2) (fun _ ↦ ∑ i : ι, x i) c)
          (fun _ ↦ Fin.cases (∑ i : ι, x i) (fun _ ↦ (Fintype.card ι : ℝ)) c)
          r := rfl

/-- The right-hand side vector $\begin{pmatrix} \sum x_i y_i \\ \sum y_i \end{pmatrix}$ of the
normal equations (`GTPv10.tex:509`). -/
@[expose] def olsRhsVec (x y : ι → ℝ) : Fin 2 → ℝ :=
  Fin.cases (∑ i : ι, x i * y i) (fun _ ↦ ∑ i : ι, y i)

lemma olsRhsVec_def (x y : ι → ℝ) :
    olsRhsVec x y = Fin.cases (∑ i : ι, x i * y i) (fun _ ↦ ∑ i : ι, y i) := rfl

/-- Equivalence between vanishing partial derivatives
$\frac{\partial E}{\partial a} = \frac{\partial E}{\partial b} = 0$ and the $2 \times 2$
normal-equation system (`GTPv10.tex:509`). -/
theorem olsGramMatrix_mulVec_eq_iff_deriv_eq_zero (x y : ι → ℝ) (a b : ℝ) :
    olsGramMatrix x *ᵥ Fin.cases a (fun _ ↦ b) = olsRhsVec x y ↔
      (deriv (fun a' ↦ olsErrorSum x y a' b) a = 0 ∧
        deriv (fun b' ↦ olsErrorSum x y a b') b = 0) := by
  have hda :
      deriv (fun a' ↦ olsErrorSum x y a' b) a =
        -2 * ∑ i : ι, x i * (y i - (a * x i + b)) :=
    (olsErrorSum_deriv_a x y a b).deriv
  have hdb :
      deriv (fun b' ↦ olsErrorSum x y a b') b =
        -2 * ∑ i : ι, (y i - (a * x i + b)) :=
    (olsErrorSum_deriv_b x y a b).deriv
  have h0 :
      (olsGramMatrix x *ᵥ Fin.cases a (fun _ ↦ b)) 0 =
        a * ∑ i : ι, x i ^ 2 + b * ∑ i : ι, x i := by
    simp only [olsGramMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    change (∑ i : ι, x i ^ 2) * a + (∑ i : ι, x i) * b =
      a * ∑ i : ι, x i ^ 2 + b * ∑ i : ι, x i
    ring
  have h1 :
      (olsGramMatrix x *ᵥ Fin.cases a (fun _ ↦ b)) 1 =
        a * ∑ i : ι, x i + b * (Fintype.card ι : ℝ) := by
    simp only [olsGramMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    change (∑ i : ι, x i) * a + (Fintype.card ι : ℝ) * b =
      a * ∑ i : ι, x i + b * (Fintype.card ι : ℝ)
    ring
  have ha_id :
      (∑ i : ι, x i * (y i - (a * x i + b))) =
        (∑ i : ι, x i * y i) - (a * ∑ i : ι, x i ^ 2 + b * ∑ i : ι, x i) := by
    have ht : ∀ i : ι, x i * (y i - (a * x i + b)) =
        x i * y i - (a * x i ^ 2 + b * x i) := fun i ↦ by ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb_id :
      (∑ i : ι, (y i - (a * x i + b))) =
        (∑ i : ι, y i) - (a * ∑ i : ι, x i + b * (Fintype.card ι : ℝ)) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hda, hdb, funext_iff, Fin.forall_fin_two, h0, h1]
  have hr0 : olsRhsVec x y 0 = ∑ i : ι, x i * y i := rfl
  have hr1 : olsRhsVec x y 1 = ∑ i : ι, y i := rfl
  rw [hr0, hr1, ha_id, hb_id]
  constructor
  · rintro ⟨e0, e1⟩
    constructor <;> linarith
  · rintro ⟨e0, e1⟩
    constructor <;> linarith

/-- Determinant of the $2 \times 2$ Gram matrix:
$\det G = |\iota|\sum x_i^2 - (\sum x_i)^2$. -/
theorem det_olsGramMatrix_eq (x : ι → ℝ) :
    (olsGramMatrix x).det =
      (Fintype.card ι : ℝ) * (∑ i : ι, x i ^ 2) - (∑ i : ι, x i) ^ 2 := by
  rw [olsGramMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.cases_zero, pow_two]
  change (∑ i : ι, x i * x i) * (Fintype.card ι : ℝ) - (∑ i : ι, x i) * (∑ i : ι, x i) =
    (Fintype.card ι : ℝ) * (∑ i : ι, x i * x i) - (∑ i : ι, x i) * (∑ i : ι, x i)
  ring

/-- Connection to sample variance (Footnote 6, `GTPv10.tex:509`):
$\det G = |\iota|^2 \mathrm{sampleVariance}(x)$. -/
theorem det_olsGramMatrix_eq_sq_card_mul_sampleVariance (x : ι → ℝ) :
    (olsGramMatrix x).det = (Fintype.card ι : ℝ) ^ 2 * sampleVariance x := by
  by_cases hcard : (Fintype.card ι : ℝ) = 0
  · have hemp : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hcard)
    simp only [det_olsGramMatrix_eq, Finset.univ_eq_empty, Finset.sum_empty, hcard]
    ring
  · have htss : (Fintype.card ι : ℝ) * sampleVariance x = olsTSS x :=
      (olsTSS_eq_card_mul_sampleVariance x).symm
    have hsq : (Fintype.card ι : ℝ) ^ 2 * sampleVariance x =
        (Fintype.card ι : ℝ) * olsTSS x := by
      calc
        (Fintype.card ι : ℝ) ^ 2 * sampleVariance x =
            (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * sampleVariance x) := by ring
        _ = (Fintype.card ι : ℝ) * olsTSS x := by rw [htss]
    rw [det_olsGramMatrix_eq, hsq, olsTSS_def, sampleMean_def]
    have hsum_sq :
        (∑ i : ι, (x i - (∑ j : ι, x j) / (Fintype.card ι : ℝ)) ^ 2) =
          (∑ i : ι, x i ^ 2) - (∑ i : ι, x i) ^ 2 / (Fintype.card ι : ℝ) := by
      have hexp : ∀ i : ι,
          (x i - (∑ j : ι, x j) / (Fintype.card ι : ℝ)) ^ 2 =
            x i ^ 2 - 2 * ((∑ j : ι, x j) / (Fintype.card ι : ℝ)) * x i +
              ((∑ j : ι, x j) / (Fintype.card ι : ℝ)) ^ 2 := fun i ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard]
      ring
    rw [hsum_sq]
    field_simp [hcard]

/-- Lagrange/pairwise-difference identity for the Gram determinant:
$\det G = \frac{1}{2} \sum_{i, j \in \iota} (x_i - x_j)^2$. -/
theorem det_olsGramMatrix_eq_half_sum_sq_sub (x : ι → ℝ) :
    (olsGramMatrix x).det =
      (2 : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, (x i - x j) ^ 2 := by
  have hexp : ∀ i j : ι, (x i - x j) ^ 2 = x i ^ 2 - 2 * (x i * x j) + x j ^ 2 :=
    fun i j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [det_olsGramMatrix_eq]
  ring

/-- Footnote 6 (`GTPv10.tex:509`): the $2 \times 2$ Gram matrix has strictly positive determinant
(and is thus invertible) if and only if at least two $x_i$'s differ. -/
theorem det_olsGramMatrix_pos_iff (x : ι → ℝ) :
    0 < (olsGramMatrix x).det ↔ ∃ i j : ι, x i ≠ x j := by
  rw [det_olsGramMatrix_eq_half_sum_sq_sub]
  constructor
  · intro hpos
    by_contra hnot
    push Not at hnot
    have hzero : (∑ i : ι, ∑ j : ι, (x i - x j) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hnot i j, sub_self, sq, mul_zero]
    linarith
  · rintro ⟨i₀, j₀, hne⟩
    have hnonneg : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ ∑ j ∈ (Finset.univ : Finset ι), (x i - x j) ^ 2 := fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hpos_i₀ : 0 < ∑ j ∈ (Finset.univ : Finset ι), (x i₀ - x j) ^ 2 := by
      refine Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hsum_pos : 0 < ∑ i : ι, ∑ j : ι, (x i - x j) ^ 2 :=
      Finset.sum_pos' hnonneg ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
    linarith

/-- When at least two $x_i$'s differ, `sampleVariance x > 0`. -/
theorem sampleVariance_pos_of_exists_ne {x : ι → ℝ} (h : ∃ i j : ι, x i ≠ x j) :
    0 < sampleVariance x := by
  have hdet : 0 < (olsGramMatrix x).det := (det_olsGramMatrix_pos_iff x).mpr h
  rw [det_olsGramMatrix_eq_sq_card_mul_sampleVariance] at hdet
  exact pos_of_mul_pos_right hdet (sq_nonneg _)

/-- Normal-equation linear system (`GTPv10.tex:509`): when at least two $x_i$'s differ,
`(olsSlope x y, olsIntercept x y)` satisfies
$G \begin{pmatrix} \widehat{a} \\ \widehat{b} \end{pmatrix} =
\begin{pmatrix} \sum x_i y_i \\ \sum y_i \end{pmatrix}$. -/
theorem olsGramMatrix_mulVec_slope_intercept {x : ι → ℝ} (hx : ∃ i j : ι, x i ≠ x j)
    (y : ι → ℝ) :
    olsGramMatrix x *ᵥ
        Fin.cases (olsSlope x y) (fun _ ↦ olsIntercept x y) =
      olsRhsVec x y := by
  have hvar : 0 < sampleVariance x := sampleVariance_pos_of_exists_ne hx
  have hres_sum : ∑ i : ι, olsResidual x y i = 0 := sum_olsResidual x y
  have hxres_sum : ∑ i : ι, x i * olsResidual x y i = 0 := sum_mul_olsResidual hvar y
  funext r
  match r with
  | 0 =>
    have hlhs :
        (olsGramMatrix x *ᵥ Fin.cases (olsSlope x y) (fun _ ↦ olsIntercept x y)) 0 =
          (∑ i : ι, x i ^ 2) * olsSlope x y + (∑ i : ι, x i) * olsIntercept x y := by
      simp only [olsGramMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply]
      rfl
    have hrhs : olsRhsVec x y 0 = ∑ i : ι, x i * y i := rfl
    rw [hlhs, hrhs]
    have hrew :
        (∑ i : ι, x i * olsResidual x y i) =
          (∑ i : ι, x i * y i) -
            (olsSlope x y * (∑ i : ι, x i ^ 2) + olsIntercept x y * (∑ i : ι, x i)) := by
      simp_rw [olsResidual_apply, olsFitted_apply, olsPredict_apply]
      have hterm : ∀ i : ι,
          x i * (y i - (olsIntercept x y + olsSlope x y * x i)) =
            x i * y i - (olsSlope x y * x i ^ 2 + olsIntercept x y * x i) := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  | 1 =>
    have hlhs :
        (olsGramMatrix x *ᵥ Fin.cases (olsSlope x y) (fun _ ↦ olsIntercept x y)) 1 =
          (∑ i : ι, x i) * olsSlope x y + (Fintype.card ι : ℝ) * olsIntercept x y := by
      simp only [olsGramMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply]
      rfl
    have hrhs : olsRhsVec x y 1 = ∑ i : ι, y i := rfl
    rw [hlhs, hrhs]
    have hrew :
        (∑ i : ι, olsResidual x y i) =
          (∑ i : ι, y i) -
            (olsSlope x y * (∑ i : ι, x i) + olsIntercept x y * (Fintype.card ι : ℝ)) := by
      simp_rw [olsResidual_apply, olsFitted_apply, olsPredict_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring
    linarith

/-- Explicit matrix-inverse solution from Subsection A.1 (`GTPv10.tex:509`):
$\begin{pmatrix} \widehat{a} \\ \widehat{b} \end{pmatrix} =
\begin{pmatrix} \sum x_i^2 & \sum x_i \\ \sum x_i & |\iota| \end{pmatrix}^{-1}
\begin{pmatrix} \sum x_i y_i \\ \sum y_i \end{pmatrix}$. -/
theorem inv_olsGramMatrix_mulVec_eq {x : ι → ℝ} (hx : ∃ i j : ι, x i ≠ x j) (y : ι → ℝ) :
    (olsGramMatrix x)⁻¹ *ᵥ olsRhsVec x y =
      Fin.cases (olsSlope x y) (fun _ ↦ olsIntercept x y) := by
  have hdet_pos : 0 < (olsGramMatrix x).det := (det_olsGramMatrix_pos_iff x).mpr hx
  have hunit : IsUnit (olsGramMatrix x).det := IsUnit.mk0 _ hdet_pos.ne'
  rw [← olsGramMatrix_mulVec_slope_intercept hx y, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- Global optimality of `(olsSlope x y, olsIntercept x y)` for `olsErrorSum x y`
(`GTPv10.tex:509`). -/
theorem olsErrorSum_le {x : ι → ℝ} (hx : ∃ i j : ι, x i ≠ x j) (y : ι → ℝ) (a b : ℝ) :
    olsErrorSum x y (olsSlope x y) (olsIntercept x y) ≤ olsErrorSum x y a b := by
  have hvar : 0 < sampleVariance x := sampleVariance_pos_of_exists_ne hx
  rw [olsErrorSum_eq_olsRSS, olsErrorSum_def]
  have hrew :
      (∑ i : ι, (y i - (a * x i + b)) ^ 2) =
        ∑ i : ι, (y i - (b + a * x i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew]
  exact olsRSS_le_sum_sq_affine hvar y b a

/-- Uniqueness of the least-squares minimizer `(olsSlope x y, olsIntercept x y)` when at least
two $x_i$'s differ (`GTPv10.tex:509`, Footnote 6). -/
theorem olsErrorSum_eq_iff {x : ι → ℝ} (hx : ∃ i j : ι, x i ≠ x j) (y : ι → ℝ) (a b : ℝ) :
    olsErrorSum x y (olsSlope x y) (olsIntercept x y) = olsErrorSum x y a b ↔
      a = olsSlope x y ∧ b = olsIntercept x y := by
  have hvar : 0 < sampleVariance x := sampleVariance_pos_of_exists_ne hx
  rw [olsErrorSum_eq_olsRSS, olsErrorSum_def]
  have hrew :
      (∑ i : ι, (y i - (a * x i + b)) ^ 2) =
        ∑ i : ι, (y i - (b + a * x i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, olsRSS_eq_sum_sq_affine_iff hvar y b a]
  tauto

/-- `olsErrorSum x y a b` coincides with `ProbabilityTheory.olsObjective` on
`designMatrixTwo x (fun _ ↦ 1)`. -/
theorem olsErrorSum_eq_olsObjective (x y : ι → ℝ) (a b : ℝ) :
    olsErrorSum x y a b =
      olsObjective (designMatrixTwo x (fun _ ↦ 1)) y (Fin.cases a (fun _ ↦ b)) := by
  rw [olsErrorSum_def, olsObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [designMatrixTwo_mulVec]
  simp only [Fin.cases_zero]
  change (y i - (a * x i + b)) ^ 2 =
    (y i - (a * x i + Fin.cases a (fun _ ↦ b) (Fin.succ 0) * 1)) ^ 2
  rw [Fin.cases_succ, mul_one]

/-- General linear basis regression $y = a_1 f_1(x) + \cdots + a_\ell f_\ell(x)$
(`GTPv10.tex:509`): when the design matrix $X_{i, j} = f_j(x_i)$ has invertible Gram matrix
$X^{\mathsf{T}} X$, `ProbabilityTheory.multipleOlsEstimate X y` is the unique global
minimizer of the sum of squared residuals $\sum_i (y_i - \sum_j \beta_j f_j(x_i))^2$. -/
theorem general_linear_basis_regression {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : κ → ℝ → ℝ) (x y : ι → ℝ)
    (hX : IsUnit (gramMatrix (Matrix.of fun i j ↦ f j (x i))).det) (β : κ → ℝ) :
    IsMinOn (fun β' ↦ ∑ i : ι, (y i - ∑ j : κ, β' j * f j (x i)) ^ 2) Set.univ β ↔
      β = multipleOlsEstimate (Matrix.of fun i j ↦ f j (x i)) y := by
  have hobj : (fun β' : κ → ℝ ↦ ∑ i : ι, (y i - ∑ j : κ, β' j * f j (x i)) ^ 2) =
      olsObjective (Matrix.of fun i j ↦ f j (x i)) y := by
    ext β'
    rw [olsObjective_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hobj]
  exact isMinOn_olsObjective_iff_eq_multipleOlsEstimate hX y β

end OLS

/-! ### Forward regression and group-averaged regression recovery (Subsections A.2–A.3) -/

/-- Exact linear dependence of $\mathbb{E}[M \mid N, k]$ on $N$ for fixed $k$
(`GTPv10.tex:544–557`):
$\mathbb{E}[M \mid N, k] = \frac{k}{k + 1} N + \frac{k}{k + 1}$. -/
theorem knownMinExpectedMax_linear_in_N {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    knownMinExpectedMax N k =
      ((k : ℝ) / ((k : ℝ) + 1)) * (N : ℝ) + ((k : ℝ) / ((k : ℝ) + 1)) := by
  rw [knownMinExpectedMax_eq hk hkN]
  ring

/-- Specialization for $k = 1$ (``, `GTPv10.tex:548`):
$\mathbb{E}[M \mid N, 1] = \frac{1}{2} N + \frac{1}{2}$. -/
theorem knownMinExpectedMax_k_one {N : ℕ} (hN : 1 ≤ N) :
    knownMinExpectedMax N 1 = (1 / 2 : ℝ) * (N : ℝ) + (1 / 2 : ℝ) := by
  rw [knownMinExpectedMax_linear_in_N le_rfl hN]
  norm_num

/-- Specialization for $k = 5$ (``, `GTPv10.tex:554`):
$\mathbb{E}[M \mid N, 5] = \frac{5}{6} N + \frac{5}{6}$. -/
theorem knownMinExpectedMax_k_five {N : ℕ} (hN : 5 ≤ N) :
    knownMinExpectedMax N 5 = (5 / 6 : ℝ) * (N : ℝ) + (5 / 6 : ℝ) := by
  rw [knownMinExpectedMax_linear_in_N (by omega) hN]
  norm_num

/-- Group-averaged regression recovery (`GTPv10.tex:559`): if we regress true tank counts
$y_j = N_j$ against group-averaged expected maxima $x_j = \mathbb{E}[M \mid N_j, k]$ across
distinct population sizes $N_j \ge k$, ordinary least squares recovers the exact theoretical
slope $1 + 1/k$ and intercept $-1$. -/
theorem group_averaged_ols_recovers_estimator {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    (N : ι → ℕ) (hNk : ∀ i : ι, k ≤ N i) (hdistinct : ∃ i j : ι, N i ≠ N j) :
    let x : ι → ℝ := fun i ↦ knownMinExpectedMax (N i) k
    let y : ι → ℝ := fun i ↦ (N i : ℝ)
    olsSlope x y = 1 + 1 / (k : ℝ) ∧ olsIntercept x y = -1 := by
  intro x y
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrel : ∀ i : ι, y i = (-1 : ℝ) + (1 + 1 / (k : ℝ)) * x i := by
    intro i
    dsimp only [x, y]
    have hinv := nat_eq_knownMinExpectedMax_mul hk (hNk i)
    linarith
  have hx_ne : ∃ i j : ι, x i ≠ x j := by
    rcases hdistinct with ⟨i, j, hij⟩
    refine ⟨i, j, fun hxeq ↦ hij ?_⟩
    have hy_eq : y i = y j := by rw [hrel i, hrel j, hxeq]
    exact Nat.cast_injective hy_eq
  have hzero : olsErrorSum x y (1 + 1 / (k : ℝ)) (-1) = 0 := by
    rw [olsErrorSum_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hrel i]
    ring
  have hnonneg : 0 ≤ olsErrorSum x y (olsSlope x y) (olsIntercept x y) := by
    rw [olsErrorSum_def]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hle := olsErrorSum_le hx_ne y (1 + 1 / (k : ℝ)) (-1)
  have heq :
      olsErrorSum x y (olsSlope x y) (olsIntercept x y) =
        olsErrorSum x y (1 + 1 / (k : ℝ)) (-1) := by
    linarith
  obtain ⟨ha, hb⟩ := (olsErrorSum_eq_iff hx_ne y (1 + 1 / (k : ℝ)) (-1)).mp heq
  exact ⟨ha.symm, hb.symm⟩

/-! ### Log-linearization and functional form identification (Subsection A.4) -/

/-- Non-degenerate witness for `group_averaged_ols_recovers_estimator` with `k = 2` and
population sizes `N = ![3, 5, 7]`. -/
theorem group_averaged_ols_witness :
    let N : Fin 3 → ℕ := ![3, 5, 7]
    let x : Fin 3 → ℝ := fun i ↦ knownMinExpectedMax (N i) 2
    let y : Fin 3 → ℝ := fun i ↦ (N i : ℝ)
    olsSlope x y = (3 / 2 : ℝ) ∧ olsIntercept x y = -1 := by
  intro N x y
  have hNk : ∀ i : Fin 3, 2 ≤ N i := fun i ↦ by fin_cases i <;> decide
  have hdist : ∃ i j : Fin 3, N i ≠ N j := ⟨0, 1, by decide⟩
  have h := group_averaged_ols_recovers_estimator (by omega) N hNk hdist
  have h12 : (1 : ℝ) + 1 / ((2 : ℕ) : ℝ) = (3 / 2 : ℝ) := by norm_num
  rw [h12] at h
  exact h

/-- Power-law log-linearization from Subsection A.1 (`GTPv10.tex:513`):
for $B > 0$ and $D > 0$, $\log(B D^a) = a \log D + \log B$. -/
theorem log_power_law_eq {B D : ℝ} (hB : 0 < B) (hD : 0 < D) (a : ℝ) :
    Real.log (B * D ^ a) = a * Real.log D + Real.log B := by
  rw [Real.log_mul hB.ne' (Real.rpow_pos_of_pos hD a).ne', Real.log_rpow hD]
  ring

/-- Log-linearization of the candidate functional form $N = C m^a (1 + b/k)$ from
Subsection A.4 (`GTPv10.tex:571`):
$\log\left(C m^a \left(1 + \frac{b}{k}\right)\right) =
\log C + a \log m + \log\left(1 + \frac{b}{k}\right)$. -/
theorem log_gtp_functional_form {C m b k : ℝ} (hC : 0 < C) (hm : 0 < m)
    (hbk : 0 < 1 + b / k) (a : ℝ) :
    Real.log (C * m ^ a * (1 + b / k)) =
      Real.log C + a * Real.log m + Real.log (1 + b / k) := by
  have hma : 0 < m ^ a := Real.rpow_pos_of_pos hm a
  rw [Real.log_mul (mul_pos hC hma).ne' hbk.ne', Real.log_mul hC.ne' hma.ne',
    Real.log_rpow hm]

/-- Substitution $C = e^c$ in `log_gtp_functional_form` (`GTPv10.tex:571`):
$\log\left(e^c m^a \left(1 + \frac{b}{k}\right)\right) =
c + a \log m + \log\left(1 + \frac{b}{k}\right)$. -/
theorem log_gtp_functional_form_exp {c m b k : ℝ} (hm : 0 < m)
    (hbk : 0 < 1 + b / k) (a : ℝ) :
    Real.log (Real.exp c * m ^ a * (1 + b / k)) =
      c + a * Real.log m + Real.log (1 + b / k) := by
  rw [log_gtp_functional_form (Real.exp_pos c) hm hbk a, Real.log_exp]

/-- First-order approximation $\log(1 + b/k) \approx b/k$ from Subsection A.4
(`GTPv10.tex:571`): for $0 \le b$ and $0 < k$,
$\left|\log\left(1 + \frac{b}{k}\right) - \frac{b}{k}\right| \le \frac{b^2}{k^2}$. -/
theorem abs_log_one_add_div_sub_le {b k : ℝ} (hb : 0 ≤ b) (hk : 0 < k) :
    |Real.log (1 + b / k) - b / k| ≤ (b / k) ^ 2 := by
  set u : ℝ := b / k
  have hu : 0 ≤ u := div_nonneg hb hk.le
  have h1u : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) ≤ u := by
    have h := Real.log_le_sub_one_of_pos h1u
    linarith
  have hlo : u - u ^ 2 ≤ Real.log (1 + u) := by
    have h := Real.one_sub_inv_le_log_of_pos h1u
    have halg : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [← sub_nonneg]
      have hpos1 : (1 + u) ≠ 0 := h1u.ne'
      have hid : 1 - (1 + u)⁻¹ - (u - u ^ 2) = u ^ 3 / (1 + u) := by
        field_simp [hpos1]
        ring
      rw [hid]
      exact div_nonneg (pow_nonneg hu 3) h1u.le
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Slope decomposition identity from Subsection A.4 (`GTPv10.tex:580`):
for $k > 0$ and $a(k) = 1 + \frac{1}{k}$, $\log(a(k) - 1) = -\log k$. -/
theorem log_slope_sub_one_eq {k : ℝ} (hk : 0 < k) :
    Real.log ((1 + 1 / k) - 1) = -Real.log k := by
  have hsub : (1 + 1 / k) - 1 = 1 / k := by ring
  rw [hsub, Real.log_div one_ne_zero hk.ne', Real.log_one, zero_sub]

/-! ### Compiling counterexamples for source discrepancies (`README.md#formalization-notes`) -/

/-- Counterexample for `GTPv10.tex` line 455: for $N = 3, k = 2$ (say $N_1 = 1, N_2 = 3$),
$T_2 = T_1 - \mathbb{E}[S] = T_{21} - T_{22} = 5/3$, whereas $T_{21} + T_{22} = 11/3 \ne 5/3$. -/
theorem erratum_term2_sign_discrepancy :
    let N := 3
    let k := 2
    unknownMinTerm1 N k - unknownMinExpectedSpread 1 3 k = (5 / 3 : ℝ) ∧
      unknownMinTerm21 N k - unknownMinTerm22 N k = (5 / 3 : ℝ) ∧
      unknownMinTerm21 N k + unknownMinTerm22 N k ≠
        unknownMinTerm21 N k - unknownMinTerm22 N k := by
  intro N k
  dsimp only [N, k]
  have hT1 : unknownMinTerm1 3 2 = (3 : ℝ) := by
    rw [unknownMinTerm1_eq (by omega) (by omega)]
    norm_num
  have hES : unknownMinExpectedSpread 1 3 2 = (4 / 3 : ℝ) := by
    rw [unknownMinExpectedSpread_eq (by omega) (by decide),
      show ((3 : ℤ) - 1 + 1).toNat = 3 by decide]
    norm_num
  have h21 : unknownMinTerm21 3 2 = (8 / 3 : ℝ) := by
    rw [unknownMinTerm21_eq (by omega) (by omega)]
    norm_num
  have h22 : unknownMinTerm22 3 2 = (1 : ℝ) := by
    rw [unknownMinTerm22_eq (by omega) (by omega)]
    norm_num
  rw [hT1, hES, h21, h22]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Counterexample for `GTPv10.tex` line 554 (`` caption): for $k = 5$,
$\mathbb{E}[M \mid N, 5] = \frac{5}{6}N + \frac{5}{6}$, whose slope $5/6 \ne 0.883$
(at $N = 5$, $\mathbb{E}[M \mid 5, 5] = 5 \ne 0.883 \cdot 5 + 0.883 = 5.298$). -/
theorem erratum_fig_lsfkis5_caption_slope :
    knownMinExpectedMax 5 5 = (5 : ℝ) ∧
      knownMinExpectedMax 5 5 ≠ (0.883 : ℝ) * 5 + 0.883 := by
  rw [knownMinExpectedMax_k_five le_rfl]
  constructor <;> norm_num

/-- Counterexample for `GTPv10.tex` line 563 (`` caption): for fixed $k = 1$,
$\widehat{N}(m, 1) = 2m - 1$, whereas $1.5 m - 1$ is the estimator for $k = 2$
(at $m = 10$, $\widehat{N}(10, 1) = 19 \ne 1.5 \cdot 10 - 1 = 14$). -/
theorem erratum_fig_avekNm_caption_slope :
    knownMinEstimate 10 1 = 19 ∧
      knownMinEstimate 10 1 ≠ (1.5 : ℝ) * 10 - 1 := by
  rw [knownMinEstimate_one]
  constructor <;> norm_num

end Papers.arxiv_2101_08162
