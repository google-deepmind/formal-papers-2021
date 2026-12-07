module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Mohr, Yuji Nakatsukasa, Carolina
   Urzúa-Torres, "Full operator preconditioning and the accuracy of solving linear systems",
   arXiv:2105.07963v1, https://arxiv.org/abs/2105.07963v1, DOI:
   https://doi.org/10.1093/imanum/drad104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07963.HermiteBasis
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourth-Order Weak Forms and Four-Fold Integration Preconditioner (Section 5.1–5.2)

Formalization of the fourth-order weak formulation and continuous boundary-corrected four-fold
integration preconditioner `R : L²(-1, 1) →L[ℝ] H²₀(-1, 1)` from Section 5.1–5.2 of
Mohr, Nakatsukasa, and Urzúa-Torres, *Full operator preconditioning and the accuracy of solving
linear systems* (`arXiv:2105.07963v1`, `main_plain.tex`, lines
1366–1598):

1. **Weak fourth-order formulation & biharmonic coercivity (Sec. 5.1, `eq:pdefourth`)**:
   Weak bilinear form `fourthOrderWeakForm` with integration-by-parts equivalence
   `fourthOrderWeakForm_eq_integral_diffOp` (`(w, L u)_{L²}`), biharmonic form
   `biharmonicWeakForm`, 1D Poincaré inequality
   `norm_value_sq_le_four_mul_norm_gradient_sq_of_intervalTrace_zero`, and `H²₀(-1, 1)`
   coercivity `biharmonicWeakForm_coercive` (`(1 / 21) * ‖u‖² ≤ a₁(u, u)`).
2. **Continuous four-fold integration preconditioner `R` & FOP endomorphism bounds (Sec. 5.2,
   `eq:label-conforming-condition`–`eq:condFop2`)**:
   Boundary-conforming four-fold primitive `fourFoldRaw` (`fourFoldRaw_boundary_values`),
   continuous linear operator `fourFoldPrecondL : L2Ioo →L[ℝ] H20Ioo`, double
   integration-by-parts identity `biharmonicWeakForm_fourFoldPrecondL`
   (`a₁(w, R v) = ⟪w, v⟫_{L²}`), FOP-transformed Hermite basis `hermiteTransformedBasisH20`, and
   right/left endomorphism coercivity/continuity bounds `biharmonic_fop_endomorphism_right`
   (`eq:condFop1`) and `biharmonic_fop_endomorphism_left` (`eq:condFop2`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2105_07963`:
* `biharmonicWeakForm`, `fourthOrderWeakForm`, `fourthOrderWeakForm_zero_coeffs`,
  `fourthOrderWeakForm_eq_integral_diffOp`,
  `norm_value_sq_le_four_mul_norm_gradient_sq_of_intervalTrace_zero`,
  `biharmonicWeakForm_coercive`.
* `iterInt1`, `iterInt2`, `iterInt3`, `iterInt4`, `fourFoldC2`, `fourFoldC3`,
  `fourFoldRaw`, `fourFoldDeriv1`, `fourFoldDeriv2`, `fourFoldDeriv3`,
  `fourFoldRaw_boundary_values`, `fourFoldH2`, `fourFoldPrecondL`,
  `biharmonicWeakForm_fourFoldPrecondL`, `hermiteTransformedBasisH20`,
  `biharmonicWeakForm_hermiteTransformedBasisH20`, `biharmonic_fop_endomorphism_right`,
  `biharmonic_fop_endomorphism_left`.

## Source correspondence

`main_plain.tex`, Section 5 (``):
* Sec. 5.1 (``, ``):
  `biharmonicWeakForm`, `fourthOrderWeakForm`, `fourthOrderWeakForm_eq_integral_diffOp`,
  `biharmonicWeakForm_coercive`.
* Sec. 5.2 (``, ``–
  ``): `fourFoldRaw`, `fourFoldPrecondL`,
  `biharmonicWeakForm_fourFoldPrecondL`, `hermiteTransformedBasisH20`,
  `biharmonic_fop_endomorphism_right`, `biharmonic_fop_endomorphism_left`.

## Formalization Notes

See `Papers/arxiv_2105_07963/FEM.lean` and `Papers/arxiv_2105_07963/README.md` (`## Formalization
Notes`) for the Section 5.2 (``) analysis and conditioning theorems.
-/

public section

open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2105_07963

open MeasureTheory

/-! ### 1. Fourth-Order Weak Bilinear Form (`eq:pdefourth`) and Biharmonic Coercivity -/

section FourthOrderForm

/-- Biharmonic weak bilinear form `a₁(w, u) = (w'', u'')_{L²(-1, 1)}` (`eq:fem-biharmonic-operator`,
`main_plain.tex` line 1532). -/
@[expose]
noncomputable def biharmonicWeakForm (w u : H2Ioo) : ℝ :=
  ⟪h2SecondDerivL w, h2SecondDerivL u⟫

theorem biharmonicWeakForm_def (w u : H2Ioo) :
    biharmonicWeakForm w u = ⟪h2SecondDerivL w, h2SecondDerivL u⟫ := rfl

/-- General fourth-order weak bilinear form (`eq:pdefourth`, `main_plain.tex` lines 1414–1416):
`a(w, u) = (w'', u'') - ((a₃ w)', u'') + (-(a₂ w)' + a₁ w, u') + (a₀ w, u)` with
`(a_k w)' = a_k' w + a_k w'`. -/
@[expose]
noncomputable def fourthOrderWeakForm (a3 a2 a1 a0 : ℝ → ℝ) (w u : H2Ioo) : ℝ :=
  ⟪h2SecondDerivL w, h2SecondDerivL u⟫ -
    (∫ x in Set.Ioo (-1 : ℝ) 1,
      (deriv a3 x * (h2ValueL w : ℝ → ℝ) x + a3 x * (h2FirstDerivL w : ℝ → ℝ) x) *
        (h2SecondDerivL u : ℝ → ℝ) x) +
    (∫ x in Set.Ioo (-1 : ℝ) 1,
      (-(deriv a2 x * (h2ValueL w : ℝ → ℝ) x + a2 x * (h2FirstDerivL w : ℝ → ℝ) x) +
        a1 x * (h2ValueL w : ℝ → ℝ) x) * (h2FirstDerivL u : ℝ → ℝ) x) +
    (∫ x in Set.Ioo (-1 : ℝ) 1, a0 x * (h2ValueL w : ℝ → ℝ) x * (h2ValueL u : ℝ → ℝ) x)

theorem fourthOrderWeakForm_def (a3 a2 a1 a0 : ℝ → ℝ) (w u : H2Ioo) :
    fourthOrderWeakForm a3 a2 a1 a0 w u =
      ⟪h2SecondDerivL w, h2SecondDerivL u⟫ -
        (∫ x in Set.Ioo (-1 : ℝ) 1,
          (deriv a3 x * (h2ValueL w : ℝ → ℝ) x + a3 x * (h2FirstDerivL w : ℝ → ℝ) x) *
            (h2SecondDerivL u : ℝ → ℝ) x) +
        (∫ x in Set.Ioo (-1 : ℝ) 1,
          (-(deriv a2 x * (h2ValueL w : ℝ → ℝ) x + a2 x * (h2FirstDerivL w : ℝ → ℝ) x) +
            a1 x * (h2ValueL w : ℝ → ℝ) x) * (h2FirstDerivL u : ℝ → ℝ) x) +
        (∫ x in Set.Ioo (-1 : ℝ) 1,
          a0 x * (h2ValueL w : ℝ → ℝ) x * (h2ValueL u : ℝ → ℝ) x) := rfl

theorem fourthOrderWeakForm_zero_coeffs (w u : H2Ioo) :
    fourthOrderWeakForm 0 0 0 0 w u = biharmonicWeakForm w u := by
  simp [fourthOrderWeakForm, biharmonicWeakForm]

/-- **Integration-by-parts equivalence for `eq:pdefourth` (`main_plain.tex` lines 1414–1416)**:
For smooth coefficients `a₃, a₂, a₁, a₀` and smooth functions `w, u ∈ H²₀(-1, 1)` (`w(±1) = w'(±1)
= 0`), `fourthOrderWeakForm a3 a2 a1 a0 w u = (w, u'''' + a₃ u''' + a₂ u'' + a₁ u' + a₀ u)_{L²}`. -/
theorem fourthOrderWeakForm_eq_integral_diffOp
    {a3 a2 a1 a0 fw fu : ℝ → ℝ}
    (ha3 : ContDiff ℝ 2 a3) (ha2 : ContDiff ℝ 1 a2)
    (ha1 : Continuous a1) (ha0 : Continuous a0)
    (hfw : ContDiff ℝ 2 fw) (hfu : ContDiff ℝ 4 fu)
    (hfw_bd : fw (-1) = 0 ∧ fw 1 = 0 ∧ deriv fw (-1) = 0 ∧ deriv fw 1 = 0)
    (w u : H2Ioo)
    (hw0 : (h2ValueL w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fw)
    (hw1 : (h2FirstDerivL w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] deriv fw)
    (hw2 : (h2SecondDerivL w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] deriv^[2] fw)
    (hu0 : (h2ValueL u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fu)
    (hu1 : (h2FirstDerivL u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] deriv fu)
    (hu2 : (h2SecondDerivL u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] deriv^[2] fu) :
    fourthOrderWeakForm a3 a2 a1 a0 w u =
      ∫ x in (-1 : ℝ)..1, fw x *
        (deriv^[4] fu x + a3 x * deriv^[3] fu x + a2 x * deriv^[2] fu x +
          a1 x * deriv fu x + a0 x * fu x) := by
  have hfw_c0 : Continuous fw := hfw.continuous
  have hfw_c1 : Continuous (deriv fw) := hfw.continuous_deriv (by simp)
  have hfw_c2 : Continuous (deriv^[2] fw) :=
    (hfw.iterate_deriv' 0 2).continuous
  have hfu_c0 : Continuous fu := hfu.continuous
  have hfu_c1 : Continuous (deriv fu) := hfu.continuous_deriv (by simp)
  have hfu_c2 : Continuous (deriv^[2] fu) :=
    (hfu.iterate_deriv' 2 2).continuous
  have hfu_c3 : Continuous (deriv^[3] fu) :=
    (hfu.iterate_deriv' 1 3).continuous
  have hfu_c4 : Continuous (deriv^[4] fu) :=
    (hfu.iterate_deriv' 0 4).continuous
  have ha3_c0 : Continuous a3 := ha3.continuous
  have ha3_c1 : Continuous (deriv a3) := ha3.continuous_deriv (by simp)
  have ha2_c0 : Continuous a2 := ha2.continuous
  have ha2_c1 : Continuous (deriv a2) := ha2.continuous_deriv (by simp)
  have h1 : ⟪h2SecondDerivL w, h2SecondDerivL u⟫ =
      ∫ x in (-1 : ℝ)..1, deriv^[2] fw x * deriv^[2] fu x := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [intervalIntegral.integral_of_le neg_one_lt_one_real.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hw2' := (ae_restrict_iff' measurableSet_Ioo).mp hw2
    have hu2' := (ae_restrict_iff' measurableSet_Ioo).mp hu2
    exact (hw2'.and hu2').mono fun x ⟨hxw, hxu⟩ hxIoo ↦ by
      rw [hxw hxIoo, hxu hxIoo, mul_comm]
  have h2 : (∫ x in Set.Ioo (-1 : ℝ) 1,
      (deriv a3 x * (h2ValueL w : ℝ → ℝ) x + a3 x * (h2FirstDerivL w : ℝ → ℝ) x) *
        (h2SecondDerivL u : ℝ → ℝ) x) =
      ∫ x in (-1 : ℝ)..1, (deriv a3 x * fw x + a3 x * deriv fw x) * deriv^[2] fu x := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one_real.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hw0' := (ae_restrict_iff' measurableSet_Ioo).mp hw0
    have hw1' := (ae_restrict_iff' measurableSet_Ioo).mp hw1
    have hu2' := (ae_restrict_iff' measurableSet_Ioo).mp hu2
    exact (hw0'.and (hw1'.and hu2')).mono fun x ⟨hxw0, hxw1, hxu2⟩ hxIoo ↦ by
      rw [hxw0 hxIoo, hxw1 hxIoo, hxu2 hxIoo]
  have h3 : (∫ x in Set.Ioo (-1 : ℝ) 1,
      (-(deriv a2 x * (h2ValueL w : ℝ → ℝ) x + a2 x * (h2FirstDerivL w : ℝ → ℝ) x) +
        a1 x * (h2ValueL w : ℝ → ℝ) x) * (h2FirstDerivL u : ℝ → ℝ) x) =
      ∫ x in (-1 : ℝ)..1,
        (-(deriv a2 x * fw x + a2 x * deriv fw x) + a1 x * fw x) * deriv fu x := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one_real.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hw0' := (ae_restrict_iff' measurableSet_Ioo).mp hw0
    have hw1' := (ae_restrict_iff' measurableSet_Ioo).mp hw1
    have hu1' := (ae_restrict_iff' measurableSet_Ioo).mp hu1
    exact (hw0'.and (hw1'.and hu1')).mono fun x ⟨hxw0, hxw1, hxu1⟩ hxIoo ↦ by
      rw [hxw0 hxIoo, hxw1 hxIoo, hxu1 hxIoo]
  have h4 : (∫ x in Set.Ioo (-1 : ℝ) 1,
      a0 x * (h2ValueL w : ℝ → ℝ) x * (h2ValueL u : ℝ → ℝ) x) =
      ∫ x in (-1 : ℝ)..1, a0 x * fw x * fu x := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one_real.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hw0' := (ae_restrict_iff' measurableSet_Ioo).mp hw0
    have hu0' := (ae_restrict_iff' measurableSet_Ioo).mp hu0
    exact (hw0'.and hu0').mono fun x ⟨hxw0, hxu0⟩ hxIoo ↦ by
      rw [hxw0 hxIoo, hxu0 hxIoo]
  have hibp_biharm1 : (∫ x in (-1 : ℝ)..1, deriv^[2] fw x * deriv^[2] fu x) =
      -(∫ x in (-1 : ℝ)..1, deriv fw x * deriv^[3] fu x) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ deriv fw x * deriv^[2] fu x)
      (f' := fun x ↦ deriv^[2] fw x * deriv^[2] fu x + deriv fw x * deriv^[3] fu x)
      (a := -1) (b := 1)
      (fun x _ ↦ by
        have hd1 : HasDerivAt (deriv fw) (deriv^[2] fw x) x := by
          rw [Function.iterate_succ_apply']
          exact ((hfw.iterate_deriv' 1 1).differentiable (by norm_num)).differentiableAt.hasDerivAt
        have hd2 : HasDerivAt (deriv^[2] fu) (deriv^[3] fu x) x := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
          exact ((hfu.iterate_deriv' 2 2).differentiable (by norm_num)).differentiableAt.hasDerivAt
        exact hd1.mul hd2)
      (((hfw_c2.mul hfu_c2).add (hfw_c1.mul hfu_c3)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add (f := fun x ↦ deriv^[2] fw x * deriv^[2] fu x)
        (g := fun x ↦ deriv fw x * deriv^[3] fu x)
        ((hfw_c2.mul hfu_c2).intervalIntegrable _ _)
        ((hfw_c1.mul hfu_c3).intervalIntegrable _ _),
      hfw_bd.2.2.1, hfw_bd.2.2.2] at hftc
    linarith
  have hibp_biharm2 : (∫ x in (-1 : ℝ)..1, deriv fw x * deriv^[3] fu x) =
      -(∫ x in (-1 : ℝ)..1, fw x * deriv^[4] fu x) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ fw x * deriv^[3] fu x)
      (f' := fun x ↦ deriv fw x * deriv^[3] fu x + fw x * deriv^[4] fu x)
      (a := -1) (b := 1)
      (fun x _ ↦ by
        have hd1 : HasDerivAt fw (deriv fw x) x :=
          ((hfw.differentiable (by simp)).differentiableAt).hasDerivAt
        have hd2 : HasDerivAt (deriv^[3] fu) (deriv^[4] fu x) x := by
          rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply']
          exact ((hfu.iterate_deriv' 1 3).differentiable (by norm_num)).differentiableAt.hasDerivAt
        exact hd1.mul hd2)
      (((hfw_c1.mul hfu_c3).add (hfw_c0.mul hfu_c4)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add (f := fun x ↦ deriv fw x * deriv^[3] fu x)
        (g := fun x ↦ fw x * deriv^[4] fu x)
        ((hfw_c1.mul hfu_c3).intervalIntegrable _ _)
        ((hfw_c0.mul hfu_c4).intervalIntegrable _ _),
      hfw_bd.1, hfw_bd.2.1] at hftc
    linarith
  have hibp_a3 : (∫ x in (-1 : ℝ)..1, (deriv a3 x * fw x + a3 x * deriv fw x) * deriv^[2] fu x) =
      -(∫ x in (-1 : ℝ)..1, a3 x * fw x * deriv^[3] fu x) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ (a3 x * fw x) * deriv^[2] fu x)
      (f' := fun x ↦ (deriv a3 x * fw x + a3 x * deriv fw x) * deriv^[2] fu x +
        (a3 x * fw x) * deriv^[3] fu x)
      (a := -1) (b := 1)
      (fun x _ ↦ by
        have hd_a3 : HasDerivAt a3 (deriv a3 x) x :=
          ((ha3.differentiable (by simp)).differentiableAt).hasDerivAt
        have hd_fw : HasDerivAt fw (deriv fw x) x :=
          ((hfw.differentiable (by simp)).differentiableAt).hasDerivAt
        have hd_fu : HasDerivAt (deriv^[2] fu) (deriv^[3] fu x) x := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
          exact ((hfu.iterate_deriv' 2 2).differentiable (by norm_num)).differentiableAt.hasDerivAt
        exact (hd_a3.mul hd_fw).mul hd_fu)
      (((((ha3_c1.mul hfw_c0).add (ha3_c0.mul hfw_c1)).mul hfu_c2).add
        ((ha3_c0.mul hfw_c0).mul hfu_c3)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add
        (f := fun x ↦ (deriv a3 x * fw x + a3 x * deriv fw x) * deriv^[2] fu x)
        (g := fun x ↦ a3 x * fw x * deriv^[3] fu x)
        ((((ha3_c1.mul hfw_c0).add (ha3_c0.mul hfw_c1)).mul hfu_c2).intervalIntegrable _ _)
        (((ha3_c0.mul hfw_c0).mul hfu_c3).intervalIntegrable _ _),
      hfw_bd.1, hfw_bd.2.1] at hftc
    linarith
  have hibp_a2 : (∫ x in (-1 : ℝ)..1, (deriv a2 x * fw x + a2 x * deriv fw x) * deriv fu x) =
      -(∫ x in (-1 : ℝ)..1, a2 x * fw x * deriv^[2] fu x) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ (a2 x * fw x) * deriv fu x)
      (f' := fun x ↦ (deriv a2 x * fw x + a2 x * deriv fw x) * deriv fu x +
        (a2 x * fw x) * deriv^[2] fu x)
      (a := -1) (b := 1)
      (fun x _ ↦ by
        have hd_a2 : HasDerivAt a2 (deriv a2 x) x :=
          ((ha2.differentiable (by simp)).differentiableAt).hasDerivAt
        have hd_fw : HasDerivAt fw (deriv fw x) x :=
          ((hfw.differentiable (by simp)).differentiableAt).hasDerivAt
        have hd_fu : HasDerivAt (deriv fu) (deriv^[2] fu x) x := by
          rw [Function.iterate_succ_apply']
          exact (((hfu.of_le (by norm_num)).iterate_deriv' 1 1).differentiable
            (by norm_num)).differentiableAt.hasDerivAt
        exact (hd_a2.mul hd_fw).mul hd_fu)
      (((((ha2_c1.mul hfw_c0).add (ha2_c0.mul hfw_c1)).mul hfu_c1).add
        ((ha2_c0.mul hfw_c0).mul hfu_c2)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add
        (f := fun x ↦ (deriv a2 x * fw x + a2 x * deriv fw x) * deriv fu x)
        (g := fun x ↦ a2 x * fw x * deriv^[2] fu x)
        ((((ha2_c1.mul hfw_c0).add (ha2_c0.mul hfw_c1)).mul hfu_c1).intervalIntegrable _ _)
        (((ha2_c0.mul hfw_c0).mul hfu_c2).intervalIntegrable _ _),
      hfw_bd.1, hfw_bd.2.1] at hftc
    linarith
  rw [fourthOrderWeakForm, h1, h2, h3, h4, hibp_biharm1, hibp_biharm2, hibp_a3]
  have h3_split :
      (∫ x in (-1 : ℝ)..1,
        (-(deriv a2 x * fw x + a2 x * deriv fw x) + a1 x * fw x) * deriv fu x) =
      -(∫ x in (-1 : ℝ)..1, (deriv a2 x * fw x + a2 x * deriv fw x) * deriv fu x) +
        ∫ x in (-1 : ℝ)..1, a1 x * fw x * deriv fu x := by
    rw [← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add
        (f := fun x ↦ -((deriv a2 x * fw x + a2 x * deriv fw x) * deriv fu x))
        (g := fun x ↦ a1 x * fw x * deriv fu x)
        ((((ha2_c1.mul hfw_c0).add (ha2_c0.mul hfw_c1)).mul hfu_c1).neg.intervalIntegrable _ _)
        (((ha1.mul hfw_c0).mul hfu_c1).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [h3_split, hibp_a2]
  have hsum :
      (∫ x in (-1 : ℝ)..1, fw x * deriv^[4] fu x) +
        (∫ x in (-1 : ℝ)..1, a3 x * fw x * deriv^[3] fu x) +
        (∫ x in (-1 : ℝ)..1, a2 x * fw x * deriv^[2] fu x) +
        (∫ x in (-1 : ℝ)..1, a1 x * fw x * deriv fu x) +
        (∫ x in (-1 : ℝ)..1, a0 x * fw x * fu x) =
      ∫ x in (-1 : ℝ)..1, fw x *
        (deriv^[4] fu x + a3 x * deriv^[3] fu x + a2 x * deriv^[2] fu x +
          a1 x * deriv fu x + a0 x * fu x) := by
    rw [← intervalIntegral.integral_add
        (f := fun x ↦ fw x * deriv^[4] fu x)
        (g := fun x ↦ a3 x * fw x * deriv^[3] fu x)
        ((hfw_c0.mul hfu_c4).intervalIntegrable _ _)
        (((ha3_c0.mul hfw_c0).mul hfu_c3).intervalIntegrable _ _),
      ← intervalIntegral.integral_add
        (f := fun x ↦ fw x * deriv^[4] fu x + a3 x * fw x * deriv^[3] fu x)
        (g := fun x ↦ a2 x * fw x * deriv^[2] fu x)
        (((hfw_c0.mul hfu_c4).add ((ha3_c0.mul hfw_c0).mul hfu_c3)).intervalIntegrable _ _)
        (((ha2_c0.mul hfw_c0).mul hfu_c2).intervalIntegrable _ _),
      ← intervalIntegral.integral_add
        (f := fun x ↦
          fw x * deriv^[4] fu x + a3 x * fw x * deriv^[3] fu x + a2 x * fw x * deriv^[2] fu x)
        (g := fun x ↦ a1 x * fw x * deriv fu x)
        ((((hfw_c0.mul hfu_c4).add ((ha3_c0.mul hfw_c0).mul hfu_c3)).add
          ((ha2_c0.mul hfw_c0).mul hfu_c2)).intervalIntegrable _ _)
        (((ha1.mul hfw_c0).mul hfu_c1).intervalIntegrable _ _),
      ← intervalIntegral.integral_add
        (f := fun x ↦ fw x * deriv^[4] fu x + a3 x * fw x * deriv^[3] fu x +
          a2 x * fw x * deriv^[2] fu x + a1 x * fw x * deriv fu x)
        (g := fun x ↦ a0 x * fw x * fu x)
        (((((hfw_c0.mul hfu_c4).add ((ha3_c0.mul hfw_c0).mul hfu_c3)).add
          ((ha2_c0.mul hfw_c0).mul hfu_c2)).add
          ((ha1.mul hfw_c0).mul hfu_c1)).intervalIntegrable _ _)
        (((ha0.mul hfw_c0).mul hfu_c0).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  linarith

/-- One-dimensional Poincaré inequality on `(-1, 1)`: for any `f ∈ H¹(-1, 1)` with zero boundary
trace `f(-1) = f(1) = 0`, `‖f‖_{L²(-1, 1)}² ≤ 4 * ‖f'‖_{L²(-1, 1)}²`. -/
theorem norm_value_sq_le_four_mul_norm_gradient_sq_of_intervalTrace_zero (f : H1Ioo)
    (hf0 : TauCeti.W1p.intervalTraceL (p := 2) neg_one_lt_one_real f = (0, 0)) :
    ‖TauCeti.W1p.value f‖ ^ 2 ≤ 4 * ‖TauCeti.W1p.gradient f‖ ^ 2 := by
  let F := TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real f
  have hF_neg1 : F ⟨-1, by norm_num⟩ = 0 := by
    have := congrArg Prod.fst hf0
    rwa [TauCeti.W1p.intervalTraceL_apply] at this
  have hpoint : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      (TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real f
        (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x)) ^ 2 ≤
        2 * ‖TauCeti.W1p.gradient f‖ ^ 2 := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
    rw [Set.projIcc_of_mem neg_one_lt_one_real.le hxIcc]
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
      neg_one_lt_one_real f ⟨-1, by norm_num⟩ ⟨x, hxIcc⟩
    rw [hF_neg1, sub_zero] at hftc
    have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Set.Ioo (-1 : ℝ) x)) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) x)) := ⟨by simp⟩
      exact memLp_const (1 : ℝ)
    have hg_mem : MemLp (TauCeti.W1p.gradient f : ℝ → ℝ) 2
        (volume.restrict (Set.Ioo (-1 : ℝ) x)) :=
      (Lp.memLp (TauCeti.W1p.gradient f)).mono_measure
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hx.2.le) le_rfl)
    have hcs := abs_real_inner_le_norm (h1_mem.toLp (fun _ : ℝ ↦ (1 : ℝ)))
      (hg_mem.toLp (TauCeti.W1p.gradient f : ℝ → ℝ))
    have hinner_eq : ⟪h1_mem.toLp (fun _ : ℝ ↦ (1 : ℝ)),
        hg_mem.toLp (TauCeti.W1p.gradient f : ℝ → ℝ)⟫ =
        F ⟨x, hxIcc⟩ := by
      rw [L2.inner_def, ← hftc, intervalIntegral.integral_of_le hx.1.le,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have h1_ae := (ae_restrict_iff' measurableSet_Ioo).mp h1_mem.coeFn_toLp
      have hg_ae := (ae_restrict_iff' measurableSet_Ioo).mp hg_mem.coeFn_toLp
      exact (h1_ae.and hg_ae).mono fun t ⟨h1t, hgt⟩ htIoo ↦ by
        simp only [RCLike.inner_apply, conj_trivial]
        rw [h1t htIoo, hgt htIoo, mul_one]
    have h1_norm_sq : ‖h1_mem.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ ^ 2 ≤ 2 := by
      rw [Lp.norm_toLp, eLpNorm_const' (1 : ℝ) (by norm_num) (by norm_num)]
      have hmeas : (volume.restrict (Set.Ioo (-1 : ℝ) x)) Set.univ = ENNReal.ofReal (x - (-1)) := by
        rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [hmeas, eNorm_one, one_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (by linarith [hx.1] : 0 ≤ x - (-1)),
        ENNReal.toReal_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hx.1])]
      norm_num
      linarith [hx.2]
    have hg_norm_sq : ‖hg_mem.toLp (TauCeti.W1p.gradient f : ℝ → ℝ)‖ ^ 2 ≤
        ‖TauCeti.W1p.gradient f‖ ^ 2 := by
      have hsub : Set.Ioo (-1 : ℝ) x ⊆ Set.Ioo (-1 : ℝ) 1 := Set.Ioo_subset_Ioo_right hx.2.le
      have hmono := eLpNorm_mono_measure (p := 2) (TauCeti.W1p.gradient f : ℝ → ℝ)
        (Measure.restrict_mono hsub (le_refl volume))
      have hle : ‖hg_mem.toLp (TauCeti.W1p.gradient f : ℝ → ℝ)‖ ≤ ‖TauCeti.W1p.gradient f‖ := by
        rw [Lp.norm_toLp, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hmono
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hinner_eq] at hcs
    calc
      (F ⟨x, hxIcc⟩) ^ 2 = |F ⟨x, hxIcc⟩| ^ 2 := (sq_abs _).symm
      _ ≤ (‖h1_mem.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ *
            ‖hg_mem.toLp (TauCeti.W1p.gradient f : ℝ → ℝ)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖h1_mem.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ ^ 2 *
            ‖hg_mem.toLp (TauCeti.W1p.gradient f : ℝ → ℝ)‖ ^ 2 := mul_pow _ _ 2
      _ ≤ 2 * ‖TauCeti.W1p.gradient f‖ ^ 2 :=
          mul_le_mul h1_norm_sq hg_norm_sq (sq_nonneg _) (by norm_num)
  have hnorm_val : ‖TauCeti.W1p.value f‖ ^ 2 =
      ∫ x in Set.Ioo (-1 : ℝ) 1,
        (TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real f
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) neg_one_lt_one_real f)
    exact hae.mono fun x hx hxIoo ↦ by
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hx hxIoo, sq]
  rw [hnorm_val]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ 2 * ‖TauCeti.W1p.gradient f‖ ^ 2)
      (Set.Ioo (-1 : ℝ) 1) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
    exact integrableOn_const (by simp)
  have hint_lhs : IntegrableOn
      (fun x ↦ (TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real f
        (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x)) ^ 2)
      (Set.Ioo (-1 : ℝ) 1) := by
    have hae : (fun x ↦ ((TauCeti.W1p.value f : ℝ → ℝ) x) ^ 2) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun x ↦ (TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real f
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x)) ^ 2 :=
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) neg_one_lt_one_real f).mono
        fun x hx ↦ by dsimp only; rw [hx]
    exact (Lp.memLp (TauCeti.W1p.value f)).integrable_sq.congr hae
  have hle := setIntegral_mono_on hint_lhs hint_const measurableSet_Ioo hpoint
  have hconst_val : (∫ _ in Set.Ioo (-1 : ℝ) 1, 2 * ‖TauCeti.W1p.gradient f‖ ^ 2) =
      4 * ‖TauCeti.W1p.gradient f‖ ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)]
    ring
  linarith

theorem norm_h2SecondDerivL_eq (u : H2Ioo) :
    ‖h2SecondDerivL u‖ = ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  have hnorm_ae :
      ∀ᵐ x ∂volume.restrict (intervalOpen11 : Set ℝ),
        ‖(h2SecondDerivL u : ℝ → ℝ) x‖ =
          ‖(TauCeti.Wkp.iteratedGradient 1 u : ℝ → TauCeti.IteratedGradient ℝ 1) x‖ := by
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae (a := -1) (b := 1) (p := 2) u] with x hx
    rw [h2SecondDerivL_apply, hx, Real.norm_eq_abs]
    refine le_antisymm ?_ ?_
    · simpa [Real.norm_eq_abs] using
        ((TauCeti.Wkp.iteratedGradient 1 u : ℝ → TauCeti.IteratedGradient ℝ 1) x).le_opNorm (1 : ℝ)
    · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun c ↦ ?_
      have hc : (TauCeti.Wkp.iteratedGradient 1 u : ℝ → TauCeti.IteratedGradient ℝ 1) x c =
          c * (TauCeti.Wkp.iteratedGradient 1 u : ℝ → TauCeti.IteratedGradient ℝ 1) x 1 := by
        simpa only [smul_eq_mul, mul_one] using map_smul
          ((TauCeti.Wkp.iteratedGradient 1 u : ℝ → TauCeti.IteratedGradient ℝ 1) x) c (1 : ℝ)
      rw [hc, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
  rw [Lp.norm_def, Lp.norm_def]
  exact congrArg ENNReal.toReal
    (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hnorm_ae)

/-- **Coercivity of the biharmonic weak form on `H²₀(-1, 1)` (`main_plain.tex` line 1419)**:
`(1 / 21 : ℝ) * ‖u‖ ^ 2 ≤ biharmonicWeakForm u.1 u.1` for every `u ∈ H²₀(-1, 1)`. -/
theorem biharmonicWeakForm_coercive (u : H20Ioo) :
    (1 / 21 : ℝ) * ‖u‖ ^ 2 ≤ biharmonicWeakForm u.1 u.1 := by
  obtain ⟨hu0_tr, hu1_tr⟩ := (mem_H20Ioo_iff u.1).mp u.2
  have hp1 := norm_value_sq_le_four_mul_norm_gradient_sq_of_intervalTrace_zero
    (TauCeti.Wkp.firstOrder 1 u.1) hu0_tr
  have hp2 := norm_value_sq_le_four_mul_norm_gradient_sq_of_intervalTrace_zero
    (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1) hu1_tr
  have hgrad1 : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u.1) =
      TauCeti.W1p.value (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1) := by
    apply Lp.ext
    filter_upwards [TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL
        (p := 2) neg_one_lt_one_real u.1,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL
        (p := 2) neg_one_lt_one_real (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1)] with y hy1 hy2
    rw [TauCeti.Wkp.gradient_firstOrder_one, TauCeti.Wkp.iteratedGradient_zero]
    rw [hy1, hy2, TauCeti.Wkp.derivIntervalRepresentativeL_def]
  have hgrad2 : TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1) =
      h2SecondDerivL u.1 :=
    (h2SecondDerivL_apply u.1).symm
  rw [hgrad1] at hp1
  rw [hgrad2] at hp2
  have hnorm_u : ‖u‖ ^ 2 =
      ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u.1)‖ ^ 2 +
      ‖TauCeti.W1p.value (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1)‖ ^ 2 +
      ‖h2SecondDerivL u.1‖ ^ 2 := by
    have hnorm_lo : ‖TauCeti.Wkp.lowerOrder 1 u.1‖ = ‖TauCeti.Wkp.firstOrder 1 u.1‖ :=
      congrArg norm (TauCeti.Wkp.firstOrder_one u.1).symm
    have hlo : ‖TauCeti.Wkp.lowerOrder 1 u.1‖ ^ 2 =
        ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u.1)‖ ^ 2 +
        ‖TauCeti.W1p.value (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1)‖ ^ 2 := by
      rw [hnorm_lo, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hgrad1]
    have htop := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u.1
    rw [hlo, ← norm_h2SecondDerivL_eq u.1] at htop
    exact htop
  rw [biharmonicWeakForm_def, real_inner_self_eq_norm_sq]
  linarith

end FourthOrderForm

/-! ### 2. Continuous Four-Fold Integration Preconditioner `R` and Biharmonic FOP -/

section FourFoldIntegration

theorem integrableOn_Ioo_of_L2 (v : L2Ioo) :
    IntegrableOn (v : ℝ → ℝ) (Set.Ioo (-1 : ℝ) 1) := by
  have hmem : MemLp (v : ℝ → ℝ) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := Lp.memLp v
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  exact hmem.integrable one_le_two

private lemma integrableOn_Icc_of_L2 (v : L2Ioo) :
    IntegrableOn (v : ℝ → ℝ) (Set.Icc (-1 : ℝ) 1) :=
  (integrableOn_Ioo_of_L2 v).congr_set_ae Ioo_ae_eq_Icc.symm

/-- One-fold primitive `I₁(v)(x) = ∫_{-1}^x v(s) ds` on `L²(-1, 1)`. -/
noncomputable def iterInt1 (v : L2Ioo) (x : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..x, (v : ℝ → ℝ) s

/-- Two-fold primitive `I₂(v)(x) = ∫_{-1}^x I₁(v)(s) ds` on `L²(-1, 1)`. -/
noncomputable def iterInt2 (v : L2Ioo) (x : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..x, iterInt1 v s

/-- Three-fold primitive `I₃(v)(x) = ∫_{-1}^x I₂(v)(s) ds` on `L²(-1, 1)`. -/
noncomputable def iterInt3 (v : L2Ioo) (x : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..x, iterInt2 v s

/-- Four-fold primitive `I₄(v)(x) = ∫_{-1}^x I₃(v)(s) ds` on `L²(-1, 1)`. -/
noncomputable def iterInt4 (v : L2Ioo) (x : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..x, iterInt3 v s

theorem continuousOn_iterInt1 (v : L2Ioo) :
    ContinuousOn (iterInt1 v) (Set.Icc (-1 : ℝ) 1) := by
  have hint : IntegrableOn (v : ℝ → ℝ) (Set.uIcc (-1 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact integrableOn_Icc_of_L2 v
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rwa [Set.uIcc_of_le (by norm_num)] at hc

theorem hasWeakLineDerivOn_iterInt1 (v : L2Ioo) :
    TauCeti.HasWeakLineDerivOn volume intervalOpen11 (iterInt1 v) (v : ℝ → ℝ) 1 :=
  TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_Ioo_of_L2 v)

private lemma continuousOn_iterInt2 (v : L2Ioo) :
    ContinuousOn (iterInt2 v) (Set.Icc (-1 : ℝ) 1) := by
  have hint : IntegrableOn (iterInt1 v) (Set.uIcc (-1 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact (continuousOn_iterInt1 v).integrableOn_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rwa [Set.uIcc_of_le (by norm_num)] at hc

private lemma continuousOn_iterInt3 (v : L2Ioo) :
    ContinuousOn (iterInt3 v) (Set.Icc (-1 : ℝ) 1) := by
  have hint : IntegrableOn (iterInt2 v) (Set.uIcc (-1 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact (continuousOn_iterInt2 v).integrableOn_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rwa [Set.uIcc_of_le (by norm_num)] at hc

private lemma continuousOn_iterInt4 (v : L2Ioo) :
    ContinuousOn (iterInt4 v) (Set.Icc (-1 : ℝ) 1) := by
  have hint : IntegrableOn (iterInt3 v) (Set.uIcc (-1 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact (continuousOn_iterInt3 v).integrableOn_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rwa [Set.uIcc_of_le (by norm_num)] at hc

/-- Quadratic boundary-correction coefficient `c₂(v)` ensuring `(R v)(1) = (R v)'(1) = 0`. -/
noncomputable def fourFoldC2 (v : L2Ioo) : ℝ :=
  -(3 / 4 : ℝ) * iterInt4 v 1 + (1 / 2 : ℝ) * iterInt3 v 1

/-- Cubic boundary-correction coefficient `c₃(v)` ensuring `(R v)(1) = (R v)'(1) = 0`. -/
@[expose]
noncomputable def fourFoldC3 (v : L2Ioo) : ℝ :=
  (1 / 4 : ℝ) * iterInt4 v 1 - (1 / 4 : ℝ) * iterInt3 v 1

theorem fourFoldC3_def (v : L2Ioo) :
    fourFoldC3 v = (1 / 4 : ℝ) * iterInt4 v 1 - (1 / 4 : ℝ) * iterInt3 v 1 := rfl

/-- Boundary-corrected four-fold primitive `R_raw(v)(x) = I₄(v)(x) + c₂(v)(x + 1)² + c₃(v)(x + 1)³`
vanishing together with its first derivative at `x = ±1` (`main_plain.tex` lines 1503–1512). -/
noncomputable def fourFoldRaw (v : L2Ioo) (x : ℝ) : ℝ :=
  iterInt4 v x + fourFoldC2 v * (x + 1) ^ 2 + fourFoldC3 v * (x + 1) ^ 3

/-- First derivative `(R_raw(v))'(x) = I₃(v)(x) + 2 c₂(v)(x + 1) + 3 c₃(v)(x + 1)²`. -/
noncomputable def fourFoldDeriv1 (v : L2Ioo) (x : ℝ) : ℝ :=
  iterInt3 v x + 2 * fourFoldC2 v * (x + 1) + 3 * fourFoldC3 v * (x + 1) ^ 2

/-- Second derivative `(R_raw(v))''(x) = I₂(v)(x) + 2 c₂(v) + 6 c₃(v)(x + 1)`. -/
noncomputable def fourFoldDeriv2 (v : L2Ioo) (x : ℝ) : ℝ :=
  iterInt2 v x + 2 * fourFoldC2 v + 6 * fourFoldC3 v * (x + 1)

/-- Third derivative `(R_raw(v))'''(x) = I₁(v)(x) + 6 c₃(v)`. -/
@[expose]
noncomputable def fourFoldDeriv3 (v : L2Ioo) (x : ℝ) : ℝ :=
  iterInt1 v x + 6 * fourFoldC3 v

theorem fourFoldDeriv3_def (v : L2Ioo) (x : ℝ) :
    fourFoldDeriv3 v x = iterInt1 v x + 6 * fourFoldC3 v := rfl

theorem fourFoldRaw_boundary_values (v : L2Ioo) :
    fourFoldRaw v (-1) = 0 ∧ fourFoldRaw v 1 = 0 ∧
      fourFoldDeriv1 v (-1) = 0 ∧ fourFoldDeriv1 v 1 = 0 := by
  have hi4 : iterInt4 v (-1) = 0 := by simp [iterInt4]
  have hi3 : iterInt3 v (-1) = 0 := by simp [iterInt3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [fourFoldRaw, hi4]
  · simp only [fourFoldRaw, fourFoldC2, fourFoldC3]; ring
  · simp [fourFoldDeriv1, hi3]
  · simp only [fourFoldDeriv1, fourFoldC2, fourFoldC3]; ring

theorem memLp_Ioo_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have haes : AEStronglyMeasurable f (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
  refine MemLp.of_bound haes C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Set.Ioo_subset_Icc_self hx)

private lemma hasWeakLineDerivOn_continuous_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : Continuous f) (hf' : Continuous f') (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) :
    TauCeti.HasWeakLineDerivOn volume intervalOpen11 f f' 1 :=
  TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (MeasureTheory.LocallyIntegrable.locallyIntegrableOn hf.locallyIntegrable _)
    (MeasureTheory.LocallyIntegrable.locallyIntegrableOn hf'.locallyIntegrable _)
    fun x _ ↦ by simpa using (hd x).hasFDerivAt.hasLineDerivAt 1

private lemma hasWeakLineDerivOn_fourFoldRaw (v : L2Ioo) :
    TauCeti.HasWeakLineDerivOn volume intervalOpen11 (fourFoldRaw v) (fourFoldDeriv1 v) 1 := by
  have h1 : TauCeti.HasWeakLineDerivOn volume intervalOpen11 (iterInt4 v) (iterInt3 v) 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left
      ((continuousOn_iterInt3 v).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  have h2 := hasWeakLineDerivOn_continuous_of_hasDerivAt
    (f := fun x : ℝ ↦ fourFoldC2 v * (x + 1) ^ 2 + fourFoldC3 v * (x + 1) ^ 3)
    (f' := fun x : ℝ ↦ 2 * fourFoldC2 v * (x + 1) + 3 * fourFoldC3 v * (x + 1) ^ 2)
    (by fun_prop) (by fun_prop) fun x ↦ by
      have hd2 : HasDerivAt (fun x : ℝ ↦ fourFoldC2 v * (x + 1) ^ 2)
          (fourFoldC2 v * (2 * (x + 1))) x := by
        simpa using ((((hasDerivAt_id x).add_const 1).pow 2).const_mul (fourFoldC2 v))
      have hd3 : HasDerivAt (fun x : ℝ ↦ fourFoldC3 v * (x + 1) ^ 3)
          (fourFoldC3 v * (3 * (x + 1) ^ 2)) x := by
        simpa using ((((hasDerivAt_id x).add_const 1).pow 3).const_mul (fourFoldC3 v))
      convert hd2.add hd3 using 1
      ring
  refine (h1.add h2).congr_ae (Filter.EventuallyEq.of_eq ?_) |>.congr_ae_deriv
    (Filter.EventuallyEq.of_eq ?_)
  · ext x; simp only [fourFoldRaw, Pi.add_apply]; ring
  · ext x; simp only [fourFoldDeriv1, Pi.add_apply]; ring

private lemma hasWeakLineDerivOn_fourFoldDeriv1 (v : L2Ioo) :
    TauCeti.HasWeakLineDerivOn volume intervalOpen11 (fourFoldDeriv1 v) (fourFoldDeriv2 v) 1 := by
  have h1 : TauCeti.HasWeakLineDerivOn volume intervalOpen11 (iterInt3 v) (iterInt2 v) 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left
      ((continuousOn_iterInt2 v).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  have h2 := hasWeakLineDerivOn_continuous_of_hasDerivAt
    (f := fun x : ℝ ↦ 2 * fourFoldC2 v * (x + 1) + 3 * fourFoldC3 v * (x + 1) ^ 2)
    (f' := fun x : ℝ ↦ 2 * fourFoldC2 v + 6 * fourFoldC3 v * (x + 1))
    (by fun_prop) (by fun_prop) fun x ↦ by
      have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * fourFoldC2 v * (x + 1))
          (2 * fourFoldC2 v * 1) x :=
        (((hasDerivAt_id x).add_const 1).const_mul (2 * fourFoldC2 v))
      have hd3 : HasDerivAt (fun x : ℝ ↦ 3 * fourFoldC3 v * (x + 1) ^ 2)
          (3 * fourFoldC3 v * (2 * (x + 1))) x := by
        simpa using ((((hasDerivAt_id x).add_const 1).pow 2).const_mul (3 * fourFoldC3 v))
      convert hd2.add hd3 using 1
      ring
  refine (h1.add h2).congr_ae (Filter.EventuallyEq.of_eq ?_) |>.congr_ae_deriv
    (Filter.EventuallyEq.of_eq ?_)
  · ext x; simp only [fourFoldDeriv1, Pi.add_apply]; ring
  · ext x; simp only [fourFoldDeriv2, Pi.add_apply]; ring

theorem exists_fourFoldH2 (v : L2Ioo) :
    ∃ u : H2Ioo,
      TauCeti.Wkp.value 2 u =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fourFoldRaw v ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)] fourFoldDeriv1 v ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)] fourFoldDeriv2 v :=
  TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_Ioo_of_continuousOn
      (by have := continuousOn_iterInt4 v; unfold fourFoldRaw; fun_prop))
    (memLp_Ioo_of_continuousOn
      (by have := continuousOn_iterInt3 v; unfold fourFoldDeriv1; fun_prop))
    (memLp_Ioo_of_continuousOn
      (by have := continuousOn_iterInt2 v; unfold fourFoldDeriv2; fun_prop))
    (hasWeakLineDerivOn_fourFoldRaw v)
    (hasWeakLineDerivOn_fourFoldDeriv1 v)

/-- `H²(-1, 1)` lift of the boundary-corrected four-fold primitive `fourFoldRaw v`. -/
@[expose]
noncomputable def fourFoldH2 (v : L2Ioo) : H2Ioo :=
  Classical.choose (exists_fourFoldH2 v)

theorem fourFoldH2_spec (v : L2Ioo) :
    TauCeti.Wkp.value 2 (fourFoldH2 v) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fourFoldRaw v ∧
    (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (fourFoldH2 v)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)] fourFoldDeriv1 v ∧
    (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (fourFoldH2 v) x 1) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)] fourFoldDeriv2 v :=
  Classical.choose_spec (exists_fourFoldH2 v)

theorem fourFoldH2_mem_H20Ioo (v : L2Ioo) : fourFoldH2 v ∈ H20Ioo := by
  rw [mem_H20Ioo_iff]
  obtain ⟨hval, hgrad1, _⟩ := fourFoldH2_spec v
  obtain ⟨hf_neg1, hf_pos1, hd_neg1, hd_pos1⟩ := fourFoldRaw_boundary_values v
  have hcont0 : ContinuousOn (fourFoldRaw v) (Set.Icc (-1 : ℝ) 1) := by
    have := continuousOn_iterInt4 v; unfold fourFoldRaw; fun_prop
  have hcont1 : ContinuousOn (fourFoldDeriv1 v) (Set.Icc (-1 : ℝ) 1) := by
    have := continuousOn_iterInt3 v; unfold fourFoldDeriv1; fun_prop
  have hrep1 :
      TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
          (TauCeti.Wkp.firstOrder 1 (fourFoldH2 v)) =
        ⟨(Set.Icc (-1 : ℝ) 1).domRestrict (fourFoldRaw v), hcont0.domRestrict⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff neg_one_lt_one_real,
      TauCeti.Wkp.value_firstOrder 1]
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    simp only [ContinuousMap.coe_mk, Set.domRestrict_apply]
    rw [hx, Set.projIcc_of_mem neg_one_lt_one_real.le (Set.Ioo_subset_Icc_self hxIoo)]
  have hrep2 :
      TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
          (TauCeti.Wkp.derivW1pL (-1) 1 2 (fourFoldH2 v)) =
        ⟨(Set.Icc (-1 : ℝ) 1).domRestrict (fourFoldDeriv1 v), hcont1.domRestrict⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff neg_one_lt_one_real,
      TauCeti.Wkp.value_derivW1pL _]
    filter_upwards [hgrad1, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    simp only [ContinuousMap.coe_mk, Set.domRestrict_apply]
    rw [hx, Set.projIcc_of_mem neg_one_lt_one_real.le (Set.Ioo_subset_Icc_self hxIoo)]
  refine ⟨?_, ?_⟩
  · rw [TauCeti.W1p.intervalTraceL_apply, hrep1]
    ext <;> simp [hf_neg1, hf_pos1]
  · rw [TauCeti.W1p.intervalTraceL_apply, hrep2]
    ext <;> simp [hd_neg1, hd_pos1]

theorem iterInt1_add {v w : L2Ioo} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    iterInt1 (v + w) x = iterInt1 v x + iterInt1 w x := by
  simp only [iterInt1, intervalIntegral.integral_of_le hx.1]
  have hcongr : (∫ s in Set.Ioc (-1 : ℝ) x, ((v + w : L2Ioo) : ℝ → ℝ) s) =
      ∫ s in Set.Ioc (-1 : ℝ) x, ((v : ℝ → ℝ) s + (w : ℝ → ℝ) s) := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp
      ((Lp.coeFn_add v w).filter_mono (ae_mono
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hx.2) le_rfl)))
    exact hae.mono fun s hs hsIoo ↦ hs hsIoo
  rw [hcongr, integral_add
    ((integrableOn_Icc_of_L2 v).mono_set
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hx.2)))
    ((integrableOn_Icc_of_L2 w).mono_set
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hx.2)))]

theorem iterInt1_smul (r : ℝ) (v : L2Ioo) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    iterInt1 (r • v) x = r * iterInt1 v x := by
  simp only [iterInt1, intervalIntegral.integral_of_le hx.1, ← smul_eq_mul, ← integral_smul]
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have hae := (ae_restrict_iff' measurableSet_Ioo).mp
    ((Lp.coeFn_smul r v).filter_mono (ae_mono
      (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hx.2) le_rfl)))
  exact hae.mono fun s hs hsIoo ↦ hs hsIoo

private lemma iterInt2_add {v w : L2Ioo} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    iterInt2 (v + w) x = iterInt2 v x + iterInt2 w x := by
  have hcongr : iterInt2 (v + w) x = ∫ s in (-1 : ℝ)..x, (iterInt1 v s + iterInt1 w s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hs
    exact iterInt1_add ⟨hs.1, hs.2.trans hx.2⟩
  rw [hcongr, intervalIntegral.integral_add
    ((continuousOn_iterInt1 v).mono
      (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
    ((continuousOn_iterInt1 w).mono
      (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable]
  rfl

private lemma iterInt2_smul (r : ℝ) (v : L2Ioo) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    iterInt2 (r • v) x = r * iterInt2 v x := by
  have hcongr : iterInt2 (r • v) x = ∫ s in (-1 : ℝ)..x, r • iterInt1 v s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hs
    exact iterInt1_smul r v ⟨hs.1, hs.2.trans hx.2⟩
  rw [hcongr, intervalIntegral.integral_smul, smul_eq_mul]
  rfl

theorem iterInt3_add {v w : L2Ioo} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    iterInt3 (v + w) x = iterInt3 v x + iterInt3 w x := by
  have hcongr : iterInt3 (v + w) x = ∫ s in (-1 : ℝ)..x, (iterInt2 v s + iterInt2 w s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hs
    exact iterInt2_add ⟨hs.1, hs.2.trans hx.2⟩
  rw [hcongr, intervalIntegral.integral_add
    ((continuousOn_iterInt2 v).mono
      (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
    ((continuousOn_iterInt2 w).mono
      (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable]
  rfl

theorem iterInt3_smul (r : ℝ) (v : L2Ioo) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    iterInt3 (r • v) x = r * iterInt3 v x := by
  have hcongr : iterInt3 (r • v) x = ∫ s in (-1 : ℝ)..x, r • iterInt2 v s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hs
    exact iterInt2_smul r v ⟨hs.1, hs.2.trans hx.2⟩
  rw [hcongr, intervalIntegral.integral_smul, smul_eq_mul]
  rfl

theorem iterInt4_add {v w : L2Ioo} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    iterInt4 (v + w) x = iterInt4 v x + iterInt4 w x := by
  have hcongr : iterInt4 (v + w) x = ∫ s in (-1 : ℝ)..x, (iterInt3 v s + iterInt3 w s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hs
    exact iterInt3_add ⟨hs.1, hs.2.trans hx.2⟩
  rw [hcongr, intervalIntegral.integral_add
    ((continuousOn_iterInt3 v).mono
      (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
    ((continuousOn_iterInt3 w).mono
      (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable]
  rfl

theorem iterInt4_smul (r : ℝ) (v : L2Ioo) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    iterInt4 (r • v) x = r * iterInt4 v x := by
  have hcongr : iterInt4 (r • v) x = ∫ s in (-1 : ℝ)..x, r • iterInt3 v s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hs
    exact iterInt3_smul r v ⟨hs.1, hs.2.trans hx.2⟩
  rw [hcongr, intervalIntegral.integral_smul, smul_eq_mul]
  rfl

private lemma fourFoldRaw_add {v w : L2Ioo} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    fourFoldRaw (v + w) x = fourFoldRaw v x + fourFoldRaw w x := by
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  simp only [fourFoldRaw, fourFoldC2, fourFoldC3,
    iterInt4_add hx, iterInt4_add h1, iterInt3_add h1]
  ring

private lemma fourFoldRaw_smul (r : ℝ) (v : L2Ioo) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    fourFoldRaw (r • v) x = r * fourFoldRaw v x := by
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  simp only [fourFoldRaw, fourFoldC2, fourFoldC3,
    iterInt4_smul r v hx, iterInt4_smul r v h1, iterInt3_smul r v h1]
  ring

theorem fourFoldH2_add (v w : L2Ioo) :
    fourFoldH2 (v + w) = fourFoldH2 v + fourFoldH2 w := by
  refine TauCeti.Wkp.ext 2 ?_
  apply Lp.ext
  filter_upwards [(fourFoldH2_spec (v + w)).1, (fourFoldH2_spec v).1, (fourFoldH2_spec w).1,
    Lp.coeFn_add (TauCeti.Wkp.value 2 (fourFoldH2 v)) (TauCeti.Wkp.value 2 (fourFoldH2 w)),
    ae_restrict_mem measurableSet_Ioo] with y hyvw hyv hyw hyadd hyIoo
  rw [TauCeti.Wkp.value_add, hyadd, Pi.add_apply, hyvw, hyv, hyw]
  exact fourFoldRaw_add (Set.Ioo_subset_Icc_self hyIoo)

theorem fourFoldH2_smul (r : ℝ) (v : L2Ioo) :
    fourFoldH2 (r • v) = r • fourFoldH2 v := by
  refine TauCeti.Wkp.ext 2 ?_
  apply Lp.ext
  filter_upwards [(fourFoldH2_spec (r • v)).1, (fourFoldH2_spec v).1,
    Lp.coeFn_smul r (TauCeti.Wkp.value 2 (fourFoldH2 v)),
    ae_restrict_mem measurableSet_Ioo] with y hyrv hyv hysmul hyIoo
  rw [TauCeti.Wkp.value_smul, hysmul, Pi.smul_apply, smul_eq_mul, hyrv, hyv]
  exact fourFoldRaw_smul r v (Set.Ioo_subset_Icc_self hyIoo)

theorem abs_iterInt1_le (v : L2Ioo) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |iterInt1 v x| ≤ 2 * ‖v‖ := by
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
    exact memLp_const (1 : ℝ)
  have h1_norm : ‖h1_mem.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ ≤ 2 := by
    rw [Lp.norm_toLp, eLpNorm_const' (1 : ℝ) (by norm_num) (by norm_num)]
    have hmeas : (volume.restrict (Set.Ioo (-1 : ℝ) 1)) Set.univ = ENNReal.ofReal 2 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
    rw [hmeas, eNorm_one, one_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofNat]
    have hexp : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa only [Real.rpow_one] using hexp
  have hv_mem : MemLp (v : ℝ → ℝ) 2 (volume.restrict (Set.Ioo (-1 : ℝ) x)) :=
    (Lp.memLp v).mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hx.2) le_rfl)
  have h1_sub : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Set.Ioo (-1 : ℝ) x)) :=
    h1_mem.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hx.2) le_rfl)
  have hcs := abs_real_inner_le_norm (h1_sub.toLp (fun _ : ℝ ↦ (1 : ℝ)))
    (hv_mem.toLp (v : ℝ → ℝ))
  have hinner : ⟪h1_sub.toLp (fun _ : ℝ ↦ (1 : ℝ)), hv_mem.toLp (v : ℝ → ℝ)⟫ = iterInt1 v x := by
    rw [L2.inner_def, iterInt1, intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have h1_ae := (ae_restrict_iff' measurableSet_Ioo).mp h1_sub.coeFn_toLp
    have hv_ae := (ae_restrict_iff' measurableSet_Ioo).mp hv_mem.coeFn_toLp
    exact (h1_ae.and hv_ae).mono fun s ⟨h1s, hvs⟩ hsIoo ↦ by
      simp only [RCLike.inner_apply, conj_trivial]
      rw [h1s hsIoo, hvs hsIoo, mul_one]
  have h1_sub_le : ‖h1_sub.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ ≤ 2 := by
    refine le_trans ?_ h1_norm
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono h1_mem.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hx.2) le_rfl))
  have hv_sub_le : ‖hv_mem.toLp (v : ℝ → ℝ)‖ ≤ ‖v‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_measure _ (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hx.2) le_rfl))
  rw [hinner] at hcs
  exact hcs.trans (mul_le_mul h1_sub_le hv_sub_le (norm_nonneg _) (by norm_num))

private lemma abs_iterInt2_le (v : L2Ioo) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |iterInt2 v x| ≤ 4 * ‖v‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := x)
    (C := 2 * ‖v‖) (fun s hs ↦ by
      rw [Set.uIoc_of_le hx.1] at hs
      rw [Real.norm_eq_abs]
      exact abs_iterInt1_le v ⟨hs.1.le, hs.2.trans hx.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - (-1))] at h
  calc
    |iterInt2 v x| ≤ 2 * ‖v‖ * (x - (-1)) := h
    _ ≤ 2 * ‖v‖ * 2 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
    _ = 4 * ‖v‖ := by ring

private lemma abs_iterInt3_le (v : L2Ioo) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |iterInt3 v x| ≤ 8 * ‖v‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := x)
    (C := 4 * ‖v‖) (fun s hs ↦ by
      rw [Set.uIoc_of_le hx.1] at hs
      rw [Real.norm_eq_abs]
      exact abs_iterInt2_le v ⟨hs.1.le, hs.2.trans hx.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - (-1))] at h
  calc
    |iterInt3 v x| ≤ 4 * ‖v‖ * (x - (-1)) := h
    _ ≤ 4 * ‖v‖ * 2 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
    _ = 8 * ‖v‖ := by ring

private lemma abs_iterInt4_le (v : L2Ioo) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |iterInt4 v x| ≤ 16 * ‖v‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := x)
    (C := 8 * ‖v‖) (fun s hs ↦ by
      rw [Set.uIoc_of_le hx.1] at hs
      rw [Real.norm_eq_abs]
      exact abs_iterInt3_le v ⟨hs.1.le, hs.2.trans hx.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - (-1))] at h
  calc
    |iterInt4 v x| ≤ 8 * ‖v‖ * (x - (-1)) := h
    _ ≤ 8 * ‖v‖ * 2 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
    _ = 16 * ‖v‖ := by ring

private lemma abs_fourFoldC2_le (v : L2Ioo) : |fourFoldC2 v| ≤ 16 * ‖v‖ := by
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have h4 := abs_iterInt4_le v h1
  have h3 := abs_iterInt3_le v h1
  calc
    |fourFoldC2 v| ≤ |-(3 / 4 : ℝ) * iterInt4 v 1| + |(1 / 2 : ℝ) * iterInt3 v 1| :=
      abs_add_le _ _
    _ = (3 / 4 : ℝ) * |iterInt4 v 1| + (1 / 2 : ℝ) * |iterInt3 v 1| := by
      simp only [abs_mul]
      norm_num
    _ ≤ (3 / 4 : ℝ) * (16 * ‖v‖) + (1 / 2 : ℝ) * (8 * ‖v‖) := by linarith
    _ = 16 * ‖v‖ := by ring

theorem abs_fourFoldC3_le (v : L2Ioo) : |fourFoldC3 v| ≤ 6 * ‖v‖ := by
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have h4 := abs_iterInt4_le v h1
  have h3 := abs_iterInt3_le v h1
  calc
    |fourFoldC3 v| ≤ |(1 / 4 : ℝ) * iterInt4 v 1| + |(1 / 4 : ℝ) * iterInt3 v 1| :=
      abs_sub _ _
    _ = (1 / 4 : ℝ) * |iterInt4 v 1| + (1 / 4 : ℝ) * |iterInt3 v 1| := by
      simp only [abs_mul]
      norm_num
    _ ≤ (1 / 4 : ℝ) * (16 * ‖v‖) + (1 / 4 : ℝ) * (8 * ‖v‖) := by linarith
    _ = 6 * ‖v‖ := by ring

private lemma abs_fourFoldDeriv2_le (v : L2Ioo) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |fourFoldDeriv2 v x| ≤ 108 * ‖v‖ := by
  have h2 := abs_iterInt2_le v hx
  have hc2 := abs_fourFoldC2_le v
  have hc3 := abs_fourFoldC3_le v
  have hx1 : |x + 1| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  calc
    |fourFoldDeriv2 v x| ≤ |iterInt2 v x + 2 * fourFoldC2 v| + |6 * fourFoldC3 v * (x + 1)| :=
      abs_add_le _ _
    _ ≤ |iterInt2 v x| + |2 * fourFoldC2 v| + |6 * fourFoldC3 v * (x + 1)| := by
      linarith [abs_add_le (iterInt2 v x) (2 * fourFoldC2 v)]
    _ = |iterInt2 v x| + 2 * |fourFoldC2 v| + 6 * |fourFoldC3 v| * |x + 1| := by
      simp only [abs_mul, mul_assoc]
      norm_num
    _ ≤ 4 * ‖v‖ + 2 * (16 * ‖v‖) + 6 * (6 * ‖v‖) * 2 := by
      have hmul : 6 * |fourFoldC3 v| * |x + 1| ≤ 6 * (6 * ‖v‖) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc3 (by norm_num)) hx1 (abs_nonneg _) (by positivity)
      linarith
    _ = 108 * ‖v‖ := by ring

/-- **Continuous boundary-corrected four-fold integration preconditioner
`R : L²(-1, 1) →L[ℝ] H²₀(-1, 1)` (`main_plain.tex` lines 1498–1512)**. -/
@[expose]
noncomputable def fourFoldPrecondL : L2Ioo →L[ℝ] H20Ioo :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fourFoldH2 v, fourFoldH2_mem_H20Ioo v⟩
      map_add' := fun v w ↦ Subtype.ext (fourFoldH2_add v w)
      map_smul' := fun r v ↦ Subtype.ext (fourFoldH2_smul r v) }
    1080
    fun v ↦ by
      let u : H20Ioo := ⟨fourFoldH2 v, fourFoldH2_mem_H20Ioo v⟩
      have hcoer := biharmonicWeakForm_coercive u
      rw [biharmonicWeakForm_def, real_inner_self_eq_norm_sq] at hcoer
      have h2_norm_sq : ‖h2SecondDerivL u.1‖ ^ 2 ≤ (216 * ‖v‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hae := (fourFoldH2_spec v).2.2
        have hae2 := TauCeti.Wkp.gradient_derivW1pL_ae (a := -1) (b := 1) (p := 2) u.1
        have hpoint : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1),
            (h2SecondDerivL u.1 : ℝ → ℝ) x * (h2SecondDerivL u.1 : ℝ → ℝ) x ≤
              (108 * ‖v‖) ^ 2 := by
          filter_upwards [hae, hae2, ae_restrict_mem measurableSet_Ioo] with x hx hx2 hxIoo
          have hval : (h2SecondDerivL u.1 : ℝ → ℝ) x = fourFoldDeriv2 v x := by
            rw [h2SecondDerivL_apply, hx2, hx]
          rw [hval, ← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_fourFoldDeriv2_le v (Set.Ioo_subset_Icc_self hxIoo)) 2
        have hint_lhs : Integrable
            (fun x ↦ (h2SecondDerivL u.1 : ℝ → ℝ) x * (h2SecondDerivL u.1 : ℝ → ℝ) x)
            (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
          by simpa only [sq] using (Lp.memLp (h2SecondDerivL u.1)).integrable_sq
        have hint_rhs : Integrable (fun _ : ℝ ↦ (108 * ‖v‖) ^ 2)
            (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
          have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
          exact integrable_const _
        have hle := integral_mono_ae hint_lhs hint_rhs hpoint
        have hconst : (∫ _ in Set.Ioo (-1 : ℝ) 1, (108 * ‖v‖) ^ 2) = 2 * (108 * ‖v‖) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by norm_num)]
          norm_num
        have hcongr_in : (∫ x in Set.Ioo (-1 : ℝ) 1,
            ⟪(h2SecondDerivL u.1 : ℝ → ℝ) x, (h2SecondDerivL u.1 : ℝ → ℝ) x⟫) =
            ∫ x in Set.Ioo (-1 : ℝ) 1,
              (h2SecondDerivL u.1 : ℝ → ℝ) x * (h2SecondDerivL u.1 : ℝ → ℝ) x :=
          setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
            simp only [RCLike.inner_apply, conj_trivial]
        change (∫ x in Set.Ioo (-1 : ℝ) 1,
            ⟪(h2SecondDerivL u.1 : ℝ → ℝ) x, (h2SecondDerivL u.1 : ℝ → ℝ) x⟫) ≤ (216 * ‖v‖) ^ 2
        rw [hcongr_in]
        nlinarith [sq_nonneg ‖v‖]
      have hu_sq : ‖u‖ ^ 2 ≤ (1080 * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
      change ‖u‖ ≤ 1080 * ‖v‖
      nlinarith [norm_nonneg u, norm_nonneg v]

theorem fourFoldPrecondL_apply (v : L2Ioo) :
    (fourFoldPrecondL v : H2Ioo) = fourFoldH2 v := rfl

/-- **Biharmonic FOP identity** (`\mathcal{L}_1 \mathcal{R} = \mathcal{I}`, `main_plain.tex`
lines 1532 & 1749): for every `w ∈ H²₀(-1, 1)` and `v ∈ L²(-1, 1)`,
`biharmonicWeakForm w.1 (fourFoldPrecondL v).1 = ⟪h2ValueL w.1, v⟫`. -/
theorem biharmonicWeakForm_fourFoldPrecondL (w : H20Ioo) (v : L2Ioo) :
    biharmonicWeakForm w.1 (fourFoldPrecondL v).1 = ⟪h2ValueL w.1, v⟫ := by
  rw [biharmonicWeakForm_def, L2.inner_def, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  let g : ℝ → ℝ := fourFoldDeriv2 v
  let g' : ℝ → ℝ := fourFoldDeriv3 v
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := by
    have := continuousOn_iterInt2 v; dsimp [g]; unfold fourFoldDeriv2; fun_prop
  have hg'_cont : ContinuousOn g' (Set.Icc (-1 : ℝ) 1) := by
    have := continuousOn_iterInt1 v; dsimp [g']; unfold fourFoldDeriv3; fun_prop
  have hg_weak : TauCeti.HasWeakLineDerivOn volume intervalOpen11 g g' 1 := by
    have h1 : TauCeti.HasWeakLineDerivOn volume intervalOpen11 (iterInt2 v) (iterInt1 v) 1 :=
      TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        ((continuousOn_iterInt1 v).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    have h2 := hasWeakLineDerivOn_continuous_of_hasDerivAt
      (f := fun x : ℝ ↦ 2 * fourFoldC2 v + 6 * fourFoldC3 v * (x + 1))
      (f' := fun _ : ℝ ↦ 6 * fourFoldC3 v)
      (by fun_prop) (by fun_prop) fun x ↦ by
        simpa using ((((hasDerivAt_id x).add_const 1).const_mul (6 * fourFoldC3 v)).const_add
          (2 * fourFoldC2 v))
    refine ((h1.add h2).congr_ae (Filter.EventuallyEq.of_eq ?_)).congr_ae_deriv
      (Filter.EventuallyEq.of_eq ?_)
    · ext x; simp only [g, fourFoldDeriv2, Pi.add_apply]; ring
    · ext x; simp only [g', fourFoldDeriv3, Pi.add_apply]
  have hg'_weak : TauCeti.HasWeakLineDerivOn volume intervalOpen11 g' (v : ℝ → ℝ) 1 := by
    have h1 : TauCeti.HasWeakLineDerivOn volume intervalOpen11 (iterInt1 v) (v : ℝ → ℝ) 1 :=
      TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_Ioo_of_L2 v)
    have h2 := hasWeakLineDerivOn_continuous_of_hasDerivAt
      (f := fun _ : ℝ ↦ 6 * fourFoldC3 v) (f' := fun _ : ℝ ↦ 0)
      (by fun_prop) (by fun_prop) fun x ↦ hasDerivAt_const x (6 * fourFoldC3 v)
    refine ((h1.add h2).congr_ae (Filter.EventuallyEq.of_eq ?_)).congr_ae_deriv
      (Filter.EventuallyEq.of_eq ?_)
    · ext x; simp only [g', fourFoldDeriv3, Pi.add_apply]
    · ext x; simp only [Pi.add_apply, add_zero]
  let dw : H1Ioo := TauCeti.Wkp.derivW1pL (-1) 1 2 w.1
  let w0 : H1Ioo := TauCeti.Wkp.firstOrder 1 w.1
  have hw_bd := (mem_H20Ioo_iff w.1).mp w.2
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply] at hw_bd
  have hdw_neg1 : TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real dw
      ⟨-1, by norm_num⟩ = 0 := by
    simpa [dw] using congrArg Prod.fst hw_bd.2
  have hdw_pos1 : TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real dw
      ⟨1, by norm_num⟩ = 0 := by
    simpa [dw] using congrArg Prod.snd hw_bd.2
  have hw0_neg1 : TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real w0
      ⟨-1, by norm_num⟩ = 0 := by
    simpa [w0] using congrArg Prod.fst hw_bd.1
  have hw0_pos1 : TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real w0
      ⟨1, by norm_num⟩ = 0 := by
    simpa [w0] using congrArg Prod.snd hw_bd.1
  let gH1 := h1OfContinuousWeakDeriv hg_cont (memLp_Ioo_of_continuousOn hg'_cont) hg_weak
  let g'H1 := h1OfContinuousWeakDeriv hg'_cont (Lp.memLp v) hg'_weak
  have hibp1 :=
    TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub neg_one_lt_one_real gH1 dw
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply] at hibp1
  dsimp only [gH1] at hibp1
  rw [intervalRepresentative_h1OfContinuousWeakDeriv hg_cont _ hg_weak ⟨1, by norm_num⟩,
    intervalRepresentative_h1OfContinuousWeakDeriv hg_cont _ hg_weak ⟨-1, by norm_num⟩,
    hdw_pos1, hdw_neg1, mul_zero, mul_zero, sub_self, zero_sub] at hibp1
  have hibp2 :=
    TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub neg_one_lt_one_real g'H1 w0
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply] at hibp2
  dsimp only [g'H1] at hibp2
  rw [intervalRepresentative_h1OfContinuousWeakDeriv hg'_cont _ hg'_weak ⟨1, by norm_num⟩,
    intervalRepresentative_h1OfContinuousWeakDeriv hg'_cont _ hg'_weak ⟨-1, by norm_num⟩,
    hw0_pos1, hw0_neg1, mul_zero, mul_zero, sub_self, zero_sub] at hibp2
  have hgrad_g'H1 : (TauCeti.W1p.gradient g'H1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      (v : ℝ → ℝ) := by
    dsimp only [g'H1]
    rw [gradient_h1OfContinuousWeakDeriv]
    exact (Lp.memLp v).coeFn_toLp
  have hstep0 :
      (∫ x in Set.Ioo (-1 : ℝ) 1,
        (h2SecondDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x * (h2SecondDerivL w.1 : ℝ → ℝ) x) =
      ∫ t in (-1 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real gH1
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le t) *
        (TauCeti.W1p.gradient dw : ℝ → ℝ) t := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one_real.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hu2 := (ae_restrict_iff' measurableSet_Ioo).mp (fourFoldH2_spec v).2.2
    have hgrad_pre := (ae_restrict_iff' measurableSet_Ioo).mp
      (TauCeti.Wkp.gradient_derivW1pL_ae (a := -1) (b := 1) (p := 2) (fourFoldH2 v))
    exact (hu2.and hgrad_pre).mono fun x ⟨hx, hgx⟩ hxIoo ↦ by
      have hval : (h2SecondDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x = g x := by
        rw [fourFoldPrecondL_apply, h2SecondDerivL_apply, hgx hxIoo, hx hxIoo]
      rw [hval,
        intervalRepresentative_h1OfContinuousWeakDeriv hg_cont _ hg_weak
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x),
        Set.projIcc_of_mem neg_one_lt_one_real.le (Set.Ioo_subset_Icc_self hxIoo),
        h2SecondDerivL_apply]
  have hstep1 :
      (∫ t in (-1 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real dw
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le t) *
        (TauCeti.W1p.gradient gH1 : ℝ → ℝ) t) =
      ∫ t in (-1 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real g'H1
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le t) *
        (TauCeti.W1p.gradient w0 : ℝ → ℝ) t := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one_real.le,
      intervalIntegral.integral_of_le neg_one_lt_one_real.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hgg'0 := (ae_restrict_iff' measurableSet_Ioo).mp
      (memLp_Ioo_of_continuousOn hg'_cont).coeFn_toLp
    have hwgrad0 := (ae_restrict_iff' measurableSet_Ioo).mp
      (TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL
        (p := 2) neg_one_lt_one_real w.1)
    exact (hgg'0.and hwgrad0).mono fun x ⟨hgg', hwgrad⟩ hxIoo ↦ by
      have hproj := Set.projIcc_of_mem neg_one_lt_one_real.le (Set.Ioo_subset_Icc_self hxIoo)
      have hrep_dw :
          TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real dw
            (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x) =
          (TauCeti.W1p.gradient w0 : ℝ → ℝ) x := by
        dsimp [dw, w0]
        rw [TauCeti.Wkp.gradient_firstOrder_one, TauCeti.Wkp.iteratedGradient_zero,
          ← TauCeti.Wkp.derivIntervalRepresentativeL_def neg_one_lt_one_real w.1]
        exact (hwgrad hxIoo).symm
      have hgrad_gH1 : (TauCeti.W1p.gradient gH1 : ℝ → ℝ) x = g' x := by
        dsimp only [gH1]
        rw [gradient_h1OfContinuousWeakDeriv]
        exact hgg' hxIoo
      have hrep_g'H1 :
          TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real g'H1
            (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x) = g' x := by
        rw [intervalRepresentative_h1OfContinuousWeakDeriv hg'_cont _ hg'_weak, hproj]
      rw [hrep_dw, hgrad_gH1, hrep_g'H1, mul_comm]
  have hstep2 :
      (∫ t in (-1 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real w0
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le t) *
        (TauCeti.W1p.gradient g'H1 : ℝ → ℝ) t) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, (v : ℝ → ℝ) x * (h2ValueL w.1 : ℝ → ℝ) x := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one_real.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hwrep0 := (ae_restrict_iff' measurableSet_Ioo).mp
      ((TauCeti.W1p.intervalRepresentativeL_eq_iff (p := 2) neg_one_lt_one_real w0
        (TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real w0)).mp rfl)
    have hg'v0 := (ae_restrict_iff' measurableSet_Ioo).mp hgrad_g'H1
    exact (hwrep0.and hg'v0).mono fun x ⟨hwrep, hg'v⟩ hxIoo ↦ by
      have hwrep' := hwrep hxIoo
      dsimp only at hwrep'
      have hval_w : (TauCeti.W1p.value w0 : ℝ → ℝ) x = (h2ValueL w.1 : ℝ → ℝ) x := by
        dsimp only [w0]
        rw [TauCeti.Wkp.value_firstOrder 1, h2ValueL_apply]
      rw [← hwrep', hval_w, hg'v hxIoo, mul_comm]
  have hibp1' :
      (∫ t in (-1 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real gH1
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le t) *
        (TauCeti.W1p.gradient dw : ℝ → ℝ) t) =
      -(∫ t in (-1 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real dw
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le t) *
        (TauCeti.W1p.gradient gH1 : ℝ → ℝ) t) := by
    rw [hibp1]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  have hibp2' :
      (∫ t in (-1 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real g'H1
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le t) *
        (TauCeti.W1p.gradient w0 : ℝ → ℝ) t) =
      -(∫ t in (-1 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real w0
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le t) *
        (TauCeti.W1p.gradient g'H1 : ℝ → ℝ) t) := by
    rw [hibp2]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  linarith [hstep0, hibp1', hstep1, hibp2', hstep2]

/-- FOP-transformed cubic Hermite trial basis functions `Φ_p = R φ_p ∈ H²₀(-1, 1)`
(`main_plain.tex` lines 1503 & 1513). -/
@[expose]
noncomputable def hermiteTransformedBasisH20 (n : ℕ) (p : Fin n × Fin 2) : H20Ioo :=
  fourFoldPrecondL (h2ValueL (hermiteBasisH2 n p))

theorem hermiteTransformedBasisH20_def (n : ℕ) (p : Fin n × Fin 2) :
    hermiteTransformedBasisH20 n p = fourFoldPrecondL (h2ValueL (hermiteBasisH2 n p)) := rfl

/-- **Exact system-matrix reduction (`L̃_{1h} = M_n`, `main_plain.tex` lines 1489 & 1749)**:
For the biharmonic operator `a₁`, `a₁(φ_p, R φ_q) = ⟪φ_p, φ_q⟫_{L²(-1, 1)} = M_n[p, q]`. -/
theorem biharmonicWeakForm_hermiteTransformedBasisH20 (n : ℕ) (p q : Fin n × Fin 2) :
    biharmonicWeakForm (hermiteBasisH20 n p).1 (hermiteTransformedBasisH20 n q).1 =
      hermiteMassMatrix n p q := by
  rw [hermiteTransformedBasisH20, biharmonicWeakForm_fourFoldPrecondL (hermiteBasisH20 n p)]
  exact inner_h2ValueL_hermiteBasisH2 n p q

/-- **Right FOP endomorphism coercivity & continuity (`eq:condFop1`, `main_plain.tex` line 1586)**:
Under the `H⁻²(-1, 1)` energy norm `‖v‖_{H⁻²} = ‖(R v)''‖_{L²}`,
`1 * ‖v‖_{H⁻²}² ≤ |a₁(R v, R v)| ≤ 1 * ‖v‖_{H⁻²}²` for all `v ∈ L²(-1, 1)`. -/
theorem biharmonic_fop_endomorphism_right (v : L2Ioo) :
    1 * ‖h2SecondDerivL (fourFoldPrecondL v).1‖ ^ 2 ≤
      |biharmonicWeakForm (fourFoldPrecondL v).1 (fourFoldPrecondL v).1| ∧
    |biharmonicWeakForm (fourFoldPrecondL v).1 (fourFoldPrecondL v).1| ≤
      1 * ‖h2SecondDerivL (fourFoldPrecondL v).1‖ ^ 2 := by
  rw [biharmonicWeakForm_def, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- **Left FOP endomorphism coercivity & continuity (`eq:condFop2`, `main_plain.tex` line 1595)**:
`(1 / 21 : ℝ) * ‖w‖_{H²}² ≤ |a₁(w, w)| ≤ 1 * ‖w‖_{H²}²` for all `w ∈ H²₀(-1, 1)`. -/
theorem biharmonic_fop_endomorphism_left (w : H20Ioo) :
    (1 / 21 : ℝ) * ‖w‖ ^ 2 ≤ |biharmonicWeakForm w.1 w.1| ∧
      |biharmonicWeakForm w.1 w.1| ≤ 1 * ‖w‖ ^ 2 := by
  have hcoer := biharmonicWeakForm_coercive w
  have hnonneg : 0 ≤ biharmonicWeakForm w.1 w.1 := by
    rw [biharmonicWeakForm_def, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  rw [abs_of_nonneg hnonneg]
  refine ⟨hcoer, ?_⟩
  rw [biharmonicWeakForm_def, real_inner_self_eq_norm_sq, one_mul]
  change ‖h2SecondDerivL w.1‖ ^ 2 ≤ ‖w.1‖ ^ 2
  rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 w.1,
    ← norm_h2SecondDerivL_eq w.1]
  linarith [sq_nonneg ‖TauCeti.Wkp.lowerOrder 1 w.1‖]

theorem hasWeakLineDerivOn_fourFoldDeriv2 (v : L2Ioo) :
    TauCeti.HasWeakLineDerivOn volume intervalOpen11 (fourFoldDeriv2 v) (fourFoldDeriv3 v) 1 := by
  have h1 : TauCeti.HasWeakLineDerivOn volume intervalOpen11 (iterInt2 v) (iterInt1 v) 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left
      ((continuousOn_iterInt1 v).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  have h2 := hasWeakLineDerivOn_continuous_of_hasDerivAt
    (f := fun x : ℝ ↦ 2 * fourFoldC2 v + 6 * fourFoldC3 v * (x + 1))
    (f' := fun _ : ℝ ↦ 6 * fourFoldC3 v)
    (by fun_prop) (by fun_prop) fun x ↦ by
      simpa using ((((hasDerivAt_id x).add_const 1).const_mul (6 * fourFoldC3 v)).const_add
        (2 * fourFoldC2 v))
  refine ((h1.add h2).congr_ae (Filter.EventuallyEq.of_eq ?_)).congr_ae_deriv
    (Filter.EventuallyEq.of_eq ?_)
  · ext x; simp only [fourFoldDeriv2, Pi.add_apply]; ring
  · ext x; simp only [fourFoldDeriv3, Pi.add_apply]

theorem continuousOn_fourFoldDeriv2 (v : L2Ioo) :
    ContinuousOn (fourFoldDeriv2 v) (Set.Icc (-1 : ℝ) 1) := by
  have := continuousOn_iterInt2 v; unfold fourFoldDeriv2; fun_prop

theorem continuousOn_fourFoldDeriv3 (v : L2Ioo) :
    ContinuousOn (fourFoldDeriv3 v) (Set.Icc (-1 : ℝ) 1) := by
  have := continuousOn_iterInt1 v; unfold fourFoldDeriv3; fun_prop

theorem hasWeakLineDerivOn_fourFoldDeriv3 (v : L2Ioo) :
    TauCeti.HasWeakLineDerivOn volume intervalOpen11 (fourFoldDeriv3 v) (v : ℝ → ℝ) 1 := by
  have h1 : TauCeti.HasWeakLineDerivOn volume intervalOpen11 (iterInt1 v) (v : ℝ → ℝ) 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_Ioo_of_L2 v)
  have h2 := hasWeakLineDerivOn_continuous_of_hasDerivAt
    (f := fun _ : ℝ ↦ 6 * fourFoldC3 v) (f' := fun _ : ℝ ↦ 0)
    (by fun_prop) (by fun_prop) fun x ↦ hasDerivAt_const x (6 * fourFoldC3 v)
  refine ((h1.add h2).congr_ae (Filter.EventuallyEq.of_eq ?_)).congr_ae_deriv
    (Filter.EventuallyEq.of_eq ?_)
  · ext x; simp only [fourFoldDeriv3, Pi.add_apply]
  · ext x; simp only [Pi.add_apply, add_zero]

theorem fourFoldDeriv2_fourFoldH2_ae (v : L2Ioo) :
    (h2SecondDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fourFoldDeriv2 v := by
  filter_upwards [(fourFoldH2_spec v).2.2,
    TauCeti.Wkp.gradient_derivW1pL_ae (a := -1) (b := 1) (p := 2) (fourFoldH2 v)] with x hx hgx
  rw [fourFoldPrecondL_apply, h2SecondDerivL_apply, hgx, hx]

theorem fourFoldDeriv1_fourFoldH2_ae (v : L2Ioo) :
    (h2FirstDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fourFoldDeriv1 v := by
  filter_upwards [(fourFoldH2_spec v).2.1] with x hx
  rw [fourFoldPrecondL_apply, h2FirstDerivL_apply, hx]

theorem fourFoldValue_fourFoldH2_ae (v : L2Ioo) :
    (h2ValueL (fourFoldPrecondL v).1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fourFoldRaw v := by
  filter_upwards [(fourFoldH2_spec v).1] with x hx
  rw [fourFoldPrecondL_apply, h2ValueL_apply, hx]

theorem fourFoldDeriv2_add {v w : L2Ioo} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    fourFoldDeriv2 (v + w) x = fourFoldDeriv2 v x + fourFoldDeriv2 w x := by
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  simp only [fourFoldDeriv2, fourFoldC2, fourFoldC3,
    iterInt2_add hx, iterInt4_add h1, iterInt3_add h1]
  ring

theorem fourFoldDeriv2_smul (r : ℝ) (v : L2Ioo) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    fourFoldDeriv2 (r • v) x = r * fourFoldDeriv2 v x := by
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  simp only [fourFoldDeriv2, fourFoldC2, fourFoldC3,
    iterInt2_smul r v hx, iterInt4_smul r v h1, iterInt3_smul r v h1]
  ring

end FourFoldIntegration

end Papers.arxiv_2105_07963
