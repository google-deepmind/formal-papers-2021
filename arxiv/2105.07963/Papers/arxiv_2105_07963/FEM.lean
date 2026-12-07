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

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.NumericalAnalysis.FiniteElement.QuasimatrixConditioning
public import Papers.arxiv_2105_07963.FEMPrecond
public import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fourth-Order FEM Conditioning and Compact Lower-Order Perturbations (Section 5.2–5.3)

Formalization of the finite-element conditioning results and compact lower-order perturbation
from Section 5.2–5.3 of Mohr, Nakatsukasa, and Urzúa-Torres, *Full operator preconditioning and
the accuracy of solving linear systems* (`arXiv:2105.07963v1`,
`main_plain.tex`, lines 1660–1833):

1. **Compact lower-order perturbation (Remark 5.5, `eq:LRpertI`)**:
   Continuous operators `fourFoldValueL`, `fourFoldDeriv1L`, `fourFoldDeriv2L`, `fourFoldDeriv3L`,
   their almost-everywhere and weak-derivative identification with `fourFoldRaw`, `fourFoldDeriv1`,
   `fourFoldDeriv2`, `fourFoldDeriv3`, their compactness on `L²(-1, 1)` via Rellich–Kondrachov
   (`TauCeti.W1p.isCompactOperator_valueL_interval` and
   `TauCeti.Wkp.isCompactOperator_valueL_interval`), compactness of `fourthOrderCompactPerturbation`
   (`isCompactOperator_fourthOrderCompactPerturbation`), and the exact operator identity
   `fourthOrderWeakForm_fourFoldPrecondL_eq_inner_id_add` proving
   `a(w, R v) = ⟪w, (I + K) v⟫_{L²(-1, 1)}`.
2. **Quasimatrix & perturbed-identity conditioning (`thm:Cond`, `thm:IKrev`)**:
   General Galerkin conditioning `thm_Cond` (`thm_Cond_qr`), uniform biharmonic FOP conditioning
   `biharmonic_fop_cond_le` (`κ₂(L̃_{1h}) ≤ 210` for all `n ≥ 1`), perturbed-identity
   conditioning `cor_IKrev` (`cor_IKrev_qr`), and the Remark 5.5 + Corollary 5.3 FEM bridge
   `fourthOrder_fop_cond_le`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2105_07963`:
* `fourFoldValueL`, `fourFoldDeriv1L`, `fourFoldDeriv2L`, `fourFoldDeriv3L`,
  `fourFoldValueL_apply_ae`, `fourFoldDeriv1L_apply_ae`, `fourFoldDeriv2L_apply_ae`,
  `fourFoldDeriv3L_apply_ae`, `hasWeakLineDerivOn_fourFoldDeriv2L`,
  `isCompactOperator_fourFoldValueL`, `isCompactOperator_fourFoldDeriv1L`,
  `isCompactOperator_fourFoldDeriv2L`, `isCompactOperator_fourFoldDeriv3L`,
  `bcfOnIcc`, `fourthOrderCompactPerturbation`, `isCompactOperator_fourthOrderCompactPerturbation`,
  `fourthOrderWeakForm_fourFoldPrecondL_eq_inner_id_add`.
* `thm_Cond`, `thm_Cond_qr`, `biharmonic_fop_cond_le`, `cor_IKrev`, `cor_IKrev_qr`,
  `fourthOrder_fop_cond_le`.

## Source correspondence

`main_plain.tex`, Section 5 (``):
* Sec. 5.2 (``, ``, lines 1664–1750): `thm_Cond`, `thm_Cond_qr`,
  `biharmonic_fop_cond_le`.
* Sec. 5.3 (``, ``, ``, Remark 5.5,
  lines 1757–1818): `cor_IKrev`, `cor_IKrev_qr`, `fourthOrderCompactPerturbation`,
  `isCompactOperator_fourthOrderCompactPerturbation`,
  `fourthOrderWeakForm_fourFoldPrecondL_eq_inner_id_add`, `fourthOrder_fop_cond_le`.

## Formalization Notes

See `Papers/arxiv_2105_07963/HermiteMass.lean` and `Papers/arxiv_2105_07963/README.md` for the
Section 5.2 (``, line 1625) counterexample and repaired `κ₂(M) ≤ 210` bound used
in `biharmonic_fop_cond_le`.
-/

public section

open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2105_07963

open MeasureTheory

/-! ### Compact Lower-Order Perturbation (`Remark 5.5`) and Conditioning Theorems -/

section CompactPerturbationAndConditioning

private noncomputable def iterInt1H1 (v : L2Ioo) : H1Ioo :=
  h1OfContinuousWeakDeriv (continuousOn_iterInt1 v) (Lp.memLp v) (hasWeakLineDerivOn_iterInt1 v)

private lemma iterInt1H1_add (v w : L2Ioo) : iterInt1H1 (v + w) = iterInt1H1 v + iterInt1H1 w := by
  apply TauCeti.W1p.intervalRepresentativeL_injective (p := 2) neg_one_lt_one_real
  rw [map_add]
  ext t
  change TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
      (h1OfContinuousWeakDeriv _ _ _) t =
    TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
      (h1OfContinuousWeakDeriv _ _ _) t +
    TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
      (h1OfContinuousWeakDeriv _ _ _) t
  rw [intervalRepresentative_h1OfContinuousWeakDeriv,
    intervalRepresentative_h1OfContinuousWeakDeriv,
    intervalRepresentative_h1OfContinuousWeakDeriv]
  exact iterInt1_add t.2

private lemma iterInt1H1_smul (r : ℝ) (v : L2Ioo) : iterInt1H1 (r • v) = r • iterInt1H1 v := by
  apply TauCeti.W1p.intervalRepresentativeL_injective (p := 2) neg_one_lt_one_real
  rw [map_smul]
  ext t
  change TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
      (h1OfContinuousWeakDeriv _ _ _) t =
    r * TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
      (h1OfContinuousWeakDeriv _ _ _) t
  rw [intervalRepresentative_h1OfContinuousWeakDeriv,
    intervalRepresentative_h1OfContinuousWeakDeriv]
  exact iterInt1_smul r v t.2

private noncomputable def iterInt1H1L : L2Ioo →L[ℝ] H1Ioo :=
  LinearMap.mkContinuous
    { toFun := iterInt1H1
      map_add' := iterInt1H1_add
      map_smul' := iterInt1H1_smul }
    3
    fun v ↦ by
      have hgrad : TauCeti.W1p.gradient (iterInt1H1 v) = v := by
        change TauCeti.W1p.gradient
          (h1OfContinuousWeakDeriv (continuousOn_iterInt1 v) (Lp.memLp v)
            (hasWeakLineDerivOn_iterInt1 v)) = v
        rw [gradient_h1OfContinuousWeakDeriv, Lp.toLp_coeFn]
      have hval_sq : ‖TauCeti.W1p.value (iterInt1H1 v)‖ ^ 2 ≤ 8 * ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hae := value_h1OfContinuousWeakDeriv_ae (continuousOn_iterInt1 v) (Lp.memLp v)
          (hasWeakLineDerivOn_iterInt1 v)
        have hpoint : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1),
            (TauCeti.W1p.value (iterInt1H1 v) : ℝ → ℝ) x *
              (TauCeti.W1p.value (iterInt1H1 v) : ℝ → ℝ) x ≤ (2 * ‖v‖) ^ 2 := by
          filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
          change (TauCeti.W1p.value (h1OfContinuousWeakDeriv _ _ _) : ℝ → ℝ) x *
            (TauCeti.W1p.value (h1OfContinuousWeakDeriv _ _ _) : ℝ → ℝ) x ≤ (2 * ‖v‖) ^ 2
          rw [hx, ← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_iterInt1_le v (Set.Ioo_subset_Icc_self hxIoo)) 2
        have hint_lhs : Integrable
            (fun x ↦ (TauCeti.W1p.value (iterInt1H1 v) : ℝ → ℝ) x *
              (TauCeti.W1p.value (iterInt1H1 v) : ℝ → ℝ) x)
            (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
          change Integrable
            (fun x ↦ (TauCeti.W1p.value (iterInt1H1 v) : ℝ → ℝ) x *
              (TauCeti.W1p.value (iterInt1H1 v) : ℝ → ℝ) x)
            (volume.restrict intervalOpen11)
          simpa only [sq] using (Lp.memLp (TauCeti.W1p.value (iterInt1H1 v))).integrable_sq
        have hint_rhs : Integrable (fun _ : ℝ ↦ (2 * ‖v‖) ^ 2)
            (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
          have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
          exact integrable_const _
        have hle := integral_mono_ae hint_lhs hint_rhs hpoint
        have hconst : (∫ _ in Set.Ioo (-1 : ℝ) 1, (2 * ‖v‖) ^ 2) = 2 * (2 * ‖v‖) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by norm_num)]
          norm_num
        have hcongr_in : (∫ x in Set.Ioo (-1 : ℝ) 1,
            ⟪(TauCeti.W1p.value (iterInt1H1 v) : ℝ → ℝ) x,
              (TauCeti.W1p.value (iterInt1H1 v) : ℝ → ℝ) x⟫) =
            ∫ x in Set.Ioo (-1 : ℝ) 1,
              (TauCeti.W1p.value (iterInt1H1 v) : ℝ → ℝ) x *
                (TauCeti.W1p.value (iterInt1H1 v) : ℝ → ℝ) x :=
          setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
            simp only [RCLike.inner_apply, conj_trivial]
        change (∫ x in Set.Ioo (-1 : ℝ) 1,
            ⟪(TauCeti.W1p.value (iterInt1H1 v) : ℝ → ℝ) x,
              (TauCeti.W1p.value (iterInt1H1 v) : ℝ → ℝ) x⟫) ≤ 8 * ‖v‖ ^ 2
        rw [hcongr_in]
        nlinarith [sq_nonneg ‖v‖]
      have hsq : ‖iterInt1H1 v‖ ^ 2 ≤ (3 * ‖v‖) ^ 2 := by
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hgrad]
        nlinarith [sq_nonneg ‖v‖]
      change ‖iterInt1H1 v‖ ≤ 3 * ‖v‖
      nlinarith [norm_nonneg (iterInt1H1 v), norm_nonneg v]

private noncomputable def fourFoldC3L : L2Ioo →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ 6 * fourFoldC3 v
      map_add' := fun v w ↦ by
        have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
        rw [fourFoldC3_def, fourFoldC3_def, fourFoldC3_def, iterInt4_add h1, iterInt3_add h1]
        ring
      map_smul' := fun r v ↦ by
        have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
        rw [RingHom.id_apply, smul_eq_mul, fourFoldC3_def, fourFoldC3_def,
          iterInt4_smul r v h1, iterInt3_smul r v h1]
        ring }
    36
    fun v ↦ by
      change |6 * fourFoldC3 v| ≤ 36 * ‖v‖
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith [abs_fourFoldC3_le v]

/-- Value operator `v ↦ R v : L²(-1, 1) →L[ℝ] L²(-1, 1)`. -/
noncomputable def fourFoldValueL : L2Ioo →L[ℝ] L2Ioo :=
  h2ValueL.comp (H20Ioo.subtypeL.comp fourFoldPrecondL)

/-- First-derivative operator `v ↦ (R v)' : L²(-1, 1) →L[ℝ] L²(-1, 1)`. -/
noncomputable def fourFoldDeriv1L : L2Ioo →L[ℝ] L2Ioo :=
  (TauCeti.W1p.valueL (mu := volume) (Omega := intervalOpen11) (p := 2)).comp
    ((TauCeti.Wkp.derivW1pL (-1) 1 2).comp (H20Ioo.subtypeL.comp fourFoldPrecondL))

/-- Second-derivative operator `v ↦ (R v)'' : L²(-1, 1) →L[ℝ] L²(-1, 1)`. -/
noncomputable def fourFoldDeriv2L : L2Ioo →L[ℝ] L2Ioo :=
  h2SecondDerivL.comp (H20Ioo.subtypeL.comp fourFoldPrecondL)

/-- Third-derivative operator `v ↦ (R v)''' = I₁(v) + 6 c₃(v) : L²(-1, 1) →L[ℝ] L²(-1, 1)`. -/
noncomputable def fourFoldDeriv3L : L2Ioo →L[ℝ] L2Ioo :=
  (TauCeti.W1p.valueL (mu := volume) (Omega := intervalOpen11) (p := 2)).comp iterInt1H1L +
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      ((memLp_Ioo_of_continuousOn continuousOn_const).toLp (fun _ : ℝ ↦ (1 : ℝ)))).comp
        fourFoldC3L

theorem isCompactOperator_fourFoldValueL : IsCompactOperator fourFoldValueL :=
  (TauCeti.Wkp.isCompactOperator_valueL_interval (by norm_num) neg_one_lt_one_real
    (by norm_num)).comp_clm _

theorem isCompactOperator_fourFoldDeriv1L : IsCompactOperator fourFoldDeriv1L :=
  (TauCeti.W1p.isCompactOperator_valueL_interval (by norm_num) neg_one_lt_one_real).comp_clm _

theorem isCompactOperator_fourFoldDeriv3L : IsCompactOperator fourFoldDeriv3L :=
  ((TauCeti.W1p.isCompactOperator_valueL_interval (by norm_num) neg_one_lt_one_real).comp_clm
    iterInt1H1L).add
    (((isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.id ℝ ℝ)).clm_comp
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        ((memLp_Ioo_of_continuousOn continuousOn_const).toLp
          (fun _ : ℝ ↦ (1 : ℝ))))).comp_clm fourFoldC3L)

/-- Value operator `fourFoldValueL v` agrees a.e. on `(-1, 1)` with `fourFoldRaw v`. -/
theorem fourFoldValueL_apply_ae (v : L2Ioo) :
    (fourFoldValueL v : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fourFoldRaw v :=
  fourFoldValue_fourFoldH2_ae v

/-- First-derivative operator `fourFoldDeriv1L v` agrees a.e. on `(-1, 1)` with
`fourFoldDeriv1 v`. -/
theorem fourFoldDeriv1L_apply_ae (v : L2Ioo) :
    (fourFoldDeriv1L v : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fourFoldDeriv1 v := by
  have hval : fourFoldDeriv1L v =
      TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (fourFoldPrecondL v).1) := by
    change TauCeti.W1p.valueL (TauCeti.Wkp.derivW1pL (-1) 1 2 (fourFoldPrecondL v).1) = _
    rw [TauCeti.W1p.valueL_apply, TauCeti.Wkp.value_derivW1pL]
  rw [hval]
  exact (fourFoldH2_spec v).2.1

/-- Second-derivative operator `fourFoldDeriv2L v` agrees a.e. on `(-1, 1)` with
`fourFoldDeriv2 v`. -/
theorem fourFoldDeriv2L_apply_ae (v : L2Ioo) :
    (fourFoldDeriv2L v : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fourFoldDeriv2 v :=
  fourFoldDeriv2_fourFoldH2_ae v

/-- Third-derivative operator `fourFoldDeriv3L v` agrees a.e. on `(-1, 1)` with
`fourFoldDeriv3 v`. -/
theorem fourFoldDeriv3L_apply_ae (v : L2Ioo) :
    (fourFoldDeriv3L v : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fourFoldDeriv3 v := by
  have h1 :
      (((TauCeti.W1p.valueL (mu := volume) (Omega := intervalOpen11) (p := 2))
          (iterInt1H1L v) : L2Ioo) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        iterInt1 v := by
    rw [TauCeti.W1p.valueL_apply]
    exact value_h1OfContinuousWeakDeriv_ae (continuousOn_iterInt1 v) (Lp.memLp v)
      (hasWeakLineDerivOn_iterInt1 v)
  have h2 :
      (((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          ((memLp_Ioo_of_continuousOn continuousOn_const).toLp (fun _ : ℝ ↦ (1 : ℝ))))
          (fourFoldC3L v) : L2Ioo) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun _ : ℝ ↦ 6 * fourFoldC3 v := by
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    have hsc : fourFoldC3L v = 6 * fourFoldC3 v := rfl
    rw [hsc]
    filter_upwards [Lp.coeFn_smul (6 * fourFoldC3 v)
        ((memLp_Ioo_of_continuousOn continuousOn_const).toLp (fun _ : ℝ ↦ (1 : ℝ))),
      (memLp_Ioo_of_continuousOn continuousOn_const).coeFn_toLp] with x hxs hx1
    rw [hxs, Pi.smul_apply, hx1, smul_eq_mul, mul_one]
  have hadd : (fourFoldDeriv3L v : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      (((TauCeti.W1p.valueL (mu := volume) (Omega := intervalOpen11) (p := 2))
          (iterInt1H1L v) : L2Ioo) : ℝ → ℝ) +
      (((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          ((memLp_Ioo_of_continuousOn continuousOn_const).toLp (fun _ : ℝ ↦ (1 : ℝ))))
          (fourFoldC3L v) : L2Ioo) : ℝ → ℝ) := by
    change ((_ + _ : L2Ioo) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] _
    exact Lp.coeFn_add _ _
  filter_upwards [hadd, h1, h2] with x hx h1x h2x
  rw [hx, Pi.add_apply, h1x, h2x]
  exact (fourFoldDeriv3_def v x).symm

/-- `fourFoldDeriv3L v` is the weak derivative on `(-1, 1)` of `fourFoldDeriv2L v`, and its
continuous representative is `fourFoldDeriv2 v`. -/
theorem hasWeakLineDerivOn_fourFoldDeriv2L (v : L2Ioo) :
    TauCeti.HasWeakLineDerivOn volume intervalOpen11 (fourFoldDeriv2L v : ℝ → ℝ)
      (fourFoldDeriv3L v : ℝ → ℝ) 1 :=
  ((hasWeakLineDerivOn_fourFoldDeriv2 v).congr_ae (fourFoldDeriv2L_apply_ae v).symm).congr_ae_deriv
    (fourFoldDeriv3L_apply_ae v).symm

private noncomputable def fourFoldDeriv2H1 (v : L2Ioo) : H1Ioo :=
  h1OfContinuousWeakDeriv (continuousOn_fourFoldDeriv2 v) (Lp.memLp (fourFoldDeriv3L v))
    (((hasWeakLineDerivOn_fourFoldDeriv2 v)).congr_ae_deriv (fourFoldDeriv3L_apply_ae v).symm)

private lemma fourFoldDeriv2H1_add (v w : L2Ioo) :
    fourFoldDeriv2H1 (v + w) = fourFoldDeriv2H1 v + fourFoldDeriv2H1 w := by
  apply TauCeti.W1p.intervalRepresentativeL_injective (p := 2) neg_one_lt_one_real
  rw [map_add]
  ext t
  change TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
      (h1OfContinuousWeakDeriv _ _ _) t =
    TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
      (h1OfContinuousWeakDeriv _ _ _) t +
    TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
      (h1OfContinuousWeakDeriv _ _ _) t
  rw [intervalRepresentative_h1OfContinuousWeakDeriv,
    intervalRepresentative_h1OfContinuousWeakDeriv,
    intervalRepresentative_h1OfContinuousWeakDeriv]
  exact fourFoldDeriv2_add t.2

private lemma fourFoldDeriv2H1_smul (r : ℝ) (v : L2Ioo) :
    fourFoldDeriv2H1 (r • v) = r • fourFoldDeriv2H1 v := by
  apply TauCeti.W1p.intervalRepresentativeL_injective (p := 2) neg_one_lt_one_real
  rw [map_smul]
  ext t
  change TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
      (h1OfContinuousWeakDeriv _ _ _) t =
    r * TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
      (h1OfContinuousWeakDeriv _ _ _) t
  rw [intervalRepresentative_h1OfContinuousWeakDeriv,
    intervalRepresentative_h1OfContinuousWeakDeriv]
  exact fourFoldDeriv2_smul r v t.2

private noncomputable def fourFoldDeriv2H1L : L2Ioo →L[ℝ] H1Ioo :=
  LinearMap.mkContinuous
    { toFun := fourFoldDeriv2H1
      map_add' := fourFoldDeriv2H1_add
      map_smul' := fourFoldDeriv2H1_smul }
    (‖(TauCeti.Wkp.derivW1pL (-1) 1 2).comp (H20Ioo.subtypeL.comp fourFoldPrecondL)‖ +
      ‖fourFoldDeriv3L‖ + 1)
    fun v ↦ by
      have hval : TauCeti.W1p.value (fourFoldDeriv2H1 v) = fourFoldDeriv2L v := by
        apply Lp.ext
        filter_upwards [value_h1OfContinuousWeakDeriv_ae _ _ _,
          fourFoldDeriv2L_apply_ae v] with x hx1 hx2
        exact hx1.trans hx2.symm
      have hgrad : TauCeti.W1p.gradient (fourFoldDeriv2H1 v) = fourFoldDeriv3L v := by
        change TauCeti.W1p.gradient (h1OfContinuousWeakDeriv _ _ _) = fourFoldDeriv3L v
        rw [gradient_h1OfContinuousWeakDeriv, Lp.toLp_coeFn]
      have hle_total : ‖fourFoldDeriv2L‖ ≤
          ‖(TauCeti.Wkp.derivW1pL (-1) 1 2).comp (H20Ioo.subtypeL.comp fourFoldPrecondL)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
        change ‖h2SecondDerivL (fourFoldPrecondL w).1‖ ≤ _
        rw [h2SecondDerivL_apply]
        refine (TauCeti.W1p.norm_gradient_le _).trans ?_
        exact ContinuousLinearMap.le_opNorm
          ((TauCeti.Wkp.derivW1pL (-1) 1 2).comp (H20Ioo.subtypeL.comp fourFoldPrecondL)) w
      calc ‖fourFoldDeriv2H1 v‖
          ≤ ‖TauCeti.W1p.value (fourFoldDeriv2H1 v)‖ +
            ‖TauCeti.W1p.gradient (fourFoldDeriv2H1 v)‖ :=
            TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
        _ = ‖fourFoldDeriv2L v‖ + ‖fourFoldDeriv3L v‖ := by rw [hval, hgrad]
        _ ≤ ‖fourFoldDeriv2L‖ * ‖v‖ + ‖fourFoldDeriv3L‖ * ‖v‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ v) (ContinuousLinearMap.le_opNorm _ v)
        _ ≤ (‖(TauCeti.Wkp.derivW1pL (-1) 1 2).comp (H20Ioo.subtypeL.comp fourFoldPrecondL)‖ +
              ‖fourFoldDeriv3L‖ + 1) * ‖v‖ := by
            have hv0 := norm_nonneg v
            nlinarith [hle_total]

private lemma fourFoldDeriv2L_eq_valueL_comp :
    fourFoldDeriv2L =
      (TauCeti.W1p.valueL (mu := volume) (Omega := intervalOpen11) (p := 2)).comp
        fourFoldDeriv2H1L := by
  ext1 v
  rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply]
  apply Lp.ext
  filter_upwards [fourFoldDeriv2L_apply_ae v,
    value_h1OfContinuousWeakDeriv_ae (continuousOn_fourFoldDeriv2 v)
      (Lp.memLp (fourFoldDeriv3L v))
      (((hasWeakLineDerivOn_fourFoldDeriv2 v)).congr_ae_deriv
        (fourFoldDeriv3L_apply_ae v).symm)] with x hx1 hx2
  exact hx1.trans hx2.symm

theorem isCompactOperator_fourFoldDeriv2L : IsCompactOperator fourFoldDeriv2L := by
  rw [fourFoldDeriv2L_eq_valueL_comp]
  exact (TauCeti.W1p.isCompactOperator_valueL_interval (by norm_num) neg_one_lt_one_real).comp_clm
    fourFoldDeriv2H1L

private noncomputable def mulL2OfBCF
    (a : BoundedContinuousFunction ℝ ℝ) : L2Ioo →L[ℝ] L2Ioo :=
  ((ContinuousLinearMap.mul ℝ ℝ).compLeftContinuousBounded ℝ a).mulLp
    (volume.restrict (Set.Ioo (-1 : ℝ) 1)) 2 ENNReal.ofNat_ne_top

private lemma mulL2OfBCF_apply_ae (a : BoundedContinuousFunction ℝ ℝ) (f : L2Ioo) :
    (mulL2OfBCF a f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun x ↦ a x * (f : ℝ → ℝ) x := by
  dsimp only [mulL2OfBCF]
  filter_upwards [BoundedContinuousFunction.coeFn_mulLp ENNReal.ofNat_ne_top
    ((ContinuousLinearMap.mul ℝ ℝ).compLeftContinuousBounded ℝ a) f] with x hx
  simpa only [ContinuousLinearMap.compLeftContinuousBounded_apply,
    ContinuousLinearMap.mul_apply'] using hx

/-- Clamped bounded continuous extension of a function continuous on `[-1, 1]`. -/
noncomputable def bcfOnIcc {a : ℝ → ℝ} (ha : ContinuousOn a (Set.Icc (-1 : ℝ) 1)) :
    BoundedContinuousFunction ℝ ℝ :=
  let φ : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨(Set.Icc (-1 : ℝ) 1).domRestrict a, ha.domRestrict⟩
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ φ (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x))
    (φ.continuous.comp continuous_projIcc) ‖φ‖
    fun x ↦ φ.norm_coe_le_norm (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x)

theorem bcfOnIcc_apply_of_mem_Icc {a : ℝ → ℝ} (ha : ContinuousOn a (Set.Icc (-1 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : bcfOnIcc ha x = a x := by
  simp only [bcfOnIcc, BoundedContinuousFunction.coe_ofNormedAddCommGroup, ContinuousMap.coe_mk,
    Set.domRestrict_apply, Set.projIcc_of_mem neg_one_lt_one_real.le hx]

/-- **Lower-order FOP perturbation operator `K = (a₃ d³/dx³ + a₂ d²/dx² + a₁ d/dx + a₀) R` on
`L²(-1, 1)` (Remark 5.5, `main_plain.tex` line 1806)**. -/
noncomputable def fourthOrderCompactPerturbation
    (a3 a2 a1 a0 : BoundedContinuousFunction ℝ ℝ) : L2Ioo →L[ℝ] L2Ioo :=
  (mulL2OfBCF a3).comp fourFoldDeriv3L +
    (mulL2OfBCF a2).comp fourFoldDeriv2L +
    (mulL2OfBCF a1).comp fourFoldDeriv1L +
    (mulL2OfBCF a0).comp fourFoldValueL

/-- **Remark 5.5 (`main_plain.tex` line 1806)**:
For bounded continuous coefficients `a₃, a₂, a₁, a₀` on `(-1, 1)`, the lower-order perturbation
`K = (a₃ d³/dx³ + a₂ d²/dx² + a₁ d/dx + a₀) R` is a compact operator on `L²(-1, 1)`. -/
theorem isCompactOperator_fourthOrderCompactPerturbation
    (a3 a2 a1 a0 : BoundedContinuousFunction ℝ ℝ) :
    IsCompactOperator (fourthOrderCompactPerturbation a3 a2 a1 a0) :=
  (((isCompactOperator_fourFoldDeriv3L.clm_comp (mulL2OfBCF a3)).add
    (isCompactOperator_fourFoldDeriv2L.clm_comp (mulL2OfBCF a2))).add
    (isCompactOperator_fourFoldDeriv1L.clm_comp (mulL2OfBCF a1))).add
    (isCompactOperator_fourFoldValueL.clm_comp (mulL2OfBCF a0))

private lemma hasWeakLineDerivOn_mul_h1 {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (w : H1Ioo) :
    TauCeti.HasWeakLineDerivOn volume intervalOpen11
      (fun x ↦ a x *
        TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real w
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x))
      (fun x ↦ deriv a x * (TauCeti.W1p.value w : ℝ → ℝ) x +
        a x * (TauCeti.W1p.gradient w : ℝ → ℝ) x) 1 := by
  let wrep : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real w
      (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x)
  have hwrep_ac : AbsolutelyContinuousOnInterval wrep (-1) 1 :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL neg_one_lt_one_real w
  have ha_ac : AbsolutelyContinuousOnInterval a (-1) 1 := by
    have hcont : ContinuousOn a (Set.uIcc (-1 : ℝ) 1) := ha.continuous.continuousOn
    have hint : IntervalIntegrable (deriv a) volume (-1) 1 :=
      (ha.continuous_deriv (by simp)).intervalIntegrable _ _
    exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hcont
      Set.countable_empty (fun t _ ↦ ((ha.differentiable (by simp)) t).hasDerivAt) hint
  have hprod_ac : AbsolutelyContinuousOnInterval (fun x ↦ a x * wrep x) (-1) 1 :=
    ha_ac.mul hwrep_ac
  have hprod_deriv : ∀ᵐ t, t ∈ Set.uIoc (-1 : ℝ) 1 →
      HasDerivAt (fun x ↦ a x * wrep x)
        (deriv a t * wrep t + a t * (TauCeti.W1p.gradient w : ℝ → ℝ) t) t := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL neg_one_lt_one_real w]
      with t ht hmem
    exact (((ha.differentiable (by simp)) t).hasDerivAt).mul (ht hmem)
  have hint_prod : IntervalIntegrable
      (fun t ↦ deriv a t * wrep t + a t * (TauCeti.W1p.gradient w : ℝ → ℝ) t) volume (-1) 1 := by
    have h1 : IntervalIntegrable (fun t ↦ deriv a t * wrep t) volume (-1) 1 :=
      ((ha.continuous_deriv (by simp)).mul
        ((TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real w).continuous.comp
          continuous_projIcc)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t ↦ a t * (TauCeti.W1p.gradient w : ℝ → ℝ) t)
        volume (-1) 1 := by
      have ha_loc : ContinuousOn a (Set.uIcc (-1 : ℝ) 1) := ha.continuous.continuousOn
      have hg_int : IntervalIntegrable (TauCeti.W1p.gradient w : ℝ → ℝ) volume (-1) 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one_real.le]
        have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
        exact (Lp.memLp (TauCeti.W1p.gradient w)).integrable one_le_two
      exact hg_int.continuousOn_mul ha_loc
    exact h1.add h2
  have hderiv_loc : LocallyIntegrableOn
      (fun x ↦ deriv a x * (TauCeti.W1p.value w : ℝ → ℝ) x +
        a x * (TauCeti.W1p.gradient w : ℝ → ℝ) x) intervalOpen11 volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
    refine IntegrableOn.locallyIntegrableOn ?_
    have hintIoo : IntegrableOn
        (fun t ↦ deriv a t * wrep t + a t * (TauCeti.W1p.gradient w : ℝ → ℝ) t)
        (Set.Ioo (-1 : ℝ) 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one_real.le).mp hint_prod)
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) neg_one_lt_one_real w)
    refine hintIoo.congr ?_
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (hae.mono fun x hx hxIoo ↦ by
      dsimp only [wrep]; rw [hx hxIoo])
  have hval_loc : LocallyIntegrableOn (fun x ↦ a x * wrep x) intervalOpen11 volume :=
    (ha.continuous.mul
      ((TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real w).continuous.comp
        continuous_projIcc)).continuousOn.locallyIntegrableOn measurableSet_Ioo
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hval_loc, hderiv_loc,
    fun φ ↦ ?_⟩
  have hsupp : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioo (-1 : ℝ) 1 := φ.tsupport_subset
  have hφ_neg1 : (φ : ℝ → ℝ) (-1) = 0 := by
    by_contra h0; exact (lt_irrefl (-1 : ℝ)) (hsupp (subset_tsupport _ h0)).1
  have hφ_pos1 : (φ : ℝ → ℝ) 1 = 0 := by
    by_contra h0; exact (lt_irrefl (1 : ℝ)) (hsupp (subset_tsupport _ h0)).2
  have hφ_ac : AbsolutelyContinuousOnInterval (φ : ℝ → ℝ) (-1) 1 :=
    (φ.contDiff.continuous.continuousOn).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      Set.countable_empty
      (fun t _ ↦ ((φ.contDiff.differentiable (by simp)) t).hasDerivAt)
      ((φ.contDiff.continuous_deriv (by simp)).intervalIntegrable _ _)
  have hφ_deriv : ∀ᵐ t, t ∈ Set.uIoc (-1 : ℝ) 1 →
      HasDerivAt (φ : ℝ → ℝ) (lineDeriv ℝ (φ : ℝ → ℝ) t 1) t :=
    Filter.Eventually.of_forall fun t _ ↦ by
      have hd : HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) t) t :=
        ((φ.contDiff.differentiable (by simp)) t).hasDerivAt
      simpa [hd.hasFDerivAt.hasLineDerivAt 1] using hd
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hφ_ac hprod_ac hφ_deriv hprod_deriv
  rw [hφ_pos1, hφ_neg1, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hleft : (∫ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (a x * wrep x)) =
      ∫ t in (-1 : ℝ)..1, lineDeriv ℝ (φ : ℝ → ℝ) t 1 * (a t * wrep t) := by
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (Ω := intervalOpen11) φ 1,
      intervalIntegral.integral_of_le neg_one_lt_one_real.le, integral_Ioc_eq_integral_Ioo]
    simp [smul_eq_mul]
  have hright : -(∫ x : ℝ, (φ : ℝ → ℝ) x •
      (deriv a x * (TauCeti.W1p.value w : ℝ → ℝ) x + a x * (TauCeti.W1p.gradient w : ℝ → ℝ) x)) =
      -(∫ t in (-1 : ℝ)..1, (φ : ℝ → ℝ) t *
        (deriv a t * wrep t + a t * (TauCeti.W1p.gradient w : ℝ → ℝ) t)) := by
    congr 1
    rw [← TauCeti.setIntegral_smul_eq_integral_smul (Ω := intervalOpen11) φ,
      intervalIntegral.integral_of_le neg_one_lt_one_real.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) neg_one_lt_one_real w)
    exact hae.mono fun t ht htIoo ↦ by
      simp only [smul_eq_mul, wrep]
      rw [ht htIoo]
  rw [hleft, hright]
  linarith

private lemma memLp_continuous_mul_l2 {a : ℝ → ℝ} (ha : Continuous a) (g : L2Ioo) :
    MemLp (fun x ↦ a x * (g : ℝ → ℝ) x) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha.continuousOn
  refine (Lp.memLp g).of_le_mul (c := C)
    (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul] using
    mul_le_mul_of_nonneg_right (hC x (Set.Ioo_subset_Icc_self hx)) (abs_nonneg _)

private lemma neg_integral_mul_deriv_eq_integral_of_trace_zero
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (w0 : H1Ioo)
    (hw0 : TauCeti.W1p.intervalTraceL (p := 2) neg_one_lt_one_real w0 = (0, 0))
    (g : H1Ioo) :
    -(∫ x in Set.Ioo (-1 : ℝ) 1,
        (deriv a x * (TauCeti.W1p.value w0 : ℝ → ℝ) x +
          a x * (TauCeti.W1p.gradient w0 : ℝ → ℝ) x) *
          (TauCeti.W1p.value g : ℝ → ℝ) x) =
      ∫ x in Set.Ioo (-1 : ℝ) 1,
        a x * (TauCeti.W1p.value w0 : ℝ → ℝ) x * (TauCeti.W1p.gradient g : ℝ → ℝ) x := by
  let wrep : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real w0
      (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x)
  let mw : ℝ → ℝ := fun x ↦ a x * wrep x
  let mw' : ℝ → ℝ := fun x ↦
    deriv a x * (TauCeti.W1p.value w0 : ℝ → ℝ) x + a x * (TauCeti.W1p.gradient w0 : ℝ → ℝ) x
  have hmw_cont : ContinuousOn mw (Set.Icc (-1 : ℝ) 1) :=
    (ha.continuous.mul ((TauCeti.W1p.intervalRepresentativeL (p := 2)
      neg_one_lt_one_real w0).continuous.comp continuous_projIcc)).continuousOn
  have hmw'_mem : MemLp mw' 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (memLp_continuous_mul_l2 (ha.continuous_deriv (by simp)) (TauCeti.W1p.value w0)).add
      (memLp_continuous_mul_l2 ha.continuous (TauCeti.W1p.gradient w0))
  have hweak := hasWeakLineDerivOn_mul_h1 ha w0
  let u : H1Ioo := h1OfContinuousWeakDeriv hmw_cont hmw'_mem hweak
  have hibp :=
    TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub neg_one_lt_one_real u g
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply] at hibp
  rw [TauCeti.W1p.intervalTraceL_apply] at hw0
  have hrep_neg1 :
      TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real u ⟨-1, by norm_num⟩ = 0 := by
    rw [intervalRepresentative_h1OfContinuousWeakDeriv hmw_cont hmw'_mem hweak]
    have hw_neg1 : TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real w0
        ⟨-1, by norm_num⟩ = 0 := congrArg Prod.fst hw0
    dsimp [mw, wrep]
    rw [Set.projIcc_of_mem neg_one_lt_one_real.le (by norm_num), hw_neg1, mul_zero]
  have hrep_pos1 :
      TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real u ⟨1, by norm_num⟩ = 0 := by
    rw [intervalRepresentative_h1OfContinuousWeakDeriv hmw_cont hmw'_mem hweak]
    have hw_pos1 : TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real w0
        ⟨1, by norm_num⟩ = 0 := congrArg Prod.snd hw0
    dsimp [mw, wrep]
    rw [Set.projIcc_of_mem neg_one_lt_one_real.le (by norm_num), hw_pos1, mul_zero]
  rw [hrep_pos1, hrep_neg1, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hlhs : (∫ x in Set.Ioo (-1 : ℝ) 1, mw' x * (TauCeti.W1p.value g : ℝ → ℝ) x) =
      ∫ t in (-1 : ℝ)..1, (TauCeti.W1p.gradient u : ℝ → ℝ) t *
        TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real g
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le t) := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one_real.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hgrad_ae := (ae_restrict_iff' measurableSet_Ioo).mp hmw'_mem.coeFn_toLp
    have hg_ae := (ae_restrict_iff' measurableSet_Ioo).mp
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) neg_one_lt_one_real g)
    exact (hgrad_ae.and hg_ae).mono fun x ⟨hx1, hx2⟩ hxIoo ↦ by
      dsimp only [u]
      rw [gradient_h1OfContinuousWeakDeriv, hx1 hxIoo, hx2 hxIoo]
  have hrhs : (∫ x in Set.Ioo (-1 : ℝ) 1,
      a x * (TauCeti.W1p.value w0 : ℝ → ℝ) x * (TauCeti.W1p.gradient g : ℝ → ℝ) x) =
      ∫ t in (-1 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real u
          (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le t) *
        (TauCeti.W1p.gradient g : ℝ → ℝ) t := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one_real.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hw_ae := (ae_restrict_iff' measurableSet_Ioo).mp
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) neg_one_lt_one_real w0)
    exact hw_ae.mono fun x hx hxIoo ↦ by
      have hu_rep := intervalRepresentative_h1OfContinuousWeakDeriv hmw_cont hmw'_mem hweak
        (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x)
      have hproj : (Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_real.le x : ℝ) = x :=
        congrArg Subtype.val
          (Set.projIcc_of_mem neg_one_lt_one_real.le (Set.Ioo_subset_Icc_self hxIoo))
      dsimp only [u, mw, wrep] at hu_rep ⊢
      rw [hu_rep, hproj, hx hxIoo]
  rw [hlhs, hrhs]
  linarith

/-- **Remark 5.5 (`eq:LRpertI`, `main_plain.tex` lines 1759 & 1803–1812)**:
For continuously differentiable lower-order coefficients `a₃, a₂` (`ContDiff ℝ 1`) and continuous
coefficients `a₁, a₀` on `ℝ`, the FOP-preconditioned weak form `(w, L R v)` equals
`⟪w, (I + K) v⟫_{L²(-1, 1)}` where `K = fourthOrderCompactPerturbation` is compact on `L²(-1, 1)`.
-/
theorem fourthOrderWeakForm_fourFoldPrecondL_eq_inner_id_add
    {a3 a2 a1 a0 : ℝ → ℝ}
    (ha3 : ContDiff ℝ 1 a3) (ha2 : ContDiff ℝ 1 a2)
    (ha1 : Continuous a1) (ha0 : Continuous a0)
    (w : H20Ioo) (v : L2Ioo) :
    let K := fourthOrderCompactPerturbation
      (bcfOnIcc ha3.continuous.continuousOn) (bcfOnIcc ha2.continuous.continuousOn)
      (bcfOnIcc ha1.continuousOn) (bcfOnIcc ha0.continuousOn)
    fourthOrderWeakForm a3 a2 a1 a0 w.1 (fourFoldPrecondL v).1 =
      ⟪h2ValueL w.1, (ContinuousLinearMap.id ℝ L2Ioo + K) v⟫ := by
  dsimp only
  set K := fourthOrderCompactPerturbation
    (bcfOnIcc ha3.continuous.continuousOn) (bcfOnIcc ha2.continuous.continuousOn)
    (bcfOnIcc ha1.continuousOn) (bcfOnIcc ha0.continuousOn)
  have hw_bd := (mem_H20Ioo_iff w.1).mp w.2
  let w0 : H1Ioo := TauCeti.Wkp.firstOrder 1 w.1
  have hw0_val : TauCeti.W1p.value w0 = h2ValueL w.1 := by
    rw [h2ValueL_apply]; exact TauCeti.Wkp.value_firstOrder 1 w.1
  have hw0_grad : TauCeti.W1p.gradient w0 = h2FirstDerivL w.1 := by
    dsimp only [w0]
    rw [h2FirstDerivL_apply]
    exact congrArg TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder_one w.1)
  let g2 : H1Ioo := fourFoldDeriv2H1 v
  let g1 : H1Ioo := TauCeti.Wkp.derivW1pL (-1) 1 2 (fourFoldPrecondL v).1
  have hg2_val : TauCeti.W1p.value g2 = fourFoldDeriv2L v := by
    apply Lp.ext
    filter_upwards [value_h1OfContinuousWeakDeriv_ae _ _ _,
      fourFoldDeriv2L_apply_ae v] with x hx1 hx2
    exact hx1.trans hx2.symm
  have hg2_grad : TauCeti.W1p.gradient g2 = fourFoldDeriv3L v := by
    dsimp [g2, fourFoldDeriv2H1]
    rw [gradient_h1OfContinuousWeakDeriv, Lp.toLp_coeFn]
  have hg1_val : TauCeti.W1p.value g1 = fourFoldDeriv1L v :=
    (TauCeti.W1p.valueL_apply g1).symm
  have hg1_grad : TauCeti.W1p.gradient g1 = h2SecondDerivL (fourFoldPrecondL v).1 := by
    rw [h2SecondDerivL_apply]
  have h1eq : h2FirstDerivL (fourFoldPrecondL v).1 = fourFoldDeriv1L v := by
    rw [h2FirstDerivL_apply, ← TauCeti.Wkp.value_derivW1pL (fourFoldPrecondL v).1,
      ← TauCeti.W1p.valueL_apply]
    rfl
  have ht3 : -(∫ x in Set.Ioo (-1 : ℝ) 1,
      (deriv a3 x * (h2ValueL w.1 : ℝ → ℝ) x + a3 x * (h2FirstDerivL w.1 : ℝ → ℝ) x) *
        (h2SecondDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x) =
      ⟪h2ValueL w.1,
        (mulL2OfBCF (bcfOnIcc ha3.continuous.continuousOn)).comp fourFoldDeriv3L v⟫ := by
    have hibp := neg_integral_mul_deriv_eq_integral_of_trace_zero ha3 w0 hw_bd.1 g2
    rw [hw0_val, hw0_grad, hg2_val, hg2_grad] at hibp
    have hL : (∫ x in Set.Ioo (-1 : ℝ) 1,
        (deriv a3 x * (h2ValueL w.1 : ℝ → ℝ) x + a3 x * (h2FirstDerivL w.1 : ℝ → ℝ) x) *
          (h2SecondDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x) =
        ∫ x in Set.Ioo (-1 : ℝ) 1,
          (deriv a3 x * (h2ValueL w.1 : ℝ → ℝ) x + a3 x * (h2FirstDerivL w.1 : ℝ → ℝ) x) *
            (fourFoldDeriv2L v : ℝ → ℝ) x := rfl
    rw [hL, hibp, L2.inner_def]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp
      (mulL2OfBCF_apply_ae (bcfOnIcc ha3.continuous.continuousOn) (fourFoldDeriv3L v))
    exact hae.mono fun x hx hxIoo ↦ by
      simp only [RCLike.inner_apply, conj_trivial, ContinuousLinearMap.comp_apply]
      dsimp only at hx
      rw [hx hxIoo,
        bcfOnIcc_apply_of_mem_Icc ha3.continuous.continuousOn (Set.Ioo_subset_Icc_self hxIoo)]
      ring
  have ht2_1 : (∫ x in Set.Ioo (-1 : ℝ) 1,
      (-(deriv a2 x * (h2ValueL w.1 : ℝ → ℝ) x + a2 x * (h2FirstDerivL w.1 : ℝ → ℝ) x) +
        a1 x * (h2ValueL w.1 : ℝ → ℝ) x) * (h2FirstDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x) =
      -(∫ x in Set.Ioo (-1 : ℝ) 1,
          (deriv a2 x * (h2ValueL w.1 : ℝ → ℝ) x + a2 x * (h2FirstDerivL w.1 : ℝ → ℝ) x) *
            (h2FirstDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x) +
        ∫ x in Set.Ioo (-1 : ℝ) 1,
          a1 x * (h2ValueL w.1 : ℝ → ℝ) x * (h2FirstDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x := by
    have hmem_v1 : MemLp (h2FirstDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) 2
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := Lp.memLp _
    have hIntA : IntegrableOn
        (fun x ↦ -(deriv a2 x * (h2ValueL w.1 : ℝ → ℝ) x +
          a2 x * (h2FirstDerivL w.1 : ℝ → ℝ) x) *
          (h2FirstDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x)
        (Set.Ioo (-1 : ℝ) 1) := by
      have hm1 : MemLp (fun x ↦ -(deriv a2 x * (h2ValueL w.1 : ℝ → ℝ) x +
          a2 x * (h2FirstDerivL w.1 : ℝ → ℝ) x)) 2
          (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
        ((memLp_continuous_mul_l2 (ha2.continuous_deriv (by simp)) (h2ValueL w.1)).add
          (memLp_continuous_mul_l2 ha2.continuous (h2FirstDerivL w.1))).neg
      exact hm1.integrable_mul hmem_v1
    have hIntB : IntegrableOn
        (fun x ↦ a1 x * (h2ValueL w.1 : ℝ → ℝ) x * (h2FirstDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x)
        (Set.Ioo (-1 : ℝ) 1) :=
      (memLp_continuous_mul_l2 ha1 (h2ValueL w.1)).integrable_mul hmem_v1
    have hadd := integral_add hIntA hIntB
    rw [← integral_neg]
    calc (∫ x in Set.Ioo (-1 : ℝ) 1,
          (-(deriv a2 x * (h2ValueL w.1 : ℝ → ℝ) x + a2 x * (h2FirstDerivL w.1 : ℝ → ℝ) x) +
            a1 x * (h2ValueL w.1 : ℝ → ℝ) x) * (h2FirstDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x)
        = ∫ x in Set.Ioo (-1 : ℝ) 1,
            (-(deriv a2 x * (h2ValueL w.1 : ℝ → ℝ) x + a2 x * (h2FirstDerivL w.1 : ℝ → ℝ) x) *
              (h2FirstDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x) +
            (a1 x * (h2ValueL w.1 : ℝ → ℝ) x *
              (h2FirstDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_; ring
      _ = _ := by
          rw [hadd]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_; ring
  have ht2 : -(∫ x in Set.Ioo (-1 : ℝ) 1,
      (deriv a2 x * (h2ValueL w.1 : ℝ → ℝ) x + a2 x * (h2FirstDerivL w.1 : ℝ → ℝ) x) *
        (h2FirstDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x) =
      ⟪h2ValueL w.1,
        (mulL2OfBCF (bcfOnIcc ha2.continuous.continuousOn)).comp fourFoldDeriv2L v⟫ := by
    have hibp := neg_integral_mul_deriv_eq_integral_of_trace_zero ha2 w0 hw_bd.1 g1
    rw [hw0_val, hw0_grad, hg1_val, hg1_grad] at hibp
    rw [h1eq, hibp, L2.inner_def]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp
      (mulL2OfBCF_apply_ae (bcfOnIcc ha2.continuous.continuousOn) (fourFoldDeriv2L v))
    exact hae.mono fun x hx hxIoo ↦ by
      simp only [RCLike.inner_apply, conj_trivial, ContinuousLinearMap.comp_apply]
      dsimp only at hx
      rw [hx hxIoo,
        bcfOnIcc_apply_of_mem_Icc ha2.continuous.continuousOn (Set.Ioo_subset_Icc_self hxIoo)]
      change _ = _ * (h2ValueL w.1 : ℝ → ℝ) x
      have h2eq : fourFoldDeriv2L v = h2SecondDerivL (fourFoldPrecondL v).1 := rfl
      rw [h2eq]; ring
  have ht1 : (∫ x in Set.Ioo (-1 : ℝ) 1,
      a1 x * (h2ValueL w.1 : ℝ → ℝ) x * (h2FirstDerivL (fourFoldPrecondL v).1 : ℝ → ℝ) x) =
      ⟪h2ValueL w.1, (mulL2OfBCF (bcfOnIcc ha1.continuousOn)).comp fourFoldDeriv1L v⟫ := by
    rw [h1eq, L2.inner_def]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp
      (mulL2OfBCF_apply_ae (bcfOnIcc ha1.continuousOn) (fourFoldDeriv1L v))
    exact hae.mono fun x hx hxIoo ↦ by
      simp only [RCLike.inner_apply, conj_trivial, ContinuousLinearMap.comp_apply]
      dsimp only at hx
      rw [hx hxIoo, bcfOnIcc_apply_of_mem_Icc ha1.continuousOn (Set.Ioo_subset_Icc_self hxIoo)]
      ring
  have ht0 : (∫ x in Set.Ioo (-1 : ℝ) 1,
      a0 x * (h2ValueL w.1 : ℝ → ℝ) x * (h2ValueL (fourFoldPrecondL v).1 : ℝ → ℝ) x) =
      ⟪h2ValueL w.1, (mulL2OfBCF (bcfOnIcc ha0.continuousOn)).comp fourFoldValueL v⟫ := by
    rw [L2.inner_def]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp
      (mulL2OfBCF_apply_ae (bcfOnIcc ha0.continuousOn) (fourFoldValueL v))
    exact hae.mono fun x hx hxIoo ↦ by
      simp only [RCLike.inner_apply, conj_trivial, ContinuousLinearMap.comp_apply]
      dsimp only at hx
      rw [hx hxIoo, bcfOnIcc_apply_of_mem_Icc ha0.continuousOn (Set.Ioo_subset_Icc_self hxIoo)]
      have h0eq : fourFoldValueL v = h2ValueL (fourFoldPrecondL v).1 := rfl
      rw [h0eq]; ring
  have hbiharm : ⟪h2SecondDerivL w.1, h2SecondDerivL (fourFoldPrecondL v).1⟫ = ⟪h2ValueL w.1, v⟫ :=
    biharmonicWeakForm_fourFoldPrecondL w v
  rw [fourthOrderWeakForm_def, sub_eq_add_neg, hbiharm, ht3, ht2_1, ht2, ht1, ht0]
  simp only [K, fourthOrderCompactPerturbation, add_apply,
    ContinuousLinearMap.id_apply, inner_add_right]
  ring

/-- **Theorem 5.2 (`thm:Cond`, `eq:Bhprops`, `main_plain.tex` line 1681)**:
Let `X` be a real Hilbert space, `b : X →ₗ[ℝ] X →ₗ[ℝ] ℝ` a bilinear form with continuity
`|b v u| ≤ M * ‖u‖ * ‖v‖` and coercivity `β * ‖u‖² ≤ |b u u|` (`0 < β`) on
`X_h = span{q_i}`, and `q : I → X` a linearly independent basis of `X_h`. Then the Galerkin
matrix `(B_h)_{ij} = b(q_j, q_i)` satisfies `κ₂(B_h) ≤ (M / β) * κ₂(G)`. -/
theorem thm_Cond {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) {β M : ℝ} (hβ : 0 < β)
    {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {q : I → X} (hq : LinearIndependent ℝ q)
    (hcont : ∀ v ∈ Submodule.span ℝ (Set.range q), ∀ u ∈ Submodule.span ℝ (Set.range q),
      |b v u| ≤ M * ‖u‖ * ‖v‖)
    (hcoer : ∀ u ∈ Submodule.span ℝ (Set.range q), β * ‖u‖ ^ 2 ≤ |b u u|) :
    (Matrix.galerkinStiffness b q).l2CondNumber ≤
      (M / β) * (Matrix.gramMass LinearMap.id q).l2CondNumber := by
  let hG := Matrix.posDef_gramMass_id hq
  rw [← hG.spectralCond_eq_l2CondNumber]
  exact Matrix.l2CondNumber_galerkinStiffness_le (M := M) hG hβ
    (fun u hu v hv ↦ (hcont u hu v hv).trans_eq (by ring))
    hcoer

/-- **Theorem 5.2 in quasimatrix QR form (`eq:Bhprops`, `main_plain.tex` line 1681)**:
When `G = Rᵀ * R` (`Q = Q̃ R`), `κ₂(B_h) ≤ (M / β) * κ₂(R)²`. -/
theorem thm_Cond_qr {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) {β M : ℝ} (hβ : 0 < β)
    {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {q : I → X} (hq : LinearIndependent ℝ q)
    {R : Matrix I I ℝ} (hQR : Matrix.gramMass LinearMap.id q = Rᵀ * R)
    (hcont : ∀ v ∈ Submodule.span ℝ (Set.range q), ∀ u ∈ Submodule.span ℝ (Set.range q),
      |b v u| ≤ M * ‖u‖ * ‖v‖)
    (hcoer : ∀ u ∈ Submodule.span ℝ (Set.range q), β * ‖u‖ ^ 2 ≤ |b u u|) :
    (Matrix.galerkinStiffness b q).l2CondNumber ≤ (M / β) * R.l2CondNumber ^ 2 :=
  Matrix.l2CondNumber_galerkinStiffness_le_mul_sq (M := M) hq hQR hβ
    (fun u hu v hv ↦ (hcont u hu v hv).trans_eq (by ring))
    hcoer

/-- **Uniform conditioning of FOP-preconditioned biharmonic FEM (`main_plain.tex` lines
1746–1750)**: for every `n ≥ 1` (`[NeZero n]`), the FOP-preconditioned biharmonic stiffness
matrix `L̃_{1h}[p, r] = a₁(φ_p, R φ_r)` with cubic Hermite basis `φ_p = hermiteBasisH20 n p`
satisfies `κ₂(L̃_{1h}) ≤ 210` independently of `n`. -/
theorem biharmonic_fop_cond_le (n : ℕ) [NeZero n] :
    (Matrix.of fun p r : Fin n × Fin 2 ↦
      biharmonicWeakForm (hermiteBasisH20 n p).1
        (hermiteTransformedBasisH20 n r).1).l2CondNumber ≤ 210 := by
  have hmat :
      (Matrix.of fun p r : Fin n × Fin 2 ↦
        biharmonicWeakForm (hermiteBasisH20 n p).1
          (hermiteTransformedBasisH20 n r).1) =
      Matrix.galerkinStiffness (ContinuousLinearMap.id ℝ L2Ioo).toLinearMap.innerBilin
        (fun p ↦ h2ValueL (hermiteBasisH2 n p)) := by
    ext p r
    rw [Matrix.of_apply, biharmonicWeakForm_hermiteTransformedBasisH20,
      ← inner_h2ValueL_hermiteBasisH2, Matrix.galerkinStiffness_apply,
      LinearMap.innerBilin_apply, ContinuousLinearMap.coe_id, LinearMap.id_apply,
      real_inner_comm]
  have hcond :=
    thm_Cond (ContinuousLinearMap.id ℝ L2Ioo).toLinearMap.innerBilin zero_lt_one
      (linearIndependent_h2ValueL_hermiteBasisH2 n)
      (fun v _ u _ ↦ by
        rw [LinearMap.innerBilin_apply, ContinuousLinearMap.coe_id, LinearMap.id_apply,
          one_mul, real_inner_comm]
        exact abs_real_inner_le_norm u v)
      (fun u _ ↦ by
        rw [LinearMap.innerBilin_apply, ContinuousLinearMap.coe_id, LinearMap.id_apply,
          one_mul, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)])
  rw [← hmat, div_one, one_mul, gramMass_h2ValueL_hermiteBasisH2] at hcond
  exact hcond.trans (prop_condM_repaired n)

/-- **Corollary 5.3 (`thm:IKrev`, `eq:Lhkappa`, `main_plain.tex` line 1775)**:
If `L R = I + K : X →L[ℝ] X` where `|⟪v, K u⟫| ≤ M_K * ‖v‖ * ‖u‖` and
`β_K * ‖u‖² ≤ ⟪u, K u⟫` with `-1 < β_K`, then for any linearly independent basis `q : I → X`,
the preconditioned Galerkin matrix `(L̃_h)_{ij} = ⟪q_i, L R q_j⟫` satisfies
`κ₂(L̃_h) ≤ ((1 + M_K) / (1 + β_K)) * κ₂(G)`. -/
theorem cor_IKrev {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (L R K : X →L[ℝ] X) (hLR : L.comp R = ContinuousLinearMap.id ℝ X + K)
    {βK MK : ℝ} (hβK : -1 < βK)
    (hcoerK : ∀ u : X, βK * ‖u‖ ^ 2 ≤ ⟪u, K u⟫)
    (hcontK : ∀ v u : X, |⟪v, K u⟫| ≤ MK * ‖v‖ * ‖u‖)
    {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {q : I → X} (hq : LinearIndependent ℝ q) :
    (Matrix.petrovGalerkinMatrix (L.comp R).toLinearMap q q).l2CondNumber ≤
      ((1 + MK) / (1 + βK)) * (Matrix.gramMass LinearMap.id q).l2CondNumber := by
  let hG := Matrix.posDef_gramMass_id hq
  rw [hLR, ← hG.spectralCond_eq_l2CondNumber]
  exact Matrix.l2CondNumber_petrovGalerkinMatrix_id_add_le hG K.toLinearMap hβK
    (fun u _ v _ ↦ hcontK u v) (fun u _ ↦ hcoerK u)

/-- **Corollary 5.3 in quasimatrix QR form (`eq:Lhkappa`, `main_plain.tex` line 1775)**:
When `G = R_qrᵀ * R_qr`, `κ₂(L̃_h) ≤ ((1 + M_K) / (1 + β_K)) * κ₂(R_qr)²`. -/
theorem cor_IKrev_qr {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (L R K : X →L[ℝ] X) (hLR : L.comp R = ContinuousLinearMap.id ℝ X + K)
    {βK MK : ℝ} (hβK : -1 < βK)
    (hcoerK : ∀ u : X, βK * ‖u‖ ^ 2 ≤ ⟪u, K u⟫)
    (hcontK : ∀ v u : X, |⟪v, K u⟫| ≤ MK * ‖v‖ * ‖u‖)
    {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {q : I → X} (hq : LinearIndependent ℝ q)
    {R_qr : Matrix I I ℝ} (hQR : Matrix.gramMass LinearMap.id q = R_qrᵀ * R_qr) :
    (Matrix.petrovGalerkinMatrix (L.comp R).toLinearMap q q).l2CondNumber ≤
      ((1 + MK) / (1 + βK)) * R_qr.l2CondNumber ^ 2 := by
  rw [hLR]
  exact Matrix.l2CondNumber_petrovGalerkinMatrix_id_add_le_mul_sq hq hQR K.toLinearMap hβK
    (fun u _ v _ ↦ hcontK u v) (fun u _ ↦ hcoerK u)

/-- **Remark 5.5 + Corollary 5.3 FEM bridge (`eq:LRpertI`, `eq:Lhkappa`, `main_plain.tex`
lines 1757–1817)**:
For a fourth-order differential equation with `C¹` coefficients `a₃, a₂` and continuous
coefficients `a₁, a₀`, let `K` be the compact perturbation `fourthOrderCompactPerturbation`
(`IsCompactOperator K`). Whenever `K` satisfies the lower and upper bounds of `thm:IKrev`
(`-1 < βK`, `βK * ‖u‖² ≤ ⟪u, K u⟫`, `|⟪v, K u⟫| ≤ MK * ‖v‖ * ‖u‖`), the FOP-preconditioned cubic
Hermite FEM matrix `L̃_h[p, r] = a(φ_p, R φ_r)` coincides with
`petrovGalerkinMatrix (I + K) (h2ValueL ∘ φ) (h2ValueL ∘ φ)` and has mesh-independent
conditioning `κ₂(L̃_h) ≤ ((1 + MK) / (1 + βK)) * 210` for all `n ≥ 1`. -/
theorem fourthOrder_fop_cond_le (n : ℕ) [NeZero n]
    {a3 a2 a1 a0 : ℝ → ℝ}
    (ha3 : ContDiff ℝ 1 a3) (ha2 : ContDiff ℝ 1 a2)
    (ha1 : Continuous a1) (ha0 : Continuous a0)
    {βK MK : ℝ} (hβK : -1 < βK)
    (hcoerK : ∀ u : L2Ioo,
      βK * ‖u‖ ^ 2 ≤ ⟪u, fourthOrderCompactPerturbation
        (bcfOnIcc ha3.continuous.continuousOn) (bcfOnIcc ha2.continuous.continuousOn)
        (bcfOnIcc ha1.continuousOn) (bcfOnIcc ha0.continuousOn) u⟫)
    (hcontK : ∀ v u : L2Ioo,
      |⟪v, fourthOrderCompactPerturbation
        (bcfOnIcc ha3.continuous.continuousOn) (bcfOnIcc ha2.continuous.continuousOn)
        (bcfOnIcc ha1.continuousOn) (bcfOnIcc ha0.continuousOn) u⟫| ≤ MK * ‖v‖ * ‖u‖) :
    let K := fourthOrderCompactPerturbation
      (bcfOnIcc ha3.continuous.continuousOn) (bcfOnIcc ha2.continuous.continuousOn)
      (bcfOnIcc ha1.continuousOn) (bcfOnIcc ha0.continuousOn)
    IsCompactOperator K ∧
      (Matrix.of fun p r : Fin n × Fin 2 ↦
        fourthOrderWeakForm a3 a2 a1 a0 (hermiteBasisH20 n p).1
          (hermiteTransformedBasisH20 n r).1) =
        Matrix.petrovGalerkinMatrix (ContinuousLinearMap.id ℝ L2Ioo + K).toLinearMap
          (fun p ↦ h2ValueL (hermiteBasisH2 n p))
          (fun p ↦ h2ValueL (hermiteBasisH2 n p)) ∧
      (Matrix.of fun p r : Fin n × Fin 2 ↦
        fourthOrderWeakForm a3 a2 a1 a0 (hermiteBasisH20 n p).1
          (hermiteTransformedBasisH20 n r).1).l2CondNumber ≤
        ((1 + MK) / (1 + βK)) * 210 := by
  dsimp only
  set K := fourthOrderCompactPerturbation
    (bcfOnIcc ha3.continuous.continuousOn) (bcfOnIcc ha2.continuous.continuousOn)
    (bcfOnIcc ha1.continuousOn) (bcfOnIcc ha0.continuousOn)
  have hcomp : IsCompactOperator K := isCompactOperator_fourthOrderCompactPerturbation _ _ _ _
  have hmat :
      (Matrix.of fun p r : Fin n × Fin 2 ↦
        fourthOrderWeakForm a3 a2 a1 a0 (hermiteBasisH20 n p).1
          (hermiteTransformedBasisH20 n r).1) =
      Matrix.petrovGalerkinMatrix (ContinuousLinearMap.id ℝ L2Ioo + K).toLinearMap
        (fun p ↦ h2ValueL (hermiteBasisH2 n p)) (fun p ↦ h2ValueL (hermiteBasisH2 n p)) := by
    ext p r
    rw [Matrix.of_apply, Matrix.petrovGalerkinMatrix_apply, hermiteTransformedBasisH20_def n r]
    exact fourthOrderWeakForm_fourFoldPrecondL_eq_inner_id_add ha3 ha2 ha1 ha0
      (hermiteBasisH20 n p) (h2ValueL (hermiteBasisH2 n r))
  refine ⟨hcomp, hmat, ?_⟩
  have hcond :=
    cor_IKrev (ContinuousLinearMap.id ℝ L2Ioo + K) (ContinuousLinearMap.id ℝ L2Ioo) K
      (ContinuousLinearMap.comp_id _) hβK hcoerK hcontK
      (linearIndependent_h2ValueL_hermiteBasisH2 n)
  rw [ContinuousLinearMap.comp_id, ← hmat, gramMass_h2ValueL_hermiteBasisH2] at hcond
  have hfac : 0 ≤ (1 + MK) / (1 + βK) := by
    have hu0 : h2ValueL (hermiteBasisH2 n (0, 0)) ≠ 0 := by
      intro h0
      have hpos := (posDef_hermiteMassMatrix n).diag_pos (i := ((0, 0) : Fin n × Fin 2))
      rw [← inner_h2ValueL_hermiteBasisH2, h0, inner_zero_left] at hpos
      exact lt_irrefl 0 hpos
    have hnorm_pos : 0 < ‖h2ValueL (hermiteBasisH2 n (0, 0))‖ := norm_pos_iff.mpr hu0
    have h0le := abs_nonneg (⟪h2ValueL (hermiteBasisH2 n (0, 0)),
      K (h2ValueL (hermiteBasisH2 n (0, 0)))⟫)
    have hMK_nonneg : 0 ≤ MK := by
      have hle := h0le.trans (hcontK (h2ValueL (hermiteBasisH2 n (0, 0)))
        (h2ValueL (hermiteBasisH2 n (0, 0))))
      rw [mul_assoc] at hle
      exact nonneg_of_mul_nonneg_left hle (mul_pos hnorm_pos hnorm_pos)
    exact div_nonneg (by linarith) (by linarith)
  exact hcond.trans (mul_le_mul_of_nonneg_left (prop_condM_repaired n) hfac)

end CompactPerturbationAndConditioning

end Papers.arxiv_2105_07963
