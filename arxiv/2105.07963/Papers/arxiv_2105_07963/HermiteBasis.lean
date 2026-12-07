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
public import Papers.arxiv_2105_07963.HermiteMass
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sobolev Space `H²₀(-1, 1)` and Conforming Cubic Hermite FEM Basis (Section 5.1–5.2)

Formalization of the Sobolev function space `H²₀(-1, 1)` and the conforming `C¹` piecewise cubic
Hermite finite-element basis on a uniform `(n + 1)`-cell mesh of `(-1, 1)` from
Mohr, Nakatsukasa, and Urzúa-Torres, *Full operator preconditioning and the accuracy of solving
linear systems* (`arXiv:2105.07963v1`, `main_plain.tex`, lines
1400–1625):

1. **Sobolev space `H²₀(-1, 1)` & continuous derivative operators**:
   `intervalOpen11`, `L2Ioo`, `H1Ioo`, `H2Ioo`, boundary trace `h2BoundaryTraceL`, closed subspace
   `H20Ioo` (`u(±1) = u'(±1) = 0`) containing `TauCeti.wkp0Submodule`, and continuous operators
   `h2ValueL`, `h2FirstDerivL`, `h2SecondDerivL`.
2. **Conforming piecewise cubic Hermite FEM basis**:
   Global `C¹` piecewise cubic basis functions `hermiteBasisFun n p` (`p : Fin n × Fin 2`) on the
   uniform grid `hermiteNode n` with step `Δx = 2 / (n + 1)`, lifted via weak derivatives to
   `hermiteBasisH2 n p : H2Ioo` and `hermiteBasisH20 n p : H20Ioo`.
3. **Exact Gram matrix identification (`eq:definition-mass-matrix`–`eq:M`) & linear
   independence**:
   `inner_h2ValueL_hermiteBasisH2` proving `⟪h2ValueL (hermiteBasisH2 n p), h2ValueL (hermiteBasisH2
   n q)⟫ = hermiteMassMatrix n p q`, together with `linearIndependent_h2ValueL_hermiteBasisH2` and
   `linearIndependent_hermiteBasisH20` deduced from `posDef_hermiteMassMatrix n`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2105_07963`:
* `intervalOpen11`, `L2Ioo`, `H1Ioo`, `H2Ioo`, `h2BoundaryTraceL`, `H20Ioo`,
  `wkp0Submodule_le_H20Ioo`, `h2FirstDerivL`, `h2SecondDerivL`, `h2ValueL`.
* `hermiteBasisFun`, `hermiteBasisDeriv1`, `hermiteBasisDeriv2`, `hermiteBasisH2`,
  `hermiteBasisH2_mem_H20Ioo`, `hermiteBasisH20`.
* `inner_h2ValueL_hermiteBasisH2`, `gramMass_h2ValueL_hermiteBasisH2`,
  `linearIndependent_h2ValueL_hermiteBasisH2`, `linearIndependent_hermiteBasisH20`.

## Source correspondence

`main_plain.tex`, Section 5.1–5.2
(``, ``, ``,
lines 1400–1625).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2105_07963

open MeasureTheory

/-! ### 1. Sobolev Space `H²₀(-1, 1)` and Continuous Derivative Operators -/

section FourthOrderSobolev

/-- The open interval `(-1, 1)` as an open set in `ℝ`. -/
abbrev intervalOpen11 : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

/-- Lebesgue space `L²(-1, 1)`. -/
noncomputable abbrev L2Ioo := Lp ℝ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))

/-- First-order Sobolev space `H¹(-1, 1) = W^{1,2}(-1, 1)`. -/
noncomputable abbrev H1Ioo := TauCeti.W1p volume intervalOpen11 2

/-- Second-order Sobolev space `H²(-1, 1) = W^{2,2}(-1, 1)`. -/
noncomputable abbrev H2Ioo := TauCeti.Wkp volume intervalOpen11 2 2

theorem neg_one_lt_one_real : (-1 : ℝ) < 1 := by norm_num

/-- Continuous boundary trace `(u(-1), u(1), u'(-1), u'(1))` on `H²(-1, 1)`. -/
noncomputable def h2BoundaryTraceL : H2Ioo →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  ((TauCeti.W1p.intervalTraceL (p := 2) neg_one_lt_one_real).comp
      (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := intervalOpen11) (p := 2) 1)).prod
    ((TauCeti.W1p.intervalTraceL (p := 2) neg_one_lt_one_real).comp
      (TauCeti.Wkp.derivW1pL (-1) 1 2))

/-- Homogeneous second-order Sobolev space
`H²₀(-1, 1) = {u ∈ H²(-1, 1) : u(±1) = u'(±1) = 0}` (`main_plain.tex` line 1403). -/
noncomputable def H20Ioo : Submodule ℝ H2Ioo :=
  LinearMap.ker h2BoundaryTraceL.toLinearMap

theorem mem_H20Ioo_iff (u : H2Ioo) :
    u ∈ H20Ioo ↔
      TauCeti.W1p.intervalTraceL (p := 2) neg_one_lt_one_real (TauCeti.Wkp.firstOrder 1 u) =
        (0, 0) ∧
      TauCeti.W1p.intervalTraceL (p := 2) neg_one_lt_one_real (TauCeti.Wkp.derivW1pL (-1) 1 2 u) =
        (0, 0) := by
  simp only [H20Ioo, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, h2BoundaryTraceL,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, Prod.mk_eq_zero]
  rw [TauCeti.Wkp.firstOrderL_apply 1 u]
  simp only [Prod.zero_eq_mk]

/-- Every compactly supported smooth test function `φ ∈ C_c^∞(-1, 1)` lies in `H²₀(-1, 1)`, hence
`W^{2,2}_0(-1, 1) ≤ H²₀(-1, 1)`. -/
theorem wkp0Submodule_le_H20Ioo :
    TauCeti.wkp0Submodule volume intervalOpen11 2 2 ≤ H20Ioo := by
  have hclosed : IsClosed (H20Ioo : Set H2Ioo) :=
    isClosed_eq h2BoundaryTraceL.continuous continuous_const
  intro u hu
  refine TauCeti.wkp0Submodule_subset_of_isClosed 2 hclosed (fun phi ↦ ?_) hu
  rw [SetLike.mem_coe, mem_H20Ioo_iff]
  have htsupp : tsupport (phi : ℝ → ℝ) ⊆ Set.Ioo (-1 : ℝ) 1 := phi.tsupport_subset
  have hphi_neg1 : (phi : ℝ → ℝ) (-1) = 0 := by
    by_contra h0
    have := htsupp (subset_tsupport _ h0)
    linarith [this.1]
  have hphi_pos1 : (phi : ℝ → ℝ) 1 = 0 := by
    by_contra h0
    have := htsupp (subset_tsupport _ h0)
    linarith [this.2]
  have hdphi_neg1 : deriv (phi : ℝ → ℝ) (-1) = 0 := by
    by_contra h0
    have := (tsupport_deriv_subset (f := (phi : ℝ → ℝ))).trans htsupp (subset_tsupport _ h0)
    linarith [this.1]
  have hdphi_pos1 : deriv (phi : ℝ → ℝ) 1 = 0 := by
    by_contra h0
    have := (tsupport_deriv_subset (f := (phi : ℝ → ℝ))).trans htsupp (subset_tsupport _ h0)
    linarith [this.2]
  have hrep1 :
      TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
          (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 phi)) =
        ⟨fun x : Set.Icc (-1 : ℝ) 1 ↦ (phi : ℝ → ℝ) x.1, by fun_prop⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff neg_one_lt_one_real]
    have hval1 :
        TauCeti.W1p.value
            (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 phi)) =
          TauCeti.testFunctionLp 2 phi := by
      rw [TauCeti.Wkp.value_firstOrder 1, TauCeti.Wkp.value_ofTestFunctionₗ 2 phi]
    rw [hval1]
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := intervalOpen11) 2 phi,
      ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    simp only [ContinuousMap.coe_mk]
    rw [hx, Set.projIcc_of_mem neg_one_lt_one_real.le (Set.Ioo_subset_Icc_self hxIoo)]
  have hrep2 :
      TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
          (TauCeti.Wkp.derivW1pL (-1) 1 2
            (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 phi)) =
        ⟨fun x : Set.Icc (-1 : ℝ) 1 ↦ deriv (phi : ℝ → ℝ) x.1,
          (phi.contDiff.continuous_deriv (by simp)).comp continuous_subtype_val⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff neg_one_lt_one_real]
    have hval :
        TauCeti.W1p.value
            (TauCeti.Wkp.derivW1pL (-1) 1 2
              (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 phi)) =
          TauCeti.gradientTestFunctionLp 2 phi := by
      rw [TauCeti.Wkp.value_derivW1pL _, TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 1 phi,
        TauCeti.Wkp.ofTestFunctionₗ_one]
      exact TauCeti.W1p.gradient_ofTestFunctionₗ phi
    rw [hval]
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
      (Omega := intervalOpen11) 2 phi, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    simp only [ContinuousMap.coe_mk]
    rw [hx, gradient_eq_deriv, starRingEnd_apply, star_trivial,
      Set.projIcc_of_mem neg_one_lt_one_real.le (Set.Ioo_subset_Icc_self hxIoo)]
  refine ⟨?_, ?_⟩
  · rw [TauCeti.W1p.intervalTraceL_apply, hrep1]
    ext <;> simp [hphi_neg1, hphi_pos1]
  · rw [TauCeti.W1p.intervalTraceL_apply, hrep2]
    ext <;> simp [hdphi_neg1, hdphi_pos1]

/-- Continuous second-derivative operator `u ↦ u'' : H²(-1, 1) →L[ℝ] L²(-1, 1)`. -/
noncomputable def h2SecondDerivL : H2Ioo →L[ℝ] L2Ioo :=
  (TauCeti.W1p.gradientL (mu := volume) (Omega := intervalOpen11) (p := 2)).comp
    (TauCeti.Wkp.derivW1pL (-1) 1 2)

/-- Definitional expansion of `h2SecondDerivL`. -/
theorem h2SecondDerivL_def :
    h2SecondDerivL =
      (TauCeti.W1p.gradientL (mu := volume) (Omega := intervalOpen11) (p := 2)).comp
        (TauCeti.Wkp.derivW1pL (-1) 1 2) := rfl

/-- Evaluation formula for `h2SecondDerivL`. -/
theorem h2SecondDerivL_apply (u : H2Ioo) :
    h2SecondDerivL u =
      TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (-1) 1 2 u) := by
  simp only [h2SecondDerivL, ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply]

/-- Continuous first-derivative operator `u ↦ u' : H²(-1, 1) →L[ℝ] L²(-1, 1)`. -/
noncomputable def h2FirstDerivL : H2Ioo →L[ℝ] L2Ioo :=
  (TauCeti.W1p.gradientL (mu := volume) (Omega := intervalOpen11) (p := 2)).comp
    (TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := intervalOpen11) (p := 2) 1)

/-- Definitional expansion of `h2FirstDerivL`. -/
theorem h2FirstDerivL_def :
    h2FirstDerivL =
      (TauCeti.W1p.gradientL (mu := volume) (Omega := intervalOpen11) (p := 2)).comp
        (TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := intervalOpen11) (p := 2) 1) := rfl

theorem h2FirstDerivL_apply (u : H2Ioo) :
    h2FirstDerivL u = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) := by
  let lo : H1Ioo := TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := intervalOpen11) (p := 2) 1 u
  have hlo : lo = TauCeti.Wkp.lowerOrder 1 u := TauCeti.Wkp.lowerOrderL_apply 1 u
  change TauCeti.W1p.gradientL lo = _
  rw [TauCeti.W1p.gradientL_apply, hlo]

/-- Continuous embedding `u ↦ u : H²(-1, 1) →L[ℝ] L²(-1, 1)`. -/
noncomputable def h2ValueL : H2Ioo →L[ℝ] L2Ioo :=
  TauCeti.Wkp.valueL (mu := volume) (Omega := intervalOpen11) (p := 2) 2

/-- Definitional expansion of `h2ValueL`. -/
theorem h2ValueL_def :
    h2ValueL = TauCeti.Wkp.valueL (mu := volume) (Omega := intervalOpen11) (p := 2) 2 := rfl

/-- Evaluation formula for `h2ValueL`. -/
@[grind =]
theorem h2ValueL_apply (u : H2Ioo) : h2ValueL u = TauCeti.Wkp.value 2 u :=
  TauCeti.Wkp.valueL_apply 2 u

/-- Construct an `H¹(-1, 1)` element from a continuous function `f` on `[-1, 1]` whose weak
derivative `f'` lies in `L²(-1, 1)`. -/
noncomputable def h1OfContinuousWeakDeriv {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hw : TauCeti.HasWeakLineDerivOn volume intervalOpen11 f f' 1) : H1Ioo := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  have hf_mem : MemLp f 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have haes : AEStronglyMeasurable f (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      (hf.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
    refine MemLp.of_bound haes C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC x (Set.Ioo_subset_Icc_self hx)
  refine TauCeti.W1p.mk (hf_mem.toLp f) (hf'.toLp f') (TauCeti.hasWeakFDerivOn_iff.mpr fun c ↦ ?_)
  have hw1 := (hw.congr_ae hf_mem.coeFn_toLp.symm).congr_ae_deriv hf'.coeFn_toLp.symm
  have hw2 := hw1.smul_direction c
  have hfn : (c • (hf'.toLp f' : ℝ → ℝ)) = fun x ↦ c * (hf'.toLp f' : ℝ → ℝ) x := rfl
  rw [hfn, smul_eq_mul, mul_one] at hw2
  simpa [mul_comm] using hw2

/-- Evaluation of the continuous interval representative of `h1OfContinuousWeakDeriv`. -/
theorem intervalRepresentative_h1OfContinuousWeakDeriv {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hw : TauCeti.HasWeakLineDerivOn volume intervalOpen11 f f' 1) (t : Set.Icc (-1 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
      (h1OfContinuousWeakDeriv hf hf' hw) t = f t.1 := by
  have hrep : TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
      (h1OfContinuousWeakDeriv hf hf' hw) =
      ⟨(Set.Icc (-1 : ℝ) 1).domRestrict f, hf.domRestrict⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff neg_one_lt_one_real]
    dsimp only [h1OfContinuousWeakDeriv]
    rw [TauCeti.W1p.value_mk]
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hf_mem : MemLp f 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
      have haes : AEStronglyMeasurable f (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
        (hf.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
      refine MemLp.of_bound haes C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hC x (Set.Ioo_subset_Icc_self hx)
    filter_upwards [hf_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    simp only [ContinuousMap.coe_mk, Set.domRestrict_apply]
    rw [hx, Set.projIcc_of_mem neg_one_lt_one_real.le (Set.Ioo_subset_Icc_self hxIoo)]
  exact congrArg (fun g : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦ g t) hrep

/-- Gradient of `h1OfContinuousWeakDeriv hf hf' hw` recovers `hf'.toLp f'`. -/
theorem gradient_h1OfContinuousWeakDeriv {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hw : TauCeti.HasWeakLineDerivOn volume intervalOpen11 f f' 1) :
    TauCeti.W1p.gradient (h1OfContinuousWeakDeriv hf hf' hw) = hf'.toLp f' := by
  dsimp only [h1OfContinuousWeakDeriv]
  exact TauCeti.W1p.gradient_mk _ _ _

/-- Value of `h1OfContinuousWeakDeriv hf hf' hw` equals `f` almost everywhere on `(-1, 1)`. -/
theorem value_h1OfContinuousWeakDeriv_ae {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hw : TauCeti.HasWeakLineDerivOn volume intervalOpen11 f f' 1) :
    (TauCeti.W1p.value (h1OfContinuousWeakDeriv hf hf' hw) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)] f := by
  dsimp only [h1OfContinuousWeakDeriv]
  rw [TauCeti.W1p.value_mk]
  exact MemLp.coeFn_toLp _

end FourthOrderSobolev

/-! ### 2. Conforming Cubic Hermite Basis on Uniform Mesh of `(-1, 1)` -/

section CubicHermiteBasis

/-- Global `C¹` piecewise cubic Hermite basis function `φ_{k, a}` (`p = (k, a) : Fin n × Fin 2`)
on the uniform `(n + 1)`-cell mesh of `(-1, 1)` (`main_plain.tex` lines 1435–1455, 1609–1625):
supported on `[x_k, x_{k+2}]` around interior vertex `x_{k+1} = -1 + (k + 1) Δx`. -/
noncomputable def hermiteBasisFun (n : ℕ) (p : Fin n × Fin 2) (x : ℝ) : ℝ :=
  let dx := hermiteMeshStep n
  let xl := hermiteNode n p.1.1
  let xm := hermiteNode n (p.1.1 + 1)
  let xr := hermiteNode n (p.1.1 + 2)
  if xl ≤ x ∧ x < xm then
    if p.2 = 0 then hermiteRefH01 ((x - xl) / dx) else hermiteRefH11 ((x - xl) / dx)
  else if xm ≤ x ∧ x ≤ xr then
    if p.2 = 0 then hermiteRefH00 ((x - xm) / dx) else hermiteRefH10 ((x - xm) / dx)
  else 0

/-- Continuous first derivative `φ'_{k, a}` of the global cubic Hermite basis function. -/
noncomputable def hermiteBasisDeriv1 (n : ℕ) (p : Fin n × Fin 2) (x : ℝ) : ℝ :=
  let dx := hermiteMeshStep n
  let xl := hermiteNode n p.1.1
  let xm := hermiteNode n (p.1.1 + 1)
  let xr := hermiteNode n (p.1.1 + 2)
  if xl ≤ x ∧ x < xm then
    let t := (x - xl) / dx
    (1 / dx) * (if p.2 = 0 then 6 * t * (1 - t) else t * (2 - 3 * t))
  else if xm ≤ x ∧ x ≤ xr then
    let t := (x - xm) / dx
    (1 / dx) * (if p.2 = 0 then 6 * t * (t - 1) else -(1 - t) * (1 - 3 * t))
  else 0

/-- Piecewise linear second derivative `φ''_{k, a}` of the global cubic Hermite basis function. -/
noncomputable def hermiteBasisDeriv2 (n : ℕ) (p : Fin n × Fin 2) (x : ℝ) : ℝ :=
  let dx := hermiteMeshStep n
  let xl := hermiteNode n p.1.1
  let xm := hermiteNode n (p.1.1 + 1)
  let xr := hermiteNode n (p.1.1 + 2)
  if xl ≤ x ∧ x < xm then
    let t := (x - xl) / dx
    (1 / dx ^ 2) * (if p.2 = 0 then 6 - 12 * t else 2 - 6 * t)
  else if xm ≤ x ∧ x ≤ xr then
    let t := (x - xm) / dx
    (1 / dx ^ 2) * (if p.2 = 0 then 12 * t - 6 else 4 - 6 * t)
  else 0

lemma hermiteNode_zero (n : ℕ) : hermiteNode n 0 = -1 := by
  simp [hermiteNode_def]

lemma hermiteNode_last (n : ℕ) : hermiteNode n (n + 1) = 1 := by
  simp only [hermiteNode_def, hermiteMeshStep_def, Nat.cast_add, Nat.cast_one]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  ring

lemma hermiteNode_succ (n m : ℕ) :
    hermiteNode n (m + 1) = hermiteNode n m + hermiteMeshStep n := by
  simp only [hermiteNode_def, Nat.cast_add, Nat.cast_one]
  ring

lemma hermiteNode_strictMono (n : ℕ) : StrictMono (hermiteNode n) := by
  intro a b hab
  simp only [hermiteNode_def]
  have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  nlinarith [hermiteMeshStep_pos n]

lemma hermiteNode_mem_Icc {n m : ℕ} (hm : m ≤ n + 1) :
    hermiteNode n m ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← hermiteNode_zero n]
    exact (hermiteNode_strictMono n).monotone (Nat.zero_le m)
  · rw [← hermiteNode_last n]
    exact (hermiteNode_strictMono n).monotone hm

private lemma hermitePiecewise_eq_cell {α : Type*} (n k : ℕ) (m : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (hermiteNode n m.1) (hermiteNode n (m.1 + 1)))
    (fL fR : ℕ → ℝ → α) (z : α) :
    (if hermiteNode n k ≤ x ∧ x < hermiteNode n (k + 1) then fL k x
     else if hermiteNode n (k + 1) ≤ x ∧ x ≤ hermiteNode n (k + 2) then fR (k + 1) x
     else z) =
      if m.1 = k then fL m.1 x
      else if m.1 = k + 1 then fR m.1 x
      else z := by
  have hmono := hermiteNode_strictMono n
  by_cases hm0 : m.1 = k
  · have h1 : hermiteNode n k ≤ x ∧ x < hermiteNode n (k + 1) := by
      rw [← hm0]; exact ⟨hx.1.le, hx.2⟩
    simp [hm0, h1]
  · by_cases hm1 : m.1 = k + 1
    · have hnot1 : ¬ (hermiteNode n k ≤ x ∧ x < hermiteNode n (k + 1)) := by
        rintro ⟨_, hlt⟩
        have hkm : hermiteNode n (k + 1) ≤ hermiteNode n m.1 := hmono.monotone (by omega)
        linarith [hx.1]
      have h2 : hermiteNode n (k + 1) ≤ x ∧ x ≤ hermiteNode n (k + 2) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, ← hm1]
        exact ⟨hx.1.le, hx.2.le⟩
      simp [hm1, hnot1, h2]
    · have hnot1 : ¬ (hermiteNode n k ≤ x ∧ x < hermiteNode n (k + 1)) := by
        rintro ⟨hle, hlt⟩
        rcases lt_or_gt_of_ne hm0 with _ | _
        · have : hermiteNode n (m.1 + 1) ≤ hermiteNode n k := hmono.monotone (by omega)
          linarith [hx.2]
        · have : hermiteNode n (k + 1) ≤ hermiteNode n m.1 := hmono.monotone (by omega)
          linarith [hx.1]
      have hnot2 : ¬ (hermiteNode n (k + 1) ≤ x ∧ x ≤ hermiteNode n (k + 2)) := by
        rintro ⟨hle, hle2⟩
        rcases lt_or_gt_of_ne hm1 with _ | _
        · have : hermiteNode n (m.1 + 1) ≤ hermiteNode n (k + 1) := hmono.monotone (by omega)
          linarith [hx.2]
        · have : hermiteNode n (k + 2) ≤ hermiteNode n m.1 := hmono.monotone (by omega)
          linarith [hx.1]
      simp [hm0, hm1, hnot1, hnot2]

private lemma hermiteBasisFun_eq_cell (n : ℕ) (p : Fin n × Fin 2) (m : Fin (n + 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (hermiteNode n m.1) (hermiteNode n (m.1 + 1))) :
    hermiteBasisFun n p x =
      if m.1 = p.1.1 then
        if p.2 = 0 then hermiteRefH01 ((x - hermiteNode n m.1) / hermiteMeshStep n)
        else hermiteRefH11 ((x - hermiteNode n m.1) / hermiteMeshStep n)
      else if m.1 = p.1.1 + 1 then
        if p.2 = 0 then hermiteRefH00 ((x - hermiteNode n m.1) / hermiteMeshStep n)
        else hermiteRefH10 ((x - hermiteNode n m.1) / hermiteMeshStep n)
      else 0 :=
  hermitePiecewise_eq_cell n p.1.1 m hx
    (fun idx y ↦ if p.2 = 0 then hermiteRefH01 ((y - hermiteNode n idx) / hermiteMeshStep n)
      else hermiteRefH11 ((y - hermiteNode n idx) / hermiteMeshStep n))
    (fun idx y ↦ if p.2 = 0 then hermiteRefH00 ((y - hermiteNode n idx) / hermiteMeshStep n)
      else hermiteRefH10 ((y - hermiteNode n idx) / hermiteMeshStep n)) 0

private lemma hermiteBasisDeriv1_eq_cell (n : ℕ) (p : Fin n × Fin 2) (m : Fin (n + 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (hermiteNode n m.1) (hermiteNode n (m.1 + 1))) :
    hermiteBasisDeriv1 n p x =
      if m.1 = p.1.1 then
        let t := (x - hermiteNode n m.1) / hermiteMeshStep n
        (1 / hermiteMeshStep n) * (if p.2 = 0 then 6 * t * (1 - t) else t * (2 - 3 * t))
      else if m.1 = p.1.1 + 1 then
        let t := (x - hermiteNode n m.1) / hermiteMeshStep n
        (1 / hermiteMeshStep n) *
          (if p.2 = 0 then 6 * t * (t - 1) else -(1 - t) * (1 - 3 * t))
      else 0 :=
  hermitePiecewise_eq_cell n p.1.1 m hx
    (fun idx y ↦
      let t := (y - hermiteNode n idx) / hermiteMeshStep n
      (1 / hermiteMeshStep n) * (if p.2 = 0 then 6 * t * (1 - t) else t * (2 - 3 * t)))
    (fun idx y ↦
      let t := (y - hermiteNode n idx) / hermiteMeshStep n
      (1 / hermiteMeshStep n) *
        (if p.2 = 0 then 6 * t * (t - 1) else -(1 - t) * (1 - 3 * t))) 0

private lemma hermiteBasisDeriv2_eq_cell (n : ℕ) (p : Fin n × Fin 2) (m : Fin (n + 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (hermiteNode n m.1) (hermiteNode n (m.1 + 1))) :
    hermiteBasisDeriv2 n p x =
      if m.1 = p.1.1 then
        let t := (x - hermiteNode n m.1) / hermiteMeshStep n
        (1 / hermiteMeshStep n ^ 2) * (if p.2 = 0 then 6 - 12 * t else 2 - 6 * t)
      else if m.1 = p.1.1 + 1 then
        let t := (x - hermiteNode n m.1) / hermiteMeshStep n
        (1 / hermiteMeshStep n ^ 2) * (if p.2 = 0 then 12 * t - 6 else 4 - 6 * t)
      else 0 :=
  hermitePiecewise_eq_cell n p.1.1 m hx
    (fun idx y ↦
      let t := (y - hermiteNode n idx) / hermiteMeshStep n
      (1 / hermiteMeshStep n ^ 2) * (if p.2 = 0 then 6 - 12 * t else 2 - 6 * t))
    (fun idx y ↦
      let t := (y - hermiteNode n idx) / hermiteMeshStep n
      (1 / hermiteMeshStep n ^ 2) * (if p.2 = 0 then 12 * t - 6 else 4 - 6 * t)) 0

private lemma continuous_piecewiseTwoCells {xl xm xr : ℝ} (h1 : xl < xm) (h2 : xm < xr)
    {f fL fR : ℝ → ℝ} (hfL : Continuous fL) (hfR : Continuous fR)
    (hdef : ∀ x : ℝ, f x =
      if xl ≤ x ∧ x < xm then fL x else if xm ≤ x ∧ x ≤ xr then fR x else 0)
    (hxl : fL xl = 0) (hxm : fL xm = fR xm) (hxr : fR xr = 0) :
    Continuous f := by
  have hIic : ContinuousOn f (Set.Iic xl) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    rw [hdef]
    rcases lt_or_eq_of_le hx with hlt | rfl
    · have hn1 : ¬ (xl ≤ x ∧ x < xm) := fun h ↦ hlt.not_ge h.1
      have hn2 : ¬ (xm ≤ x ∧ x ≤ xr) := fun h ↦ (hlt.trans h1).not_ge h.1
      simp [hn1, hn2]
    · simp [h1, hxl]
  have hIcc1 : ContinuousOn f (Set.Icc xl xm) := by
    refine hfL.continuousOn.congr fun x hx ↦ ?_
    rw [hdef]
    rcases lt_or_eq_of_le hx.2 with hlt | hx_eq
    · simp [hx.1, hlt]
    · subst hx_eq
      simp [h2.le, hxm]
  have hIcc2 : ContinuousOn f (Set.Icc xm xr) := by
    refine hfR.continuousOn.congr fun x hx ↦ ?_
    rw [hdef]
    have hn1 : ¬ (xl ≤ x ∧ x < xm) := fun h ↦ hx.1.not_gt h.2
    simp [hn1, hx.1, hx.2]
  have hIci : ContinuousOn f (Set.Ici xr) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    rw [hdef]
    rcases lt_or_eq_of_le hx with hgt | rfl
    · have hn1 : ¬ (xl ≤ x ∧ x < xm) := fun h ↦ (h2.trans hgt).not_gt h.2
      have hn2 : ¬ (xm ≤ x ∧ x ≤ xr) := fun h ↦ hgt.not_ge h.2
      simp [hn1, hn2]
    · have hn1 : ¬ (xl ≤ xr ∧ xr < xm) := fun h ↦ h2.not_gt h.2
      simp [hn1, h2.le, hxr]
  have hunion1 : ContinuousOn f (Set.Iic xl ∪ Set.Icc xl xm) :=
    ContinuousOn.union_of_isClosed hIic hIcc1 isClosed_Iic isClosed_Icc
  have hunion2 : ContinuousOn f ((Set.Iic xl ∪ Set.Icc xl xm) ∪ Set.Icc xm xr) :=
    ContinuousOn.union_of_isClosed hunion1 hIcc2 (isClosed_Iic.union isClosed_Icc) isClosed_Icc
  have hunion3 : ContinuousOn f (((Set.Iic xl ∪ Set.Icc xl xm) ∪ Set.Icc xm xr) ∪ Set.Ici xr) :=
    ContinuousOn.union_of_isClosed hunion2 hIci
      ((isClosed_Iic.union isClosed_Icc).union isClosed_Icc) isClosed_Ici
  have huniv : ((Set.Iic xl ∪ Set.Icc xl xm) ∪ Set.Icc xm xr) ∪ Set.Ici xr = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    by_cases hle1 : x ≤ xl
    · exact Or.inl (Or.inl (Or.inl hle1))
    · by_cases hle2 : x ≤ xm
      · exact Or.inl (Or.inl (Or.inr ⟨le_of_not_ge hle1, hle2⟩))
      · by_cases hle3 : x ≤ xr
        · exact Or.inl (Or.inr ⟨le_of_not_ge hle2, hle3⟩)
        · exact Or.inr (le_of_not_ge hle3)
  rw [huniv] at hunion3
  exact continuousOn_univ.mp hunion3

theorem continuous_hermiteBasisFun (n : ℕ) (p : Fin n × Fin 2) :
    Continuous (hermiteBasisFun n p) := by
  have hmono := hermiteNode_strictMono n
  refine continuous_piecewiseTwoCells
    (hmono (by omega : p.1.1 < p.1.1 + 1))
    (hmono (by omega : p.1.1 + 1 < p.1.1 + 2))
    (by simp only [hermiteRefH01_def, hermiteRefH11_def]; split_ifs <;> fun_prop)
    (by simp only [hermiteRefH00_def, hermiteRefH10_def]; split_ifs <;> fun_prop)
    (fun _ ↦ rfl) ?_ ?_ ?_
  · split_ifs <;> simp [hermiteRefH01_def, hermiteRefH11_def]
  · have hstep : (hermiteNode n (p.1.1 + 1) - hermiteNode n p.1.1) / hermiteMeshStep n = 1 := by
      rw [hermiteNode_succ]
      have hne := (hermiteMeshStep_pos n).ne'
      simp [hne]
    split_ifs <;> simp [hstep, hermiteRefH01_def, hermiteRefH11_def, hermiteRefH00_def,
      hermiteRefH10_def]; norm_num
  · have hstep : (hermiteNode n (p.1.1 + 2) - hermiteNode n (p.1.1 + 1)) /
        hermiteMeshStep n = 1 := by
      rw [hermiteNode_succ]
      have hne := (hermiteMeshStep_pos n).ne'
      simp [hne]
    split_ifs <;> simp [hstep, hermiteRefH00_def, hermiteRefH10_def]

theorem continuous_hermiteBasisDeriv1 (n : ℕ) (p : Fin n × Fin 2) :
    Continuous (hermiteBasisDeriv1 n p) := by
  have hmono := hermiteNode_strictMono n
  refine continuous_piecewiseTwoCells
    (hmono (by omega : p.1.1 < p.1.1 + 1))
    (hmono (by omega : p.1.1 + 1 < p.1.1 + 2))
    (by split_ifs <;> fun_prop)
    (by split_ifs <;> fun_prop)
    (fun _ ↦ rfl) ?_ ?_ ?_
  · split_ifs <;> simp
  · have hstep : (hermiteNode n (p.1.1 + 1) - hermiteNode n p.1.1) / hermiteMeshStep n = 1 := by
      rw [hermiteNode_succ]
      have hne := (hermiteMeshStep_pos n).ne'
      simp [hne]
    split_ifs <;> simp [hstep]; ring
  · have hstep : (hermiteNode n (p.1.1 + 2) - hermiteNode n (p.1.1 + 1)) /
        hermiteMeshStep n = 1 := by
      rw [hermiteNode_succ]
      have hne := (hermiteMeshStep_pos n).ne'
      simp [hne]
    split_ifs <;> simp [hstep]

private lemma memLp_Ioo_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have haes : AEStronglyMeasurable f (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
  refine MemLp.of_bound haes C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Set.Ioo_subset_Icc_self hx)

private lemma memLp_hermiteBasisDeriv2 (n : ℕ) (p : Fin n × Fin 2) :
    MemLp (hermiteBasisDeriv2 n p) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  let dx := hermiteMeshStep n
  let xl := hermiteNode n p.1.1
  let xm := hermiteNode n (p.1.1 + 1)
  let xr := hermiteNode n (p.1.1 + 2)
  let fL : ℝ → ℝ := fun x ↦
    let t := (x - xl) / dx
    (1 / dx ^ 2) * (if p.2 = 0 then 6 - 12 * t else 2 - 6 * t)
  let fR : ℝ → ℝ := fun x ↦
    let t := (x - xm) / dx
    (1 / dx ^ 2) * (if p.2 = 0 then 12 * t - 6 else 4 - 6 * t)
  have hfL_meas : Measurable fL := by dsimp [fL]; split_ifs <;> fun_prop
  have hfR_meas : Measurable fR := by dsimp [fR]; split_ifs <;> fun_prop
  have hmeas : Measurable (hermiteBasisDeriv2 n p) := by
    change Measurable (fun x ↦
      if xl ≤ x ∧ x < xm then fL x else if xm ≤ x ∧ x ≤ xr then fR x else 0)
    exact Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) hfL_meas
      (Measurable.ite measurableSet_Icc hfR_meas measurable_const)
  obtain ⟨CL, hCL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (by dsimp [fL]; split_ifs <;> fun_prop : Continuous fL).continuousOn
  obtain ⟨CR, hCR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (by dsimp [fR]; split_ifs <;> fun_prop : Continuous fR).continuousOn
  refine MemLp.of_bound hmeas.aestronglyMeasurable (max 0 (max CL CR)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  change ‖if xl ≤ x ∧ x < xm then fL x else if xm ≤ x ∧ x ≤ xr then fR x else 0‖ ≤ _
  split_ifs with h1 h2
  · exact (hCL x (Set.Ioo_subset_Icc_self hx)).trans
      ((le_max_left CL CR).trans (le_max_right 0 _))
  · exact (hCR x (Set.Ioo_subset_Icc_self hx)).trans
      ((le_max_right CL CR).trans (le_max_right 0 _))
  · simp

private lemma hasDerivAt_hermiteBasisFun_cell (n : ℕ) (p : Fin n × Fin 2) (m : Fin (n + 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (hermiteNode n m.1) (hermiteNode n (m.1 + 1))) :
    HasDerivAt (hermiteBasisFun n p) (hermiteBasisDeriv1 n p x) x := by
  have hev : hermiteBasisFun n p =ᶠ[nhds x] fun y ↦
      if m.1 = p.1.1 then
        if p.2 = 0 then hermiteRefH01 ((y - hermiteNode n m.1) / hermiteMeshStep n)
        else hermiteRefH11 ((y - hermiteNode n m.1) / hermiteMeshStep n)
      else if m.1 = p.1.1 + 1 then
        if p.2 = 0 then hermiteRefH00 ((y - hermiteNode n m.1) / hermiteMeshStep n)
        else hermiteRefH10 ((y - hermiteNode n m.1) / hermiteMeshStep n)
      else 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hermiteBasisFun_eq_cell n p m hy
  rw [hermiteBasisDeriv1_eq_cell n p m hx]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  let dx := hermiteMeshStep n
  let xm := hermiteNode n m.1
  have ht : HasDerivAt (fun y : ℝ ↦ (y - xm) / dx) (1 / dx) x := by
    convert ((hasDerivAt_id' x).sub_const xm).div_const dx using 1
  by_cases hm0 : m.1 = p.1.1
  · simp only [hm0, ↓reduceIte]
    by_cases hp0 : p.2 = 0
    · simp only [hp0, ↓reduceIte, hermiteRefH01_def]
      have h1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2) * (3 - 2 * t))
          (6 * ((x - xm) / dx) * (1 - (x - xm) / dx)) ((x - xm) / dx) := by
        convert ((hasDerivAt_id' ((x - xm) / dx)).fun_pow 2).mul
          (((hasDerivAt_id' ((x - xm) / dx)).const_mul 2).const_sub 3) using 1
        norm_num; ring
      have hc : HasDerivAt (fun y ↦ ((y - xm) / dx) ^ 2 * (3 - 2 * ((y - xm) / dx)))
          (1 / dx * (6 * ((x - xm) / dx) * (1 - (x - xm) / dx))) x := by
        refine (h1.comp x ht).congr_deriv ?_
        ring
      simpa [dx, xm, hm0] using hc
    · simp only [hp0, ↓reduceIte, hermiteRefH11_def]
      have h1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2) * (1 - t))
          (((x - xm) / dx) * (2 - 3 * ((x - xm) / dx))) ((x - xm) / dx) := by
        convert ((hasDerivAt_id' ((x - xm) / dx)).fun_pow 2).mul
          ((hasDerivAt_id' ((x - xm) / dx)).const_sub 1) using 1
        norm_num; ring
      have hc : HasDerivAt (fun y ↦ ((y - xm) / dx) ^ 2 * (1 - (y - xm) / dx))
          (1 / dx * (((x - xm) / dx) * (2 - 3 * ((x - xm) / dx)))) x := by
        refine (h1.comp x ht).congr_deriv ?_
        ring
      simpa [dx, xm, hm0] using hc
  · simp only [hm0, ↓reduceIte]
    by_cases hm1 : m.1 = p.1.1 + 1
    · simp only [hm1, ↓reduceIte]
      by_cases hp0 : p.2 = 0
      · simp only [hp0, ↓reduceIte, hermiteRefH00_def]
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 * (1 + 2 * t))
            (6 * ((x - xm) / dx) * ((x - xm) / dx - 1)) ((x - xm) / dx) := by
          convert (((hasDerivAt_id' ((x - xm) / dx)).const_sub 1).fun_pow 2).mul
            (((hasDerivAt_id' ((x - xm) / dx)).const_mul 2).const_add 1) using 1
          norm_num; ring
        have hc : HasDerivAt (fun y ↦ (1 - (y - xm) / dx) ^ 2 * (1 + 2 * ((y - xm) / dx)))
            (1 / dx * (6 * ((x - xm) / dx) * ((x - xm) / dx - 1))) x := by
          refine (h1.comp x ht).congr_deriv ?_
          ring
        simpa [dx, xm, hm1] using hc
      · simp only [hp0, ↓reduceIte, hermiteRefH10_def]
        have h1 : HasDerivAt (fun t : ℝ ↦ -t * (1 - t) ^ 2)
            (-(1 - (x - xm) / dx) * (1 - 3 * ((x - xm) / dx))) ((x - xm) / dx) := by
          convert (hasDerivAt_id' ((x - xm) / dx)).neg.mul
            (((hasDerivAt_id' ((x - xm) / dx)).const_sub 1).fun_pow 2) using 1
          norm_num; ring
        have hc : HasDerivAt (fun y ↦ -((y - xm) / dx) * (1 - (y - xm) / dx) ^ 2)
            (1 / dx * (-(1 - (x - xm) / dx) * (1 - 3 * ((x - xm) / dx)))) x := by
          refine (h1.comp x ht).congr_deriv ?_
          ring
        simpa [dx, xm, hm1] using hc
    · simp [hm1, hasDerivAt_const]

private lemma hasDerivAt_hermiteBasisDeriv1_cell (n : ℕ) (p : Fin n × Fin 2) (m : Fin (n + 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (hermiteNode n m.1) (hermiteNode n (m.1 + 1))) :
    HasDerivAt (hermiteBasisDeriv1 n p) (hermiteBasisDeriv2 n p x) x := by
  have hev : hermiteBasisDeriv1 n p =ᶠ[nhds x] fun y ↦
      if m.1 = p.1.1 then
        let t := (y - hermiteNode n m.1) / hermiteMeshStep n
        (1 / hermiteMeshStep n) * (if p.2 = 0 then 6 * t * (1 - t) else t * (2 - 3 * t))
      else if m.1 = p.1.1 + 1 then
        let t := (y - hermiteNode n m.1) / hermiteMeshStep n
        (1 / hermiteMeshStep n) *
          (if p.2 = 0 then 6 * t * (t - 1) else -(1 - t) * (1 - 3 * t))
      else 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hermiteBasisDeriv1_eq_cell n p m hy
  rw [hermiteBasisDeriv2_eq_cell n p m hx]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  let dx := hermiteMeshStep n
  let xm := hermiteNode n m.1
  have ht : HasDerivAt (fun y : ℝ ↦ (y - xm) / dx) (1 / dx) x := by
    convert ((hasDerivAt_id' x).sub_const xm).div_const dx using 1
  by_cases hm0 : m.1 = p.1.1
  · simp only [hm0, ↓reduceIte]
    by_cases hp0 : p.2 = 0
    · simp only [hp0, ↓reduceIte]
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / dx) * (6 * t * (1 - t)))
          ((1 / dx) * (6 - 12 * ((x - xm) / dx))) ((x - xm) / dx) := by
        convert ((((hasDerivAt_id' ((x - xm) / dx)).const_mul 6).mul
          ((hasDerivAt_id' ((x - xm) / dx)).const_sub 1)).const_mul (1 / dx)) using 1
        ring
      have hc : HasDerivAt
          (fun y ↦ 1 / dx * (6 * ((y - xm) / dx) * (1 - (y - xm) / dx)))
          (1 / dx ^ 2 * (6 - 12 * ((x - xm) / dx))) x := by
        refine (h1.comp x ht).congr_deriv ?_
        ring
      simpa [dx, xm, hm0] using hc
    · simp only [hp0, ↓reduceIte]
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / dx) * (t * (2 - 3 * t)))
          ((1 / dx) * (2 - 6 * ((x - xm) / dx))) ((x - xm) / dx) := by
        convert (((hasDerivAt_id' ((x - xm) / dx)).mul
          (((hasDerivAt_id' ((x - xm) / dx)).const_mul 3).const_sub 2)).const_mul (1 / dx)) using 1
        ring
      have hc : HasDerivAt
          (fun y ↦ 1 / dx * (((y - xm) / dx) * (2 - 3 * ((y - xm) / dx))))
          (1 / dx ^ 2 * (2 - 6 * ((x - xm) / dx))) x := by
        refine (h1.comp x ht).congr_deriv ?_
        ring
      simpa [dx, xm, hm0] using hc
  · simp only [hm0, ↓reduceIte]
    by_cases hm1 : m.1 = p.1.1 + 1
    · simp only [hm1, ↓reduceIte]
      by_cases hp0 : p.2 = 0
      · simp only [hp0, ↓reduceIte]
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 / dx) * (6 * t * (t - 1)))
            ((1 / dx) * (12 * ((x - xm) / dx) - 6)) ((x - xm) / dx) := by
          convert ((((hasDerivAt_id' ((x - xm) / dx)).const_mul 6).mul
            ((hasDerivAt_id' ((x - xm) / dx)).sub_const 1)).const_mul (1 / dx)) using 1
          ring
        have hc : HasDerivAt
            (fun y ↦ 1 / dx * (6 * ((y - xm) / dx) * (((y - xm) / dx) - 1)))
            (1 / dx ^ 2 * (12 * ((x - xm) / dx) - 6)) x := by
          refine (h1.comp x ht).congr_deriv ?_
          ring
        simpa [dx, xm, hm1] using hc
      · simp only [hp0, ↓reduceIte]
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 / dx) * (-(1 - t) * (1 - 3 * t)))
            ((1 / dx) * (4 - 6 * ((x - xm) / dx))) ((x - xm) / dx) := by
          convert ((((hasDerivAt_id' ((x - xm) / dx)).sub_const 1).mul
            (((hasDerivAt_id' ((x - xm) / dx)).const_mul 3).const_sub 1)).const_mul
              (1 / dx)) using 1
          · ext t; simp only [Pi.mul_apply]; ring
          · ring
        have hc : HasDerivAt
            (fun y ↦ 1 / dx * (-(1 - (y - xm) / dx) * (1 - 3 * ((y - xm) / dx))))
            (1 / dx ^ 2 * (4 - 6 * ((x - xm) / dx))) x := by
          refine (h1.comp x ht).congr_deriv ?_
          ring
        simpa [dx, xm, hm1] using hc
    · simp [hm1, hasDerivAt_const]

private lemma hasWeakLineDerivOn_of_piecewise_hasDerivAt (n : ℕ) {u u' : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc (-1 : ℝ) 1))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hderiv : ∀ m : Fin (n + 1), ∀ x ∈ Set.Ioo (hermiteNode n m.1) (hermiteNode n (m.1 + 1)),
      HasDerivAt u (u' x) x) :
    TauCeti.HasWeakLineDerivOn volume intervalOpen11 u u' 1 := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  have hint_Ioo : IntegrableOn u' (Set.Ioo (-1 : ℝ) 1) := hu'.integrable one_le_two
  have hint_Icc : IntegrableOn u' (Set.Icc (-1 : ℝ) 1) :=
    hint_Ioo.congr_set_ae Ioo_ae_eq_Icc.symm
  have hint_sub : ∀ {a b : ℝ}, -1 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable u' volume a b := by
    intro a b ha hab hb
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hint_Icc.mono_set fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hcell_ftc : ∀ (m : Fin (n + 1)) {a b : ℝ},
      hermiteNode n m.1 ≤ a → a ≤ b → b ≤ hermiteNode n (m.1 + 1) →
      (∫ s in a..b, u' s) = u b - u a := by
    intro m a b ha hab hb
    have ha_ge : -1 ≤ a := (hermiteNode_mem_Icc (by omega : m.1 ≤ n + 1)).1.trans ha
    have hb_le : b ≤ 1 := hb.trans (hermiteNode_mem_Icc (by omega : m.1 + 1 ≤ n + 1)).2
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hu.mono fun x hx ↦ ⟨ha_ge.trans hx.1, hx.2.trans hb_le⟩)
      (fun x hx ↦ hderiv m x ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩)
      (hint_sub ha_ge hab hb_le)
  have hprefix : ∀ k : ℕ, (hk : k ≤ n + 1) → ∀ x ∈ Set.Icc (-1 : ℝ) (hermiteNode n k),
      (∫ s in (-1 : ℝ)..x, u' s) = u x - u (-1) := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      rw [hermiteNode_zero] at hx
      have hx1 : x = -1 := le_antisymm hx.2 hx.1
      subst hx1
      simp
    | succ k ih =>
      intro hk x hx
      by_cases hle : x ≤ hermiteNode n k
      · exact ih (by omega) x ⟨hx.1, hle⟩
      · have hge : hermiteNode n k ≤ x := le_of_not_ge hle
        have hxk_mem := hermiteNode_mem_Icc (by omega : k ≤ n + 1)
        have hx_le1 : x ≤ 1 := hx.2.trans (hermiteNode_mem_Icc hk).2
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hint_sub le_rfl hxk_mem.1 hxk_mem.2) (hint_sub hxk_mem.1 hge hx_le1)
        rw [← hsplit, ih (by omega) (hermiteNode n k) ⟨hxk_mem.1, le_rfl⟩,
          hcell_ftc ⟨k, by omega⟩ le_rfl hge hx.2]
        ring
  have heq : u =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun x ↦ u (-1) + ∫ s in (-1 : ℝ)..x, u' s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hftc := hprefix (n + 1) le_rfl x
      ⟨hx.1.le, hx.2.le.trans (hermiteNode_last n).symm.le⟩
    linarith
  have hweak := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := intervalOpen11)
    (v := 1) (u (-1))).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint_Ioo)
  exact (hweak.congr_ae heq.symm).congr_ae_deriv
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))

/-- Existence of an `H²(-1, 1)` lift of the `C¹` piecewise cubic Hermite basis function. -/
lemma exists_hermiteBasisH2 (n : ℕ) (p : Fin n × Fin 2) :
    ∃ u : H2Ioo,
      TauCeti.Wkp.value 2 u =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] hermiteBasisFun n p ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)] hermiteBasisDeriv1 n p ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)] hermiteBasisDeriv2 n p :=
  TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_Ioo_of_continuousOn (continuous_hermiteBasisFun n p).continuousOn)
    (memLp_Ioo_of_continuousOn (continuous_hermiteBasisDeriv1 n p).continuousOn)
    (memLp_hermiteBasisDeriv2 n p)
    (hasWeakLineDerivOn_of_piecewise_hasDerivAt n
      (continuous_hermiteBasisFun n p).continuousOn
      (memLp_Ioo_of_continuousOn (continuous_hermiteBasisDeriv1 n p).continuousOn)
      (hasDerivAt_hermiteBasisFun_cell n p))
    (hasWeakLineDerivOn_of_piecewise_hasDerivAt n
      (continuous_hermiteBasisDeriv1 n p).continuousOn
      (memLp_hermiteBasisDeriv2 n p)
      (hasDerivAt_hermiteBasisDeriv1_cell n p))

/-- Lift of the `C¹` piecewise cubic Hermite basis function `φ_{k, a}` into `H²(-1, 1)`. -/
noncomputable def hermiteBasisH2 (n : ℕ) (p : Fin n × Fin 2) : H2Ioo :=
  Classical.choose (exists_hermiteBasisH2 n p)

/-- Almost-everywhere pointwise identification of `hermiteBasisH2` and its first two weak
derivatives on `(-1, 1)` with `hermiteBasisFun`, `hermiteBasisDeriv1`, and
`hermiteBasisDeriv2`. -/
theorem hermiteBasisH2_spec (n : ℕ) (p : Fin n × Fin 2) :
    TauCeti.Wkp.value 2 (hermiteBasisH2 n p) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      hermiteBasisFun n p ∧
    (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (hermiteBasisH2 n p)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)] hermiteBasisDeriv1 n p ∧
    (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (hermiteBasisH2 n p) x 1) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)] hermiteBasisDeriv2 n p :=
  Classical.choose_spec (exists_hermiteBasisH2 n p)

theorem hermiteBasisFun_boundary_zero (n : ℕ) (p : Fin n × Fin 2) :
    hermiteBasisFun n p (-1) = 0 ∧ hermiteBasisFun n p 1 = 0 ∧
      hermiteBasisDeriv1 n p (-1) = 0 ∧ hermiteBasisDeriv1 n p 1 = 0 := by
  have hmono := hermiteNode_strictMono n
  have hneg1 : (-1 : ℝ) ≤ hermiteNode n p.1.1 := by
    rw [← hermiteNode_zero n]
    exact hmono.monotone (Nat.zero_le _)
  have hpos1 : hermiteNode n (p.1.1 + 2) ≤ 1 := by
    rw [← hermiteNode_last n]
    exact hmono.monotone (by omega)
  have hlt1 : hermiteNode n p.1.1 < hermiteNode n (p.1.1 + 1) := hmono (by omega)
  have hlt2 : hermiteNode n (p.1.1 + 1) < hermiteNode n (p.1.1 + 2) := hmono (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [hermiteBasisFun]
    rcases lt_or_eq_of_le hneg1 with hlt | heq
    · have hn1 : ¬ (hermiteNode n p.1.1 ≤ (-1 : ℝ) ∧ (-1 : ℝ) < hermiteNode n (p.1.1 + 1)) :=
        fun h ↦ hlt.not_ge h.1
      have hn2 : ¬ (hermiteNode n (p.1.1 + 1) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ hermiteNode n (p.1.1 + 2)) :=
        fun h ↦ (hlt.trans hlt1).not_ge h.1
      simp [hn1, hn2]
    · have hn2 : ¬ (hermiteNode n (p.1.1 + 1) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ hermiteNode n (p.1.1 + 2)) :=
        fun h ↦ (heq ▸ hlt1).not_ge h.1
      simp [← heq, hn2, hermiteRefH01_def, hermiteRefH11_def]
  · dsimp only [hermiteBasisFun]
    rcases lt_or_eq_of_le hpos1 with hlt | heq
    · have hn1 : ¬ (hermiteNode n p.1.1 ≤ (1 : ℝ) ∧ (1 : ℝ) < hermiteNode n (p.1.1 + 1)) :=
        fun h ↦ (hlt2.trans hlt).not_gt h.2
      have hn2 : ¬ (hermiteNode n (p.1.1 + 1) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ hermiteNode n (p.1.1 + 2)) :=
        fun h ↦ hlt.not_ge h.2
      simp [hn1, hn2]
    · rw [← heq]
      have hn1 : ¬ (hermiteNode n p.1.1 ≤ hermiteNode n (p.1.1 + 2) ∧
          hermiteNode n (p.1.1 + 2) < hermiteNode n (p.1.1 + 1)) :=
        fun h ↦ hlt2.not_gt h.2
      have h2 : p.1.1 + 2 = (p.1.1 + 1) + 1 := rfl
      have hstep : (hermiteNode n (p.1.1 + 2) - hermiteNode n (p.1.1 + 1)) /
          hermiteMeshStep n = 1 := by
        rw [h2, hermiteNode_succ, add_sub_cancel_left]
        exact div_self (hermiteMeshStep_pos n).ne'
      simp [hn1, hlt2.le, hstep, hermiteRefH00_def, hermiteRefH10_def]
  · dsimp only [hermiteBasisDeriv1]
    rcases lt_or_eq_of_le hneg1 with hlt | heq
    · have hn1 : ¬ (hermiteNode n p.1.1 ≤ (-1 : ℝ) ∧ (-1 : ℝ) < hermiteNode n (p.1.1 + 1)) :=
        fun h ↦ hlt.not_ge h.1
      have hn2 : ¬ (hermiteNode n (p.1.1 + 1) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ hermiteNode n (p.1.1 + 2)) :=
        fun h ↦ (hlt.trans hlt1).not_ge h.1
      simp [hn1, hn2]
    · have hn2 : ¬ (hermiteNode n (p.1.1 + 1) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ hermiteNode n (p.1.1 + 2)) :=
        fun h ↦ (heq ▸ hlt1).not_ge h.1
      simp [← heq, hn2]
  · dsimp only [hermiteBasisDeriv1]
    rcases lt_or_eq_of_le hpos1 with hlt | heq
    · have hn1 : ¬ (hermiteNode n p.1.1 ≤ (1 : ℝ) ∧ (1 : ℝ) < hermiteNode n (p.1.1 + 1)) :=
        fun h ↦ (hlt2.trans hlt).not_gt h.2
      have hn2 : ¬ (hermiteNode n (p.1.1 + 1) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ hermiteNode n (p.1.1 + 2)) :=
        fun h ↦ hlt.not_ge h.2
      simp [hn1, hn2]
    · have hn1 : ¬ (hermiteNode n p.1.1 ≤ (1 : ℝ) ∧ (1 : ℝ) < hermiteNode n (p.1.1 + 1)) :=
        fun h ↦ (heq ▸ hlt2).not_gt h.2
      have h2 : p.1.1 + 2 = (p.1.1 + 1) + 1 := rfl
      have hstep : ((1 : ℝ) - hermiteNode n (p.1.1 + 1)) / hermiteMeshStep n = 1 := by
        conv_lhs => rw [← heq]
        rw [h2, hermiteNode_succ,
          add_sub_cancel_left (hermiteNode n (p.1.1 + 1)) (hermiteMeshStep n)]
        exact div_self (hermiteMeshStep_pos n).ne'
      simp [hn1, heq, hstep]

theorem hermiteBasisH2_mem_H20Ioo (n : ℕ) (p : Fin n × Fin 2) :
    hermiteBasisH2 n p ∈ H20Ioo := by
  rw [mem_H20Ioo_iff]
  obtain ⟨hval, hgrad1, _⟩ := hermiteBasisH2_spec n p
  obtain ⟨hf_neg1, hf_pos1, hd_neg1, hd_pos1⟩ := hermiteBasisFun_boundary_zero n p
  have hrep1 :
      TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
          (TauCeti.Wkp.firstOrder 1 (hermiteBasisH2 n p)) =
        ⟨(Set.Icc (-1 : ℝ) 1).domRestrict (hermiteBasisFun n p),
          (continuous_hermiteBasisFun n p).continuousOn.domRestrict⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff neg_one_lt_one_real,
      TauCeti.Wkp.value_firstOrder 1]
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    simp only [ContinuousMap.coe_mk, Set.domRestrict_apply]
    rw [hx, Set.projIcc_of_mem neg_one_lt_one_real.le (Set.Ioo_subset_Icc_self hxIoo)]
  have hrep2 :
      TauCeti.W1p.intervalRepresentativeL (p := 2) neg_one_lt_one_real
          (TauCeti.Wkp.derivW1pL (-1) 1 2 (hermiteBasisH2 n p)) =
        ⟨(Set.Icc (-1 : ℝ) 1).domRestrict (hermiteBasisDeriv1 n p),
          (continuous_hermiteBasisDeriv1 n p).continuousOn.domRestrict⟩ := by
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

/-- Conforming `H²₀(-1, 1)` cubic Hermite FEM basis element `φ_{k, a} ∈ H²₀(-1, 1)`. -/
noncomputable def hermiteBasisH20 (n : ℕ) (p : Fin n × Fin 2) : H20Ioo :=
  ⟨hermiteBasisH2 n p, hermiteBasisH2_mem_H20Ioo n p⟩

/-! ### 3. Exact Gram Matrix Identification (`eq:M`) and Linear Independence -/

private lemma integral_Icc_eq_sum_hermiteCells (n : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (-1 : ℝ)..1, g x) =
      ∑ m : Fin (n + 1), ∫ x in (hermiteNode n m.1)..(hermiteNode n (m.1 + 1)), g x := by
  have hprefix : ∀ k : ℕ, (∫ x in (-1 : ℝ)..(hermiteNode n k), g x) =
      ∑ m : Fin k, ∫ x in (hermiteNode n m.1)..(hermiteNode n (m.1 + 1)), g x := by
    intro k
    induction k with
    | zero =>
      simp [hermiteNode_zero]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have h := hprefix (n + 1)
  rwa [hermiteNode_last] at h

private lemma cell_integral_hermiteBasis (n : ℕ) (p q : Fin n × Fin 2) (m : Fin (n + 1)) :
    (∫ x in (hermiteNode n m.1)..(hermiteNode n (m.1 + 1)),
      hermiteBasisFun n p x * hermiteBasisFun n q x) =
      hermiteMeshStep n *
        ∫ t in (0 : ℝ)..1,
          (if m.1 = p.1.1 then (if p.2 = 0 then hermiteRefH01 t else hermiteRefH11 t)
           else if m.1 = p.1.1 + 1 then (if p.2 = 0 then hermiteRefH00 t else hermiteRefH10 t)
           else 0) *
          (if m.1 = q.1.1 then (if q.2 = 0 then hermiteRefH01 t else hermiteRefH11 t)
           else if m.1 = q.1.1 + 1 then (if q.2 = 0 then hermiteRefH00 t else hermiteRefH10 t)
           else 0) := by
  let a := hermiteNode n m.1
  let h := hermiteMeshStep n
  have hh_pos : 0 < h := hermiteMeshStep_pos n
  have hh_ne : h ≠ 0 := hh_pos.ne'
  have hmono := hermiteNode_strictMono n
  have hab : a ≤ hermiteNode n (m.1 + 1) := (hmono (Nat.lt_succ_self m.1)).le
  let fR : ℝ → ℝ := fun t ↦
    (if m.1 = p.1.1 then (if p.2 = 0 then hermiteRefH01 t else hermiteRefH11 t)
     else if m.1 = p.1.1 + 1 then (if p.2 = 0 then hermiteRefH00 t else hermiteRefH10 t)
     else 0) *
    (if m.1 = q.1.1 then (if q.2 = 0 then hermiteRefH01 t else hermiteRefH11 t)
     else if m.1 = q.1.1 + 1 then (if q.2 = 0 then hermiteRefH00 t else hermiteRefH10 t)
     else 0)
  have hae : ∀ x ∈ Set.uIoc a (hermiteNode n (m.1 + 1)),
      x ≠ a → x ≠ hermiteNode n (m.1 + 1) →
      hermiteBasisFun n p x * hermiteBasisFun n q x = fR ((x - a) / h) := by
    intro x hx hxa hxb
    rw [Set.uIoc_of_le hab] at hx
    have hxIoo : x ∈ Set.Ioo (hermiteNode n m.1) (hermiteNode n (m.1 + 1)) :=
      ⟨lt_of_le_of_ne hx.1.le (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
    rw [hermiteBasisFun_eq_cell n p m hxIoo, hermiteBasisFun_eq_cell n q m hxIoo]
  have hcongr : (∫ x in a..(hermiteNode n (m.1 + 1)),
      hermiteBasisFun n p x * hermiteBasisFun n q x) =
      ∫ x in a..(hermiteNode n (m.1 + 1)), fR ((x - a) / h) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne_a : ∀ᵐ x ∂volume, x ≠ a := by rw [ae_iff]; simp
    have hne_b : ∀ᵐ x ∂volume, x ≠ hermiteNode n (m.1 + 1) := by rw [ae_iff]; simp
    filter_upwards [hne_a, hne_b] with x hxa hxb hx
    exact hae x hx hxa hxb
  rw [hcongr]
  have h1 := intervalIntegral.integral_comp_mul_add
    (fun y ↦ fR ((y - a) / h)) hh_ne a (a := 0) (b := 1)
  have hfun : (fun x ↦ fR ((h * x + a - a) / h)) = fR := by
    ext x; congr 1; rw [add_sub_cancel_right]; exact mul_div_cancel_left₀ x hh_ne
  rw [hfun] at h1
  have hb : h * 1 + a = hermiteNode n (m.1 + 1) := by
    dsimp [a, h]; rw [hermiteNode_succ]; ring
  have ha0 : h * 0 + a = a := by ring
  rw [ha0, hb, smul_eq_mul] at h1
  exact (inv_mul_eq_iff_eq_mul₀ hh_ne).mp h1.symm

private lemma cell_integral_hermiteBasis_eq (n : ℕ) (i j : Fin n) (a b : Fin 2)
    (m : Fin (n + 1)) :
    (∫ x in (hermiteNode n m.1)..(hermiteNode n (m.1 + 1)),
      hermiteBasisFun n (i, a) x * hermiteBasisFun n (j, b) x) =
      hermiteMeshStep n *
        (if m.1 = i.1 ∧ m.1 = j.1 then
          ∫ t in (0 : ℝ)..1,
            (if a = 0 then hermiteRefH01 t else hermiteRefH11 t) *
            (if b = 0 then hermiteRefH01 t else hermiteRefH11 t)
         else if m.1 = i.1 ∧ m.1 = j.1 + 1 then
          ∫ t in (0 : ℝ)..1,
            (if a = 0 then hermiteRefH01 t else hermiteRefH11 t) *
            (if b = 0 then hermiteRefH00 t else hermiteRefH10 t)
         else if m.1 = i.1 + 1 ∧ m.1 = j.1 then
          ∫ t in (0 : ℝ)..1,
            (if a = 0 then hermiteRefH00 t else hermiteRefH10 t) *
            (if b = 0 then hermiteRefH01 t else hermiteRefH11 t)
         else if m.1 = i.1 + 1 ∧ m.1 = j.1 + 1 then
          ∫ t in (0 : ℝ)..1,
            (if a = 0 then hermiteRefH00 t else hermiteRefH10 t) *
            (if b = 0 then hermiteRefH00 t else hermiteRefH10 t)
         else 0) := by
  rw [cell_integral_hermiteBasis]
  congr 1
  by_cases hmi0 : m.1 = i.1
  · rw [hmi0]
    by_cases hmj0 : m.1 = j.1
    · have hij : i.1 = j.1 := hmi0.symm.trans hmj0
      rw [hij]; simp only [↓reduceIte, true_and]
    · by_cases hmj1 : m.1 = j.1 + 1
      · have hij : i.1 = j.1 + 1 := hmi0.symm.trans hmj1
        have hne : j.1 + 1 ≠ j.1 := by omega
        rw [hij]; simp only [hne, ↓reduceIte, true_and]
      · have hij0 : i.1 ≠ j.1 := fun h ↦ hmj0 (hmi0.trans h)
        have hij1 : i.1 ≠ j.1 + 1 := fun h ↦ hmj1 (hmi0.trans h)
        simp only [hij0, hij1, ↓reduceIte, and_false, mul_zero,
          intervalIntegral.integral_zero]
  · by_cases hmi1 : m.1 = i.1 + 1
    · rw [hmi1]
      by_cases hmj0 : m.1 = j.1
      · have hij : i.1 + 1 = j.1 := hmi1.symm.trans hmj0
        have hne : j.1 ≠ i.1 := by omega
        have hne2 : j.1 ≠ j.1 + 1 := by omega
        rw [hij]; simp only [hne, hne2, ↓reduceIte, and_true, false_and]
      · by_cases hmj1 : m.1 = j.1 + 1
        · have hij : i.1 + 1 = j.1 + 1 := hmi1.symm.trans hmj1
          have hne1 : j.1 + 1 ≠ i.1 := by omega
          have hne2 : j.1 + 1 ≠ j.1 := by omega
          rw [hij]; simp only [hne1, hne2, ↓reduceIte, and_true, true_and, false_and]
        · have hij0 : i.1 + 1 ≠ j.1 := fun h ↦ hmj0 (hmi1.trans h)
          have hij1 : i.1 + 1 ≠ j.1 + 1 := fun h ↦ hmj1 (hmi1.trans h)
          simp only [hij0, hij1, ↓reduceIte, and_false, mul_zero,
            intervalIntegral.integral_zero]
    · simp only [hmi0, hmi1, ↓reduceIte, false_and, zero_mul, intervalIntegral.integral_zero]

/-- **Exact `L²(-1, 1)` Gram matrix of the cubic Hermite FEM basis (`eq:definition-mass-matrix`–
`eq:M`, `main_plain.tex` lines 1609–1620)**:
`⟪h2ValueL (hermiteBasisH2 n p), h2ValueL (hermiteBasisH2 n q)⟫ = hermiteMassMatrix n p q`. -/
theorem inner_h2ValueL_hermiteBasisH2 (n : ℕ) (p q : Fin n × Fin 2) :
    ⟪h2ValueL (hermiteBasisH2 n p), h2ValueL (hermiteBasisH2 n q)⟫ =
      hermiteMassMatrix n p q := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  have hp_ae := (hermiteBasisH2_spec n p).1
  have hq_ae := (hermiteBasisH2_spec n q).1
  have hint_eq : (∫ x in Set.Ioo (-1 : ℝ) 1,
      (h2ValueL (hermiteBasisH2 n q) : ℝ → ℝ) x * (h2ValueL (hermiteBasisH2 n p) : ℝ → ℝ) x) =
      ∫ x in (-1 : ℝ)..1, hermiteBasisFun n p x * hermiteBasisFun n q x := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one_real.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hp0 := (ae_restrict_iff' measurableSet_Ioo).mp hp_ae
    have hq0 := (ae_restrict_iff' measurableSet_Ioo).mp hq_ae
    exact (hp0.and hq0).mono fun x ⟨hpx, hqx⟩ hxIoo ↦ by
      rw [h2ValueL_apply, h2ValueL_apply, hpx hxIoo, hqx hxIoo, mul_comm]
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  rw [hint_eq, integral_Icc_eq_sum_hermiteCells n
    (g := fun x ↦ hermiteBasisFun n (i, a) x * hermiteBasisFun n (j, b) x)
    ((continuous_hermiteBasisFun n (i, a)).mul (continuous_hermiteBasisFun n (j, b))),
    Finset.sum_congr rfl fun m _ ↦ cell_integral_hermiteBasis_eq n i j a b m,
    ← Finset.mul_sum, hermiteMassMatrix_apply]
  congr 1
  obtain ⟨h00_01, h10_11, h01_cross, h00_01_b, h00_11_b, h10_01_b, h10_11_b⟩ :=
    hermiteRef_integrals
  have h01_00_b : (∫ t in (0 : ℝ)..1, hermiteRefH01 t * hermiteRefH00 t) = 9 / 70 := by
    simpa only [mul_comm] using h00_01_b
  have h11_00_b : (∫ t in (0 : ℝ)..1, hermiteRefH11 t * hermiteRefH00 t) = 13 / 420 := by
    simpa only [mul_comm] using h00_11_b
  have h01_10_b : (∫ t in (0 : ℝ)..1, hermiteRefH01 t * hermiteRefH10 t) = -(13 / 420) := by
    simpa only [mul_comm] using h10_01_b
  have h11_10_b : (∫ t in (0 : ℝ)..1, hermiteRefH11 t * hermiteRefH10 t) = -(1 / 140) := by
    simpa only [mul_comm] using h10_11_b
  have h10_00_0 : (∫ t in (0 : ℝ)..1, hermiteRefH10 t * hermiteRefH00 t +
      hermiteRefH11 t * hermiteRefH01 t) = 0 := by
    simpa only [mul_comm] using h01_cross
  by_cases hij : i = j
  · subst hij
    let m0 : Fin (n + 1) := ⟨i.1, by omega⟩
    let m1 : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
    have hm01 : m0 ≠ m1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp [m0, m1] at this; omega
    have hrest : ∀ m ∈ Finset.univ, m ∉ ({m0, m1} : Finset (Fin (n + 1))) →
        (if m.1 = i.1 ∧ m.1 = i.1 then
          ∫ t in (0 : ℝ)..1,
            (if a = 0 then hermiteRefH01 t else hermiteRefH11 t) *
            (if b = 0 then hermiteRefH01 t else hermiteRefH11 t)
         else if m.1 = i.1 ∧ m.1 = i.1 + 1 then
          ∫ t in (0 : ℝ)..1,
            (if a = 0 then hermiteRefH01 t else hermiteRefH11 t) *
            (if b = 0 then hermiteRefH00 t else hermiteRefH10 t)
         else if m.1 = i.1 + 1 ∧ m.1 = i.1 then
          ∫ t in (0 : ℝ)..1,
            (if a = 0 then hermiteRefH00 t else hermiteRefH10 t) *
            (if b = 0 then hermiteRefH01 t else hermiteRefH11 t)
         else if m.1 = i.1 + 1 ∧ m.1 = i.1 + 1 then
          ∫ t in (0 : ℝ)..1,
            (if a = 0 then hermiteRefH00 t else hermiteRefH10 t) *
            (if b = 0 then hermiteRefH00 t else hermiteRefH10 t)
         else 0) = 0 := by
      intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      push Not at hm
      have hm0 : m.1 ≠ i.1 := fun h ↦ hm.1 (Fin.ext h)
      have hm1 : m.1 ≠ i.1 + 1 := fun h ↦ hm.2 (Fin.ext h)
      simp [hm0, hm1]
    rw [← Finset.sum_subset (Finset.subset_univ ({m0, m1} : Finset (Fin (n + 1)))) hrest,
      Finset.sum_pair hm01]
    simp only [m0, m1, ↓reduceIte, hermiteMassMatrixUnit_apply, hermiteBlockA_apply,
      show ¬ (i.1 + 1 = i.1) by omega, false_and, and_false]
    fin_cases a <;> fin_cases b <;>
      simp only [and_self, ↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        one_ne_zero, zero_ne_one, and_true, and_false]
    · rw [← intervalIntegral.integral_add
        (Continuous.intervalIntegrable
          (u := fun t ↦ hermiteRefH01 t * hermiteRefH01 t)
          (by simp only [hermiteRefH01_def]; fun_prop) 0 1)
        (Continuous.intervalIntegrable
          (u := fun t ↦ hermiteRefH00 t * hermiteRefH00 t)
          (by simp only [hermiteRefH00_def]; fun_prop) 0 1)]
      simpa only [sq, add_comm] using h00_01
    · rw [← intervalIntegral.integral_add
        (Continuous.intervalIntegrable
          (u := fun t ↦ hermiteRefH01 t * hermiteRefH11 t)
          (by simp only [hermiteRefH01_def, hermiteRefH11_def]; fun_prop) 0 1)
        (Continuous.intervalIntegrable
          (u := fun t ↦ hermiteRefH00 t * hermiteRefH10 t)
          (by simp only [hermiteRefH00_def, hermiteRefH10_def]; fun_prop) 0 1)]
      simpa only [add_comm] using h01_cross
    · rw [← intervalIntegral.integral_add
        (Continuous.intervalIntegrable
          (u := fun t ↦ hermiteRefH11 t * hermiteRefH01 t)
          (by simp only [hermiteRefH11_def, hermiteRefH01_def]; fun_prop) 0 1)
        (Continuous.intervalIntegrable
          (u := fun t ↦ hermiteRefH10 t * hermiteRefH00 t)
          (by simp only [hermiteRefH10_def, hermiteRefH00_def]; fun_prop) 0 1)]
      simpa only [add_comm] using h10_00_0
    · rw [← intervalIntegral.integral_add
        (Continuous.intervalIntegrable
          (u := fun t ↦ hermiteRefH11 t * hermiteRefH11 t)
          (by simp only [hermiteRefH11_def]; fun_prop) 0 1)
        (Continuous.intervalIntegrable
          (u := fun t ↦ hermiteRefH10 t * hermiteRefH10 t)
          (by simp only [hermiteRefH10_def]; fun_prop) 0 1)]
      simpa only [sq, add_comm] using h10_11
  · by_cases h_adj1 : j.1 = i.1 + 1
    · let m1 : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
      rw [Fintype.sum_eq_single m1 fun m hm ↦ ?_]
      · have hne1 : ¬ (i.1 + 1 = i.1) := by omega
        have hne2 : ¬ (i.1 + 1 = i.1 + 1 + 1) := by omega
        simp only [m1, h_adj1, hne1, hne2, ↓reduceIte, hermiteMassMatrixUnit_apply, hij,
          hermiteBlockB_apply, false_and, and_self]
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, ↓reduceIte,
            one_ne_zero, zero_ne_one, and_self, and_true, and_false]
        · exact h00_01_b
        · exact h00_11_b
        · exact h10_01_b
        · exact h10_11_b
      · have hm' : m.1 ≠ i.1 + 1 := fun h ↦ hm (Fin.ext h)
        simp [hm', show m.1 ≠ j.1 by omega, show ¬ (m.1 = i.1 ∧ m.1 = j.1 + 1) by omega]
    · by_cases h_adj2 : i.1 = j.1 + 1
      · let m1 : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
        rw [Fintype.sum_eq_single m1 fun m hm ↦ ?_]
        · have hne1 : ¬ (j.1 + 1 = j.1) := by omega
          have hnot : ¬ (j.1 = j.1 + 1 + 1) := by omega
          simp only [m1, h_adj2, hne1, hnot, ↓reduceIte, hermiteMassMatrixUnit_apply, hij,
            hermiteBlockB_apply, and_false]
          fin_cases a <;> fin_cases b <;>
            simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, ↓reduceIte,
              one_ne_zero, zero_ne_one, and_self, and_true, and_false]
          · exact h01_00_b
          · exact h01_10_b
          · exact h11_00_b
          · exact h11_10_b
        · have hm' : m.1 ≠ j.1 + 1 := fun h ↦ hm (Fin.ext h)
          simp [hm', show m.1 ≠ i.1 by omega, show ¬ (m.1 = i.1 + 1 ∧ m.1 = j.1) by omega]
      · simp only [hermiteMassMatrixUnit_apply, hij, h_adj1, h_adj2, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have h1 : ¬ (m.1 = i.1 ∧ m.1 = j.1) := fun h ↦ hij (Fin.ext (h.1.symm.trans h.2))
        have h2 : ¬ (m.1 = i.1 ∧ m.1 = j.1 + 1) := by omega
        have h3 : ¬ (m.1 = i.1 + 1 ∧ m.1 = j.1) := by omega
        have h4 : ¬ (m.1 = i.1 + 1 ∧ m.1 = j.1 + 1) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]

/-- The `L²(-1, 1)` Gram matrix of `h2ValueL ∘ hermiteBasisH2 n` equals `hermiteMassMatrix n`. -/
theorem gramMass_h2ValueL_hermiteBasisH2 (n : ℕ) :
    Matrix.gramMass LinearMap.id (fun p ↦ h2ValueL (hermiteBasisH2 n p)) =
      hermiteMassMatrix n := by
  ext p q
  rw [Matrix.gramMass_apply, real_inner_comm]
  exact inner_h2ValueL_hermiteBasisH2 n p q

/-- Linear independence of `{h2ValueL (hermiteBasisH2 n p) : p ∈ Fin n × Fin 2}` in `L²(-1, 1)`. -/
theorem linearIndependent_h2ValueL_hermiteBasisH2 (n : ℕ) :
    LinearIndependent ℝ (fun p ↦ h2ValueL (hermiteBasisH2 n p)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hpos : (hermiteMassMatrix n).PosDef := posDef_hermiteMassMatrix n
  have hquad : (c ⬝ᵥ (hermiteMassMatrix n *ᵥ c)) = 0 := by
    have hinner : ⟪∑ p, c p • h2ValueL (hermiteBasisH2 n p),
        ∑ q, c q • h2ValueL (hermiteBasisH2 n q)⟫ = 0 := by
      rw [hc, inner_zero_left]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real] at hinner
    have hinner' : (∑ p, ∑ q, c p * (hermiteMassMatrix n p q * c q)) = 0 := by
      refine Eq.trans ?_ hinner
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [inner_h2ValueL_hermiteBasisH2, (isSymm_hermiteMassMatrix n).apply q p]
      ring
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hinner'
  by_contra hne
  have hne' : c ≠ 0 := fun h0 ↦ hne fun p ↦ congrFun h0 p
  have hpos_quad := hpos.dotProduct_mulVec_pos hne'
  rw [star_trivial] at hpos_quad
  exact hpos_quad.ne' hquad

/-- Linear independence of the conforming cubic Hermite FEM basis `{hermiteBasisH20 n p}` in
`H²₀(-1, 1)`. -/
theorem linearIndependent_hermiteBasisH20 (n : ℕ) :
    LinearIndependent ℝ (hermiteBasisH20 n) := by
  refine (linearIndependent_h2ValueL_hermiteBasisH2 n).of_comp
    (h2ValueL.toLinearMap.comp H20Ioo.subtype)

end CubicHermiteBasis

end Papers.arxiv_2105_07963
