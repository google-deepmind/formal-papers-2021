module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Giuliani, "A two-dimensional
   stabilized discontinuous Galerkin method on curvilinear embedded boundary grids",
   arXiv:2102.01857 (v2), https://arxiv.org/abs/2102.01857. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01857.SrdCore

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $p$-Exactness, Conservation, Monotonicity Dichotomy, and Algorithm S3.1 for State Redistribution

Main theoretical properties and implementation loop of two-dimensional cut-cell discontinuous
Galerkin (DG) state redistribution (`arXiv:2102.01857v2`, `main.tex` §5 and
`supplementary_materials.pdf` §§S2–S3): $p$-exactness (Claim 1), discrete and continuous
conservation through `(S1)`–`(S8)` with forward-Euler DG and SSP-RK coupling (Claim 2), the
$p = 0$ versus $p = 1$ monotonicity dichotomy, and the $W_{i,j}$-free loop of Algorithm S3.1.

## Main declarations

* **§5 Claim 1 & Supp. §S2 ($p$-exactness)**: `srdCoarsenCoeff_eq_of_const_modal`,
  `srdNghdPoly_eq_of_mem_span`, `srdRefineCoeff_eq_of_const_modal`,
  `modalExpansion_srdRefineCoeff_eq_of_eq_on_overlapSet`,
  `modalExpansion_srdRefineCoeff_eq_of_mem_span`, `srdStepCoeff_eq_of_global_mem_span`,
  `srd_p_exact`, `srd_p_exact_of_mem_span`, `srd_p_exact_mvPolynomial`,
  `srd_p_exact_mvPolynomial_of_global`, `srd_p_exact_polynomial`,
  `srd_p_exact_polynomial_of_global`, `srd_p_exact_discrete`,
  `normalizedL2Inner_modalExpansion_basis`, `weightedNghdInner_modalExpansion_basis`,
  `srd_p_exact_measure`, `srd_p_exact_sys`.
* **§5 Claim 2 & Supp. §S2 (Conservation `(S1)`–`(S8)` and DG/SSP-RK coupling)**:
  `totalMass`, `nghdMassContrib`, `totalMass_modalExpansion_eq`,
  `totalMass_modalExpansion_srdRefineCoeff_eq_overlap`,
  `totalMass_modalExpansion_srdRefineCoeff_eq_sum_nghdMassContrib`,
  `nghdMassContrib_eq_weightedNghdVol_mul_nghdInner`, `nghdMassContrib_srdNghdPoly_eq_mul_coeff`,
  `nghdMassContrib_srdNghdPoly_eq_sum`, `totalMass_srdStepCoeff_eq_sum_sum`,
  `totalMass_srdStepCoeff`, `sum_vol_mul_srdStepCoeff`, `srd_conservation`,
  `srd_conservation_discrete`, `srd_conservation_measure`, `srd_conservation_sys`,
  `dgForwardEulerStep`, `sum_vol_mul_dgForwardEulerStep`, `dgSemidiscrete_massMatrix_diag`,
  `dgVolumeFlux_zero_of_const_mode`, `dgSurfaceFlux_sum_zero_of_antisymm`,
  `sum_vol_mul_srdStepCoeff_dgForwardEulerStep`, `totalMass_srdStepCoeff_dgForwardEulerStep`,
  `sum_vol_mul_convexComb_srdStepCoeff`, `sum_vol_mul_iterate_srdStepCoeff`,
  `sum_vol_mul_seq_of_srd_dgForwardEuler`.
* **Supp. §S2 (Monotonicity dichotomy)**: `srdCoarsenCoeff_p0_eq`, `srdStepCoeff_p0_eq`,
  `srdStepCoeff_p0_const`, `srdStepCoeff_p0_mono`, `srdStepCoeff_p0_mem_Icc`,
  `srd_p0_forwardEuler_smallCell_formula`, `srd_p0_forwardEuler_not_monotone`,
  `srd_p1_pure_not_monotone`.
* **Supp. §S3 (Algorithm S3.1)**: `srdScatterIncrement`, `srdRefineAlgorithmS31`,
  `srdStepAlgorithmS31`, `srdRefineLoopS31`, `srdRefineAlgorithmS31_eq_srdRefineCoeff`,
  `srdStepAlgorithmS31_eq_srdStepCoeff`, `srdRefineLoopS31_eq_srdRefineAlgorithmS31`,
  `srdRefineLoopS31_eq_srdRefineCoeff`.

## Source correspondence

* `main.tex`: `\label{eq:dg}`, `\label{eq:dg2d}`
  (lines 175–193, 705); `\label{sec:srd1d}`, `\label{eq:unstable1d_fv}`, `\label{eq:qm1_fv}`,
  `\label{eq:final3}` (lines 234–302); `\label{sec:srd2d}`, `\label{eq:step3}`, Claims 1–2
  (lines 696–734).
* `supplementary_materials.pdf`: §S2 Claim 1 ($p$-exactness),
  Claim 2 equations `(S1)`–`(S8)` (conservation), §S2 non-monotonicity remark, and §S3
  Algorithm S3.1 ($W_{i,j}$-free nested scatter-accumulate loop).

## Formalization notes

None (all identities in §5 and §§S2–S3 hold verbatim with the repaired discrete weighted inner
product from `SrdCore`).
-/

public section

namespace Papers.arxiv_2102_01857

open MeasureTheory NumericalAnalysis.DiscontinuousGalerkin

private lemma exists_modal_of_mem_span {κ X : Type*} [Fintype κ] {ψ : κ → X → ℝ} {f : X → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range ψ)) : ∃ a : κ → ℝ, f = modalExpansion ψ a := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
  exact ⟨a, by
    ext x; rw [← ha, Finset.sum_apply]
    simp [modalExpansion_apply, Pi.smul_apply, smul_eq_mul, mul_comm]⟩

/-! ### 1. $p$-Exactness (§5 Claim 1 & Supp. §S2) -/

section PExactnessAbstract
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section CoarsenRefine
variable (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ)

/-- Coarsening `f = modalExpansion (φHat i) a` onto an orthonormal neighborhood basis recovers
`a k`. -/
theorem srdCoarsenCoeff_eq_of_const_modal (M : ι → Finset ι) (vol : ι → ℝ)
    {φHat : ι → κ → X → ℝ} (hOrthoHat : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat)
    {f : X → ℝ} {i : ι} {a : κ → ℝ} (hf : f = modalExpansion (φHat i) a) (k : κ) :
    srdCoarsenCoeff (fun r ↦ cellInt r) M vol φHat (fun _ ↦ f) i k = a k := by
  rw [srdCoarsenCoeff_const_cell, hf]
  exact nghdInner_modalExpansion_basis cellInt M vol hOrthoHat a i k
/-- Coarsening reproduces every `f ∈ Submodule.span ℝ (Set.range (φHat i))` identically on `i`. -/
theorem srdNghdPoly_eq_of_mem_span (M : ι → Finset ι) (vol : ι → ℝ) {φHat : ι → κ → X → ℝ}
    (hOrthoHat : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat)
    {f : X → ℝ} {i : ι} (hf : f ∈ Submodule.span ℝ (Set.range (φHat i))) :
    srdNghdPoly (fun r ↦ cellInt r) M vol φHat (fun _ ↦ f) i = f := by
  obtain ⟨a, hfun⟩ := exists_modal_of_mem_span hf; ext x
  rw [srdNghdPoly_apply, modalExpansion_apply]
  have hsum : ∑ k, φHat i k x • srdCoarsenCoeff (fun r ↦ cellInt r) M vol φHat (fun _ ↦ f) i k =
      ∑ k, φHat i k x • a k := Finset.sum_congr rfl fun k _ ↦ by
    rw [srdCoarsenCoeff_eq_of_const_modal cellInt M vol hOrthoHat hfun k]
  rw [hsum, hfun, modalExpansion_apply]
/-- Refining a constant neighborhood expansion `f = modalExpansion (φ i) a` recovers `a k`. -/
theorem srdRefineCoeff_eq_of_const_modal {M : ι → Finset ι} (hM : IsMergingCover M) (vol : ι → ℝ)
    {φ : ι → κ → X → ℝ} (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
    {f : X → ℝ} {i : ι} {a : κ → ℝ} (hf : f = modalExpansion (φ i) a) (k : κ) :
    srdRefineCoeff (fun r ↦ cellInt r) M vol φ (fun _ ↦ f) i k = a k := by
  rw [srdRefineCoeff_const_nghd (fun r ↦ cellInt r) hM vol φ (fun _ _ ↦ rfl), hf]
  exact cellInner_modalExpansion_basis cellInt vol hOrtho a i k
/-- Local refining preservation for `f ∈ Submodule.span ℝ (Set.range (φ i))` on `overlapSet M i`. -/
theorem modalExpansion_srdRefineCoeff_eq_of_eq_on_overlapSet {M : ι → Finset ι}
    (hM : IsMergingCover M) (vol : ι → ℝ) {φ : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
    {qPoly : ι → X → ℝ} {f : X → ℝ} {i : ι} (hq : ∀ j ∈ overlapSet M i, qPoly j = f)
    (hf : f ∈ Submodule.span ℝ (Set.range (φ i))) :
    modalExpansion (φ i) (srdRefineCoeff (fun r ↦ cellInt r) M vol φ qPoly i) = f := by
  obtain ⟨a, hfun⟩ := exists_modal_of_mem_span hf; ext x
  rw [modalExpansion_apply, hfun, modalExpansion_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [srdRefineCoeff_const_nghd (fun r ↦ cellInt r) hM vol φ hq k, hfun,
      cellInner_modalExpansion_basis cellInt vol hOrtho a i k]
/-- Global refining preservation for `f ∈ Submodule.span ℝ (Set.range (φ i))`. -/
theorem modalExpansion_srdRefineCoeff_eq_of_mem_span {M : ι → Finset ι} (hM : IsMergingCover M)
    (vol : ι → ℝ) {φ : ι → κ → X → ℝ} (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
    {f : X → ℝ} {i : ι} (hf : f ∈ Submodule.span ℝ (Set.range (φ i))) :
    modalExpansion (φ i) (srdRefineCoeff (fun r ↦ cellInt r) M vol φ (fun _ ↦ f) i) = f :=
  modalExpansion_srdRefineCoeff_eq_of_eq_on_overlapSet cellInt hM vol hOrtho (fun _ _ ↦ rfl) hf

section CombinedStep
variable {M : ι → Finset ι} (hM : IsMergingCover M) (vol : ι → ℝ) {φ φHat : ι → κ → X → ℝ}
  (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
  (hOrthoHat : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat)
include hM hOrtho hOrthoHat

/-- Exact modal fixed point for a global `f` in every neighborhood basis span. -/
theorem srdStepCoeff_eq_of_global_mem_span {cHat : ι → κ → ℝ} {f : X → ℝ}
    (hGlobal : ∀ r, modalExpansion (φ r) (cHat r) = f)
    (hfHat : ∀ j, f ∈ Submodule.span ℝ (Set.range (φHat j))) (i : ι) (k : κ) :
    srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i k = cHat i k := by
  have hEval : (fun r ↦ modalExpansion (φ r) (cHat r)) = fun _ ↦ f := funext hGlobal
  have hNghd : ∀ j ∈ overlapSet M i,
      srdNghdPoly (fun r ↦ cellInt r) M vol φHat
        (fun r ↦ modalExpansion (φ r) (cHat r)) j = f := fun j _ ↦ by
    rw [hEval]; exact srdNghdPoly_eq_of_mem_span cellInt M vol hOrthoHat (hfHat j)
  rw [srdStepCoeff_apply, srdRefineCoeff_const_nghd (fun r ↦ cellInt r) hM vol φ hNghd k,
    ← hGlobal i]
  exact cellInner_modalExpansion_basis cellInt vol hOrtho (cHat i) i k
/-- **Claim 1 ($p$-exactness of SRD)**: preserves cell evaluations and modal coefficients. -/
theorem srd_p_exact {cHat : ι → κ → ℝ} {f : X → ℝ}
    (hGlobal : ∀ r, modalExpansion (φ r) (cHat r) = f)
    (hfHat : ∀ j, f ∈ Submodule.span ℝ (Set.range (φHat j))) :
    (∀ i, modalExpansion (φ i) (srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i) = f) ∧
      (∀ i k, srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i k = cHat i k) := by
  have hCoeff := srdStepCoeff_eq_of_global_mem_span cellInt hM vol hOrtho hOrthoHat hGlobal hfHat
  refine ⟨fun i ↦ ?_, hCoeff⟩
  rw [show srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat = cHat from
    funext fun r ↦ funext fun k ↦ hCoeff r k, hGlobal i]
/-- **$p$-exactness from base and neighborhood span membership**. -/
theorem srd_p_exact_of_mem_span {f : X → ℝ} (hfCell : ∀ i, f ∈ Submodule.span ℝ (Set.range (φ i)))
    (hfHat : ∀ j, f ∈ Submodule.span ℝ (Set.range (φHat j))) :
    let cHat : ι → κ → ℝ := fun i k ↦ cellInner (fun r ↦ cellInt r) vol i f (φ i k)
    (∀ r, modalExpansion (φ r) (cHat r) = f) ∧
      (∀ i, modalExpansion (φ i) (srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i) = f) ∧
      (∀ i k, srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i k = cHat i k) := by
  intro cHat
  have hGlobal : ∀ r, modalExpansion (φ r) (cHat r) = f := fun r ↦ by
    obtain ⟨a, hfun⟩ := exists_modal_of_mem_span (hfCell r); ext x
    rw [modalExpansion_apply, hfun, modalExpansion_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      have hc : cHat r k = a k := by
        change cellInner (fun r ↦ cellInt r) vol r f (φ r k) = a k
        rw [hfun]; exact cellInner_modalExpansion_basis cellInt vol hOrtho a r k
      rw [hc]
  exact ⟨hGlobal, srd_p_exact cellInt hM vol hOrtho hOrthoHat hGlobal hfHat⟩
/-- Vector-valued system $p$-exactness for `srdStepSysCoeff` across all `m` components. -/
theorem srd_p_exact_sys {m : ℕ} {cHat : ι → κ → Fin m → ℝ} {f : X → Fin m → ℝ}
    (hGlobal : ∀ r, modalExpansion (φ r) (cHat r) = f)
    (hfHat : ∀ comp j, (fun x ↦ f x comp) ∈ Submodule.span ℝ (Set.range (φHat j))) :
    (∀ i, modalExpansion (φ i)
        (srdStepSysCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i) = f) ∧
      (∀ i k comp,
        srdStepSysCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i k comp = cHat i k comp) := by
  have hComp := fun comp ↦ srd_p_exact cellInt hM vol hOrtho hOrthoHat
    (fun r ↦ by ext x; simpa [modalExpansion_pi_apply] using congrFun (congrFun (hGlobal r) x) comp)
    (hfHat comp)
  refine ⟨fun i ↦ ?_, fun i k comp ↦ by rw [srdStepSysCoeff_apply]; exact (hComp comp).2 i k⟩
  ext x comp
  rw [modalExpansion_pi_apply,
    show (fun l ↦ srdStepSysCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i l comp) =
      srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat (fun r l ↦ cHat r l comp) i from
      funext fun l ↦ srdStepSysCoeff_apply _ _ _ _ _ _ i l comp]
  exact congrFun ((hComp comp).1 i) x
end CombinedStep
end CoarsenRefine

section PolynomialSpaces
variable {M : ι → Finset ι} (hM : IsMergingCover M) (vol : ι → ℝ)
include hM
/-- Bivariate $S^p(\Omega)$ instantiation of Claim 1 on `MvPolynomial.restrictTotalDegree`. -/
theorem srd_p_exact_mvPolynomial (cellInt : ι → ((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] ℝ)
    {φ φHat : ι → κ → (Fin 2 → ℝ) → ℝ} (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
    (hOrthoHat : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat) (p : ℕ)
    (hSpanCell : ∀ i, ∀ q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ p,
      (fun x ↦ MvPolynomial.eval x q) ∈ Submodule.span ℝ (Set.range (φ i)))
    (hSpanNghd : ∀ j, ∀ q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ p,
      (fun x ↦ MvPolynomial.eval x q) ∈ Submodule.span ℝ (Set.range (φHat j)))
    {q : MvPolynomial (Fin 2) ℝ} (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ p) :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ MvPolynomial.eval x q
    let cHat : ι → κ → ℝ := fun i k ↦ cellInner (fun r ↦ cellInt r) vol i f (φ i k)
    (∀ r, modalExpansion (φ r) (cHat r) = f) ∧
      (∀ i, modalExpansion (φ i) (srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i) = f) ∧
      (∀ i k, srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i k = cHat i k) :=
  srd_p_exact_of_mem_span cellInt hM vol hOrtho hOrthoHat (fun i ↦ hSpanCell i q hq)
    (fun j ↦ hSpanNghd j q hq)
/-- Bivariate $S^p(\Omega)$ instantiation of Claim 1 for any provisional state matching `q`. -/
theorem srd_p_exact_mvPolynomial_of_global (cellInt : ι → ((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] ℝ)
    {φ φHat : ι → κ → (Fin 2 → ℝ) → ℝ} (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
    (hOrthoHat : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat) (p : ℕ)
    (hSpanNghd : ∀ j, ∀ q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ p,
      (fun x ↦ MvPolynomial.eval x q) ∈ Submodule.span ℝ (Set.range (φHat j)))
    {cHat : ι → κ → ℝ} {q : MvPolynomial (Fin 2) ℝ}
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ p)
    (hGlobal : ∀ r, modalExpansion (φ r) (cHat r) = fun x ↦ MvPolynomial.eval x q) :
    (∀ i, modalExpansion (φ i) (srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i) =
        fun x ↦ MvPolynomial.eval x q) ∧
      (∀ i k, srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i k = cHat i k) :=
  srd_p_exact cellInt hM vol hOrtho hOrthoHat hGlobal (fun j ↦ hSpanNghd j q hq)
/-- Univariate $S^p$ instantiation of Claim 1 on `Polynomial.degreeLE ℝ p`. -/
theorem srd_p_exact_polynomial (cellInt : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ) {φ φHat : ι → κ → ℝ → ℝ}
    (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
    (hOrthoHat : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat) (p : ℕ)
    (hSpanCell : ∀ i, ∀ q ∈ Polynomial.degreeLE ℝ p,
      (fun x ↦ Polynomial.eval x q) ∈ Submodule.span ℝ (Set.range (φ i)))
    (hSpanNghd : ∀ j, ∀ q ∈ Polynomial.degreeLE ℝ p,
      (fun x ↦ Polynomial.eval x q) ∈ Submodule.span ℝ (Set.range (φHat j)))
    {q : Polynomial ℝ} (hq : q ∈ Polynomial.degreeLE ℝ p) :
    let f : ℝ → ℝ := fun x ↦ Polynomial.eval x q
    let cHat : ι → κ → ℝ := fun i k ↦ cellInner (fun r ↦ cellInt r) vol i f (φ i k)
    (∀ r, modalExpansion (φ r) (cHat r) = f) ∧
      (∀ i, modalExpansion (φ i) (srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i) = f) ∧
      (∀ i k, srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i k = cHat i k) :=
  srd_p_exact_of_mem_span cellInt hM vol hOrtho hOrthoHat (fun i ↦ hSpanCell i q hq)
    (fun j ↦ hSpanNghd j q hq)
/-- Univariate $S^p$ instantiation of Claim 1 for any provisional state matching `q`. -/
theorem srd_p_exact_polynomial_of_global (cellInt : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ) {φ φHat : ι → κ → ℝ → ℝ}
    (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
    (hOrthoHat : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat) (p : ℕ)
    (hSpanNghd : ∀ j, ∀ q ∈ Polynomial.degreeLE ℝ p,
      (fun x ↦ Polynomial.eval x q) ∈ Submodule.span ℝ (Set.range (φHat j)))
    {cHat : ι → κ → ℝ} {q : Polynomial ℝ} (hq : q ∈ Polynomial.degreeLE ℝ p)
    (hGlobal : ∀ r, modalExpansion (φ r) (cHat r) = fun x ↦ Polynomial.eval x q) :
    (∀ i, modalExpansion (φ i) (srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i) =
        fun x ↦ Polynomial.eval x q) ∧
      (∀ i k, srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i k = cHat i k) :=
  srd_p_exact cellInt hM vol hOrtho hOrthoHat hGlobal (fun j ↦ hSpanNghd j q hq)
/-- Discrete quadrature instantiation of Claim 1 ($p$-exactness) via `discreteCellInt w pts`. -/
theorem srd_p_exact_discrete {Q : ι → Type*} [∀ r, Fintype (Q r)]
    (w : (r : ι) → Q r → ℝ) (pts : (r : ι) → Q r → X) {φ φHat : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalCellBasis (fun r ↦ discreteCellInt w pts r) vol φ)
    (hOrthoHat : IsOrthonormalNghdBasis (fun r ↦ discreteCellInt w pts r) M vol φHat)
    {cHat : ι → κ → ℝ} {f : X → ℝ} (hGlobal : ∀ r, modalExpansion (φ r) (cHat r) = f)
    (hfHat : ∀ j, f ∈ Submodule.span ℝ (Set.range (φHat j))) :
    (∀ i, modalExpansion (φ i)
        (srdStepCoeff (fun r ↦ discreteCellInt w pts r) M vol φ φHat cHat i) = f) ∧
      (∀ i k, srdStepCoeff (fun r ↦ discreteCellInt w pts r) M vol φ φHat cHat i k = cHat i k) :=
  srd_p_exact (discreteCellInt w pts) hM vol hOrtho hOrthoHat hGlobal hfHat
end PolynomialSpaces
end PExactnessAbstract

section PExactnessMeasure
variable {ι κ X : Type*} [MeasurableSpace X] [Fintype κ] [DecidableEq κ]

/-- Coordinate extraction in `normalizedL2Inner` under `IntegrableOn` of pairwise basis products.
-/
theorem normalizedL2Inner_modalExpansion_basis (μ : Measure X) (K : ι → Set X)
    {φ : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalCellBasis (fun r h ↦ ∫ x in K r, h x ∂μ) (fun r ↦ μ.real (K r)) φ)
    (c : κ → ℝ) (i : ι) (k : κ)
    (hInt : ∀ l, IntegrableOn (fun x ↦ φ i l x * φ i k x) (K i) μ) :
    normalizedL2Inner μ (K i) (modalExpansion (φ i) c) (φ i k) = c k := by
  have hsum : (fun x ↦ modalExpansion (φ i) c x * φ i k x) =
      fun x ↦ ∑ l, c l * (φ i l x * φ i k x) := by
    ext x; simp [modalExpansion_apply, Finset.sum_mul, mul_assoc, mul_left_comm]
  rw [normalizedL2Inner_apply, hsum,
    integral_finsetSum Finset.univ fun l _ ↦ (hInt l).const_mul (c l), Finset.mul_sum]
  have hterm : ∀ l : κ, (μ.real (K i))⁻¹ * (∫ x in K i, c l * (φ i l x * φ i k x) ∂μ) =
      c l * if l = k then 1 else 0 := fun l ↦ by
    have hi := hOrtho.inner_eq i l k; rw [cellInner_apply] at hi
    rw [integral_const_mul, mul_left_comm, hi]
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l]; simp

section MeasureGrid
variable [Fintype ι] [DecidableEq ι]
/-- Coordinate extraction in `weightedNghdInner` under `IntegrableOn` on `K r` (`r ∈ M i`). -/
theorem weightedNghdInner_modalExpansion_basis (μ : Measure X) (K : ι → Set X) (M : ι → Finset ι)
    {φHat : ι → κ → X → ℝ}
    (hOrthoHat : IsOrthonormalNghdBasis (fun r h ↦ ∫ x in K r, h x ∂μ) M
      (fun r ↦ μ.real (K r)) φHat) (a : κ → ℝ) (i : ι) (k : κ)
    (hInt : ∀ r ∈ M i, ∀ l, IntegrableOn (fun x ↦ φHat i l x * φHat i k x) (K r) μ) :
    weightedNghdInner μ K M i (modalExpansion (φHat i) a) (φHat i k) = a k := by
  rw [weightedNghdInner_apply]
  have hcell : ∀ r ∈ M i, (overlapCount M r : ℝ)⁻¹ *
      (∫ x in K r, modalExpansion (φHat i) a x * φHat i k x ∂μ) =
      ∑ l, a l * ((overlapCount M r : ℝ)⁻¹ * ∫ x in K r, φHat i l x * φHat i k x ∂μ) := by
    intro r hr
    have hsum : (fun x ↦ modalExpansion (φHat i) a x * φHat i k x) =
        fun x ↦ ∑ l, a l * (φHat i l x * φHat i k x) := by
      ext x; simp [modalExpansion_apply, Finset.sum_mul, mul_assoc, mul_left_comm]
    rw [hsum, integral_finsetSum Finset.univ fun l _ ↦ (hInt r hr l).const_mul (a l),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul]; ring
  rw [Finset.sum_congr rfl hcell, Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ l : κ, (weightedNghdVol M (fun r ↦ μ.real (K r)) i)⁻¹ *
      ∑ r ∈ M i, a l * ((overlapCount M r : ℝ)⁻¹ * ∫ x in K r, φHat i l x * φHat i k x ∂μ) =
      a l * if l = k then 1 else 0 := fun l ↦ by
    have hi := hOrthoHat.inner_eq i l k; rw [nghdInner_apply] at hi
    rw [← Finset.mul_sum, mul_left_comm, hi]
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l]; simp
/-- Continuous Bochner-integral instantiation of Claim 1 ($p$-exactness). -/
theorem srd_p_exact_measure (μ : Measure X) (K : ι → Set X) {M : ι → Finset ι}
    (hM : IsMergingCover M) {φ φHat : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalCellBasis (fun r h ↦ ∫ x in K r, h x ∂μ) (fun r ↦ μ.real (K r)) φ)
    (hOrthoHat : IsOrthonormalNghdBasis (fun r h ↦ ∫ x in K r, h x ∂μ) M
      (fun r ↦ μ.real (K r)) φHat)
    (hInt : ∀ i k l, IntegrableOn (fun x ↦ φ i l x * φ i k x) (K i) μ)
    (hIntHat : ∀ i, ∀ r ∈ M i, ∀ k l, IntegrableOn (fun x ↦ φHat i l x * φHat i k x) (K r) μ)
    {cHat : ι → κ → ℝ} {f : X → ℝ} (hGlobal : ∀ r, modalExpansion (φ r) (cHat r) = f)
    (hfHat : ∀ j, f ∈ Submodule.span ℝ (Set.range (φHat j))) :
    (∀ i, modalExpansion (φ i) (srdStepCoeff (fun r h ↦ ∫ x in K r, h x ∂μ) M
        (fun r ↦ μ.real (K r)) φ φHat cHat i) = f) ∧
      (∀ i k, srdStepCoeff (fun r h ↦ ∫ x in K r, h x ∂μ) M
        (fun r ↦ μ.real (K r)) φ φHat cHat i k = cHat i k) := by
  have hEval : (fun r ↦ modalExpansion (φ r) (cHat r)) = fun _ ↦ f := funext hGlobal
  have hNghd : ∀ j, srdNghdPoly (fun r h ↦ ∫ x in K r, h x ∂μ) M
      (fun r ↦ μ.real (K r)) φHat (fun r ↦ modalExpansion (φ r) (cHat r)) j = f := fun j ↦ by
    obtain ⟨a, hfun⟩ := exists_modal_of_mem_span (hfHat j); ext x
    rw [srdNghdPoly_apply, modalExpansion_apply, hfun, modalExpansion_apply]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (φHat j k x * ·) ?_
    rw [hEval, srdCoarsenCoeff_const_cell, hfun,
      show nghdInner (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) j
        (modalExpansion (φHat j) a) (φHat j k) =
        weightedNghdInner μ K M j (modalExpansion (φHat j) a) (φHat j k) by
        rw [nghdInner_apply, weightedNghdInner_apply]]
    exact weightedNghdInner_modalExpansion_basis μ K M hOrthoHat a j k
      (fun r hr l ↦ hIntHat j r hr k l)
  have hCoeff : ∀ i k, srdStepCoeff (fun r h ↦ ∫ x in K r, h x ∂μ) M
      (fun r ↦ μ.real (K r)) φ φHat cHat i k = cHat i k := fun i k ↦ by
    rw [srdStepCoeff_apply, srdRefineCoeff_const_nghd _ hM _ φ (fun j _ ↦ hNghd j) k, ← hGlobal i,
      cellInner_setIntegral_eq_normalizedL2Inner]
    exact normalizedL2Inner_modalExpansion_basis μ K hOrtho (cHat i) i k (hInt i k)
  exact ⟨fun i ↦ by rw [show srdStepCoeff (fun r h ↦ ∫ x in K r, h x ∂μ) M
    (fun r ↦ μ.real (K r)) φ φHat cHat = cHat from funext fun r ↦ funext fun k ↦ hCoeff r k,
    hGlobal i], hCoeff⟩
end MeasureGrid
end PExactnessMeasure

/-! ### 2. Conservation (§5 Claim 2 & Supp. §S2 Equations `(S1)`–`(S8)`) -/

section ConservationDefs
variable {ι X : Type*} [Fintype ι]
/-- Total discrete or continuous mass $\mathcal{M} = \sum_i \mathcal{I}_i(u_i)$ over all cells. -/
def totalMass (cellInt : ι → (X → ℝ) → ℝ) (u : ι → X → ℝ) : ℝ := ∑ i, cellInt i (u i)
theorem totalMass_def (cellInt : ι → (X → ℝ) → ℝ) :
    totalMass cellInt = fun u ↦ ∑ i, cellInt i (u i) := by rfl
@[simp, grind =] theorem totalMass_apply (cellInt : ι → (X → ℝ) → ℝ) (u : ι → X → ℝ) :
    totalMass cellInt u = ∑ i, cellInt i (u i) := by rfl
/-- Mass contribution $\hat{\mathcal{M}}_i = \sum_{r \in M_i} N_r^{-1} \mathcal{I}_r(\hat{Q}_i)$
from merging neighborhood `i`. -/
noncomputable def nghdMassContrib [DecidableEq ι] (cellInt : ι → (X → ℝ) → ℝ)
    (M : ι → Finset ι) (qPoly : ι → X → ℝ) (i : ι) : ℝ :=
  ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (qPoly i)
theorem nghdMassContrib_def [DecidableEq ι] (cellInt : ι → (X → ℝ) → ℝ) (M : ι → Finset ι)
    (qPoly : ι → X → ℝ) : nghdMassContrib cellInt M qPoly =
      fun i ↦ ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (qPoly i) := by rfl
@[simp, grind =] theorem nghdMassContrib_apply [DecidableEq ι] (cellInt : ι → (X → ℝ) → ℝ)
    (M : ι → Finset ι) (qPoly : ι → X → ℝ) (i : ι) :
    nghdMassContrib cellInt M qPoly i =
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (qPoly i) := by rfl
end ConservationDefs

section ConservationAbstract
variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Equation `(S1)`**: with `φ i k₀ = 1` and orthonormal `φ`, total mass equals
`∑ i, vol i * c i k₀`. -/
theorem totalMass_modalExpansion_eq (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (vol : ι → ℝ)
    {φ : ι → κ → X → ℝ} (k₀ : κ) (hvol : ∀ i, vol i ≠ 0) (hφ₀ : ∀ i, φ i k₀ = 1)
    (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ) (c : ι → κ → ℝ) :
    totalMass (fun r ↦ cellInt r) (fun r ↦ modalExpansion (φ r) (c r)) =
      ∑ i, vol i * c i k₀ := by
  rw [totalMass_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord := cellInner_modalExpansion_basis cellInt vol hOrtho (c i) i k₀
  rw [cellInner_apply, hφ₀ i, show (fun x ↦ modalExpansion (φ i) (c i) x * (1 : X → ℝ) x) =
      modalExpansion (φ i) (c i) by ext x; simp] at hcoord
  rw [← hcoord, ← mul_assoc, mul_inv_cancel₀ (hvol i), one_mul]

section WithDecidable
variable [DecidableEq ι]

section RefineMass
variable (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (M : ι → Finset ι) (vol : ι → ℝ) {φ : ι → κ → X → ℝ}
  (k₀ : κ) (hvol : ∀ i, vol i ≠ 0) (hφ₀ : ∀ i, φ i k₀ = 1)
  (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
include k₀ hvol hφ₀ hOrtho
/-- **Equation `(S2)`**: refined total mass as cellwise sum of overlap-averaged integrals. -/
theorem totalMass_modalExpansion_srdRefineCoeff_eq_overlap (qPoly : ι → X → ℝ) :
    totalMass (fun r ↦ cellInt r)
        (fun i ↦ modalExpansion (φ i) (srdRefineCoeff (fun r ↦ cellInt r) M vol φ qPoly i)) =
      ∑ i, (overlapCount M i : ℝ)⁻¹ * ∑ j ∈ overlapSet M i, cellInt i (qPoly j) := by
  rw [totalMass_modalExpansion_eq cellInt vol k₀ hvol hφ₀ hOrtho]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [srdRefineCoeff_apply, ← mul_assoc, mul_inv_cancel₀ (hvol i), one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [hφ₀ i, show (fun x ↦ qPoly j x * (1 : X → ℝ) x) = qPoly j by ext x; simp]
/-- **Equation `(S3)`**: refined total mass equals `∑ i, nghdMassContrib ... qPoly i`. -/
theorem totalMass_modalExpansion_srdRefineCoeff_eq_sum_nghdMassContrib (qPoly : ι → X → ℝ) :
    totalMass (fun r ↦ cellInt r)
        (fun i ↦ modalExpansion (φ i) (srdRefineCoeff (fun r ↦ cellInt r) M vol φ qPoly i)) =
      ∑ i, nghdMassContrib (fun r ↦ cellInt r) M qPoly i := by
  rw [totalMass_modalExpansion_srdRefineCoeff_eq_overlap cellInt M vol k₀ hvol hφ₀ hOrtho qPoly]
  calc ∑ i, (overlapCount M i : ℝ)⁻¹ * ∑ j ∈ overlapSet M i, cellInt i (qPoly j)
      = ∑ i, ∑ j ∈ overlapSet M i, (overlapCount M i : ℝ)⁻¹ * cellInt i (qPoly j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j, ∑ i ∈ M j, (overlapCount M i : ℝ)⁻¹ * cellInt i (qPoly j) :=
        sum_sum_overlapSet M fun i j ↦ (overlapCount M i : ℝ)⁻¹ * cellInt i (qPoly j)
    _ = ∑ i, nghdMassContrib (fun r ↦ cellInt r) M qPoly i := by rfl
end RefineMass

/-- **Equation `(S4)`**: `nghdMassContrib ... qPoly i = weightedNghdVol M vol i * nghdInner ... 1`.
-/
theorem nghdMassContrib_eq_weightedNghdVol_mul_nghdInner (cellInt : ι → (X → ℝ) → ℝ)
    {M : ι → Finset ι} (hM : IsMergingCover M) {vol : ι → ℝ} (hvol : ∀ r, 0 < vol r)
    (qPoly : ι → X → ℝ) (i : ι) :
    nghdMassContrib cellInt M qPoly i =
      weightedNghdVol M vol i * nghdInner cellInt M vol i (qPoly i) 1 := by
  rw [nghdInner_apply, ← mul_assoc, mul_inv_cancel₀ (weightedNghdVol_ne_zero hM hvol i), one_mul,
    nghdMassContrib_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [show (fun x ↦ qPoly i x * (1 : X → ℝ) x) = qPoly i by ext x; simp]

section NghdMass
variable (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) {M : ι → Finset ι} (hM : IsMergingCover M)
  {vol : ι → ℝ} (hvol : ∀ r, 0 < vol r) {φHat : ι → κ → X → ℝ} (k₀ : κ)
  (hφHat₀ : ∀ i, φHat i k₀ = 1) (hOrthoHat : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat)
include hM hvol k₀ hφHat₀ hOrthoHat
/-- **Equation `(S5)`**: `nghdMassContrib ... (srdNghdPoly ... uHat) i = weightedNghdVol * q₀`. -/
theorem nghdMassContrib_srdNghdPoly_eq_mul_coeff (uHat : ι → X → ℝ) (i : ι) :
    nghdMassContrib (fun r ↦ cellInt r) M (srdNghdPoly (fun r ↦ cellInt r) M vol φHat uHat) i =
      weightedNghdVol M vol i * srdCoarsenCoeff (fun r ↦ cellInt r) M vol φHat uHat i k₀ := by
  rw [nghdMassContrib_eq_weightedNghdVol_mul_nghdInner (fun r ↦ cellInt r) hM hvol _ i,
    srdNghdPoly_eq_modalExpansion, ← hφHat₀ i,
    nghdInner_modalExpansion_basis cellInt M vol hOrthoHat]
/-- **Equation `(S6)`**: `nghdMassContrib ... (srdNghdPoly ... uHat) i` in terms of `uHat r`. -/
theorem nghdMassContrib_srdNghdPoly_eq_sum (uHat : ι → X → ℝ) (i : ι) :
    nghdMassContrib (fun r ↦ cellInt r) M (srdNghdPoly (fun r ↦ cellInt r) M vol φHat uHat) i =
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (uHat r) := by
  rw [nghdMassContrib_srdNghdPoly_eq_mul_coeff cellInt hM hvol k₀ hφHat₀ hOrthoHat uHat i,
    srdCoarsenCoeff_apply, ← mul_assoc, mul_inv_cancel₀ (weightedNghdVol_ne_zero hM hvol i),
    one_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [hφHat₀ i, show (fun x ↦ uHat r x * (1 : X → ℝ) x) = uHat r by ext x; simp]
end NghdMass

section FullConservation
variable (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) {M : ι → Finset ι} (hM : IsMergingCover M)
  {vol : ι → ℝ} (hvol : ∀ r, 0 < vol r) {φ φHat : ι → κ → X → ℝ} (k₀ : κ)
  (hφ₀ : ∀ i, φ i k₀ = 1) (hφHat₀ : ∀ i, φHat i k₀ = 1)
  (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
  (hOrthoHat : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat)
include hM hvol k₀ hφ₀ hφHat₀ hOrtho hOrthoHat
/-- **Equation `(S7)`**: post-SRD total mass as the overlap-weighted double sum of cell masses. -/
theorem totalMass_srdStepCoeff_eq_sum_sum (cHat : ι → κ → ℝ) :
    totalMass (fun r ↦ cellInt r)
        (fun i ↦ modalExpansion (φ i) (srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i)) =
      ∑ i, ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ *
        cellInt r (modalExpansion (φ r) (cHat r)) := by
  rw [srdStepCoeff_def, totalMass_modalExpansion_srdRefineCoeff_eq_sum_nghdMassContrib cellInt M
    vol k₀ (fun r ↦ (hvol r).ne') hφ₀ hOrtho]
  exact Finset.sum_congr rfl fun i _ ↦
    nghdMassContrib_srdNghdPoly_eq_sum cellInt hM hvol k₀ hφHat₀ hOrthoHat
      (fun r ↦ modalExpansion (φ r) (cHat r)) i
/-- **Equation `(S8)` (total mass form)**: SRD preserves `totalMass` exactly. -/
theorem totalMass_srdStepCoeff (cHat : ι → κ → ℝ) :
    totalMass (fun r ↦ cellInt r)
        (fun i ↦ modalExpansion (φ i) (srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i)) =
      totalMass (fun r ↦ cellInt r) (fun r ↦ modalExpansion (φ r) (cHat r)) := by
  rw [totalMass_srdStepCoeff_eq_sum_sum cellInt hM hvol k₀ hφ₀ hφHat₀ hOrtho hOrthoHat cHat,
    sum_sum_inv_overlapCount_mul hM (fun r ↦ cellInt r (modalExpansion (φ r) (cHat r))),
    totalMass_apply]
/-- **Equation `(S8)` (modal-average form)**: SRD preserves `∑ i, vol i * c i k₀`. -/
theorem sum_vol_mul_srdStepCoeff (cHat : ι → κ → ℝ) :
    ∑ i, vol i * srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i k₀ =
      ∑ i, vol i * cHat i k₀ := by
  have hne : ∀ r, vol r ≠ 0 := fun r ↦ (hvol r).ne'
  rw [← totalMass_modalExpansion_eq cellInt vol k₀ hne hφ₀ hOrtho,
    ← totalMass_modalExpansion_eq cellInt vol k₀ hne hφ₀ hOrtho]
  exact totalMass_srdStepCoeff cellInt hM hvol k₀ hφ₀ hφHat₀ hOrtho hOrthoHat cHat
/-- **Claim 2 (Conservation of SRD)**: SRD preserves both `totalMass` and `∑ i, vol i * c i k₀`. -/
theorem srd_conservation (cHat : ι → κ → ℝ) :
    totalMass (fun r ↦ cellInt r)
        (fun i ↦ modalExpansion (φ i) (srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i)) =
        totalMass (fun r ↦ cellInt r) (fun r ↦ modalExpansion (φ r) (cHat r)) ∧
      ∑ i, vol i * srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i k₀ =
        ∑ i, vol i * cHat i k₀ :=
  ⟨totalMass_srdStepCoeff cellInt hM hvol k₀ hφ₀ hφHat₀ hOrtho hOrthoHat cHat,
    sum_vol_mul_srdStepCoeff cellInt hM hvol k₀ hφ₀ hφHat₀ hOrtho hOrthoHat cHat⟩
/-- Vector-valued system conservation for `srdStepSysCoeff` across every component `comp`. -/
theorem srd_conservation_sys {m : ℕ} (cHat : ι → κ → Fin m → ℝ) (comp : Fin m) :
    totalMass (fun r ↦ cellInt r)
        (fun i x ↦ modalExpansion (φ i)
          (srdStepSysCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i) x comp) =
        totalMass (fun r ↦ cellInt r) (fun i x ↦ modalExpansion (φ i) (cHat i) x comp) ∧
      ∑ i, vol i * srdStepSysCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i k₀ comp =
        ∑ i, vol i * cHat i k₀ comp := by
  have h := srd_conservation cellInt hM hvol k₀ hφ₀ hφHat₀ hOrtho hOrthoHat
    (fun r l ↦ cHat r l comp)
  refine ⟨?_, by simpa only [srdStepSysCoeff_apply] using h.2⟩
  convert h.1 using 2 <;> ext i x <;> simp [modalExpansion_pi_apply, srdStepSysCoeff_apply]
end FullConservation

/-- Discrete quadrature instantiation of Claim 2 (conservation) using `discreteCellInt w pts`. -/
theorem srd_conservation_discrete {Q : ι → Type*} [∀ r, Fintype (Q r)]
    {M : ι → Finset ι} (hM : IsMergingCover M) {vol : ι → ℝ} (hvol : ∀ r, 0 < vol r)
    (w : (r : ι) → Q r → ℝ) (pts : (r : ι) → Q r → X) {φ φHat : ι → κ → X → ℝ} (k₀ : κ)
    (hφ₀ : ∀ i, φ i k₀ = 1) (hφHat₀ : ∀ i, φHat i k₀ = 1)
    (hOrtho : IsOrthonormalCellBasis (fun r ↦ discreteCellInt w pts r) vol φ)
    (hOrthoHat : IsOrthonormalNghdBasis (fun r ↦ discreteCellInt w pts r) M vol φHat)
    (cHat : ι → κ → ℝ) :
    totalMass (fun r ↦ discreteCellInt w pts r) (fun i ↦ modalExpansion (φ i)
        (srdStepCoeff (fun r ↦ discreteCellInt w pts r) M vol φ φHat cHat i)) =
        totalMass (fun r ↦ discreteCellInt w pts r) (fun r ↦ modalExpansion (φ r) (cHat r)) ∧
      ∑ i, vol i * srdStepCoeff (fun r ↦ discreteCellInt w pts r) M vol φ φHat cHat i k₀ =
        ∑ i, vol i * cHat i k₀ :=
  srd_conservation (discreteCellInt w pts) hM hvol k₀ hφ₀ hφHat₀ hOrtho hOrthoHat cHat
end WithDecidable
end ConservationAbstract

section ConservationMeasure
variable {ι κ X : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Continuous Lebesgue/Bochner-integral instantiation of Claim 2 (conservation). -/
theorem srd_conservation_measure (μ : Measure X) (K : ι → Set X) {M : ι → Finset ι}
    (hM : IsMergingCover M) (hK_pos : ∀ r, 0 < μ (K r)) (hK_fin : ∀ r, μ (K r) ≠ ⊤)
    {φ φHat : ι → κ → X → ℝ} (k₀ : κ) (hφ₀ : ∀ i, φ i k₀ = 1) (hφHat₀ : ∀ i, φHat i k₀ = 1)
    (hOrtho : IsOrthonormalCellBasis (fun r h ↦ ∫ x in K r, h x ∂μ) (fun r ↦ μ.real (K r)) φ)
    (hOrthoHat : IsOrthonormalNghdBasis (fun r h ↦ ∫ x in K r, h x ∂μ) M
      (fun r ↦ μ.real (K r)) φHat) (hφ_int : ∀ i l, IntegrableOn (φ i l) (K i) μ)
    (hφHat_int : ∀ i, ∀ r ∈ M i, ∀ l, IntegrableOn (φHat i l) (K r) μ) (cHat : ι → κ → ℝ) :
    let cellInt : ι → (X → ℝ) → ℝ := fun r h ↦ ∫ x in K r, h x ∂μ
    let vol : ι → ℝ := fun r ↦ μ.real (K r)
    totalMass cellInt (fun i ↦ modalExpansion (φ i) (srdStepCoeff cellInt M vol φ φHat cHat i)) =
        totalMass cellInt (fun r ↦ modalExpansion (φ r) (cHat r)) ∧
      ∑ i, vol i * srdStepCoeff cellInt M vol φ φHat cHat i k₀ = ∑ i, vol i * cHat i k₀ := by
  intro cellInt vol
  have hvol_pos : ∀ r, 0 < vol r := fun r ↦ by
    rw [show vol r = μ.real (K r) from rfl, Measure.real_def]
    exact ENNReal.toReal_pos (hK_pos r).ne' (hK_fin r)
  have hS1 : ∀ c : ι → κ → ℝ,
      totalMass cellInt (fun r ↦ modalExpansion (φ r) (c r)) = ∑ i, vol i * c i k₀ := fun c ↦ by
    rw [totalMass_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord := normalizedL2Inner_modalExpansion_basis μ K hOrtho (c i) i k₀ fun l ↦ by
      simpa only [hφ₀ i, Pi.one_apply, mul_one] using hφ_int i l
    have hmul : (fun x ↦ modalExpansion (φ i) (c i) x * (1 : X → ℝ) x) =
        modalExpansion (φ i) (c i) := by ext x; simp
    rw [normalizedL2Inner_apply, hφ₀ i, hmul] at hcoord
    rw [← hcoord, ← mul_assoc, mul_inv_cancel₀ (hvol_pos i).ne', one_mul]
  have hStep : totalMass cellInt
        (fun i ↦ modalExpansion (φ i) (srdStepCoeff cellInt M vol φ φHat cHat i)) =
      totalMass cellInt (fun r ↦ modalExpansion (φ r) (cHat r)) := by
    let qPoly : ι → X → ℝ :=
      srdNghdPoly cellInt M vol φHat (fun r ↦ modalExpansion (φ r) (cHat r))
    rw [hS1]
    have hS2 : ∑ i, vol i * srdStepCoeff cellInt M vol φ φHat cHat i k₀ =
        ∑ i, ∑ j ∈ overlapSet M i, (overlapCount M i : ℝ)⁻¹ * cellInt i (qPoly j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [srdStepCoeff_apply, srdRefineCoeff_apply, ← mul_assoc,
        mul_inv_cancel₀ (hvol_pos i).ne', one_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hφ₀ i, show (fun x ↦ qPoly j x * (1 : X → ℝ) x) = qPoly j by ext x; simp]
    rw [hS2, sum_sum_overlapSet M fun i j ↦ (overlapCount M i : ℝ)⁻¹ * cellInt i (qPoly j)]
    have hS6 : ∀ j, ∑ i ∈ M j, (overlapCount M i : ℝ)⁻¹ * cellInt i (qPoly j) =
        ∑ r ∈ M j, (overlapCount M r : ℝ)⁻¹ * cellInt r (modalExpansion (φ r) (cHat r)) :=
      fun j ↦ by
      have hS4 := nghdMassContrib_eq_weightedNghdVol_mul_nghdInner cellInt hM hvol_pos qPoly j
      rw [nghdMassContrib_apply] at hS4
      rw [hS4, ← hφHat₀ j, show nghdInner cellInt M vol j (qPoly j) (φHat j k₀) =
          weightedNghdInner μ K M j
            (modalExpansion (φHat j) (srdCoarsenCoeff cellInt M vol φHat
              (fun r ↦ modalExpansion (φ r) (cHat r)) j))
            (φHat j k₀) by
          dsimp only [qPoly]
          rw [nghdInner_apply, weightedNghdInner_apply, srdNghdPoly_eq_modalExpansion],
        weightedNghdInner_modalExpansion_basis μ K M hOrthoHat _ j k₀ (fun r hr l ↦ by
          simpa only [hφHat₀ j, Pi.one_apply, mul_one] using hφHat_int j r hr l),
        srdCoarsenCoeff_apply, ← mul_assoc,
        mul_inv_cancel₀ (weightedNghdVol_ne_zero hM hvol_pos j), one_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by
        have h1 : (fun x ↦ modalExpansion (φ r) (cHat r) x * (1 : X → ℝ) x) =
            modalExpansion (φ r) (cHat r) := by ext x; simp
        rw [hφHat₀ j, h1]
    rw [Finset.sum_congr rfl fun j _ ↦ hS6 j,
      sum_sum_inv_overlapCount_mul hM fun r ↦ cellInt r (modalExpansion (φ r) (cHat r)),
      totalMass_apply]
  exact ⟨hStep, by rw [← hS1, ← hS1, hStep]⟩
end ConservationMeasure

section ForwardEulerAndSSPRK
variable {ι κ X : Type*}
/-- One forward-Euler modal DG update subtracting `dt / vol i` times the net surface-minus-volume
flux residual. -/
noncomputable def dgForwardEulerStep (vol : ι → ℝ) (dt : ℝ)
    (surfFlux volFlux : ι → κ → ℝ) (c : ι → κ → ℝ) (i : ι) (k : κ) : ℝ :=
  c i k - (dt / vol i) * (surfFlux i k - volFlux i k)
theorem dgForwardEulerStep_def (vol : ι → ℝ) (dt : ℝ) (surfFlux volFlux c : ι → κ → ℝ) :
    dgForwardEulerStep vol dt surfFlux volFlux c =
      fun i k ↦ c i k - (dt / vol i) * (surfFlux i k - volFlux i k) := by rfl
@[simp, grind =] theorem dgForwardEulerStep_apply (vol : ι → ℝ) (dt : ℝ)
    (surfFlux volFlux c : ι → κ → ℝ) (i : ι) (k : κ) :
    dgForwardEulerStep vol dt surfFlux volFlux c i k =
      c i k - (dt / vol i) * (surfFlux i k - volFlux i k) := by rfl
/-- Conservation of a forward-Euler modal DG update when `volFlux i k₀ = 0` and
`∑ i, surfFlux i k₀ = 0`. -/
theorem sum_vol_mul_dgForwardEulerStep [Fintype ι] (vol : ι → ℝ) (dt : ℝ)
    (surfFlux volFlux c : ι → κ → ℝ) (k₀ : κ) (hvol : ∀ i, vol i ≠ 0)
    (hVolFlux : ∀ i, volFlux i k₀ = 0) (hSurfFlux : ∑ i, surfFlux i k₀ = 0) :
    ∑ i, vol i * dgForwardEulerStep vol dt surfFlux volFlux c i k₀ = ∑ i, vol i * c i k₀ := by
  have hterm : ∀ i, vol i * dgForwardEulerStep vol dt surfFlux volFlux c i k₀ =
      vol i * c i k₀ - dt * surfFlux i k₀ := fun i ↦ by
    rw [dgForwardEulerStep_apply, hVolFlux i, sub_zero, mul_sub, ← mul_assoc, mul_div_assoc',
      mul_div_cancel_left₀ dt (hvol i)]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, ← Finset.mul_sum, hSurfFlux,
    mul_zero, sub_zero]
/-- **DG diagonal mass matrix** (`main.tex` lines 175–185, `\eqref{eq:sol}`–`\eqref{eq:l2}`):
in an $L^2(K_i)$-orthonormal cell basis `φ i`, the weak-form time-derivative inner product
against test function `φ i k` diagonalizes to `μ.real (K i) * c' k`. -/
theorem dgSemidiscrete_massMatrix_diag {ι κ X : Type*} [MeasurableSpace X]
    [Fintype κ] [DecidableEq κ] (μ : Measure X) (K : ι → Set X) {φ : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalCellBasis (fun r h ↦ ∫ x in K r, h x ∂μ)
      (fun r ↦ μ.real (K r)) φ)
    (c' : κ → ℝ) (i : ι) (k : κ) (hvol : μ.real (K i) ≠ 0)
    (hInt : ∀ l, IntegrableOn (fun x ↦ φ i l x * φ i k x) (K i) μ) :
    ∫ x in K i, modalExpansion (φ i) c' x * φ i k x ∂μ = μ.real (K i) * c' k := by
  have h := normalizedL2Inner_modalExpansion_basis μ K hOrtho c' i k hInt
  rw [normalizedL2Inner_apply] at h
  rw [← h, ← mul_assoc, mul_inv_cancel₀ hvol, one_mul]
/-- **DG volume flux vanishing for constant mode** (`\eqref{eq:dg}`, `\eqref{eq:dg2d}`):
when `φ₀ = 1` (`main.tex` line 186), the volume flux integral vanishes identically, discharging
`hVolFlux` in `dgForwardEulerStep`. -/
theorem dgVolumeFlux_zero_of_const_mode (μ : Measure (ℝ × ℝ)) (K : Set (ℝ × ℝ))
    (Fx Fy : (ℝ × ℝ) → ℝ) :
    let φ₀ : (ℝ × ℝ) → ℝ := 1
    ∫ p in K, (Fx p * deriv (fun x' ↦ φ₀ (x', p.2)) p.1 +
      Fy p * deriv (fun y' ↦ φ₀ (p.1, y')) p.2) ∂μ = 0 := by
  intro φ₀
  simp only [φ₀, Pi.one_apply, deriv_const, mul_zero, add_zero, integral_zero]
/-- **DG conservative numerical surface flux cancellation** (`\eqref{eq:dg}`, `\eqref{eq:dg2d}`):
for antisymmetric pairwise interface fluxes `F i j = -F j i`, `∑ i, ∑ j, F i j = 0`,
discharging `hSurfFlux` in `sum_vol_mul_dgForwardEulerStep`. -/
theorem dgSurfaceFlux_sum_zero_of_antisymm {ι : Type*} [Fintype ι] (F : ι → ι → ℝ)
    (hAnti : ∀ i j, F i j = -F j i) : ∑ i, ∑ j, F i j = 0 := by
  have h : ∑ i, ∑ j, F i j = -∑ i, ∑ j, F i j :=
    calc ∑ i, ∑ j, F i j
        = ∑ j, ∑ i, F i j := Finset.sum_comm
      _ = ∑ i, ∑ j, -F i j := Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ hAnti j i
      _ = -∑ i, ∑ j, F i j := by simp only [Finset.sum_neg_distrib]
  linarith

section CombinedTimeStepping
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) {M : ι → Finset ι} (hM : IsMergingCover M)
  {vol : ι → ℝ} (hvol : ∀ r, 0 < vol r) {φ φHat : ι → κ → X → ℝ} (k₀ : κ)
  (hφ₀ : ∀ i, φ i k₀ = 1) (hφHat₀ : ∀ i, φHat i k₀ = 1)
  (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
  (hOrthoHat : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat)
include hM hvol k₀ hφ₀ hφHat₀ hOrtho hOrthoHat
/-- Combined forward-Euler DG + SRD conservation in modal-average form. -/
theorem sum_vol_mul_srdStepCoeff_dgForwardEulerStep (dt : ℝ) (surfFlux volFlux c : ι → κ → ℝ)
    (hVolFlux : ∀ i, volFlux i k₀ = 0) (hSurfFlux : ∑ i, surfFlux i k₀ = 0) :
    ∑ i, vol i * srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat
        (dgForwardEulerStep vol dt surfFlux volFlux c) i k₀ = ∑ i, vol i * c i k₀ := by
  rw [sum_vol_mul_srdStepCoeff cellInt hM hvol k₀ hφ₀ hφHat₀ hOrtho hOrthoHat,
    sum_vol_mul_dgForwardEulerStep vol dt surfFlux volFlux c k₀
      (fun r ↦ (hvol r).ne') hVolFlux hSurfFlux]
/-- Combined forward-Euler DG + SRD conservation in integrated `totalMass` form. -/
theorem totalMass_srdStepCoeff_dgForwardEulerStep (dt : ℝ) (surfFlux volFlux c : ι → κ → ℝ)
    (hVolFlux : ∀ i, volFlux i k₀ = 0) (hSurfFlux : ∑ i, surfFlux i k₀ = 0) :
    totalMass (fun r ↦ cellInt r) (fun i ↦ modalExpansion (φ i) (srdStepCoeff (fun r ↦ cellInt r)
        M vol φ φHat (dgForwardEulerStep vol dt surfFlux volFlux c) i)) =
      totalMass (fun r ↦ cellInt r) (fun r ↦ modalExpansion (φ r) (c r)) := by
  have hne : ∀ r, vol r ≠ 0 := fun r ↦ (hvol r).ne'
  rw [totalMass_modalExpansion_eq cellInt vol k₀ hne hφ₀ hOrtho,
    totalMass_modalExpansion_eq cellInt vol k₀ hne hφ₀ hOrtho]
  exact sum_vol_mul_srdStepCoeff_dgForwardEulerStep cellInt hM hvol k₀ hφ₀ hφHat₀ hOrtho hOrthoHat
    dt surfFlux volFlux c hVolFlux hSurfFlux
/-- Conservation under any finite affine/convex combination (SSP-RK stage) of mass-matched states.
-/
theorem sum_vol_mul_convexComb_srdStepCoeff {s : ℕ} (α : Fin s → ℝ) (hα : ∑ j, α j = 1)
    (stages : Fin s → ι → κ → ℝ) (M₀ : ℝ) (hStages : ∀ j, ∑ i, vol i * stages j i k₀ = M₀) :
    let cComb : ι → κ → ℝ := fun i k ↦ ∑ j, α j * stages j i k
    (∑ i, vol i * cComb i k₀ = M₀) ∧
      (∑ i, vol i * srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cComb i k₀ = M₀) := by
  intro cComb
  have hComb : ∑ i, vol i * cComb i k₀ = M₀ := by
    calc ∑ i, vol i * ∑ j, α j * stages j i k₀
        = ∑ i, ∑ j, α j * (vol i * stages j i k₀) := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j, ∑ i, α j * (vol i * stages j i k₀) := Finset.sum_comm
      _ = ∑ j, α j * ∑ i, vol i * stages j i k₀ :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ j, α j) * M₀ := by simp_rw [hStages]; rw [← Finset.sum_mul]
      _ = M₀ := by rw [hα, one_mul]
  exact ⟨hComb, by rw [sum_vol_mul_srdStepCoeff cellInt hM hvol k₀ hφ₀ hφHat₀ hOrtho hOrthoHat,
    hComb]⟩
/-- Arbitrary multi-step iteration of SRD preserves `∑ i, vol i * c i k₀`. -/
theorem sum_vol_mul_iterate_srdStepCoeff (c : ι → κ → ℝ) (n : ℕ) :
    ∑ i, vol i * ((srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat)^[n] c) i k₀ =
      ∑ i, vol i * c i k₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      sum_vol_mul_srdStepCoeff cellInt hM hvol k₀ hφ₀ hφHat₀ hOrtho hOrthoHat, ih]
/-- Multi-step conservation for a time-dependent sequence of forward-Euler DG + SRD steps. -/
theorem sum_vol_mul_seq_of_srd_dgForwardEuler (dt : ℕ → ℝ) (surfFlux volFlux : ℕ → ι → κ → ℝ)
    (cSeq : ℕ → ι → κ → ℝ) (hVolFlux : ∀ n i, volFlux n i k₀ = 0)
    (hSurfFlux : ∀ n, ∑ i, surfFlux n i k₀ = 0)
    (hStep : ∀ n, cSeq (n + 1) = srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat
      (dgForwardEulerStep vol (dt n) (surfFlux n) (volFlux n) (cSeq n))) (n : ℕ) :
    ∑ i, vol i * cSeq n i k₀ = ∑ i, vol i * cSeq 0 i k₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hStep n, sum_vol_mul_srdStepCoeff_dgForwardEulerStep cellInt hM hvol k₀ hφ₀ hφHat₀ hOrtho
      hOrthoHat (dt n) (surfFlux n) (volFlux n) (cSeq n) (hVolFlux n) (hSurfFlux n), ih]
end CombinedTimeStepping
end ForwardEulerAndSSPRK

/-! ### 3. Monotonicity Dichotomy (Supp. §S2) -/

section MonotonicityP0
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ)

/-- Closed-form $p = 0$ coarsening average on `κ = Fin 1`. -/
theorem srdCoarsenCoeff_p0_eq (M : ι → Finset ι) (vol : ι → ℝ) {φ φHat : ι → Fin 1 → X → ℝ}
    (hφ₀ : ∀ i, φ i 0 = 1) (hφHat₀ : ∀ i, φHat i 0 = 1) (hone : ∀ r, cellInt r 1 = vol r)
    (cHat : ι → Fin 1 → ℝ) (i : ι) :
    srdCoarsenCoeff (fun r ↦ cellInt r) M vol φHat
        (fun r ↦ modalExpansion (φ r) (cHat r)) i 0 =
      (weightedNghdVol M vol i)⁻¹ *
        ∑ r ∈ M i, (vol r / (overlapCount M r : ℝ)) * cHat r 0 := by
  rw [srdCoarsenCoeff_apply]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show (fun x ↦ modalExpansion (φ r) (cHat r) x * φHat i 0 x) = cHat r 0 • (1 : X → ℝ) by
      ext x; simp [modalExpansion_apply, hφ₀ r, hφHat₀ i],
    map_smul, smul_eq_mul, hone r, div_eq_inv_mul]; ring
/-- Closed-form $p = 0$ SRD postprocessing formula as an iterated convex combination of `cHat`. -/
theorem srdStepCoeff_p0_eq (M : ι → Finset ι) {vol : ι → ℝ} (hvol : ∀ r, 0 < vol r)
    {φ φHat : ι → Fin 1 → X → ℝ} (hφ₀ : ∀ i, φ i 0 = 1) (hφHat₀ : ∀ i, φHat i 0 = 1)
    (hone : ∀ r, cellInt r 1 = vol r) (cHat : ι → Fin 1 → ℝ) (i : ι) :
    srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i 0 =
      (overlapCount M i : ℝ)⁻¹ * ∑ j ∈ overlapSet M i,
        (weightedNghdVol M vol j)⁻¹ *
          ∑ r ∈ M j, (vol r / (overlapCount M r : ℝ)) * cHat r 0 := by
  rw [srdStepCoeff_apply, srdRefineCoeff_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun x ↦ srdNghdPoly (fun r ↦ cellInt r) M vol φHat
        (fun r ↦ modalExpansion (φ r) (cHat r)) j x * φ i 0 x) =
      srdCoarsenCoeff (fun r ↦ cellInt r) M vol φHat
        (fun r ↦ modalExpansion (φ r) (cHat r)) j 0 • (1 : X → ℝ) by
      ext x; simp [srdNghdPoly_apply, modalExpansion_apply, hφ₀ i, hφHat₀ j],
    map_smul, smul_eq_mul, hone i, srdCoarsenCoeff_p0_eq cellInt M vol hφ₀ hφHat₀ hone cHat j]
  have hv : (vol i)⁻¹ * vol i = 1 := inv_mul_cancel₀ (hvol i).ne'
  calc (vol i)⁻¹ * ((overlapCount M i : ℝ)⁻¹ * (((weightedNghdVol M vol j)⁻¹ *
          ∑ r ∈ M j, (vol r / (overlapCount M r : ℝ)) * cHat r 0) * vol i))
      = ((vol i)⁻¹ * vol i) * ((overlapCount M i : ℝ)⁻¹ * ((weightedNghdVol M vol j)⁻¹ *
          ∑ r ∈ M j, (vol r / (overlapCount M r : ℝ)) * cHat r 0)) := by ring
    _ = _ := by rw [hv, one_mul]

section P0Properties
variable {M : ι → Finset ι} (hM : IsMergingCover M) {vol : ι → ℝ} (hvol : ∀ r, 0 < vol r)
  {φ φHat : ι → Fin 1 → X → ℝ} (hφ₀ : ∀ i, φ i 0 = 1) (hφHat₀ : ∀ i, φHat i 0 = 1)
  (hone : ∀ r, cellInt r 1 = vol r)
include hM hvol hφ₀ hφHat₀ hone
/-- $p = 0$ pure SRD postprocessing preserves every constant state `a`. -/
theorem srdStepCoeff_p0_const (a : ℝ) (i : ι) :
    srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat (fun _ _ ↦ a) i 0 = a := by
  rw [srdStepCoeff_p0_eq cellInt M hvol hφ₀ hφHat₀ hone]
  have hinner : ∀ j, (weightedNghdVol M vol j)⁻¹ *
      ∑ r ∈ M j, (vol r / (overlapCount M r : ℝ)) * a = a := fun j ↦ by
    rw [← Finset.sum_mul, ← weightedNghdVol_apply, ← mul_assoc,
      inv_mul_cancel₀ (weightedNghdVol_ne_zero hM hvol j), one_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j, sum_overlapSet_const, ← mul_assoc,
    inv_mul_cancel₀ (overlapCount_cast_ne_zero hM i), one_mul]
/-- **$p = 0$ pure SRD postprocessing is monotone**. -/
theorem srdStepCoeff_p0_mono {c₁ c₂ : ι → Fin 1 → ℝ} (hle : ∀ r, c₁ r 0 ≤ c₂ r 0) (i : ι) :
    srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat c₁ i 0 ≤
      srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat c₂ i 0 := by
  rw [srdStepCoeff_p0_eq cellInt M hvol hφ₀ hφHat₀ hone,
    srdStepCoeff_p0_eq cellInt M hvol hφ₀ hφHat₀ hone]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_)
    (inv_nonneg.mpr (weightedNghdVol_pos hM hvol j).le)
  exact mul_le_mul_of_nonneg_left (hle r) (div_nonneg (hvol r).le (Nat.cast_nonneg _))
/-- **$p = 0$ pure SRD discrete maximum principle**. -/
theorem srdStepCoeff_p0_mem_Icc {cHat : ι → Fin 1 → ℝ} {a b : ℝ}
    (hBound : ∀ r, a ≤ cHat r 0 ∧ cHat r 0 ≤ b) (i : ι) :
    a ≤ srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i 0 ∧
      srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i 0 ≤ b :=
  ⟨(srdStepCoeff_p0_const cellInt hM hvol hφ₀ hφHat₀ hone a i).symm.trans_le
      (srdStepCoeff_p0_mono cellInt hM hvol hφ₀ hφHat₀ hone (fun r ↦ (hBound r).1) i),
    (srdStepCoeff_p0_mono cellInt hM hvol hφ₀ hφHat₀ hone (fun r ↦ (hBound r).2) i).trans_eq
      (srdStepCoeff_p0_const cellInt hM hvol hφ₀ hφHat₀ hone b i)⟩
end P0Properties
end MonotonicityP0

section NonMonotonicityWitnesses

/-- Parametric closed form on the 7-cell §3 grid (`K_{-1}` indexed by `2 : Fin 7`, size `α * h`):
upwind forward-Euler + $p = 0$ SRD maps `c 2 0 = 1` to `(α - (2 / 3) * (a * dt / h)) / (5 / 6 + α)`.
-/
theorem srd_p0_forwardEuler_smallCell_formula {h α : ℝ} (hh : 0 < h) (hα : 0 < α) (a dt : ℝ) :
    let M : Fin 7 → Finset (Fin 7) := ![{0}, {1}, {1, 2, 3}, {3}, {3, 4, 5}, {5}, {6}]
    let vol : Fin 7 → ℝ := ![h, h, α * h, h, α * h, h, h]
    let cellInt : Fin 7 → (ℝ → ℝ) →ₗ[ℝ] ℝ :=
      discreteCellInt (fun r (_ : Fin 1) ↦ vol r) (fun r _ ↦ (r : ℝ))
    let φ : Fin 7 → Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    let c : Fin 7 → Fin 1 → ℝ := fun i _ ↦ if i = 2 then 1 else 0
    let surfFlux : Fin 7 → Fin 1 → ℝ := fun i k ↦ a * (c i k - c (i - 1) k)
    let volFlux : Fin 7 → Fin 1 → ℝ := fun _ _ ↦ 0
    srdStepCoeff (fun r ↦ cellInt r) M vol φ φ
        (dgForwardEulerStep vol dt surfFlux volFlux c) 2 0 =
      (α - (2 / 3) * (a * dt / h)) / (5 / 6 + α) := by
  intro M vol cellInt φ c surfFlux volFlux
  have hvol : ∀ r, 0 < vol r := fun r ↦ by fin_cases r <;> simp [vol, hh, mul_pos hα hh]
  have hone : ∀ r, cellInt r 1 = vol r := fun r ↦ by simp [cellInt]
  rw [srdStepCoeff_p0_eq cellInt M hvol (fun _ ↦ rfl) (fun _ ↦ rfl) hone]
  have hW2 : overlapSet M 2 = {2} := by decide
  have hN1 : overlapCount M 1 = 2 := by decide
  have hN2 : overlapCount M 2 = 1 := by decide
  have hN3 : overlapCount M 3 = 3 := by decide
  have h12 : (1 : Fin 7) ∉ ({2, 3} : Finset (Fin 7)) := by decide
  have h23 : (2 : Fin 7) ∉ ({3} : Finset (Fin 7)) := by decide
  have hv1 : vol 1 = h := rfl; have hv2 : vol 2 = α * h := rfl; have hv3 : vol 3 = h := rfl
  rw [hW2, hN2, Finset.sum_singleton, weightedNghdVol_apply, show M 2 = {1, 2, 3} from rfl,
    Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton, Finset.sum_insert h12,
    Finset.sum_insert h23, Finset.sum_singleton, hN1, hN2, hN3, hv1, hv2, hv3]
  have hfe1 : dgForwardEulerStep vol dt surfFlux volFlux c 1 0 = 0 := by
    simp [dgForwardEulerStep_apply, surfFlux, volFlux, c]
  have hfe2 : dgForwardEulerStep vol dt surfFlux volFlux c 2 0 = 1 - dt / (α * h) * a := by
    have h21 : (2 : Fin 7) - 1 = 1 := by decide
    simp [dgForwardEulerStep_apply, surfFlux, volFlux, c, hv2, h21]
  have hfe3 : dgForwardEulerStep vol dt surfFlux volFlux c 3 0 = dt / h * a := by
    have h32 : (3 : Fin 7) - 1 = 2 := by decide
    simp [dgForwardEulerStep_apply, surfFlux, volFlux, c, hv3, h32]
  rw [hfe1, hfe2, hfe3]; have hden : (5 / 6 : ℝ) + α ≠ 0 := by linarith
  field_simp [hh.ne', hα.ne', hden]; ring

/-- **$p = 0$ combined Forward-Euler + SRD is not monotone**: on the 7-cell §3 grid with `h = 1`,
`α = 1 / 10`, `a = 1`, `dt = 1 / 2`, a conservative upwind step + SRD yields `-(1 / 4) < 0`. -/
theorem srd_p0_forwardEuler_not_monotone :
    ∃ (M : Fin 7 → Finset (Fin 7)) (vol : Fin 7 → ℝ) (cellInt : Fin 7 → (ℝ → ℝ) →ₗ[ℝ] ℝ)
      (φ : Fin 7 → Fin 1 → ℝ → ℝ) (c surfFlux volFlux : Fin 7 → Fin 1 → ℝ),
      IsMergingCover M ∧ (∀ r, 0 < vol r) ∧ (∀ r, cellInt r 1 = vol r) ∧
        IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ ∧
        IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φ ∧
        (∀ i, 0 ≤ c i 0) ∧ (∀ i, volFlux i 0 = 0) ∧ (∑ i, surfFlux i 0 = 0) ∧
        srdStepCoeff (fun r ↦ cellInt r) M vol φ φ
          (dgForwardEulerStep vol (1 / 2) surfFlux volFlux c) 2 0 = -(1 / 4) ∧
        srdStepCoeff (fun r ↦ cellInt r) M vol φ φ
          (dgForwardEulerStep vol (1 / 2) surfFlux volFlux c) 2 0 < 0 := by
  let M : Fin 7 → Finset (Fin 7) := ![{0}, {1}, {1, 2, 3}, {3}, {3, 4, 5}, {5}, {6}]
  let vol : Fin 7 → ℝ := ![1, 1, (1 / 10 : ℝ) * 1, 1, (1 / 10 : ℝ) * 1, 1, 1]
  let cellInt : Fin 7 → (ℝ → ℝ) →ₗ[ℝ] ℝ :=
    discreteCellInt (fun r (_ : Fin 1) ↦ vol r) (fun r _ ↦ (r : ℝ))
  let φ : Fin 7 → Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  let c : Fin 7 → Fin 1 → ℝ := fun i _ ↦ if i = 2 then 1 else 0
  let surfFlux : Fin 7 → Fin 1 → ℝ := fun i k ↦ 1 * (c i k - c (i - 1) k)
  let volFlux : Fin 7 → Fin 1 → ℝ := fun _ _ ↦ 0
  have hM : IsMergingCover M := by rw [isMergingCover_iff]; intro i; fin_cases i <;> decide
  have hvol : ∀ r, 0 < vol r := fun r ↦ by fin_cases r <;> norm_num [vol]
  have hone : ∀ r, cellInt r 1 = vol r := fun r ↦ by simp [cellInt]
  have hCell : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ := by
    rw [isOrthonormalCellBasis_iff]; intro i k l; fin_cases k; fin_cases l
    simpa [φ] using cellInner_one_one (hvol i).ne' (hone i)
  have hSurf : ∑ i : Fin 7, surfFlux i 0 = 0 := by
    simp only [surfFlux, one_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.subRight (1 : Fin 7)) fun i ↦ c i 0).symm
  have hval : srdStepCoeff (fun r ↦ cellInt r) M vol φ φ
      (dgForwardEulerStep vol (1 / 2) surfFlux volFlux c) 2 0 = -(1 / 4) :=
    (srd_p0_forwardEuler_smallCell_formula zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10)
      1 (1 / 2)).trans (by norm_num)
  refine ⟨M, vol, cellInt, φ, c, surfFlux, volFlux, hM, hvol, hone, hCell,
    isOrthonormalNghdBasis_of_const_cell hM hvol hCell,
    fun i ↦ by dsimp [c]; split_ifs <;> norm_num, fun _ ↦ rfl, hSurf, hval, by linarith⟩

private lemma setIntegral_Icc_quadratic (a b c₂ c₁ c₀ : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Icc a b, (c₂ * x ^ 2 + c₁ * x + c₀) ∂volume =
      c₂ * (b ^ 3 - a ^ 3) / 3 + c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ c₂ * x ^ 3 / 3 + c₁ * x ^ 2 / 2 + c₀ * x)
        (c₂ * t ^ 2 + c₁ * t + c₀) t := fun t _ ↦
    ((((((hasDerivAt_id' t).pow 3).const_mul c₂).div_const 3).add
      ((((hasDerivAt_id' t).pow 2).const_mul c₁).div_const 2)).add
      ((hasDerivAt_id' t).const_mul c₀)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b)]; ring

private def p1M : Fin 2 → Finset (Fin 2) | 0 => {0, 1} | 1 => {1}
private def p1K : Fin 2 → Set ℝ | 0 => Set.Icc 0 1 | 1 => Set.Icc 1 2
private def p1Vol : Fin 2 → ℝ := fun _ ↦ 1
private noncomputable def p1W : Fin 2 → Fin 3 → ℝ | _, 0 => 1 / 6 | _, 1 => 4 / 6 | _, 2 => 1 / 6
private noncomputable def p1Pts : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 0 | 0, 1 => 1 / 2 | 0, 2 => 1 | 1, 0 => 1 | 1, 1 => 3 / 2 | 1, 2 => 2
private noncomputable def p1Phi : Fin 2 → Fin 2 → ℝ → ℝ
  | _, 0 => 1 | 0, 1 => fun x ↦ Real.sqrt 12 * (x - 1 / 2)
  | 1, 1 => fun x ↦ Real.sqrt 12 * (x - 3 / 2)
private noncomputable def p1PhiHat : Fin 2 → Fin 2 → ℝ → ℝ
  | _, 0 => 1 | 0, 1 => fun x ↦ (6 / Real.sqrt 11) * (x - 5 / 6)
  | 1, 1 => fun x ↦ Real.sqrt 12 * (x - 3 / 2)
private def p1CHat : Fin 2 → Fin 2 → ℝ | 0, _ => 0 | 1, 0 => 1 | 1, 1 => 0

private lemma p1_simpson_eq_integral_linear (r : Fin 2) (f g : ℝ → ℝ)
    (hf : ∃ a₁ a₀, f = fun x ↦ a₁ * x + a₀) (hg : ∃ b₁ b₀, g = fun x ↦ b₁ * x + b₀) :
    discreteCellInt p1W p1Pts r (fun x ↦ f x * g x) = ∫ x in p1K r, f x * g x ∂volume := by
  rcases hf with ⟨a₁, a₀, rfl⟩; rcases hg with ⟨b₁, b₀, rfl⟩
  rw [show (fun x ↦ (a₁ * x + a₀) * (b₁ * x + b₀)) =
      fun x ↦ (a₁ * b₁) * x ^ 2 + (a₁ * b₀ + a₀ * b₁) * x + (a₀ * b₀) by ext x; ring,
    discreteCellInt_apply, Fin.sum_univ_three]
  match r with
  | 0 =>
    change (1 / 6 : ℝ) * (_ * 0 ^ 2 + _ * 0 + _) + (4 / 6) * (_ * (1 / 2) ^ 2 + _ * (1 / 2) + _) +
      (1 / 6) * (_ * 1 ^ 2 + _ * 1 + _) = ∫ x in Set.Icc (0 : ℝ) 1, _ ∂volume
    rw [setIntegral_Icc_quadratic 0 1 _ _ _ zero_le_one]; ring
  | 1 =>
    change (1 / 6 : ℝ) * (_ * 1 ^ 2 + _ * 1 + _) + (4 / 6) * (_ * (3 / 2) ^ 2 + _ * (3 / 2) + _) +
      (1 / 6) * (_ * 2 ^ 2 + _ * 2 + _) = ∫ x in Set.Icc (1 : ℝ) 2, _ ∂volume
    rw [setIntegral_Icc_quadratic 1 2 _ _ _ (by norm_num)]; ring

private lemma p1_phi_affine (r k : Fin 2) : ∃ a₁ a₀, p1Phi r k = fun x ↦ a₁ * x + a₀ := by
  match r, k with
  | _, 0 => exact ⟨0, 1, by ext x; change (1 : ℝ) = _; ring⟩
  | 0, 1 => exact ⟨Real.sqrt 12, -(Real.sqrt 12 / 2), by ext x; change Real.sqrt 12 * _ = _; ring⟩
  | 1, 1 => exact ⟨Real.sqrt 12, -(Real.sqrt 12 * 3 / 2),
      by ext x; change Real.sqrt 12 * _ = _; ring⟩

private lemma p1_phiHat_affine (i k : Fin 2) : ∃ a₁ a₀, p1PhiHat i k = fun x ↦ a₁ * x + a₀ := by
  match i, k with
  | _, 0 => exact ⟨0, 1, by ext x; change (1 : ℝ) = _; ring⟩
  | 0, 1 => exact ⟨6 / Real.sqrt 11, -(5 / Real.sqrt 11),
      by ext x; change (6 / Real.sqrt 11) * (x - 5 / 6) = _; ring⟩
  | 1, 1 => exact ⟨Real.sqrt 12, -(Real.sqrt 12 * 3 / 2),
      by ext x; change Real.sqrt 12 * _ = _; ring⟩

private lemma p1_cellOrtho_disc :
    IsOrthonormalCellBasis (fun r ↦ discreteCellInt p1W p1Pts r) p1Vol p1Phi := by
  rw [isOrthonormalCellBasis_iff]; intro i k l
  have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  match i, k, l with
  | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 =>
    norm_num [cellInner_apply, discreteCellInt_apply, Fin.sum_univ_three, p1Phi, p1Vol, p1W, p1Pts]
  | 0, 1, 1 | 1, 1, 1 =>
    simp only [cellInner_apply, discreteCellInt_apply, Fin.sum_univ_three, p1Phi, p1Vol, p1W, p1Pts,
      ↓reduceIte]
    calc _ = (1 / 12 : ℝ) * Real.sqrt 12 ^ 2 := by ring
      _ = 1 := by rw [h12]; norm_num

private lemma p1_nghdOrtho_disc :
    IsOrthonormalNghdBasis (fun r ↦ discreteCellInt p1W p1Pts r) p1M p1Vol p1PhiHat := by
  rw [isOrthonormalNghdBasis_iff]; intro i k l
  have hN0 : overlapCount p1M 0 = 1 := by decide
  have hN1 : overlapCount p1M 1 = 2 := by decide
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h11ne : Real.sqrt 11 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  match i with
  | 1 =>
    rw [nghdInner_of_singleton _ p1Vol (rfl : p1M 1 = {1})]
    have h1 : ∀ j, p1PhiHat 1 j = p1Phi 1 j := fun j ↦ by match j with | 0 | 1 => rfl
    rw [h1 k, h1 l]; exact p1_cellOrtho_disc.inner_eq 1 k l
  | 0 =>
    rw [nghdInner_apply, weightedNghdVol_apply, show p1M 0 = {0, 1} from rfl,
      Finset.sum_insert h01, Finset.sum_singleton, Finset.sum_insert h01, Finset.sum_singleton,
      hN0, hN1]
    match k, l with
    | 0, 0 => norm_num [discreteCellInt_apply, Fin.sum_univ_three, p1PhiHat, p1Vol, p1W, p1Pts]
    | 0, 1 | 1, 0 =>
      simp only [discreteCellInt_apply, Fin.sum_univ_three, p1PhiHat, p1Vol, p1W, p1Pts,
        Pi.one_apply, Fin.reduceEq, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
      field_simp [h11ne]; ring
    | 1, 1 =>
      simp only [discreteCellInt_apply, Fin.sum_univ_three, p1PhiHat, p1Vol, p1W, p1Pts,
        ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
      calc _ = 11 / Real.sqrt 11 ^ 2 := by field_simp [h11ne]; ring
        _ = 1 := by rw [h11]; norm_num

/-- **$p = 1$ pure DG-SRD postprocessing is already non-monotone**: on `K_0 = [0, 1]`,
`K_1 = [1, 2]` with `M 0 = {0, 1}`, `M 1 = {1}`, exact Simpson quadrature (matching Lebesgue
integration on all basis products), and orthonormal $P_1$ bases, `uHat 0 = 0`, `uHat 1 = 1`
yields `U^{n+1}_0(0) = -(3 / 11) < 0`. -/
theorem srd_p1_pure_not_monotone :
    ∃ (M : Fin 2 → Finset (Fin 2)) (K : Fin 2 → Set ℝ) (vol : Fin 2 → ℝ)
      (w pts : Fin 2 → Fin 3 → ℝ) (φ φHat : Fin 2 → Fin 2 → ℝ → ℝ) (cHat : Fin 2 → Fin 2 → ℝ),
      IsMergingCover M ∧ (∀ r, vol r = volume.real (K r)) ∧ (∀ r, 0 < vol r) ∧
        (∀ r, φ r 0 = 1) ∧ (∀ r, φHat r 0 = 1) ∧
        IsOrthonormalCellBasis (fun r ↦ discreteCellInt w pts r) vol φ ∧
        IsOrthonormalNghdBasis (fun r ↦ discreteCellInt w pts r) M vol φHat ∧
        IsOrthonormalCellBasis (fun r h ↦ ∫ x in K r, h x ∂volume) vol φ ∧
        IsOrthonormalNghdBasis (fun r h ↦ ∫ x in K r, h x ∂volume) M vol φHat ∧
        (modalExpansion (φ 0) (cHat 0) = fun _ ↦ 0) ∧
        (modalExpansion (φ 1) (cHat 1) = fun _ ↦ 1) ∧
        (∀ r x, 0 ≤ modalExpansion (φ r) (cHat r) x) ∧
        modalExpansion (φ 0)
          (srdStepCoeff (fun r ↦ discreteCellInt w pts r) M vol φ φHat cHat 0) 0 = -(3 / 11) ∧
        modalExpansion (φ 0)
          (srdStepCoeff (fun r h ↦ ∫ x in K r, h x ∂volume) M vol φ φHat cHat 0) 0 = -(3 / 11) ∧
        modalExpansion (φ 0)
          (srdStepCoeff (fun r ↦ discreteCellInt w pts r) M vol φ φHat cHat 0) 0 < 0 := by
  have hM : IsMergingCover p1M := by rw [isMergingCover_iff]; intro i; fin_cases i <;> decide
  have hvol_eq : ∀ r, p1Vol r = volume.real (p1K r) := fun r ↦ by
    match r with | 0 => simp [p1Vol, p1K] | 1 => simp [p1Vol, p1K]; norm_num
  have hN0 : overlapCount p1M 0 = 1 := by decide
  have hN1 : overlapCount p1M 1 = 2 := by decide
  have hW0 : overlapSet p1M 0 = {0} := by decide
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h11ne : Real.sqrt 11 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h12ne : Real.sqrt 12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hCellMeas : IsOrthonormalCellBasis (fun r h ↦ ∫ x in p1K r, h x ∂volume) p1Vol p1Phi := by
    rw [isOrthonormalCellBasis_iff]; intro i k l; have hc := p1_cellOrtho_disc.inner_eq i k l
    rw [cellInner_apply] at hc ⊢
    rw [p1_simpson_eq_integral_linear i _ _ (p1_phi_affine i k)
      (p1_phi_affine i l)] at hc; exact hc
  have hNghdMeas : IsOrthonormalNghdBasis (fun r h ↦ ∫ x in p1K r, h x ∂volume) p1M p1Vol
      p1PhiHat := by
    rw [isOrthonormalNghdBasis_iff]; intro i k l; have hn := p1_nghdOrtho_disc.inner_eq i k l
    rw [nghdInner_apply] at hn ⊢
    simpa only [p1_simpson_eq_integral_linear _ _ _ (p1_phiHat_affine i k)
      (p1_phiHat_affine i l)] using hn
  have hEval0 : modalExpansion (p1Phi 0) (p1CHat 0) = fun _ ↦ 0 := by
    ext x; simp [modalExpansion_apply, p1CHat, p1Phi]
  have hEval1 : modalExpansion (p1Phi 1) (p1CHat 1) = fun _ ↦ 1 := by
    ext x; simp [modalExpansion_apply, Fin.sum_univ_two, p1CHat, p1Phi]
  have hQ0_disc : srdNghdPoly (fun r ↦ discreteCellInt p1W p1Pts r) p1M p1Vol p1PhiHat
      (fun r ↦ modalExpansion (p1Phi r) (p1CHat r)) 0 = fun x ↦ (8 / 11 : ℝ) * x - 3 / 11 := by
    have hq0 : srdCoarsenCoeff (fun r ↦ discreteCellInt p1W p1Pts r) p1M p1Vol p1PhiHat
        (fun r ↦ modalExpansion (p1Phi r) (p1CHat r)) 0 0 = 1 / 3 := by
      rw [srdCoarsenCoeff_apply, weightedNghdVol_apply, show p1M 0 = {0, 1} from rfl,
        Finset.sum_insert h01, Finset.sum_singleton, Finset.sum_insert h01, Finset.sum_singleton,
        hN0, hN1, hEval0, hEval1]
      norm_num [p1Vol, p1PhiHat, discreteCellInt_apply, Fin.sum_univ_three, p1W, p1Pts]
    have hq1 : srdCoarsenCoeff (fun r ↦ discreteCellInt p1W p1Pts r) p1M p1Vol p1PhiHat
        (fun r ↦ modalExpansion (p1Phi r) (p1CHat r)) 0 1 = 4 / (3 * Real.sqrt 11) := by
      rw [srdCoarsenCoeff_apply, weightedNghdVol_apply, show p1M 0 = {0, 1} from rfl,
        Finset.sum_insert h01, Finset.sum_singleton, Finset.sum_insert h01, Finset.sum_singleton,
        hN0, hN1, hEval0, hEval1]
      simp only [p1Vol, p1PhiHat, discreteCellInt_apply, Fin.sum_univ_three, p1W, p1Pts, zero_mul,
        one_mul, Nat.cast_one, Nat.cast_ofNat]; field_simp [h11ne]; ring
    ext x; rw [srdNghdPoly_apply, modalExpansion_apply, Fin.sum_univ_two, hq0, hq1]
    change (1 : ℝ) * (1 / 3) + ((6 / Real.sqrt 11) * (x - 5 / 6)) * (4 / (3 * Real.sqrt 11)) = _
    have hsq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    field_simp [h11ne]; rw [hsq]; ring
  have hSpanQ0 : (fun x : ℝ ↦ (8 / 11 : ℝ) * x - 3 / 11) ∈ Submodule.span ℝ (Set.range (p1Phi 0)) :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨![1 / 11, 8 / (11 * Real.sqrt 12)], by
      ext x; simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, p1Phi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply]; field_simp [h12ne]; ring⟩
  have hStepDisc0 : modalExpansion (p1Phi 0)
      (srdStepCoeff (fun r ↦ discreteCellInt p1W p1Pts r) p1M p1Vol p1Phi p1PhiHat p1CHat 0) =
      fun x ↦ (8 / 11 : ℝ) * x - 3 / 11 := by
    rw [srdStepCoeff_def]
    exact modalExpansion_srdRefineCoeff_eq_of_eq_on_overlapSet (discreteCellInt p1W p1Pts) hM p1Vol
      p1_cellOrtho_disc (fun j hj ↦ by rw [hW0, Finset.mem_singleton] at hj; rw [hj, hQ0_disc])
      hSpanQ0
  have hQ0_meas : srdNghdPoly (fun r h ↦ ∫ x in p1K r, h x ∂volume) p1M p1Vol p1PhiHat
      (fun r ↦ modalExpansion (p1Phi r) (p1CHat r)) 0 = fun x ↦ (8 / 11 : ℝ) * x - 3 / 11 := by
    rw [← hQ0_disc]; ext x
    rw [srdNghdPoly_apply, modalExpansion_apply, srdNghdPoly_apply, modalExpansion_apply]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (p1PhiHat 0 k x * ·) ?_
    rw [srdCoarsenCoeff_apply, srdCoarsenCoeff_apply]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ congrArg ((overlapCount p1M r : ℝ)⁻¹ * ·) ?_
    match r with
    | 0 => rw [hEval0]; simp
    | 1 =>
      rw [hEval1]
      exact (p1_simpson_eq_integral_linear 1 (fun _ ↦ 1) (p1PhiHat 0 k) ⟨0, 1, by ext y; ring⟩
        (p1_phiHat_affine 0 k)).symm
  have hStepMeas0 : modalExpansion (p1Phi 0)
      (srdStepCoeff (fun r h ↦ ∫ x in p1K r, h x ∂volume) p1M p1Vol p1Phi p1PhiHat p1CHat 0) =
      fun x ↦ (8 / 11 : ℝ) * x - 3 / 11 := by
    rw [← hStepDisc0]; ext x; rw [modalExpansion_apply, modalExpansion_apply]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (p1Phi 0 k x * ·) ?_
    rw [srdStepCoeff_apply, srdStepCoeff_apply,
      srdRefineCoeff_const_nghd _ hM p1Vol p1Phi (fun j hj ↦ by
        rw [hW0, Finset.mem_singleton] at hj; rw [hj, hQ0_meas]) k,
      srdRefineCoeff_const_nghd _ hM p1Vol p1Phi (fun j hj ↦ by
        rw [hW0, Finset.mem_singleton] at hj; rw [hj, hQ0_disc]) k,
      cellInner_apply, cellInner_apply]; congr 1
    exact (p1_simpson_eq_integral_linear 0 (fun x ↦ (8 / 11 : ℝ) * x - 3 / 11) (p1Phi 0 k)
      ⟨8 / 11, -(3 / 11), by ext y; ring⟩ (p1_phi_affine 0 k)).symm
  have hValDisc : modalExpansion (p1Phi 0)
      (srdStepCoeff (fun r ↦ discreteCellInt p1W p1Pts r) p1M p1Vol p1Phi p1PhiHat p1CHat 0) 0 =
      -(3 / 11) := by rw [hStepDisc0]; norm_num
  have hValMeas : modalExpansion (p1Phi 0)
      (srdStepCoeff (fun r h ↦ ∫ x in p1K r, h x ∂volume) p1M p1Vol p1Phi p1PhiHat p1CHat 0) 0 =
      -(3 / 11) := by rw [hStepMeas0]; norm_num
  refine ⟨p1M, p1K, p1Vol, p1W, p1Pts, p1Phi, p1PhiHat, p1CHat, hM, hvol_eq,
    fun _ ↦ zero_lt_one, fun r ↦ by fin_cases r <;> rfl, fun r ↦ by fin_cases r <;> rfl,
    p1_cellOrtho_disc, p1_nghdOrtho_disc, hCellMeas, hNghdMeas, hEval0, hEval1,
    fun r x ↦ by match r with | 0 => rw [hEval0] | 1 => rw [hEval1]; norm_num,
    hValDisc, hValMeas, by linarith⟩
end NonMonotonicityWitnesses

/-! ### 4. Algorithm S3.1: $W_{i,j}$-Free Nested Scatter-Accumulate Loop (Supp. §S3) -/

section AlgorithmS31
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]
  (cellInt : ι → (X → ℝ) → ℝ) (M : ι → Finset ι) (vol : ι → ℝ) (φ : ι → κ → X → ℝ)

/-- Single scatter-accumulate increment of Algorithm S3.1 placing neighborhood `j`'s contribution
into cell `r` (and `0` on `i ≠ r`), without forming `overlapSet`. -/
noncomputable def srdScatterIncrement (qPoly : ι → X → ℝ) (j r : ι) : ι → κ → ℝ :=
  fun i k ↦ if i = r then
    cellInt r (fun x ↦ φ r k x * qPoly j x) / (vol r * (overlapCount M r : ℝ)) else 0
theorem srdScatterIncrement_def (qPoly : ι → X → ℝ) (j r : ι) :
    srdScatterIncrement cellInt M vol φ qPoly j r = fun i k ↦ if i = r then
      cellInt r (fun x ↦ φ r k x * qPoly j x) / (vol r * (overlapCount M r : ℝ)) else 0 := by rfl
@[simp, grind =] theorem srdScatterIncrement_apply (qPoly : ι → X → ℝ) (j r i : ι) (k : κ) :
    srdScatterIncrement cellInt M vol φ qPoly j r i k = if i = r then
      cellInt r (fun x ↦ φ r k x * qPoly j x) / (vol r * (overlapCount M r : ℝ)) else 0 := by rfl
/-- $W_{i,j}$-free refining projection (Algorithm S3.1) scattering `qPoly j` onto `r ∈ M j`. -/
noncomputable def srdRefineAlgorithmS31 (qPoly : ι → X → ℝ) : ι → κ → ℝ :=
  ∑ j : ι, ∑ r ∈ M j, srdScatterIncrement cellInt M vol φ qPoly j r
theorem srdRefineAlgorithmS31_def (qPoly : ι → X → ℝ) :
    srdRefineAlgorithmS31 cellInt M vol φ qPoly =
      ∑ j : ι, ∑ r ∈ M j, srdScatterIncrement cellInt M vol φ qPoly j r := by rfl
@[simp, grind =] theorem srdRefineAlgorithmS31_apply (qPoly : ι → X → ℝ) (i : ι) (k : κ) :
    srdRefineAlgorithmS31 cellInt M vol φ qPoly i k =
      (∑ j : ι, ∑ r ∈ M j, srdScatterIncrement cellInt M vol φ qPoly j r) i k := by rfl
/-- Full SRD step implemented with `srdRefineAlgorithmS31`. -/
noncomputable def srdStepAlgorithmS31 [Fintype κ] (φHat : ι → κ → X → ℝ) (cHat : ι → κ → ℝ) :
    ι → κ → ℝ :=
  srdRefineAlgorithmS31 cellInt M vol φ
    (srdNghdPoly cellInt M vol φHat (fun r ↦ modalExpansion (φ r) (cHat r)))
theorem srdStepAlgorithmS31_def [Fintype κ] (φHat : ι → κ → X → ℝ) (cHat : ι → κ → ℝ) :
    srdStepAlgorithmS31 cellInt M vol φ φHat cHat = srdRefineAlgorithmS31 cellInt M vol φ
      (srdNghdPoly cellInt M vol φHat (fun r ↦ modalExpansion (φ r) (cHat r))) := by rfl
@[simp, grind =] theorem srdStepAlgorithmS31_apply [Fintype κ] (φHat : ι → κ → X → ℝ)
    (cHat : ι → κ → ℝ) (i : ι) (k : κ) : srdStepAlgorithmS31 cellInt M vol φ φHat cHat i k =
      srdRefineAlgorithmS31 cellInt M vol φ
        (srdNghdPoly cellInt M vol φHat (fun r ↦ modalExpansion (φ r) (cHat r))) i k := by rfl
/-- Explicit imperative nested `List.foldl` loop for Algorithm S3.1 starting from `0` and
scattering into `(r, k)` without building `overlapSet`. -/
noncomputable def srdRefineLoopS31 (qPoly : ι → X → ℝ) (ngList : List ι) (cellList : ι → List ι) :
    ι → κ → ℝ :=
  ngList.foldl (fun acc j ↦
    (cellList j).foldl (fun acc' r ↦ acc' + srdScatterIncrement cellInt M vol φ qPoly j r) acc) 0
theorem srdRefineLoopS31_def (qPoly : ι → X → ℝ) (ngList : List ι) (cellList : ι → List ι) :
    srdRefineLoopS31 cellInt M vol φ qPoly ngList cellList = ngList.foldl (fun acc j ↦
      (cellList j).foldl
        (fun acc' r ↦ acc' + srdScatterIncrement cellInt M vol φ qPoly j r) acc) 0 := by rfl
@[simp, grind =] theorem srdRefineLoopS31_apply (qPoly : ι → X → ℝ)
    (ngList : List ι) (cellList : ι → List ι) (i : ι) (k : κ) :
    srdRefineLoopS31 cellInt M vol φ qPoly ngList cellList i k = ngList.foldl (fun acc j ↦
      (cellList j).foldl
        (fun acc' r ↦ acc' + srdScatterIncrement cellInt M vol φ qPoly j r) acc) 0 i k := by rfl
/-- Exact equivalence between the overlap-free scatter formulation `srdRefineAlgorithmS31` and
the gather formulation `srdRefineCoeff`. -/
theorem srdRefineAlgorithmS31_eq_srdRefineCoeff (qPoly : ι → X → ℝ) :
    srdRefineAlgorithmS31 cellInt M vol φ qPoly = srdRefineCoeff cellInt M vol φ qPoly := by
  ext i k; rw [srdRefineAlgorithmS31_apply, Finset.sum_apply, Finset.sum_apply]
  have hinner : ∀ j : ι, (∑ r ∈ M j, srdScatterIncrement cellInt M vol φ qPoly j r) i k =
      if i ∈ M j then
        cellInt i (fun x ↦ φ i k x * qPoly j x) / (vol i * (overlapCount M i : ℝ)) else 0 :=
    fun j ↦ by
      rw [Finset.sum_apply, Finset.sum_apply]
      simp only [srdScatterIncrement_apply, Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j, ← Finset.sum_filter, ← overlapSet_def,
    srdRefineCoeff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun x ↦ φ i k x * qPoly j x) = fun x ↦ qPoly j x * φ i k x from
      funext fun x ↦ mul_comm _ _, div_eq_mul_inv, mul_inv]; ring
/-- Exact equivalence between `srdStepAlgorithmS31` and `srdStepCoeff`. -/
theorem srdStepAlgorithmS31_eq_srdStepCoeff [Fintype κ] (φHat : ι → κ → X → ℝ)
    (cHat : ι → κ → ℝ) :
    srdStepAlgorithmS31 cellInt M vol φ φHat cHat = srdStepCoeff cellInt M vol φ φHat cHat := by
  rw [srdStepAlgorithmS31_def, srdStepCoeff_def]
  exact srdRefineAlgorithmS31_eq_srdRefineCoeff cellInt M vol φ _

private lemma foldl_add_eq {α β : Type*} [AddCommMonoid β] (f : α → β) :
    ∀ (l : List α) (init : β), l.foldl (fun acc a ↦ acc + f a) init = init + (l.map f).sum
  | [], init => by simp
  | a :: l, init => by simp [List.foldl_cons, foldl_add_eq f l, add_assoc]

private lemma map_sum_eq_finset_sum {α β : Type*} [AddCommMonoid β]
    {l : List α} {s : Finset α} (hnd : l.Nodup) (hmem : ∀ a, a ∈ l ↔ a ∈ s) (f : α → β) :
    (l.map f).sum = ∑ a ∈ s, f a := by
  classical
  have hs : l.toFinset = s := by ext a; simpa only [List.mem_toFinset] using hmem a
  rw [← hs, List.sum_toFinset _ hnd]

/-- Exact equivalence between `srdRefineLoopS31` and `srdRefineAlgorithmS31`. -/
theorem srdRefineLoopS31_eq_srdRefineAlgorithmS31 (qPoly : ι → X → ℝ) (ngList : List ι)
    (cellList : ι → List ι) (hNgNodup : ngList.Nodup) (hNgMem : ∀ j, j ∈ ngList)
    (hCellNodup : ∀ j, (cellList j).Nodup) (hCellMem : ∀ j r, r ∈ cellList j ↔ r ∈ M j) :
    srdRefineLoopS31 cellInt M vol φ qPoly ngList cellList =
      srdRefineAlgorithmS31 cellInt M vol φ qPoly := by
  rw [srdRefineLoopS31_def, srdRefineAlgorithmS31_def]
  have hinner : ∀ (acc : ι → κ → ℝ) (j : ι),
      (cellList j).foldl
          (fun acc' r ↦ acc' + srdScatterIncrement cellInt M vol φ qPoly j r) acc =
        acc + ∑ r ∈ M j, srdScatterIncrement cellInt M vol φ qPoly j r := fun acc j ↦ by
    rw [foldl_add_eq, map_sum_eq_finset_sum (hCellNodup j) (hCellMem j)]
  simp_rw [hinner]
  rw [foldl_add_eq, zero_add,
    map_sum_eq_finset_sum (s := Finset.univ) hNgNodup (fun j ↦ by simp [hNgMem j])]
/-- Exact equivalence between `srdRefineLoopS31` (Algorithm S3.1) and `srdRefineCoeff`. -/
theorem srdRefineLoopS31_eq_srdRefineCoeff (qPoly : ι → X → ℝ) (ngList : List ι)
    (cellList : ι → List ι) (hNgNodup : ngList.Nodup) (hNgMem : ∀ j, j ∈ ngList)
    (hCellNodup : ∀ j, (cellList j).Nodup) (hCellMem : ∀ j r, r ∈ cellList j ↔ r ∈ M j) :
    srdRefineLoopS31 cellInt M vol φ qPoly ngList cellList =
      srdRefineCoeff cellInt M vol φ qPoly :=
  (srdRefineLoopS31_eq_srdRefineAlgorithmS31 cellInt M vol φ qPoly ngList cellList
    hNgNodup hNgMem hCellNodup hCellMem).trans
    (srdRefineAlgorithmS31_eq_srdRefineCoeff cellInt M vol φ qPoly)
end AlgorithmS31

end Papers.arxiv_2102_01857
