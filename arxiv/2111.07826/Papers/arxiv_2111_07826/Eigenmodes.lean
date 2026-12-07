module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria I. Delova, Olga S. Rozanova,
   "The Interplay of Regularizing Factors in the Model of Upper Hybrid Oscillations of Cold
   Plasma", arXiv:2111.07826 (v3), https://arxiv.org/abs/2111.07826, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2111_07826.Spectrum

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Upper Hybrid Plasma Oscillations: Eigenvectors, Modal Expansion, and Jordan Defect

Complex eigenmodes of the `4 × 4` Radon matrix `uhM B₀ ν`, exponential modal representation of
the Radon linear system (`` and `\eqref{Q}`), rational eigenvector formulas `\bv_1,
\bv_k`, and boundary counterexamples (`arXiv:2111.07826v3`,
`Hybrid2.tex`, ll. 331–346, 378–391), under standard Lean axioms.

## Main declarations

* `uhMComplex`, `uhEigenvecZero`, `uhPaperEigenvec`, `uhEigenvec`,
  `uhMComplex_mulVec_uhEigenvec`, `uhPaperEigenvec_eq_uhEigenvec`,
  `uhMComplex_mulVec_uhPaperEigenvec`, `exp_uhM_map_mulVec_of_eigenvector`: complexified Radon
  matrix, eigenvectors, rational formula agreement (`B₀ ≠ 0`, `ν ≠ 0`), and matrix exponential
  action on complex eigenvectors.
* `uhEigenval`, `uhEigenmode`, `uhPaperEigenmode`, `injective_uhEigenval`,
  `linearIndependent_uhEigenmode`, `bijective_uhEigenmode_sum`,
  `existsUnique_uhEigenmode_expansion`, `existsUnique_uhPaperEigenvec_expansion`: four-mode
  eigenbasis and unique modal expansion of `uhY` and `uhQ` when `ν ≠ 0` and `uhK B₀ ν ≠ 0`.
* `uhPaperEigenvec_not_eigenvector_at_B₀_zero`, `uhPaperEigenvec_not_eigenvector_at_nu_zero`,
  `uhK_zero_two`, `uhM_zero_two_not_diagonalizable`, `uhM_zero_two_no_eigenmode_init`,
  `uhQ_zero_two_secular`, `uhQ_zero_two_no_pure_exp_expansion`,
  `uhEigenmode_witness_one_one`, `uhEigenmode_witness_zero_three`: boundary counterexamples and
  joint non-vacuity witnesses.

## Source correspondence

* `Hybrid2.tex` (`arXiv:2111.07826v3`):
  * Lemma 2 (``, ll. 331–346) and `\eqref{Q}` (l. 343): `uhEigenval`, `uhEigenmode`,
    `injective_uhEigenval`, `linearIndependent_uhEigenmode`, `bijective_uhEigenmode_sum`,
    `existsUnique_uhEigenmode_init`, `existsUnique_uhEigenmode_expansion`,
    `existsUnique_uhPaperEigenvec_expansion`.
  * Explicit eigenvectors `\bv_1, \bv_k` (ll. 378–391): `uhEigenvecZero`, `uhPaperEigenvec`,
    `uhEigenvec`, `uhPaperEigenvec_eq_uhEigenvec`, `uhMComplex_mulVec_uhPaperEigenvec`.

## Formalization Notes

* **Repeated-root Jordan defect in Lemma 2 (``, `\eqref{Q}`, `Hybrid2.tex` ll. 331–345;
  `README.md#formalization-notes`)**: at `(B₀, ν) = (0, 2)` (`ν = 2 > 0`, `uhK 0 2 = 0`),
  `(uhM 0 2).charpoly =
  X (X + 2) (X + 1)^2` has a non-semisimple double eigenvalue `λ = -1`; every eigenvector `u`
  satisfies `u (Sum.inr 0) + u (Sum.inr 2) = 0`, excluding `W(0) = [1, 0, 0, 1]^T`
  (`uhM_zero_two_no_eigenmode_init`, `uhM_zero_two_not_diagonalizable`), and `uhQ 0 2 0 0 1 θ =
  (1 + θ) e^{-θ}` admits no pure exponential expansion over the spectrum of `uhM 0 2`
  (`uhQ_zero_two_secular`, `uhQ_zero_two_no_pure_exp_expansion`). Adding `ν ≠ 0` and
  `uhK B₀ ν ≠ 0` repairs Lemma 2 (`existsUnique_uhEigenmode_expansion`).
* **Singular denominators in `\bv_k` (`Hybrid2.tex` ll. 385–390)**: requires `B₀ ≠ 0` and `ν ≠ 0`
  (`uhPaperEigenvec_not_eigenvector_at_B₀_zero`, `uhPaperEigenvec_not_eigenvector_at_nu_zero`).
-/

public section

namespace Papers.arxiv_2111_07826

open Matrix Polynomial

/-! ### 1. Complexified Radon Matrix and Explicit Eigenvectors -/

section Eigenvectors

/-- Complexification `(uhM B₀ ν).map (algebraMap ℝ ℂ)` of the `4 × 4` Radon matrix. -/
noncomputable def uhMComplex (B₀ ν : ℝ) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ :=
  (uhM B₀ ν).map (algebraMap ℝ ℂ)

/-- Definitional expansion of `uhMComplex`. -/
theorem uhMComplex_def (B₀ ν : ℝ) : uhMComplex B₀ ν = (uhM B₀ ν).map (algebraMap ℝ ℂ) := by rfl

/-- Entrywise evaluation of `uhMComplex`. -/
@[simp, grind =] theorem uhMComplex_apply (B₀ ν : ℝ) (i j : Fin 1 ⊕ Fin 3) :
    uhMComplex B₀ ν i j = (uhM B₀ ν i j : ℂ) := by rfl

/-- Null-eigenvalue mode `[1, 0, 0, 0]^T` of `uhMComplex B₀ ν` corresponding to `λ₁ = 0`. -/
def uhEigenvecZero : Fin 1 ⊕ Fin 3 → ℂ | Sum.inl _ => 1 | Sum.inr _ => 0

/-- Definitional expansion of `uhEigenvecZero`. -/
theorem uhEigenvecZero_def :
    uhEigenvecZero = fun | Sum.inl _ => (1 : ℂ) | Sum.inr _ => 0 := by rfl

/-- Pointwise evaluation of `uhEigenvecZero`. -/
@[simp, grind =] theorem uhEigenvecZero_apply (i : Fin 1 ⊕ Fin 3) :
    uhEigenvecZero i = match i with | Sum.inl _ => 1 | Sum.inr _ => 0 := by rfl

/-- `uhEigenvecZero` is nonzero. -/
theorem uhEigenvecZero_ne_zero : uhEigenvecZero ≠ 0 := fun h ↦ by
  simpa using congrFun h (Sum.inl 0)

/-- `uhEigenvecZero` lies in the kernel of `uhMComplex B₀ ν` for all `(B₀, ν)`. -/
@[simp, grind =] theorem uhMComplex_mulVec_uhEigenvecZero (B₀ ν : ℝ) :
    uhMComplex B₀ ν *ᵥ uhEigenvecZero = 0 := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, uhM_apply, uhM₁₁_apply, uhM₁₂_apply, uhM₂₁_apply,
      uhM₂₂_apply]

/-- Displayed rational eigenvector candidate `[v_{k1}, v_{k2}, v_{k3}, 1]^T` for the nonzero
modes. -/
noncomputable def uhPaperEigenvec (B₀ ν : ℝ) (lam : ℂ) : Fin 1 ⊕ Fin 3 → ℂ
  | Sum.inl _ => -(ν : ℂ) / (((lam + ν) ^ 2 + 1 + (B₀ : ℂ) ^ 2) * lam)
  | Sum.inr 0 => -(ν : ℂ) / ((lam + ν) ^ 2 + 1 + (B₀ : ℂ) ^ 2)
  | Sum.inr 1 => -(lam ^ 2 + lam * ν + 1 + (B₀ : ℂ) ^ 2) /
      ((B₀ : ℂ) * ((lam + ν) ^ 2 + 1 + (B₀ : ℂ) ^ 2))
  | Sum.inr 2 => 1

/-- Definitional expansion of `uhPaperEigenvec`. -/
theorem uhPaperEigenvec_def (B₀ ν : ℝ) (lam : ℂ) : uhPaperEigenvec B₀ ν lam = fun
    | Sum.inl _ => -(ν : ℂ) / (((lam + ν) ^ 2 + 1 + (B₀ : ℂ) ^ 2) * lam)
    | Sum.inr 0 => -(ν : ℂ) / ((lam + ν) ^ 2 + 1 + (B₀ : ℂ) ^ 2)
    | Sum.inr 1 => -(lam ^ 2 + lam * ν + 1 + (B₀ : ℂ) ^ 2) /
        ((B₀ : ℂ) * ((lam + ν) ^ 2 + 1 + (B₀ : ℂ) ^ 2))
    | Sum.inr 2 => 1 := by rfl

/-- Pointwise evaluation of `uhPaperEigenvec`. -/
@[simp, grind =] theorem uhPaperEigenvec_apply (B₀ ν : ℝ) (lam : ℂ) (i : Fin 1 ⊕ Fin 3) :
    uhPaperEigenvec B₀ ν lam i = match i with
      | Sum.inl _ => -(ν : ℂ) / (((lam + ν) ^ 2 + 1 + (B₀ : ℂ) ^ 2) * lam)
      | Sum.inr 0 => -(ν : ℂ) / ((lam + ν) ^ 2 + 1 + (B₀ : ℂ) ^ 2)
      | Sum.inr 1 => -(lam ^ 2 + lam * ν + 1 + (B₀ : ℂ) ^ 2) /
          ((B₀ : ℂ) * ((lam + ν) ^ 2 + 1 + (B₀ : ℂ) ^ 2))
      | Sum.inr 2 => 1 := by rfl

/-- Unified complex eigenvector of `uhMComplex B₀ ν` associated to a root `lam` of
`uhCubicPoly B₀ ν` when `ν ≠ 0`, covering both `B₀ ≠ 0` and `B₀ = 0` (including `lam = -ν`). -/
noncomputable def uhEigenvec (B₀ ν : ℝ) (lam : ℂ) (i : Fin 1 ⊕ Fin 3) : ℂ :=
  if lam + ν = 0 then match i with | Sum.inr 1 => 1 | _ => 0
  else match i with
    | Sum.inl _ => 1 | Sum.inr 0 => lam
    | Sum.inr 1 => (B₀ : ℂ) * lam / (lam + ν) | Sum.inr 2 => 1

/-- Definitional expansion of `uhEigenvec`. -/
theorem uhEigenvec_def (B₀ ν : ℝ) (lam : ℂ) : uhEigenvec B₀ ν lam = fun i ↦
    if lam + ν = 0 then match i with | Sum.inr 1 => 1 | _ => 0
    else match i with
      | Sum.inl _ => 1 | Sum.inr 0 => lam
      | Sum.inr 1 => (B₀ : ℂ) * lam / (lam + ν) | Sum.inr 2 => 1 := by rfl

/-- Pointwise evaluation of `uhEigenvec`. -/
@[simp, grind =] theorem uhEigenvec_apply (B₀ ν : ℝ) (lam : ℂ) (i : Fin 1 ⊕ Fin 3) :
    uhEigenvec B₀ ν lam i =
      if lam + ν = 0 then match i with | Sum.inr 1 => 1 | _ => 0
      else match i with
        | Sum.inl _ => 1 | Sum.inr 0 => lam
        | Sum.inr 1 => (B₀ : ℂ) * lam / (lam + ν) | Sum.inr 2 => 1 := by rfl

private lemma uhCubicPoly_complex_eq_zero_iff (B₀ ν : ℝ) (lam : ℂ) :
    aeval lam (uhCubicPoly B₀ ν) = 0 ↔
      lam ^ 3 + 2 * (ν : ℂ) * lam ^ 2 + (1 + (B₀ : ℂ) ^ 2 + (ν : ℂ) ^ 2) * lam + ν = 0 := by
  rw [aeval_uhCubicPoly]; simp only [Complex.coe_algebraMap]; push_cast; rfl

/-- Factorized cubic identity `((lam + ν)² + 1 + B₀²) * lam = -ν` for any complex root `lam` of
`uhCubicPoly B₀ ν`. -/
theorem mul_uhCubic_denom_eq_neg_nu {B₀ ν : ℝ} {lam : ℂ}
    (hlam : aeval lam (uhCubicPoly B₀ ν) = 0) :
    ((lam + ν) ^ 2 + 1 + (B₀ : ℂ) ^ 2) * lam = -(ν : ℂ) := by
  linear_combination (uhCubicPoly_complex_eq_zero_iff B₀ ν lam).mp hlam

/-- `uhEigenvec B₀ ν lam` is unconditionally nonzero. -/
theorem uhEigenvec_ne_zero (B₀ ν : ℝ) (lam : ℂ) : uhEigenvec B₀ ν lam ≠ 0 := by
  intro h; by_cases h0 : lam + (ν : ℂ) = 0
  · simpa [h0] using congrFun h (Sum.inr 1)
  · simpa [h0] using congrFun h (Sum.inl 0)

/-- Whenever `ν ≠ 0` and `lam` is a root of `uhCubicPoly B₀ ν`, `uhEigenvec B₀ ν lam` is an
eigenvector of `uhMComplex B₀ ν` with eigenvalue `lam`. -/
theorem uhMComplex_mulVec_uhEigenvec {B₀ ν : ℝ} {lam : ℂ} (hν : ν ≠ 0)
    (hlam : aeval lam (uhCubicPoly B₀ ν) = 0) :
    uhMComplex B₀ ν *ᵥ uhEigenvec B₀ ν lam = lam • uhEigenvec B₀ ν lam := by
  have hcub := (uhCubicPoly_complex_eq_zero_iff B₀ ν lam).mp hlam
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  by_cases h0 : lam + (ν : ℂ) = 0
  · have hlam_eq : lam = -(ν : ℂ) := eq_neg_of_add_eq_zero_left h0
    have hBsq : (B₀ : ℂ) ^ 2 * ν = 0 := by rw [hlam_eq] at hcub; linear_combination -hcub
    have hB0 : (B₀ : ℂ) = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hBsq).resolve_right hνc)
    ext i; rcases i with i | i <;> fin_cases i <;>
      simp [hlam_eq, hB0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        uhM_apply, uhM₁₁_apply, uhM₁₂_apply, uhM₂₁_apply, uhM₂₂_apply]
  · ext i; rcases i with i | i <;> fin_cases i
    · simp [h0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        uhM_apply, uhM₁₁_apply, uhM₁₂_apply]
    · simp [h0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        uhM_apply, uhM₂₁_apply, uhM₂₂_apply]
      field_simp [h0]; linear_combination -hcub
    · simp [h0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        uhM_apply, uhM₂₁_apply, uhM₂₂_apply]
      field_simp [h0]; ring
    · simp [h0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        uhM_apply, uhM₂₁_apply, uhM₂₂_apply]

/-- When `B₀ ≠ 0` and `ν ≠ 0`, the rational eigenvector `uhPaperEigenvec B₀ ν lam` coincides
identically with `uhEigenvec B₀ ν lam` at every root `lam` of `uhCubicPoly B₀ ν`. -/
theorem uhPaperEigenvec_eq_uhEigenvec {B₀ ν : ℝ} {lam : ℂ}
    (hB₀ : B₀ ≠ 0) (hν : ν ≠ 0) (hlam : aeval lam (uhCubicPoly B₀ ν) = 0) :
    uhPaperEigenvec B₀ ν lam = uhEigenvec B₀ ν lam := by
  have hcub := (uhCubicPoly_complex_eq_zero_iff B₀ ν lam).mp hlam
  have hprod := mul_uhCubic_denom_eq_neg_nu hlam
  have hB₀c : (B₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB₀
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  have hden_ne : (lam + ν) ^ 2 + 1 + (B₀ : ℂ) ^ 2 ≠ 0 :=
    left_ne_zero_of_mul (by rw [hprod]; exact neg_ne_zero.mpr hνc)
  have hadd_ne : lam + (ν : ℂ) ≠ 0 := fun h0 ↦ by
    have hlam_eq : lam = -(ν : ℂ) := eq_neg_of_add_eq_zero_left h0
    have hBsq : (B₀ : ℂ) ^ 2 * ν = 0 := by rw [hlam_eq] at hcub; linear_combination -hcub
    exact hB₀c (sq_eq_zero_iff.mp ((mul_eq_zero.mp hBsq).resolve_right hνc))
  ext i; rcases i with i | i <;> fin_cases i
  · simp only [uhPaperEigenvec_apply, uhEigenvec_apply, ite_eq_right hadd_ne, hprod]
    exact div_self (neg_ne_zero.mpr hνc)
  · simp only [uhPaperEigenvec_apply, uhEigenvec_apply, ite_eq_right hadd_ne, ← hprod]
    exact mul_div_cancel_left₀ lam hden_ne
  · simp only [uhPaperEigenvec_apply, uhEigenvec_apply, ite_eq_right hadd_ne]
    rw [div_eq_div_iff (mul_ne_zero hB₀c hden_ne) hadd_ne]
    linear_combination -hcub - (B₀ : ℂ) ^ 2 * hprod
  · simp [hadd_ne]

/-- For `B₀ ≠ 0` and `ν ≠ 0`, `uhPaperEigenvec B₀ ν lam` is a nonzero eigenvector of
`uhMComplex B₀ ν` with eigenvalue `lam` at every root of `uhCubicPoly B₀ ν`. -/
theorem uhMComplex_mulVec_uhPaperEigenvec {B₀ ν : ℝ} {lam : ℂ}
    (hB₀ : B₀ ≠ 0) (hν : ν ≠ 0) (hlam : aeval lam (uhCubicPoly B₀ ν) = 0) :
    uhPaperEigenvec B₀ ν lam ≠ 0 ∧
      uhMComplex B₀ ν *ᵥ uhPaperEigenvec B₀ ν lam = lam • uhPaperEigenvec B₀ ν lam := by
  rw [uhPaperEigenvec_eq_uhEigenvec hB₀ hν hlam]
  exact ⟨uhEigenvec_ne_zero B₀ ν lam, uhMComplex_mulVec_uhEigenvec hν hlam⟩

/-- At `B₀ = 0`, `(B₀, ν) = (0, 1)` and `lam = -1` satisfy `aeval (-1) (uhCubicPoly 0 1) = 0`,
yet `uhPaperEigenvec 0 1 (-1)` fails to be an eigenvector of `uhMComplex 0 1`. -/
theorem uhPaperEigenvec_not_eigenvector_at_B₀_zero :
    aeval (-1 : ℂ) (uhCubicPoly 0 1) = 0 ∧ uhPaperEigenvec 0 1 (-1) (Sum.inr 1) = 0 ∧
      uhMComplex 0 1 *ᵥ uhPaperEigenvec 0 1 (-1) ≠ (-1 : ℂ) • uhPaperEigenvec 0 1 (-1) := by
  refine ⟨by rw [uhCubicPoly_complex_eq_zero_iff]; norm_num, by simp, fun h ↦ ?_⟩
  have h0 := congrFun h (Sum.inr 0)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, uhM_apply, uhM₂₁_apply, uhM₂₂_apply] at h0

/-- At `ν = 0`, `(B₀, ν) = (1, 0)` and `lam = I * √2` satisfy
`aeval (I * √2) (uhCubicPoly 1 0) = 0`, yet `uhPaperEigenvec 1 0 (I * √2)` fails to be an
eigenvector of `uhMComplex 1 0`. -/
theorem uhPaperEigenvec_not_eigenvector_at_nu_zero :
    aeval (Complex.I * Real.sqrt 2) (uhCubicPoly 1 0) = 0 ∧
      uhMComplex 1 0 *ᵥ uhPaperEigenvec 1 0 (Complex.I * Real.sqrt 2) ≠
        (Complex.I * Real.sqrt 2) • uhPaperEigenvec 1 0 (Complex.I * Real.sqrt 2) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hden : (Complex.I * (Real.sqrt 2 : ℂ)) ^ 2 + 1 + 1 = 0 := by
    rw [mul_pow, Complex.I_sq, hsq]; ring
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [uhCubicPoly_complex_eq_zero_iff]; push_cast
    linear_combination (Complex.I * (Real.sqrt 2 : ℂ)) * hden
  · have h0 := congrFun h (Sum.inr 0)
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_three, uhMComplex_apply, uhM_apply,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, uhM₂₁_apply, uhM₂₂_apply, uhPaperEigenvec_apply,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
      one_pow, add_zero, mul_zero, zero_mul, mul_one] at h0
    rw [hden, div_zero] at h0; norm_num at h0

end Eigenvectors

/-! ### 2. Matrix Exponential Action on Complex Eigenvectors -/

section ExpAction

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private noncomputable def evalMatrixCLM' {p q : Type*} (i : p) (j : q) :
    Matrix p q ℝ →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private lemma hasDerivAt_exp_smul_right_entry {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℝ) (i j : p) (θ : ℝ) :
    HasDerivAt (fun τ ↦ NormedSpace.exp (τ • M) i j) ((NormedSpace.exp (θ • M) * M) i j) θ := by
  have hprop := TauCeti.hasDerivAt_linearPropagator_left (p := fun _ : ℝ ↦ M) continuous_const θ 0
  simp only [TauCeti.linearPropagator_const, sub_zero] at hprop
  have hcomm : M * NormedSpace.exp (θ • M) = NormedSpace.exp (θ • M) * M :=
    (((Commute.refl M).smul_left θ).exp_left).symm
  exact (evalMatrixCLM' i j).hasFDerivAt.comp_hasDerivAt θ (hprop.congr_deriv hcomm)

/-- Action of the complexified matrix exponential `(NormedSpace.exp (θ • uhM B₀ ν)).map ...` on
any complex eigenvector `v` of `uhMComplex B₀ ν`: `exp(θ M) v = exp(θ lam) • v`. -/
theorem exp_uhM_map_mulVec_of_eigenvector {B₀ ν : ℝ} {lam : ℂ} {v : Fin 1 ⊕ Fin 3 → ℂ}
    (hv : uhMComplex B₀ ν *ᵥ v = lam • v) (θ : ℝ) :
    (NormedSpace.exp (θ • uhM B₀ ν)).map (algebraMap ℝ ℂ) *ᵥ v =
      Complex.exp ((θ : ℂ) * lam) • v := by
  let E : ℝ → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ :=
    fun τ ↦ (NormedSpace.exp (τ • uhM B₀ ν)).map (algebraMap ℝ ℂ)
  ext i
  have hE_deriv : ∀ τ : ℝ, HasDerivAt (fun s ↦ (E s *ᵥ v) i) (lam * (E τ *ᵥ v) i) τ := fun τ ↦ by
    have hent : ∀ j : Fin 1 ⊕ Fin 3, HasDerivAt (fun s ↦ E s i j * v j)
        (((E τ * uhMComplex B₀ ν) i j) * v j) τ := fun j ↦ by
      have hc : HasDerivAt (fun s ↦ (NormedSpace.exp (s • uhM B₀ ν) i j : ℂ))
          (((NormedSpace.exp (τ • uhM B₀ ν) * uhM B₀ ν) i j : ℝ) : ℂ) τ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ
          (hasDerivAt_exp_smul_right_entry (uhM B₀ ν) i j τ)
      exact (hc.mul_const (v j)).congr_deriv (by simp [E, Matrix.mul_apply])
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hent j).congr_deriv ?_
    have hmul : (∑ j, (E τ * uhMComplex B₀ ν) i j * v j) = ((E τ * uhMComplex B₀ ν) *ᵥ v) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [hmul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  let g : ℝ → ℂ := fun τ ↦ Complex.exp (-(τ : ℂ) * lam) * (E τ *ᵥ v) i
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g 0 τ := fun τ ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * lam) (-lam) τ :=
      (hc.neg.mul_const lam).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * lam))
        (Complex.exp (-(τ : ℂ) * lam) * (-lam)) τ :=
      (((Complex.hasDerivAt_exp (-(τ : ℂ) * lam)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        τ hlin).congr_deriv (by simp [mul_comm])
    exact (hexp.mul (hE_deriv τ)).congr_deriv (by ring)
  have hconst : g θ = v i := by
    have h0 := is_const_of_deriv_eq_zero (fun τ ↦ (hg_deriv τ).differentiableAt)
      (fun τ ↦ (hg_deriv τ).deriv) θ 0
    simpa [g, E, NormedSpace.exp_zero, Matrix.map_one] using h0
  calc (E θ *ᵥ v) i
      = Complex.exp ((θ : ℂ) * lam) * (Complex.exp (-(θ : ℂ) * lam) * (E θ *ᵥ v) i) := by
        rw [← mul_assoc, ← Complex.exp_add, show (θ : ℂ) * lam + -(θ : ℂ) * lam = 0 by ring,
          Complex.exp_zero, one_mul]
    _ = Complex.exp ((θ : ℂ) * lam) * v i := by
        rw [show Complex.exp (-(θ : ℂ) * lam) * (E θ *ᵥ v) i = v i from hconst]

end ExpAction

/-! ### 3. Four-Mode Spectral Basis and Exponential Modal Expansion -/

section ModalExpansion

/-- Indexed 4-tuple of eigenvalues `(0, uhRealRoot B₀ ν, uhComplexPlus B₀ ν, uhComplexMinus B₀ ν)`
of `uhMComplex B₀ ν`. -/
noncomputable def uhEigenval (B₀ ν : ℝ) : Fin 4 → ℂ
  | 0 => 0 | 1 => (uhRealRoot B₀ ν : ℂ) | 2 => uhComplexPlus B₀ ν | 3 => uhComplexMinus B₀ ν

/-- Definitional expansion of `uhEigenval`. -/
theorem uhEigenval_def (B₀ ν : ℝ) : uhEigenval B₀ ν = fun
    | 0 => 0 | 1 => (uhRealRoot B₀ ν : ℂ)
    | 2 => uhComplexPlus B₀ ν | 3 => uhComplexMinus B₀ ν := by rfl

/-- Pointwise evaluation of `uhEigenval`. -/
@[simp, grind =] theorem uhEigenval_apply (B₀ ν : ℝ) (k : Fin 4) :
    uhEigenval B₀ ν k = match k with
      | 0 => 0 | 1 => (uhRealRoot B₀ ν : ℂ)
      | 2 => uhComplexPlus B₀ ν | 3 => uhComplexMinus B₀ ν := by rfl

/-- Indexed 4-tuple of unified complex eigenvectors associated to `uhEigenval B₀ ν`. -/
noncomputable def uhEigenmode (B₀ ν : ℝ) : Fin 4 → Fin 1 ⊕ Fin 3 → ℂ
  | 0 => uhEigenvecZero | 1 => uhEigenvec B₀ ν (uhRealRoot B₀ ν)
  | 2 => uhEigenvec B₀ ν (uhComplexPlus B₀ ν) | 3 => uhEigenvec B₀ ν (uhComplexMinus B₀ ν)

/-- Definitional expansion of `uhEigenmode`. -/
theorem uhEigenmode_def (B₀ ν : ℝ) : uhEigenmode B₀ ν = fun
    | 0 => uhEigenvecZero | 1 => uhEigenvec B₀ ν (uhRealRoot B₀ ν)
    | 2 => uhEigenvec B₀ ν (uhComplexPlus B₀ ν)
    | 3 => uhEigenvec B₀ ν (uhComplexMinus B₀ ν) := by rfl

/-- Pointwise evaluation of `uhEigenmode`. -/
@[simp, grind =] theorem uhEigenmode_apply (B₀ ν : ℝ) (k : Fin 4) :
    uhEigenmode B₀ ν k = match k with
      | 0 => uhEigenvecZero | 1 => uhEigenvec B₀ ν (uhRealRoot B₀ ν)
      | 2 => uhEigenvec B₀ ν (uhComplexPlus B₀ ν)
      | 3 => uhEigenvec B₀ ν (uhComplexMinus B₀ ν) := by rfl

/-- Indexed 4-tuple using the rational eigenvector candidate `uhPaperEigenvec` for the three
nonzero modes. -/
noncomputable def uhPaperEigenmode (B₀ ν : ℝ) : Fin 4 → Fin 1 ⊕ Fin 3 → ℂ
  | 0 => uhEigenvecZero | 1 => uhPaperEigenvec B₀ ν (uhRealRoot B₀ ν)
  | 2 => uhPaperEigenvec B₀ ν (uhComplexPlus B₀ ν)
  | 3 => uhPaperEigenvec B₀ ν (uhComplexMinus B₀ ν)

/-- Definitional expansion of `uhPaperEigenmode`. -/
theorem uhPaperEigenmode_def (B₀ ν : ℝ) : uhPaperEigenmode B₀ ν = fun
    | 0 => uhEigenvecZero | 1 => uhPaperEigenvec B₀ ν (uhRealRoot B₀ ν)
    | 2 => uhPaperEigenvec B₀ ν (uhComplexPlus B₀ ν)
    | 3 => uhPaperEigenvec B₀ ν (uhComplexMinus B₀ ν) := by rfl

/-- Pointwise evaluation of `uhPaperEigenmode`. -/
@[simp, grind =] theorem uhPaperEigenmode_apply (B₀ ν : ℝ) (k : Fin 4) :
    uhPaperEigenmode B₀ ν k = match k with
      | 0 => uhEigenvecZero | 1 => uhPaperEigenvec B₀ ν (uhRealRoot B₀ ν)
      | 2 => uhPaperEigenvec B₀ ν (uhComplexPlus B₀ ν)
      | 3 => uhPaperEigenvec B₀ ν (uhComplexMinus B₀ ν) := by rfl

/-- When `B₀ ≠ 0` and `ν ≠ 0`, `uhPaperEigenmode B₀ ν` equals `uhEigenmode B₀ ν`. -/
theorem uhPaperEigenmode_eq_uhEigenmode {B₀ ν : ℝ} (hB₀ : B₀ ≠ 0) (hν : ν ≠ 0) :
    uhPaperEigenmode B₀ ν = uhEigenmode B₀ ν := by
  ext k : 1; fin_cases k
  · rfl
  · exact uhPaperEigenvec_eq_uhEigenvec hB₀ hν (aeval_uhCubicPoly_uhRealRoot B₀ ν)
  · exact uhPaperEigenvec_eq_uhEigenvec hB₀ hν (aeval_uhCubicPoly_uhComplexPlus B₀ ν)
  · exact uhPaperEigenvec_eq_uhEigenvec hB₀ hν (aeval_uhCubicPoly_uhComplexMinus B₀ ν)

/-- Each `uhEigenmode B₀ ν k` is nonzero. -/
theorem uhEigenmode_ne_zero (B₀ ν : ℝ) (k : Fin 4) : uhEigenmode B₀ ν k ≠ 0 := by
  fin_cases k <;> dsimp only
  · exact uhEigenvecZero_ne_zero
  · exact uhEigenvec_ne_zero B₀ ν _
  · exact uhEigenvec_ne_zero B₀ ν _
  · exact uhEigenvec_ne_zero B₀ ν _

/-- When `ν ≠ 0`, each `uhEigenmode B₀ ν k` is an eigenvector of `uhMComplex B₀ ν` with
eigenvalue `uhEigenval B₀ ν k`. -/
theorem uhMComplex_mulVec_uhEigenmode {B₀ ν : ℝ} (hν : ν ≠ 0) (k : Fin 4) :
    uhMComplex B₀ ν *ᵥ uhEigenmode B₀ ν k = uhEigenval B₀ ν k • uhEigenmode B₀ ν k := by
  fin_cases k <;> dsimp only
  · simp
  · exact uhMComplex_mulVec_uhEigenvec hν (aeval_uhCubicPoly_uhRealRoot B₀ ν)
  · exact uhMComplex_mulVec_uhEigenvec hν (aeval_uhCubicPoly_uhComplexPlus B₀ ν)
  · exact uhMComplex_mulVec_uhEigenvec hν (aeval_uhCubicPoly_uhComplexMinus B₀ ν)

/-- `Module.End.HasEigenvector` packaging of `(uhEigenval B₀ ν k, uhEigenmode B₀ ν k)` for
`Matrix.toLin' (uhMComplex B₀ ν)` whenever `ν ≠ 0`. -/
theorem hasEigenvector_uhEigenmode {B₀ ν : ℝ} (hν : ν ≠ 0) (k : Fin 4) :
    Module.End.HasEigenvector (Matrix.toLin' (uhMComplex B₀ ν))
      (uhEigenval B₀ ν k) (uhEigenmode B₀ ν k) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact ⟨uhMComplex_mulVec_uhEigenmode hν k, uhEigenmode_ne_zero B₀ ν k⟩

/-- When `ν ≠ 0` and `uhK B₀ ν ≠ 0`, the four eigenvalues `uhEigenval B₀ ν` are pairwise
distinct. -/
theorem injective_uhEigenval {B₀ ν : ℝ} (hν : ν ≠ 0) (hK : uhK B₀ ν ≠ 0) :
    Function.Injective (uhEigenval B₀ ν) := by
  have hroot_ne_zero : ∀ z : ℂ, aeval z (uhCubicPoly B₀ ν) = 0 → z ≠ 0 := fun z hz h0 ↦ by
    rw [h0, uhCubicPoly_complex_eq_zero_iff] at hz
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_add] at hz
    exact hν (Complex.ofReal_eq_zero.mp hz)
  have h10 : (uhRealRoot B₀ ν : ℂ) ≠ 0 := hroot_ne_zero _ (aeval_uhCubicPoly_uhRealRoot B₀ ν)
  have h20 : uhComplexPlus B₀ ν ≠ 0 := hroot_ne_zero _ (aeval_uhCubicPoly_uhComplexPlus B₀ ν)
  have h30 : uhComplexMinus B₀ ν ≠ 0 := hroot_ne_zero _ (aeval_uhCubicPoly_uhComplexMinus B₀ ν)
  rcases lt_or_gt_of_ne hK with hKneg | hKpos
  · obtain ⟨hpm, hmr, _, _⟩ := three_real_roots_ordered_of_uhK_neg hKneg
    have h12 : (uhRealRoot B₀ ν : ℂ) ≠ uhComplexPlus B₀ ν := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith
    have h13 : (uhRealRoot B₀ ν : ℂ) ≠ uhComplexMinus B₀ ν := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith
    have h23 : uhComplexPlus B₀ ν ≠ uhComplexMinus B₀ ν := fun h ↦ by
      linarith [congrArg Complex.re h]
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [uhEigenval] at hij <;> tauto
  · have him_pos : 0 < (uhComplexPlus B₀ ν).im := im_uhComplexPlus_pos_of_uhK_pos hKpos
    have him_neg : (uhComplexMinus B₀ ν).im < 0 := by
      rw [uhComplexMinus_eq_star_of_uhK_nonneg hKpos.le, Complex.star_def, Complex.conj_im]
      linarith
    have h12 : (uhRealRoot B₀ ν : ℂ) ≠ uhComplexPlus B₀ ν := fun h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith
    have h13 : (uhRealRoot B₀ ν : ℂ) ≠ uhComplexMinus B₀ ν := fun h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith
    have h23 : uhComplexPlus B₀ ν ≠ uhComplexMinus B₀ ν := fun h ↦ by
      linarith [congrArg Complex.im h]
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [uhEigenval] at hij <;> tauto

/-- Linear independence of the four eigenmodes `uhEigenmode B₀ ν` over `ℂ` whenever `ν ≠ 0` and
`uhK B₀ ν ≠ 0`. -/
theorem linearIndependent_uhEigenmode {B₀ ν : ℝ} (hν : ν ≠ 0) (hK : uhK B₀ ν ≠ 0) :
    LinearIndependent ℂ (uhEigenmode B₀ ν) :=
  Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (uhMComplex B₀ ν))
    (uhEigenval B₀ ν) (injective_uhEigenval hν hK) (uhEigenmode B₀ ν)
    (hasEigenvector_uhEigenmode hν)

/-- When `ν ≠ 0` and `uhK B₀ ν ≠ 0`, linear combination against `uhEigenmode B₀ ν` defines a
bijection `(Fin 4 → ℂ) → (Fin 1 ⊕ Fin 3 → ℂ)`. -/
theorem bijective_uhEigenmode_sum {B₀ ν : ℝ} (hν : ν ≠ 0) (hK : uhK B₀ ν ≠ 0) :
    Function.Bijective (fun C : Fin 4 → ℂ ↦ ∑ k : Fin 4, C k • uhEigenmode B₀ ν k) := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℂ (Fin 1 ⊕ Fin 3 → ℂ) := by
    rw [Module.finrank_pi]; decide
  let b : Module.Basis (Fin 4) ℂ (Fin 1 ⊕ Fin 3 → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_uhEigenmode hν hK) hcard
  have hb : (⇑b : Fin 4 → Fin 1 ⊕ Fin 3 → ℂ) = uhEigenmode B₀ ν :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have heq : (fun C : Fin 4 → ℂ ↦ ∑ k : Fin 4, C k • uhEigenmode B₀ ν k) = ⇑b.equivFun.symm := by
    ext C i; rw [b.equivFun_symm_apply, hb]
  rw [heq]; exact b.equivFun.symm.bijective

/-- Unique solvability of the initial-condition linear system `W(0) = ∑_{k=1}^4 C_k v_k` when
`ν ≠ 0` and `uhK B₀ ν ≠ 0`. -/
theorem existsUnique_uhEigenmode_init {B₀ ν : ℝ} (hν : ν ≠ 0) (hK : uhK B₀ ν ≠ 0)
    (q₁₀ q₂₀ s₀ : ℝ) :
    ∃! C : Fin 4 → ℂ, (∑ k : Fin 4, C k • uhEigenmode B₀ ν k) =
      fun i ↦ (uhY B₀ ν q₁₀ q₂₀ s₀ 0 i 0 : ℂ) :=
  (bijective_uhEigenmode_sum hν hK).existsUnique _

/-- Exponential modal representation of the Radon linear Cauchy problem and its scalar component
`uhQ` whenever `ν ≠ 0` and `uhK B₀ ν ≠ 0`. -/
theorem existsUnique_uhEigenmode_expansion {B₀ ν : ℝ} (hν : ν ≠ 0) (hK : uhK B₀ ν ≠ 0)
    (q₁₀ q₂₀ s₀ : ℝ) :
    ∃! C : Fin 4 → ℂ,
      (∑ k : Fin 4, C k • uhEigenmode B₀ ν k) = (fun i ↦ (uhY B₀ ν q₁₀ q₂₀ s₀ 0 i 0 : ℂ)) ∧
        (∀ θ : ℝ, ∀ i : Fin 1 ⊕ Fin 3, (uhY B₀ ν q₁₀ q₂₀ s₀ θ i 0 : ℂ) =
          ∑ k : Fin 4, C k * uhEigenmode B₀ ν k i * Complex.exp ((θ : ℂ) * uhEigenval B₀ ν k)) ∧
        (∀ θ : ℝ, (uhQ B₀ ν q₁₀ q₂₀ s₀ θ : ℂ) =
          ∑ k : Fin 4, C k * uhEigenmode B₀ ν k (Sum.inl 0) *
            Complex.exp ((θ : ℂ) * uhEigenval B₀ ν k)) := by
  obtain ⟨C, hC0, hCuniq⟩ := existsUnique_uhEigenmode_init hν hK q₁₀ q₂₀ s₀
  have hY : ∀ θ : ℝ, ∀ i : Fin 1 ⊕ Fin 3, (uhY B₀ ν q₁₀ q₂₀ s₀ θ i 0 : ℂ) =
      ∑ k : Fin 4, C k * uhEigenmode B₀ ν k i * Complex.exp ((θ : ℂ) * uhEigenval B₀ ν k) := by
    intro θ i
    let E : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ :=
      (NormedSpace.exp (θ • uhM B₀ ν)).map (algebraMap ℝ ℂ)
    have hy : uhY B₀ ν q₁₀ q₂₀ s₀ θ = NormedSpace.exp (θ • uhM B₀ ν) * uhY B₀ ν q₁₀ q₂₀ s₀ 0 := by
      rw [uhY_zero, uhY_def]
    have hcast : (uhY B₀ ν q₁₀ q₂₀ s₀ θ i 0 : ℂ) =
        (E *ᵥ fun j ↦ (uhY B₀ ν q₁₀ q₂₀ s₀ 0 j 0 : ℂ)) i := by
      rw [hy]; simp [E, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hlin : E *ᵥ (∑ k : Fin 4, C k • uhEigenmode B₀ ν k) =
        ∑ k : Fin 4, C k • (E *ᵥ uhEigenmode B₀ ν k) := by
      simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [hcast, ← hC0, hlin]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [exp_uhM_map_mulVec_of_eigenvector (uhMComplex_mulVec_uhEigenmode hν k) θ,
      Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨C, ⟨hC0, hY, fun θ ↦ by rw [uhQ_def]; exact hY θ (Sum.inl 0)⟩,
    fun C' hC' ↦ hCuniq C' hC'.1⟩

/-- Specialization of the exponential modal representation to the rational eigenvectors
`uhPaperEigenmode B₀ ν` when `B₀ ≠ 0`, `ν ≠ 0`, and `uhK B₀ ν ≠ 0`. -/
theorem existsUnique_uhPaperEigenvec_expansion {B₀ ν : ℝ}
    (hB₀ : B₀ ≠ 0) (hν : ν ≠ 0) (hK : uhK B₀ ν ≠ 0) (q₁₀ q₂₀ s₀ : ℝ) :
    ∃! C : Fin 4 → ℂ,
      (∑ k : Fin 4, C k • uhPaperEigenmode B₀ ν k) = (fun i ↦ (uhY B₀ ν q₁₀ q₂₀ s₀ 0 i 0 : ℂ)) ∧
        (∀ θ : ℝ, ∀ i : Fin 1 ⊕ Fin 3, (uhY B₀ ν q₁₀ q₂₀ s₀ θ i 0 : ℂ) =
          ∑ k : Fin 4, C k * uhPaperEigenmode B₀ ν k i *
            Complex.exp ((θ : ℂ) * uhEigenval B₀ ν k)) ∧
        (∀ θ : ℝ, (uhQ B₀ ν q₁₀ q₂₀ s₀ θ : ℂ) =
          ∑ k : Fin 4, C k * uhPaperEigenmode B₀ ν k (Sum.inl 0) *
            Complex.exp ((θ : ℂ) * uhEigenval B₀ ν k)) := by
  rw [uhPaperEigenmode_eq_uhEigenmode hB₀ hν]
  exact existsUnique_uhEigenmode_expansion hν hK q₁₀ q₂₀ s₀

end ModalExpansion

/-! ### 4. Jordan Defect Counterexample at `(B₀, ν) = (0, 2)` and Non-Vacuity Witnesses -/

section CounterexampleAndWitnesses

/-- At `(B₀, ν) = (0, 2)` (`ν = 2 > 0`), the cubic discriminant `uhK 0 2` vanishes. -/
theorem uhK_zero_two : uhK 0 2 = 0 := by rw [uhK_zero_left]; norm_num

/-- Complete complex root characterization for `(uhM 0 2).charpoly`: its roots are `0`, `-2`,
and the double root `-1`. -/
theorem aeval_uhM_zero_two_charpoly_iff (z : ℂ) :
    aeval z (uhM 0 2).charpoly = 0 ↔ z = 0 ∨ z = -2 ∨ z = -1 := by
  rw [aeval_uhM_charpoly_iff, uhCubicPoly_complex_eq_zero_iff]
  have hfac : z ^ 3 + 2 * ((2 : ℝ) : ℂ) * z ^ 2 +
      (1 + ((0 : ℝ) : ℂ) ^ 2 + ((2 : ℝ) : ℂ) ^ 2) * z + ((2 : ℝ) : ℂ) =
      (z + 2) * (z + 1) ^ 2 := by push_cast; ring
  rw [hfac, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
    add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg]

/-- Every complex vector `u` satisfying `uhMComplex 0 2 *ᵥ u = μ • u` lies in the proper
hyperplane `u (Sum.inr 0) + u (Sum.inr 2) = 0`. -/
theorem uhMComplex_zero_two_eigenvector_hyperplane {μ : ℂ} {u : Fin 1 ⊕ Fin 3 → ℂ}
    (hu : uhMComplex 0 2 *ᵥ u = μ • u) : u (Sum.inr 0) + u (Sum.inr 2) = 0 := by
  have h0 := congrFun hu (Sum.inr 0); have h2 := congrFun hu (Sum.inr 2)
  simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_three, uhMComplex_apply, uhM_apply,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, uhM₂₁_apply, uhM₂₂_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one, zero_mul,
    neg_zero, add_zero, one_mul, zero_add] at h0 h2
  have hsq : (μ + 1) ^ 2 * u (Sum.inr 2) = 0 := by linear_combination -h0 - (μ + 2) * h2
  rcases mul_eq_zero.mp hsq with hμ | hu2
  · rw [eq_neg_of_add_eq_zero_left ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hμ)] at h2
    linear_combination h2
  · rw [hu2, mul_zero] at h2; rw [h2, hu2, add_zero]

/-- At `(B₀, ν) = (0, 2)` and `(q₁₀, q₂₀, s₀) = (0, 0, 1)`, the initial-value linear system
`W(0) = ∑_{k=1}^4 C_k v_k` admits no solution for any four eigenvectors of `uhMComplex 0 2`. -/
theorem uhM_zero_two_no_eigenmode_init :
    ¬ ∃ (lam : Fin 4 → ℂ) (v : Fin 4 → Fin 1 ⊕ Fin 3 → ℂ) (C : Fin 4 → ℂ),
      (∀ k : Fin 4, uhMComplex 0 2 *ᵥ v k = lam k • v k) ∧
      (∑ k : Fin 4, C k • v k) = fun i ↦ (uhY 0 2 0 0 1 0 i 0 : ℂ) := by
  rintro ⟨lam, v, C, hv, hsum⟩
  have h0 := congrFun hsum (Sum.inr 0); have h2 := congrFun hsum (Sum.inr 2)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, uhY_zero, Matrix.fromRows_apply_inr,
    uhRiccatiVec_apply, Complex.ofReal_zero, Complex.ofReal_one] at h0 h2
  have hzero : (∑ k : Fin 4, C k * v k (Sum.inr 0)) +
      (∑ k : Fin 4, C k * v k (Sum.inr 2)) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← mul_add, uhMComplex_zero_two_eigenvector_hyperplane (hv k), mul_zero]
  rw [h0, h2, zero_add] at hzero; exact one_ne_zero hzero

/-- `uhMComplex 0 2` is not diagonalizable over `ℂ`: no four eigenvectors span `ℂ⁴`. -/
theorem uhM_zero_two_not_diagonalizable :
    ¬ ∃ (lam : Fin 4 → ℂ) (v : Fin 4 → Fin 1 ⊕ Fin 3 → ℂ),
      (∀ k : Fin 4, uhMComplex 0 2 *ᵥ v k = lam k • v k) ∧
      Function.Surjective (fun C : Fin 4 → ℂ ↦ ∑ k : Fin 4, C k • v k) := by
  rintro ⟨lam, v, hv, hsurj⟩
  obtain ⟨C, hC⟩ := hsurj (fun i ↦ (uhY 0 2 0 0 1 0 i 0 : ℂ))
  exact uhM_zero_two_no_eigenmode_init ⟨lam, v, C, hv, hC⟩

/-- Explicit secular Jordan solution `uhQ 0 2 0 0 1 θ = (1 + θ) * exp(-θ)` at `(B₀, ν) = (0, 2)`
and `(q₁₀, q₂₀, s₀) = (0, 0, 1)`. -/
theorem uhQ_zero_two_secular (θ : ℝ) : uhQ 0 2 0 0 1 θ = (1 + θ) * Real.exp (-θ) := by
  have hexp : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ :=
    fun τ ↦ ((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_id' τ).neg).congr_deriv (by ring)
  have hchar : (-(θ * Real.exp (-θ)), (0 : ℝ), (1 + θ) * Real.exp (-θ)) =
      uhCharState 0 2 0 0 1 θ :=
    eq_uhCharState_of_hasDerivWithinAt (v₁ := fun τ ↦ -(τ * Real.exp (-τ))) (v₂ := fun _ ↦ 0)
      (e := fun τ ↦ (1 + τ) * Real.exp (-τ)) Set.ordConnected_univ (Set.mem_univ 0)
      (by simp) rfl (by simp)
      (fun τ _ ↦ (((hasDerivAt_id' τ).mul (hexp τ)).neg.congr_deriv (by ring)).hasDerivWithinAt)
      (fun τ _ ↦ ((hasDerivAt_const τ (0 : ℝ)).congr_deriv (by ring)).hasDerivWithinAt)
      (fun τ _ ↦ ((((hasDerivAt_const τ (1 : ℝ)).fun_add (hasDerivAt_id' τ)).mul
        (hexp τ)).congr_deriv (by ring)).hasDerivWithinAt) (Set.mem_univ θ)
  rw [uhQ_eq_one_add_charState_sub, ← hchar]; ring

/-- At `(B₀, ν) = (0, 2)` (`ν = 2 > 0`, `uhK 0 2 = 0`) and `(q₁₀, q₂₀, s₀) = (0, 0, 1)`,
`uhQ 0 2 0 0 1` cannot be written as any finite pure exponential linear combination over the
eigenvalues of `uhM 0 2`. -/
theorem uhQ_zero_two_no_pure_exp_expansion {ι : Type*} [Fintype ι] :
    ¬ ∃ (lam C : ι → ℂ), (∀ k : ι, aeval (lam k) (uhM 0 2).charpoly = 0) ∧
      ∀ θ : ℝ, (uhQ 0 2 0 0 1 θ : ℂ) = ∑ k : ι, C k * Complex.exp ((θ : ℂ) * lam k) := by
  rintro ⟨lam, C, hlam, hQ⟩
  have hodd : ∀ (θ : ℝ) (k : ι),
      Complex.exp ((θ : ℂ) * (lam k + 1)) - Complex.exp (-(θ : ℂ) * (lam k + 1)) =
        (lam k + 1) * (Complex.exp (θ : ℂ) - Complex.exp (-(θ : ℂ))) := fun θ k ↦ by
    rcases (aeval_uhM_zero_two_charpoly_iff (lam k)).mp (hlam k) with h0 | h2 | h1
    · rw [h0]; simp
    · rw [h2, show (-2 : ℂ) + 1 = -1 by ring, mul_neg_one, neg_mul, mul_neg_one, neg_neg]; ring
    · rw [h1]; simp
  let F : ℝ → ℂ := fun θ ↦ ∑ k : ι, C k * Complex.exp ((θ : ℂ) * (lam k + 1))
  have hF_eq : ∀ θ : ℝ, F θ = 1 + (θ : ℂ) := fun θ ↦ by
    have h1 := congrArg (Complex.exp (θ : ℂ) * ·) (hQ θ)
    rw [uhQ_zero_two_secular θ, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_exp, Complex.ofReal_neg] at h1
    calc F θ = Complex.exp (θ : ℂ) * ∑ k : ι, C k * Complex.exp ((θ : ℂ) * lam k) := by
            simp only [F, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show (θ : ℂ) * (lam k + 1) = (θ : ℂ) + (θ : ℂ) * lam k by ring, Complex.exp_add]
            ring
      _ = (1 + (θ : ℂ)) * (Complex.exp (θ : ℂ) * Complex.exp (-(θ : ℂ))) := by
            linear_combination -h1
      _ = 1 + (θ : ℂ) := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  let A : ℂ := ∑ k : ι, C k * (lam k + 1)
  have hdiff : ∀ θ : ℝ, 2 * (θ : ℂ) = A * (Complex.exp (θ : ℂ) - Complex.exp (-(θ : ℂ))) :=
    fun θ ↦ by
      calc 2 * (θ : ℂ) = F θ - F (-θ) := by rw [hF_eq θ, hF_eq (-θ)]; push_cast; ring
        _ = ∑ k : ι, C k *
              (Complex.exp ((θ : ℂ) * (lam k + 1)) - Complex.exp (-(θ : ℂ) * (lam k + 1))) := by
            simp only [F, ← Finset.sum_sub_distrib, ← mul_sub, Complex.ofReal_neg]
        _ = A * (Complex.exp (θ : ℂ) - Complex.exp (-(θ : ℂ))) := by
            simp only [hodd θ, ← mul_assoc, ← Finset.sum_mul, A]
  have h1 := hdiff 1; have h2 := hdiff 2
  have hfac : Complex.exp ((2 : ℝ) : ℂ) - Complex.exp (-((2 : ℝ) : ℂ)) =
      (Complex.exp ((1 : ℝ) : ℂ) - Complex.exp (-((1 : ℝ) : ℂ))) *
        (Complex.exp ((1 : ℝ) : ℂ) + Complex.exp (-((1 : ℝ) : ℂ))) := by
    have hp : Complex.exp ((1 : ℝ) : ℂ) * Complex.exp ((1 : ℝ) : ℂ) =
        Complex.exp ((2 : ℝ) : ℂ) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hn : Complex.exp (-((1 : ℝ) : ℂ)) * Complex.exp (-((1 : ℝ) : ℂ)) =
        Complex.exp (-((2 : ℝ) : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -hp + hn
  have hsum_c : Complex.exp ((1 : ℝ) : ℂ) + Complex.exp (-((1 : ℝ) : ℂ)) = 2 := by
    rw [hfac, ← mul_assoc, ← h1, Complex.ofReal_ofNat, Complex.ofReal_one] at h2
    linear_combination -(1 / 2 : ℂ) * h2
  have hsum_r : Real.exp 1 + Real.exp (-1) = 2 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp] at hsum_c
    exact_mod_cast hsum_c
  have hprod_r : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hgt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  nlinarith [sq_pos_of_pos (sub_pos.mpr hgt)]

/-- Concrete joint non-vacuity witness at `(B₀, ν) = (1, 1)` (`B₀ ≠ 0`, `0 < ν`, `uhK 1 1 > 0`,
underdamped conjugate-pair regime) instantiating `existsUnique_uhPaperEigenvec_expansion`. -/
theorem uhEigenmode_witness_one_one (q₁₀ q₂₀ s₀ : ℝ) :
    0 < (1 : ℝ) ∧ uhK 1 1 = 23 / 4 ∧
      ∃! C : Fin 4 → ℂ,
        (∑ k : Fin 4, C k • uhPaperEigenmode 1 1 k) = (fun i ↦ (uhY 1 1 q₁₀ q₂₀ s₀ 0 i 0 : ℂ)) ∧
          (∀ θ : ℝ, ∀ i : Fin 1 ⊕ Fin 3, (uhY 1 1 q₁₀ q₂₀ s₀ θ i 0 : ℂ) =
            ∑ k : Fin 4, C k * uhPaperEigenmode 1 1 k i *
              Complex.exp ((θ : ℂ) * uhEigenval 1 1 k)) ∧
          (∀ θ : ℝ, (uhQ 1 1 q₁₀ q₂₀ s₀ θ : ℂ) =
            ∑ k : Fin 4, C k * uhPaperEigenmode 1 1 k (Sum.inl 0) *
              Complex.exp ((θ : ℂ) * uhEigenval 1 1 k)) := by
  have hK : uhK 1 1 = 23 / 4 := by rw [uhK_def]; norm_num
  exact ⟨by norm_num, hK, existsUnique_uhPaperEigenvec_expansion
    one_ne_zero one_ne_zero (by rw [hK]; norm_num) q₁₀ q₂₀ s₀⟩

/-- Concrete joint non-vacuity witness at `(B₀, ν) = (0, 3)` (`B₀ = 0`, `0 < ν`, `uhK 0 3 < 0`,
overdamped three-real-roots regime) instantiating `existsUnique_uhEigenmode_expansion`. -/
theorem uhEigenmode_witness_zero_three (q₁₀ q₂₀ s₀ : ℝ) :
    0 < (3 : ℝ) ∧ uhK 0 3 = -5 / 4 ∧
      ∃! C : Fin 4 → ℂ,
        (∑ k : Fin 4, C k • uhEigenmode 0 3 k) = (fun i ↦ (uhY 0 3 q₁₀ q₂₀ s₀ 0 i 0 : ℂ)) ∧
          (∀ θ : ℝ, ∀ i : Fin 1 ⊕ Fin 3, (uhY 0 3 q₁₀ q₂₀ s₀ θ i 0 : ℂ) =
            ∑ k : Fin 4, C k * uhEigenmode 0 3 k i *
              Complex.exp ((θ : ℂ) * uhEigenval 0 3 k)) ∧
          (∀ θ : ℝ, (uhQ 0 3 q₁₀ q₂₀ s₀ θ : ℂ) =
            ∑ k : Fin 4, C k * uhEigenmode 0 3 k (Sum.inl 0) *
              Complex.exp ((θ : ℂ) * uhEigenval 0 3 k)) := by
  have hK : uhK 0 3 = -5 / 4 := by rw [uhK_zero_left]; norm_num
  exact ⟨by norm_num, hK, existsUnique_uhEigenmode_expansion
    (by norm_num) (by rw [hK]; norm_num) q₁₀ q₂₀ s₀⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2111_07826
