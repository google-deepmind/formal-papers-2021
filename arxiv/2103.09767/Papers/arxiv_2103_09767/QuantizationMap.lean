module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Jadczyk, "On the bundle of
   Clifford algebras over the space of quadratic forms", arXiv:2103.09767 (v4),
   https://arxiv.org/abs/2103.09767, DOI: https://doi.org/10.1007/s00006-022-01251-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2103_09767.SymbolMap

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Quantization Antisymmetrization Formula and Spacetime Benchmarks

This module formalizes the second half of Section 3.4 of Arkadiusz Jadczyk, *On the bundle of
Clifford algebras over the space of quadratic forms* (`arXiv:2103.09767v4`,
`main.tex`, lines 885–892), under standard Lean axioms:

1. **Factorial antisymmetrization formula for `q_Q` (`\label{prop:3c}`, `\label{eq:nfac}`,
   lines 886–892)**:
   `CliffordAlgebra.factorial_smul_quantizationMap` over any commutative ring with
   `Invertible (2 : R)`, and `CliffordAlgebra.factorial_smul_quantizationMapOfCharNeTwo` over any
   field with `ringChar K ≠ 2` (valid in all characteristics `≠ 2`, including positive odd
   characteristic), establishing
   `n! • q_Q(y₁ ∧ ⋯ ∧ yₙ) = ∑ σ, sign(σ) • y_{σ(1)} ⋯ y_{σ(n)}`.
2. **Minkowski spacetime `ℝ^{1,3}` and positive-characteristic benchmarks**:
   `QuadraticForm.minkowskiForm`, orthogonal frame volume preservation `σ_Q(e₀ e₁ e₂ e₃) ≠ 0`,
   non-orthogonality sharpness witness (`σ_Q(e₀(e₀ + e₁)) ≠ e₀ ∧ (e₀ + e₁)`), the `n = 2`
   quantization commutator, and an odd-characteristic (`ZMod 3`) non-vacuity check.

## Main declarations

- `CliffordAlgebra.factorial_smul_quantizationMap`,
  `CliffordAlgebra.two_nsmul_quantizationMap_ι_mul_ι`,
  `CliffordAlgebra.factorial_smul_quantizationMapOfCharNeTwo`,
  `CliffordAlgebra.two_nsmul_quantizationMapOfCharNeTwo_ι_mul_ι`.
- `QuadraticForm.minkowskiForm`, `CliffordAlgebra.symbolMap_minkowskiForm_basis_prod`,
  `CliffordAlgebra.symbolMap_minkowskiForm_nonortho_sharpness`,
  `CliffordAlgebra.two_nsmul_quantizationMap_minkowskiForm_ι_mul_ι`,
  `CliffordAlgebra.exists_oddChar_quantization_pair`.

## Source correspondence

- `\label{prop:3c}`, `\label{eq:nfac}` (lines 886–892):
  `CliffordAlgebra.factorial_smul_quantizationMap`,
  `CliffordAlgebra.factorial_smul_quantizationMapOfCharNeTwo`,
  `CliffordAlgebra.two_nsmul_quantizationMap_ι_mul_ι`,
  `CliffordAlgebra.two_nsmul_quantizationMapOfCharNeTwo_ι_mul_ι`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09767

open _root_.LinearMap (BilinForm)
open scoped Papers.arxiv_2103_09767.TensorAlgebra
open scoped Papers.arxiv_2103_09767.QuadraticForm
open scoped Papers.arxiv_2103_09767.LinearMap.BilinForm
open scoped Papers.arxiv_2103_09767.CliffordAlgebra

namespace CliffordAlgebra

open _root_.CliffordAlgebra

/-! ### 3. Antisymmetrization formula for `n! • q_Q(y₁ ∧ ⋯ ∧ yₙ)` -/

section QuantizationFactorial

section Helpers

private theorem prod_commute_right_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (a : M) (l₁ l₂ : List M) :
    (-1 : R) ^ l₁.length •
        ((l₁.map (CliffordAlgebra.ι Q)).prod * CliffordAlgebra.ι Q a *
          (l₂.map (CliffordAlgebra.ι Q)).prod) =
      CliffordAlgebra.ι Q a * ((l₁ ++ l₂).map (CliffordAlgebra.ι Q)).prod -
        ∑ r : Fin l₁.length,
          (-1 : R) ^ (r : ℕ) •
            QuadraticMap.polar Q a l₁[r] •
              (((l₁.eraseIdx (r : ℕ) ++ l₂).map (CliffordAlgebra.ι Q)).prod) := by
  induction l₁ with
  | nil => simp
  | cons u t ih =>
    have huv : CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q a =
        algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q a u) -
          CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q u := by
      have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) u a
      rw [QuadraticMap.polar_comm] at h
      exact eq_sub_of_add_eq h
    have hmul_head :
        (-1 : R) ^ (u :: t).length •
            (((u :: t).map (CliffordAlgebra.ι Q)).prod * CliffordAlgebra.ι Q a *
              (l₂.map (CliffordAlgebra.ι Q)).prod) =
          -(CliffordAlgebra.ι Q u *
            ((-1 : R) ^ t.length •
              ((t.map (CliffordAlgebra.ι Q)).prod * CliffordAlgebra.ι Q a *
                (l₂.map (CliffordAlgebra.ι Q)).prod))) := by
      rw [List.length_cons, pow_succ, mul_smul, neg_one_smul, List.map_cons, List.prod_cons,
        mul_smul_comm, smul_neg]
      simp only [mul_assoc]
    rw [hmul_head, ih]
    simp only [mul_sub, neg_sub, Finset.mul_sum, mul_smul_comm]
    have hsum_cons :
        (∑ r : Fin (u :: t).length,
            (-1 : R) ^ (r : ℕ) •
              QuadraticMap.polar Q a (u :: t)[r] •
                (((u :: t).eraseIdx (r : ℕ) ++ l₂).map (CliffordAlgebra.ι Q)).prod) =
          QuadraticMap.polar Q a u • ((t ++ l₂).map (CliffordAlgebra.ι Q)).prod -
            ∑ r : Fin t.length,
              (-1 : R) ^ (r : ℕ) •
                QuadraticMap.polar Q a t[r] •
                  (CliffordAlgebra.ι Q u *
                    ((t.eraseIdx (r : ℕ) ++ l₂).map (CliffordAlgebra.ι Q)).prod) := by
      have heq := Fintype.sum_equiv (finCongr List.length_cons)
        (fun r : Fin (u :: t).length ↦
          (-1 : R) ^ (r : ℕ) •
            QuadraticMap.polar Q a (u :: t)[r] •
              (((u :: t).eraseIdx (r : ℕ) ++ l₂).map (CliffordAlgebra.ι Q)).prod)
        (fun r : Fin (t.length + 1) ↦
          (-1 : R) ^ (r : ℕ) •
            QuadraticMap.polar Q a (u :: t)[r.1] •
              (((u :: t).eraseIdx r.1 ++ l₂).map (CliffordAlgebra.ι Q)).prod)
        (fun r ↦ by simp only [Fin.getElem_fin, finCongr_apply, Fin.val_cast])
      rw [heq, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, List.getElem_cons_zero, List.eraseIdx_zero,
        List.tail_cons, Fin.val_succ, pow_succ, mul_smul, neg_smul, smul_neg,
        Finset.sum_neg_distrib, List.getElem_cons_succ, List.eraseIdx_cons_succ, List.cons_append,
        List.map_cons, List.prod_cons, sub_eq_add_neg, Fin.getElem_fin]
    rw [hsum_cons]
    have hfirst :
        -(CliffordAlgebra.ι Q u *
          (CliffordAlgebra.ι Q a * ((t ++ l₂).map (CliffordAlgebra.ι Q)).prod)) =
          CliffordAlgebra.ι Q a *
              (CliffordAlgebra.ι Q u * ((t ++ l₂).map (CliffordAlgebra.ι Q)).prod) -
            QuadraticMap.polar Q a u • ((t ++ l₂).map (CliffordAlgebra.ι Q)).prod := by
      rw [← mul_assoc, huv, sub_mul, ← mul_assoc, Algebra.smul_def]
      abel
    have hrhs_rearr :
        CliffordAlgebra.ι Q a *
            (CliffordAlgebra.ι Q u * ((t ++ l₂).map (CliffordAlgebra.ι Q)).prod) -
            (QuadraticMap.polar Q a u • ((t ++ l₂).map (CliffordAlgebra.ι Q)).prod -
              ∑ r : Fin t.length,
                (-1 : R) ^ (r : ℕ) •
                  QuadraticMap.polar Q a t[r] •
                    (CliffordAlgebra.ι Q u *
                      ((t.eraseIdx (r : ℕ) ++ l₂).map (CliffordAlgebra.ι Q)).prod)) =
          (CliffordAlgebra.ι Q a *
              (CliffordAlgebra.ι Q u * ((t ++ l₂).map (CliffordAlgebra.ι Q)).prod) -
              QuadraticMap.polar Q a u • ((t ++ l₂).map (CliffordAlgebra.ι Q)).prod) +
            ∑ r : Fin t.length,
              (-1 : R) ^ (r : ℕ) •
                QuadraticMap.polar Q a t[r] •
                  (CliffordAlgebra.ι Q u *
                    ((t.eraseIdx (r : ℕ) ++ l₂).map (CliffordAlgebra.ι Q)).prod) := by
      abel
    rw [List.cons_append, List.map_cons, List.prod_cons, hrhs_rearr, ← hfirst]
    simp only [← mul_assoc]
    abel

private lemma fin_val_succAbove_of_lt {n : ℕ} {p : Fin (n + 1)} {x : Fin n} (h : x.1 < p.1) :
    (p.succAbove x).1 = x.1 := by
  rw [Fin.succAbove_of_castSucc_lt p x h]
  rfl

private lemma fin_val_succAbove_of_le {n : ℕ} {p : Fin (n + 1)} {x : Fin n} (h : p.1 ≤ x.1) :
    (p.succAbove x).1 = x.1 + 1 := by
  rw [Fin.succAbove_of_le_castSucc p x h]
  rfl

private theorem list_ofFn_split_at {α : Type*} {m : ℕ} (k : Fin (m + 2)) (f : Fin (m + 2) → α) :
    List.ofFn f =
      (List.ofFn (fun r : Fin k.1 ↦ f ⟨r.1, by omega⟩)) ++ [f k] ++
        (List.ofFn (fun s : Fin (m + 1 - k.1) ↦ f ⟨k.1 + 1 + s.1, by omega⟩)) := by
  have hk := k.isLt
  refine List.ext_getElem
    (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega)
    fun i hi1 hi2 ↦ ?_
  rw [List.length_ofFn] at hi1
  simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
    List.length_singleton, List.getElem_singleton]
  split_ifs
  · rfl
  · exact congrArg f (Fin.ext (by dsimp; omega))
  · exact congrArg f (Fin.ext (by dsimp; omega))

private theorem list_ofFn_append_split_at {α : Type*} {m : ℕ} (k : Fin (m + 2))
    (f : Fin (m + 2) → α) :
    (List.ofFn (fun r : Fin k.1 ↦ f ⟨r.1, by omega⟩)) ++
        (List.ofFn (fun s : Fin (m + 1 - k.1) ↦ f ⟨k.1 + 1 + s.1, by omega⟩)) =
      List.ofFn (f ∘ k.succAbove) := by
  have hk := k.isLt
  refine List.ext_getElem (by simp only [List.length_append, List.length_ofFn]; omega)
    fun i hi1 hi2 ↦ ?_
  rw [List.length_ofFn] at hi2
  simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_append, List.length_ofFn]
  split_ifs with hik
  · refine congrArg f (Fin.ext ?_)
    rw [fin_val_succAbove_of_lt hik]
  · refine congrArg f (Fin.ext ?_)
    rw [fin_val_succAbove_of_le (Nat.le_of_not_lt hik)]
    dsimp only
    omega

private theorem list_ofFn_eraseIdx_append_split_at {α : Type*} {m : ℕ} (k : Fin (m + 2))
    (r : Fin k.1) (f : Fin (m + 2) → α) :
    (List.ofFn (fun r' : Fin k.1 ↦ f ⟨r'.1, by omega⟩)).eraseIdx r.1 ++
        (List.ofFn (fun s : Fin (m + 1 - k.1) ↦ f ⟨k.1 + 1 + s.1, by omega⟩)) =
      List.ofFn (f ∘ k.succAbove ∘ (⟨r.1, by omega⟩ : Fin (m + 1)).succAbove) := by
  have hk := k.isLt
  have hr := r.isLt
  let r₀ : Fin (m + 1) := ⟨r.1, by omega⟩
  have hlen : ((List.ofFn (fun r' : Fin k.1 ↦ f ⟨r'.1, by omega⟩)).eraseIdx r.1).length =
      k.1 - 1 := by
    rw [List.length_eraseIdx_of_lt (by rw [List.length_ofFn]; exact hr), List.length_ofFn]
  have hprefix :
      (List.ofFn (fun r' : Fin k.1 ↦ f ⟨r'.1, by omega⟩)).eraseIdx r.1 =
        List.ofFn (fun r' : Fin (k.1 - 1) ↦
          f (k.succAbove (r₀.succAbove ⟨r'.1, by omega⟩))) := by
    refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun i hi1 hi2 ↦ ?_
    rw [List.length_ofFn] at hi2
    rw [List.getElem_eraseIdx, List.getElem_ofFn]
    simp only [List.getElem_ofFn]
    split_ifs with hir
    · refine congrArg f (Fin.ext ?_)
      rw [fin_val_succAbove_of_lt (by rw [fin_val_succAbove_of_lt hir]; exact Nat.lt_trans hir hr),
        fin_val_succAbove_of_lt hir]
    · refine congrArg f (Fin.ext ?_)
      have hir' : r₀.1 ≤ (⟨i, by omega⟩ : Fin m).1 := by dsimp [r₀]; omega
      rw [fin_val_succAbove_of_lt (by rw [fin_val_succAbove_of_le hir']; dsimp; omega),
        fin_val_succAbove_of_le hir']
  rw [hprefix]
  refine List.ext_getElem (by simp only [List.length_append, List.length_ofFn]; omega)
    fun i hi1 hi2 ↦ ?_
  rw [List.length_ofFn] at hi2
  simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_append, List.length_ofFn]
  split_ifs with hik
  · rfl
  · refine congrArg f (Fin.ext ?_)
    have hir : r₀.1 ≤ (⟨i, hi2⟩ : Fin m).1 := by dsimp [r₀]; omega
    rw [fin_val_succAbove_of_le (by rw [fin_val_succAbove_of_le hir]; dsimp only; omega),
      fin_val_succAbove_of_le hir]
    dsimp only
    omega

private theorem sum_fin_mul_two (N : ℕ) :
    (∑ k : Fin N, (k : ℕ) * 2) = N * (N - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have hcast :
        (∑ i : Fin n, ((i.castSucc : Fin (n + 1)) : ℕ) * 2) = ∑ i : Fin n, (i : ℕ) * 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_castSucc]
    rw [hcast, ih]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

private noncomputable def permInsertZero (m : ℕ) :
    Fin (m + 2) × Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 2)) where
  toFun p := (Equiv.Perm.decomposeFin'.symm (p.1, p.2⁻¹))⁻¹
  invFun σ :=
    let p := Equiv.Perm.decomposeFin' σ⁻¹
    (p.1, p.2⁻¹)
  left_inv := fun ⟨k, τ⟩ ↦ by dsimp only; rw [inv_inv, Equiv.apply_symm_apply, inv_inv]
  right_inv σ := by dsimp only; rw [inv_inv, Equiv.symm_apply_apply, inv_inv]

private lemma permInsertZero_apply_self {m : ℕ} (k : Fin (m + 2)) (τ : Equiv.Perm (Fin (m + 1))) :
    permInsertZero m (k, τ) k = 0 := by
  change (Equiv.Perm.decomposeFin'.symm (k, τ⁻¹)).symm k = 0
  rw [Equiv.symm_apply_eq, Equiv.Perm.decomposeFin'_symm, Equiv.Perm.decomposeFin'Symm_zero]

private lemma permInsertZero_apply_succAbove {m : ℕ} (k : Fin (m + 2))
    (τ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    permInsertZero m (k, τ) (k.succAbove j) = (τ j).succ := by
  change (Equiv.Perm.decomposeFin'.symm (k, τ⁻¹)).symm (k.succAbove j) = (τ j).succ
  rw [Equiv.symm_apply_eq, Equiv.Perm.decomposeFin'_symm, Equiv.Perm.decomposeFin'Symm_succ]
  simp

private lemma permInsertZero_sign {m : ℕ} (k : Fin (m + 2)) (τ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm.sign (permInsertZero m (k, τ)) = (-1 : ℤˣ) ^ k.1 * Equiv.Perm.sign τ := by
  simp [permInsertZero]

private def permSplitAt (m : ℕ) (r₀ : Fin (m + 1)) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun p := p.1.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, p.2) * r₀.cycleRange
  invFun τ :=
    let j := τ r₀
    (j, (Equiv.Perm.decomposeFin (j.cycleRange * τ * r₀.cycleRange.symm)).2)
  left_inv := fun ⟨j, ρ⟩ ↦ by
    dsimp only
    have hj0 :
        (j.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, ρ) * r₀.cycleRange) r₀ = j := by
      simp
    rw [hj0]
    ext : 1
    · rfl
    · change (Equiv.Perm.decomposeFin
        (j.cycleRange * (j.cycleRange⁻¹ * Equiv.Perm.decomposeFin.symm (0, ρ) * r₀.cycleRange) *
          r₀.cycleRange⁻¹)).2 = ρ
      have hmul :
          j.cycleRange * (j.cycleRange⁻¹ * Equiv.Perm.decomposeFin.symm (0, ρ) * r₀.cycleRange) *
              r₀.cycleRange⁻¹ =
            Equiv.Perm.decomposeFin.symm (0, ρ) := by group
      rw [hmul, Equiv.apply_symm_apply]
  right_inv τ := by
    dsimp only
    let j := τ r₀
    let σ : Equiv.Perm (Fin (m + 1)) := j.cycleRange * τ * r₀.cycleRange.symm
    have hσ0 : σ 0 = 0 := by simp [σ, j]
    have hd1 : (Equiv.Perm.decomposeFin σ).1 = 0 := by
      have h0 := congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ π 0)
        (Equiv.Perm.decomposeFin.symm_apply_apply σ)
      rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
      exact h0.trans hσ0
    have hde : Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin σ).2) = σ := by
      rw [← hd1, Prod.mk.eta, Equiv.Perm.decomposeFin.symm_apply_apply]
    rw [hde]
    change j.cycleRange⁻¹ * (j.cycleRange * τ * r₀.cycleRange⁻¹) * r₀.cycleRange = τ
    group

private lemma permSplitAt_apply_self {m : ℕ} (r₀ j : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) :
    permSplitAt m r₀ (j, ρ) r₀ = j := by simp [permSplitAt]

private lemma permSplitAt_apply_succAbove {m : ℕ} (r₀ j : Fin (m + 1)) (ρ : Equiv.Perm (Fin m))
    (s : Fin m) :
    permSplitAt m r₀ (j, ρ) (r₀.succAbove s) = j.succAbove (ρ s) := by simp [permSplitAt]

private lemma permSplitAt_sign_mul {R : Type*} [CommRing R] {m : ℕ} (r₀ j : Fin (m + 1))
    (ρ : Equiv.Perm (Fin m)) :
    (Equiv.Perm.sign (permSplitAt m r₀ (j, ρ)) : R) * (-1 : R) ^ (r₀ : ℕ) =
      (-1 : R) ^ (j : ℕ) * (Equiv.Perm.sign ρ : R) := by
  have hs : Equiv.Perm.sign (permSplitAt m r₀ (j, ρ)) =
      (-1 : ℤˣ) ^ j.1 * Equiv.Perm.sign ρ * (-1 : ℤˣ) ^ (r₀ : ℕ) := by simp [permSplitAt]
  rw [hs]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  calc ((-1 : R) ^ j.1 * (Equiv.Perm.sign ρ : R) * (-1 : R) ^ (r₀ : ℕ)) * (-1 : R) ^ (r₀ : ℕ)
      = (-1 : R) ^ j.1 * (Equiv.Perm.sign ρ : R) *
          ((-1 : R) ^ (r₀ : ℕ) * (-1 : R) ^ (r₀ : ℕ)) := by ring
    _ = (-1 : R) ^ j.1 * (Equiv.Perm.sign ρ : R) * ((-1 : R) * (-1 : R)) ^ (r₀ : ℕ) := by
          rw [mul_pow]
    _ = (-1 : R) ^ j.1 * (Equiv.Perm.sign ρ : R) := by simp

private theorem permInsertZero_prod_expand {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) {m : ℕ} (y : Fin (m + 2) → M) (k : Fin (m + 2))
    (τ : Equiv.Perm (Fin (m + 1))) :
    (-1 : R) ^ k.1 •
        (List.ofFn (fun i : Fin (m + 2) ↦
          CliffordAlgebra.ι Q (y (permInsertZero m (k, τ) i)))).prod =
      CliffordAlgebra.ι Q (y 0) *
          (List.ofFn (fun j : Fin (m + 1) ↦ CliffordAlgebra.ι Q (y (Fin.succ (τ j))))).prod -
        ∑ r : Fin k.1,
          (-1 : R) ^ (r : ℕ) •
            QuadraticMap.polar Q (y 0) (y (Fin.succ (τ ⟨r.1, by omega⟩))) •
              (List.ofFn (fun s : Fin m ↦
                CliffordAlgebra.ι Q
                  (y (Fin.succ (τ ((⟨r.1, by omega⟩ : Fin (m + 1)).succAbove s)))))).prod := by
  let y₀ : M := y 0
  let y' : Fin (m + 1) → M := y ∘ Fin.succ
  let l₁ : List M := List.ofFn (fun r : Fin k.1 ↦ y (permInsertZero m (k, τ) ⟨r.1, by omega⟩))
  let l₂ : List M :=
    List.ofFn (fun s : Fin (m + 1 - k.1) ↦ y (permInsertZero m (k, τ) ⟨k.1 + 1 + s.1, by omega⟩))
  have hlen1 : l₁.length = k.1 := List.length_ofFn
  have hprodSplit :
      (List.ofFn (fun i : Fin (m + 2) ↦
          CliffordAlgebra.ι Q (y (permInsertZero m (k, τ) i)))).prod =
        (l₁.map (CliffordAlgebra.ι Q)).prod * CliffordAlgebra.ι Q y₀ *
          (l₂.map (CliffordAlgebra.ι Q)).prod := by
    have hs := list_ofFn_split_at k (fun i : Fin (m + 2) ↦ y (permInsertZero m (k, τ) i))
    simpa [l₁, l₂, permInsertZero_apply_self k τ, y₀, List.map_ofFn, Function.comp_def,
      mul_assoc] using congrArg List.prod (congrArg (List.map (CliffordAlgebra.ι Q)) hs)
  have hcomm' :
      (-1 : R) ^ k.1 •
          (List.ofFn (fun i : Fin (m + 2) ↦
            CliffordAlgebra.ι Q (y (permInsertZero m (k, τ) i)))).prod =
        CliffordAlgebra.ι Q y₀ * ((l₁ ++ l₂).map (CliffordAlgebra.ι Q)).prod -
          ∑ r : Fin l₁.length,
            (-1 : R) ^ (r : ℕ) •
              QuadraticMap.polar Q y₀ l₁[r] •
                (((l₁.eraseIdx (r : ℕ) ++ l₂).map (CliffordAlgebra.ι Q)).prod) := by
    have hc := prod_commute_right_ι Q y₀ l₁ l₂
    rw [hprodSplit]
    simpa only [hlen1] using hc
  have hl12 :
      ((l₁ ++ l₂).map (CliffordAlgebra.ι Q)).prod =
        (List.ofFn (fun j : Fin (m + 1) ↦ CliffordAlgebra.ι Q (y' (τ j)))).prod := by
    have ha := list_ofFn_append_split_at k (fun i : Fin (m + 2) ↦ y (permInsertZero m (k, τ) i))
    have hfun : ((fun i : Fin (m + 2) ↦ y (permInsertZero m (k, τ) i)) ∘ k.succAbove) = y' ∘ τ := by
      ext j; simp [y', permInsertZero_apply_succAbove]
    rw [hfun] at ha
    simpa [l₁, l₂, List.map_ofFn, Function.comp_def] using
      congrArg List.prod (congrArg (List.map (CliffordAlgebra.ι Q)) ha)
  rw [hcomm', hl12]
  refine congrArg (CliffordAlgebra.ι Q y₀ *
    (List.ofFn (fun j : Fin (m + 1) ↦ CliffordAlgebra.ι Q (y' (τ j)))).prod - ·) ?_
  refine Fintype.sum_equiv (finCongr hlen1) _ _ fun r ↦ ?_
  have hrk : (r : ℕ) < k.1 := by simpa [hlen1] using r.isLt
  have hget : l₁[(r : ℕ)] = y' (τ ⟨r.1, by omega⟩) := by
    have heq := congrArg (fun j ↦ y (permInsertZero m (k, τ) j))
      (Fin.succAbove_of_castSucc_lt k ⟨r.1, by omega⟩ (Fin.mk_lt_mk.mpr hrk))
    simpa [l₁, permInsertZero_apply_succAbove, y'] using heq.symm
  have herase :
      ((l₁.eraseIdx (r : ℕ) ++ l₂).map (CliffordAlgebra.ι Q)).prod =
        (List.ofFn (fun s : Fin m ↦
          CliffordAlgebra.ι Q (y' (τ ((⟨r.1, by omega⟩ : Fin (m + 1)).succAbove s))))).prod := by
    have he := list_ofFn_eraseIdx_append_split_at k ⟨r.1, hrk⟩
      (fun i : Fin (m + 2) ↦ y (permInsertZero m (k, τ) i))
    have hfun :
        ((fun i : Fin (m + 2) ↦ y (permInsertZero m (k, τ) i)) ∘ k.succAbove ∘
            (⟨r.1, by omega⟩ : Fin (m + 1)).succAbove) =
          fun s : Fin m ↦ y' (τ ((⟨r.1, by omega⟩ : Fin (m + 1)).succAbove s)) := by
      ext s; simp [y', permInsertZero_apply_succAbove]
    rw [hfun] at he
    have hemap := congrArg List.prod (congrArg (List.map (CliffordAlgebra.ι Q)) he)
    simpa only [l₁, l₂, List.map_ofFn, Function.comp_def] using hemap
  change (-1 : R) ^ (r : ℕ) • QuadraticMap.polar Q y₀ l₁[r.1] •
        ((l₁.eraseIdx r.1 ++ l₂).map (CliffordAlgebra.ι Q)).prod =
      (-1 : R) ^ ((finCongr hlen1 r : Fin k.1) : ℕ) •
        QuadraticMap.polar Q y₀ (y' (τ ⟨(finCongr hlen1 r).1, by omega⟩)) •
          (List.ofFn (fun s : Fin m ↦
            CliffordAlgebra.ι Q
              (y' (τ ((⟨(finCongr hlen1 r).1, by omega⟩ : Fin (m + 1)).succAbove s))))).prod
  rw [hget, herase]
  rfl

private theorem permSplitAt_inner_sum {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) {m : ℕ} (y₀ : M) (y' : Fin (m + 1) → M) (r₀ : Fin (m + 1)) :
    ∑ τ : Equiv.Perm (Fin (m + 1)),
        (Equiv.Perm.sign τ : R) •
          ((-1 : R) ^ (r₀ : ℕ) •
            QuadraticMap.polar Q y₀ (y' (τ r₀)) •
              (List.ofFn (fun s : Fin m ↦
                CliffordAlgebra.ι Q (y' (τ (r₀.succAbove s))))).prod) =
      ∑ j : Fin (m + 1),
        (-1 : R) ^ (j : ℕ) •
          QuadraticMap.polar Q y₀ (y' j) •
            ∑ ρ : Equiv.Perm (Fin m),
              (Equiv.Perm.sign ρ : R) •
                (List.ofFn (fun s : Fin m ↦
                  CliffordAlgebra.ι Q (y' (j.succAbove (ρ s))))).prod := by
  rw [← Fintype.sum_equiv (permSplitAt m r₀)
    (fun p : Fin (m + 1) × Equiv.Perm (Fin m) ↦
      (Equiv.Perm.sign (permSplitAt m r₀ p) : R) •
        ((-1 : R) ^ (r₀ : ℕ) •
          QuadraticMap.polar Q y₀ (y' (permSplitAt m r₀ p r₀)) •
            (List.ofFn (fun s : Fin m ↦
              CliffordAlgebra.ι Q (y' (permSplitAt m r₀ p (r₀.succAbove s))))).prod))
    (fun τ : Equiv.Perm (Fin (m + 1)) ↦
      (Equiv.Perm.sign τ : R) •
        ((-1 : R) ^ (r₀ : ℕ) •
          QuadraticMap.polar Q y₀ (y' (τ r₀)) •
            (List.ofFn (fun s : Fin m ↦
              CliffordAlgebra.ι Q (y' (τ (r₀.succAbove s))))).prod))
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  simp_rw [permSplitAt_apply_self, permSplitAt_apply_succAbove]
  rw [smul_smul, smul_smul, permSplitAt_sign_mul, mul_comm ((-1 : R) ^ (j : ℕ)),
    ← smul_smul, ← smul_smul, smul_comm (Equiv.Perm.sign ρ : R) ((-1 : R) ^ (j : ℕ)),
    smul_comm (QuadraticMap.polar Q y₀ (y' j)) (Equiv.Perm.sign ρ : R)]

private theorem finset_univ_perm_fin_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases hfin2 (σ 0) with h0 | h0
  · left
    refine Equiv.ext fun i ↦ ?_
    rcases hfin2 i with rfl | rfl
    · exact h0
    · have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at h1
      exact (hfin2 (σ 1)).resolve_left h1
  · right
    refine Equiv.ext fun i ↦ ?_
    rcases hfin2 i with rfl | rfl
    · exact h0
    · have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at h1
      exact (hfin2 (σ 1)).resolve_right h1

end Helpers

section CommRing

variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- Over any commutative ring `R` with `Invertible (2 : R)`, for any `n : ℕ` and
`y : Fin n → M`,
`n! • q_Q(y₁ ∧ ⋯ ∧ yₙ) = ∑ σ : Equiv.Perm (Fin n), sign(σ) • y_{σ(1)} ⋯ y_{σ(n)}`. -/
theorem factorial_smul_quantizationMap (Q : QuadraticForm R M) (n : ℕ) (y : Fin n → M) :
    n.factorial • quantizationMap Q ((List.ofFn (ExteriorAlgebra.ι R ∘ y)).prod) =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : R) •
          (List.ofFn (fun i : Fin n ↦ CliffordAlgebra.ι Q (y (σ i)))).prod := by
  revert y
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y
    rcases n with _ | _ | m
    · simp
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        Function.comp_apply, quantizationMap_ι]
      have hsub : Subsingleton (Equiv.Perm (Fin 1)) :=
        ⟨fun σ τ ↦ Equiv.ext fun i ↦ Subsingleton.elim _ _⟩
      rw [Fintype.sum_eq_single (1 : Equiv.Perm (Fin 1))
        (fun σ hσ ↦ absurd (Subsingleton.elim σ 1) hσ)]
      simp
    · let y₀ : M := y 0
      let y' : Fin (m + 1) → M := y ∘ Fin.succ
      have hsplitExt :
          (List.ofFn (ExteriorAlgebra.ι R ∘ y)).prod =
            ExteriorAlgebra.ι R y₀ * (List.ofFn (ExteriorAlgebra.ι R ∘ y')).prod := by
        rw [List.ofFn_succ, List.prod_cons]; rfl
      have hqStep :
          quantizationMap Q (List.ofFn (ExteriorAlgebra.ι R ∘ y)).prod =
            CliffordAlgebra.ι Q y₀ *
                quantizationMap Q (List.ofFn (ExteriorAlgebra.ι R ∘ y')).prod -
              quantizationMap Q
                (CliffordAlgebra.contractLeft (QuadraticMap.associated Q y₀)
                  (List.ofFn (ExteriorAlgebra.ι R ∘ y')).prod) := by
        rw [hsplitExt, quantizationMap_ι_mul, quantizationMap_contractLeft]
      have hconProd :
          CliffordAlgebra.contractLeft (QuadraticMap.associated Q y₀)
              (List.ofFn (ExteriorAlgebra.ι R ∘ y')).prod =
            ∑ j : Fin (m + 1),
              (-1 : R) ^ (j : ℕ) •
                QuadraticMap.associated Q y₀ (y' j) •
                  (List.ofFn (ExteriorAlgebra.ι R ∘ (y' ∘ j.succAbove))).prod := by
        simpa [Function.comp_assoc] using
          CliffordAlgebra.contractLeft_prod_ofFn_ι_succ (Q := (0 : QuadraticForm R M))
            (QuadraticMap.associated Q y₀) y'
      have hLHS :
          (m + 2).factorial • quantizationMap Q (List.ofFn (ExteriorAlgebra.ι R ∘ y)).prod =
            (m + 2) • (CliffordAlgebra.ι Q y₀ *
              ∑ τ : Equiv.Perm (Fin (m + 1)),
                (Equiv.Perm.sign τ : R) •
                  (List.ofFn (fun i : Fin (m + 1) ↦ CliffordAlgebra.ι Q (y' (τ i)))).prod) -
              ((m + 2) * (m + 1)) • ∑ j : Fin (m + 1),
                (-1 : R) ^ (j : ℕ) •
                  QuadraticMap.associated Q y₀ (y' j) •
                    ∑ ρ : Equiv.Perm (Fin m),
                      (Equiv.Perm.sign ρ : R) •
                        (List.ofFn (fun s : Fin m ↦
                          CliffordAlgebra.ι Q (y' (j.succAbove (ρ s))))).prod := by
        rw [hqStep, smul_sub, Nat.factorial_succ (m + 1), mul_smul, ← mul_smul_comm,
          ih (m + 1) (by omega) y']
        refine congrArg (fun z : CliffordAlgebra Q ↦
          (m + 2) • ((ι Q) y₀ * ∑ τ : Equiv.Perm (Fin (m + 1)),
            (Equiv.Perm.sign τ : R) • (List.ofFn fun i ↦ (ι Q) (y' (τ i))).prod) - z) ?_
        rw [Nat.factorial_succ m, ← mul_assoc, mul_smul ((m + 2) * (m + 1)) m.factorial]
        refine congrArg (fun z : CliffordAlgebra Q ↦ ((m + 2) * (m + 1)) • z) ?_
        rw [hconProd, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, smul_comm m.factorial ((-1 : R) ^ (j : ℕ)),
          smul_comm m.factorial (QuadraticMap.associated Q y₀ (y' j)),
          ih m (by omega) (y' ∘ j.succAbove)]
        rfl
      have hRHS_decomp :
          ∑ σ : Equiv.Perm (Fin (m + 2)),
              (Equiv.Perm.sign σ : R) •
                (List.ofFn (fun i : Fin (m + 2) ↦ CliffordAlgebra.ι Q (y (σ i)))).prod =
            ∑ k : Fin (m + 2), ∑ τ : Equiv.Perm (Fin (m + 1)),
              (Equiv.Perm.sign τ : R) •
                ((-1 : R) ^ k.1 •
                  (List.ofFn (fun i : Fin (m + 2) ↦
                    CliffordAlgebra.ι Q (y (permInsertZero m (k, τ) i)))).prod) := by
        rw [← Fintype.sum_equiv (permInsertZero m)
          (fun p : Fin (m + 2) × Equiv.Perm (Fin (m + 1)) ↦
            (Equiv.Perm.sign (permInsertZero m p) : R) •
              (List.ofFn (fun i : Fin (m + 2) ↦
                CliffordAlgebra.ι Q (y (permInsertZero m p i)))).prod)
          (fun σ : Equiv.Perm (Fin (m + 2)) ↦
            (Equiv.Perm.sign σ : R) •
              (List.ofFn (fun i : Fin (m + 2) ↦ CliffordAlgebra.ι Q (y (σ i)))).prod)
          (fun _ ↦ rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [permInsertZero_sign]
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
          Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        rw [mul_comm, mul_smul]
      have hRHS_k : ∀ k : Fin (m + 2),
          ∑ τ : Equiv.Perm (Fin (m + 1)),
              (Equiv.Perm.sign τ : R) •
                ((-1 : R) ^ k.1 •
                  (List.ofFn (fun i : Fin (m + 2) ↦
                    CliffordAlgebra.ι Q (y (permInsertZero m (k, τ) i)))).prod) =
            CliffordAlgebra.ι Q y₀ *
                ∑ τ : Equiv.Perm (Fin (m + 1)),
                  (Equiv.Perm.sign τ : R) •
                    (List.ofFn (fun j : Fin (m + 1) ↦ CliffordAlgebra.ι Q (y' (τ j)))).prod -
              k.1 • ∑ j : Fin (m + 1),
                (-1 : R) ^ (j : ℕ) •
                  QuadraticMap.polar Q y₀ (y' j) •
                    ∑ ρ : Equiv.Perm (Fin m),
                      (Equiv.Perm.sign ρ : R) •
                        (List.ofFn (fun s : Fin m ↦
                          CliffordAlgebra.ι Q (y' (j.succAbove (ρ s))))).prod := by
        intro k
        have hstep1 :
            ∑ τ : Equiv.Perm (Fin (m + 1)),
                (Equiv.Perm.sign τ : R) •
                  ((-1 : R) ^ k.1 •
                    (List.ofFn (fun i : Fin (m + 2) ↦
                      CliffordAlgebra.ι Q (y (permInsertZero m (k, τ) i)))).prod) =
              ∑ τ : Equiv.Perm (Fin (m + 1)),
                (Equiv.Perm.sign τ : R) •
                  (CliffordAlgebra.ι Q y₀ *
                      (List.ofFn (fun j : Fin (m + 1) ↦ CliffordAlgebra.ι Q (y' (τ j)))).prod -
                    ∑ r : Fin k.1,
                      (-1 : R) ^ (r : ℕ) •
                        QuadraticMap.polar Q y₀ (y' (τ ⟨r.1, by omega⟩)) •
                          (List.ofFn (fun s : Fin m ↦
                            CliffordAlgebra.ι Q
                              (y' (τ ((⟨r.1, by omega⟩ : Fin (m + 1)).succAbove s))))).prod) :=
          Finset.sum_congr rfl fun τ _ ↦ by rw [permInsertZero_prod_expand Q y k τ]; rfl
        rw [hstep1]
        simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_smul_comm]
        congr 1
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        simp_rw [fun r : Fin k.1 ↦ permSplitAt_inner_sum Q y₀ y' ⟨r.1, by omega⟩,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.smul_sum]
      rw [hRHS_decomp, hLHS]
      simp_rw [hRHS_k, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      let S₀ : CliffordAlgebra Q := ∑ j : Fin (m + 1), (-1 : R) ^ (j : ℕ) •
        QuadraticMap.polar Q y₀ (y' j) • ∑ ρ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign ρ : R) • (List.ofFn (fun s : Fin m ↦
            CliffordAlgebra.ι Q (y' (j.succAbove (ρ s))))).prod
      let nsmulHom : ℕ →+ CliffordAlgebra Q :=
        { toFun := (· • S₀), map_zero' := zero_smul ℕ S₀, map_add' := add_nsmul S₀ }
      have hsum_k : (∑ k : Fin (m + 2), (k : ℕ) • S₀) = (∑ k : Fin (m + 2), (k : ℕ)) • S₀ :=
        (map_sum nsmulHom (fun k : Fin (m + 2) ↦ (k : ℕ)) Finset.univ).symm
      change _ = (∑ k : Fin (m + 2), (k : ℕ) • S₀)
      rw [hsum_k]
      have hpol : ∀ x z : M, QuadraticMap.polar Q x z = 2 • QuadraticMap.associated Q x z := by
        intro x z
        have h2 := congrArg (fun B : BilinForm R M ↦ B x z)
          (QuadraticMap.two_nsmul_associated (S := R) Q)
        rw [LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply] at h2
        exact h2.symm
      have hrhs_pull :
          (∑ k : Fin (m + 2), (k : ℕ)) • S₀ = ((∑ k : Fin (m + 2), (k : ℕ)) * 2) •
            ∑ j : Fin (m + 1), (-1 : R) ^ (j : ℕ) • QuadraticMap.associated Q y₀ (y' j) •
              ∑ ρ : Equiv.Perm (Fin m), (Equiv.Perm.sign ρ : R) • (List.ofFn (fun s : Fin m ↦
                CliffordAlgebra.ι Q (y' (j.succAbove (ρ s))))).prod := by
        dsimp only [S₀]; simp_rw [hpol]
        have hj : ∀ j : Fin (m + 1),
            (-1 : R) ^ (j : ℕ) • (2 • QuadraticMap.associated Q y₀ (y' j)) •
              ∑ ρ : Equiv.Perm (Fin m), (Equiv.Perm.sign ρ : R) •
                (List.ofFn (fun s : Fin m ↦ CliffordAlgebra.ι Q (y' (j.succAbove (ρ s))))).prod =
              2 • ((-1 : R) ^ (j : ℕ) • QuadraticMap.associated Q y₀ (y' j) •
                ∑ ρ : Equiv.Perm (Fin m), (Equiv.Perm.sign ρ : R) •
                  (List.ofFn (fun s : Fin m ↦
                    CliffordAlgebra.ι Q (y' (j.succAbove (ρ s))))).prod) := fun j ↦ by
          rw [smul_assoc (2 : ℕ), smul_comm ((-1 : R) ^ (j : ℕ)) (2 : ℕ)]
        simp_rw [hj, ← Finset.smul_sum, mul_smul]
      have hsum2 : (∑ k : Fin (m + 2), (k : ℕ)) * 2 = (m + 2) * (m + 1) := by
        rw [Finset.sum_mul]
        simpa using sum_fin_mul_two (m + 2)
      rw [hrhs_pull, hsum2]

/-- Explicit `n = 2` quantization commutator over any commutative ring with `Invertible (2 : R)`:
`2 • q_Q(u ∧ v) = u v - v u`. -/
theorem two_nsmul_quantizationMap_ι_mul_ι (Q : QuadraticForm R M) (u v : M) :
    (2 : ℕ) • quantizationMap Q (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) =
      CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v -
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u := by
  let y : Fin 2 → M := ![u, v]
  have hfac := factorial_smul_quantizationMap Q 2 y
  have hlhs : (List.ofFn (ExteriorAlgebra.ι R ∘ y)).prod =
      ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v := by
    simp [y, List.ofFn_succ]
  rw [hlhs, Nat.factorial_two] at hfac
  rw [hfac, finset_univ_perm_fin_two, Finset.sum_pair (by decide)]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul, Equiv.Perm.coe_one, id_eq,
    Fin.isValue, Fin.succ_zero_eq_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Int.cast_neg, neg_one_smul,
    Equiv.swap_apply_left, Equiv.swap_apply_right, y, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_eq_add_neg]

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

@[instance_reducible]
private def invertibleTwoOfRingCharNeTwo (hchar : ringChar K ≠ 2) : Invertible (2 : K) :=
  invertibleOfNonzero (Ring.two_ne_zero hchar)

/-- Over any field `K` of characteristic `≠ 2` (in arbitrary positive odd characteristic as well
as characteristic `0`), for any `n : ℕ` and `y : Fin n → V`,
`n! • q_Q(y₁ ∧ ⋯ ∧ yₙ) = ∑ σ : Equiv.Perm (Fin n), sign(σ) • y_{σ(1)} ⋯ y_{σ(n)}`. -/
theorem factorial_smul_quantizationMapOfCharNeTwo (hchar : ringChar K ≠ 2)
    (Q : QuadraticForm K V) (n : ℕ) (y : Fin n → V) :
    n.factorial • quantizationMapOfCharNeTwo hchar Q
        ((List.ofFn (ExteriorAlgebra.ι K ∘ y)).prod) =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : K) •
          (List.ofFn (fun i : Fin n ↦ CliffordAlgebra.ι Q (y (σ i)))).prod := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [quantizationMapOfCharNeTwo_eq_quantizationMap hchar Q]
  exact factorial_smul_quantizationMap Q n y

/-- Explicit `n = 2` quantization commutator over any field `K` with `ringChar K ≠ 2`. -/
theorem two_nsmul_quantizationMapOfCharNeTwo_ι_mul_ι (hchar : ringChar K ≠ 2)
    (Q : QuadraticForm K V) (u v : V) :
    (2 : ℕ) • quantizationMapOfCharNeTwo hchar Q (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v) =
      CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v -
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [quantizationMapOfCharNeTwo_eq_quantizationMap hchar Q]
  exact two_nsmul_quantizationMap_ι_mul_ι Q u v

end Field

end QuantizationFactorial

end CliffordAlgebra

/-! ### 4. Concrete Minkowski spacetime `ℝ^{1,3}` and positive-characteristic benchmarks -/

namespace QuadraticForm

open _root_.QuadraticForm

/-- The Minkowski quadratic form `Q(x) = x₀² - x₁² - x₂² - x₃²` on `Fin 4 → ℝ`. -/
noncomputable def minkowskiForm : QuadraticForm ℝ (Fin 4 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun i : Fin 4 ↦ if i = 0 then (1 : ℝ) else -1)

/-- Definitional unfolding of `QuadraticForm.minkowskiForm`. -/
theorem minkowskiForm_def :
    minkowskiForm =
      QuadraticMap.weightedSumSquares ℝ (fun i : Fin 4 ↦ if i = 0 then (1 : ℝ) else -1) := by
  rfl

/-- Coordinate formula `minkowskiForm x = x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2`. -/
@[simp, grind =]
theorem minkowskiForm_apply (x : Fin 4 → ℝ) :
    minkowskiForm x = x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 := by
  rw [minkowskiForm_def, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_smul, neg_smul]
  ring

/-- Polar associated bilinear form of `minkowskiForm`:
`QuadraticMap.associated minkowskiForm x y = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3`. -/
@[simp, grind =]
theorem minkowskiForm_associated_apply (x y : Fin 4 → ℝ) :
    QuadraticMap.associated (R := ℝ) minkowskiForm x y =
      x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 := by
  rw [QuadraticMap.associated_apply, Module.End.smul_def,
    QuadraticMap.half_moduleEnd_apply_eq_half_smul, smul_eq_mul, invOf_eq_inv,
    minkowskiForm_apply, minkowskiForm_apply, minkowskiForm_apply]
  simp only [Pi.add_apply]
  ring

end QuadraticForm

namespace CliffordAlgebra

open _root_.CliffordAlgebra
open Papers.arxiv_2103_09767.QuadraticForm

private noncomputable def evalDet4 : ExteriorAlgebra ℝ (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  ExteriorAlgebra.liftAlternating fun i ↦
    match i with
    | 4 => Matrix.detRowAlternating
    | _ => 0

/-- Over Minkowski spacetime `ℝ^{1,3}`, `CliffordAlgebra.symbolMap minkowskiForm` preserves the
ordered Clifford product of the four orthogonal standard basis vectors `e₀, e₁, e₂, e₃`, whose
exterior wedge product is nonzero. -/
theorem symbolMap_minkowskiForm_basis_prod :
    symbolMap minkowskiForm
        ((List.ofFn (fun i : Fin 4 ↦
          CliffordAlgebra.ι minkowskiForm (Pi.single i (1 : ℝ)))).prod) =
      (List.ofFn (fun i : Fin 4 ↦ ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ)))).prod ∧
      (List.ofFn (fun i : Fin 4 ↦ ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ)))).prod ≠ 0 := by
  have hortho : ∀ i j : Fin 4, i ≠ j →
      QuadraticMap.associated minkowskiForm (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = 0 := by
    intro i j hij
    rw [minkowskiForm_associated_apply]
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨symbolMap_list_prod_ofFn_ι_of_pairwise_ortho minkowskiForm
    (fun i : Fin 4 ↦ Pi.single i (1 : ℝ)) hortho, ?_⟩
  intro hzero
  have heval :
      evalDet4 (List.ofFn (fun i : Fin 4 ↦
        ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ)))).prod = 1 := by
    change evalDet4 (ExteriorAlgebra.ιMulti ℝ 4 (fun i : Fin 4 ↦ Pi.single i (1 : ℝ))) = 1
    rw [evalDet4, ExteriorAlgebra.liftAlternating_apply_ιMulti]
    change Matrix.det (fun i : Fin 4 ↦ Pi.single i (1 : ℝ)) = 1
    have hmat :
        (fun i : Fin 4 ↦ Pi.single i (1 : ℝ)) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hmat, Matrix.det_one]
  rw [hzero, map_zero] at heval
  exact zero_ne_one heval

/-- Sharpness of the pairwise-orthogonality hypothesis on Minkowski spacetime `ℝ^{1,3}`: for
`x₁ = e₀` and `x₂ = e₀ + e₁`, `associated minkowskiForm x₁ x₂ = 1 ≠ 0`, and
`symbolMap minkowskiForm (ι x₁ * ι x₂) - ExteriorAlgebra.ι ℝ x₁ * ExteriorAlgebra.ι ℝ x₂ = 1`,
so `symbolMap minkowskiForm (ι x₁ * ι x₂) ≠ ExteriorAlgebra.ι ℝ x₁ * ExteriorAlgebra.ι ℝ x₂`. -/
theorem symbolMap_minkowskiForm_nonortho_sharpness :
    let x₁ : Fin 4 → ℝ := Pi.single 0 (1 : ℝ)
    let x₂ : Fin 4 → ℝ := Pi.single 0 (1 : ℝ) + Pi.single 1 (1 : ℝ)
    QuadraticMap.associated minkowskiForm x₁ x₂ = 1 ∧
      symbolMap minkowskiForm
          (CliffordAlgebra.ι minkowskiForm x₁ * CliffordAlgebra.ι minkowskiForm x₂) -
        ExteriorAlgebra.ι ℝ x₁ * ExteriorAlgebra.ι ℝ x₂ = 1 ∧
      symbolMap minkowskiForm
          (CliffordAlgebra.ι minkowskiForm x₁ * CliffordAlgebra.ι minkowskiForm x₂) ≠
        ExteriorAlgebra.ι ℝ x₁ * ExteriorAlgebra.ι ℝ x₂ := by
  intro x₁ x₂
  have hassoc : QuadraticMap.associated minkowskiForm x₁ x₂ = 1 := by
    simp [x₁, x₂, minkowskiForm_associated_apply]
  have hdiff :
      symbolMap minkowskiForm
          (CliffordAlgebra.ι minkowskiForm x₁ * CliffordAlgebra.ι minkowskiForm x₂) -
        ExteriorAlgebra.ι ℝ x₁ * ExteriorAlgebra.ι ℝ x₂ = 1 := by
    rw [symbolMap_ι_mul_ι, hassoc, map_one, add_sub_cancel_right]
  refine ⟨hassoc, hdiff, fun heq ↦ ?_⟩
  rw [heq, sub_self] at hdiff
  exact zero_ne_one hdiff

/-- Explicit `n = 2` quantization commutator on Minkowski spacetime `ℝ^{1,3}`:
`2 • q_Q(u ∧ v) = u v - v u` for all `u, v : Fin 4 → ℝ`. -/
theorem two_nsmul_quantizationMap_minkowskiForm_ι_mul_ι (u v : Fin 4 → ℝ) :
    (2 : ℕ) • quantizationMap minkowskiForm (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v) =
      CliffordAlgebra.ι minkowskiForm u * CliffordAlgebra.ι minkowskiForm v -
        CliffordAlgebra.ι minkowskiForm v * CliffordAlgebra.ι minkowskiForm u :=
  two_nsmul_quantizationMap_ι_mul_ι minkowskiForm u v

/-- Positive odd-characteristic (`ringChar K = 3 ≠ 2`) non-vacuity check for
`symbolMapOfCharNeTwo_prod_ofFn_ι` and `quantizationMapOfCharNeTwo` without
`[Invertible (2 : K)]`. -/
theorem exists_oddChar_quantization_pair :
    ∃ (K : Type) (_ : Field K) (hchar : ringChar K ≠ 2) (Q : QuadraticForm K (Fin 2 → K)),
      ringChar K = 3 ∧
        let e : Fin 2 → Fin 2 → K := fun i ↦ Pi.single i 1
        symbolMapOfCharNeTwo hchar Q (List.ofFn (CliffordAlgebra.ι Q ∘ e)).prod =
            (List.ofFn (ExteriorAlgebra.ι K ∘ e)).prod ∧
          (2 : ℕ) • quantizationMapOfCharNeTwo hchar Q
              (ExteriorAlgebra.ι K (e 0) * ExteriorAlgebra.ι K (e 1)) =
            CliffordAlgebra.ι Q (e 0) * CliffordAlgebra.ι Q (e 1) -
              CliffordAlgebra.ι Q (e 1) * CliffordAlgebra.ι Q (e 0) := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  let Q : QuadraticForm (ZMod 3) (Fin 2 → ZMod 3) :=
    QuadraticMap.weightedSumSquares (ZMod 3) (fun _ : Fin 2 ↦ (1 : ZMod 3))
  let e : Fin 2 → Fin 2 → ZMod 3 := fun i ↦ Pi.single i 1
  have hortho : ∀ i j : Fin 2, i ≠ j → Q.IsOrtho (e i) (e j) := by
    intro i j hij
    rw [QuadraticMap.isOrtho_def]
    simp only [Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Pi.add_apply, one_smul,
      e]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · decide
    · decide
    · exact absurd rfl hij
  refine ⟨ZMod 3, inferInstance, hchar, Q, ZMod.ringChar_zmod_n 3,
    symbolMapOfCharNeTwo_prod_ofFn_ι hchar Q e hortho,
    two_nsmul_quantizationMapOfCharNeTwo_ι_mul_ι hchar Q (e 0) (e 1)⟩

end CliffordAlgebra

end Papers.arxiv_2103_09767
