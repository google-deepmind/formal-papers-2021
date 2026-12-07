/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, "Fourier majorants
   that match norms", arXiv:2105.11642, https://arxiv.org/abs/2105.11642. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2105_11642.GroupConvolution

/-!
# Matrix Schatten-$C_{2j}$ Majorants (Remark 4.6)

This module proves the finite-matrix Schatten-$C_{2j}$ majorant theorem (`theorem_light_matrix`)
for Remark 4.6 (`main.tex:1370-1374`) of John J. F. Fournier,
*Fourier majorants that match norms* (`arXiv:2105.11642`), complementing the
arbitrary-Hilbert-space Schatten-$C_{2j}$ trace Hölder and directional-derivative theorems in
`Papers.arxiv_2105_11642.TraceIdeals`.

## Source correspondence

* `main.tex:1370-1374` (Remark 4.6).
-/

public section

noncomputable section

open Complex Filter Matrix Set Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix NNReal

namespace Papers.arxiv_2105_11642

section MatrixMajorant

private def IsNonnegEntry {n : Type*} (B : Matrix n n ℂ) : Prop :=
  ∀ r s : n, (B r s).im = 0 ∧ 0 ≤ (B r s).re

private lemma isNonnegEntry_conjTranspose {n : Type*} {B : Matrix n n ℂ}
    (hB : IsNonnegEntry B) : IsNonnegEntry Bᴴ := by
  intro r s
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, Complex.conj_re]
  exact ⟨by simp [(hB s r).1], (hB s r).2⟩

private lemma isNonnegEntry_mul {n : Type*} [Fintype n] {B D : Matrix n n ℂ}
    (hB : IsNonnegEntry B) (hD : IsNonnegEntry D) : IsNonnegEntry (B * D) := by
  intro r s
  rw [Matrix.mul_apply, Complex.im_sum, Complex.re_sum]
  refine ⟨Finset.sum_eq_zero fun t _ ↦ ?_, Finset.sum_nonneg fun t _ ↦ ?_⟩
  · simp [Complex.mul_im, (hB r t).1, (hD t s).1]
  · simp only [Complex.mul_re, (hB r t).1, (hD t s).1, mul_zero, sub_zero]
    exact mul_nonneg (hB r t).2 (hD t s).2

private lemma isNonnegEntry_one {n : Type*} [DecidableEq n] :
    IsNonnegEntry (1 : Matrix n n ℂ) := by
  intro r s
  simp only [Matrix.one_apply]
  split_ifs <;> simp

private lemma isNonnegEntry_pow {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    (hB : IsNonnegEntry B) (m : ℕ) : IsNonnegEntry (B ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isNonnegEntry_one
  | succ m ih => rw [pow_succ]; exact isNonnegEntry_mul ih hB

private lemma matrix_entry_norm_mul_le {n : Type*} [Fintype n]
    {K L B D : Matrix n n ℂ} (hB : IsNonnegEntry B) (hD : IsNonnegEntry D)
    (hK : ∀ r s : n, ‖K r s‖ ≤ (B r s).re) (hL : ∀ r s : n, ‖L r s‖ ≤ (D r s).re) :
    ∀ r s : n, ‖(K * L) r s‖ ≤ ((B * D) r s).re := by
  intro r s
  rw [Matrix.mul_apply, Matrix.mul_apply, Complex.re_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [norm_mul]
  simp only [Complex.mul_re, (hB r t).1, (hD t s).1, mul_zero, sub_zero]
  exact mul_le_mul (hK r t) (hL t s) (norm_nonneg _) (hB r t).2

private lemma matrix_entry_norm_conjTranspose_le {n : Type*}
    {K B : Matrix n n ℂ} (hK : ∀ r s : n, ‖K r s‖ ≤ (B r s).re) :
    ∀ r s : n, ‖Kᴴ r s‖ ≤ (Bᴴ r s).re := by
  intro r s
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, norm_star,
    Complex.star_def, Complex.conj_re]
  exact hK s r

private lemma matrix_gramPow_entry_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    {K B : Matrix n n ℂ} (hB : IsNonnegEntry B) (hK : ∀ r s : n, ‖K r s‖ ≤ (B r s).re)
    (m : ℕ) :
    ∀ r s : n, ‖((Kᴴ * K) ^ m) r s‖ ≤ (((Bᴴ * B) ^ m) r s).re := by
  induction m with
  | zero =>
      intro r s
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
  | succ m ih =>
      rw [pow_succ, pow_succ]
      exact matrix_entry_norm_mul_le
        (isNonnegEntry_pow (isNonnegEntry_mul (isNonnegEntry_conjTranspose hB) hB) m)
        (isNonnegEntry_mul (isNonnegEntry_conjTranspose hB) hB)
        ih
        (matrix_entry_norm_mul_le (isNonnegEntry_conjTranspose hB) hB
          (matrix_entry_norm_conjTranspose_le hK) hK)

private lemma matrix_trace_gramPow_re_le {n : Type*} [Fintype n] [DecidableEq n]
    {K B : Matrix n n ℂ} (hB : IsNonnegEntry B) (hK : ∀ r s : n, ‖K r s‖ ≤ (B r s).re)
    (j : ℕ) :
    (Matrix.trace ((Kᴴ * K) ^ j)).re ≤ (Matrix.trace ((Bᴴ * B) ^ j)).re := by
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
  rw [Matrix.trace, Matrix.trace, Complex.re_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact matrix_gramPow_entry_norm_le hB hK j i i

private lemma matrix_conjTranspose_gramPow_eq {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (k : ℕ) :
    (Bᴴ * B) ^ k * Bᴴ = Bᴴ * (B * Bᴴ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc (Bᴴ * B) ^ (k + 1) * Bᴴ
          = ((Bᴴ * B) ^ k * (Bᴴ * B)) * Bᴴ := by rw [pow_succ]
        _ = ((Bᴴ * B) ^ k * Bᴴ) * (B * Bᴴ) := by simp only [Matrix.mul_assoc]
        _ = (Bᴴ * (B * Bᴴ) ^ k) * (B * Bᴴ) := by rw [ih]
        _ = Bᴴ * ((B * Bᴴ) ^ k * (B * Bᴴ)) := by simp only [Matrix.mul_assoc]
        _ = Bᴴ * (B * Bᴴ) ^ (k + 1) := by rw [← pow_succ]

private lemma matrix_trace_single_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (r₀ s₀ : n) (F : Matrix n n ℂ) :
    Matrix.trace ((Matrix.single r₀ s₀ (1 : ℂ))ᴴ * F) = F r₀ s₀ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.single_apply, Complex.star_def]
  rw [Finset.sum_eq_single s₀]
  · rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  · intro s _ hs
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [hs.symm]
  · intro h; exact absurd (Finset.mem_univ s₀) h

private lemma matrix_trace_gramPow_re_im {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (j : ℕ) :
    (Matrix.trace ((Aᴴ * A) ^ j)).im = 0 ∧ 0 ≤ (Matrix.trace ((Aᴴ * A) ^ j)).re := by
  have hP : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hP_pos : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hPj : ((Aᴴ * A) ^ j).IsHermitian := by
    induction j with
    | zero => simp [Matrix.isHermitian_one]
    | succ k ih =>
        rw [Matrix.IsHermitian, pow_succ, Matrix.conjTranspose_mul, ih.eq, hP.eq,
          ← (Commute.pow_self (Aᴴ * A) k).eq, ← pow_succ]
  have htr_im : (Matrix.trace ((Aᴴ * A) ^ j)).im = 0 := by
    have hconj := congrArg Matrix.trace hPj.eq
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_eq_iff_im] at hconj
    exact hconj
  have htr_re : 0 ≤ (Matrix.trace ((Aᴴ * A) ^ j)).re := by
    have hspec : (hP.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) *
        (hP.eigenvectorUnitary : Matrix n n ℂ)ᴴ = Aᴴ * A := by
      have hs := hP.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      exact hs.symm
    have hUU : (hP.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hP.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.coe_star_mul_self hP.eigenvectorUnitary
    have hpow_spec : ∀ m : ℕ, (hP.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i ↦ ((hP.eigenvalues i ^ m : ℝ) : ℂ)) *
        (hP.eigenvectorUnitary : Matrix n n ℂ)ᴴ = (Aᴴ * A) ^ m := by
      intro m
      induction m with
      | zero =>
          simp only [pow_zero, Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
          exact Unitary.coe_mul_star_self hP.eigenvectorUnitary
      | succ k ih =>
          have hdiag : Matrix.diagonal (fun i ↦ ((hP.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) =
              Matrix.diagonal (fun i ↦ ((hP.eigenvalues i ^ k : ℝ) : ℂ)) *
                Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext i; push_cast; rw [pow_succ]
          calc (hP.eigenvectorUnitary : Matrix n n ℂ) *
                Matrix.diagonal (fun i ↦ ((hP.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) *
                (hP.eigenvectorUnitary : Matrix n n ℂ)ᴴ
              = (hP.eigenvectorUnitary : Matrix n n ℂ) *
                  (Matrix.diagonal (fun i ↦ ((hP.eigenvalues i ^ k : ℝ) : ℂ)) *
                    ((hP.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
                      (hP.eigenvectorUnitary : Matrix n n ℂ) *
                      Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ)))) *
                  (hP.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
                  rw [hUU, Matrix.one_mul, hdiag]
            _ = ((hP.eigenvectorUnitary : Matrix n n ℂ) *
                  Matrix.diagonal (fun i ↦ ((hP.eigenvalues i ^ k : ℝ) : ℂ)) *
                  (hP.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
                  ((hP.eigenvectorUnitary : Matrix n n ℂ) *
                    Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) *
                    (hP.eigenvectorUnitary : Matrix n n ℂ)ᴴ) := by
                  simp only [Matrix.mul_assoc]
            _ = (Aᴴ * A) ^ (k + 1) := by rw [ih, hspec, ← pow_succ]
    rw [← hpow_spec j, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal,
      Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ by
      simp only [Complex.ofReal_re]
      exact pow_nonneg (hP_pos.eigenvalues_nonneg i) j
  exact ⟨htr_im, htr_re⟩

private lemma hasDerivAt_matrix_trace_gramPow {n : Type*} [Fintype n] [DecidableEq n]
    {j : ℕ} (hj : 1 ≤ j) (B E : Matrix n n ℂ) :
    HasDerivAt
      (fun t : ℝ ↦ (Matrix.trace (((B + (t : ℂ) • E)ᴴ * (B + (t : ℂ) • E)) ^ j)).re)
      (2 * (j : ℝ) * (Matrix.trace (Eᴴ * ((B * Bᴴ) ^ (j - 1) * B))).re) 0 := by
  let P : Matrix n n ℂ := Bᴴ * B
  let Q : Matrix n n ℂ := Eᴴ * B + Bᴴ * E
  let S : Matrix n n ℂ := Eᴴ * E
  have hd_prod : ∀ t : ℝ,
      (B + (t : ℂ) • E)ᴴ * (B + (t : ℂ) • E) =
        P + (t : ℂ) • Q + ((t ^ 2 : ℝ) : ℂ) • S := by
    intro t
    have hadj : (B + (t : ℂ) • E)ᴴ = Bᴴ + (t : ℂ) • Eᴴ := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal]
    rw [hadj]
    dsimp [P, Q, S]
    simp only [add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_add, smul_smul, sq]
    module
  let term : Fin 3 → Matrix n n ℂ := ![P, Q, S]
  let weight : (Fin j → Fin 3) → ℕ := fun u ↦ ∑ i : Fin j, (u i).1
  let wordProd : ∀ {m : ℕ}, (Fin m → Fin 3) → Matrix n n ℂ :=
    fun u ↦ (List.ofFn fun i ↦ term (u i)).prod
  have hprod_expand : ∀ (m : ℕ) (t : ℝ),
      (P + (t : ℂ) • Q + ((t ^ 2 : ℝ) : ℂ) • S) ^ m =
        ∑ u : Fin m → Fin 3,
          ((t ^ (∑ i : Fin m, (u i).1) : ℝ) : ℂ) • wordProd u := by
    intro m t
    have hsum3 : P + (t : ℂ) • Q + ((t ^ 2 : ℝ) : ℂ) • S =
        ∑ k : Fin 3, ((t ^ k.1 : ℝ) : ℂ) • term k := by
      simp [Fin.sum_univ_three, term, add_assoc]
    rw [hsum3]
    clear hsum3
    induction m with
    | zero =>
        simp only [pow_zero]
        rw [Finset.sum_eq_single (fun i ↦ Fin.elim0 i)]
        · simp [wordProd]
        · intro u _ hu; exfalso; apply hu; ext i; exact Fin.elim0 i
        · intro h; exfalso; apply h; exact Finset.mem_univ _
    | succ k ih =>
        rw [pow_succ', ih, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun (p : Fin 3 × (Fin k → Fin 3)) _ ↦ Fin.cons p.1 p.2)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ _ p₂ _ h ↦ Prod.ext
            (Fin.ext (congrArg Fin.val (congrFun h 0)))
            (funext fun i ↦ Fin.ext (congrArg Fin.val (congrFun h i.succ))))
          (fun u _ ↦ ⟨(u 0, Fin.tail u), Finset.mem_univ _, Fin.cons_self_tail u⟩)
          (fun p _ ↦ ?_)
        simp only [wordProd, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ,
          Fin.cons_zero, Fin.cons_succ, pow_add, Complex.ofReal_mul, smul_smul,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
        rw [mul_comm ((t ^ ∑ i : Fin k, (p.2 i).1 : ℝ) : ℂ)]
  let c_coeff : (Fin j → Fin 3) → ℝ := fun u ↦ (Matrix.trace (wordProd u)).re
  have hcoeff_sum : ∀ t : ℝ,
      (Matrix.trace (((B + (t : ℂ) • E)ᴴ * (B + (t : ℂ) • E)) ^ j)).re =
        ∑ u : Fin j → Fin 3, t ^ weight u * c_coeff u := by
    intro t
    rw [hd_prod t, hprod_expand j t, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [c_coeff, weight, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  let U0 := Finset.univ.filter (fun u : Fin j → Fin 3 ↦ weight u = 0)
  let U1 := Finset.univ.filter (fun u : Fin j → Fin 3 ↦ weight u = 1)
  let U2 := Finset.univ.filter (fun u : Fin j → Fin 3 ↦ 2 ≤ weight u)
  have hU0_eq : ∑ u ∈ U0, c_coeff u = (Matrix.trace (P ^ j)).re := by
    rw [Finset.sum_eq_single (fun _ ↦ 0)]
    · simp [c_coeff, wordProd, term, List.ofFn_const, List.prod_replicate]
    · intro u hu hne
      simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and, weight] at hu
      exfalso; apply hne; ext i
      exact Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ Nat.zero_le _) |>.mp hu i
        (Finset.mem_univ i)
    · intro hnot; exfalso; apply hnot; simp [U0, weight]
  have hU1_eq : ∑ u ∈ U1, c_coeff u =
      2 * (j : ℝ) * (Matrix.trace (Eᴴ * ((B * Bᴴ) ^ (j - 1) * B))).re := by
    have hbij : ∑ r ∈ Finset.range j, (Matrix.trace (P ^ r * Q * P ^ (j - 1 - r))).re =
        ∑ u ∈ U1, c_coeff u := by
      refine Finset.sum_bij (fun r _ ↦ fun i : Fin j ↦ if i.1 = r then 1 else 0)
        (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_) (fun u hu ↦ ?_) (fun r hr ↦ ?_)
      · simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and, weight, Finset.mem_range]
          at hr ⊢
        have hsum_ite : (∑ i : Fin j, (if i.1 = r then (1 : Fin 3) else 0).1) =
            ∑ i : Fin j, if i = ⟨r, hr⟩ then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i = ⟨r, hr⟩
          · subst hi; simp
          · have hne : i.1 ≠ r := fun h ↦ hi (Fin.ext h)
            simp [hi, hne]
        rw [hsum_ite, Finset.sum_ite_eq']
        simp
      · have hr₁_lt : r₁ < j := Finset.mem_range.mp hr₁
        have hval := congrFun h ⟨r₁, hr₁_lt⟩
        simp only [↓reduceIte] at hval
        split_ifs at hval with heq
        · exact heq
        · exact absurd (congrArg Fin.val hval) (by simp)
      · simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and, weight] at hu
        have hex : ∃ i₀ : Fin j, (u i₀).1 = 1 ∧ ∀ i : Fin j, i ≠ i₀ → (u i).1 = 0 := by
          by_contra! hall
          have hle : ∀ i : Fin j, (u i).1 ≤ 1 := fun i ↦ by
            have hle1 : (u i).1 ≤ ∑ r : Fin j, (u r).1 :=
              Finset.single_le_sum (f := fun r : Fin j ↦ (u r).1)
                (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
          have hne0 : ∃ i₀ : Fin j, (u i₀).1 ≠ 0 := by
            by_contra! h0
            simp [h0] at hu
          obtain ⟨i₀, hi₀⟩ := hne0
          have hi₀_eq : (u i₀).1 = 1 := by have := hle i₀; omega
          obtain ⟨i₁, hi₁_ne, hi₁_pos⟩ := hall i₀ hi₀_eq
          have hge2 : 2 ≤ ∑ r : Fin j, (u r).1 := by
            have hsub : ({i₀, i₁} : Finset (Fin j)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun r : Fin j ↦ (u r).1) hsub (fun r _ _ ↦ Nat.zero_le _)
            rw [Finset.sum_pair hi₁_ne.symm] at hsum2
            omega
          omega
        obtain ⟨i₀, hi₀_1, hi₀_0⟩ := hex
        refine ⟨i₀.1, Finset.mem_range.mpr i₀.2, ?_⟩
        ext i
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte]; exact hi₀_1.symm
        · have hne_val : i.1 ≠ i₀.1 := fun h ↦ hi (Fin.ext h)
          simp only [hne_val, ↓reduceIte]
          exact (hi₀_0 i hi).symm
      · have hr_lt : r < j := Finset.mem_range.mp hr
        dsimp [c_coeff, wordProd]
        congr 2
        have hprod : ∀ (m : ℕ) (s : ℕ) (hs : s < m),
            (List.ofFn fun i : Fin m ↦ term (if i.1 = s then (1 : Fin 3) else 0)).prod =
              P ^ s * Q * P ^ (m - 1 - s) := by
          intro m
          induction m with
          | zero => intro s hs; omega
          | succ k ih =>
              intro s hs
              rw [List.ofFn_succ, List.prod_cons]
              rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
              · simp only [Fin.val_zero, ↓reduceIte, term, Matrix.cons_val_zero,
                  Matrix.cons_val_one, pow_zero, one_mul, Nat.sub_zero]
                have htail : (List.ofFn fun i : Fin k ↦
                    (![P, Q, S] : Fin 3 → Matrix n n ℂ)
                      (if (i.succ).1 = 0 then 1 else 0)).prod = P ^ k := by
                  simp [List.ofFn_const, List.prod_replicate]
                rw [htail, Nat.add_sub_cancel]
              · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
                have hs'_lt : s' < k := Nat.lt_of_succ_lt_succ hs
                have h0 : ¬ ((0 : Fin (k + 1)).1 = s' + 1) := by simp
                simp only [h0, ↓reduceIte, term, Matrix.cons_val_zero, Fin.val_succ,
                  Nat.succ_inj]
                rw [ih s' hs'_lt]
                have hexp : k + 1 - 1 - s'.succ = k - 1 - s' := by omega
                rw [hexp, pow_succ', ← mul_assoc, ← mul_assoc]
        exact (hprod j r hr_lt).symm
    rw [← hbij]
    have hterm_eq : ∀ r ∈ Finset.range j,
        (Matrix.trace (P ^ r * Q * P ^ (j - 1 - r))).re =
          2 * (Matrix.trace (Eᴴ * ((B * Bᴴ) ^ (j - 1) * B))).re := by
      intro r hr
      have hr_lt : r < j := Finset.mem_range.mp hr
      have hsum_exp : (j - 1 - r) + r = j - 1 := by omega
      have hcyc : Matrix.trace (P ^ r * Q * P ^ (j - 1 - r)) =
          Matrix.trace (Q * P ^ (j - 1)) := by
        rw [Matrix.mul_assoc (P ^ r), Matrix.trace_mul_comm (P ^ r),
          Matrix.mul_assoc Q, ← pow_add, hsum_exp]
      rw [hcyc]
      dsimp [Q, P]
      rw [add_mul, Matrix.trace_add, Complex.add_re]
      have ht1 : Eᴴ * B * (Bᴴ * B) ^ (j - 1) = Eᴴ * ((B * Bᴴ) ^ (j - 1) * B) := by
        have hshift : ∀ m : ℕ, (B * Bᴴ) ^ m * B = B * (Bᴴ * B) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
              calc (B * Bᴴ) ^ (m + 1) * B
                  = ((B * Bᴴ) ^ m * (B * Bᴴ)) * B := by rw [pow_succ]
                _ = ((B * Bᴴ) ^ m * B) * (Bᴴ * B) := by simp only [Matrix.mul_assoc]
                _ = (B * (Bᴴ * B) ^ m) * (Bᴴ * B) := by rw [ih]
                _ = B * ((Bᴴ * B) ^ m * (Bᴴ * B)) := by simp only [Matrix.mul_assoc]
                _ = B * (Bᴴ * B) ^ (m + 1) := by rw [← pow_succ]
        rw [Matrix.mul_assoc, hshift (j - 1)]
      have ht2 : (Matrix.trace (Bᴴ * E * (Bᴴ * B) ^ (j - 1))).re =
          (Matrix.trace (Eᴴ * ((B * Bᴴ) ^ (j - 1) * B))).re := by
        rw [Matrix.trace_mul_comm (Bᴴ * E), ← Matrix.mul_assoc ((Bᴴ * B) ^ (j - 1)) Bᴴ E]
        have hadj_eq : ((Bᴴ * B) ^ (j - 1) * Bᴴ * E)ᴴ = Eᴴ * ((B * Bᴴ) ^ (j - 1) * B) := by
          have hpow_conj : ((Bᴴ * B) ^ (j - 1))ᴴ = (Bᴴ * B) ^ (j - 1) := by
            have h1 : (Bᴴ * B)ᴴ = Bᴴ * B := (Matrix.isHermitian_conjTranspose_mul_self B).eq
            induction j - 1 with
            | zero => simp
            | succ k ih =>
                rw [pow_succ, Matrix.conjTranspose_mul, h1, ih,
                  ← (Commute.pow_self (Bᴴ * B) k).eq, ← pow_succ]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hpow_conj]
          exact congrArg (Eᴴ * ·) (by
            have hshift : (B * Bᴴ) ^ (j - 1) * B = B * (Bᴴ * B) ^ (j - 1) := by
              induction j - 1 with
              | zero => simp
              | succ m ih =>
                  calc (B * Bᴴ) ^ (m + 1) * B
                      = ((B * Bᴴ) ^ m * (B * Bᴴ)) * B := by rw [pow_succ]
                    _ = ((B * Bᴴ) ^ m * B) * (Bᴴ * B) := by simp only [Matrix.mul_assoc]
                    _ = (B * (Bᴴ * B) ^ m) * (Bᴴ * B) := by rw [ih]
                    _ = B * ((Bᴴ * B) ^ m * (Bᴴ * B)) := by simp only [Matrix.mul_assoc]
                    _ = B * (Bᴴ * B) ^ (m + 1) := by rw [← pow_succ]
            exact hshift.symm)
        have htr := congrArg (fun M : Matrix n n ℂ ↦ (Matrix.trace M).re) hadj_eq
        rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re] at htr
        exact htr
      rw [ht1, ht2]
      ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hpoly : ∃ (rem : ℝ → ℝ) (C : ℝ),
      (∀ t : ℝ,
        (Matrix.trace (((B + (t : ℂ) • E)ᴴ * (B + (t : ℂ) • E)) ^ j)).re =
        (Matrix.trace (P ^ j)).re +
          t * (2 * (j : ℝ) * (Matrix.trace (Eᴴ * ((B * Bᴴ) ^ (j - 1) * B))).re) +
          t ^ 2 * rem t) ∧
      (∀ t : ℝ, |t| ≤ 1 → |rem t| ≤ C) := by
    refine ⟨fun t ↦ ∑ u ∈ U2, t ^ (weight u - 2) * c_coeff u,
      ∑ u ∈ U2, |c_coeff u|, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hcoeff_sum t]
      have hpart : (Finset.univ : Finset (Fin j → Fin 3)) = U0 ∪ U1 ∪ U2 := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_union, U0, U1, U2, Finset.mem_filter, true_and,
          true_iff]
        omega
      have hdisj01 : Disjoint U0 U1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
      have hdisj012 : Disjoint (U0 ∪ U1) U2 :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ by omega,
           Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
      rw [hpart, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
      have hs0 : ∑ u ∈ U0, t ^ weight u * c_coeff u = (Matrix.trace (P ^ j)).re := by
        rw [← hU0_eq]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [hu]
      have hs1 : ∑ u ∈ U1, t ^ weight u * c_coeff u =
          t * (2 * (j : ℝ) * (Matrix.trace (Eᴴ * ((B * Bᴴ) ^ (j - 1) * B))).re) := by
        rw [← hU1_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [hu]
      have hs2 : ∑ u ∈ U2, t ^ weight u * c_coeff u =
          t ^ 2 * ∑ u ∈ U2, t ^ (weight u - 2) * c_coeff u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hu]
      rw [hs0, hs1, hs2]
    · calc |∑ u ∈ U2, t ^ (weight u - 2) * c_coeff u|
          ≤ ∑ u ∈ U2, |t ^ (weight u - 2) * c_coeff u| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u ∈ U2, |t| ^ (weight u - 2) * |c_coeff u| := by
              refine Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_pow]
        _ ≤ ∑ u ∈ U2, 1 * |c_coeff u| := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              exact mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg t) ht) (abs_nonneg _)
        _ = ∑ u ∈ U2, |c_coeff u| := by simp
  obtain ⟨rem, C, hrem_eq, hrem_bd⟩ := hpoly
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope : ∀ᶠ t : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      t⁻¹ • ((Matrix.trace (((B + ((0 + t : ℝ) : ℂ) • E)ᴴ *
          (B + ((0 + t : ℝ) : ℂ) • E)) ^ j)).re -
        (Matrix.trace (((B + ((0 : ℝ) : ℂ) • E)ᴴ *
          (B + ((0 : ℝ) : ℂ) • E)) ^ j)).re) =
        (2 * (j : ℝ) * (Matrix.trace (Eᴴ * ((B * Bᴴ) ^ (j - 1) * B))).re) + t * rem t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := by simpa using ht
    have h0 : (Matrix.trace (((B + ((0 : ℝ) : ℂ) • E)ᴴ *
          (B + ((0 : ℝ) : ℂ) • E)) ^ j)).re = (Matrix.trace (P ^ j)).re := by
      simp [P]
    rw [zero_add, h0, hrem_eq t, smul_eq_mul]
    field_simp [ht_ne]
    ring
  have htend_rem : Tendsto (fun t : ℝ ↦ t * rem t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hC0 : 0 ≤ C := (abs_nonneg (rem 0)).trans (hrem_bd 0 (by norm_num))
    refine ⟨min 1 (ε / (C + 1)),
      lt_min zero_lt_one (div_pos hε (by positivity)), fun {t} _ ht_lt ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht_lt ⊢
    have ht1 : |t| ≤ 1 := (lt_of_lt_of_le ht_lt (min_le_left _ _)).le
    have htε : |t| < ε / (C + 1) := lt_of_lt_of_le ht_lt (min_le_right _ _)
    calc |t * rem t| = |t| * |rem t| := abs_mul _ _
      _ ≤ |t| * C := mul_le_mul_of_nonneg_left (hrem_bd t ht1) (abs_nonneg t)
      _ ≤ |t| * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
      _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right htε (by positivity)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have htend_sum :
      Tendsto (fun t : ℝ ↦
        (2 * (j : ℝ) * (Matrix.trace (Eᴴ * ((B * Bᴴ) ^ (j - 1) * B))).re) + t * rem t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (𝓝 (2 * (j : ℝ) * (Matrix.trace (Eᴴ * ((B * Bᴴ) ^ (j - 1) * B))).re)) := by
    simpa using tendsto_const_nhds.add htend_rem
  exact htend_sum.congr' (hslope.mono fun t ht ↦ ht.symm)

/-- **Remark 4.6 (`main.tex:1370-1374`) — Matrix Schatten-$C_{2j}$ majorant theorem**:
for any finite index type `n`, integer $j \ge 1$, and matrix $A \in M_n(\mathbb{C})$, setting
$C = (A A^H)^{j-1} A$, there exists an entrywise nonnegative matrix $B \in M_n(\mathbb{C})$ such
that:
1. $B_{rs} \ge 0$ ($\mathrm{Im}\,B_{rs} = 0$ and $\mathrm{Re}\,B_{rs} \ge 0$) for all $r, s$;
2. $B_{rs} = 0$ whenever $C_{rs} = 0$;
3. $\mathrm{Tr}((B^H B)^j) = \mathrm{Tr}((A^H A)^j)$;
4. $((B B^H)^{j-1} B)_{rs} \ge |C_{rs}|$ for all $r, s$. -/
theorem theorem_light_matrix {n : Type*} [Fintype n] [DecidableEq n] {j : ℕ} (hj : 1 ≤ j)
    (A : Matrix n n ℂ) :
    let C : Matrix n n ℂ := (A * Aᴴ) ^ (j - 1) * A
    ∃ B : Matrix n n ℂ,
      (∀ r s : n, (B r s).im = 0 ∧ 0 ≤ (B r s).re) ∧
      (∀ r s : n, C r s = 0 → B r s = 0) ∧
      Matrix.trace ((Bᴴ * B) ^ j) = Matrix.trace ((Aᴴ * A) ^ j) ∧
      (∀ r s : n, (((B * Bᴴ) ^ (j - 1) * B) r s).im = 0 ∧
        ‖C r s‖ ≤ (((B * Bᴴ) ^ (j - 1) * B) r s).re) := by
  intro C
  have hj_ne0 : j ≠ 0 := by omega
  by_cases hC_zero : C = 0
  · refine ⟨0, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, ?_, fun r s ↦ ?_⟩
    · have h0B : ((0 : Matrix n n ℂ)ᴴ * 0) ^ j = 0 := by simp [hj_ne0]
      have hA_eq : (Aᴴ * A) ^ j = Aᴴ * C := by
        dsimp [C]
        have hshift : ∀ k : ℕ, Aᴴ * ((A * Aᴴ) ^ k * A) = (Aᴴ * A) ^ (k + 1) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
              calc Aᴴ * ((A * Aᴴ) ^ (k + 1) * A)
                  = Aᴴ * (((A * Aᴴ) * (A * Aᴴ) ^ k) * A) := by rw [pow_succ']
                _ = (Aᴴ * A) * (Aᴴ * ((A * Aᴴ) ^ k * A)) := by simp only [Matrix.mul_assoc]
                _ = (Aᴴ * A) * (Aᴴ * A) ^ (k + 1) := by rw [ih]
                _ = (Aᴴ * A) ^ (k + 2) := by rw [← pow_succ']
        rw [hshift (j - 1), Nat.sub_add_cancel hj]
      rw [h0B, hA_eq, hC_zero, Matrix.mul_zero]
    · rw [hC_zero]; simp
  · let S : Finset (n × n) := Finset.univ.filter fun p ↦ C p.1 p.2 ≠ 0
    have hS_nonempty : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      apply hC_zero
      ext r s
      by_contra hne
      have hm : (r, s) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hempty] at hm
      exact Finset.notMem_empty _ hm
    let M : ℝ := (Matrix.trace ((Aᴴ * A) ^ j)).re
    have hM_im : (Matrix.trace ((Aᴴ * A) ^ j)).im = 0 := (matrix_trace_gramPow_re_im A j).1
    have hM_nonneg : 0 ≤ M := (matrix_trace_gramPow_re_im A j).2
    have hM_pos : 0 < M := by
      obtain ⟨p₀, hp₀⟩ := hS_nonempty
      have hC0_ne : C p₀.1 p₀.2 ≠ 0 := (Finset.mem_filter.mp hp₀).2
      let E₀ : Matrix n n ℂ := Matrix.single p₀.1 p₀.2 1
      have hE₀_gram : Matrix.trace ((E₀ᴴ * E₀) ^ j) = 1 := by
        have hE_prod : E₀ᴴ * E₀ = Matrix.single p₀.2 p₀.2 (1 : ℂ) := by
          ext r s
          simp only [E₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
            Complex.star_def, apply_ite (starRingEnd ℂ), map_one, map_zero, mul_ite, mul_zero,
            mul_one]
          by_cases h : p₀.2 = r ∧ p₀.2 = s
          · rw [Finset.sum_eq_single p₀.1]
            · simp [h]
            · intro t _ ht; simp [ht.symm]
            · intro hnot; exact absurd (Finset.mem_univ p₀.1) hnot
          · have hzero : ∀ t : n,
                (if p₀.1 = t ∧ p₀.2 = s then
                  if p₀.1 = t ∧ p₀.2 = r then (1 : ℂ) else 0 else 0) = 0 := by
              intro t
              split_ifs with h1 h2
              · exfalso; exact h ⟨h2.2, h1.2⟩
              · rfl
              · rfl
            rw [Finset.sum_congr rfl fun t _ ↦ hzero t, Finset.sum_const_zero]
            simp [h]
        have hpow_single : ∀ m : ℕ, 1 ≤ m →
            (Matrix.single p₀.2 p₀.2 (1 : ℂ)) ^ m = Matrix.single p₀.2 p₀.2 1 := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ k _ ih =>
              rw [pow_succ, ih]
              ext r s
              simp only [Matrix.mul_apply, Matrix.single_apply]
              by_cases h : p₀.2 = r ∧ p₀.2 = s
              · rw [Finset.sum_eq_single p₀.2]
                · simp [h]
                · intro t _ ht; simp [ht.symm]
                · intro hnot; exact absurd (Finset.mem_univ p₀.2) hnot
              · have hzero : ∀ t : n,
                    ((if p₀.2 = r ∧ p₀.2 = t then (1 : ℂ) else 0) *
                      (if p₀.2 = t ∧ p₀.2 = s then (1 : ℂ) else 0)) = 0 := by
                  intro t
                  split_ifs with h1 h2
                  · exfalso; exact h ⟨h1.1, h2.2⟩
                  · simp
                  · simp
                  · simp
                rw [Finset.sum_congr rfl fun t _ ↦ hzero t, Finset.sum_const_zero]
                simp [h]
        rw [hE_prod, hpow_single j hj, Matrix.trace]
        simp only [Matrix.diag, Matrix.single_apply]
        rw [Finset.sum_eq_single p₀.2]
        · simp
        · intro s _ hs; simp [hs.symm]
        · intro hnot; exact absurd (Finset.mem_univ p₀.2) hnot
      have hh := schatten_trace_hoelder hj A E₀
      rw [Matrix.mul_assoc E₀ᴴ, matrix_trace_single_conjTranspose_mul, hE₀_gram,
        Complex.one_re, Real.one_rpow, one_mul] at hh
      by_contra hM_le
      push Not at hM_le
      have hM_eq0 : M = 0 := le_antisymm hM_le hM_nonneg
      have hexp_ne0 : (2 * (j : ℝ) - 1) / (2 * (j : ℝ)) ≠ 0 := by
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
        have hnum : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
        positivity
      change ‖C p₀.1 p₀.2‖ ≤ M ^ ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) at hh
      rw [hM_eq0, Real.zero_rpow hexp_ne0] at hh
      exact hC0_ne (norm_le_zero_iff.mp hh)
    let embed : (S → ℝ) → Matrix n n ℂ :=
      fun x ↦ ∑ s : S, Matrix.single s.1.1 s.1.2 (x s : ℂ)
    have hembed_apply : ∀ (x : S → ℝ) (r s : n),
        embed x r s = if h : (r, s) ∈ S then (x ⟨(r, s), h⟩ : ℂ) else 0 := by
      intro x r s
      dsimp [embed]
      simp only [Matrix.sum_apply, Matrix.single_apply]
      by_cases h : (r, s) ∈ S
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨(r, s), h⟩]
        · simp
        · intro s' _ hs'
          have hne : ¬ (s'.1.1 = r ∧ s'.1.2 = s) := by
            intro ⟨h1, h2⟩
            apply hs'
            ext <;> simp [h1, h2]
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [h, ↓reduceDIte]
        refine Finset.sum_eq_zero fun s' _ ↦ ?_
        have hne : ¬ (s'.1.1 = r ∧ s'.1.2 = s) := by
          intro ⟨h1, h2⟩
          apply h
          rw [← h1, ← h2]
          exact s'.2
        simp [hne]
    have hembed_nonneg : ∀ x : S → ℝ, (∀ s : S, 0 ≤ x s) → IsNonnegEntry (embed x) := by
      intro x hx r s
      rw [hembed_apply]
      split_ifs with h
      · exact ⟨rfl, hx ⟨(r, s), h⟩⟩
      · simp
    let Kset : Set (S → ℝ) :=
      {x : S → ℝ | (∀ s : S, 0 ≤ x s) ∧ (Matrix.trace (((embed x)ᴴ * embed x) ^ j)).re ≤ M}
    have hK_nonempty : Kset.Nonempty := by
      refine ⟨0, fun _ ↦ le_rfl, ?_⟩
      have he0 : embed 0 = 0 := by ext r s; simp [hembed_apply]
      rw [he0, Matrix.conjTranspose_zero, Matrix.zero_mul, zero_pow hj_ne0, Matrix.trace_zero,
        Complex.zero_re]
      exact hM_nonneg
    have hcont_sumC : ∀ (s : Finset n) (f : n → (S → ℝ) → ℂ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hcont_entry : ∀ (m : ℕ) (r s : n),
        Continuous (fun x : S → ℝ ↦ (((embed x)ᴴ * embed x) ^ m) r s) := by
      have hembed_cont : ∀ r s : n, Continuous (fun x : S → ℝ ↦ embed x r s) := by
        intro r s
        simp_rw [hembed_apply]
        by_cases h : (r, s) ∈ S
        · simp only [h, ↓reduceDIte]
          exact Complex.continuous_ofReal.comp (continuous_apply (⟨(r, s), h⟩ : S))
        · simp only [h, ↓reduceDIte]
          exact continuous_const
      have hprod_cont : ∀ r s : n,
          Continuous (fun x : S → ℝ ↦ ((embed x)ᴴ * embed x) r s) := by
        intro r s
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
        exact hcont_sumC Finset.univ
          (fun t x ↦ starRingEnd ℂ (embed x t r) * embed x t s) fun t _ ↦
          (Complex.continuous_conj.comp (hembed_cont t r)).mul (hembed_cont t s)
      intro m
      induction m with
      | zero =>
          intro r s; simp only [pow_zero]; exact continuous_const
      | succ m ih =>
          intro r s
          simp_rw [pow_succ, Matrix.mul_apply]
          exact hcont_sumC Finset.univ
            (fun t x ↦ (((embed x)ᴴ * embed x) ^ m) r t * ((embed x)ᴴ * embed x) t s)
            fun t _ ↦ (ih r t).mul (hprod_cont t s)
    have hgram_cont : Continuous
        (fun x : S → ℝ ↦ (Matrix.trace (((embed x)ᴴ * embed x) ^ j)).re) := by
      apply Complex.continuous_re.comp
      simp only [Matrix.trace, Matrix.diag]
      exact hcont_sumC Finset.univ
        (fun i x ↦ (((embed x)ᴴ * embed x) ^ j) i i) fun i _ ↦ hcont_entry j i i
    have hK_closed : IsClosed Kset := by
      have h1 : IsClosed {x : S → ℝ | ∀ s : S, 0 ≤ x s} := by
        have heq : {x : S → ℝ | ∀ s : S, 0 ≤ x s} =
            ⋂ s : S, {x : S → ℝ | 0 ≤ x s} := by ext x; simp
        rw [heq]
        exact isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)
      exact h1.inter (isClosed_le hgram_cont continuous_const)
    have hcoord_bound : ∀ x ∈ Kset, ∀ s : S, ‖x s‖ ≤ (M + 1) ^ (1 / (2 * (j : ℝ))) := by
      intro x hx s
      have hx_nonneg := hx.1 s
      rw [Real.norm_eq_abs, abs_of_nonneg hx_nonneg]
      let k_s : Matrix n n ℂ := Matrix.single s.1.1 s.1.2 (x s : ℂ)
      have hdom_s : ∀ r t : n, ‖k_s r t‖ ≤ (embed x r t).re := by
        intro r t
        dsimp [k_s]
        rw [Matrix.single_apply, hembed_apply]
        by_cases h : s.1.1 = r ∧ s.1.2 = t
        · have hm : (r, t) ∈ S := by rw [← h.1, ← h.2]; exact s.2
          have hs_eq : (⟨(r, t), hm⟩ : S) = s := by ext <;> simp [h.1, h.2]
          simp only [h, and_self, ↓reduceIte, hm, ↓reduceDIte, hs_eq, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hx_nonneg, Complex.ofReal_re, le_refl]
        · simp only [h, ↓reduceIte, norm_zero]
          split_ifs with hrt
          · exact hx.1 ⟨(r, t), hrt⟩
          · simp
      have hgram_ks : (Matrix.trace ((k_sᴴ * k_s) ^ j)).re = (x s) ^ (2 * j) := by
        have hks_prod : k_sᴴ * k_s = Matrix.single s.1.2 s.1.2 (((x s) ^ 2 : ℝ) : ℂ) := by
          ext r t
          simp only [k_s, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
            Complex.star_def, apply_ite (starRingEnd ℂ), map_zero, Complex.conj_ofReal]
          by_cases h : s.1.2 = r ∧ s.1.2 = t
          · rw [Finset.sum_eq_single s.1.1]
            · simp [h, sq]
            · intro u _ hu; simp [hu.symm]
            · intro hnot; exact absurd (Finset.mem_univ s.1.1) hnot
          · have hzero : ∀ u : n,
                ((if s.1.1 = u ∧ s.1.2 = r then (x s : ℂ) else 0) *
                  if s.1.1 = u ∧ s.1.2 = t then (x s : ℂ) else 0) = 0 := by
              intro u; split_ifs with h1 h2
              · exfalso; exact h ⟨h1.2, h2.2⟩
              · simp
              · simp
              · simp
            rw [Finset.sum_congr rfl fun u _ ↦ hzero u, Finset.sum_const_zero]
            simp [h]
        have hpow_diag : ∀ m : ℕ, 1 ≤ m →
            (Matrix.single s.1.2 s.1.2 (((x s) ^ 2 : ℝ) : ℂ)) ^ m =
              Matrix.single s.1.2 s.1.2 (((x s) ^ (2 * m) : ℝ) : ℂ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ k _ ih =>
              rw [pow_succ, ih]
              ext r t
              simp only [Matrix.mul_apply, Matrix.single_apply]
              by_cases h : s.1.2 = r ∧ s.1.2 = t
              · have hrt : r = t := h.1.symm.trans h.2
                rw [Finset.sum_eq_single s.1.2]
                · simp only [h, hrt, and_self, ↓reduceIte]
                  rw [← Complex.ofReal_mul, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by omega]
                · intro u _ hu; simp [hu.symm]
                · intro hnot; exact absurd (Finset.mem_univ s.1.2) hnot
              · have hzero : ∀ u : n,
                    ((if s.1.2 = r ∧ s.1.2 = u then (((x s) ^ (2 * k) : ℝ) : ℂ) else 0) *
                      if s.1.2 = u ∧ s.1.2 = t then (((x s) ^ 2 : ℝ) : ℂ) else 0) = 0 := by
                  intro u; split_ifs with h1 h2
                  · exfalso; exact h ⟨h1.1, h2.2⟩
                  · simp
                  · simp
                  · simp
                rw [Finset.sum_congr rfl fun u _ ↦ hzero u, Finset.sum_const_zero]
                simp [h]
        rw [hks_prod, hpow_diag j hj, Matrix.trace]
        simp only [Matrix.diag, Matrix.single_apply, Complex.re_sum]
        rw [Finset.sum_eq_single s.1.2]
        · simp only [and_self, ↓reduceIte]
          rw [Complex.ofReal_re]
        · intro t _ ht; simp [ht.symm]
        · intro hnot; exact absurd (Finset.mem_univ s.1.2) hnot
      have hle_M : (x s) ^ (2 * j) ≤ M := by
        rw [← hgram_ks]
        exact (matrix_trace_gramPow_re_le (hembed_nonneg x hx.1) hdom_s j).trans hx.2
      have hle_M1 : (x s) ^ (2 * j) ≤ M + 1 := by linarith
      calc x s = ((x s) ^ (2 * j)) ^ (1 / (2 * (j : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_nonneg, Nat.cast_mul, Nat.cast_ofNat,
              mul_one_div_cancel (by positivity), Real.rpow_one]
        _ ≤ (M + 1) ^ (1 / (2 * (j : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hle_M1 (by positivity)
    have hK_bounded : Bornology.IsBounded Kset := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : S → ℝ)]
      refine ⟨(M + 1) ^ (1 / (2 * (j : ℝ))), fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      exact hcoord_bound x hx
    have hK_compact : IsCompact Kset :=
      Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bounded⟩
    let obj : (S → ℝ) → ℝ := fun x ↦ ∑ s : S, x s * ‖C s.1.1 s.1.2‖
    have hcont_sumR : ∀ (s : Finset S) (f : S → (S → ℝ) → ℝ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hobj_cont : Continuous obj :=
      hcont_sumR Finset.univ (fun s x ↦ x s * ‖C s.1.1 s.1.2‖) fun s _ ↦
        (continuous_apply s).mul continuous_const
    obtain ⟨x₀, hx₀_K, hx₀_max⟩ :=
      hK_compact.exists_isMaxOn hK_nonempty hobj_cont.continuousOn
    let B₀ : Matrix n n ℂ := embed x₀
    have hB₀_nonneg : IsNonnegEntry B₀ := hembed_nonneg x₀ hx₀_K.1
    have hobj_pos : 0 < obj x₀ := by
      obtain ⟨p₀, hp₀⟩ := hS_nonempty
      let s₀ : S := ⟨p₀, hp₀⟩
      let t₀ : ℝ := M ^ (1 / (2 * (j : ℝ)))
      have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hM_pos _
      let x_test : S → ℝ := Pi.single s₀ t₀
      have hx_test_nonneg : ∀ s : S, 0 ≤ x_test s := by
        intro s
        dsimp [x_test]
        by_cases hs : s = s₀
        · subst hs; simp [ht₀_pos.le]
        · simp [Pi.single_eq_of_ne hs]
      have hemb_test : embed x_test = Matrix.single p₀.1 p₀.2 (t₀ : ℂ) := by
        ext r t
        rw [hembed_apply, Matrix.single_apply]
        by_cases hrt : (r, t) ∈ S
        · simp only [hrt, ↓reduceDIte]
          dsimp [x_test]
          by_cases h : p₀.1 = r ∧ p₀.2 = t
          · have hs : (⟨(r, t), hrt⟩ : S) = s₀ := by ext <;> simp [s₀, h.1, h.2]
            simp only [h, and_self, ↓reduceIte, hs, Pi.single_eq_same]
          · have hs : (⟨(r, t), hrt⟩ : S) ≠ s₀ := fun heq ↦ by
              apply h; refine ⟨?_, ?_⟩
              · exact congrArg (fun u : S ↦ u.1.1) heq.symm
              · exact congrArg (fun u : S ↦ u.1.2) heq.symm
            simp only [h, ↓reduceIte, Pi.single_eq_of_ne hs, Complex.ofReal_zero]
        · have hne : ¬ (p₀.1 = r ∧ p₀.2 = t) := fun h ↦ hrt (by rw [← h.1, ← h.2]; exact hp₀)
          simp [hrt, hne]
      have hgram_test : (Matrix.trace (((embed x_test)ᴴ * embed x_test) ^ j)).re = M := by
        rw [hemb_test]
        have hks_prod : (Matrix.single p₀.1 p₀.2 (t₀ : ℂ))ᴴ *
              Matrix.single p₀.1 p₀.2 (t₀ : ℂ) =
            Matrix.single p₀.2 p₀.2 (((t₀ ^ 2 : ℝ) : ℂ)) := by
          ext r t
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
            Complex.star_def, apply_ite (starRingEnd ℂ), map_zero, Complex.conj_ofReal]
          by_cases h : p₀.2 = r ∧ p₀.2 = t
          · rw [Finset.sum_eq_single p₀.1]
            · simp [h, sq]
            · intro u _ hu; simp [hu.symm]
            · intro hnot; exact absurd (Finset.mem_univ p₀.1) hnot
          · have hzero : ∀ u : n,
                ((if p₀.1 = u ∧ p₀.2 = r then (t₀ : ℂ) else 0) *
                  if p₀.1 = u ∧ p₀.2 = t then (t₀ : ℂ) else 0) = 0 := by
              intro u; split_ifs with h1 h2
              · exfalso; exact h ⟨h1.2, h2.2⟩
              · simp
              · simp
              · simp
            rw [Finset.sum_congr rfl fun u _ ↦ hzero u, Finset.sum_const_zero]
            simp [h]
        have hpow_diag : ∀ m : ℕ, 1 ≤ m →
            (Matrix.single p₀.2 p₀.2 (((t₀ ^ 2 : ℝ) : ℂ))) ^ m =
              Matrix.single p₀.2 p₀.2 (((t₀ ^ (2 * m) : ℝ) : ℂ)) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ k _ ih =>
              rw [pow_succ, ih]
              ext r t
              simp only [Matrix.mul_apply, Matrix.single_apply]
              by_cases h : p₀.2 = r ∧ p₀.2 = t
              · have hrt : r = t := h.1.symm.trans h.2
                rw [Finset.sum_eq_single p₀.2]
                · simp only [h, hrt, and_self, ↓reduceIte]
                  rw [← Complex.ofReal_mul, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by omega]
                · intro u _ hu; simp [hu.symm]
                · intro hnot; exact absurd (Finset.mem_univ p₀.2) hnot
              · have hzero : ∀ u : n,
                    ((if p₀.2 = r ∧ p₀.2 = u then ((t₀ ^ (2 * k) : ℝ) : ℂ) else 0) *
                      if p₀.2 = u ∧ p₀.2 = t then ((t₀ ^ 2 : ℝ) : ℂ) else 0) = 0 := by
                  intro u; split_ifs with h1 h2
                  · exfalso; exact h ⟨h1.1, h2.2⟩
                  · simp
                  · simp
                  · simp
                rw [Finset.sum_congr rfl fun u _ ↦ hzero u, Finset.sum_const_zero]
                simp [h]
        rw [hks_prod, hpow_diag j hj, Matrix.trace]
        simp only [Matrix.diag, Matrix.single_apply, Complex.re_sum]
        rw [Finset.sum_eq_single p₀.2]
        · simp only [and_self, ↓reduceIte, Complex.ofReal_re]
          dsimp [t₀]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, Nat.cast_mul, Nat.cast_ofNat,
            one_div_mul_cancel (by positivity), Real.rpow_one]
        · intro t _ ht; simp [ht.symm]
        · intro hnot; exact absurd (Finset.mem_univ p₀.2) hnot
      have hx_test_K : x_test ∈ Kset := ⟨hx_test_nonneg, hgram_test.le⟩
      have hobj_test : obj x_test = t₀ * ‖C p₀.1 p₀.2‖ := by
        dsimp [obj, x_test]
        rw [Finset.sum_eq_single s₀]
        · simp [s₀]
        · intro s _ hs; simp [Pi.single_eq_of_ne hs]
        · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
      have hc0_pos : 0 < ‖C p₀.1 p₀.2‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hp₀).2
      calc 0 < t₀ * ‖C p₀.1 p₀.2‖ := mul_pos ht₀_pos hc0_pos
        _ = obj x_test := hobj_test.symm
        _ ≤ obj x₀ := hx₀_max hx_test_K
    have hB₀_gram_eq : (Matrix.trace ((B₀ᴴ * B₀) ^ j)).re = M := by
      refine le_antisymm hx₀_K.2 ?_
      by_contra hlt
      push Not at hlt
      have hgram0_nonneg : 0 ≤ (Matrix.trace ((B₀ᴴ * B₀) ^ j)).re :=
        (matrix_trace_gramPow_re_im B₀ j).2
      let g0 := (Matrix.trace ((B₀ᴴ * B₀) ^ j)).re
      have hg0_lt : g0 < M := hlt
      let target : ℝ := (M + g0) / 2
      have htarget_pos : 0 < target := by dsimp [target]; linarith
      have htarget_lt : target < M := by dsimp [target]; linarith
      have hg0_lt_target : g0 < target := by dsimp [target]; linarith
      let s_scale : ℝ := (target / g0) ^ (1 / (2 * (j : ℝ)))
      have hgram_smul : ∀ (α : ℝ) (U : Matrix n n ℂ),
          (((α : ℂ) • U)ᴴ * ((α : ℂ) • U)) ^ j = ((α ^ (2 * j) : ℝ) : ℂ) • (Uᴴ * U) ^ j := by
        intro α U
        have hadj : ((α : ℂ) • U)ᴴ = (α : ℂ) • Uᴴ := by
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        rw [hadj, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_pow,
          ← Complex.ofReal_mul, ← sq, ← Complex.ofReal_pow, ← pow_mul]
      by_cases hg0_zero : g0 = 0
      · have hx2_nonneg : ∀ s : S, 0 ≤ ((2 : ℝ) • x₀) s := fun s ↦
          mul_nonneg zero_le_two (hx₀_K.1 s)
        have hemb2 : embed ((2 : ℝ) • x₀) = ((2 : ℝ) : ℂ) • B₀ := by
          ext r s; simp [B₀, hembed_apply]
        have hgram2 : (Matrix.trace (((embed ((2 : ℝ) • x₀))ᴴ *
              embed ((2 : ℝ) • x₀)) ^ j)).re = 0 := by
          rw [hemb2, hgram_smul 2 B₀, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
          change 2 ^ (2 * j) * g0 = 0
          rw [hg0_zero, mul_zero]
        have hx2_K : ((2 : ℝ) • x₀) ∈ Kset := ⟨hx2_nonneg, by linarith⟩
        have hobj2 : obj ((2 : ℝ) • x₀) = 2 * obj x₀ := by
          dsimp [obj]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        have hle : obj ((2 : ℝ) • x₀) ≤ obj x₀ := hx₀_max hx2_K
        rw [hobj2] at hle
        linarith
      · have hg0_pos : 0 < g0 := lt_of_le_of_ne hgram0_nonneg (Ne.symm hg0_zero)
        have hs_gt1 : 1 < s_scale :=
          Real.one_lt_rpow ((one_lt_div hg0_pos).mpr hg0_lt_target) (by positivity)
        have hx_sc_nonneg : ∀ s : S, 0 ≤ (s_scale • x₀) s := fun s ↦
          mul_nonneg (by positivity) (hx₀_K.1 s)
        have hemb_sc : embed (s_scale • x₀) = (s_scale : ℂ) • B₀ := by
          ext r s; simp [B₀, hembed_apply]
        have hgram_sc : (Matrix.trace (((embed (s_scale • x₀))ᴴ *
              embed (s_scale • x₀)) ^ j)).re = target := by
          rw [hemb_sc, hgram_smul s_scale B₀, Matrix.trace_smul, smul_eq_mul,
            Complex.re_ofReal_mul]
          change s_scale ^ (2 * j) * g0 = target
          dsimp [s_scale]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat,
            one_div_mul_cancel (by positivity), Real.rpow_one, div_mul_cancel₀ _ hg0_pos.ne']
        have hx_sc_K : (s_scale • x₀) ∈ Kset := ⟨hx_sc_nonneg, hgram_sc.symm ▸ htarget_lt.le⟩
        have hobj_sc : obj (s_scale • x₀) = s_scale * obj x₀ := by
          dsimp [obj]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        have hle : obj (s_scale • x₀) ≤ obj x₀ := hx₀_max hx_sc_K
        rw [hobj_sc] at hle
        nlinarith
    have hobj_le_M : obj x₀ ≤ M := by
      have hcs_norm : ∀ z : ℂ, ‖complexSign z‖ ≤ 1 := norm_complexSign_le_one
      have hcs_mul : ∀ z : ℂ, starRingEnd ℂ (complexSign z) * z = (‖z‖ : ℂ) := by
        intro z
        rw [complexSign_def]
        split_ifs with hz
        · simp [hz]
        · rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
      let K₀ : Matrix n n ℂ := Matrix.of fun r s ↦ complexSign (C r s) * B₀ r s
      have hdom_K : ∀ r s : n, ‖K₀ r s‖ ≤ (B₀ r s).re := by
        intro r s
        simp only [K₀, Matrix.of_apply, norm_mul]
        have hB_eq : B₀ r s = ((B₀ r s).re : ℂ) := Complex.ext rfl (by simp [(hB₀_nonneg r s).1])
        conv_lhs => rw [hB_eq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hB₀_nonneg r s).2]
        exact mul_le_of_le_one_left (hB₀_nonneg r s).2 (hcs_norm _)
      have hgram_K_le : (Matrix.trace ((K₀ᴴ * K₀) ^ j)).re ≤ M :=
        (matrix_trace_gramPow_re_le hB₀_nonneg hdom_K j).trans hB₀_gram_eq.le
      have hgram_K_nonneg : 0 ≤ (Matrix.trace ((K₀ᴴ * K₀) ^ j)).re :=
        (matrix_trace_gramPow_re_im K₀ j).2
      have hlhs_eq : (Matrix.trace (K₀ᴴ * C)).re = obj x₀ := by
        rw [Matrix.trace, Complex.re_sum]
        simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, K₀,
          Matrix.of_apply, Complex.re_sum]
        rw [Finset.sum_comm]
        have hsum_pair :
            (∑ r : n, ∑ s : n,
              (star (complexSign (C r s) * B₀ r s) * C r s).re) =
              ∑ p : n × n, (star (complexSign (C p.1 p.2) * B₀ p.1 p.2) * C p.1 p.2).re :=
          (Fintype.sum_prod_type
            (fun p : n × n ↦ (star (complexSign (C p.1 p.2) * B₀ p.1 p.2) * C p.1 p.2).re)).symm
        rw [hsum_pair]
        have hsub : ∑ p : n × n,
              (star (complexSign (C p.1 p.2) * B₀ p.1 p.2) * C p.1 p.2).re =
            ∑ p ∈ S, (star (complexSign (C p.1 p.2) * B₀ p.1 p.2) * C p.1 p.2).re := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun p _ hpS ↦ ?_
          have hC0 : C p.1 p.2 = 0 := by
            by_contra hne
            exact hpS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp [hC0]
        rw [hsub, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hB_eq : B₀ s.1.1 s.1.2 = ((x₀ s : ℝ) : ℂ) := by
          simp [B₀, hembed_apply]
        rw [hB_eq, star_mul, Complex.star_def, Complex.conj_ofReal,
          mul_assoc, hcs_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hh := schatten_trace_hoelder hj A K₀
      rw [Matrix.mul_assoc K₀ᴴ] at hh
      have hre_le : (Matrix.trace (K₀ᴴ * C)).re ≤ ‖Matrix.trace (K₀ᴴ * C)‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      rw [hlhs_eq] at hre_le
      calc obj x₀ ≤ ‖Matrix.trace (K₀ᴴ * C)‖ := hre_le
        _ ≤ ((Matrix.trace ((K₀ᴴ * K₀) ^ j)).re) ^ (1 / (2 * (j : ℝ))) *
              M ^ ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) := hh
        _ ≤ M ^ (1 / (2 * (j : ℝ))) * M ^ ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hgram_K_nonneg hgram_K_le (by positivity))
                (Real.rpow_nonneg hM_pos.le _)
        _ = M := by
              rw [← Real.rpow_add hM_pos]
              have hexp : 1 / (2 * (j : ℝ)) + (2 * (j : ℝ) - 1) / (2 * (j : ℝ)) = 1 := by
                field_simp; ring
              rw [hexp, Real.rpow_one]
    let F₀ : Matrix n n ℂ := (B₀ * B₀ᴴ) ^ (j - 1) * B₀
    have hF₀_nonneg : IsNonnegEntry F₀ :=
      isNonnegEntry_mul
        (isNonnegEntry_pow (isNonnegEntry_mul hB₀_nonneg (isNonnegEntry_conjTranspose hB₀_nonneg))
          (j - 1))
        hB₀_nonneg
    have hvar : ∀ s : S, ‖C s.1.1 s.1.2‖ ≤ (F₀ s.1.1 s.1.2).re := by
      intro s
      let E_s : Matrix n n ℂ := Matrix.single s.1.1 s.1.2 1
      let g : ℝ → ℝ := fun t ↦ (Matrix.trace (((B₀ + (t : ℂ) • E_s)ᴴ *
          (B₀ + (t : ℂ) • E_s)) ^ j)).re
      have hg0 : g 0 = M := by dsimp [g]; simp [hB₀_gram_eq]
      have hg_deriv : HasDerivAt g (2 * (j : ℝ) * (F₀ s.1.1 s.1.2).re) 0 := by
        have h0 := hasDerivAt_matrix_trace_gramPow hj B₀ E_s
        rwa [matrix_trace_single_conjTranspose_mul] at h0
      have hg_cont : ContinuousAt g 0 := hg_deriv.continuousAt
      have hg_pos_nhds : ∀ᶠ t in nhds (0 : ℝ), 0 < g t :=
        hg_cont.eventually (lt_mem_nhds (hg0.symm ▸ hM_pos))
      have hgram_smul : ∀ (α : ℝ) (U : Matrix n n ℂ),
          (((α : ℂ) • U)ᴴ * ((α : ℂ) • U)) ^ j = ((α ^ (2 * j) : ℝ) : ℂ) • (Uᴴ * U) ^ j := by
        intro α U
        have hadj : ((α : ℂ) • U)ᴴ = (α : ℂ) • Uᴴ := by
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        rw [hadj, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_pow,
          ← Complex.ofReal_mul, ← sq, ← Complex.ofReal_pow, ← pow_mul]
      let scale : ℝ → ℝ := fun t ↦ (M / g t) ^ (1 / (2 * (j : ℝ)))
      let φ : ℝ → ℝ := fun t ↦ scale t * (obj x₀ + t * ‖C s.1.1 s.1.2‖)
      have hφ_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), φ t ≤ φ 0 := by
        rw [eventually_nhdsWithin_iff]
        refine hg_pos_nhds.mono fun t hgt ht0 ↦ ?_
        have ht_nn : 0 ≤ t := ht0
        let y : S → ℝ := x₀ + t • Pi.single s (1 : ℝ)
        have hy_nonneg : ∀ s' : S, 0 ≤ y s' := fun s' ↦ by
          change 0 ≤ x₀ s' + t * ((Pi.single s (1 : ℝ) : S → ℝ) s')
          by_cases h : s' = s
          · have hx0_nn : 0 ≤ x₀ s' := hx₀_K.1 s'
            subst h; simp; linarith
          · simp [Pi.single_eq_of_ne h, hx₀_K.1 s']
        have hemb_y : embed y = B₀ + (t : ℂ) • E_s := by
          ext r u
          dsimp [B₀, E_s]
          rw [hembed_apply, hembed_apply, Matrix.single_apply]
          by_cases hru : (r, u) ∈ S
          · simp only [hru, ↓reduceDIte]
            dsimp [y]
            simp only [Complex.ofReal_add, Complex.ofReal_mul]
            by_cases h : s.1.1 = r ∧ s.1.2 = u
            · have hs : (⟨(r, u), hru⟩ : S) = s := by ext <;> simp [h.1, h.2]
              simp only [h, and_self, ↓reduceIte, hs, Pi.single_eq_same, Complex.ofReal_one,
                mul_one]
            · have hs : (⟨(r, u), hru⟩ : S) ≠ s := fun heq ↦ by
                apply h; refine ⟨?_, ?_⟩
                · exact congrArg (fun v : S ↦ v.1.1) heq.symm
                · exact congrArg (fun v : S ↦ v.1.2) heq.symm
              simp only [h, ↓reduceIte, Pi.single_eq_of_ne hs, Complex.ofReal_zero, mul_zero,
                add_zero]
          · have hne : ¬ (s.1.1 = r ∧ s.1.2 = u) :=
              fun h ↦ hru (by rw [← h.1, ← h.2]; exact s.2)
            simp [hru, hne]
        let z : S → ℝ := scale t • y
        have hz_nonneg : ∀ s' : S, 0 ≤ z s' :=
          fun s' ↦ mul_nonneg (Real.rpow_nonneg (div_nonneg hM_pos.le hgt.le) _) (hy_nonneg s')
        have hemb_z : embed z = (scale t : ℂ) • embed y := by
          ext r u; simp [z, hembed_apply]
        have hgram_z : (Matrix.trace (((embed z)ᴴ * embed z) ^ j)).re = M := by
          rw [hemb_z, hgram_smul (scale t) (embed y), Matrix.trace_smul, smul_eq_mul,
            Complex.re_ofReal_mul, hemb_y]
          change (scale t) ^ (2 * j) * g t = M
          dsimp [scale]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hM_pos.le hgt.le), Nat.cast_mul,
            Nat.cast_ofNat, one_div_mul_cancel (by positivity), Real.rpow_one,
            div_mul_cancel₀ _ hgt.ne']
        have hz_K : z ∈ Kset := ⟨hz_nonneg, hgram_z.le⟩
        have hobj_y : obj y = obj x₀ + t * ‖C s.1.1 s.1.2‖ := by
          dsimp [obj, y]
          simp only [add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single s]
          · simp
          · intro s' _ hs'; simp [Pi.single_eq_of_ne hs']
          · intro hnot; exact absurd (Finset.mem_univ s) hnot
        have hobj_z : obj z = φ t := by
          dsimp [φ, z]
          rw [← hobj_y]
          dsimp [obj]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ ↦ by ring
        have hφ0 : φ 0 = obj x₀ := by
          dsimp [φ, scale]
          rw [hg0, div_self hM_pos.ne', Real.one_rpow, one_mul, zero_mul, add_zero]
        rw [hφ0, ← hobj_z]
        exact hx₀_max hz_K
      have hscale_deriv : HasDerivAt scale
          (-(2 * (j : ℝ) * (F₀ s.1.1 s.1.2).re) / (2 * (j : ℝ) * M)) 0 := by
        have hdiv : HasDerivAt (fun t ↦ M / g t)
            ((0 * g 0 - M * (2 * (j : ℝ) * (F₀ s.1.1 s.1.2).re)) / g 0 ^ 2) 0 :=
          (hasDerivAt_const 0 M).div hg_deriv (hg0.symm ▸ hM_pos.ne')
        have hpos_div : 0 < M / g 0 := by rw [hg0, div_self hM_pos.ne']; exact zero_lt_one
        have hrpow := HasDerivAt.rpow_const hdiv (Or.inl hpos_div.ne') (p := 1 / (2 * (j : ℝ)))
        have heq_deriv : ((0 * g 0 - M * (2 * (j : ℝ) * (F₀ s.1.1 s.1.2).re)) / g 0 ^ 2) *
            (1 / (2 * (j : ℝ))) * (M / g 0) ^ (1 / (2 * (j : ℝ)) - 1) =
            -(2 * (j : ℝ) * (F₀ s.1.1 s.1.2).re) / (2 * (j : ℝ) * M) := by
          rw [hg0, div_self hM_pos.ne', Real.one_rpow, mul_one]
          field_simp [hM_pos.ne', (by positivity : (j : ℝ) ≠ 0)]
          ring
        rwa [heq_deriv] at hrpow
      have hlin_deriv : HasDerivAt (fun t ↦ obj x₀ + t * ‖C s.1.1 s.1.2‖) (‖C s.1.1 s.1.2‖) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (‖C s.1.1 s.1.2‖) |>.const_add (obj x₀)
      have hφ_deriv : HasDerivAt φ
          ((-(2 * (j : ℝ) * (F₀ s.1.1 s.1.2).re) / (2 * (j : ℝ) * M)) * obj x₀ +
            ‖C s.1.1 s.1.2‖) 0 := by
        have hm := hscale_deriv.mul hlin_deriv
        have hsc0 : scale 0 = 1 := by
          dsimp [scale]; rw [hg0, div_self hM_pos.ne', Real.one_rpow]
        have hlin0 : obj x₀ + 0 * ‖C s.1.1 s.1.2‖ = obj x₀ := by ring
        rw [hsc0, hlin0, one_mul] at hm
        exact hm
      have hφ_deriv_nonpos :
          (-(2 * (j : ℝ) * (F₀ s.1.1 s.1.2).re) / (2 * (j : ℝ) * M)) * obj x₀ +
            ‖C s.1.1 s.1.2‖ ≤ 0 := by
        have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (φ t - φ 0))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0))
            (nhds ((-(2 * (j : ℝ) * (F₀ s.1.1 s.1.2).re) / (2 * (j : ℝ) * M)) * obj x₀ +
              ‖C s.1.1 s.1.2‖)) := by
          have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv).mono_left
            (nhdsWithin_mono (0 : ℝ) fun (x : ℝ) (hx : x ∈ Set.Ioi 0) ↦ ne_of_gt hx)
          simpa only [zero_add] using h0
        have hnonpos_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            t⁻¹ • (φ t - φ 0) ≤ 0 := by
          have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
            nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
          refine (hφ_le.filter_mono hsub).and self_mem_nhdsWithin |>.mono fun t ⟨hle, hpos⟩ ↦ ?_
          rw [smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hpos)) (sub_nonpos.mpr hle)
        exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds hnonpos_ev
      have hsimp : (-(2 * (j : ℝ) * (F₀ s.1.1 s.1.2).re) / (2 * (j : ℝ) * M)) * obj x₀ +
          ‖C s.1.1 s.1.2‖ = ‖C s.1.1 s.1.2‖ - (F₀ s.1.1 s.1.2).re * (obj x₀ / M) := by
        have hj_r : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj_ne0
        field_simp [hj_r, hM_pos.ne']
        ring
      rw [hsimp] at hφ_deriv_nonpos
      have h1 : ‖C s.1.1 s.1.2‖ ≤ (F₀ s.1.1 s.1.2).re * (obj x₀ / M) := by linarith
      have hratio_le1 : obj x₀ / M ≤ 1 := (div_le_one hM_pos).mpr hobj_le_M
      exact h1.trans (mul_le_of_le_one_right (hF₀_nonneg s.1.1 s.1.2).2 hratio_le1)
    refine ⟨B₀, hB₀_nonneg, ?_, ?_, ?_⟩
    · intro r s hC0
      have hnotS : (r, s) ∉ S := fun hm ↦ (Finset.mem_filter.mp hm).2 hC0
      dsimp [B₀]
      simp [hembed_apply, hnotS]
    · exact Complex.ext hB₀_gram_eq ((matrix_trace_gramPow_re_im B₀ j).1.trans hM_im.symm)
    · intro r s
      refine ⟨(hF₀_nonneg r s).1, ?_⟩
      by_cases hrs : (r, s) ∈ S
      · exact hvar ⟨(r, s), hrs⟩
      · have hC0 : C r s = 0 := by
          by_contra hne
          exact hrs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [hC0, norm_zero]
        exact (hF₀_nonneg r s).2

end MatrixMajorant

end Papers.arxiv_2105_11642
