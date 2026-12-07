module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muriel, M. C. Nucci, "Generalized
   symmetries, first integrals, and exact solutions of chains of differential equations",
   arXiv:2104.04800 (v2), https://arxiv.org/abs/2104.04800, DOI:
   https://doi.org/10.46298/ocnmp.7360. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Characteristic Polynomials `S_{n-1}(t)` and Unsigned Polynomials

This module isolates the alternating sign factor `σ_n`, the `(n - 1) × (n - 1)` coefficient matrix
`\mathcal{N}_{n-1}(t, c)` (Equation (31)), its determinant polynomial
`S_{n-1}(t)` (Equations (32)–(33)), its derivative identity
`S'_{n-1}(t) = (-1)^n S_{n-2}(t)` (Equation (34)), and the unsigned
polynomial `σ_n S_{n-1}(t)` used in the Section 4 general solution of C. Muriel and M. C. Nucci,
*Generalized symmetries, first integrals, and exact solutions of chains of differential equations*
(`arXiv:2104.04800v2`).
-/

public section

namespace Papers.arxiv_2104_04800

open Finset Matrix Real

/-! ### Sign Factor `σ_n`, Matrix `\mathcal{N}_{n-1}`, and Polynomial `S_{n-1}(t)` -/

/-- The alternating sign `σ_n` from Equation (33):
`(-1)^{k+1}` for `n = 2k` and `(-1)^k` for `n = 2k + 1`. -/
@[nolint defsWithUnderscore]
def sigmaSign (n : ℕ) : ℝ :=
  if n % 2 = 0 then (-1 : ℝ) ^ (n / 2 + 1) else (-1 : ℝ) ^ (n / 2)

@[simp]
theorem sigmaSign_two : sigmaSign 2 = 1 := by
  norm_num [sigmaSign]

@[simp]
theorem sigmaSign_three : sigmaSign 3 = -1 := by
  norm_num [sigmaSign]

@[simp]
theorem sigmaSign_four : sigmaSign 4 = -1 := by
  norm_num [sigmaSign]

private lemma neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have h1 : (-1 : ℝ) ^ (a + b) = 1 := Even.neg_one_pow h
  rw [pow_add] at h1
  rcases neg_one_pow_eq_or ℝ a with ha | ha <;> rcases neg_one_pow_eq_or ℝ b with hb | hb <;>
    rw [ha, hb] at h1 ⊢ <;> linarith

/-- Recurrence `σ_n = (-1)^n σ_{n-1}` for `n ≥ 1`. -/
theorem sigmaSign_succ (n : ℕ) : sigmaSign (n + 1) = (-1 : ℝ) ^ (n + 1) * sigmaSign n := by
  unfold sigmaSign
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) % 2 ≠ 0 := by omega
    have h2 : (k + k) % 2 = 0 := by omega
    have hd1 : (k + k + 1) / 2 = k := by omega
    have hd2 : (k + k) / 2 = k := by omega
    simp only [h1, h2, ↓reduceIte, hd1, hd2]
    rw [pow_succ, pow_succ, Even.neg_one_pow ⟨k, rfl⟩]
    ring
  · have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1) % 2 ≠ 0 := by omega
    have hd1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hd2 : (2 * k + 1) / 2 = k := by omega
    have hpow : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
    simp only [h1, h2, ↓reduceIte, hd1, hd2]
    rw [hpow, pow_succ]
    ring

/-- Connection between `σ_n` and `(-1)^{(n-2)(n-1)/2}` for `n ≥ 2`. -/
theorem sigmaSign_eq_neg_one_pow_choose {n : ℕ} (hn : 2 ≤ n) :
    sigmaSign n = (-1 : ℝ) ^ ((n - 2) * (n - 1) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m'
    · simp
    · norm_num [sigmaSign]
    · rw [sigmaSign_succ, sigmaSign_succ, ih m' (by omega) (by omega), ← pow_add, ← pow_add]
      refine neg_one_pow_eq_of_even_add ?_
      have h1 : m' + 2 + 2 - 2 = m' + 2 := by omega
      have h2 : m' + 2 + 2 - 1 = m' + 3 := by omega
      have h3 : m' + 2 - 2 = m' := by omega
      have h4 : m' + 2 - 1 = m' + 1 := by omega
      rw [h1, h2, h3, h4]
      have hquad : (m' + 2) * (m' + 3) = 2 * (2 * m' + 3) + m' * (m' + 1) := by ring
      refine ⟨2 * m' + 5 + m' * (m' + 1) / 2, ?_⟩
      omega

/-- `σ_n^2 = 1` for all `n`. -/
theorem sigmaSign_mul_self (n : ℕ) : sigmaSign n * sigmaSign n = 1 := by
  unfold sigmaSign
  split_ifs <;> rw [← pow_add]
  · exact Even.neg_one_pow ⟨n / 2 + 1, by ring⟩
  · exact Even.neg_one_pow ⟨n / 2, by ring⟩

/-- `σ_n ≠ 0` for all `n`. -/
theorem sigmaSign_ne_zero (n : ℕ) : sigmaSign n ≠ 0 := by
  intro h
  have h1 := sigmaSign_mul_self n
  rw [h, zero_mul] at h1
  norm_num at h1

/-- The `(n - 1) × (n - 1)` matrix `\mathcal{N}_{n-1}(t, c)` from Equation (31),
indexed by `r, s : Fin (n - 1)` (representing rows `1 .. n-1` and columns `1 .. n-1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def coeffMatrixN (n : ℕ) (t : ℝ) (c : ℕ → ℝ) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  fun r s ↦
    if s.1 = 0 then
      t ^ (r.1 + 1) / (((r.1 + 1).factorial : ℕ) : ℝ) - c (r.1 + 2)
    else if r.1 + 1 < s.1 then
      0
    else
      (-1 : ℝ) ^ s.1 * (t ^ (r.1 + 1 - s.1) / (((r.1 + 1 - s.1).factorial : ℕ) : ℝ))

/-- The polynomial `S_{n-1}(t)` from Equation (32). -/
@[expose, nolint defsWithUnderscore]
noncomputable def polyS (n : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  sigmaSign n *
    (t ^ (n - 1) / (((n - 1).factorial : ℕ) : ℝ) +
      ∑ r ∈ Icc 2 n, ((-1 : ℝ) ^ (r + 1) / (((n - r).factorial : ℕ) : ℝ)) * t ^ (n - r) * c r)

theorem polyS_def (n : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    polyS n c t =
      sigmaSign n *
        (t ^ (n - 1) / (((n - 1).factorial : ℕ) : ℝ) +
          ∑ r ∈ Icc 2 n,
            ((-1 : ℝ) ^ (r + 1) / (((n - r).factorial : ℕ) : ℝ)) * t ^ (n - r) * c r) := rfl

/-! ### Determinant Formula `det(\mathcal{N}_{n-1}) = S_{n-1}(t)` (Equation (32)) -/

private noncomputable def lowerBlockN (r m : ℕ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun p q ↦
    if p.1 + 1 < q.1 then 0
    else (-1 : ℝ) ^ (r + 1 + q.1) * (t ^ (p.1 + 1 - q.1) / (((p.1 + 1 - q.1).factorial : ℕ) : ℝ))

private noncomputable def toepM (m : ℕ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun p q ↦
    if p.1 + 1 < q.1 then 0
    else t ^ (p.1 + 1 - q.1) / (((p.1 + 1 - q.1).factorial : ℕ) : ℝ)

private lemma prod_neg_one_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, (-1 : ℝ) ^ f i) = (-1 : ℝ) ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← pow_add]

private lemma det_lowerBlockN_eq_toepM (r m : ℕ) (t : ℝ) :
    (lowerBlockN r m t).det =
      (-1 : ℝ) ^ (m * (r + 1) + m * (m - 1) / 2) * (toepM m t).det := by
  simp only [Matrix.det_apply]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  have hprod : ∏ i : Fin m, lowerBlockN r m t (σ i) i =
      (-1 : ℝ) ^ (m * (r + 1) + m * (m - 1) / 2) * ∏ i : Fin m, toepM m t (σ i) i := by
    have hent : ∀ i : Fin m, lowerBlockN r m t (σ i) i =
        (-1 : ℝ) ^ (r + 1 + i.1) * toepM m t (σ i) i := by
      intro i; dsimp only [lowerBlockN, toepM]; split_ifs <;> ring
    simp_rw [hent, Finset.prod_mul_distrib, prod_neg_one_pow]
    congr 1
    have hsum_id : ∀ k : ℕ, ∑ i : Fin k, i.1 = k * (k - 1) / 2 := by
      intro k
      rw [Fin.sum_univ_eq_sum_range (fun x ↦ x)]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub]
        have : (k + 1) * k = 2 * k + k * (k - 1) := by
          cases k with
          | zero => simp
          | succ k' =>
            have hsub' : k' + 1 - 1 = k' := by omega
            rw [hsub']; ring
        omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      hsum_id]
  rw [hprod]; ring

private noncomputable def toepMDerivRow (m : ℕ) (t : ℝ) (p : Fin (m + 1)) : Fin (m + 1) → ℝ :=
  fun q ↦
    if p.1 = 0 then
      if q.1 = 0 then 1 else 0
    else
      toepM (m + 1) t ⟨p.1 - 1, by omega⟩ q

private lemma hasDerivAt_toepM_entry (m : ℕ) (t : ℝ) (p q : Fin (m + 1)) :
    HasDerivAt (fun s ↦ toepM (m + 1) s p q) (toepMDerivRow m t p q) t := by
  by_cases hlt : p.1 + 1 < q.1
  · have hfn : (fun s ↦ toepM (m + 1) s p q) = fun _ ↦ 0 := by ext s; simp [toepM, hlt]
    have hval : toepMDerivRow m t p q = 0 := by
      dsimp only [toepMDerivRow]
      split_ifs with hp0 hq0
      · omega
      · rfl
      · simp [toepM]; omega
    rw [hfn, hval]; exact hasDerivAt_const t 0
  · by_cases hp0 : p.1 = 0
    · by_cases hq0 : q.1 = 0
      · have hfn : (fun s ↦ toepM (m + 1) s p q) = fun s ↦ s := by ext s; simp [toepM, hp0, hq0]
        have hval : toepMDerivRow m t p q = 1 := by simp [toepMDerivRow, hp0, hq0]
        rw [hfn, hval]; exact hasDerivAt_id t
      · have hq1 : q.1 = 1 := by omega
        have hfn : (fun s ↦ toepM (m + 1) s p q) = fun _ ↦ 1 := by ext s; simp [toepM, hp0, hq1]
        have hval : toepMDerivRow m t p q = 0 := by simp [toepMDerivRow, hp0, hq0]
        rw [hfn, hval]; exact hasDerivAt_const t 1
    · by_cases htop : q.1 = p.1 + 1
      · have hfn : (fun s ↦ toepM (m + 1) s p q) = fun _ ↦ 1 := by ext s; simp [toepM, htop]
        have hval : toepMDerivRow m t p q = 0 := by simp [toepMDerivRow, hp0, toepM]; omega
        rw [hfn, hval]; exact hasDerivAt_const t 1
      · have hle : q.1 ≤ p.1 := by omega
        let d := p.1 - q.1
        have hd1 : p.1 + 1 - q.1 = d + 1 := by omega
        have hd2 : p.1 - 1 + 1 - q.1 = d := by omega
        have hfn : (fun s ↦ toepM (m + 1) s p q) =
            fun s ↦ s ^ (d + 1) / (((d + 1).factorial : ℕ) : ℝ) := by
          ext s; simp [toepM, hlt, hd1]
        have hval : toepMDerivRow m t p q = t ^ d / ((d.factorial : ℕ) : ℝ) := by
          simp [toepMDerivRow, hp0, toepM, hd2]; omega
        rw [hfn, hval]
        have hp := (hasDerivAt_pow (d + 1) t).div_const (((d + 1).factorial : ℕ) : ℝ)
        have hfac : (((d + 1).factorial : ℕ) : ℝ) =
            ((d + 1 : ℕ) : ℝ) * ((d.factorial : ℕ) : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]
        have hfac0 : ((d.factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hd10 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        convert hp using 1
        simp only [Nat.add_sub_cancel, hfac]
        field_simp [hfac0, hd10]

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∏ i ∈ s, f i x)
      (∑ p ∈ s, (∏ i ∈ s.erase p, f i t) * f' p) t := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert hfa.mul hfs using 1
    rw [Finset.erase_insert ha, Finset.mul_sum]
    have hrest : ∀ p ∈ s,
        f a t * ((∏ i ∈ s.erase p, f i t) * f' p) =
          (∏ i ∈ (insert a s).erase p, f i t) * f' p := by
      intro p hp
      have hne : a ≠ p := fun h ↦ ha (h ▸ hp)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]; ring
    rw [Finset.sum_congr rfl hrest]; ring

private lemma hasDerivAt_det_toepM (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ (toepM (m + 1) s).det) ((toepM m t).det) t := by
  have hdet_fn : (fun s ↦ (toepM (m + 1) s).det) =
      ∑ σ : Equiv.Perm (Fin (m + 1)), fun s ↦
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (m + 1), toepM (m + 1) s (σ i) i := by
    ext s; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_fn]
  have hterm : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin (m + 1)))),
      HasDerivAt (fun s ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (m + 1), toepM (m + 1) s (σ i) i)
        ((Equiv.Perm.sign σ : ℝ) * ∑ p : Fin (m + 1),
          (∏ i ∈ univ.erase p, toepM (m + 1) t (σ i) i) * toepMDerivRow m t (σ p) p) t :=
    fun σ _ ↦ (hasDerivAt_finset_prod univ (fun i s ↦ toepM (m + 1) s (σ i) i)
      (fun i ↦ toepMDerivRow m t (σ i) i) t
      (fun i _ ↦ hasDerivAt_toepM_entry m t (σ i) i)).const_mul _
  convert HasDerivAt.sum hterm using 1
  have hswap : ∑ σ : Equiv.Perm (Fin (m + 1)),
      (Equiv.Perm.sign σ : ℝ) * ∑ p : Fin (m + 1),
        (∏ i ∈ univ.erase p, toepM (m + 1) t (σ i) i) * toepMDerivRow m t (σ p) p =
      ∑ p : Fin (m + 1), (Matrix.updateRow (toepM (m + 1) t) p (toepMDerivRow m t p)).det := by
    simp_rw [Finset.mul_sum]
    have hreindex : ∀ σ : Equiv.Perm (Fin (m + 1)),
        ∑ p : Fin (m + 1),
          (Equiv.Perm.sign σ : ℝ) *
            ((∏ i ∈ univ.erase p, toepM (m + 1) t (σ i) i) * toepMDerivRow m t (σ p) p) =
        ∑ p : Fin (m + 1),
          (Equiv.Perm.sign σ : ℝ) *
            ((∏ i ∈ univ.erase (σ.symm p), toepM (m + 1) t (σ i) i) *
              toepMDerivRow m t p (σ.symm p)) := by
      intro σ
      refine sum_nbij σ (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ σ.injective h)
        (fun p _ ↦ ⟨σ.symm p, mem_univ _, σ.apply_symm_apply p⟩) fun q _ ↦ ?_
      simp [σ.symm_apply_apply]
    simp_rw [hreindex]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.det_apply]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, ← Finset.mul_prod_erase univ _ (mem_univ (σ.symm p))]
    have hrest : ∏ i ∈ univ.erase (σ.symm p),
          (Matrix.updateRow (toepM (m + 1) t) p (toepMDerivRow m t p)) (σ i) i =
        ∏ i ∈ univ.erase (σ.symm p), toepM (m + 1) t (σ i) i := by
      refine prod_congr rfl fun i hi ↦ ?_
      have hne : σ i ≠ p := fun h ↦
        (mem_erase.mp hi).1 (σ.injective (h.trans (σ.apply_symm_apply p).symm))
      rw [Matrix.updateRow_ne hne]
    rw [σ.apply_symm_apply, Matrix.updateRow_self, hrest]; ring
  rw [hswap, ← add_sum_erase _ _ (mem_univ (0 : Fin (m + 1)))]
  have hzero_rows : ∑ p ∈ univ.erase (0 : Fin (m + 1)),
      (Matrix.updateRow (toepM (m + 1) t) p (toepMDerivRow m t p)).det = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    have hp0 : p.1 ≠ 0 := fun h ↦ (mem_erase.mp hp).1 (Fin.ext h)
    let p' : Fin (m + 1) := ⟨p.1 - 1, by omega⟩
    have hne : p' ≠ p := fun h ↦ by have : p.1 - 1 = p.1 := congrArg Fin.val h; omega
    refine Matrix.det_zero_of_row_eq hne ?_
    ext q; rw [Matrix.updateRow_ne hne, Matrix.updateRow_self]; simp [toepMDerivRow, hp0, p']
  rw [hzero_rows, add_zero]
  let M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.updateRow (toepM (m + 1) t) 0 (toepMDerivRow m t 0)
  change (toepM m t).det = M0.det
  rw [Matrix.det_succ_row_zero, ← add_sum_erase _ _ (mem_univ (0 : Fin (m + 1)))]
  have hrow0_tail : ∑ j ∈ univ.erase (0 : Fin (m + 1)),
      (-1 : ℝ) ^ (j : ℕ) * M0 0 j * (M0.submatrix Fin.succ j.succAbove).det = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    have hj0 : j.1 ≠ 0 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
    simp [M0, toepMDerivRow, hj0]
  rw [hrow0_tail, add_zero]
  have hM00 : M0 0 0 = 1 := by simp [M0, toepMDerivRow]
  have hsub0 : M0.submatrix Fin.succ (0 : Fin (m + 1)).succAbove = toepM m t := by
    ext p q
    simp only [M0, Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero p), Fin.val_succ,
      Fin.succAbove_zero, toepM]
    have h1 : p.1 + 1 + 1 < q.1 + 1 ↔ p.1 + 1 < q.1 := by omega
    have h2 : p.1 + 1 + 1 - (q.1 + 1) = p.1 + 1 - q.1 := by omega
    simp only [h1, h2]
  simp only [Fin.val_zero, pow_zero, hM00, one_mul]
  exact congrArg Matrix.det hsub0.symm

private lemma det_toepM (m : ℕ) (t : ℝ) :
    (toepM m t).det = t ^ m / ((m.factorial : ℕ) : ℝ) := by
  induction m generalizing t with
  | zero => simp [Matrix.det_isEmpty]
  | succ m ih =>
    let F : ℝ → ℝ := fun s ↦ (toepM (m + 1) s).det - s ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)
    have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := by
      intro s
      have hd2 := (hasDerivAt_pow (m + 1) s).div_const (((m + 1).factorial : ℕ) : ℝ)
      have hfac : (((m + 1).factorial : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℕ) : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]
      have hfac0 : ((m.factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm10 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd2' : HasDerivAt (fun x ↦ x ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ))
          (s ^ m / ((m.factorial : ℕ) : ℝ)) s := by
        convert hd2 using 1
        simp only [Nat.add_sub_cancel, hfac]; field_simp [hfac0, hm10]
      rw [← ih s] at hd2'
      convert (hasDerivAt_det_toepM m s).sub hd2' using 1; ring
    have hF0 : F 0 = 0 := by
      have hdet0 : (toepM (m + 1) 0).det = 0 :=
        Matrix.det_eq_zero_of_column_eq_zero 0 fun p ↦ by simp [toepM]
      simp [F, hdet0]
    have hFt : F t = F 0 := isOpen_univ.is_const_of_deriv_eq_zero (f := F) isPreconnected_univ
      (fun s _ ↦ (hF_deriv s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ (hF_deriv s).deriv) (Set.mem_univ t) (Set.mem_univ (0 : ℝ))
    dsimp only [F] at hFt; linarith

private lemma det_lowerBlockN (r m : ℕ) (t : ℝ) :
    (lowerBlockN r m t).det =
      (-1 : ℝ) ^ (m * (r + 1) + m * (m - 1) / 2) * (t ^ m / ((m.factorial : ℕ) : ℝ)) := by
  rw [det_lowerBlockN_eq_toepM, det_toepM]

private lemma det_minorN (d : ℕ) (t : ℝ) (c : ℕ → ℝ) (r : Fin (d + 1)) :
    ((coeffMatrixN (d + 2) t c).submatrix r.succAbove (0 : Fin (d + 1)).succAbove).det =
      (-1 : ℝ) ^ (r.1 * (r.1 + 1) / 2) * (lowerBlockN r.1 (d - r.1) t).det := by
  let M : Matrix (Fin d) (Fin d) ℝ :=
    (coeffMatrixN (d + 2) t c).submatrix r.succAbove (0 : Fin (d + 1)).succAbove
  let e : Fin r.1 ⊕ Fin (d - r.1) ≃ Fin d := finSumFinEquiv.trans (finCongr (by omega))
  let B₁₁ : Matrix (Fin r.1) (Fin r.1) ℝ := fun i j ↦ M (e (Sum.inl i)) (e (Sum.inl j))
  let B₁₂ : Matrix (Fin r.1) (Fin (d - r.1)) ℝ := fun i j ↦ M (e (Sum.inl i)) (e (Sum.inr j))
  let B₂₁ : Matrix (Fin (d - r.1)) (Fin r.1) ℝ := fun i j ↦ M (e (Sum.inr i)) (e (Sum.inl j))
  let B₂₂ : Matrix (Fin (d - r.1)) (Fin (d - r.1)) ℝ := fun i j ↦ M (e (Sum.inr i)) (e (Sum.inr j))
  have hblocks : M.reindex e.symm e.symm = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
    ext (i | i) (j | j) <;> rfl
  have hrow_inl : ∀ i : Fin r.1, (r.succAbove (e (Sum.inl i))).1 = i.1 := by
    intro i
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · rw [Fin.lt_def]; simp only [Fin.val_castSucc]; change i.1 < r.1; exact i.2
  have hur_zero : B₁₂ = 0 := by
    ext i j
    have hcol : ((0 : Fin (d + 1)).succAbove (e (Sum.inr j))).1 = r.1 + j.1 + 1 := rfl
    have hne : ((0 : Fin (d + 1)).succAbove (e (Sum.inr j))).1 ≠ 0 := by omega
    have hlt : (r.succAbove (e (Sum.inl i))).1 + 1 <
        ((0 : Fin (d + 1)).succAbove (e (Sum.inr j))).1 := by rw [hrow_inl]; omega
    dsimp only [B₁₂, M, Matrix.submatrix_apply, coeffMatrixN]
    rw [ite_eq_right hne, ite_eq_left hlt]; rfl
  rw [← Matrix.det_reindex_self e.symm M, hblocks, hur_zero, Matrix.det_fromBlocks_zero₁₂]
  congr 1
  · have hTL_lt : B₁₁.IsLowerTriangular := by
      intro i j hij
      have hij' : i.1 < j.1 := hij
      have hcol : ((0 : Fin (d + 1)).succAbove (e (Sum.inl j))).1 = j.1 + 1 := rfl
      have hne : ((0 : Fin (d + 1)).succAbove (e (Sum.inl j))).1 ≠ 0 := by omega
      have hlt : (r.succAbove (e (Sum.inl i))).1 + 1 <
          ((0 : Fin (d + 1)).succAbove (e (Sum.inl j))).1 := by rw [hrow_inl]; omega
      dsimp only [B₁₁, M, Matrix.submatrix_apply, coeffMatrixN]
      rw [ite_eq_right hne, ite_eq_left hlt]
    rw [Matrix.det_of_isLowerTriangular B₁₁ hTL_lt]
    have hdiag : ∀ i : Fin r.1, B₁₁ i i = (-1 : ℝ) ^ (i.1 + 1) := by
      intro i
      have he_inl : (e (Sum.inl i)).1 = i.1 := rfl
      have hcol : ((0 : Fin (d + 1)).succAbove (e (Sum.inl i))).1 = i.1 + 1 := rfl
      have hne : ((0 : Fin (d + 1)).succAbove (e (Sum.inl i))).1 ≠ 0 := by omega
      have hnotlt : ¬((r.succAbove (e (Sum.inl i))).1 + 1 <
          ((0 : Fin (d + 1)).succAbove (e (Sum.inl i))).1) := by rw [hrow_inl]; omega
      have hsub : (r.succAbove (e (Sum.inl i))).1 + 1 -
          ((0 : Fin (d + 1)).succAbove (e (Sum.inl i))).1 = 0 := by rw [hrow_inl]; omega
      dsimp only [B₁₁, M, Matrix.submatrix_apply, coeffMatrixN]
      rw [ite_eq_right hne, ite_eq_right hnotlt, hsub]; simp [he_inl]
    simp_rw [hdiag, prod_neg_one_pow]
    have hsum_id : ∑ i : Fin r.1, (i.1 + 1) = r.1 * (r.1 + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun x ↦ x + 1)]
      induction r.1 with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : m + 1 + 1 = m + 2 := rfl
        have h2 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
        rw [h1, h2, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    rw [hsum_id]
  · congr 1
    ext p q
    have hrow : (r.succAbove (e (Sum.inr p))).1 = r.1 + p.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc]
      · rfl
      · rw [Fin.le_def]; simp only [Fin.val_castSucc]; change r.1 ≤ r.1 + p.1; omega
    have hcol : ((0 : Fin (d + 1)).succAbove (e (Sum.inr q))).1 = r.1 + q.1 + 1 := rfl
    have hne : ((0 : Fin (d + 1)).succAbove (e (Sum.inr q))).1 ≠ 0 := by omega
    dsimp only [B₂₂, M, Matrix.submatrix_apply, coeffMatrixN, lowerBlockN]
    rw [ite_eq_right hne, hrow, hcol]
    split_ifs with hlt1 hlt2
    · rfl
    · omega
    · omega
    · have hsub : r.1 + p.1 + 1 + 1 - (r.1 + q.1 + 1) = p.1 + 1 - q.1 := by omega
      have hcol' : r.1 + q.1 + 1 = r.1 + 1 + q.1 := by omega
      rw [hsub, hcol']

private lemma sign_row_expansion (d : ℕ) (r : Fin (d + 1)) :
    (-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ (r.1 * (r.1 + 1) / 2) *
      (-1 : ℝ) ^ ((d - r.1) * (r.1 + 1) + (d - r.1) * (d - r.1 - 1) / 2) =
    sigmaSign (d + 2) * (-1 : ℝ) ^ r.1 := by
  rw [sigmaSign_eq_neg_one_pow_choose (by omega : 2 ≤ d + 2), ← pow_add, ← pow_add, ← pow_add]
  refine neg_one_pow_eq_of_even_add ?_
  have h1 : d + 2 - 2 = d := by omega
  have h2 : d + 2 - 1 = d + 1 := by omega
  rw [h1, h2]
  have hr_le : r.1 ≤ d := by have := r.2; omega
  let m := d - r.1
  have hrm : r.1 + m = d := by omega
  have htri_total : d * (d + 1) / 2 =
      r.1 * (r.1 + 1) / 2 + m * (r.1 + 1) + m * (m - 1) / 2 := by
    rcases hm : m with _ | m'
    · have hrd : r.1 = d := by omega
      rw [hrd]; simp
    · have hdm : d = r.1 + (m' + 1) := by dsimp only [m] at hm; omega
      have hident : (r.1 + (m' + 1)) * (r.1 + (m' + 1) + 1) =
          r.1 * (r.1 + 1) + 2 * ((m' + 1) * (r.1 + 1)) + (m' + 1) * m' := by ring
      have hd_eq : d * (d + 1) = (r.1 + (m' + 1)) * (r.1 + (m' + 1) + 1) := by congr 1; omega
      have hLHS : d * (d + 1) / 2 = (r.1 + (m' + 1)) * (r.1 + (m' + 1) + 1) / 2 :=
        congrArg (· / 2) hd_eq
      have hm1 : m' + 1 - 1 = m' := by omega
      obtain ⟨kr, hkr⟩ := Nat.even_mul_succ_self r.1
      rw [hLHS, hm1, hident, hkr, ← two_mul, add_right_comm,
        Nat.add_mul_div_left _ _ (by omega : 0 < 2),
        Nat.mul_add_div (by omega : 0 < 2), Nat.mul_div_right _ (by omega : 0 < 2)]
      omega
  dsimp only [m] at htri_total ⊢
  rw [htri_total]
  refine ⟨r.1 + r.1 * (r.1 + 1) / 2 + (d - r.1) * (r.1 + 1) +
    (d - r.1) * (d - r.1 - 1) / 2, ?_⟩
  omega

/-- Equation (32): `det(\mathcal{N}_{n-1}(t, c)) = S_{n-1}(t)`
for all `n ≥ 2`. -/
theorem det_coeffMatrixN {n : ℕ} (hn : 2 ≤ n) (t : ℝ) (c : ℕ → ℝ) :
    (coeffMatrixN n t c).det = polyS n c t := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  let e : Fin (d + 2 - 1) ≃ Fin (d + 1) := finCongr (by omega)
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (coeffMatrixN (d + 2) t c).reindex e e
  rw [(Matrix.det_reindex_self e (coeffMatrixN (d + 2) t c)).symm, Matrix.det_succ_column_zero]
  change ∑ r : Fin (d + 1), (-1 : ℝ) ^ (r : ℕ) * A r 0 *
    ((coeffMatrixN (d + 2) t c).submatrix r.succAbove (0 : Fin (d + 1)).succAbove).det =
    polyS (d + 2) c t
  have hcol0_val : ∀ r : Fin (d + 1),
      A r 0 = t ^ (r.1 + 1) / (((r.1 + 1).factorial : ℕ) : ℝ) - c (r.1 + 2) := by
    intro r; simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, coeffMatrixN]; rfl
  simp_rw [hcol0_val, mul_sub, sub_mul, sum_sub_distrib]
  have hpart1 : ∑ r : Fin (d + 1),
      (-1 : ℝ) ^ (r : ℕ) * (t ^ (r.1 + 1) / (((r.1 + 1).factorial : ℕ) : ℝ)) *
        ((coeffMatrixN (d + 2) t c).submatrix r.succAbove (0 : Fin (d + 1)).succAbove).det =
      sigmaSign (d + 2) * (t ^ (d + 1) / (((d + 1).factorial : ℕ) : ℝ)) := by
    simp_rw [det_minorN d t c, det_lowerBlockN]
    have hterm : ∀ r : Fin (d + 1),
        (-1 : ℝ) ^ (r : ℕ) * (t ^ (r.1 + 1) / (((r.1 + 1).factorial : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ (r.1 * (r.1 + 1) / 2) *
            ((-1 : ℝ) ^ ((d - r.1) * (r.1 + 1) + (d - r.1) * (d - r.1 - 1) / 2) *
              (t ^ (d - r.1) / (((d - r.1).factorial : ℕ) : ℝ)))) =
        sigmaSign (d + 2) * (t ^ (d + 1) / (((d + 1).factorial : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ r.1 * (((d + 1).choose (r.1 + 1) : ℕ) : ℝ)) := by
      intro r
      have hbin : (((d + 1).choose (r.1 + 1) : ℕ) : ℝ) *
          (((r.1 + 1).factorial : ℕ) : ℝ) * (((d - r.1).factorial : ℕ) : ℝ) =
          (((d + 1).factorial : ℕ) : ℝ) := by
        have hsub : d + 1 - (r.1 + 1) = d - r.1 := by omega
        rw [← hsub]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : r.1 + 1 ≤ d + 1)
      have hfac1 : (((r.1 + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac2 : (((d - r.1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hchoose0 : (((d + 1).choose (r.1 + 1) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : r.1 + 1 ≤ d + 1)).ne'
      have hpow_t : t ^ (r.1 + 1) * t ^ (d - r.1) = t ^ (d + 1) := by
        rw [← pow_add]; congr 1; omega
      calc
        (-1 : ℝ) ^ (r : ℕ) * (t ^ (r.1 + 1) / (((r.1 + 1).factorial : ℕ) : ℝ)) *
            ((-1 : ℝ) ^ (r.1 * (r.1 + 1) / 2) *
              ((-1 : ℝ) ^ ((d - r.1) * (r.1 + 1) + (d - r.1) * (d - r.1 - 1) / 2) *
                (t ^ (d - r.1) / (((d - r.1).factorial : ℕ) : ℝ))))
          = ((-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ (r.1 * (r.1 + 1) / 2) *
              (-1 : ℝ) ^ ((d - r.1) * (r.1 + 1) + (d - r.1) * (d - r.1 - 1) / 2)) *
              ((t ^ (r.1 + 1) * t ^ (d - r.1)) /
                ((((r.1 + 1).factorial : ℕ) : ℝ) * (((d - r.1).factorial : ℕ) : ℝ))) := by ring
        _ = (sigmaSign (d + 2) * (-1 : ℝ) ^ r.1) *
              (t ^ (d + 1) /
                ((((r.1 + 1).factorial : ℕ) : ℝ) * (((d - r.1).factorial : ℕ) : ℝ))) := by
            rw [sign_row_expansion d r, hpow_t]
        _ = sigmaSign (d + 2) * (t ^ (d + 1) / (((d + 1).factorial : ℕ) : ℝ)) *
              ((-1 : ℝ) ^ r.1 * (((d + 1).choose (r.1 + 1) : ℕ) : ℝ)) := by
            rw [← hbin]; field_simp [hfac1, hfac2, hchoose0]
    simp_rw [hterm, ← mul_sum]
    have hbinom : ∑ r : Fin (d + 1), (-1 : ℝ) ^ r.1 * (((d + 1).choose (r.1 + 1) : ℕ) : ℝ) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun x ↦ (-1 : ℝ) ^ x * (((d + 1).choose (x + 1) : ℕ) : ℝ))]
      have hfull := add_pow (-1 : ℝ) (1 : ℝ) (d + 1)
      have h0 : (-1 + 1 : ℝ) ^ (d + 1) = 0 := by rw [neg_add_cancel]; exact zero_pow (by omega)
      rw [h0, Finset.sum_range_succ'] at hfull
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at hfull
      have hshift : ∑ i ∈ range (d + 1), (-1 : ℝ) ^ (i + 1) * (((d + 1).choose (i + 1) : ℕ) : ℝ) =
          -(∑ i ∈ range (d + 1), (-1 : ℝ) ^ i * (((d + 1).choose (i + 1) : ℕ) : ℝ)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']; ring
      linarith
    rw [hbinom, mul_one]
  have hpart2 : -(∑ r : Fin (d + 1),
      (-1 : ℝ) ^ (r : ℕ) * c (r.1 + 2) *
        ((coeffMatrixN (d + 2) t c).submatrix r.succAbove (0 : Fin (d + 1)).succAbove).det) =
      sigmaSign (d + 2) *
        ∑ j ∈ Icc 2 (d + 2),
          ((-1 : ℝ) ^ (j + 1) / (((d + 2 - j).factorial : ℕ) : ℝ)) * t ^ (d + 2 - j) * c j := by
    simp_rw [det_minorN d t c, det_lowerBlockN]
    rw [← sum_neg_distrib, mul_sum]
    refine sum_nbij (fun r : Fin (d + 1) ↦ r.1 + 2) (fun r _ ↦ by simp only [mem_Icc]; omega)
      (fun r₁ _ r₂ _ h ↦ by dsimp only at h; ext; omega)
      (fun j hj ↦ ⟨⟨j - 2, by have := (mem_Icc.mp hj).2; omega⟩, mem_univ _,
        by dsimp only; have := (mem_Icc.mp hj).1; omega⟩) ?_
    intro r _
    have hsub : d + 2 - (r.1 + 2) = d - r.1 := by omega
    have hpow3 : (-1 : ℝ) ^ (r.1 + 2 + 1) = -((-1 : ℝ) ^ r.1) := by
      rw [pow_succ, pow_succ, pow_succ]; ring
    calc
      -((-1 : ℝ) ^ (r : ℕ) * c (r.1 + 2) *
          ((-1 : ℝ) ^ (r.1 * (r.1 + 1) / 2) *
            ((-1 : ℝ) ^ ((d - r.1) * (r.1 + 1) + (d - r.1) * (d - r.1 - 1) / 2) *
              (t ^ (d - r.1) / (((d - r.1).factorial : ℕ) : ℝ)))))
        = -(((-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ (r.1 * (r.1 + 1) / 2) *
            (-1 : ℝ) ^ ((d - r.1) * (r.1 + 1) + (d - r.1) * (d - r.1 - 1) / 2)) *
            (t ^ (d - r.1) / (((d - r.1).factorial : ℕ) : ℝ)) * c (r.1 + 2)) := by ring
      _ = -(sigmaSign (d + 2) * (-1 : ℝ) ^ r.1 *
            (t ^ (d - r.1) / (((d - r.1).factorial : ℕ) : ℝ)) * c (r.1 + 2)) := by
          rw [sign_row_expansion d r]
      _ = sigmaSign (d + 2) *
            (((-1 : ℝ) ^ (r.1 + 2 + 1) / (((d + 2 - (r.1 + 2)).factorial : ℕ) : ℝ)) *
              t ^ (d + 2 - (r.1 + 2)) * c (r.1 + 2)) := by rw [hsub, hpow3]; ring
  unfold polyS
  have hsub1 : d + 2 - 1 = d + 1 := by omega
  have hterm1 : sigmaSign (d + 2) * (t ^ (d + 2 - 1) / (((d + 2 - 1).factorial : ℕ) : ℝ)) =
      sigmaSign (d + 2) * (t ^ (d + 1) / (((d + 1).factorial : ℕ) : ℝ)) := by rw [hsub1]
  rw [mul_add, hterm1, hpart1, sub_eq_add_neg, hpart2]

/-! ### Derivative Identity `S'_{n-1}(t) = (-1)^n S_{n-2}(t)` (Equation (34)) -/

/-- Equation (34): `S'_{n-1}(t) = (-1)^n S_{n-2}(t)` for all `n ≥ 2`. -/
theorem hasDerivAt_polyS {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (polyS n c) ((-1 : ℝ) ^ n * polyS (n - 1) c t) t := by
  have hlead : HasDerivAt (fun s : ℝ ↦ s ^ (n - 1) / (((n - 1).factorial : ℕ) : ℝ))
      (t ^ (n - 2) / (((n - 2).factorial : ℕ) : ℝ)) t := by
    have hp := (hasDerivAt_pow (n - 1) t).div_const (((n - 1).factorial : ℕ) : ℝ)
    have hsub1 : n - 1 - 1 = n - 2 := by omega
    have hfac : (((n - 1).factorial : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) * (((n - 2).factorial : ℕ) : ℝ) := by
      have hpos : n - 1 = (n - 2) + 1 := by omega
      rw [hpos, Nat.factorial_succ, Nat.cast_mul]
    have hfac2 : (((n - 2).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    convert hp using 1; rw [hsub1, hfac]; field_simp [hfac2, hn1_ne]
  have hterm : ∀ r ∈ Icc 2 (n - 1),
      HasDerivAt
        (fun s : ℝ ↦ ((-1 : ℝ) ^ (r + 1) / (((n - r).factorial : ℕ) : ℝ)) * s ^ (n - r) * c r)
        (((-1 : ℝ) ^ (r + 1) / (((n - 1 - r).factorial : ℕ) : ℝ)) * t ^ (n - 1 - r) * c r) t := by
    intro r hr
    simp only [mem_Icc] at hr
    have hp := ((hasDerivAt_pow (n - r) t).const_mul
      ((-1 : ℝ) ^ (r + 1) / (((n - r).factorial : ℕ) : ℝ))).mul_const (c r)
    have hsub1 : n - r - 1 = n - 1 - r := by omega
    have hfac : (((n - r).factorial : ℕ) : ℝ) =
        ((n - r : ℕ) : ℝ) * (((n - 1 - r).factorial : ℕ) : ℝ) := by
      have hpos : n - r = (n - 1 - r) + 1 := by omega
      rw [hpos, Nat.factorial_succ, Nat.cast_mul]
    have hfac2 : (((n - 1 - r).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnr_ne : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    convert hp using 1; rw [hsub1, hfac]; field_simp [hfac2, hnr_ne]
  have hsum_d : HasDerivAt
      (fun s : ℝ ↦ ∑ r ∈ Icc 2 n,
        ((-1 : ℝ) ^ (r + 1) / (((n - r).factorial : ℕ) : ℝ)) * s ^ (n - r) * c r)
      (∑ r ∈ Icc 2 (n - 1),
        ((-1 : ℝ) ^ (r + 1) / (((n - 1 - r).factorial : ℕ) : ℝ)) * t ^ (n - 1 - r) * c r) t := by
    have hsplit : Icc 2 n = insert n (Icc 2 (n - 1)) := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    have hconst : HasDerivAt
        (fun s : ℝ ↦ ((-1 : ℝ) ^ (n + 1) / (((n - n).factorial : ℕ) : ℝ)) * s ^ (n - n) * c n)
        0 t := by
      simp only [Nat.sub_self, pow_zero, mul_one]; exact hasDerivAt_const t _
    convert (HasDerivAt.sum hterm).add hconst using 1
    · ext s; rw [hsplit, sum_insert (by simp; omega), add_comm]; simp
    · ring
  convert (hlead.add hsum_d).const_mul (sigmaSign n) using 1
  · ext y; simp [polyS]
  · unfold polyS
    have hsig : sigmaSign n = (-1 : ℝ) ^ n * sigmaSign (n - 1) := by
      have h1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [sigmaSign_succ, ← h1]
    have hsub2 : n - 1 - 1 = n - 2 := by omega
    rw [hsig, hsub2]; ring

/-! ### Unsigned Characteristic Polynomial `σ_n S_{n-1}(t)` -/

/-- The unsigned characteristic polynomial `σ_n S_{n-1}(t)`, whose derivative for `n ≥ 2`
satisfies `(σ_n S_{n-1})'(t) = σ_{n-1} S_{n-2}(t)` without alternating sign factors. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unsignedPolyS (n : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  sigmaSign n * polyS n c t

theorem unsignedPolyS_def (n : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    unsignedPolyS n c t = sigmaSign n * polyS n c t := rfl

/-- Explicit polynomial expansion of `σ_n S_{n-1}(t)`. -/
theorem unsignedPolyS_eq_sum (n : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    unsignedPolyS n c t =
      t ^ (n - 1) / (((n - 1).factorial : ℕ) : ℝ) +
        ∑ r ∈ Icc 2 n,
          ((-1 : ℝ) ^ (r + 1) / (((n - r).factorial : ℕ) : ℝ)) * t ^ (n - r) * c r := by
  rw [unsignedPolyS_def, polyS_def, ← mul_assoc, sigmaSign_mul_self, one_mul]

/-- Recovery of `S_{n-1}(t)` from the unsigned polynomial `σ_n S_{n-1}(t)`. -/
theorem polyS_eq_sigmaSign_mul_unsignedPolyS (n : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    polyS n c t = sigmaSign n * unsignedPolyS n c t := by
  rw [unsignedPolyS_def, ← mul_assoc, sigmaSign_mul_self, one_mul]

/-- Unsigned derivative identity `(σ_n S_{n-1})'(t) = σ_{n-1} S_{n-2}(t)` for `n ≥ 2`. -/
theorem hasDerivAt_unsignedPolyS {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (unsignedPolyS n c) (unsignedPolyS (n - 1) c t) t := by
  have hd := (hasDerivAt_polyS hn c t).const_mul (sigmaSign n)
  convert hd using 1
  · rfl
  · have hsig : sigmaSign n = (-1 : ℝ) ^ n * sigmaSign (n - 1) := by
      have h1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [sigmaSign_succ, ← h1]
    have hpow2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨n, by ring⟩
    rw [unsignedPolyS_def, hsig]
    calc
      sigmaSign (n - 1) * polyS (n - 1) c t
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (sigmaSign (n - 1) * polyS (n - 1) c t) := by
          rw [hpow2, one_mul]
      _ = (-1 : ℝ) ^ n * sigmaSign (n - 1) * ((-1 : ℝ) ^ n * polyS (n - 1) c t) := by ring

/-- Smoothness (`ContDiff ℝ k`) of the unsigned polynomial `σ_n S_{n-1}`. -/
theorem unsignedPolyS_contDiff (n : ℕ) (c : ℕ → ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (unsignedPolyS n c) := by
  have hfn : unsignedPolyS n c = fun t : ℝ ↦
      t ^ (n - 1) / (((n - 1).factorial : ℕ) : ℝ) +
        ∑ r ∈ Icc 2 n,
          ((-1 : ℝ) ^ (r + 1) / (((n - r).factorial : ℕ) : ℝ)) * t ^ (n - r) * c r :=
    funext (unsignedPolyS_eq_sum n c)
  rw [hfn]
  refine (contDiff_id.pow (n - 1)).div_const _ |>.add ?_
  refine ContDiff.sum fun r _ ↦ ?_
  exact (contDiff_const.mul (contDiff_id.pow (n - r))).mul contDiff_const

/-- Smoothness (`ContDiff ℝ k`) of the polynomial `S_{n-1}`. -/
theorem polyS_contDiff (n : ℕ) (c : ℕ → ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (polyS n c) := by
  have hfn : polyS n c = fun t : ℝ ↦ sigmaSign n * unsignedPolyS n c t :=
    funext (polyS_eq_sigmaSign_mul_unsignedPolyS n c)
  rw [hfn]
  exact contDiff_const.mul (unsignedPolyS_contDiff n c k)

end Papers.arxiv_2104_04800
