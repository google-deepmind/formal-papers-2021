module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.BideterminantReduction
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Papers.arxiv_2112_00792.PartialDerivatives

import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Derivatives of Bideterminants

This module formalizes the bideterminant differentiation lemmas from Section 5 of Andrews and
Forbes (arXiv:2112.00792):

* `Papers.arxiv_2112_00792.bidet_single_partial` (`lem:bideterminant single partial`):
  differentiating a nonzero bideterminant `(S|T)` with respect to `x_{i,j}` to its full individual
  degree yields `± (S'|T') ≠ 0`.
* `Papers.arxiv_2112_00792.bidet_nonzero_partials` (`lem:bideterminant nonzero partials`):
  existence of nonzero multi-variable Hasse derivatives supported on matched subsets `R ⊆ S(1,•)`,
  `C ⊆ T(1,•)`, with all orders `1` when `CharZero F`.
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial

section BidetPartials

variable {F : Type*} [Field F]

/-! ### Row minors and single-variable Hasse derivatives -/

private theorem finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

private theorem prod_X_eq_monomial {ι σ : Type*} (s : Finset ι) (f : ι → σ) :
    (∏ u ∈ s, (MvPolynomial.X (f u) : MvPolynomial σ F)) =
      MvPolynomial.monomial (∑ u ∈ s, Finsupp.single (f u) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private theorem not_mem_erase_of_nodup {α : Type*} [DecidableEq α] {a : List α}
    (ha : a.Nodup) (x : α) : x ∉ a.erase x := by
  induction a with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons] at ha
    by_cases h : y = x
    · subst h; simp [ha.1]
    · simp only [List.erase_cons, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, not_or]
      exact ⟨Ne.symm h, ih ha.2⟩

/-- Over a field, every `rowMinor F a b` with equal-length nodup lists is nonzero. -/
theorem rowMinor_ne_zero {n m : ℕ} {a : List (Fin n)} {b : List (Fin m)}
    (hlen : a.length = b.length) (ha : a.Nodup) (hb : b.Nodup) :
    rowMinor F a b ≠ 0 := by
  classical
  let k := a.length
  let e : (Fin n × Fin m) →₀ ℕ := ∑ u : Fin k, Finsupp.single (a[u], b[u.cast hlen]) 1
  intro h0
  have hcoeff : (rowMinor F a b).coeff e = 1 := by
    simp only [rowMinor_def]
    rw [dite_eq_left_of_eq_true (eq_true hlen), Matrix.det_apply, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.of_apply]
      rw [prod_X_eq_monomial (F := F) Finset.univ (fun u : Fin k => (a[u], b[u.cast hlen]))]
      simp [e, MvPolynomial.coeff_monomial]
    · intro τ _ hτ1
      simp only [Matrix.of_apply]
      rw [prod_X_eq_monomial (F := F) Finset.univ (fun u : Fin k => (a[τ u], b[u.cast hlen]))]
      have hsmul : (Equiv.Perm.sign τ) • MvPolynomial.monomial
          (∑ u : Fin k, Finsupp.single (a[τ u], b[u.cast hlen]) 1) (1 : F) =
          MvPolynomial.monomial (∑ u : Fin k, Finsupp.single (a[τ u], b[u.cast hlen]) 1)
            ((Equiv.Perm.sign τ : ℤ) : F) := by
        rw [Units.smul_def, zsmul_eq_mul,
          ← map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin n × Fin m) F),
          MvPolynomial.C_mul_monomial, mul_one]
      rw [hsmul]
      have hne : (∑ u : Fin k, Finsupp.single (a[τ u], b[u.cast hlen]) 1) ≠ e := by
        intro heq
        apply hτ1
        ext u
        have hval := DFunLike.congr_fun heq (a[u], b[u.cast hlen])
        dsimp only [e] at hval
        rw [finset_sum_finsupp_apply, finset_sum_finsupp_apply] at hval
        simp only [Finsupp.single_apply] at hval
        have hrhs : (∑ x : Fin k,
            if (a[x], b[x.cast hlen]) = (a[u], b[u.cast hlen]) then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single u]
          · simp
          · intro x _ hxu
            have hax : a[x] ≠ a[u] := fun h => hxu (List.nodup_iff_injective_getElem.1 ha h)
            have hpair : (a[x], b[x.cast hlen]) ≠ (a[u], b[u.cast hlen]) :=
              fun h => hax (Prod.mk.inj h).1
            simp only [hpair, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hrhs] at hval
        have hterm : ∃ x : Fin k, (a[τ x], b[x.cast hlen]) = (a[u], b[u.cast hlen]) := by
          by_contra hnone
          push Not at hnone
          have h0' : (∑ x : Fin k,
              if (a[τ x], b[x.cast hlen]) = (a[u], b[u.cast hlen]) then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp only [hnone x, ↓reduceIte]
          omega
        rcases hterm with ⟨x, hx⟩
        rcases Prod.mk.inj hx with ⟨hxa, hxb⟩
        have hxu : x = u := by
          have := List.nodup_iff_injective_getElem.1 hb hxb
          exact Fin.ext (by simpa using congrArg Fin.val this)
        subst hxu
        have hτu : τ x = x := List.nodup_iff_injective_getElem.1 ha hxa
        exact congrArg Fin.val hτu
      rw [MvPolynomial.coeff_monomial]
      simp only [hne, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact zero_ne_one hcoeff

/-- Converse: if `rowMinor F a b ≠ 0`, then `a.length = b.length`, `a.Nodup`, and `b.Nodup`. -/
theorem rowMinor_ne_zero_iff {n m : ℕ} {a : List (Fin n)} {b : List (Fin m)} :
    rowMinor F a b ≠ 0 ↔ a.length = b.length ∧ a.Nodup ∧ b.Nodup := by
  refine ⟨fun hne => ?_, fun ⟨hl, ha, hb⟩ => rowMinor_ne_zero hl ha hb⟩
  have hlen : a.length = b.length := by
    by_contra h
    apply hne
    simp only [rowMinor_def]
    rw [dite_eq_right_of_eq_false (eq_false h)]
  refine ⟨hlen, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne_ij
    apply hne
    simp only [rowMinor_def]
    rw [dite_eq_left_of_eq_true (eq_true hlen)]
    refine Matrix.det_zero_of_row_eq hne_ij ?_
    funext k
    simp [hij]
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne_ij
    apply hne
    simp only [rowMinor_def]
    rw [dite_eq_left_of_eq_true (eq_true hlen)]
    refine Matrix.det_zero_of_column_eq (i := i.cast hlen.symm) (j := j.cast hlen.symm)
      (fun h => hne_ij (Fin.ext (by simpa using congrArg Fin.val h))) ?_
    intro k
    simp [hij]

/-- A row minor `rowMinor F a b` has `degreeOf (i, j) = 0` when `¬ (i ∈ a ∧ j ∈ b)`. -/
theorem rowMinor_degreeOf_eq_zero {n m : ℕ} {a : List (Fin n)} {b : List (Fin m)}
    {i : Fin n} {j : Fin m} (hnot : ¬ (i ∈ a ∧ j ∈ b)) :
    (rowMinor F a b).degreeOf (i, j) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun d hd => ?_
  apply Nat.le_of_eq
  simp only [rowMinor_def] at hd
  split_ifs at hd with hlen
  · rw [Matrix.det_apply] at hd
    rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum hd) with ⟨τ, _, hτ⟩
    simp only [Matrix.of_apply] at hτ
    rw [prod_X_eq_monomial (F := F) Finset.univ (fun u : Fin a.length => (a[τ u], b[u.cast hlen]))]
      at hτ
    have hsmul : (Equiv.Perm.sign τ) • MvPolynomial.monomial
        (∑ u : Fin a.length, Finsupp.single (a[τ u], b[u.cast hlen]) 1) (1 : F) =
        MvPolynomial.monomial (∑ u : Fin a.length, Finsupp.single (a[τ u], b[u.cast hlen]) 1)
          ((Equiv.Perm.sign τ : ℤ) : F) := by
      rw [Units.smul_def, zsmul_eq_mul,
        ← map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin n × Fin m) F),
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hsmul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hτ
    have hd_eq : d = ∑ u : Fin a.length, Finsupp.single (a[τ u], b[u.cast hlen]) 1 := by
      by_contra hne
      simp only [Ne.symm hne, ↓reduceIte] at hτ
      exact hτ rfl
    rw [hd_eq, finset_sum_finsupp_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [Finsupp.single_apply]
    have hpair : (a[τ u], b[u.cast hlen]) ≠ (i, j) := fun h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact hnot ⟨h1 ▸ List.getElem_mem _, h2 ▸ List.getElem_mem _⟩
    simp only [hpair, ↓reduceIte]
  · simp at hd

/-- Helper: removing index `p` from a nodup list `a` equals `a.erase a[p]`. -/
private theorem list_erase_getElem_of_nodup {α : Type*} [DecidableEq α] {a : List α}
    (ha : a.Nodup) (p : Fin a.length) : a.erase a[p] = a.eraseIdx p.1 := by
  induction a with
  | nil => exact Fin.elim0 p
  | cons x xs ih =>
    rw [List.nodup_cons] at ha
    cases p using Fin.cases with
    | zero => simp
    | succ p' =>
      have hne : x ≠ xs[p'] := fun h => ha.1 (h ▸ List.getElem_mem _)
      have hget : (x :: xs)[p'.succ] = xs[p'] := rfl
      rw [hget, List.erase_cons, beq_false_of_ne hne,
        show (if (false = true) then xs else x :: xs.erase xs[p']) = x :: xs.erase xs[p'] by simp,
        Fin.val_succ, List.eraseIdx_cons_succ]
      exact congrArg (x :: ·) (ih ha.2 p')

/-- First-order Hasse derivative of `rowMinor F a b` at `(i, j)` when `i ∈ a`, `j ∈ b`. -/
theorem rowMinor_hasseDeriv_single_mem {n m : ℕ} {a : List (Fin n)} {b : List (Fin m)}
    (hlen : a.length = b.length) (ha : a.Nodup) (hb : b.Nodup)
    {i : Fin n} {j : Fin m} (hi : i ∈ a) (hj : j ∈ b) :
    (rowMinor F a b).degreeOf (i, j) = 1 ∧
      ∃ ε : ℤˣ, MvPolynomial.hasseDeriv (Finsupp.single (i, j) 1) (rowMinor F a b) =
        (ε : ℤ) * rowMinor F (a.erase i) (b.erase j) := by
  classical
  obtain ⟨p, hp_lt, hp_eq⟩ := List.mem_iff_getElem.1 hi
  obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.1 hj
  cases ha_len : a.length with
  | zero => omega
  | succ k =>
    have hb_len : b.length = k + 1 := hlen.symm.trans ha_len
    let pF : Fin (k + 1) := ⟨p, ha_len ▸ hp_lt⟩
    let qF : Fin (k + 1) := ⟨q, hb_len ▸ hq_lt⟩
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin n × Fin m) F) :=
      Matrix.of fun u v => MvPolynomial.X (a[u.cast ha_len.symm], b[v.cast hb_len.symm])
    have hrm_eq : rowMinor F a b = M.det := by
      simp only [rowMinor_def]
      rw [dite_eq_left_of_eq_true (eq_true hlen)]
      let e : Fin a.length ≃ Fin (k + 1) := finCongr ha_len
      rw [← Matrix.det_submatrix_equiv_self e]
      congr 1
    have hsub_eq : ∀ v : Fin (k + 1),
        (M.submatrix pF.succAbove v.succAbove).det =
          rowMinor F (a.eraseIdx p) (b.eraseIdx v.1) := fun v => by
      have ha' : (a.eraseIdx p).length = k := by rw [List.length_eraseIdx_of_lt hp_lt]; omega
      have hv_lt : v.1 < b.length := hb_len.symm ▸ v.2
      have hb' : (b.eraseIdx v.1).length = k := by rw [List.length_eraseIdx_of_lt hv_lt]; omega
      have hlen' : (a.eraseIdx p).length = (b.eraseIdx v.1).length := ha'.trans hb'.symm
      simp only [rowMinor_def]
      rw [dite_eq_left_of_eq_true (eq_true hlen')]
      let e : Fin (a.eraseIdx p).length ≃ Fin k := finCongr ha'
      rw [← Matrix.det_submatrix_equiv_self e]
      congr 1; ext u w
      simp only [Matrix.submatrix_apply, Matrix.of_apply, M]
      have hga : (a.eraseIdx p)[u] = a[(pF.succAbove (e u)).cast ha_len.symm] := by
        change (a.eraseIdx p)[u.1] = a[(pF.succAbove (e u)).1]
        rw [List.getElem_eraseIdx]
        have heu : (e u).1 = u.1 := rfl
        by_cases hlt : u.1 < p
        · have hltF : (e u).castSucc < pF := by change (e u).1 < p; omega
          simp only [hlt, ↓reduceIte, Fin.succAbove, hltF]
          congr 1
        · have hltF : ¬ (e u).castSucc < pF := by change ¬ (e u).1 < p; omega
          simp only [hlt, ↓reduceIte, Fin.succAbove, hltF]
          congr 1
      have hgb : (b.eraseIdx v.1)[w.cast hlen'] = b[(v.succAbove (e w)).cast hb_len.symm] := by
        change (b.eraseIdx v.1)[w.1] = b[(v.succAbove (e w)).1]
        rw [List.getElem_eraseIdx]
        have hew : (e w).1 = w.1 := rfl
        by_cases hlt : w.1 < v.1
        · have hltF : (e w).castSucc < v := by change (e w).1 < v.1; omega
          simp only [hlt, ↓reduceIte, Fin.succAbove, hltF]
          congr 1
        · have hltF : ¬ (e w).castSucc < v := by change ¬ (e w).1 < v.1; omega
          simp only [hlt, ↓reduceIte, Fin.succAbove, hltF]
          congr 1
      rw [← hga, ← hgb]
    have hnot_in_sub : ∀ v : Fin (k + 1), ¬ (i ∈ a.eraseIdx p ∧ j ∈ b.eraseIdx v.1) := fun v h => by
      have ha_er : a.eraseIdx p = a.erase i := by
        rw [← hp_eq]; exact (list_erase_getElem_of_nodup ha ⟨p, hp_lt⟩).symm
      rw [ha_er] at h
      exact not_mem_erase_of_nodup ha i h.1
    have hsub_deg0 : ∀ v : Fin (k + 1),
        (M.submatrix pF.succAbove v.succAbove).det.degreeOf (i, j) = 0 := fun v => by
      rw [hsub_eq v]; exact rowMinor_degreeOf_eq_zero (hnot_in_sub v)
    have hlap := Matrix.det_succ_row M pF
    have hderiv_eq : MvPolynomial.hasseDeriv (Finsupp.single (i, j) 1) (rowMinor F a b) =
        ((-1 : ℤ) ^ (p + q) : ℤ) * rowMinor F (a.erase i) (b.erase j) := by
      rw [hrm_eq, hlap, map_sum]
      rw [Finset.sum_eq_single qF]
      · have hMpq : M pF qF = MvPolynomial.X (i, j) := by
          change MvPolynomial.X (a[p]'hp_lt, b[q]'hq_lt) = MvPolynomial.X (i, j)
          rw [hp_eq, hq_eq]
        rw [hMpq]
        have hsign : ((-1 : MvPolynomial (Fin n × Fin m) F) ^ (pF.1 + qF.1)) =
            MvPolynomial.C (((-1 : ℤ) ^ (p + q) : ℤ) : F) := by
          simp [pF, qF]
        rw [mul_assoc, hsign, ← MvPolynomial.smul_eq_C_mul, map_smul, hasseDeriv_single_mul]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self]
        have hX1 : MvPolynomial.hasseDeriv (Finsupp.single (i, j) 1)
            (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin m) F) = 1 := by
          rw [MvPolynomial.X, MvPolynomial.hasseDeriv_monomial]; simp
        have hd0 : MvPolynomial.hasseDeriv (Finsupp.single (i, j) 1)
            (M.submatrix pF.succAbove qF.succAbove).det = 0 :=
          MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt (i := (i, j)) (by rw [hsub_deg0 qF]; simp)
        rw [hX1, hd0, mul_zero, zero_add, one_mul, hsub_eq qF]
        have ha_er : a.eraseIdx p = a.erase i := by
          rw [← hp_eq]; exact (list_erase_getElem_of_nodup ha ⟨p, hp_lt⟩).symm
        have hb_er : b.eraseIdx qF.1 = b.erase j := by
          rw [← hq_eq]; exact (list_erase_getElem_of_nodup hb ⟨q, hq_lt⟩).symm
        rw [ha_er, hb_er, MvPolynomial.smul_eq_C_mul]
        simp
      · intro v _ hvq
        have hMpv : M pF v = MvPolynomial.X (i, b[v.cast hb_len.symm]) := by
          change MvPolynomial.X (a[p]'hp_lt, b[v.cast hb_len.symm]) = _
          rw [hp_eq]
        have hbv_ne : b[v.cast hb_len.symm] ≠ j := by
          intro hEq
          have h1 : b[v.cast hb_len.symm] = b[q]'hq_lt := hEq.trans hq_eq.symm
          have h2 := List.nodup_iff_injective_getElem.1 hb
            (a₁ := v.cast hb_len.symm) (a₂ := ⟨q, hq_lt⟩) h1
          exact hvq (Fin.ext (by simpa [qF] using congrArg Fin.val h2))
        have hdeg_term : ((-1 : MvPolynomial (Fin n × Fin m) F) ^ (pF.1 + v.1) * M pF v *
            (M.submatrix pF.succAbove v.succAbove).det).degreeOf (i, j) = 0 := by
          have h1 : ((-1 : MvPolynomial (Fin n × Fin m) F) ^ (pF.1 + v.1)).degreeOf (i, j) = 0 := by
            rw [show (-1 : MvPolynomial (Fin n × Fin m) F) ^ (pF.1 + v.1) =
              MvPolynomial.C ((-1 : F) ^ (pF.1 + v.1)) by simp, MvPolynomial.degreeOf_C]
          have h2 : (M pF v).degreeOf (i, j) = 0 := by
            rw [hMpv, MvPolynomial.degreeOf_X]
            have hne_pair : (i, j) ≠ (i, b[v.cast hb_len.symm]) :=
              fun h => hbv_ne (Prod.mk.inj h).2.symm
            simp only [hne_pair, ↓reduceIte]
          apply Nat.le_zero.1
          calc ((-1 : MvPolynomial (Fin n × Fin m) F) ^ (pF.1 + v.1) * M pF v *
                (M.submatrix pF.succAbove v.succAbove).det).degreeOf (i, j)
              ≤ ((-1 : MvPolynomial (Fin n × Fin m) F) ^ (pF.1 + v.1) * M pF v).degreeOf (i, j) +
                (M.submatrix pF.succAbove v.succAbove).det.degreeOf (i, j) :=
                MvPolynomial.degreeOf_mul_le (i, j) _ _
            _ ≤ ((-1 : MvPolynomial (Fin n × Fin m) F) ^ (pF.1 + v.1)).degreeOf (i, j) +
                (M pF v).degreeOf (i, j) +
                (M.submatrix pF.succAbove v.succAbove).det.degreeOf (i, j) :=
                Nat.add_le_add_right (MvPolynomial.degreeOf_mul_le (i, j) _ _) _
            _ = 0 := by rw [h1, h2, hsub_deg0 v]
        exact MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt (i := (i, j))
          (by rw [hdeg_term]; simp)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdeg_le : (rowMinor F a b).degreeOf (i, j) ≤ 1 := by
      rw [hrm_eq, hlap]
      refine (MvPolynomial.degreeOf_sum_le (i, j) _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro v _
      have h1 : ((-1 : MvPolynomial (Fin n × Fin m) F) ^ (pF.1 + v.1)).degreeOf (i, j) = 0 := by
        rw [show (-1 : MvPolynomial (Fin n × Fin m) F) ^ (pF.1 + v.1) =
          MvPolynomial.C ((-1 : F) ^ (pF.1 + v.1)) by simp, MvPolynomial.degreeOf_C]
      have h2 : (M pF v).degreeOf (i, j) ≤ 1 := by
        simp only [M, Matrix.of_apply, MvPolynomial.degreeOf_X]; split_ifs <;> omega
      calc ((-1 : MvPolynomial (Fin n × Fin m) F) ^ (pF.1 + v.1) * M pF v *
            (M.submatrix pF.succAbove v.succAbove).det).degreeOf (i, j)
          ≤ ((-1 : MvPolynomial (Fin n × Fin m) F) ^ (pF.1 + v.1) * M pF v).degreeOf (i, j) +
            (M.submatrix pF.succAbove v.succAbove).det.degreeOf (i, j) :=
            MvPolynomial.degreeOf_mul_le (i, j) _ _
        _ ≤ ((-1 : MvPolynomial (Fin n × Fin m) F) ^ (pF.1 + v.1)).degreeOf (i, j) +
            (M pF v).degreeOf (i, j) +
            (M.submatrix pF.succAbove v.succAbove).det.degreeOf (i, j) :=
            Nat.add_le_add_right (MvPolynomial.degreeOf_mul_le (i, j) _ _) _
        _ ≤ 1 := by rw [h1, hsub_deg0 v]; omega
    have hderiv_ne : MvPolynomial.hasseDeriv (Finsupp.single (i, j) 1) (rowMinor F a b) ≠ 0 := by
      rw [hderiv_eq]
      have hrm'_ne : rowMinor F (a.erase i) (b.erase j) ≠ 0 := by
        refine rowMinor_ne_zero ?_ (ha.erase i) (hb.erase j)
        rw [List.length_erase_of_mem hi, List.length_erase_of_mem hj, hlen]
      have hsign_ne : ((((-1 : ℤ) ^ (p + q) : ℤ) : MvPolynomial (Fin n × Fin m) F)) ≠ 0 := by
        rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
        exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
      exact mul_ne_zero hsign_ne hrm'_ne
    have hdeg_ge : 1 ≤ (rowMinor F a b).degreeOf (i, j) := by
      by_contra hlt
      exact hderiv_ne (MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt (i := (i, j))
        (by simp; omega))
    refine ⟨le_antisymm hdeg_le hdeg_ge,
      ⟨(-1 : ℤ) ^ (p + q), (-1 : ℤ) ^ (p + q), ?_, ?_⟩, hderiv_eq⟩
    · rw [← pow_add]; simp [← two_mul, pow_mul]
    · rw [← pow_add]; simp [← two_mul, pow_mul]

/-- Leading `x`-coefficient polynomial of `p ∈ MvPolynomial σ F`. -/
private noncomputable def leadPartX {σ : Type*} (x : σ)
    (p : MvPolynomial σ F) : MvPolynomial σ F :=
  ∑ m ∈ p.support.filter (fun m => m x = p.degreeOf x),
    MvPolynomial.monomial (m.erase x) (p.coeff m)

private theorem leadPartX_ne_zero {σ : Type*} (x : σ)
    {p : MvPolynomial σ F} (hp : p ≠ 0) : leadPartX x p ≠ 0 := by
  classical
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.2 hp
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := Finset.exists_mem_eq_sup' hne (fun m : σ →₀ ℕ => m x)
  have hm₀_deg : m₀ x = p.degreeOf x := by
    rw [MvPolynomial.degreeOf_eq_sup]
    have hsup : p.support.sup (fun m : σ →₀ ℕ => m x) = p.support.sup' hne (fun m => m x) := by
      rw [Finset.sup'_eq_sup]
    rw [hsup, hm₀_max]
  intro h0
  have hcoeff := congrArg (fun P => P.coeff (m₀.erase x)) h0
  rw [AddMonoidAlgebra.coeff_zero, leadPartX, MvPolynomial.coeff_sum] at hcoeff
  rw [Finset.sum_eq_single m₀] at hcoeff
  · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
    exact (MvPolynomial.mem_support_iff.1 hm₀_mem) hcoeff
  · intro m hm hm0
    rw [MvPolynomial.coeff_monomial]
    have hne_er : m.erase x ≠ m₀.erase x := by
      intro heq
      apply hm0
      ext y
      by_cases hy : y = x
      · subst hy
        exact (Finset.mem_filter.1 hm).2.trans hm₀_deg.symm
      · have := DFunLike.congr_fun heq y
        simpa [Finsupp.erase_ne hy] using this
    simp [hne_er]
  · intro hnot
    exact absurd (Finset.mem_filter.2 ⟨hm₀_mem, hm₀_deg⟩) hnot

/-- `degreeOf x (p * q) = p.degreeOf x + q.degreeOf x` over any field `F` when `p ≠ 0`, `q ≠ 0`. -/
private theorem degreeOf_mul_of_ne_zero {σ : Type*} (x : σ)
    {p q : MvPolynomial σ F} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).degreeOf x = p.degreeOf x + q.degreeOf x := by
  classical
  apply le_antisymm (MvPolynomial.degreeOf_mul_le x p q)
  have hprod_ne : leadPartX x p * leadPartX x q ≠ 0 :=
    mul_ne_zero (leadPartX_ne_zero x hp) (leadPartX_ne_zero x hq)
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.2 hprod_ne
  have he_x : e x = 0 := by
    rw [leadPartX, leadPartX, Finset.sum_mul] at he
    rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum he) with ⟨m₁, _, hm₁⟩
    rw [Finset.mul_sum] at hm₁
    rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum hm₁) with ⟨m₂, _, hm₂⟩
    rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_monomial] at hm₂
    have he_eq : e = m₁.erase x + m₂.erase x := by
      by_contra hne; simp [Ne.symm hne] at hm₂
    rw [he_eq, Finsupp.add_apply, Finsupp.erase_same, Finsupp.erase_same, add_zero]
  let e' : σ →₀ ℕ := e + Finsupp.single x (p.degreeOf x + q.degreeOf x)
  have hcoeff_eq : (p * q).coeff e' = (leadPartX x p * leadPartX x q).coeff e := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    let φ : (σ →₀ ℕ) × (σ →₀ ℕ) → (σ →₀ ℕ) × (σ →₀ ℕ) :=
      fun ab => (ab.1 + Finsupp.single x (p.degreeOf x), ab.2 + Finsupp.single x (q.degreeOf x))
    have hcoeff_lp : ∀ (r : MvPolynomial σ F) (u : σ →₀ ℕ),
        (leadPartX x r).coeff u =
          if u x = 0 then r.coeff (u + Finsupp.single x (r.degreeOf x)) else 0 := fun r u => by
      rw [leadPartX, MvPolynomial.coeff_sum]
      by_cases hux : u x = 0
      · simp only [hux, ↓reduceIte]
        let u' := u + Finsupp.single x (r.degreeOf x)
        have hu'_er : u'.erase x = u := by
          ext y
          by_cases hy : y = x
          · subst hy; simp [hux]
          · simp [u', Finsupp.erase_ne hy]
        have hu'_x : u' x = r.degreeOf x := by simp [u', hux]
        by_cases hmem : u' ∈ r.support.filter (fun m => m x = r.degreeOf x)
        · rw [Finset.sum_eq_single u']
          · simp [hu'_er, MvPolynomial.coeff_monomial, u']
          · intro m hm hmu
            rw [MvPolynomial.coeff_monomial]
            have hne : m.erase x ≠ u := by
              intro heq; apply hmu
              ext y
              by_cases hy : y = x
              · subst hy; exact (Finset.mem_filter.1 hm).2.trans hu'_x.symm
              · have := DFunLike.congr_fun heq y
                simp only [Finsupp.erase_ne hy] at this
                simpa [u', Finsupp.single_eq_of_ne hy] using this
            simp [hne]
          · intro h; exact absurd hmem h
        · rw [Finset.sum_eq_zero]
          · have hnot : u' ∉ r.support := fun h => hmem (Finset.mem_filter.2 ⟨h, hu'_x⟩)
            exact (MvPolynomial.notMem_support_iff.1 hnot).symm
          · intro m hm
            rw [MvPolynomial.coeff_monomial]
            have hne : m.erase x ≠ u := by
              intro heq
              have hmeq : m = u' := by
                ext y
                by_cases hy : y = x
                · subst hy; exact (Finset.mem_filter.1 hm).2.trans hu'_x.symm
                · have := DFunLike.congr_fun heq y
                  simp only [Finsupp.erase_ne hy] at this
                  simpa [u', Finsupp.single_eq_of_ne hy] using this
              exact hmem (hmeq ▸ hm)
            simp [hne]
      · simp only [hux, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [MvPolynomial.coeff_monomial]
        have hne : m.erase x ≠ u := fun heq => hux (by rw [← heq, Finsupp.erase_same])
        simp [hne]
    have hsub : (Finset.HasAntidiagonal.antidiagonal e).image φ ⊆
        Finset.HasAntidiagonal.antidiagonal e' := by
      intro ab hab
      rcases Finset.mem_image.1 hab with ⟨uv, huv, rfl⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv ⊢
      dsimp only [φ, e']
      rw [← huv, Finsupp.single_add]
      abel
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun uv₁ _ uv₂ _ h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (add_right_cancel h1) (add_right_cancel h2))]
      refine Finset.sum_congr rfl fun uv huv => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      have hu0 : uv.1 x = 0 := by
        have := DFunLike.congr_fun huv x
        rw [Finsupp.add_apply, he_x] at this
        omega
      have hv0 : uv.2 x = 0 := by
        have := DFunLike.congr_fun huv x
        rw [Finsupp.add_apply, he_x] at this
        omega
      simp [φ, hcoeff_lp, hu0, hv0]
    · intro ab hab hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_cases hp0 : p.coeff ab.1 = 0
      · rw [hp0, zero_mul]
      · by_cases hq0 : q.coeff ab.2 = 0
        · rw [hq0, mul_zero]
        · exfalso
          have h1 : ab.1 x ≤ p.degreeOf x := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun m : σ →₀ ℕ => m x) (MvPolynomial.mem_support_iff.2 hp0)
          have h2 : ab.2 x ≤ q.degreeOf x := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun m : σ →₀ ℕ => m x) (MvPolynomial.mem_support_iff.2 hq0)
          have hsum_x : ab.1 x + ab.2 x = p.degreeOf x + q.degreeOf x := by
            have := DFunLike.congr_fun hab x
            simpa [e', he_x] using this
          have hx1 : ab.1 x = p.degreeOf x := by omega
          have hx2 : ab.2 x = q.degreeOf x := by omega
          apply hnot
          rw [Finset.mem_image]
          refine ⟨(ab.1.erase x, ab.2.erase x), ?_, ?_⟩
          · rw [Finset.HasAntidiagonal.mem_antidiagonal]
            ext y
            by_cases hy : y = x
            · subst hy; simp [he_x]
            · have := DFunLike.congr_fun hab y
              simp only [Finsupp.add_apply, Finsupp.erase_ne hy]
              simpa [e', Finsupp.single_eq_of_ne hy] using this
          · apply Prod.ext <;> ext y <;> by_cases hy : y = x
            · subst hy; simp [φ, hx1]
            · simp [φ, Finsupp.erase_ne hy, Finsupp.single_eq_of_ne hy]
            · subst hy; simp [φ, hx2]
            · simp [φ, Finsupp.erase_ne hy, Finsupp.single_eq_of_ne hy]
  have he'_supp : e' ∈ (p * q).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_eq]
    exact MvPolynomial.mem_support_iff.1 he
  conv_rhs => rw [MvPolynomial.degreeOf_eq_sup]
  have hle : e' x ≤ (p * q).support.sup (fun m : σ →₀ ℕ => m x) :=
    Finset.le_sup (f := fun m : σ →₀ ℕ => m x) he'_supp
  simpa [e', he_x] using hle

/-- Row-wise deletion operator used in Lemma `lem:bideterminant single partial`. -/
@[expose] def erasePairRows {n m : ℕ} (i : Fin n) (j : Fin m)
    (S : List (List (Fin n))) (T : List (List (Fin m))) :
    List (List (Fin n)) × List (List (Fin m)) :=
  ((S.zip T).map fun p => if i ∈ p.1 ∧ j ∈ p.2 then p.1.erase i else p.1,
   (S.zip T).map fun p => if i ∈ p.1 ∧ j ∈ p.2 then p.2.erase j else p.2)

/-- **Lemma `lem:bideterminant single partial`**: Differentiating a nonzero bideterminant `(S|T)`
with respect to `x_{i,j}` to order `d = deg_{x_{i,j}}(S|T)` yields `± (S'|T') ≠ 0`, where `(S',T')`
erases `i` and `j` from every row containing both `i` and `j`. -/
theorem bidet_single_partial {n m : ℕ} {S : List (List (Fin n))} {T : List (List (Fin m))}
    (hne : bidet F S T ≠ 0) (i : Fin n) (j : Fin m) :
    let d := (bidet F S T).degreeOf (i, j)
    let ST' := erasePairRows i j S T
    (∃ ε : ℤˣ, MvPolynomial.hasseDeriv (Finsupp.single (i, j) d) (bidet F S T) =
        (ε : ℤ) * bidet F ST'.1 ST'.2) ∧
      bidet F ST'.1 ST'.2 ≠ 0 := by
  classical
  intro d ST'
  induction S generalizing T with
  | nil =>
    cases T with
    | nil =>
      refine ⟨⟨1, ?_⟩, ?_⟩
      · simp [bidet_def, d, ST', erasePairRows]
      · simp [bidet_def, ST', erasePairRows]
    | cons _ _ =>
      refine ⟨⟨1, ?_⟩, ?_⟩
      · simp [bidet_def, d, ST', erasePairRows]
      · simp [bidet_def, ST', erasePairRows]
  | cons r S ih =>
    cases T with
    | nil =>
      refine ⟨⟨1, ?_⟩, ?_⟩
      · simp [bidet_def, d, ST', erasePairRows]
      · simp [bidet_def, ST', erasePairRows]
    | cons c T =>
      rw [bidet_cons] at hne
      have hr_ne : rowMinor F r c ≠ 0 := left_ne_zero_of_mul hne
      have hS_ne : bidet F S T ≠ 0 := right_ne_zero_of_mul hne
      rcases (rowMinor_ne_zero_iff (F := F)).1 hr_ne with ⟨hlen, hr_nd, hc_nd⟩
      have hd_add : (bidet F (r :: S) (c :: T)).degreeOf (i, j) =
          (rowMinor F r c).degreeOf (i, j) + (bidet F S T).degreeOf (i, j) := by
        rw [bidet_cons]
        exact degreeOf_mul_of_ne_zero (i, j) hr_ne hS_ne
      obtain ⟨⟨ε₂, hε₂⟩, hST'_ne⟩ := ih hS_ne
      have htop : MvPolynomial.hasseDeriv (Finsupp.single (i, j)
            ((rowMinor F r c).degreeOf (i, j) + (bidet F S T).degreeOf (i, j)))
            (rowMinor F r c * bidet F S T) =
          MvPolynomial.hasseDeriv (Finsupp.single (i, j) ((rowMinor F r c).degreeOf (i, j)))
            (rowMinor F r c) *
          MvPolynomial.hasseDeriv (Finsupp.single (i, j) ((bidet F S T).degreeOf (i, j)))
            (bidet F S T) := by
        rw [hasseDeriv_single_mul]
        rw [Finset.sum_eq_single ((rowMinor F r c).degreeOf (i, j))]
        · simp
        · intro k hk hkne
          rw [Finset.mem_range] at hk
          by_cases hlt : (rowMinor F r c).degreeOf (i, j) < k
          · have h1 : MvPolynomial.hasseDeriv (Finsupp.single (i, j) k) (rowMinor F r c) = 0 :=
              MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt (i := (i, j)) (by simpa using hlt)
            rw [h1, zero_mul]
          · have hlt2 : (bidet F S T).degreeOf (i, j) <
                (rowMinor F r c).degreeOf (i, j) + (bidet F S T).degreeOf (i, j) - k := by omega
            have h2 : MvPolynomial.hasseDeriv
                (Finsupp.single (i, j)
                  ((rowMinor F r c).degreeOf (i, j) + (bidet F S T).degreeOf (i, j) - k))
                (bidet F S T) = 0 :=
              MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt (i := (i, j)) (by simpa using hlt2)
            rw [h2, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_range.2 (by omega)) hnot
      have hST'_cons : bidet F (erasePairRows i j (r :: S) (c :: T)).1
            (erasePairRows i j (r :: S) (c :: T)).2 =
          rowMinor F (if i ∈ r ∧ j ∈ c then r.erase i else r)
            (if i ∈ r ∧ j ∈ c then c.erase j else c) *
          bidet F (erasePairRows i j S T).1 (erasePairRows i j S T).2 := by
        simp only [erasePairRows, List.zip_cons_cons, List.map_cons, bidet_cons]
      by_cases hij : i ∈ r ∧ j ∈ c
      · obtain ⟨hdeg1, ε₁, hε₁⟩ := rowMinor_hasseDeriv_single_mem (F := F) hlen hr_nd hc_nd
          hij.1 hij.2
        have hrm'_ne : rowMinor F (r.erase i) (c.erase j) ≠ 0 := by
          refine rowMinor_ne_zero ?_ (hr_nd.erase i) (hc_nd.erase j)
          rw [List.length_erase_of_mem hij.1, List.length_erase_of_mem hij.2, hlen]
        refine ⟨⟨ε₁ * ε₂, ?_⟩, ?_⟩
        · dsimp only [d, ST']
          rw [hd_add, bidet_cons, htop, hdeg1, hε₁, hε₂, hST'_cons]
          simp only [hij, and_self, ↓reduceIte, Units.val_mul, Int.cast_mul]
          ring
        · dsimp only [ST']
          rw [hST'_cons]
          simp only [hij, and_self, ↓reduceIte]
          exact mul_ne_zero hrm'_ne hST'_ne
      · have hdeg0 : (rowMinor F r c).degreeOf (i, j) = 0 := rowMinor_degreeOf_eq_zero hij
        refine ⟨⟨ε₂, ?_⟩, ?_⟩
        · dsimp only [d, ST']
          rw [hd_add, bidet_cons, htop, hdeg0, Finsupp.single_zero, MvPolynomial.hasseDeriv_zero,
            LinearMap.id_apply, hε₂, hST'_cons]
          simp only [hij, ↓reduceIte]
          ring
        · dsimp only [ST']
          rw [hST'_cons]
          simp only [hij, ↓reduceIte]
          exact mul_ne_zero hr_ne hST'_ne

/-- **Lemma `lem:bideterminant nonzero partials`**: Given a nonzero bideterminant `(S|T)` with first
row `(r₀, c₀)` and equal-length nodup lists `R ⊆ r₀`, `C ⊆ c₀`, there is a multi-index `a`
supported strictly on `{(R[k], C[k])}` with positive exponent at every pair `(R[k], C[k])` such
that `∂^a (S|T) ≠ 0`. In characteristic zero, every exponent can be taken equal to `1`. -/
theorem bidet_nonzero_partials {n m : ℕ} {r₀ : List (Fin n)} {S : List (List (Fin n))}
    {c₀ : List (Fin m)} {T : List (List (Fin m))}
    (hne : bidet F (r₀ :: S) (c₀ :: T) ≠ 0)
    {R : List (Fin n)} {C : List (Fin m)}
    (hR_nd : R.Nodup) (hC_nd : C.Nodup) (hlen : R.length = C.length)
    (hR_sub : ∀ x ∈ R, x ∈ r₀) (hC_sub : ∀ y ∈ C, y ∈ c₀) :
    ∃ a : (Fin n × Fin m) →₀ ℕ,
      MvPolynomial.hasseDeriv a (bidet F (r₀ :: S) (c₀ :: T)) ≠ 0 ∧
      (∀ p ∈ a.support, p.1 ∈ R ∧ p.2 ∈ C) ∧
      (∀ x ∈ R, ∃ y ∈ C, 1 ≤ a (x, y)) ∧
      (∀ y ∈ C, ∃ x ∈ R, 1 ≤ a (x, y)) := by
  classical
  induction R generalizing C r₀ S c₀ T with
  | nil =>
    cases C with
    | nil =>
      exact ⟨0, by simpa using hne, by simp, by simp, by simp⟩
    | cons _ _ => simp at hlen
  | cons x R' ih =>
    cases C with
    | nil => simp at hlen
    | cons y C' =>
      rw [List.nodup_cons] at hR_nd hC_nd
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hx : x ∈ r₀ := hR_sub x (List.mem_cons_self ..)
      have hy : y ∈ c₀ := hC_sub y (List.mem_cons_self ..)
      obtain ⟨⟨ε, hε⟩, hST'_ne⟩ := bidet_single_partial (F := F) hne x y
      set d₁ := (bidet F (r₀ :: S) (c₀ :: T)).degreeOf (x, y)
      have hd₁_pos : 1 ≤ d₁ := by
        rw [bidet_cons] at hne
        have hr_ne := left_ne_zero_of_mul hne
        have hS_ne := right_ne_zero_of_mul hne
        rcases (rowMinor_ne_zero_iff (F := F)).1 hr_ne with ⟨hl, hrnd, hcnd⟩
        have hdeg1 := (rowMinor_hasseDeriv_single_mem (F := F) hl hrnd hcnd hx hy).1
        have hadd : d₁ = (rowMinor F r₀ c₀).degreeOf (x, y) + (bidet F S T).degreeOf (x, y) := by
          dsimp only [d₁]; rw [bidet_cons]; exact degreeOf_mul_of_ne_zero (x, y) hr_ne hS_ne
        omega
      have hST'_eq : erasePairRows x y (r₀ :: S) (c₀ :: T) =
          (r₀.erase x :: (erasePairRows x y S T).1, c₀.erase y :: (erasePairRows x y S T).2) := by
        simp [erasePairRows, hx, hy]
      rw [hST'_eq] at hε hST'_ne
      have hR'_sub : ∀ u ∈ R', u ∈ r₀.erase x := fun u hu =>
        (List.mem_erase_of_ne (fun (h : u = x) => hR_nd.1 (h ▸ hu))).2
          (hR_sub u (List.mem_cons_of_mem _ hu))
      have hC'_sub : ∀ v ∈ C', v ∈ c₀.erase y := fun v hv =>
        (List.mem_erase_of_ne (fun (h : v = y) => hC_nd.1 (h ▸ hv))).2
          (hC_sub v (List.mem_cons_of_mem _ hv))
      obtain ⟨a', ha'_ne, ha'_supp, ha'_R, ha'_C⟩ :=
        ih hST'_ne hR_nd.2 hC_nd.2 hlen hR'_sub hC'_sub
      let a := Finsupp.single (x, y) d₁ + a'
      have ha'_xy : a' (x, y) = 0 := by
        by_contra h0
        have hmem := ha'_supp (x, y) (Finsupp.mem_support_iff.2 h0)
        exact hR_nd.1 hmem.1
      have hcomp := LinearMap.congr_fun
        (MvPolynomial.hasseDeriv_comp (R := F) a' (Finsupp.single (x, y) d₁))
        (bidet F (r₀ :: S) (c₀ :: T))
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
      have hbin : (a'.prod fun j k => (k + (Finsupp.single (x, y) d₁) j).choose k) = 1 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_one fun p hp => ?_
        have hpxy : p ≠ (x, y) := fun h => by
          rw [h, Finsupp.mem_support_iff] at hp; exact hp ha'_xy
        simp [Finsupp.single_eq_of_ne hpxy]
      rw [hbin, one_smul, add_comm a' (Finsupp.single (x, y) d₁)] at hcomp
      refine ⟨a, ?_, ?_, ?_, ?_⟩
      · intro h0
        rw [h0] at hcomp
        rw [hε] at hcomp
        have hε_ne : ((ε : ℤ) : F) ≠ 0 := by
          rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
        rw [← map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin n × Fin m) F),
          ← MvPolynomial.smul_eq_C_mul, map_smul] at hcomp
        exact smul_ne_zero hε_ne ha'_ne hcomp
      · intro p hp
        by_cases hpxy : p = (x, y)
        · subst hpxy; exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
        · have hp' : p ∈ a'.support := by
            rw [Finsupp.mem_support_iff] at hp ⊢
            simpa [a, Finsupp.single_eq_of_ne hpxy] using hp
          exact ⟨List.mem_cons_of_mem _ (ha'_supp p hp').1,
            List.mem_cons_of_mem _ (ha'_supp p hp').2⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu'
        · exact ⟨y, List.mem_cons_self .., by simp [a]; omega⟩
        · rcases ha'_R u hu' with ⟨v, hv, hle⟩
          exact ⟨v, List.mem_cons_of_mem _ hv, by simp only [a, Finsupp.add_apply]; omega⟩
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv'
        · exact ⟨x, List.mem_cons_self .., by simp [a]; omega⟩
        · rcases ha'_C v hv' with ⟨u, hu, hle⟩
          exact ⟨u, List.mem_cons_of_mem _ hu, by simp only [a, Finsupp.add_apply]; omega⟩

/-- Characteristic-zero refinement of Lemma `lem:bideterminant nonzero partials`:
every partial derivative order `d_i` can be taken equal to `1`, so total order equals `|R|`. -/
theorem bidet_nonzero_partials_charZero [CharZero F] {n m : ℕ}
    {r₀ : List (Fin n)} {S : List (List (Fin n))}
    {c₀ : List (Fin m)} {T : List (List (Fin m))}
    (hne : bidet F (r₀ :: S) (c₀ :: T) ≠ 0)
    {R : List (Fin n)} {C : List (Fin m)}
    (hR_nd : R.Nodup) (hC_nd : C.Nodup) (hlen : R.length = C.length)
    (hR_sub : ∀ x ∈ R, x ∈ r₀) (hC_sub : ∀ y ∈ C, y ∈ c₀) :
    ∃ a : (Fin n × Fin m) →₀ ℕ,
      MvPolynomial.hasseDeriv a (bidet F (r₀ :: S) (c₀ :: T)) ≠ 0 ∧
      a.sum (fun _ k => k) = R.length ∧
      (∀ p ∈ a.support, p.1 ∈ R ∧ p.2 ∈ C) ∧
      (∀ x ∈ R, ∃ y ∈ C, 1 ≤ a (x, y)) ∧
      (∀ y ∈ C, ∃ x ∈ R, 1 ≤ a (x, y)) := by
  classical
  have hzip_ex : ∃ a : (Fin n × Fin m) →₀ ℕ,
      MvPolynomial.hasseDeriv a (bidet F (r₀ :: S) (c₀ :: T)) ≠ 0 ∧
      a.support = (R.zip C).toFinset := by
    induction R generalizing C r₀ S c₀ T with
    | nil =>
      cases C with
      | nil => exact ⟨0, by simpa using hne, by simp⟩
      | cons _ _ => simp at hlen
    | cons x R' ih =>
      cases C with
      | nil => simp at hlen
      | cons y C' =>
        rw [List.nodup_cons] at hR_nd hC_nd
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hx : x ∈ r₀ := hR_sub x (List.mem_cons_self ..)
        have hy : y ∈ c₀ := hC_sub y (List.mem_cons_self ..)
        obtain ⟨⟨ε, hε⟩, hST'_ne⟩ := bidet_single_partial (F := F) hne x y
        set d₁ := (bidet F (r₀ :: S) (c₀ :: T)).degreeOf (x, y)
        have hd₁_pos : 1 ≤ d₁ := by
          rw [bidet_cons] at hne
          have hr_ne := left_ne_zero_of_mul hne
          have hS_ne := right_ne_zero_of_mul hne
          rcases (rowMinor_ne_zero_iff (F := F)).1 hr_ne with ⟨hl, hrnd, hcnd⟩
          have hdeg1 := (rowMinor_hasseDeriv_single_mem (F := F) hl hrnd hcnd hx hy).1
          have hadd : d₁ = (rowMinor F r₀ c₀).degreeOf (x, y) + (bidet F S T).degreeOf (x, y) := by
            dsimp only [d₁]; rw [bidet_cons]; exact degreeOf_mul_of_ne_zero (x, y) hr_ne hS_ne
          omega
        have hST'_eq : erasePairRows x y (r₀ :: S) (c₀ :: T) =
            (r₀.erase x :: (erasePairRows x y S T).1, c₀.erase y :: (erasePairRows x y S T).2) := by
          simp [erasePairRows, hx, hy]
        rw [hST'_eq] at hε hST'_ne
        have hR'_sub : ∀ u ∈ R', u ∈ r₀.erase x := fun u hu =>
          (List.mem_erase_of_ne (fun (h : u = x) => hR_nd.1 (h ▸ hu))).2
            (hR_sub u (List.mem_cons_of_mem _ hu))
        have hC'_sub : ∀ v ∈ C', v ∈ c₀.erase y := fun v hv =>
          (List.mem_erase_of_ne (fun (h : v = y) => hC_nd.1 (h ▸ hv))).2
            (hC_sub v (List.mem_cons_of_mem _ hv))
        obtain ⟨a', ha'_ne, ha'_supp⟩ := ih hST'_ne hR_nd.2 hC_nd.2 hlen hR'_sub hC'_sub
        have ha'_xy : a' (x, y) = 0 := by
          by_contra h0
          have hmem : (x, y) ∈ (R'.zip C').toFinset := ha'_supp ▸ (Finsupp.mem_support_iff.2 h0)
          exact hR_nd.1 (List.of_mem_zip (List.mem_toFinset.1 hmem)).1
        let a := Finsupp.single (x, y) d₁ + a'
        have hcomp := LinearMap.congr_fun
          (MvPolynomial.hasseDeriv_comp (R := F) a' (Finsupp.single (x, y) d₁))
          (bidet F (r₀ :: S) (c₀ :: T))
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
        have hbin : (a'.prod fun j k => (k + (Finsupp.single (x, y) d₁) j).choose k) = 1 := by
          rw [Finsupp.prod]
          refine Finset.prod_eq_one fun p hp => ?_
          have hpxy : p ≠ (x, y) := fun h => by
            rw [h, Finsupp.mem_support_iff] at hp; exact hp ha'_xy
          simp [Finsupp.single_eq_of_ne hpxy]
        rw [hbin, one_smul, add_comm a' (Finsupp.single (x, y) d₁)] at hcomp
        refine ⟨a, ?_, ?_⟩
        · intro h0
          rw [h0, hε] at hcomp
          have hε_ne : ((ε : ℤ) : F) ≠ 0 := by
            rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
          rw [← map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin n × Fin m) F),
            ← MvPolynomial.smul_eq_C_mul, map_smul] at hcomp
          exact smul_ne_zero hε_ne ha'_ne hcomp
        · ext p
          simp only [Finsupp.mem_support_iff, a, Finsupp.add_apply, List.zip_cons_cons,
            List.toFinset_cons, Finset.mem_insert, ← ha'_supp]
          by_cases hpxy : p = (x, y)
          · subst hpxy; simp [ha'_xy]; omega
          · simp [Finsupp.single_eq_of_ne hpxy, hpxy]
  obtain ⟨a₁, ha₁_ne, ha₁_supp⟩ := hzip_ex
  let b : (Fin n × Fin m) →₀ ℕ := a₁.support.sum (fun p => Finsupp.single p 1)
  let c : (Fin n × Fin m) →₀ ℕ := a₁ - b
  have hbc : c + b = a₁ := by
    ext p
    simp only [c, b, Finsupp.add_apply, Finsupp.tsub_apply]
    rw [finset_sum_finsupp_apply]
    simp only [Finsupp.single_apply]
    by_cases hp : p ∈ a₁.support
    · have hsum1 : (∑ q ∈ a₁.support, if q = p then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp]
        · intro h; exact absurd hp h
      have hpos : 1 ≤ a₁ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp)
      rw [hsum1]; omega
    · have hsum0 : (∑ q ∈ a₁.support, if q = p then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun q hq => by
          have hqp : q ≠ p := fun h => hp (h ▸ hq)
          simp [hqp]
      rw [hsum0, Finsupp.notMem_support_iff.1 hp]; rfl
  have hb_ne : MvPolynomial.hasseDeriv b (bidet F (r₀ :: S) (c₀ :: T)) ≠ 0 := by
    intro hb0
    have hcomp := LinearMap.congr_fun
      (MvPolynomial.hasseDeriv_comp (R := F) c b) (bidet F (r₀ :: S) (c₀ :: T))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hb0, map_zero, hbc] at hcomp
    have hpos : 0 < c.prod (fun j k => (k + b j).choose k) := by
      rw [Finsupp.prod]
      exact Finset.prod_pos fun p _ => Nat.choose_pos (Nat.le_add_right _ _)
    have hcast : ((c.prod fun j k => (k + b j).choose k : ℕ) : F) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.ne_of_gt hpos)
    rw [nsmul_eq_mul,
      ← map_natCast (MvPolynomial.C : F →+* MvPolynomial (Fin n × Fin m) F),
      ← MvPolynomial.smul_eq_C_mul] at hcomp
    exact smul_ne_zero hcast ha₁_ne hcomp.symm
  have hb_val : ∀ p, b p = if p ∈ (R.zip C).toFinset then 1 else 0 := fun p => by
    dsimp only [b]
    rw [ha₁_supp, finset_sum_finsupp_apply]
    simp only [Finsupp.single_apply]
    by_cases hp : p ∈ (R.zip C).toFinset
    · simp only [hp, ↓reduceIte]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro h; exact absurd hp h
    · simp only [hp, ↓reduceIte]
      exact Finset.sum_eq_zero fun q hq => by
        have hqp : q ≠ p := fun h => hp (h ▸ hq)
        simp [hqp]
  have hzip_nd : (R.zip C).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hlen_zip : (R.zip C).length = R.length := by rw [List.length_zip, hlen, min_self]
    have hi_lt : i.1 < R.length := hlen_zip ▸ i.2
    have hj_lt : j.1 < R.length := hlen_zip ▸ j.2
    have h1 : R[i.1]'hi_lt = R[j.1]'hj_lt := by
      have := congrArg Prod.fst hij
      simpa [List.getElem_zip] using this
    have hinj := List.nodup_iff_injective_getElem.1 hR_nd
      (a₁ := ⟨i.1, hi_lt⟩) (a₂ := ⟨j.1, hj_lt⟩) h1
    exact Fin.ext (by simpa using congrArg Fin.val hinj)
  refine ⟨b, hb_ne, ?_, ?_, ?_, ?_⟩
  · have hb_supp : b.support = (R.zip C).toFinset := by
      ext p; simp [Finsupp.mem_support_iff, hb_val]
    rw [Finsupp.sum, hb_supp]
    calc ∑ x ∈ (R.zip C).toFinset, b x
        = ∑ _x ∈ (R.zip C).toFinset, 1 := Finset.sum_congr rfl fun x hx => by simp [hb_val, hx]
      _ = (R.zip C).toFinset.card := by simp
      _ = (R.zip C).length := List.toFinset_card_of_nodup hzip_nd
      _ = R.length := by simp [List.length_zip, hlen]
  · intro p hp
    have hmem : p ∈ R.zip C := by
      rw [Finsupp.mem_support_iff, hb_val] at hp
      have : p ∈ (R.zip C).toFinset := by by_contra h; simp [h] at hp
      exact List.mem_toFinset.1 this
    exact List.of_mem_zip hmem
  · intro x hx
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.1 hx
    refine ⟨C[k]'(hlen ▸ hk), List.getElem_mem _, ?_⟩
    have hmem : (x, C[k]'(hlen ▸ hk)) ∈ R.zip C := by
      rw [← hkx]
      exact List.mem_iff_getElem.2 ⟨k, by rw [List.length_zip, hlen, min_self]; exact hlen ▸ hk,
        by simp [List.getElem_zip]⟩
    simp [hb_val, List.mem_toFinset.2 hmem]
  · intro y hy
    obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.1 hy
    refine ⟨R[k]'(hlen.symm ▸ hk), List.getElem_mem _, ?_⟩
    have hmem : (R[k]'(hlen.symm ▸ hk), y) ∈ R.zip C := by
      rw [← hky]
      exact List.mem_iff_getElem.2 ⟨k, by rw [List.length_zip, hlen, min_self]; exact hk,
        by simp [List.getElem_zip]⟩
    simp [hb_val, List.mem_toFinset.2 hmem]

end BidetPartials

end Papers.arxiv_2112_00792
