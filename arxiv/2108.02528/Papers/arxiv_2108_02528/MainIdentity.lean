/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "A Determinantal Identity
   for the Permanent of a Rank 2 Matrix", arXiv:2108.02528, https://arxiv.org/abs/2108.02528.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Permanent.CarlitzLevine
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2108_02528.AlternantDet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Sum
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Main Determinantal Identity for the Permanent of a Rank-$2$ Matrix

This module formalizes Section 3 of Adam W. Marcus, *"A Determinantal Identity for the
Permanent of a Rank 2 Matrix"* (`arXiv:2108.02528v2`), under standard Lean axioms: Lemma 4
(``), Corollary 6 (``), Corollary 7 (`` in both
commutative-ring and characteristic-zero field forms), Corollary 8 (``), and
Theorem 9 (``, proved via the paper's $4n$-variable row/column
multi-homogeneous monomial specialization argument).

## Main declarations

* `Papers.arxiv_2108_02528.permanent_one_add_mul`
* `Papers.arxiv_2108_02528.det_one_add_mul_pow_pred`
* `Papers.arxiv_2108_02528.det_one_add_mul_pow_commRing`,
  `Papers.arxiv_2108_02528.det_one_add_mul_pow`
* `Papers.arxiv_2108_02528.factorial_sq_mul_det_pow_eq_one_add_mul`
* `Papers.arxiv_2108_02528.factorial_sq_mul_det_hadamardPowNat_vecMulVec_add`,
  `Papers.arxiv_2108_02528.factorial_sq_mul_det_hadamardPowNat_of_rank_le_two`,
  `Papers.arxiv_2108_02528.factorial_sq_mul_det_hadamardPowNat_one_of_rank_le_two`,
  `Papers.arxiv_2108_02528.factorial_sq_mul_det_hadamardPowNat_of_rank_eq_two`

## Source correspondence

* `main.tex` (`arXiv:2108.02528v2`), Section 3
  (`main.tex:314–600`).
-/

public section

namespace Papers.arxiv_2108_02528

open Equiv Equiv.Perm Finset MvPolynomial
open scoped Matrix

/-! ### 1. Permanent of $1 + u_i v_j$ -/

section LemmaPerm

private theorem card_perm_map_eq {n k : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = k) (hT : T.card = k) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ S.map σ.toEmbedding = T).card =
      k.factorial * (n - k).factorial := by
  have hc1 : Fintype.card {a : Fin n // a ∈ S} = Fintype.card {b : Fin n // b ∈ T} := by
    simp [Fintype.card_coe, hS, hT]
  have hc2 : Fintype.card {a : Fin n // a ∉ S} = Fintype.card {b : Fin n // b ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc1]
  let e₁ := Fintype.equivOfCardEq hc1
  let e₂ := Fintype.equivOfCardEq hc2
  have hmem : ∀ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = T → ∀ a, σ a ∈ T ↔ a ∈ S :=
    fun σ hσ a ↦ by rw [← hσ]; simp
  let E : Equiv.Perm {a : Fin n // a ∈ S} × Equiv.Perm {a : Fin n // a ∉ S} ≃
      {σ : Equiv.Perm (Fin n) // S.map σ.toEmbedding = T} :=
    { toFun := fun pq ↦
        let σ := (Equiv.sumCompl (· ∈ S)).symm.trans
          ((Equiv.sumCongr (pq.1.trans e₁) (pq.2.trans e₂)).trans (Equiv.sumCompl (· ∈ T)))
        ⟨σ, by
          ext b; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
          refine ⟨fun ⟨a, ha, h⟩ ↦ ?_, fun hb ↦ ?_⟩
          · subst h; dsimp [σ]
            rw [Equiv.sumCompl_symm_apply_of_pos ha, Equiv.sumCongr_apply, Sum.map_inl,
              Equiv.sumCompl_apply_inl]
            exact (e₁ (pq.1 ⟨a, ha⟩)).2
          · let x := pq.1.symm (e₁.symm ⟨b, hb⟩)
            refine ⟨x.1, x.2, ?_⟩; dsimp [σ]
            rw [Equiv.sumCompl_symm_apply_of_pos x.2, Equiv.sumCongr_apply, Sum.map_inl,
              Equiv.sumCompl_apply_inl]
            simp [x]⟩
      invFun := fun ⟨σ, hσ⟩ ↦
        let σ₁ : {a : Fin n // a ∈ S} ≃ {b : Fin n // b ∈ T} :=
          { toFun := fun x ↦ ⟨σ x.1, (hmem σ hσ x.1).mpr x.2⟩
            invFun := fun y ↦ ⟨σ.symm y.1, (hmem σ hσ (σ.symm y.1)).mp (by simp [y.2])⟩
            left_inv := fun x ↦ by ext; simp
            right_inv := fun y ↦ by ext; simp }
        let σ₂ : {a : Fin n // a ∉ S} ≃ {b : Fin n // b ∉ T} :=
          { toFun := fun x ↦ ⟨σ x.1, mt (hmem σ hσ x.1).mp x.2⟩
            invFun := fun y ↦ ⟨σ.symm y.1, mt (hmem σ hσ (σ.symm y.1)).mpr (by simp [y.2])⟩
            left_inv := fun x ↦ by ext; simp
            right_inv := fun y ↦ by ext; simp }
        (σ₁.trans e₁.symm, σ₂.trans e₂.symm)
      left_inv := fun ⟨p, q⟩ ↦ by ext ⟨a, ha⟩ : 2 <;> simp
      right_inv := fun ⟨σ, hσ⟩ ↦ by
        ext a; by_cases ha : a ∈ S
        · simp [Equiv.sumCompl_symm_apply_of_pos ha]
        · simp [Equiv.sumCompl_symm_apply_of_neg ha] }
  rw [← Fintype.card_subtype, ← Fintype.card_congr E, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]

/-- Elementary symmetric polynomial expansion of the permanent of $A(i, j) = 1 + u_i v_j$:
$\mathrm{per}\, A = \sum_{k=0}^n k!\,(n - k)!\, e_k(\vec{u})\, e_k(\vec{v})$. -/
theorem permanent_one_add_mul {n : ℕ} {R : Type*} [CommSemiring R] (u v : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ 1 + u i * v j).permanent =
      ∑ k ∈ Finset.range (n + 1), (k.factorial * (n - k).factorial : R) *
        MvPolynomial.eval u (MvPolynomial.esymm (Fin n) R k) *
        MvPolynomial.eval v (MvPolynomial.esymm (Fin n) R k) := by
  rw [← Matrix.permanent_transpose]
  change (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (1 + u i * v (σ i))) = _
  have hexp : ∀ σ : Equiv.Perm (Fin n), (∏ i : Fin n, (1 + u i * v (σ i))) =
      ∑ S : Finset (Fin n), (∏ i ∈ S, u i) * (∏ j ∈ S.map σ.toEmbedding, v j) := fun σ ↦ by
    rw [Finset.prod_one_add, show (Finset.univ : Finset (Fin n)).powerset = Finset.univ by
      ext; simp]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_map]; rfl
  simp_rw [hexp]; rw [Finset.sum_comm]
  have huniv : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.range (n + 1)).biUnion fun k ↦ Finset.powersetCard k Finset.univ := by
    ext S; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard_univ, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ), rfl⟩
  have hdisj₁ : Set.PairwiseDisjoint (↑(Finset.range (n + 1)))
      (fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin n))) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_powersetCard_univ.mp h₁).symm.trans (Finset.mem_powersetCard_univ.mp h₂))
  rw [huniv, Finset.sum_biUnion hdisj₁]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_esymm_eq_sum_powersetCard u k, eval_esymm_eq_sum_powersetCard v k,
    Finset.mul_sum (Finset.powersetCard k Finset.univ) (fun S ↦ ∏ i ∈ S, u i), Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hScard : S.card = k := Finset.mem_powersetCard_univ.mp hS
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
      (Finset.powersetCard k Finset.univ).biUnion
        (fun T ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ S.map σ.toEmbedding = T) := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powersetCard_univ,
      Finset.mem_filter, true_and, true_iff]
    exact ⟨S.map σ.toEmbedding, by simp [hScard], rfl⟩
  have hdisj₂ : Set.PairwiseDisjoint (↑(Finset.powersetCard k (Finset.univ : Finset (Fin n))))
      (fun T ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ S.map σ.toEmbedding = T) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hperm, Finset.sum_biUnion hdisj₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hconst :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ S.map σ.toEmbedding = T),
          (∏ i ∈ S, u i) * (∏ j ∈ S.map σ.toEmbedding, v j)) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ S.map σ.toEmbedding = T),
          (∏ i ∈ S, u i) * (∏ j ∈ T, v j) :=
    Finset.sum_congr rfl fun _ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul,
    card_perm_map_eq hScard (Finset.mem_powersetCard_univ.mp hT)]
  push_cast; ring

end LemmaPerm

/-! ### 2. Determinant of $(1 + u_i v_j)^{n-1}$ (`cor:fn-1`) -/

section CorPred

/-- Determinant evaluation for $B(i, j) = (1 + u_i v_j)^{n-1}$ ($n \ge 1$):
$\det B = \Delta(\vec{u})\,\Delta(\vec{v}) \prod_{j=0}^{n-1} \binom{n-1}{j}$. -/
theorem det_one_add_mul_pow_pred {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    (u v : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ (1 + u i * v j) ^ (n - 1)).det =
      vandermondeProd u * vandermondeProd v * ∏ j : Fin n, (((n - 1).choose j.1 : ℕ) : R) := by
  let Y : Matrix (Fin n) (Fin n) R :=
    Matrix.diagonal fun i : Fin n ↦ (((n - 1).choose i.1 : ℕ) : R)
  have hfac : (Matrix.of fun i j : Fin n ↦ (1 + u i * v j) ^ (n - 1)) =
      (QMatrix u n)ᵀ * Y * QMatrix v n := by
    ext i j; dsimp only [Y]
    rw [Matrix.of_apply, add_comm (1 : R) (u i * v j), add_pow,
      show n - 1 + 1 = n by omega, ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, QMatrix_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : ¬ n ≤ (r : ℕ) := by omega
    simp only [hr, ite_false, one_pow, mul_one, mul_pow]; ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    det_QMatrix u le_rfl, det_QMatrix v le_rfl, Nat.sub_self, eval_esymm_zero, eval_esymm_zero]
  ring

end CorPred

/-! ### 3. Determinant of $(1 + u_i v_j)^n$ (`cor:fn`) -/

section CorPowN

private theorem cauchyBinetMinor_diagonal_eq_zero_of_ne {m k : ℕ} {R : Type*} [CommRing R]
    (d : Fin m → R) {K L : Finset (Fin m)} (hK : K.card = k) (hL : L.card = k) (hne : K ≠ L) :
    cauchyBinetMinor (Matrix.diagonal d) K L hK hL = 0 := by
  rw [cauchyBinetMinor_def]
  have hnot_sub : ¬ K ⊆ L := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hK, hL]))
  obtain ⟨x, hxK, hxL⟩ := Finset.not_subset.mp hnot_sub
  have hx_range : x ∈ Set.range (K.orderEmbOfFin hK) := by
    rw [Finset.range_orderEmbOfFin]; exact hxK
  obtain ⟨a, rfl⟩ := hx_range
  exact Matrix.det_eq_zero_of_row_eq_zero a fun b ↦
    Matrix.diagonal_apply_ne d fun heq ↦ hxL (heq ▸ Finset.orderEmbOfFin_mem L hL b)

private theorem cauchyBinetMinor_diagonal_self {m k : ℕ} {R : Type*} [CommRing R]
    (d : Fin m → R) (K : Finset (Fin m)) (hK : K.card = k) :
    cauchyBinetMinor (Matrix.diagonal d) K K hK hK = ∏ j ∈ K, d j := by
  rw [cauchyBinetMinor_def]
  have hsub : (Matrix.diagonal d).submatrix (K.orderEmbOfFin hK) (K.orderEmbOfFin hK) =
      Matrix.diagonal (fun a : Fin k ↦ d (K.orderEmbOfFin hK a)) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.diagonal_apply_ne _ hab,
        Matrix.diagonal_apply_ne _ fun h ↦ hab ((K.orderEmbOfFin hK).injective h)]
  have hmap : (Finset.univ : Finset (Fin k)).map (K.orderEmbOfFin hK).toEmbedding = K := by
    ext x; simp
  rw [hsub, Matrix.det_diagonal]
  exact (Finset.prod_map Finset.univ (K.orderEmbOfFin hK).toEmbedding d).symm.trans (by rw [hmap])

/-- Cleared-denominator commutative-ring form of the determinant identity for
$C(i, j) = (1 + u_i v_j)^n$. -/
theorem det_one_add_mul_pow_commRing {n : ℕ} {R : Type*} [CommRing R] (u v : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ (1 + u i * v j) ^ n).det =
      vandermondeProd u * vandermondeProd v * ∑ k : Fin (n + 1),
        (∏ j ∈ Finset.univ.erase k, (n.choose j.1 : R)) *
          MvPolynomial.eval u (MvPolynomial.esymm (Fin n) R k.1) *
          MvPolynomial.eval v (MvPolynomial.esymm (Fin n) R k.1) := by
  let Z : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.diagonal fun j : Fin (n + 1) ↦ (n.choose j.1 : R)
  have hfac : (Matrix.of fun i j : Fin n ↦ (1 + u i * v j) ^ n) =
      QHatMatrix u * (Z * (QHatMatrix v)ᵀ) := by
    rw [← Matrix.mul_assoc]; ext i j; dsimp only [Z]
    rw [Matrix.of_apply, add_comm (1 : R) (u i * v j), add_pow, ← Fin.sum_univ_eq_sum_range,
      Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, QHatMatrix_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [one_pow, mul_one, mul_pow]; ring
  rw [← cauchyBinetMinor_univ (Matrix.of fun i j : Fin n ↦ (1 + u i * v j) ^ n), hfac,
    cauchyBinetMinor_mul]
  have hcard_erase : ∀ q : Fin (n + 1), (Finset.univ.erase q).card = n := fun q ↦ by simp
  have hc_compl : ∀ {K : Finset (Fin (n + 1))}, K.card = n → Kᶜ.card = 1 := fun hK ↦ by
    rw [Finset.card_compl, Fintype.card_fin, hK]; omega
  let eErase : Fin (n + 1) ≃ {K : Finset (Fin (n + 1)) // K.card = n} :=
    { toFun := fun q ↦ ⟨Finset.univ.erase q, hcard_erase q⟩
      invFun := fun K ↦ (K.1ᶜ.orderEmbOfFin (hc_compl K.2)) 0
      left_inv := fun q ↦ by
        have hc_eq : (Finset.univ.erase q)ᶜ = {q} := by ext x; simp
        exact Finset.mem_singleton.mp
          (hc_eq ▸ Finset.orderEmbOfFin_mem (Finset.univ.erase q)ᶜ (hc_compl (hcard_erase q)) 0)
      right_inv := fun ⟨K, hK⟩ ↦ by
        apply Subtype.ext
        let q := (Kᶜ.orderEmbOfFin (hc_compl hK)) 0
        have hq : q ∈ Kᶜ := Finset.orderEmbOfFin_mem Kᶜ (hc_compl hK) 0
        have hKcompl : Kᶜ = {q} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hq)
            (by simp [hc_compl hK])).symm
        calc
          Finset.univ.erase q = ({q} : Finset (Fin (n + 1)))ᶜ := by ext x; simp
          _ = Kᶜᶜ := by rw [← hKcompl]
          _ = K := compl_compl K }
  have hminor_QHat : ∀ (x : Fin n → R) (q : Fin (n + 1)),
      cauchyBinetMinor (QHatMatrix x) Finset.univ (Finset.univ.erase q)
          (Finset.card_fin n) (hcard_erase q) =
        MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R (n - q.1)) * vandermondeProd x := by
    intro x q
    have hid : ⇑((Finset.univ : Finset (Fin n)).orderEmbOfFin (Finset.card_fin n)) = id :=
      (Finset.orderEmbOfFin_unique (Finset.card_fin n)
        (fun a ↦ Finset.mem_univ a) strictMono_id).symm
    have hsucc : ⇑((Finset.univ.erase q).orderEmbOfFin (hcard_erase q)) = q.succAbove :=
      (Finset.orderEmbOfFin_unique (hcard_erase q)
        (fun a ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne q a, Finset.mem_univ _⟩)
        (Fin.strictMono_succAbove q)).symm
    rw [cauchyBinetMinor_def, hid, hsucc, QHatMatrix_submatrix_succAbove_eq_QMatrix_transpose,
      Matrix.det_transpose, det_QMatrix x (Nat.le_of_lt_succ q.isLt)]
  rw [← Equiv.sum_comp eErase]
  have hstep : ∀ q : Fin (n + 1),
      cauchyBinetMinor (QHatMatrix u) Finset.univ (eErase q).1 (Finset.card_fin n) (eErase q).2 *
          cauchyBinetMinor (Z * (QHatMatrix v)ᵀ) (eErase q).1 Finset.univ
            (eErase q).2 (Finset.card_fin n) =
        vandermondeProd u * vandermondeProd v *
          ((∏ j ∈ Finset.univ.erase q, (n.choose j.1 : R)) *
            MvPolynomial.eval u (MvPolynomial.esymm (Fin n) R (n - q.1)) *
            MvPolynomial.eval v (MvPolynomial.esymm (Fin n) R (n - q.1))) := by
    intro q
    rw [cauchyBinetMinor_mul, Finset.sum_eq_single (eErase q)
      (fun L _ hLq ↦ by
        rw [cauchyBinetMinor_diagonal_eq_zero_of_ne _ (eErase q).2 L.2
          (fun h ↦ hLq (Subtype.ext h.symm)), zero_mul])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ _))), cauchyBinetMinor_transpose]
    simp only [eErase, Z, Equiv.coe_fn_mk]
    rw [hminor_QHat u q, hminor_QHat v q, cauchyBinetMinor_diagonal_self]; ring
  simp_rw [hstep]
  rw [← Finset.mul_sum, ← Equiv.sum_comp Fin.revPerm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrev_sub : n - (Fin.revPerm k : ℕ) = k.1 := by
    simp [Fin.val_rev, Nat.sub_sub_self (Nat.le_of_lt_succ k.isLt)]
  have hmap : (Finset.univ.erase k).map Fin.revPerm.toEmbedding =
      Finset.univ.erase (Fin.revPerm k) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Equiv.toEmbedding_apply]
    exact ⟨by rintro ⟨a, ha, rfl⟩; exact Fin.revPerm.injective.ne ha,
      fun hj ↦ ⟨Fin.revPerm j, fun h ↦ hj (by simpa using congrArg Fin.revPerm h), by simp⟩⟩
  have herase_prod : (∏ j ∈ Finset.univ.erase (Fin.revPerm k), (n.choose j.1 : R)) =
      ∏ j ∈ Finset.univ.erase k, (n.choose j.1 : R) := by
    rw [← hmap, Finset.prod_map]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp [Fin.val_rev, Nat.choose_symm (Nat.le_of_lt_succ j.isLt)]
  rw [hrev_sub, herase_prod]

/-- Characteristic-zero field form of the determinant identity for $C(i, j) = (1 + u_i v_j)^n$:
$\det[(1 + u_i v_j)^n] = \Delta(\vec{u})\,\Delta(\vec{v}) (\prod_{j=0}^n \binom{n}{j})
\sum_{k=0}^n \frac{e_k(\vec{u}) e_k(\vec{v})}{\binom{n}{k}}$. -/
theorem det_one_add_mul_pow {n : ℕ} {F : Type*} [Field F] [CharZero F] (u v : Fin n → F) :
    (Matrix.of fun i j : Fin n ↦ (1 + u i * v j) ^ n).det =
      vandermondeProd u * vandermondeProd v * (∏ j : Fin (n + 1), (n.choose j.1 : F)) *
        ∑ k ∈ Finset.range (n + 1),
          (MvPolynomial.eval u (MvPolynomial.esymm (Fin n) F k) *
            MvPolynomial.eval v (MvPolynomial.esymm (Fin n) F k)) / (n.choose k : F) := by
  have hrange := (Fin.sum_univ_eq_sum_range (fun k ↦
    (MvPolynomial.eval u (MvPolynomial.esymm (Fin n) F k) *
      MvPolynomial.eval v (MvPolynomial.esymm (Fin n) F k)) / (n.choose k : F)) (n + 1)).symm
  rw [det_one_add_mul_pow_commRing u v, hrange,
    mul_assoc (vandermondeProd u * vandermondeProd v)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : (∏ j : Fin (n + 1), (n.choose j.1 : F)) =
      (n.choose k.1 : F) * ∏ j ∈ Finset.univ.erase k, (n.choose j.1 : F) :=
    (Finset.mul_prod_erase Finset.univ (fun j : Fin (n + 1) ↦ (n.choose j.1 : F))
      (Finset.mem_univ k)).symm
  have hne : (n.choose k.1 : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (Nat.le_of_lt_succ k.isLt))
  rw [hprod]; field_simp [hne]

end CorPowN

/-! ### 4. Special-Case Determinantal Identity for $1 + u_i v_j$ -/

section CorMain

private theorem prod_fin_succ_val (m : ℕ) : (∏ i : Fin m, (i.1 + 1)) = m.factorial := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, Nat.mul_comm]

private theorem factorial_mul_prod_choose_eq {n : ℕ} (hn : 1 ≤ n) :
    n.factorial * ∏ j : Fin (n + 1), n.choose j.1 =
      n ^ n * ∏ j : Fin n, (n - 1).choose j.1 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.choose_zero_right, one_mul, Fin.val_succ, Nat.add_sub_cancel,
      ← prod_fin_succ_val (m + 1), ← Finset.prod_mul_distrib]
    have hstep : ∀ i : Fin (m + 1),
        (i.1 + 1) * (m + 1).choose (i.1 + 1) = (m + 1) * m.choose i.1 :=
      fun i ↦ by rw [mul_comm, ← Nat.add_one_mul_choose_eq m i.1]
    simp_rw [hstep]; rw [Finset.prod_mul_distrib]; simp

/-- Determinantal-permanent identity in the special case $A(i, j) = 1 + u_i v_j$ ($n \ge 1$):
$(n!)^2 \det[(1 + u_i v_j)^n] = n^n \det[(1 + u_i v_j)^{n-1}] \cdot \mathrm{per}[1 + u_i v_j]$. -/
theorem factorial_sq_mul_det_pow_eq_one_add_mul {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    (u v : Fin n → R) :
    ((n.factorial : R) ^ 2) * (Matrix.of fun i j : Fin n ↦ (1 + u i * v j) ^ n).det =
      ((n ^ n : ℕ) : R) * (Matrix.of fun i j : Fin n ↦ (1 + u i * v j) ^ (n - 1)).det *
        (Matrix.of fun i j : Fin n ↦ 1 + u i * v j).permanent := by
  have hperm_fin : (Matrix.of fun i j : Fin n ↦ 1 + u i * v j).permanent =
      ∑ k : Fin (n + 1), (k.1.factorial * (n - k.1).factorial : R) *
        MvPolynomial.eval u (MvPolynomial.esymm (Fin n) R k.1) *
        MvPolynomial.eval v (MvPolynomial.esymm (Fin n) R k.1) := by
    rw [permanent_one_add_mul u v]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ (k.factorial * (n - k).factorial : R) *
      MvPolynomial.eval u (MvPolynomial.esymm (Fin n) R k) *
      MvPolynomial.eval v (MvPolynomial.esymm (Fin n) R k)) (n + 1)).symm
  rw [det_one_add_mul_pow_commRing u v, det_one_add_mul_pow_pred hn u v, hperm_fin]
  let P₁ : R := ∏ j : Fin n, (((n - 1).choose j.1 : ℕ) : R)
  have hsum : ((n.factorial : R) ^ 2) *
      (∑ k : Fin (n + 1), (∏ j ∈ Finset.univ.erase k, (n.choose j.1 : R)) *
        MvPolynomial.eval u (MvPolynomial.esymm (Fin n) R k.1) *
        MvPolynomial.eval v (MvPolynomial.esymm (Fin n) R k.1)) =
      ((n ^ n : ℕ) : R) * P₁ *
        ∑ k : Fin (n + 1), (k.1.factorial * (n - k.1).factorial : R) *
          MvPolynomial.eval u (MvPolynomial.esymm (Fin n) R k.1) *
          MvPolynomial.eval v (MvPolynomial.esymm (Fin n) R k.1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.1 ≤ n := Nat.le_of_lt_succ k.isLt
    have h1 : n.factorial * ∏ j ∈ Finset.univ.erase k, n.choose j.1 =
        (k.1.factorial * (n - k.1).factorial) * ∏ j : Fin (n + 1), n.choose j.1 := by
      rw [← Nat.choose_mul_factorial_mul_factorial hk,
        ← Finset.mul_prod_erase Finset.univ (fun j : Fin (n + 1) ↦ n.choose j.1)
          (Finset.mem_univ k)]
      ring
    have hnat : n.factorial ^ 2 * ∏ j ∈ Finset.univ.erase k, n.choose j.1 =
        n ^ n * (∏ j : Fin n, (n - 1).choose j.1) * (k.1.factorial * (n - k.1).factorial) := by
      calc n.factorial ^ 2 * ∏ j ∈ Finset.univ.erase k, n.choose j.1
          = n.factorial * (n.factorial * ∏ j ∈ Finset.univ.erase k, n.choose j.1) := by ring
        _ = (k.1.factorial * (n - k.1).factorial) *
              (n.factorial * ∏ j : Fin (n + 1), n.choose j.1) := by rw [h1]; ring
        _ = _ := by rw [factorial_mul_prod_choose_eq hn]; ring
    have hcast : ((n.factorial : R) ^ 2) * (∏ j ∈ Finset.univ.erase k, (n.choose j.1 : R)) =
        ((n ^ n : ℕ) : R) * P₁ * ((k.1.factorial : R) * ((n - k.1).factorial : R)) := by
      simpa [P₁, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using
        congrArg (Nat.cast (R := R)) hnat
    linear_combination MvPolynomial.eval u (MvPolynomial.esymm (Fin n) R k.1) *
      MvPolynomial.eval v (MvPolynomial.esymm (Fin n) R k.1) * hcast
  linear_combination vandermondeProd u * vandermondeProd v * hsum

end CorMain

/-! ### 5. Main Theorem for Rank-$2$ Matrices via $4n$-Variable Multi-Homogeneity -/

section MainTheorem

/-- Universal $n \times n$ matrix $Y(i, j) = U_i V_j + W_i X_j$ over $\mathbb{Z}$. -/
private noncomputable def univRankTwoMat (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin 4 × Fin n) ℤ) :=
  Matrix.of fun i j : Fin n ↦
    MvPolynomial.X (0, i) * MvPolynomial.X (1, j) +
      MvPolynomial.X (2, i) * MvPolynomial.X (3, j)

/-- Specialization homomorphism setting $W_k = 1$ and $X_k = 1$ while keeping $U_k$ and $V_k$. -/
private noncomputable def specOne (n : ℕ) :
    MvPolynomial (Fin 4 × Fin n) ℤ →+* MvPolynomial (Fin 2 × Fin n) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun p : Fin 4 × Fin n ↦
    match p.1 with | 0 => MvPolynomial.X (0, p.2) | 1 => MvPolynomial.X (1, p.2) | 2 => 1 | 3 => 1

/-- Row- and column-multi-degree weight in `(Fin n → ℕ) × (Fin n → ℕ)`. -/
private def rcWeight (n : ℕ) (p : Fin 4 × Fin n) : (Fin n → ℕ) × (Fin n → ℕ) :=
  match p.1 with
  | 0 | 2 => (fun k ↦ if k = p.2 then 1 else 0, 0)
  | 1 | 3 => (0, fun k ↦ if k = p.2 then 1 else 0)

private theorem weight_rcWeight_apply {n : ℕ} (m : (Fin 4 × Fin n) →₀ ℕ) :
    Finsupp.weight (rcWeight n) m =
      (fun k ↦ m (0, k) + m (2, k), fun k ↦ m (1, k) + m (3, k)) := by
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype m (fun i c ↦ c • rcWeight n i) (fun i ↦ zero_smul ℕ (rcWeight n i)),
    Fintype.sum_prod_type, Fin.sum_univ_four]
  ext k <;> simp [rcWeight, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

private theorem isWeightedHomogeneous_entry {n : ℕ} (i j : Fin n) :
    MvPolynomial.IsWeightedHomogeneous (rcWeight n) (univRankTwoMat n i j)
      (fun k ↦ if k = i then 1 else 0, fun k ↦ if k = j then 1 else 0) := by
  have h01 := (MvPolynomial.isWeightedHomogeneous_X ℤ (rcWeight n) (0, i)).mul
    (MvPolynomial.isWeightedHomogeneous_X ℤ (rcWeight n) (1, j))
  have h23 := (MvPolynomial.isWeightedHomogeneous_X ℤ (rcWeight n) (2, i)).mul
    (MvPolynomial.isWeightedHomogeneous_X ℤ (rcWeight n) (3, j))
  simp only [rcWeight, Prod.mk_add_mk, add_zero, zero_add] at h01 h23
  exact h01.add h23

private theorem isWeightedHomogeneous_perm_prod {n : ℕ} (p : ℕ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.IsWeightedHomogeneous (rcWeight n)
      (∏ i : Fin n, hadamardPowNat (univRankTwoMat n) p (σ i) i)
      (fun _ ↦ p, fun _ ↦ p) := by
  have hprod := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
    (fun i ↦ (univRankTwoMat n (σ i) i) ^ p)
    (fun i ↦ p • ((fun k ↦ if k = σ i then 1 else 0, fun k ↦ if k = i then 1 else 0) :
      (Fin n → ℕ) × (Fin n → ℕ)))
    (fun i _ ↦ (isWeightedHomogeneous_entry (σ i) i).pow p)
  have hsum : (∑ i : Fin n, p •
      ((fun k ↦ if k = σ i then 1 else 0, fun k ↦ if k = i then 1 else 0) :
        (Fin n → ℕ) × (Fin n → ℕ))) = (fun _ ↦ p, fun _ ↦ p) := by
    ext k
    · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (σ.symm k)
        (fun i _ hi ↦ by have hne : k ≠ σ i := fun h ↦ hi (by simp [h]); simp [hne])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
      simp
    · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi.symm])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
      simp
  rw [hsum] at hprod
  simpa [hadamardPowNat_apply] using hprod

private theorem isWeightedHomogeneous_det_hadamardPowNat {n : ℕ} (p : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (rcWeight n)
      (hadamardPowNat (univRankTwoMat n) p).det (fun _ ↦ p, fun _ ↦ p) := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ _ fun σ _ ↦ ?_
  have hsmul : Equiv.Perm.sign σ • ∏ i : Fin n, hadamardPowNat (univRankTwoMat n) p (σ i) i =
      MvPolynomial.C (Equiv.Perm.sign σ : ℤ) *
        ∏ i : Fin n, hadamardPowNat (univRankTwoMat n) p (σ i) i := by
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hsmul]
  exact (isWeightedHomogeneous_perm_prod p σ).C_mul _

private theorem isWeightedHomogeneous_permanent {n : ℕ} :
    MvPolynomial.IsWeightedHomogeneous (rcWeight n)
      (univRankTwoMat n).permanent (fun _ ↦ 1, fun _ ↦ 1) := by
  change MvPolynomial.IsWeightedHomogeneous (rcWeight n)
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, univRankTwoMat n (σ i) i) _
  exact MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ _ fun σ _ ↦ by
    simpa [hadamardPowNat_apply] using isWeightedHomogeneous_perm_prod (n := n) 1 σ

private noncomputable def uvProj {n : ℕ} (m : (Fin 4 × Fin n) →₀ ℕ) : (Fin 2 × Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun q : Fin 2 × Fin n ↦ m (if q.1 = 0 then 0 else 1, q.2)

private theorem specOne_monomial {n : ℕ} (m : (Fin 4 × Fin n) →₀ ℕ) (a : ℤ) :
    specOne n (MvPolynomial.monomial m a) = MvPolynomial.monomial (uvProj m) a := by
  classical
  dsimp only [specOne]
  rw [MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fintype.prod_prod_type, Fin.prod_univ_four]
  have hmon : MvPolynomial.monomial (uvProj m) a =
      MvPolynomial.C a *
        ((∏ x : Fin n, (MvPolynomial.X (0, x) : MvPolynomial (Fin 2 × Fin n) ℤ) ^ m (0, x)) *
          ∏ x : Fin n, (MvPolynomial.X (1, x) : MvPolynomial (Fin 2 × Fin n) ℤ) ^ m (1, x)) := by
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_of_support_subset (uvProj m) (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fintype.prod_prod_type, Fin.prod_univ_two]
    simp [uvProj]
  rw [hmon]
  simp

private theorem eq_zero_of_isWeightedHomogeneous_of_specOne_eq_zero {n : ℕ}
    {rc : (Fin n → ℕ) × (Fin n → ℕ)} {D : MvPolynomial (Fin 4 × Fin n) ℤ}
    (hD : MvPolynomial.IsWeightedHomogeneous (rcWeight n) D rc)
    (hspec : specOne n D = 0) : D = 0 := by
  by_contra hne0
  obtain ⟨m₀, hm₀⟩ :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hne0)
  have hw_eq : ∀ m ∈ D.support, Finsupp.weight (rcWeight n) m = rc := fun m hm ↦ by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hm) (hD.coeff_eq_zero m hne)
  have hinj : ∀ m₁ ∈ D.support, ∀ m₂ ∈ D.support, uvProj m₁ = uvProj m₂ → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ huv
    have hw12 : Finsupp.weight (rcWeight n) m₁ = Finsupp.weight (rcWeight n) m₂ :=
      (hw_eq m₁ hm₁).trans (hw_eq m₂ hm₂).symm
    rw [weight_rcWeight_apply, weight_rcWeight_apply, Prod.mk.injEq] at hw12
    ext ⟨a, k⟩
    have h0 : m₁ (0, k) = m₂ (0, k) := by
      simpa [uvProj] using congrFun (congrArg DFunLike.coe huv) (0, k)
    have h1 : m₁ (1, k) = m₂ (1, k) := by
      simpa [uvProj] using congrFun (congrArg DFunLike.coe huv) (1, k)
    have hrk : m₁ (0, k) + m₁ (2, k) = m₂ (0, k) + m₂ (2, k) := congrFun hw12.1 k
    have hck : m₁ (1, k) + m₁ (3, k) = m₂ (1, k) + m₂ (3, k) := congrFun hw12.2 k
    fin_cases a
    · exact h0
    · exact h1
    · change m₁ (2, k) = m₂ (2, k); omega
    · change m₁ (3, k) = m₂ (3, k); omega
  have hsum : specOne n D = ∑ m ∈ D.support, MvPolynomial.monomial (uvProj m) (D.coeff m) := by
    conv_lhs => rw [MvPolynomial.as_sum D]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ specOne_monomial m (D.coeff m)
  have hcoeff0 : (specOne n D).coeff (uvProj m₀) = 0 := by
    rw [hspec]
    exact map_zero (MvPolynomial.lcoeff ℤ (uvProj m₀))
  rw [hsum, MvPolynomial.coeff_sum, Finset.sum_eq_single m₀] at hcoeff0
  · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff0
    exact (MvPolynomial.mem_support_iff.mp hm₀) hcoeff0
  · intro m hm hne_m
    have hne_proj : uvProj m ≠ uvProj m₀ := fun h ↦ hne_m (hinj m hm m₀ hm₀ h)
    simp [MvPolynomial.coeff_monomial, hne_proj]
  · exact fun hnot ↦ False.elim (hnot hm₀)

private theorem map_permanent {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    φ M.permanent = (M.map φ).permanent := by
  change φ (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) i) =
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (M.map φ) (σ i) i
  simp [map_sum, map_prod]

private theorem univRankTwoMat_identity {n : ℕ} (hn : 1 ≤ n) :
    ((n.factorial : MvPolynomial (Fin 4 × Fin n) ℤ) ^ 2) *
        (hadamardPowNat (univRankTwoMat n) n).det =
      ((n ^ n : ℕ) : MvPolynomial (Fin 4 × Fin n) ℤ) *
        (hadamardPowNat (univRankTwoMat n) (n - 1)).det * (univRankTwoMat n).permanent := by
  let lhs : MvPolynomial (Fin 4 × Fin n) ℤ :=
    ((n.factorial : MvPolynomial (Fin 4 × Fin n) ℤ) ^ 2) *
      (hadamardPowNat (univRankTwoMat n) n).det
  let rhs : MvPolynomial (Fin 4 × Fin n) ℤ :=
    ((n ^ n : ℕ) : MvPolynomial (Fin 4 × Fin n) ℤ) *
      (hadamardPowNat (univRankTwoMat n) (n - 1)).det * (univRankTwoMat n).permanent
  have hlhs_hom : MvPolynomial.IsWeightedHomogeneous (rcWeight n) lhs (fun _ ↦ n, fun _ ↦ n) := by
    have h : lhs = MvPolynomial.C ((n.factorial : ℤ) ^ 2) *
        (hadamardPowNat (univRankTwoMat n) n).det := by simp [lhs]
    rw [h]
    exact (isWeightedHomogeneous_det_hadamardPowNat n).C_mul _
  have hrhs_hom : MvPolynomial.IsWeightedHomogeneous (rcWeight n) rhs (fun _ ↦ n, fun _ ↦ n) := by
    have hprod : MvPolynomial.IsWeightedHomogeneous (rcWeight n)
        ((hadamardPowNat (univRankTwoMat n) (n - 1)).det * (univRankTwoMat n).permanent)
        (fun _ ↦ n, fun _ ↦ n) := by
      have h1 := (isWeightedHomogeneous_det_hadamardPowNat (n := n) (n - 1)).mul
        (isWeightedHomogeneous_permanent (n := n))
      have hsub : ((fun _ : Fin n ↦ n - 1, fun _ : Fin n ↦ n - 1) +
          (fun _ : Fin n ↦ 1, fun _ : Fin n ↦ 1)) = (fun _ ↦ n, fun _ ↦ n) := by
        ext _ <;> simp <;> omega
      rwa [hsub] at h1
    have h : rhs = MvPolynomial.C ((n ^ n : ℕ) : ℤ) *
        ((hadamardPowNat (univRankTwoMat n) (n - 1)).det * (univRankTwoMat n).permanent) := by
      simp [rhs, mul_assoc]
    rw [h]
    exact hprod.C_mul _
  have hspec_eq : specOne n (lhs - rhs) = 0 := by
    let uQ : Fin n → MvPolynomial (Fin 2 × Fin n) ℤ := fun i ↦ MvPolynomial.X (0, i)
    let vQ : Fin n → MvPolynomial (Fin 2 × Fin n) ℤ := fun j ↦ MvPolynomial.X (1, j)
    let AQ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 2 × Fin n) ℤ) :=
      Matrix.of fun i j ↦ 1 + uQ i * vQ j
    have hmap_mat : (univRankTwoMat n).map (specOne n) = AQ := by
      ext i j; simp [univRankTwoMat, specOne, AQ, uQ, vQ, add_comm]
    have hdet_pow : ∀ p : ℕ, specOne n (hadamardPowNat (univRankTwoMat n) p).det =
        (Matrix.of fun i j : Fin n ↦ (1 + uQ i * vQ j) ^ p).det := fun p ↦ by
      have hm : (hadamardPowNat (univRankTwoMat n) p).map (specOne n) =
          Matrix.of fun i j : Fin n ↦ (1 + uQ i * vQ j) ^ p := by
        rw [map_hadamardPowNat, hmap_mat]; ext i j; simp [hadamardPowNat_apply, AQ]
      rw [← hm, show (hadamardPowNat (univRankTwoMat n) p).map (specOne n) =
        (specOne n).mapMatrix (hadamardPowNat (univRankTwoMat n) p) from rfl, RingHom.map_det]
    have hperm : specOne n (univRankTwoMat n).permanent = AQ.permanent := by
      rw [map_permanent, hmap_mat]
    rw [map_sub, sub_eq_zero]
    simp only [lhs, rhs, map_mul, map_pow, map_natCast, hdet_pow, hperm, AQ]
    exact factorial_sq_mul_det_pow_eq_one_add_mul hn uQ vQ
  exact sub_eq_zero.mp
    (eq_zero_of_isWeightedHomogeneous_of_specOne_eq_zero (hlhs_hom.sub hrhs_hom) hspec_eq)

/-- **Main identity for outer-product sums over any commutative ring**: for
$Y = \vec{u} \otimes \vec{v} + \vec{w} \otimes \vec{x}$ ($n \ge 1$),
$(n!)^2 \det Y_n = n^n \det Y_{n-1} \cdot \mathrm{per}\, Y$. -/
theorem factorial_sq_mul_det_hadamardPowNat_vecMulVec_add {n : ℕ} {R : Type*} [CommRing R]
    (hn : 1 ≤ n) (u w v x : Fin n → R) :
    ((n.factorial : R) ^ 2) *
        (hadamardPowNat (Matrix.vecMulVec u v + Matrix.vecMulVec w x) n).det =
      ((n ^ n : ℕ) : R) *
        (hadamardPowNat (Matrix.vecMulVec u v + Matrix.vecMulVec w x) (n - 1)).det *
        (Matrix.vecMulVec u v + Matrix.vecMulVec w x).permanent := by
  let ψ : MvPolynomial (Fin 4 × Fin n) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) fun p : Fin 4 × Fin n ↦
      match p.1 with | 0 => u p.2 | 1 => v p.2 | 2 => w p.2 | 3 => x p.2
  let Y : Matrix (Fin n) (Fin n) R := Matrix.vecMulVec u v + Matrix.vecMulVec w x
  have hmap : (univRankTwoMat n).map ψ = Y := by
    ext i j; simp [univRankTwoMat, ψ, Y, Matrix.vecMulVec_apply]
  have hdet : ∀ p : ℕ, ψ (hadamardPowNat (univRankTwoMat n) p).det = (hadamardPowNat Y p).det :=
    fun p ↦ by
      rw [← hmap, ← map_hadamardPowNat,
        show (hadamardPowNat (univRankTwoMat n) p).map ψ =
          ψ.mapMatrix (hadamardPowNat (univRankTwoMat n) p) from rfl, RingHom.map_det]
  have hperm : ψ (univRankTwoMat n).permanent = Y.permanent := by rw [map_permanent, hmap]
  simpa [map_mul, map_pow, map_natCast, hdet, hperm, Y] using
    congrArg ψ (univRankTwoMat_identity hn)

/-- **Main determinantal identity for matrices of rank at most $2$** over any field $F$
($n \ge 1$): $(n!)^2 \det X_n = n^n \det X_{n-1} \cdot \mathrm{per}\, X$. -/
theorem factorial_sq_mul_det_hadamardPowNat_of_rank_le_two {n : ℕ} {F : Type*} [Field F]
    (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin n) F) (hrank : X.rank ≤ 2) :
    ((n.factorial : F) ^ 2) * (hadamardPowNat X n).det =
      ((n ^ n : ℕ) : F) * (hadamardPowNat X (n - 1)).det * X.permanent := by
  obtain ⟨u, w, v, x, rfl⟩ := Matrix.exists_vecMulVec_add_vecMulVec_of_rank_le_two hrank
  exact factorial_sq_mul_det_hadamardPowNat_vecMulVec_add hn u w v x

/-- Companion form written with `(hadamardPowNat X 1).permanent` (`X_1 = X`). -/
theorem factorial_sq_mul_det_hadamardPowNat_one_of_rank_le_two {n : ℕ} {F : Type*} [Field F]
    (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin n) F) (hrank : X.rank ≤ 2) :
    ((n.factorial : F) ^ 2) * (hadamardPowNat X n).det =
      ((n ^ n : ℕ) : F) * (hadamardPowNat X (n - 1)).det * (hadamardPowNat X 1).permanent := by
  rw [hadamardPowNat_one]
  exact factorial_sq_mul_det_hadamardPowNat_of_rank_le_two hn X hrank

/-- **Main determinantal identity for real rank-$2$ matrices**: for every real $n \times n$ matrix
$X$ of rank $2$, $(n!)^2 \det X_n = n^n \det X_{n-1} \cdot \mathrm{per}\, X$. -/
theorem factorial_sq_mul_det_hadamardPowNat_of_rank_eq_two {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (hrank : X.rank = 2) :
    ((n.factorial : ℝ) ^ 2) * (hadamardPowNat X n).det =
      ((n ^ n : ℕ) : ℝ) * (hadamardPowNat X (n - 1)).det * X.permanent := by
  have hle : X.rank ≤ n := Matrix.rank_le_width X
  have hn : 1 ≤ n := by omega
  exact factorial_sq_mul_det_hadamardPowNat_of_rank_le_two hn X (by omega)

end MainTheorem

end Papers.arxiv_2108_02528
