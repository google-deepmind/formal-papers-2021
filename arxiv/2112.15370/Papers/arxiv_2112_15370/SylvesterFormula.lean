module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Subresultant of
   several univariate polynomials", arXiv:2112.15370 (v4), https://arxiv.org/abs/2112.15370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15370.GenericLift

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Sylvester-Type Coefficient Formula for Multi-Polynomial Subresultants

This module formalizes the Sylvester-type determinantal expression for multi-polynomial
subresultants $S_\delta(F)$ from Hoon Hong and Jing Yang, *Subresultant of several univariate
polynomials* (`arXiv:2112.15370v4`), under standard Lean axioms:

- `thm_coefficients_sylvester_of_nonneg`: for $\delta \ne 0$, $|\delta| \le d_0$, and
  $\delta_0 \ge 0$, $S_\delta(F) = (-1)^{d_0 \delta_0} \det M_\delta^{\mathrm{Sylvester}}$.
- `thm_coefficients_sylvester`: full piecewise Sylvester determinantal formula covering both
  $\delta_0 \ge 0$ and $\delta_0 < 0$.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
-  (part 1): `thm_coefficients_sylvester_of_nonneg` and
  `thm_coefficients_sylvester`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial Matrix

namespace Papers.arxiv_2112_15370

/-! ### Sylvester determinantal formula -/

private lemma sign_finRotate_pow_mul_add {d₀ δ₀ : ℕ} :
    (Equiv.Perm.sign (finRotate (d₀ + δ₀) ^ δ₀) : ℤ) = (-1 : ℤ) ^ (d₀ * δ₀) := by
  rw [map_pow, sign_finRotate]
  push_cast
  rw [← pow_mul]
  have hev : Even ((δ₀ - 1) * δ₀) := by simpa [mul_comm] using Nat.even_mul_pred_self δ₀
  rcases δ₀ with _ | δ₀'
  · simp
  · have hexp :
        (d₀ + (δ₀' + 1) - 1) * (δ₀' + 1) = d₀ * (δ₀' + 1) + (δ₀' + 1 - 1) * (δ₀' + 1) := by
      have h1 : d₀ + (δ₀' + 1) - 1 = d₀ + δ₀' := by omega
      have h2 : δ₀' + 1 - 1 = δ₀' := by omega
      rw [h1, h2]
      ring
    rw [hexp, pow_add, hev.neg_one_pow, mul_one]

private lemma blockSwap_eq_finRotate_pow (d₀ δ₀ : ℕ) (hd : 1 ≤ d₀) :
    let eRow : Fin δ₀ ⊕ Fin d₀ ≃ Fin (d₀ + δ₀) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm δ₀ d₀))
    let eCol : Fin δ₀ ⊕ Fin d₀ ≃ Fin (d₀ + δ₀) :=
      (Equiv.sumComm (Fin δ₀) (Fin d₀)).trans finSumFinEquiv
    eCol.symm.trans eRow = finRotate (d₀ + δ₀) ^ δ₀ := by
  intro eRow eCol
  ext x
  have hpow :
      ∀ (k : ℕ) (y : Fin (d₀ + δ₀)),
        ((finRotate (d₀ + δ₀) ^ k) y).1 = (y.1 + k) % (d₀ + δ₀) := by
    intro k
    induction k with
    | zero =>
      intro y
      simp [Nat.mod_eq_of_lt y.2]
    | succ k ih =>
      intro y
      have hne : NeZero (d₀ + δ₀) := ⟨by omega⟩
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, Fin.val_one', ih y,
        ← Nat.add_mod, Nat.add_assoc]
  rw [hpow δ₀ x]
  by_cases hx : x.1 < d₀
  · have heq : x = eCol (Sum.inr ⟨x.1, hx⟩) := by
      ext
      simp [eCol]
    conv_lhs => rw [heq, Equiv.trans_apply, Equiv.symm_apply_apply]
    simp only [eRow, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd]
    rw [Nat.add_comm x.1 δ₀, Nat.mod_eq_of_lt (by omega)]
  · have hx' : x.1 - d₀ < δ₀ := by omega
    have heq : x = eCol (Sum.inl ⟨x.1 - d₀, hx'⟩) := by
      ext
      simp only [eCol, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl,
        finSumFinEquiv_apply_right, Fin.val_natAdd]
      omega
    conv_lhs => rw [heq, Equiv.trans_apply, Equiv.symm_apply_apply]
    simp only [eRow, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd]
    have hsplit : x.1 + δ₀ = (d₀ + δ₀) + (x.1 - d₀) := by omega
    rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private noncomputable def genericSylvesterMatrix {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) (δ₀ : ℕ) :
    Matrix (Fin ((F 0).natDegree + δ₀)) (Fin ((F 0).natDegree + δ₀))
      ((MvPolynomial (Fin (F 0).natDegree) K)[X]) :=
  let d₀ := (F 0).natDegree
  Matrix.of fun row col ↦
    match (sylvesterRowEquiv δ hδ δ₀).symm row with
    | Sum.inl r => Polynomial.C ((Polynomial.X ^ r.1 * genericBasePoly (F 0)).coeff col.1)
    | Sum.inr (Sum.inl ⟨i, r⟩) =>
      Polynomial.C ((Polynomial.X ^ r.1 * genericTuple F i.succ).coeff col.1)
    | Sum.inr (Sum.inr r) => shiftSubmatrix (d₀ + δ₀) (d₀ - ∑ i, δ i) col r

private noncomputable def sylvesterBlockMultiplier {K : Type*} [CommRing K] (d₀ δ₀ : ℕ) :
    Matrix (Fin (d₀ + δ₀)) (Fin (d₀ + δ₀)) ((MvPolynomial (Fin d₀) K)[X]) :=
  Matrix.of fun k col ↦
    if hc : col.1 < d₀ then Polynomial.C (MvPolynomial.X ⟨col.1, hc⟩ ^ k.1)
    else if k.1 = col.1 then 1 else 0

private lemma det_sylvesterBlockMultiplier {K : Type*} [CommRing K] (d₀ δ₀ : ℕ) :
    (sylvesterBlockMultiplier (K := K) d₀ δ₀).det =
      Polynomial.C
        (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → MvPolynomial (Fin d₀) K)).det := by
  let B := MvPolynomial (Fin d₀) K
  let M := sylvesterBlockMultiplier (K := K) d₀ δ₀
  let p : Fin (d₀ + δ₀) → Prop := fun j ↦ j.1 < d₀
  have htri : ∀ i, p i → ∀ j, ¬p j → M i j = 0 := by
    intro i hi j hj
    dsimp only [M, sylvesterBlockMultiplier, p] at hi hj ⊢
    rw [Matrix.of_apply, dite_eq_right_iff.mpr (fun h ↦ absurd h hj),
      ite_eq_right_iff.mpr (by omega)]
  rw [Matrix.twoBlockTriangular_det' M p htri]
  let e₁ : Fin d₀ ≃ {i : Fin (d₀ + δ₀) // p i} :=
    { toFun := fun c ↦ ⟨⟨c.1, by omega⟩, c.2⟩
      invFun := fun i ↦ ⟨i.1.1, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h11 :
      (M.toSquareBlockProp p).reindex e₁.symm e₁.symm =
        (Matrix.vandermonde
          (fun c : Fin d₀ ↦ (Polynomial.C (MvPolynomial.X c) : B[X]))).transpose := by
    refine Matrix.ext fun r c ↦ ?_
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlockProp_def,
      Equiv.symm_symm]
    simp only [M, sylvesterBlockMultiplier, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, e₁]
    dsimp only [Equiv.coe_fn_mk]
    split_ifs with hc heq
    · rw [← Polynomial.C_pow]
    · exact absurd c.2 hc
    · exact absurd c.2 hc
  have hdet11 :
      (M.toSquareBlockProp p).det =
        Polynomial.C (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → B)).det := by
    rw [← Matrix.det_reindex_self e₁.symm, h11, Matrix.det_transpose, RingHom.map_det]
    congr 1
    ext i j
    simp
  have h22 : (M.toSquareBlockProp fun i ↦ ¬p i) = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    dsimp only [p] at hi hj
    simp only [Matrix.toSquareBlockProp_def, M, sylvesterBlockMultiplier, Matrix.of_apply,
      dite_eq_right_iff.mpr (fun h ↦ absurd h hj), Matrix.one_apply, Subtype.ext_iff, Fin.ext_iff]
  rw [hdet11, h22, Matrix.det_one, mul_one]

/-- Sylvester-type determinantal expression for $S_\delta(F)$ when $\delta_0 \ge 0$ and
$\delta \ne 0$: $S_\delta(F) = (-1)^{d_0 \delta_0} \det M_\delta^{\mathrm{Sylvester}}$. -/
theorem thm_coefficients_sylvester_of_nonneg {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) (hδ_ne : δ ≠ 0)
    (h0 : 0 ≤ deltaZero F δ) :
    subresultantPoly F δ =
      (-1 : K[X]) ^ ((F 0).natDegree * (deltaZero F δ).toNat) *
        (sylvesterSubresMatrix F δ hδ).det := by
  let d₀ : ℕ := (F 0).natDegree
  let δ₀ : ℕ := (deltaZero F δ).toNat
  let B := MvPolynomial (Fin d₀) K
  let α := rootTupleOfSplits (IsAlgClosed.splits (F 0))
  let ev : B →+* K := MvPolynomial.eval α
  have hd_sum : 1 ≤ ∑ i : Fin t, δ i := one_le_sum_of_ne_zero hδ_ne
  have hd_pos : 1 ≤ d₀ := le_trans hd_sum hδ
  have hδ₀_int : (δ₀ : ℤ) = deltaZero F δ := Int.toNat_of_nonneg h0
  let F0Gen : B[X] := genericBasePoly (F 0)
  let FGen : Fin (t + 1) → B[X] := genericTuple F
  let M_syl := genericSylvesterMatrix F δ hδ δ₀
  let B_syl := sylvesterBlockMultiplier (K := K) d₀ δ₀
  let eRow : Fin δ₀ ⊕ Fin d₀ ≃ Fin (d₀ + δ₀) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm δ₀ d₀))
  let eCol : Fin δ₀ ⊕ Fin d₀ ≃ Fin (d₀ + δ₀) :=
    (Equiv.sumComm (Fin δ₀) (Fin d₀)).trans finSumFinEquiv
  let P := (M_syl * B_syl).reindex eRow.symm eCol.symm
  have hP_det : P.det = (-1 : B[X]) ^ (d₀ * δ₀) * (M_syl * B_syl).det := by
    dsimp only [P]
    rw [Matrix.det_reindex, Equiv.symm_symm, blockSwap_eq_finRotate_pow d₀ δ₀ hd_pos]
    have hsgn := sign_finRotate_pow_mul_add (d₀ := d₀) (δ₀ := δ₀)
    have hcast :
        (↑(Equiv.Perm.sign (finRotate (d₀ + δ₀) ^ δ₀) : ℤ) : B[X]) =
          (-1 : B[X]) ^ (d₀ * δ₀) := by
      rw [hsgn]
      push_cast
      rfl
    change (↑(Equiv.Perm.sign (finRotate (d₀ + δ₀) ^ δ₀) : ℤ) : B[X]) * _ = _
    rw [hcast]
  have hF0Gen_deg : F0Gen.natDegree = d₀ := genericBasePoly_natDegree hF₀
  have hcol_lt : ∀ c : Fin d₀, (eCol (Sum.inr c)).1 < d₀ := by
    intro c
    simp only [eCol, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr,
      finSumFinEquiv_apply_left, Fin.val_castAdd]
    exact c.2
  have hB_col : ∀ (c : Fin d₀) (k : Fin (d₀ + δ₀)),
      B_syl k (eCol (Sum.inr c)) = Polynomial.C (MvPolynomial.X c ^ k.1) := by
    intro c k
    dsimp only [B_syl, sylvesterBlockMultiplier]
    rw [Matrix.of_apply]
    split_ifs with hc heq
    · have hval : (⟨(eCol (Sum.inr c)).1, hc⟩ : Fin d₀) = c := by
        ext
        simp [eCol]
      rw [hval]
    · exact absurd (hcol_lt c) hc
    · exact absurd (hcol_lt c) hc
  have hP_zero₁₂ : ∀ r : Fin δ₀, ∀ c : Fin d₀, P (Sum.inl r) (Sum.inr c) = 0 := by
    intro r c
    dsimp only [P]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_symm,
      Matrix.mul_apply]
    have hrow_eq : eRow (Sum.inl r) = sylvesterRowEquiv δ hδ δ₀ (Sum.inl r) :=
      (sylvesterRowEquiv_inl δ hδ δ₀ r).symm
    have hsum :
        ∑ k : Fin (d₀ + δ₀), M_syl (eRow (Sum.inl r)) k * B_syl k (eCol (Sum.inr c)) =
          Polynomial.C
            (∑ k : Fin (d₀ + δ₀),
              (Polynomial.X ^ r.1 * F0Gen).coeff k.1 * MvPolynomial.X c ^ k.1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hB_col c k]
      dsimp only [M_syl, genericSylvesterMatrix]
      rw [Matrix.of_apply, hrow_eq, Equiv.symm_apply_apply, ← Polynomial.C_mul]
    have hdeg_lt : (Polynomial.X ^ r.1 * F0Gen).natDegree < d₀ + δ₀ := by
      have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X ^ r.1) (q := F0Gen)
      have hr : r.1 < δ₀ := r.2
      have hxp : (Polynomial.X ^ r.1 : B[X]).natDegree ≤ r.1 := Polynomial.natDegree_X_pow_le r.1
      rw [hF0Gen_deg] at hmul
      omega
    have heval :
        (∑ k : Fin (d₀ + δ₀), (Polynomial.X ^ r.1 * F0Gen).coeff k.1 * MvPolynomial.X c ^ k.1) =
          (Polynomial.X ^ r.1 * F0Gen).eval (MvPolynomial.X c) := by
      rw [Polynomial.eval_eq_sum_range' hdeg_lt]
      exact Fin.sum_univ_eq_sum_range
        (fun k ↦ (Polynomial.X ^ r.1 * F0Gen).coeff k * MvPolynomial.X c ^ k) (d₀ + δ₀)
    rw [hsum, heval, Polynomial.eval_mul, genericBasePoly_eval_X (F 0) c, mul_zero, Polynomial.C_0]
  have hP_block_det :
      P.det = (P.submatrix Sum.inl Sum.inl).det * (P.submatrix Sum.inr Sum.inr).det := by
    have hblk :
        P = Matrix.fromBlocks (P.submatrix Sum.inl Sum.inl) 0
          (P.submatrix Sum.inr Sum.inl) (P.submatrix Sum.inr Sum.inr) := by
      ext i j
      rcases i with r | i <;> rcases j with s | c
      · rfl
      · simp [hP_zero₁₂ r c]
      · rfl
      · rfl
    conv_lhs => rw [hblk, Matrix.det_fromBlocks_zero₁₂]
  have hT_det :
      (P.submatrix Sum.inl Sum.inl).det =
        Polynomial.C (MvPolynomial.C (F 0).leadingCoeff) ^ δ₀ := by
    have hentry : ∀ r s : Fin δ₀,
        P.submatrix Sum.inl Sum.inl r s =
          Polynomial.C ((Polynomial.X ^ r.1 * F0Gen).coeff (d₀ + s.1)) := by
      intro r s
      dsimp only [P]
      rw [Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Equiv.symm_symm, Matrix.mul_apply]
      have hcol_ge : ¬ (eCol (Sum.inl s)).1 < d₀ := by simp [eCol]
      have hcol_val : (eCol (Sum.inl s)).1 = d₀ + s.1 := by simp [eCol]
      rw [Finset.sum_eq_single (eCol (Sum.inl s))]
      · dsimp only [M_syl, genericSylvesterMatrix, B_syl, sylvesterBlockMultiplier]
        rw [Matrix.of_apply, Matrix.of_apply, dite_eq_right_iff.mpr (fun h ↦ absurd h hcol_ge),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
        have hrow_eq : eRow (Sum.inl r) = sylvesterRowEquiv δ hδ δ₀ (Sum.inl r) :=
          (sylvesterRowEquiv_inl δ hδ δ₀ r).symm
        rw [hrow_eq, Equiv.symm_apply_apply, hcol_val]
      · intro k _ hkne
        dsimp only [B_syl, sylvesterBlockMultiplier]
        rw [Matrix.of_apply, dite_eq_right_iff.mpr (fun h ↦ absurd h hcol_ge),
          ite_eq_right_iff.mpr (fun hk ↦ absurd (Fin.ext (hk.trans hcol_val.symm)) hkne),
          mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hlow : (P.submatrix Sum.inl Sum.inl).IsLowerTriangular := by
      intro r s hrs
      rw [hentry r s]
      have hdeg_lt : (Polynomial.X ^ r.1 * F0Gen).natDegree < d₀ + s.1 := by
        have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X ^ r.1) (q := F0Gen)
        have hxp : (Polynomial.X ^ r.1 : B[X]).natDegree ≤ r.1 := Polynomial.natDegree_X_pow_le r.1
        have hrs' : r.1 < s.1 := hrs
        rw [hF0Gen_deg] at hmul
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, Polynomial.C_0]
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    have hdiag : ∀ r : Fin δ₀,
        P.submatrix Sum.inl Sum.inl r r = Polynomial.C (MvPolynomial.C (F 0).leadingCoeff) := by
      intro r
      rw [hentry r r, Polynomial.coeff_X_pow_mul']
      rw [ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel, genericBasePoly_coeff_natDegree hF₀]
    simp_rw [hdiag]
    rw [Finset.prod_const, Finset.card_fin]
  have hE_eq : P.submatrix Sum.inr Sum.inr = genericEquivMatrix F δ hδ := by
    refine Matrix.ext fun row col ↦ ?_
    dsimp only [P]
    rw [Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.symm_symm, Matrix.mul_apply,
      genericEquivMatrix_apply]
    have hrow_eq :
        eRow (Sum.inr row) =
          sylvesterRowEquiv δ hδ δ₀ (Sum.inr ((subresRowEquiv δ hδ).symm row)) := by
      rw [sylvesterRowEquiv_inr, Equiv.apply_symm_apply]
      rfl
    simp_rw [hB_col col]
    obtain ⟨s, hs⟩ := (subresRowEquiv δ hδ).surjective row
    subst hs
    rw [Equiv.symm_apply_apply]
    rcases s with ⟨i, r⟩ | r
    · have hmatch :
          (sylvesterRowEquiv δ hδ δ₀).symm
              (eRow (Sum.inr (subresRowEquiv δ hδ (Sum.inl ⟨i, r⟩)))) =
            Sum.inr (Sum.inl ⟨i, r⟩) := by
        rw [hrow_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hdeg_lt : (Polynomial.X ^ r.1 * FGen i.succ).natDegree < d₀ + δ₀ := by
        have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X ^ r.1) (q := FGen i.succ)
        have hxp : (Polynomial.X ^ r.1 : B[X]).natDegree ≤ r.1 := Polynomial.natDegree_X_pow_le r.1
        have hFGen_deg : (FGen i.succ).natDegree ≤ (F i.succ).natDegree := by
          simp only [FGen, genericTuple_succ]
          exact Polynomial.natDegree_map_le
        have hr : r.1 < δ i := r.2
        have hle := le_deltaZero_succ F δ i
        omega
      have hsum :
          ∑ k : Fin (d₀ + δ₀),
              M_syl (eRow (Sum.inr (subresRowEquiv δ hδ (Sum.inl ⟨i, r⟩)))) k *
                Polynomial.C (MvPolynomial.X col ^ k.1) =
            Polynomial.C
              (∑ k : Fin (d₀ + δ₀),
                (Polynomial.X ^ r.1 * FGen i.succ).coeff k.1 * MvPolynomial.X col ^ k.1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [M_syl, genericSylvesterMatrix]
        rw [Matrix.of_apply, hmatch, ← Polynomial.C_mul]
      have heval :
          (∑ k : Fin (d₀ + δ₀),
              (Polynomial.X ^ r.1 * FGen i.succ).coeff k.1 * MvPolynomial.X col ^ k.1) =
            (Polynomial.X ^ r.1 * FGen i.succ).eval (MvPolynomial.X col) := by
        rw [Polynomial.eval_eq_sum_range' hdeg_lt]
        exact Fin.sum_univ_eq_sum_range
          (fun k ↦ (Polynomial.X ^ r.1 * FGen i.succ).coeff k * MvPolynomial.X col ^ k) (d₀ + δ₀)
      rw [hsum, heval, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    · have hmatch :
          (sylvesterRowEquiv δ hδ δ₀).symm
              (eRow (Sum.inr (subresRowEquiv δ hδ (Sum.inr r)))) =
            Sum.inr (Sum.inr r) := by
        rw [hrow_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hsum :
          ∑ k : Fin (d₀ + δ₀),
              M_syl (eRow (Sum.inr (subresRowEquiv δ hδ (Sum.inr r)))) k *
                Polynomial.C (MvPolynomial.X col ^ k.1) =
            ∑ k : Fin (d₀ + δ₀),
              Polynomial.C (MvPolynomial.X col ^ k.1) *
                shiftSubmatrix (R := B) (d₀ + δ₀) (d₀ - ∑ i, δ i) k r := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [M_syl, genericSylvesterMatrix]
        rw [Matrix.of_apply, hmatch, mul_comm]
      have hr : r.1 < d₀ - ∑ i, δ i := r.2
      have hrc : r.1 + 1 < d₀ + δ₀ := by omega
      rw [hsum]
      exact vandermondeRow_mul_shiftSubmatrix (MvPolynomial.X col) hrc
  have hmain :
      ((-1 : B[X]) ^ (d₀ * δ₀) * M_syl.det) *
          Polynomial.C (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → B)).det =
        Polynomial.C (MvPolynomial.C (F 0).leadingCoeff) ^ δ₀ *
          (genericEquivMatrix F δ hδ).det := by
    calc
      ((-1 : B[X]) ^ (d₀ * δ₀) * M_syl.det) *
          Polynomial.C (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → B)).det
        = (-1 : B[X]) ^ (d₀ * δ₀) * (M_syl.det * B_syl.det) := by
          rw [← det_sylvesterBlockMultiplier d₀ δ₀, mul_assoc]
      _ = (-1 : B[X]) ^ (d₀ * δ₀) * (M_syl * B_syl).det := by rw [← Matrix.det_mul]
      _ = P.det := hP_det.symm
      _ = Polynomial.C (MvPolynomial.C (F 0).leadingCoeff) ^ δ₀ *
            (genericEquivMatrix F δ hδ).det := by
          rw [hP_block_det, hT_det, hE_eq]
  have hev := generic_cancel_vandermonde_and_eval F δ hδ hmain
  have hM_map : M_syl.map (Polynomial.mapRingHom ev) = sylvesterSubresMatrix F δ hδ := by
    refine Matrix.ext fun row col ↦ ?_
    rw [Matrix.map_apply, sylvesterSubresMatrix_apply]
    dsimp only [M_syl, genericSylvesterMatrix]
    rw [Matrix.of_apply]
    rcases (sylvesterRowEquiv δ hδ δ₀).symm row with r | (⟨i, r⟩ | r)
    · rw [Polynomial.coe_mapRingHom, Polynomial.map_C, ← Polynomial.coeff_map, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, map_eval_genericBasePoly (F 0)]
    · rw [Polynomial.coe_mapRingHom, Polynomial.map_C, ← Polynomial.coeff_map, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, map_eval_genericTuple F]
    · have hsm := congrFun (congrFun (shiftSubmatrix_map ev (d₀ + δ₀) (d₀ - ∑ i, δ i)) col) r
      simpa only [Matrix.map_apply] using hsm
  have hlhs_map :
      ((-1 : B[X]) ^ (d₀ * δ₀) * M_syl.det).map ev =
        (-1 : K[X]) ^ (d₀ * δ₀) * (sylvesterSubresMatrix F δ hδ).det := by
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one]
    have hdet : M_syl.det.map ev = (sylvesterSubresMatrix F δ hδ).det := by
      have h := RingHom.map_det (Polynomial.mapRingHom ev) M_syl
      rw [RingHom.mapMatrix_apply, hM_map, Polynomial.coe_mapRingHom] at h
      exact h
    rw [hdet]
  have hrhs_map :
      (Polynomial.C (MvPolynomial.C (F 0).leadingCoeff) ^ δ₀ : B[X]).map ev =
        Polynomial.C ((F 0).leadingCoeff ^ δ₀) := by
    rw [Polynomial.map_pow, Polynomial.map_C]
    dsimp only [ev]
    rw [MvPolynomial.eval_C, Polynomial.C_pow]
  rw [hlhs_map, hrhs_map] at hev
  rw [subresultantPoly_def, subresultantPolyOfRoots_def]
  by_cases hδ' : ∑ i : Fin t, δ i ≤ (F 0).natDegree
  · simp only [hδ', ↓reduceDIte]
    split_ifs with h0'
    · exact hev.symm
    · exact absurd h0 h0'
  · exact absurd hδ hδ'

/-- Sylvester-type determinantal expression for $S_\delta(F)$ for all $\delta \ne 0$ and
$|\delta| \le d_0$: $S_\delta(F) = (-1)^{d_0 \delta_0} \det M_\delta^{\mathrm{Sylvester}}$ when
$\delta_0 \ge 0$, and $S_\delta(F) = 0$ otherwise. -/
theorem thm_coefficients_sylvester {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) (hδ_ne : δ ≠ 0) :
    subresultantPoly F δ =
      if 0 ≤ deltaZero F δ then
        (-1 : K[X]) ^ ((F 0).natDegree * (deltaZero F δ).toNat) *
          (sylvesterSubresMatrix F δ hδ).det
      else 0 := by
  split_ifs with h0
  · exact thm_coefficients_sylvester_of_nonneg F hF₀ δ hδ hδ_ne h0
  · push Not at h0
    exact subresultantPoly_eq_zero_of_deltaZero_neg F δ h0

end Papers.arxiv_2112_15370

end
