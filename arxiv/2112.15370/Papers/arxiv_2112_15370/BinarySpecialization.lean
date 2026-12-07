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

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2112_15370.SylvesterFormula
public import TauCeti.RingTheory.Polynomial.Subresultant.Polynomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classical Binary Specialization of Multi-Polynomial Subresultants

This module formalizes the binary specialization ($t = 1$) remark from Hoon Hong and Jing Yang,
*Subresultant of several univariate polynomials* (`arXiv:2112.15370v4`), under standard Lean axioms,
bridging the multi-polynomial subresultant $S_{(d_0 - i)}(F_0, F_1)$ and principal subresultant
$s_{(d_0 - i)}(F_0, F_1)$ to the canonical `TauCeti` binary subresultant `Polynomial.subresultant`
and principal subresultant coefficient `Polynomial.psc`:

- `binary_subresultantPoly_eq_subresultant`: for $i < \min(d_0, d_1)$,
  $S_{(d_0 - i)}(F_0, F_1) = (-1)^{i (d_0 + 1)} \mathrm{sres}_i(F_0, F_1)$.
- `binary_subresultant_eq_psc`: for $i < \min(d_0, d_1)$,
  $s_{(d_0 - i)}(F_0, F_1) = (-1)^{i (d_0 + 1)} \mathrm{psc}_i(F_0, F_1)$.
- `nonvacuity_binary_sylvester_algebraicClosure_rat`: concrete joint non-vacuity witness over
  `AlgebraicClosure ℚ`.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
-  (binary specialization remark):
  `binary_subresultantPoly_eq_subresultant` and `binary_subresultant_eq_psc`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial Matrix

namespace Papers.arxiv_2112_15370

/-! ### Classical binary specialization ($t = 1$) -/

private lemma det_updateRow_finset_sum {n ι R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    (M : Matrix n n R) (r₀ : n) (s : Finset ι) (f : ι → n → R) :
    (M.updateRow r₀ (∑ k ∈ s, f k)).det = ∑ k ∈ s, (M.updateRow r₀ (f k)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero r₀ (fun c ↦ by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, Finset.sum_insert ha]

private lemma sign_finRotate_pow {n k : ℕ} (hkn : k ≤ n) :
    (Equiv.Perm.sign (finRotate n ^ k) : ℤ) = (-1 : ℤ) ^ ((n - k) * k) := by
  rw [map_pow, sign_finRotate]
  push_cast
  rw [← pow_mul]
  rcases k with _ | k'
  · simp
  · have hev : Even (k' * (k' + 1)) := Nat.even_mul_succ_self k'
    have hexp : (n - 1) * (k' + 1) = (n - (k' + 1)) * (k' + 1) + k' * (k' + 1) := by
      have h1 : n - 1 = (n - (k' + 1)) + k' := by omega
      rw [h1, add_mul]
    rw [hexp, pow_add, hev.neg_one_pow, mul_one]

private lemma binary_finRotate_val {n k : ℕ} (x : Fin n) :
    ((finRotate n ^ k) x).1 = (x.1 + k) % n := by
  induction k generalizing x with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    have hne : NeZero n := ⟨Nat.ne_of_gt (Fin.pos x)⟩
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, Fin.val_one', ih x,
      ← Nat.add_mod, Nat.add_assoc]

/-- Binary specialization ($t = 1$): for $i < \min(\deg F_0, \deg F_1)$, the multi-polynomial
subresultant $S_{(d_0 - i)}(F_0, F_1)$ agrees up to $(-1)^{i (d_0 + 1)}$ with the classical
fixed-bound binary subresultant `Polynomial.subresultant (F 0) (F 1) d₀ d₁ i`. -/
theorem binary_subresultantPoly_eq_subresultant {K : Type*} [Field K] [IsAlgClosed K]
    (F : Fin 2 → K[X]) {i : ℕ} (hi : i < min (F 0).natDegree (F 1).natDegree) :
    subresultantPoly F (fun _ : Fin 1 ↦ (F 0).natDegree - i) =
      Polynomial.C ((-1 : K) ^ (i * ((F 0).natDegree + 1))) *
        Polynomial.subresultant (F 0) (F 1) (F 0).natDegree (F 1).natDegree i := by
  let d₀ : ℕ := (F 0).natDegree
  let d₁ : ℕ := (F 1).natDegree
  have hi0 : i < d₀ := lt_of_lt_of_le hi (min_le_left _ _)
  have hi1 : i < d₁ := lt_of_lt_of_le hi (min_le_right _ _)
  have hF₀ : F 0 ≠ 0 := by
    intro h0
    have hd : d₀ = 0 := by dsimp [d₀]; rw [h0, Polynomial.natDegree_zero]
    omega
  let δ : Fin 1 → ℕ := fun _ ↦ d₀ - i
  have hsum_δ : ∑ k : Fin 1, δ k = d₀ - i := by simp [δ]
  have hsum_δ_int : ∑ k : Fin 1, (δ k : ℤ) = (d₀ - i : ℕ) := by simp [δ]
  have hδ : ∑ k : Fin 1, δ k ≤ d₀ := by omega
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    dsimp [δ] at h
    omega
  have hδ₀_int : deltaZero F δ = ((d₁ - i : ℕ) : ℤ) := by
    apply le_antisymm
    · rw [deltaZero_le_iff]
      refine ⟨by rw [hsum_δ_int]; omega, fun k ↦ ?_⟩
      fin_cases k
      dsimp only [δ]
      change (↑(d₀ - i) : ℤ) + (d₁ : ℤ) - (d₀ : ℤ) ≤ ↑(d₁ - i)
      omega
    · have hle := le_deltaZero_succ F δ 0
      dsimp only [δ] at hle
      change (↑(d₀ - i) : ℤ) + (d₁ : ℤ) - (d₀ : ℤ) ≤ deltaZero F δ at hle
      omega
  have h0 : 0 ≤ deltaZero F δ := by rw [hδ₀_int]; exact Int.natCast_nonneg _
  let δ₀ : ℕ := (deltaZero F δ).toNat
  have hδ₀_val : δ₀ = d₁ - i := by dsimp [δ₀]; rw [hδ₀_int, Int.toNat_natCast]
  let N : ℕ := d₀ + δ₀
  let m : ℕ := (d₀ - i) + (d₁ - i)
  have hNm : i + m = N := by dsimp [N, m]; omega
  have hmN : m ≤ N := by dsimp [N, m]; omega
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hi_le_N : i + 1 ≤ N := by dsimp [N]; omega
  have hrem : d₀ - ∑ k : Fin 1, δ k = i := by rw [hsum_δ]; omega
  have hsyl := thm_coefficients_sylvester_of_nonneg F hF₀ δ hδ hδ_ne h0
  let M : Matrix (Fin N) (Fin N) K[X] := sylvesterSubresMatrix F δ hδ
  let U : Matrix (Fin N) (Fin N) K[X] :=
    Matrix.of fun k c ↦
      if c.1 = 0 then (if k.1 ≤ i then Polynomial.X ^ k.1 else 0)
      else if k = c then 1 else 0
  have hU_low : U.IsLowerTriangular := by
    intro k c hkc
    have hc0 : c.1 ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hkc)
    have hne : k ≠ c := ne_of_lt hkc
    dsimp only [U]
    rw [Matrix.of_apply, ite_eq_right hc0, ite_eq_right hne]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_low]
    refine Finset.prod_eq_one fun c _ ↦ ?_
    dsimp only [U]
    rw [Matrix.of_apply]
    by_cases hc : c.1 = 0
    · rw [ite_eq_left hc, ite_eq_left (by omega), hc, pow_zero]
    · rw [ite_eq_right hc, ite_eq_left rfl]
  let std : Fin i ⊕ Fin m ≃ Fin N := finSumFinEquiv.trans (finCongr hNm)
  let pCol : Fin N → Prop := fun k ↦ k.1 < i + 1
  let fCol : Fin (i + 1) ≃ Subtype pCol :=
    { toFun := fun x ↦ ⟨⟨x.1, Nat.lt_of_lt_of_le x.2 hi_le_N⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let σCol : Equiv.Perm (Fin N) := (finRotate (i + 1)).extendDomain fCol
  let σ₁ : Equiv.Perm (Fin N) := finRotate N ^ m
  let pRow : Fin N → Prop := fun k ↦ k.1 < m
  let fRow : Fin m ≃ Subtype pRow :=
    { toFun := fun x ↦ ⟨⟨x.1, Nat.lt_of_lt_of_le x.2 hmN⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let σ₂ : Equiv.Perm (Fin N) := (finRotate m ^ δ₀).extendDomain fRow
  let eRow : Fin i ⊕ Fin m ≃ Fin N := std.trans (σ₁.trans σ₂)
  let eCol : Fin i ⊕ Fin m ≃ Fin N := std.trans σCol
  let P : Matrix (Fin i ⊕ Fin m) (Fin i ⊕ Fin m) K[X] := (M * U).reindex eRow.symm eCol.symm
  have heCol_inl : ∀ c : Fin i, (eCol (Sum.inl c)).1 = c.1 + 1 := by
    intro c
    have hstd : std (Sum.inl c) = fCol ⟨c.1, Nat.lt_succ_of_lt c.2⟩ := by
      ext; simp [std, fCol]
    dsimp only [eCol]
    rw [Equiv.trans_apply, hstd]
    dsimp only [σCol]
    rw [Equiv.Perm.extendDomain_apply_image]
    change ((finRotate (i + 1)) ⟨c.1, Nat.lt_succ_of_lt c.2⟩).1 = c.1 + 1
    have h1lt : 1 < i + 1 := Nat.succ_lt_succ c.pos
    have hc1 : c.1 + 1 < i + 1 := Nat.succ_lt_succ c.2
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt]
    exact Nat.mod_eq_of_lt hc1
  have heCol_inr_zero : ∀ c : Fin m, c.1 = 0 → eCol (Sum.inr c) = ⟨0, by omega⟩ := by
    intro c hc0
    have hstd : std (Sum.inr c) = fCol (Fin.last i) := by
      ext; simp [std, fCol, hc0]
    dsimp only [eCol]
    rw [Equiv.trans_apply, hstd]
    dsimp only [σCol]
    rw [Equiv.Perm.extendDomain_apply_image]
    ext
    change ((finRotate (i + 1)) (Fin.last i)).1 = 0
    rw [finRotate_apply, Fin.val_add, Fin.val_last, Fin.val_one', Nat.add_mod_mod, Nat.mod_self]
  have heCol_inr_pos : ∀ c : Fin m, 0 < c.1 → (eCol (Sum.inr c)).1 = i + c.1 := by
    intro c hcpos
    have hnot : ¬ pCol (std (Sum.inr c)) := by
      change ¬ (i + c.1 < i + 1)
      omega
    dsimp only [eCol]
    rw [Equiv.trans_apply]
    dsimp only [σCol]
    rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot]
    simp [std]
  have heRow_inl : ∀ r : Fin i,
      eRow (Sum.inl r) = sylvesterRowEquiv δ hδ δ₀ (Sum.inr (Sum.inr (Fin.cast hrem.symm r))) := by
    intro r
    have h1 : (σ₁ (std (Sum.inl r))).1 = m + r.1 := by
      dsimp only [σ₁]
      rw [binary_finRotate_val]
      have hval : (std (Sum.inl r)).1 = r.1 := by simp [std]
      rw [hval, Nat.mod_eq_of_lt (by omega), add_comm]
    have hnot : ¬ pRow (σ₁ (std (Sum.inl r))) := by
      change ¬ (σ₁ (std (Sum.inl r))).1 < m
      rw [h1]
      omega
    dsimp only [eRow]
    rw [Equiv.trans_apply, Equiv.trans_apply]
    dsimp only [σ₂]
    rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot]
    ext
    rw [h1, sylvesterRowEquiv_inr, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
      subresRowEquiv_inr]
    change m + r.1 = δ₀ + (∑ k : Fin 1, δ k + r.1)
    omega
  have heRow_inr_left : ∀ r₁ : Fin (d₀ - i),
      eRow (Sum.inr (Fin.castAdd (d₁ - i) r₁)) =
        sylvesterRowEquiv δ hδ δ₀
          (Sum.inr (Sum.inl ⟨0, Fin.cast (by simp [δ]) r₁⟩)) := by
    intro r₁
    have h1 : (σ₁ (std (Sum.inr (Fin.castAdd (d₁ - i) r₁)))).1 = r₁.1 := by
      dsimp only [σ₁]
      rw [binary_finRotate_val]
      have hval : (std (Sum.inr (Fin.castAdd (d₁ - i) r₁))).1 = i + r₁.1 := by simp [std]
      have hsplit : i + r₁.1 + m = N + r₁.1 := by omega
      rw [hval, hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h1_eq : σ₁ (std (Sum.inr (Fin.castAdd (d₁ - i) r₁))) =
        fRow ⟨r₁.1, by dsimp only [m]; omega⟩ := by
      ext; exact h1
    dsimp only [eRow]
    rw [Equiv.trans_apply, Equiv.trans_apply, h1_eq]
    dsimp only [σ₂]
    rw [Equiv.Perm.extendDomain_apply_image]
    ext
    change ((finRotate m ^ δ₀) ⟨r₁.1, by dsimp only [m]; omega⟩).1 = _
    rw [binary_finRotate_val, Nat.mod_eq_of_lt (by dsimp only [m]; omega)]
    simp only [sylvesterRowEquiv_inr, subresRowEquiv_inl, finSigmaEquiv_zero_index,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
    exact add_comm r₁.1 δ₀
  have heRow_inr_right : ∀ r₀ : Fin (d₁ - i),
      eRow (Sum.inr (Fin.natAdd (d₀ - i) r₀)) =
        sylvesterRowEquiv δ hδ δ₀ (Sum.inl (Fin.cast hδ₀_val.symm r₀)) := by
    intro r₀
    have h1 : (σ₁ (std (Sum.inr (Fin.natAdd (d₀ - i) r₀)))).1 = (d₀ - i) + r₀.1 := by
      dsimp only [σ₁]
      rw [binary_finRotate_val]
      have hval : (std (Sum.inr (Fin.natAdd (d₀ - i) r₀))).1 = i + ((d₀ - i) + r₀.1) := by
        simp [std]
      have hsplit : i + ((d₀ - i) + r₀.1) + m = N + ((d₀ - i) + r₀.1) := by omega
      rw [hval, hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h1_eq : σ₁ (std (Sum.inr (Fin.natAdd (d₀ - i) r₀))) =
        fRow ⟨(d₀ - i) + r₀.1, by dsimp only [m]; omega⟩ := by
      ext; exact h1
    dsimp only [eRow]
    rw [Equiv.trans_apply, Equiv.trans_apply, h1_eq]
    dsimp only [σ₂]
    rw [Equiv.Perm.extendDomain_apply_image]
    ext
    change ((finRotate m ^ δ₀) ⟨(d₀ - i) + r₀.1, by dsimp only [m]; omega⟩).1 = _
    have hsplit' : (d₀ - i) + r₀.1 + δ₀ = m + r₀.1 := by dsimp only [m]; omega
    rw [binary_finRotate_val, hsplit', Nat.add_mod_left,
      Nat.mod_eq_of_lt (by dsimp only [m]; omega),
      sylvesterRowEquiv_inl, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_cast]
  have hP_zero₁₂ : ∀ r : Fin i, ∀ c : Fin m, P (Sum.inl r) (Sum.inr c) = 0 := by
    intro r c
    dsimp only [P]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_symm,
      Matrix.mul_apply]
    have hM_row : ∀ k : Fin N, M (eRow (Sum.inl r)) k =
        shiftSubmatrix N (d₀ - ∑ j : Fin 1, δ j) k (Fin.cast hrem.symm r) := by
      intro k
      dsimp only [M]
      rw [sylvesterSubresMatrix_apply, heRow_inl r, Equiv.symm_apply_apply]
    by_cases hc0 : c.1 = 0
    · rw [heCol_inr_zero c hc0]
      let k₀ : Fin N := ⟨r.1, by omega⟩
      let k₁ : Fin N := ⟨r.1 + 1, by omega⟩
      have hne : k₁ ≠ k₀ := by
        intro h; have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
        ← Finset.add_sum_erase (Finset.univ.erase k₀) _
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k₁⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase k₀).erase k₁,
          M (eRow (Sum.inl r)) k * U k ⟨0, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        have h0' : k.1 ≠ r.1 := fun h ↦ hk.2.1 (Fin.ext h)
        have h1' : k.1 ≠ r.1 + 1 := fun h ↦ hk.1 (Fin.ext h)
        rw [hM_row k, shiftSubmatrix_apply, Fin.val_cast,
          ite_eq_right h0', ite_eq_right h1', zero_mul]
      have hk₀ : M (eRow (Sum.inl r)) k₀ * U k₀ ⟨0, by omega⟩ = Polynomial.X ^ (r.1 + 1) := by
        rw [hM_row k₀, shiftSubmatrix_apply, Fin.val_cast, ite_eq_left rfl]
        dsimp only [U]
        rw [Matrix.of_apply, ite_eq_left rfl, ite_eq_left (by dsimp [k₀]; omega)]
        change Polynomial.X * Polynomial.X ^ r.1 = Polynomial.X ^ (r.1 + 1)
        rw [pow_succ']
      have hk₁ : M (eRow (Sum.inl r)) k₁ * U k₁ ⟨0, by omega⟩ = -Polynomial.X ^ (r.1 + 1) := by
        rw [hM_row k₁, shiftSubmatrix_apply, Fin.val_cast]
        have hne' : k₁.1 ≠ r.1 := by dsimp [k₁]; omega
        rw [ite_eq_right hne', ite_eq_left rfl]
        dsimp only [U]
        rw [Matrix.of_apply, ite_eq_left rfl, ite_eq_left (by dsimp [k₁]; omega)]
        change (-1 : K[X]) * Polynomial.X ^ (r.1 + 1) = -Polynomial.X ^ (r.1 + 1)
        ring
      rw [hrest, add_zero, hk₀, hk₁, add_neg_cancel]
    · have hc_pos : 0 < c.1 := Nat.pos_of_ne_zero hc0
      have hcol_ne : (eCol (Sum.inr c)).1 ≠ 0 := by rw [heCol_inr_pos c hc_pos]; omega
      rw [Finset.sum_eq_single (eCol (Sum.inr c))]
      · dsimp only [U]
        rw [Matrix.of_apply, ite_eq_right hcol_ne, ite_eq_left rfl, mul_one, hM_row,
          shiftSubmatrix_apply, Fin.val_cast, heCol_inr_pos c hc_pos]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · intro k _ hkne
        dsimp only [U]
        rw [Matrix.of_apply, ite_eq_right hcol_ne, ite_eq_right hkne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  have hP_block_det :
      P.det = (P.submatrix Sum.inl Sum.inl).det * (P.submatrix Sum.inr Sum.inr).det := by
    have hblk :
        P = Matrix.fromBlocks (P.submatrix Sum.inl Sum.inl) 0
          (P.submatrix Sum.inr Sum.inl) (P.submatrix Sum.inr Sum.inr) := by
      ext a b
      rcases a with a | a <;> rcases b with b | b
      · rfl
      · simp [hP_zero₁₂ a b]
      · rfl
      · rfl
    conv_lhs => rw [hblk, Matrix.det_fromBlocks_zero₁₂]
  have hTL_det : (P.submatrix Sum.inl Sum.inl).det = (-1 : K[X]) ^ i := by
    have hentry : ∀ r c : Fin i,
        P.submatrix Sum.inl Sum.inl r c =
          shiftSubmatrix (R := K) N (d₀ - ∑ j : Fin 1, δ j)
            (eCol (Sum.inl c)) (Fin.cast hrem.symm r) := by
      intro r c
      dsimp only [P]
      rw [Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Equiv.symm_symm, Matrix.mul_apply]
      have hcol_ne : (eCol (Sum.inl c)).1 ≠ 0 := by rw [heCol_inl c]; omega
      rw [Finset.sum_eq_single (eCol (Sum.inl c))]
      · dsimp only [U, M]
        rw [Matrix.of_apply, ite_eq_right hcol_ne, ite_eq_left rfl, mul_one,
          sylvesterSubresMatrix_apply, heRow_inl r, Equiv.symm_apply_apply]
      · intro k _ hkne
        dsimp only [U]
        rw [Matrix.of_apply, ite_eq_right hcol_ne, ite_eq_right hkne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hlow : (P.submatrix Sum.inl Sum.inl).IsLowerTriangular := by
      intro r c hrc
      rw [hentry r c, shiftSubmatrix_apply, Fin.val_cast, heCol_inl c]
      have hrc' : r.1 < c.1 := hrc
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    have hdiag : ∀ r : Fin i, P.submatrix Sum.inl Sum.inl r r = -1 := by
      intro r
      rw [hentry r r, shiftSubmatrix_apply, Fin.val_cast, heCol_inl r]
      rw [ite_eq_right (by omega), ite_eq_left rfl]
    simp_rw [hdiag, Finset.prod_const, Finset.card_fin]
  have hBR_entry : ∀ (r c : Fin m),
      P.submatrix Sum.inr Sum.inr r c =
        if c.1 = 0 then
          ∑ k : Fin (i + 1), Polynomial.X ^ k.1 *
            Polynomial.C (Polynomial.subresultantCoeffMatrix (F 0) (F 1) d₀ d₁ i k.1 c r)
        else
          Polynomial.C (Polynomial.subresultantCoeffMatrix (F 0) (F 1) d₀ d₁ i 0 c r) := by
    intro r c
    dsimp only [P]
    rw [Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.symm_symm, Matrix.mul_apply]
    have hM_inr : ∀ k : Fin N, M (eRow (Sum.inr r)) k =
        r.addCases
          (fun r₁ ↦ Polynomial.C ((Polynomial.X ^ r₁.1 * F 1).coeff k.1))
          (fun r₀ ↦ Polynomial.C ((Polynomial.X ^ r₀.1 * F 0).coeff k.1)) := by
      intro k
      induction r using Fin.addCases with
      | left r₁ =>
        dsimp only [M]
        rw [sylvesterSubresMatrix_apply, heRow_inr_left r₁, Equiv.symm_apply_apply]
        simp
      | right r₀ =>
        dsimp only [M]
        rw [sylvesterSubresMatrix_apply, heRow_inr_right r₀, Equiv.symm_apply_apply]
        simp
    by_cases hc0 : c.1 = 0
    · rw [ite_eq_left hc0, heCol_inr_zero c hc0]
      have hterm : ∀ k : Fin N,
          M (eRow (Sum.inr r)) k * U k ⟨0, by omega⟩ =
            if k.1 ≤ i then
              Polynomial.X ^ k.1 * Polynomial.C
                (Polynomial.subresultantCoeffMatrix (F 0) (F 1) d₀ d₁ i k.1 c r)
            else 0 := by
        intro k
        dsimp only [U]
        rw [Matrix.of_apply, ite_eq_left rfl]
        split_ifs with hki
        · rw [hM_inr k, mul_comm,
            Polynomial.subresultantCoeffMatrix_apply_eq_coeff (hm := le_rfl) (hn := le_rfl),
            ite_eq_left hc0]
          induction r using Fin.addCases with
          | left r₁ => rw [Fin.addCases_left, Fin.addCases_left]
          | right r₀ => rw [Fin.addCases_right, Fin.addCases_right]
        · rw [mul_zero]
      simp_rw [hterm]
      let f : ℕ → K[X] := fun k ↦
        Polynomial.X ^ k * Polynomial.C
          (Polynomial.subresultantCoeffMatrix (F 0) (F 1) d₀ d₁ i k c r)
      calc
        ∑ k : Fin N, (if k.1 ≤ i then f k.1 else 0)
          = ∑ k ∈ Finset.range N, (if k ≤ i then f k else 0) :=
            Fin.sum_univ_eq_sum_range (fun k ↦ if k ≤ i then f k else 0) N
        _ = ∑ k ∈ Finset.range (i + 1), f k := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext k
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
        _ = ∑ k : Fin (i + 1), f k.1 := (Fin.sum_univ_eq_sum_range f (i + 1)).symm
    · have hc_pos : 0 < c.1 := Nat.pos_of_ne_zero hc0
      have hcol_ne : (eCol (Sum.inr c)).1 ≠ 0 := by rw [heCol_inr_pos c hc_pos]; omega
      rw [ite_eq_right hc0, Finset.sum_eq_single (eCol (Sum.inr c))]
      · dsimp only [U]
        rw [Matrix.of_apply, ite_eq_right hcol_ne, ite_eq_left rfl, mul_one, hM_inr,
          heCol_inr_pos c hc_pos,
          Polynomial.subresultantCoeffMatrix_apply_eq_coeff (hm := le_rfl) (hn := le_rfl),
          ite_eq_right hc0]
        induction r using Fin.addCases with
        | left r₁ => rw [Fin.addCases_left, Fin.addCases_left, Nat.add_comm c.1 i]
        | right r₀ => rw [Fin.addCases_right, Fin.addCases_right, Nat.add_comm c.1 i]
      · intro k _ hkne
        dsimp only [U]
        rw [Matrix.of_apply, ite_eq_right hcol_ne, ite_eq_right hkne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  have hBR_det : (P.submatrix Sum.inr Sum.inr).det =
      Polynomial.subresultant (F 0) (F 1) d₀ d₁ i := by
    let B := (P.submatrix Sum.inr Sum.inr).transpose
    let c₀ : Fin m := ⟨0, hm_pos⟩
    let M₀ : Matrix (Fin m) (Fin m) K[X] :=
      (Polynomial.subresultantCoeffMatrix (F 0) (F 1) d₀ d₁ i 0).map Polynomial.C
    have hB_eq : B = M₀.updateRow c₀
        (∑ k : Fin (i + 1), (Polynomial.X : K[X]) ^ k.1 • (fun r : Fin m ↦
          Polynomial.C (Polynomial.subresultantCoeffMatrix (F 0) (F 1) d₀ d₁ i k.1 c₀ r))) := by
      ext c r
      dsimp only [B, M₀]
      rw [Matrix.transpose_apply, hBR_entry r c, Matrix.updateRow_apply]
      by_cases hc : c = c₀
      · subst hc
        rw [ite_eq_left rfl, ite_eq_left rfl]
        simp [Finset.sum_apply]
      · have hc0 : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h)
        rw [ite_eq_right hc0, ite_eq_right hc, Matrix.map_apply]
    have hB_det : B.det =
        ∑ k : Fin (i + 1), Polynomial.X ^ k.1 *
          Polynomial.C (Polynomial.subresultantCoeff (F 0) (F 1) d₀ d₁ i k.1) := by
      rw [hB_eq, det_updateRow_finset_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.det_updateRow_smul]
      congr 1
      have hMk : M₀.updateRow c₀
            (fun r : Fin m ↦
              Polynomial.C (Polynomial.subresultantCoeffMatrix (F 0) (F 1) d₀ d₁ i k.1 c₀ r)) =
          (Polynomial.subresultantCoeffMatrix (F 0) (F 1) d₀ d₁ i k.1).map Polynomial.C := by
        have hup₀ := Polynomial.subresultantCoeffMatrix_eq_updateRow (F 0) (F 1) d₀ d₁ i 0 c₀ rfl
        have hup := Polynomial.subresultantCoeffMatrix_eq_updateRow (F 0) (F 1) d₀ d₁ i k.1 c₀ rfl
        conv_lhs => dsimp only [M₀]; rw [hup₀]
        conv_rhs => rw [hup]
        ext a b
        by_cases ha : a = c₀
        · subst ha; simp
        · simp [ha]
      rw [hMk]
      have hmap := RingHom.map_det (Polynomial.C : K →+* K[X])
        (Polynomial.subresultantCoeffMatrix (F 0) (F 1) d₀ d₁ i k.1)
      rw [RingHom.mapMatrix_apply] at hmap
      rw [← hmap, Polynomial.subresultantCoeff_def]
    rw [← Matrix.det_transpose (P.submatrix Sum.inr Sum.inr)]
    change B.det = Polynomial.subresultant (F 0) (F 1) d₀ d₁ i
    rw [hB_det]
    ext n
    have hcoeff_sum :
        ∀ s : Finset (Fin (i + 1)),
          (∑ k ∈ s, Polynomial.X ^ k.1 *
              Polynomial.C (Polynomial.subresultantCoeff (F 0) (F 1) d₀ d₁ i k.1)).coeff n =
            ∑ k ∈ s,
              if n = k.1 then Polynomial.subresultantCoeff (F 0) (F 1) d₀ d₁ i k.1 else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha, mul_comm,
          Polynomial.coeff_C_mul_X_pow]
    rw [hcoeff_sum Finset.univ, Polynomial.coeff_subresultant]
    by_cases hn : n ≤ i
    · rw [ite_eq_left ⟨hi, hn⟩, Finset.sum_eq_single ⟨n, Nat.lt_succ_of_le hn⟩]
      · simp
      · intro k _ hkne
        have hk_ne : n ≠ k.1 := fun h ↦ hkne (Fin.ext h.symm)
        rw [ite_eq_right hk_ne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right (fun h ↦ hn h.2)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk_ne : n ≠ k.1 := by omega
      rw [ite_eq_right hk_ne]
  have hP_sign :
      (Equiv.Perm.sign (eCol.symm.trans eRow) : ℤ) =
        (-1 : ℤ) ^ ((d₀ - i) * (d₁ - i) + i * m + i) := by
    have heq : eCol.symm.trans eRow = σ₂ * σ₁ * σCol⁻¹ := by
      ext x
      simp only [Equiv.trans_apply, Equiv.Perm.mul_apply, eCol, eRow, Equiv.symm_trans_apply,
        Equiv.apply_symm_apply]
      rfl
    rw [heq, map_mul, map_mul]
    have hs₂ : (Equiv.Perm.sign σ₂ : ℤ) = (-1 : ℤ) ^ ((d₀ - i) * (d₁ - i)) := by
      dsimp only [σ₂]
      rw [Equiv.Perm.sign_extendDomain, sign_finRotate_pow (by dsimp only [m]; omega)]
      have hsub : m - δ₀ = d₀ - i := by dsimp only [m]; omega
      rw [hsub, hδ₀_val]
    have hs₁ : (Equiv.Perm.sign σ₁ : ℤ) = (-1 : ℤ) ^ (i * m) := by
      dsimp only [σ₁]
      rw [sign_finRotate_pow hmN]
      have hsub : N - m = i := by omega
      rw [hsub]
    have hsCol : (Equiv.Perm.sign σCol : ℤ) = (-1 : ℤ) ^ i := by
      dsimp only [σCol]
      rw [Equiv.Perm.sign_extendDomain, sign_finRotate]
      simp
    have hsCol_inv : (Equiv.Perm.sign σCol⁻¹ : ℤ) = (-1 : ℤ) ^ i := by
      rw [map_inv]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σCol) with h | h <;> rw [h] at hsCol ⊢ <;>
        simpa using hsCol
    push_cast
    rw [hs₂, hs₁, hsCol_inv, pow_add, pow_add]
  have hP_det : P.det =
      (-1 : K[X]) ^ ((d₀ - i) * (d₁ - i) + i * m + i) * M.det := by
    dsimp only [P]
    rw [Matrix.det_reindex, Equiv.symm_symm, Matrix.det_mul, hU_det, mul_one]
    have hcast : (↑(Equiv.Perm.sign (eCol.symm.trans eRow) : ℤ) : K[X]) =
        (-1 : K[X]) ^ ((d₀ - i) * (d₁ - i) + i * m + i) := by
      rw [hP_sign]
      push_cast
      rfl
    change (↑(Equiv.Perm.sign (eCol.symm.trans eRow) : ℤ) : K[X]) * M.det = _
    rw [hcast]
  have hM_det :
      M.det = (-1 : K[X]) ^ ((d₀ - i) * (d₁ - i) + i * m + i + i) *
        Polynomial.subresultant (F 0) (F 1) d₀ d₁ i := by
    have hP1 : P.det = (-1 : K[X]) ^ i * Polynomial.subresultant (F 0) (F 1) d₀ d₁ i := by
      rw [hP_block_det, hTL_det, hBR_det]
    have heq :
        (-1 : K[X]) ^ ((d₀ - i) * (d₁ - i) + i * m + i) * M.det =
          (-1 : K[X]) ^ i * Polynomial.subresultant (F 0) (F 1) d₀ d₁ i :=
      hP_det.symm.trans hP1
    have hmul := congrArg ((-1 : K[X]) ^ ((d₀ - i) * (d₁ - i) + i * m + i) * ·) heq
    have hsq : (-1 : K[X]) ^ ((d₀ - i) * (d₁ - i) + i * m + i) *
        (-1 : K[X]) ^ ((d₀ - i) * (d₁ - i) + i * m + i) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [← mul_assoc, hsq, one_mul, ← mul_assoc, ← pow_add] at hmul
    exact hmul
  rw [hsyl]
  change (-1 : K[X]) ^ (d₀ * δ₀) * M.det = _
  rw [hM_det, ← mul_assoc, ← pow_add]
  have hpows :
      (-1 : K[X]) ^ (d₀ * δ₀ + ((d₀ - i) * (d₁ - i) + i * m + i + i)) =
        Polynomial.C ((-1 : K) ^ (i * (d₀ + 1))) := by
    let a : ℕ := d₀ - i
    let b : ℕ := d₁ - i
    have hd₀_eq : d₀ = a + i := (Nat.sub_add_cancel (le_of_lt hi0)).symm
    have hm_eq : m = a + b := rfl
    have ha_sub : d₀ - i = a := rfl
    have hb_sub : d₁ - i = b := rfl
    have hev1 : d₀ * δ₀ + ((d₀ - i) * (d₁ - i) + i * m + i + i) =
        a * i + 2 * (a * b + i * b + i) := by
      rw [hδ₀_val, hm_eq, ha_sub, hb_sub]
      conv_lhs => rw [hd₀_eq]
      ring
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self i
    have hev2 : i * (d₀ + 1) = a * i + 2 * k := by
      calc
        i * (d₀ + 1) = i * (a + i + 1) := by rw [hd₀_eq]
        _ = a * i + i * (i + 1) := by ring
        _ = a * i + (k + k) := by rw [hk]
        _ = a * i + 2 * k := by ring
    have h2 : ∀ n : ℕ, (-1 : K[X]) ^ (2 * n) = 1 := fun n ↦ by rw [pow_mul]; norm_num
    have h2K : ∀ n : ℕ, (-1 : K) ^ (2 * n) = 1 := fun n ↦ by rw [pow_mul]; norm_num
    rw [hev1, hev2, pow_add, pow_add, h2, h2K, mul_one, mul_one, Polynomial.C_pow,
      Polynomial.C_neg, Polynomial.C_1]
  rw [hpows]

/-- Binary specialization ($t = 1$) for principal subresultants: for $i < \min(\deg F_0, \deg F_1)$,
`subresultant F (fun _ ↦ d₀ - i)` agrees up to $(-1)^{i (d_0 + 1)}$ with the principal
subresultant coefficient `Polynomial.psc (F 0) (F 1) d₀ d₁ i`. -/
theorem binary_subresultant_eq_psc {K : Type*} [Field K] [IsAlgClosed K]
    (F : Fin 2 → K[X]) {i : ℕ} (hi : i < min (F 0).natDegree (F 1).natDegree) :
    subresultant F (fun _ : Fin 1 ↦ (F 0).natDegree - i) =
      (-1 : K) ^ (i * ((F 0).natDegree + 1)) *
        Polynomial.psc (F 0) (F 1) (F 0).natDegree (F 1).natDegree i := by
  have hi0 : i ≤ (F 0).natDegree := le_of_lt (lt_of_lt_of_le hi (min_le_left _ _))
  rw [subresultant_def, subresultantOfRoots_def, ← subresultantPoly_def,
    binary_subresultantPoly_eq_subresultant F hi]
  have hdeg : (F 0).natDegree - ∑ k : Fin 1, (fun _ : Fin 1 ↦ (F 0).natDegree - i) k = i := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul]
    omega
  rw [hdeg, Polynomial.coeff_C_mul, Polynomial.coeff_subresultant,
    ite_eq_left ⟨hi, le_rfl⟩, Polynomial.subresultantCoeff_self]

/-- Joint non-vacuity witness for `thm_coefficients_sylvester_of_nonneg`,
`binary_subresultantPoly_eq_subresultant`, and `binary_subresultant_eq_psc` on non-degenerate
polynomials over `AlgebraicClosure ℚ`. -/
theorem nonvacuity_binary_sylvester_algebraicClosure_rat :
    let K := AlgebraicClosure ℚ
    let F : Fin 2 → K[X] := ![Polynomial.X ^ 3 - 1, Polynomial.X ^ 2 - 1]
    let δ : Fin 1 → ℕ := fun _ ↦ (F 0).natDegree - 1
    F 0 ≠ 0 ∧ ∑ k : Fin 1, δ k ≤ (F 0).natDegree ∧ δ ≠ 0 ∧ 0 ≤ deltaZero F δ ∧
      1 < min (F 0).natDegree (F 1).natDegree ∧
      subresultantPoly F δ =
        (-1 : K[X]) ^ ((F 0).natDegree * (deltaZero F δ).toNat) *
          (sylvesterSubresMatrix F δ (by simp [δ])).det ∧
      subresultantPoly F δ =
        Polynomial.C ((-1 : K) ^ (1 * ((F 0).natDegree + 1))) *
          Polynomial.subresultant (F 0) (F 1) (F 0).natDegree (F 1).natDegree 1 ∧
      subresultant F δ =
        (-1 : K) ^ (1 * ((F 0).natDegree + 1)) *
          Polynomial.psc (F 0) (F 1) (F 0).natDegree (F 1).natDegree 1 := by
  intro K F δ
  have hF0 : F 0 = Polynomial.X ^ 3 - Polynomial.C (1 : K) := by simp [F]
  have hF1 : F 1 = Polynomial.X ^ 2 - Polynomial.C (1 : K) := by simp [F]
  have hd0 : (F 0).natDegree = 3 := by rw [hF0, Polynomial.natDegree_X_pow_sub_C]
  have hd1 : (F 1).natDegree = 2 := by rw [hF1, Polynomial.natDegree_X_pow_sub_C]
  have hF₀_ne : F 0 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hd0; omega
  have hδ_le : ∑ k : Fin 1, δ k ≤ (F 0).natDegree := by simp [δ]
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have := congrFun h0 0
    dsimp [δ] at this
    omega
  have h0 : 0 ≤ deltaZero F δ := by
    have hle := le_deltaZero_succ F δ 0
    have hd_val : δ 0 = (F 0).natDegree - 1 := rfl
    change (δ 0 : ℤ) + ((F 1).natDegree : ℤ) - ((F 0).natDegree : ℤ) ≤ deltaZero F δ at hle
    rw [hd_val, hd0, hd1] at hle
    omega
  have hi : 1 < min (F 0).natDegree (F 1).natDegree := by omega
  refine ⟨hF₀_ne, hδ_le, hδ_ne, h0, hi, ?_, ?_, ?_⟩
  · exact thm_coefficients_sylvester_of_nonneg F hF₀_ne δ hδ_le hδ_ne h0
  · exact binary_subresultantPoly_eq_subresultant F hi
  · exact binary_subresultant_eq_psc F hi

end Papers.arxiv_2112_15370

end
