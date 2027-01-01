module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, Pallabi Manna, Ranjit
   Mehatari, "On finite groups whose power graph is a cograph", arXiv:2106.14217 (v3),
   https://arxiv.org/abs/2106.14217, DOI: https://doi.org/10.1016/j.jalgebra.2021.09.034.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14217.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.SymplecticGroup

import Papers.arxiv_2106_14217.Minimal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Symplectic Groups and Higher-Rank Special Linear Groups (`arXiv:2106.14217` §§5.2–5.3)

This file proves under standard Lean axioms:

* `thm_5_6_quotient`, `thm_5_6` (**Theorem 5.6**): for every finite field `F`, `PSp(4, F)` (and
  every central quotient of `Sp(4, F)`) is not a power-cograph group.
* `not_isPCG_psp_of_two_le_quotient`, `not_isPCG_psp_of_two_le` (**§5.3**): for every `m ≥ 2` and
  every finite field `F`, `PSp(2m, F)` is not a power-cograph group.
* `not_isPCG_psl_of_four_le_quotient`, `not_isPCG_psl_of_four_le` (**§5.3**): for every `n ≥ 4`
  and every finite field `F`, `PSL(n, F)` (and every central quotient of `SL(n, F)`) is not a
  power-cograph group.
-/

public section

open scoped MatrixGroups
open Matrix Subgroup

namespace Papers.arxiv_2106_14217

/-- The projective symplectic group `PSp(2m, F) = Sp(2m, F) ⧸ Z(Sp(2m, F))` built on Mathlib's
`Matrix.symplecticGroup (Fin m) F`. -/
abbrev ProjectiveSymplecticGroup (m : ℕ) (F : Type*) [Field F] : Type _ :=
  Matrix.symplecticGroup (Fin m) F ⧸ Subgroup.center (Matrix.symplecticGroup (Fin m) F)

section Helpers

private lemma not_mem_central_of_not_comm {G : Type*} [Group G]
    (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G) {x y : G} (hxy : x * y ≠ y * x) :
    x ∉ Z := fun hx ↦ hxy ((Subgroup.mem_center_iff.mp (hZ hx) y).symm)

private lemma ord_eq_four {G : Type*} [Group G] {x : G}
    (hx4 : x ^ 4 = 1) (hx2 : x ^ 2 ≠ 1) : orderOf x = 4 := by
  have hdvd : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
  have hne1 : orderOf x ≠ 1 := fun h1 ↦ hx2 (by rw [orderOf_eq_one_iff.mp h1, one_pow])
  have hne2 : orderOf x ≠ 2 := fun h2 ↦ hx2 (by rw [← h2, pow_orderOf_eq_one])
  have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf x
  · exact absurd hdvd (by decide)
  · exact absurd rfl hne1
  · exact absurd rfl hne2
  · exact absurd hdvd (by decide)
  · rfl

private lemma ord_eq_six {G : Type*} [Group G] {x : G}
    (hx6 : x ^ 6 = 1) (hx2 : x ^ 2 ≠ 1) (hx3 : x ^ 3 ≠ 1) : orderOf x = 6 := by
  have hdvd : orderOf x ∣ 6 := orderOf_dvd_of_pow_eq_one hx6
  have hne1 : orderOf x ≠ 1 := fun h1 ↦ hx2 (by rw [orderOf_eq_one_iff.mp h1, one_pow])
  have hne2 : orderOf x ≠ 2 := fun h2 ↦ hx2 (by rw [← h2, pow_orderOf_eq_one])
  have hne3 : orderOf x ≠ 3 := fun h3 ↦ hx3 (by rw [← h3, pow_orderOf_eq_one])
  have hle : orderOf x ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf x
  · exact absurd hdvd (by decide)
  · exact absurd rfl hne1
  · exact absurd rfl hne2
  · exact absurd rfl hne3
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · rfl

end Helpers

section Symplectic

private lemma not_isPCG_sp_odd {m : ℕ} (hm : 2 ≤ m) {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (Z : Subgroup (Matrix.symplecticGroup (Fin m) F)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (Matrix.symplecticGroup (Fin m) F)) :
    ¬ IsPCG (Matrix.symplecticGroup (Fin m) F ⧸ Z) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let u0 : Fin m ⊕ Fin m := Sum.inl i0
  let v0 : Fin m ⊕ Fin m := Sum.inr i0
  let u1 : Fin m ⊕ Fin m := Sum.inl i1
  let v1 : Fin m ⊕ Fin m := Sum.inr i1
  let mkM (a b c d : F) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F :=
    fun x y ↦
      if x = u0 ∧ y = u0 then a
      else if x = u0 ∧ y = v0 then b
      else if x = v0 ∧ y = u0 then c
      else if x = v0 ∧ y = v0 then d
      else if x = y then 1 else 0
  have hmkM_mul : ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : F,
      mkM a₁ b₁ c₁ d₁ * mkM a₂ b₂ c₂ d₂ =
        mkM (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
            (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
    intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
    ext x y
    rw [Matrix.mul_apply]
    by_cases hx0 : x = u0
    · subst hx0
      rw [Finset.sum_eq_add u0 v0 (by simp [u0, v0])
        (fun l _ ⟨hl0, hlv⟩ ↦ by simp [mkM, hl0, hlv, Ne.symm hl0])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases hy0 : y = u0
      · subst hy0; simp [mkM, u0, v0]
      · by_cases hyv : y = v0
        · subst hyv; simp [mkM, u0, v0]
        · simp [mkM, u0, v0, hy0, hyv, Ne.symm hy0, Ne.symm hyv]
    · by_cases hxv : x = v0
      · subst hxv
        rw [Finset.sum_eq_add u0 v0 (by simp [u0, v0])
          (fun l _ ⟨hl0, hlv⟩ ↦ by simp [mkM, u0, v0, hl0, hlv, Ne.symm hlv])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hy0 : y = u0
        · subst hy0; simp [mkM, u0, v0]
        · by_cases hyv : y = v0
          · subst hyv; simp [mkM, u0, v0]
          · simp [mkM, u0, v0, hy0, hyv, Ne.symm hy0, Ne.symm hyv]
      · rw [Finset.sum_eq_single x
          (fun l _ hlx ↦ by simp [mkM, hx0, hxv, Ne.symm hlx])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [mkM, hx0, hxv]
  have hmkM_one : mkM 1 0 0 1 = 1 := by
    ext x y
    by_cases hx0 : x = u0
    · subst hx0; by_cases hy0 : y = u0 <;> by_cases hyv : y = v0 <;>
        simp [mkM, Matrix.one_apply, u0, v0, hy0, hyv]
    · by_cases hxv : x = v0
      · subst hxv; by_cases hy0 : y = u0 <;> by_cases hyv : y = v0 <;>
          simp [mkM, Matrix.one_apply, u0, v0, hy0, hyv]
      · simp [mkM, Matrix.one_apply, hx0, hxv]
  have hmkM_mem : ∀ a b c d : F, a * d - b * c = 1 →
      mkM a b c d ∈ Matrix.symplecticGroup (Fin m) F := by
    intro a b c d hdet
    rw [SymplecticGroup.mem_iff]
    have hJ : ∀ x y : Fin m ⊕ Fin m, Matrix.J (Fin m) F x y =
        match x, y with
        | Sum.inl i, Sum.inr j => if i = j then -1 else 0
        | Sum.inr i, Sum.inl j => if i = j then 1 else 0
        | _, _ => 0 := by
      intro x y
      cases x <;> cases y <;>
        simp [Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs <;> simp
    ext x y
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hJ_mul_T : ∀ l : Fin m ⊕ Fin m,
        (Matrix.J (Fin m) F * (mkM a b c d)ᵀ) l y =
          match l with
          | Sum.inl i => -mkM a b c d y (Sum.inr i)
          | Sum.inr i => mkM a b c d y (Sum.inl i) := by
      intro l
      cases l with
      | inl i =>
        rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr i)
          (fun t _ ht ↦ by
            cases t with
            | inl j => simp [hJ]
            | inr j =>
              have hne : i ≠ j := fun h ↦ ht (by rw [h])
              simp [hJ, hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [hJ]
      | inr i =>
        rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl i)
          (fun t _ ht ↦ by
            cases t with
            | inl j =>
              have hne : i ≠ j := fun h ↦ ht (by rw [h])
              simp [hJ, hne]
            | inr j => simp [hJ])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [hJ]
    simp_rw [hJ_mul_T]
    by_cases hx0 : x = u0
    · subst hx0
      rw [Finset.sum_eq_add u0 v0 (by simp [u0, v0])
        (fun l _ ⟨hl0, hlv⟩ ↦ by simp [mkM, hl0, hlv, Ne.symm hl0])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases hy0 : y = u0
      · subst hy0; simp [mkM, u0, v0, hJ]; ring
      · by_cases hyv : y = v0
        · subst hyv; simp only [mkM, u0, v0, hJ, ↓reduceIte, and_self, and_false, false_and,
            reduceCtorEq]; linear_combination -hdet
        · cases y with
          | inl j => simp [mkM, u0, v0, hJ, hy0]
          | inr j =>
            have hj : i0 ≠ j := fun h ↦ hyv (by rw [← h])
            simp [mkM, u0, v0, hJ, hy0, hyv, hj]
    · by_cases hxv : x = v0
      · subst hxv
        rw [Finset.sum_eq_add u0 v0 (by simp [u0, v0])
          (fun l _ ⟨hl0, hlv⟩ ↦ by simp [mkM, u0, v0, hl0, hlv, Ne.symm hlv])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hy0 : y = u0
        · subst hy0; simp only [mkM, u0, v0, hJ, ↓reduceIte, and_self, and_false, false_and,
            reduceCtorEq]; linear_combination hdet
        · by_cases hyv : y = v0
          · subst hyv; simp [mkM, u0, v0, hJ]; ring
          · cases y with
            | inl j =>
              have hj : i0 ≠ j := fun h ↦ hy0 (by rw [← h])
              simp [mkM, u0, v0, hJ, hy0, hyv, hj]
            | inr j => simp [mkM, u0, v0, hJ, hyv]
      · rw [Finset.sum_eq_single x
          (fun l _ hlx ↦ by simp [mkM, hx0, hxv, Ne.symm hlx])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        cases x with
        | inl i =>
          have hi : i ≠ i0 := fun h ↦ hx0 (by subst h; rfl)
          cases y with
          | inl j => simp [mkM, u0, v0, hi, hJ]
          | inr j =>
            by_cases hij : i = j
            · subst hij; simp [mkM, u0, v0, hi, hJ]
            · simp [mkM, u0, v0, hi, hJ, hij, Ne.symm hij]
        | inr i =>
          have hi : i ≠ i0 := fun h ↦ hxv (by subst h; rfl)
          cases y with
          | inl j => simp [mkM, u0, v0, hi, hJ, eq_comm]
          | inr j => simp [mkM, u0, v0, hi, hJ]
  let A_t : Matrix (Fin m) (Fin m) F := Matrix.transvection i0 i1 1
  let B_t : Matrix (Fin m) (Fin m) F := Matrix.transvection i1 i0 (-1)
  have hAB : A_t * B_tᵀ = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ l : Fin m, A_t a l * B_tᵀ l b =
        (if a = b then 1 else 0) + (if a = i0 ∧ b = i1 then 1 else 0) +
        (if a = i0 ∧ b = i1 then -1 else 0) := by
      dsimp only [A_t, B_t, Matrix.transvection]
      simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single,
        Matrix.of_apply]
      by_cases ha0 : a = i0
      · subst ha0
        rw [Finset.sum_eq_add i0 i1 h01
          (fun l _ ⟨hl0, hl1⟩ ↦ by simp [Ne.symm hl0, Ne.symm hl1])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hb0 : b = i0
        · subst hb0; simp [h01, h01.symm]
        · by_cases hb1 : b = i1
          · subst hb1; simp [h01, h01.symm]
          · simp [h01, hb0, hb1, Ne.symm hb0, Ne.symm hb1]
      · rw [Finset.sum_eq_single a (fun l _ hla ↦ by simp [Ne.symm ha0, Ne.symm hla])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hab : a = b
        · subst hab; simp [ha0, Ne.symm ha0]
        · simp [ha0, Ne.symm ha0, hab, Ne.symm hab]
    rw [hsum]
    split_ifs <;> ring
  have hBA : B_t * A_tᵀ = 1 := by
    have hT := congrArg Matrix.transpose hAB
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at hT
  let tMat : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := Matrix.fromBlocks A_t 0 0 B_t
  have ht_mem : tMat ∈ Matrix.symplecticGroup (Fin m) F := by
    rw [SymplecticGroup.mem_iff]
    dsimp only [tMat]
    rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [hAB, hBA]
  let g : Matrix.symplecticGroup (Fin m) F := ⟨mkM 0 (-1) 1 0, hmkM_mem 0 (-1) 1 0 (by ring)⟩
  let h : Matrix.symplecticGroup (Fin m) F := ⟨mkM 0 (-1) 1 1, hmkM_mem 0 (-1) 1 1 (by ring)⟩
  let t : Matrix.symplecticGroup (Fin m) F := ⟨tMat, ht_mem⟩
  have hg2_val : ((g ^ 2 : Matrix.symplecticGroup (Fin m) F) :
      Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) = mkM (-1) 0 0 (-1) := by
    rw [sq, Submonoid.coe_mul]
    change mkM 0 (-1) 1 0 * mkM 0 (-1) 1 0 = _; rw [hmkM_mul]; ring_nf
  have hg4 : g ^ 4 = 1 := by
    have h4 : g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h4, sq]
    apply Subtype.ext
    rw [Submonoid.coe_mul, hg2_val, hmkM_mul]
    change mkM _ _ _ _ = 1
    simpa using hmkM_one
  have hh2_val : ((h ^ 2 : Matrix.symplecticGroup (Fin m) F) :
      Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) = mkM (-1) (-1) 1 0 := by
    rw [sq, Submonoid.coe_mul]
    change mkM 0 (-1) 1 1 * mkM 0 (-1) 1 1 = _; rw [hmkM_mul]; ring_nf
  have hh3 : h ^ 3 = g ^ 2 := by
    have h3 : h ^ 3 = h ^ 2 * h := by rw [← pow_succ]
    rw [h3]
    apply Subtype.ext
    rw [Submonoid.coe_mul, hh2_val, hg2_val]
    change mkM (-1) (-1) 1 0 * mkM 0 (-1) 1 1 = _
    rw [hmkM_mul]; ring_nf
  have hh6 : h ^ 6 = 1 := by
    have h6 : h ^ 6 = (h ^ 3) ^ 2 := by rw [← pow_mul]
    have h4 : g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h6, hh3, ← h4, hg4]
  let π := QuotientGroup.mk' Z
  have hg2_ne1 : (π g) ^ 2 ≠ 1 := by
    rw [ne_eq, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine not_mem_central_of_not_comm Z hZ (y := t) fun hcomm ↦ ?_
    have h01' := congrArg (fun x : Matrix.symplecticGroup (Fin m) F ↦
      ((x : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) u0 u1)) hcomm
    simp only [Submonoid.coe_mul, hg2_val] at h01'
    change (mkM (-1) 0 0 (-1) * tMat) u0 u1 = (tMat * mkM (-1) 0 0 (-1)) u0 u1 at h01'
    rw [Matrix.mul_apply, Matrix.mul_apply] at h01'
    rw [Finset.sum_eq_single u0 (fun l _ hl ↦ by simp [mkM, u0, v0, hl, Ne.symm hl])
      (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single u1 (fun l _ hl ↦ by
        simp [mkM, u0, v0, u1, h01.symm, hl])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at h01'
    have h01'' : (-1 : F) = 1 := by
      simpa [mkM, u0, v0, u1, h01, h01.symm, tMat, A_t, Matrix.fromBlocks_apply₁₁,
        Matrix.transvection, Matrix.single] using h01'
    exact h2 (by linear_combination -h01'')
  have hh2_ne1 : (π h) ^ 2 ≠ 1 := by
    rw [ne_eq, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine not_mem_central_of_not_comm Z hZ (y := g) fun hcomm ↦ ?_
    have h0v := congrArg (fun x : Matrix.symplecticGroup (Fin m) F ↦
      ((x : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) u0 v0)) hcomm
    simp only [Submonoid.coe_mul, hh2_val] at h0v
    change (mkM (-1) (-1) 1 0 * mkM 0 (-1) 1 0) u0 v0 =
      (mkM 0 (-1) 1 0 * mkM (-1) (-1) 1 0) u0 v0 at h0v
    rw [hmkM_mul, hmkM_mul] at h0v
    simp [mkM, u0, v0] at h0v
  have hqg4 : orderOf (π g) = 4 :=
    ord_eq_four (by rw [← map_pow, hg4, map_one]) hg2_ne1
  have hqh6 : orderOf (π h) = 6 :=
    ord_eq_six (by rw [← map_pow, hh6, map_one]) hh2_ne1
      (by rw [← map_pow, hh3, map_pow]; exact hg2_ne1)
  exact not_isPCG_of_four_six_eq hqg4 hqh6 (by rw [← map_pow, ← map_pow, hh3])

private lemma not_isPCG_sp_char2 {m : ℕ} (hm : 2 ≤ m) {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) = 0) (Z : Subgroup (Matrix.symplecticGroup (Fin m) F)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (Matrix.symplecticGroup (Fin m) F)) :
    ¬ IsPCG (Matrix.symplecticGroup (Fin m) F ⧸ Z) := by
  have hneg1 : (-1 : F) = 1 := by linear_combination -h2
  have hchar2 : CharP F 2 := by
    have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h2
    have hrc : ringChar F = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left CharP.ringChar_ne_one
    exact hrc ▸ ringChar.charP F
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let idx : Fin 4 → Fin m ⊕ Fin m := ![Sum.inl i0, Sum.inl i1, Sum.inr i0, Sum.inr i1]
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [idx, h01, h01.symm] at hab ⊢
  let z2 : ZMod 2 →+* F := ZMod.castHom (by decide : 2 ∣ 2) F
  let embed (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
      Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F :=
    fun u v ↦
      if hu : ∃ a : Fin 4, idx a = u then
        if hv : ∃ b : Fin 4, idx b = v then z2 (A hu.choose hv.choose) else 0
      else if u = v then 1 else 0
  have hembed_idx : ∀ (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) (a b : Fin 4),
      embed A (idx a) (idx b) = z2 (A a b) := by
    intro A a b
    have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
    have hb : ∃ y : Fin 4, idx y = idx b := ⟨b, rfl⟩
    dsimp only [embed]
    simp only [ha, hb, ↓reduceDIte, hidx_inj ha.choose_spec, hidx_inj hb.choose_spec]
  have hembed_mul : ∀ A B : Matrix (Fin 4) (Fin 4) (ZMod 2),
      embed (A * B) = embed A * embed B := by
    intro A B
    ext u v
    rw [Matrix.mul_apply]
    by_cases hu : ∃ a : Fin 4, idx a = u
    · obtain ⟨a, rfl⟩ := hu
      have hsum : ∑ l : Fin m ⊕ Fin m, embed A (idx a) l * embed B l v =
          ∑ c : Fin 4, embed A (idx a) (idx c) * embed B (idx c) v := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
        · exact Finset.sum_image (fun _ _ _ _ h ↦ hidx_inj h)
        · intro l _ hl
          have hnone : ¬ ∃ c : Fin 4, idx c = l := fun ⟨c, hc⟩ ↦
            hl (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
          have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
          dsimp only [embed]
          simp only [ha, hnone, ↓reduceDIte, zero_mul]
      rw [hsum]
      by_cases hv : ∃ b : Fin 4, idx b = v
      · obtain ⟨b, rfl⟩ := hv
        rw [hembed_idx]
        simp_rw [hembed_idx, Matrix.mul_apply, map_sum, map_mul]
      · dsimp only [embed]
        have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
        simp only [ha, hv, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hc : ∃ x : Fin 4, idx x = idx c := ⟨c, rfl⟩
        simp only [hc, ↓reduceDIte, mul_zero]
    · rw [Finset.sum_eq_single u (fun l _ hlu ↦ by
        dsimp only [embed]; simp only [hu, hlu.symm, ↓reduceDIte, ↓reduceIte, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      dsimp only [embed]
      simp only [hu, ↓reduceDIte, ↓reduceIte, one_mul]
  have hembed_one : embed 1 = 1 := by
    ext u v
    by_cases hu : ∃ a : Fin 4, idx a = u
    · obtain ⟨a, rfl⟩ := hu
      by_cases hv : ∃ b : Fin 4, idx b = v
      · obtain ⟨b, rfl⟩ := hv
        rw [hembed_idx, Matrix.one_apply, Matrix.one_apply]
        by_cases hab : a = b <;> simp [hab, hidx_inj.eq_iff]
      · dsimp only [embed]
        have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
        have hne : idx a ≠ v := fun h ↦ hv ⟨a, h⟩
        simp only [ha, hv, Matrix.one_apply, hne, ↓reduceDIte, ↓reduceIte]
    · dsimp only [embed]
      simp only [hu, Matrix.one_apply, ↓reduceDIte]
  let J4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
  let swapJ : Fin m ⊕ Fin m → Fin m ⊕ Fin m := Sum.swap
  have hJ_apply : ∀ u v : Fin m ⊕ Fin m, Matrix.J (Fin m) F u v =
      if v = swapJ u then 1 else 0 := by
    intro u v
    cases u with
    | inl i =>
      cases v with
      | inl j => simp [Matrix.J, Matrix.fromBlocks_apply₁₁, swapJ]
      | inr j =>
        simp only [Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply, swapJ,
          Sum.swap_inl, Sum.inr.injEq, eq_comm]
        split_ifs <;> simp [hneg1]
    | inr i =>
      cases v with
      | inl j =>
        simp [Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.one_apply, swapJ, eq_comm]
      | inr j => simp [Matrix.J, Matrix.fromBlocks_apply₂₂, swapJ]
  let swap4 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  have hidx_swap : ∀ a : Fin 4, swapJ (idx a) = idx (swap4 a) := by
    intro a; fin_cases a <;> rfl
  have hembed_sp : ∀ A : Matrix (Fin 4) (Fin 4) (ZMod 2), A * J4 * Aᵀ = J4 →
      embed A ∈ Matrix.symplecticGroup (Fin m) F := by
    intro A hA
    rw [SymplecticGroup.mem_iff]
    have hmulJ : ∀ l v : Fin m ⊕ Fin m,
        (Matrix.J (Fin m) F * (embed A)ᵀ) l v = embed A v (swapJ l) := by
      intro l v
      rw [Matrix.mul_apply, Finset.sum_eq_single (swapJ l)
        (fun t _ ht ↦ by simp only [hJ_apply, ht, ↓reduceIte, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [hJ_apply, ↓reduceIte, one_mul, Matrix.transpose_apply]
    ext u v
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hmulJ, hJ_apply]
    by_cases hu : ∃ a : Fin 4, idx a = u
    · obtain ⟨a, rfl⟩ := hu
      have hsum : ∑ l : Fin m ⊕ Fin m, embed A (idx a) l * embed A v (swapJ l) =
          ∑ c : Fin 4, embed A (idx a) (idx c) * embed A v (idx (swap4 c)) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ hidx_inj h)]
          refine Finset.sum_congr rfl fun c _ ↦ by rw [hidx_swap]
        · intro l _ hl
          have hnone : ¬ ∃ c : Fin 4, idx c = l := fun ⟨c, hc⟩ ↦
            hl (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
          have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
          dsimp only [embed]
          simp only [ha, hnone, ↓reduceDIte, zero_mul]
      rw [hsum]
      by_cases hv : ∃ b : Fin 4, idx b = v
      · obtain ⟨b, rfl⟩ := hv
        have hAb := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod 2) ↦ z2 (M a b)) hA
        have hJ4_ab : z2 (J4 a b) = if idx b = swapJ (idx a) then (1 : F) else 0 := by
          simp only [hidx_swap, hidx_inj.eq_iff]
          fin_cases a <;> fin_cases b <;> simp [J4, swap4]
        rw [hJ4_ab] at hAb
        rw [← hAb, Matrix.mul_assoc, Matrix.mul_apply, map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hJ4A : (J4 * Aᵀ) c b = A b (swap4 c) := by
          fin_cases c <;> simp [J4, swap4, Matrix.mul_apply, Fin.sum_univ_four]
        rw [map_mul, hJ4A, hembed_idx, hembed_idx]
      · have hne : v ≠ swapJ (idx a) := fun h ↦ hv ⟨swap4 a, (hidx_swap a).symm.trans h.symm⟩
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        dsimp only [embed]
        have hne' : v ≠ idx (swap4 c) := fun h ↦ hv ⟨swap4 c, h.symm⟩
        simp only [hv, hne', ↓reduceDIte, ↓reduceIte, mul_zero]
    · rw [Finset.sum_eq_single u (fun l _ hlu ↦ by
        dsimp only [embed]; simp only [hu, hlu.symm, ↓reduceDIte, ↓reduceIte, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hu_sw : ¬ ∃ c : Fin 4, idx c = swapJ u := fun ⟨c, hc⟩ ↦
        hu ⟨swap4 c, by
          have := congrArg swapJ hc
          rw [hidx_swap] at this
          simpa [swapJ] using this⟩
      by_cases hv : ∃ b : Fin 4, idx b = v
      · obtain ⟨b, rfl⟩ := hv
        have hb : ∃ t : Fin 4, idx t = idx b := ⟨b, rfl⟩
        have hne : idx b ≠ swapJ u := fun h ↦ hu_sw ⟨b, h⟩
        dsimp only [embed]
        simp only [hu, hb, hu_sw, hne, ↓reduceDIte, ↓reduceIte, one_mul]
      · dsimp only [embed]
        simp only [hu, hv, ↓reduceDIte, ↓reduceIte, one_mul]
  let g4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 0, 0; 0, 0, 0, 1]
  let h4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 0, 1, 1; 1, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1]
  let g : Matrix.symplecticGroup (Fin m) F := ⟨embed g4, hembed_sp g4 (by decide)⟩
  let h : Matrix.symplecticGroup (Fin m) F := ⟨embed h4, hembed_sp h4 (by decide)⟩
  let jM : Matrix.symplecticGroup (Fin m) F := ⟨Matrix.J (Fin m) F, SymplecticGroup.J_mem _ _⟩
  have hpow_embed : ∀ (x : Matrix.symplecticGroup (Fin m) F) (A : Matrix (Fin 4) (Fin 4) (ZMod 2)),
      ((x : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) = embed A) →
      ∀ n : ℕ, ((x ^ n : Matrix.symplecticGroup (Fin m) F) :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) = embed (A ^ n) := by
    intro x A hx n
    induction n with
    | zero => simpa using hembed_one.symm
    | succ n ih =>
      rw [pow_succ, pow_succ, Submonoid.coe_mul, ih, hx, hembed_mul]
  have hg6 : g ^ 6 = 1 := by
    apply Subtype.ext
    rw [hpow_embed g g4 rfl 6, show g4 ^ 6 = 1 from by decide, hembed_one]; rfl
  have hh6 : h ^ 6 = 1 := by
    apply Subtype.ext
    rw [hpow_embed h h4 rfl 6, show h4 ^ 6 = 1 from by decide, hembed_one]; rfl
  have hg3_eq_h3 : g ^ 3 = h ^ 3 := by
    apply Subtype.ext
    rw [hpow_embed g g4 rfl 3, hpow_embed h h4 rfl 3, show g4 ^ 3 = h4 ^ 3 from by decide]
  let π := QuotientGroup.mk' Z
  have hz2_dich : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hnot_cent_J : ∀ (x : Matrix.symplecticGroup (Fin m) F) (A : Matrix (Fin 4) (Fin 4) (ZMod 2)),
      ((x : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) = embed A) →
      (∃ a b : Fin 4, A a (swap4 b) ≠ A (swap4 a) b) → π x ≠ 1 := by
    intro x A hx ⟨a, b, hab⟩ h1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    refine not_mem_central_of_not_comm Z hZ (y := jM) ?_ h1
    intro hcomm
    have hij := congrArg (fun u : Matrix.symplecticGroup (Fin m) F ↦
      ((u : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) (idx a) (idx b))) hcomm
    simp only [Submonoid.coe_mul, hx] at hij
    change (embed A * Matrix.J (Fin m) F) (idx a) (idx b) =
      (Matrix.J (Fin m) F * embed A) (idx a) (idx b) at hij
    rw [Matrix.mul_apply, Matrix.mul_apply] at hij
    rw [Finset.sum_eq_single (swapJ (idx b))
      (fun l _ hl ↦ by
        have hne : idx b ≠ swapJ l := fun h ↦ hl (by simpa [swapJ] using congrArg swapJ h.symm)
        simp only [hJ_apply, hne, ↓reduceIte, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (swapJ (idx a))
      (fun l _ hl ↦ by simp only [hJ_apply, hl, ↓reduceIte, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hij
    simp only [hJ_apply, swapJ, Sum.swap_swap, ↓reduceIte, mul_one, one_mul] at hij
    rw [show Sum.swap (idx b) = idx (swap4 b) from hidx_swap b,
      show Sum.swap (idx a) = idx (swap4 a) from hidx_swap a, hembed_idx, hembed_idx] at hij
    apply hab
    rcases hz2_dich (A a (swap4 b)) with h1' | h1' <;>
      rcases hz2_dich (A (swap4 a) b) with h2' | h2'
    · rw [h1', h2']
    · rw [h1', h2', map_zero, map_one] at hij; exact absurd hij zero_ne_one
    · rw [h1', h2', map_one, map_zero] at hij; exact absurd hij one_ne_zero
    · rw [h1', h2']
  have hnot_cent_mul : ∀ (x y : Matrix.symplecticGroup (Fin m) F)
      (A B : Matrix (Fin 4) (Fin 4) (ZMod 2)),
      ((x : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) = embed A) →
      ((y : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) = embed B) →
      (∃ a b : Fin 4, (A * B) a b ≠ (B * A) a b) → π x ≠ 1 := by
    intro x y A B hx hy ⟨a, b, hab⟩ h1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    refine not_mem_central_of_not_comm Z hZ (y := y) ?_ h1
    intro hcomm
    have hij := congrArg (fun u : Matrix.symplecticGroup (Fin m) F ↦
      ((u : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) (idx a) (idx b))) hcomm
    simp only [Submonoid.coe_mul, hx, hy, ← hembed_mul, hembed_idx] at hij
    apply hab
    rcases hz2_dich ((A * B) a b) with h1' | h1' <;>
      rcases hz2_dich ((B * A) a b) with h2' | h2'
    · rw [h1', h2']
    · rw [h1', h2', map_zero, map_one] at hij; exact absurd hij zero_ne_one
    · rw [h1', h2', map_one, map_zero] at hij; exact absurd hij one_ne_zero
    · rw [h1', h2']
  have hg3_ne1 : (π g) ^ 3 ≠ 1 := by
    rw [← map_pow]
    exact hnot_cent_J (g ^ 3) (g4 ^ 3) (hpow_embed g g4 rfl 3) ⟨1, 1, by decide⟩
  have hg2_ne1 : (π g) ^ 2 ≠ 1 := by
    rw [← map_pow]
    exact hnot_cent_mul (g ^ 2) h (g4 ^ 2) h4 (hpow_embed g g4 rfl 2) rfl ⟨1, 2, by decide⟩
  have hh2_ne1 : (π h) ^ 2 ≠ 1 := by
    rw [← map_pow]
    exact hnot_cent_mul (h ^ 2) g (h4 ^ 2) g4 (hpow_embed h h4 rfl 2) rfl ⟨1, 2, by decide⟩
  have hqg6 : orderOf (π g) = 6 :=
    ord_eq_six (by rw [← map_pow, hg6, map_one]) hg2_ne1 hg3_ne1
  have hqh6 : orderOf (π h) = 6 :=
    ord_eq_six (by rw [← map_pow, hh6, map_one]) hh2_ne1
      (by rw [← map_pow, ← hg3_eq_h3, map_pow]; exact hg3_ne1)
  have hnot_zpow : (π g) ^ 2 ∉ zpowers ((π h) ^ 2) := by
    intro hmem
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hord_h2 : orderOf ((π h) ^ 2) = 3 := by
      rw [orderOf_pow_eq_div hqh6 (by decide) (by decide)]
    have hnn : 0 ≤ t % 3 := Int.emod_nonneg t (by decide)
    have hmod : ((π h) ^ 2) ^ t = ((π h) ^ 2) ^ (t % 3).toNat := by
      have hdiv : 3 * (t / 3) + t % 3 = t := Int.mul_ediv_add_emod t 3
      have h3z : ((π h) ^ 2) ^ (3 : ℤ) = 1 := by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, ← hord_h2, pow_orderOf_eq_one]
      calc ((π h) ^ 2) ^ t
          = ((π h) ^ 2) ^ (3 * (t / 3) + t % 3) := by rw [hdiv]
        _ = (((π h) ^ 2) ^ (3 : ℤ)) ^ (t / 3) * ((π h) ^ 2) ^ (t % 3) := by
            rw [_root_.zpow_add, _root_.zpow_mul]
        _ = ((π h) ^ 2) ^ (t % 3) := by rw [h3z, _root_.one_zpow, one_mul]
        _ = ((π h) ^ 2) ^ (t % 3).toNat := by
            conv_lhs => rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
    rw [hmod] at ht
    have hlt3 : (t % 3).toNat < 3 := by
      have := Int.emod_lt_of_pos t (by decide : (0 : ℤ) < 3)
      omega
    interval_cases r' : (t % 3).toNat
    · simp only [pow_zero] at ht
      exact hg2_ne1 ht.symm
    · have heq : π (g ^ 2 * h ^ 4) = 1 := by
        rw [map_mul, map_pow, map_pow, ← ht, pow_one, ← pow_add, ← map_pow, hh6, map_one]
      exact hnot_cent_J (g ^ 2 * h ^ 4) (g4 ^ 2 * h4 ^ 4)
        (by rw [Submonoid.coe_mul, hpow_embed g g4 rfl 2, hpow_embed h h4 rfl 4, hembed_mul])
        ⟨1, 1, by decide⟩ heq
    · have heq : π (g ^ 2 * h ^ 2) = 1 := by
        rw [map_mul, map_pow, map_pow, ← ht, ← pow_mul, ← pow_add, ← map_pow, hh6, map_one]
      exact hnot_cent_J (g ^ 2 * h ^ 2) (g4 ^ 2 * h4 ^ 2)
        (by rw [Submonoid.coe_mul, hpow_embed g g4 rfl 2, hpow_embed h h4 rfl 2, hembed_mul])
        ⟨0, 1, by decide⟩ heq
  exact thm_3_1.mpr ⟨π g, π h, 2, 3, 3, Nat.prime_two, by decide, by decide, by decide,
    hqg6, hqh6, by rw [← map_pow, ← map_pow, hg3_eq_h3], fun _ ↦ hnot_zpow⟩

/-- **Theorem 5.6 and Section 5.3 (general central quotient)**: for every `m ≥ 2`, every finite
field `F`, and every central subgroup `Z ≤ center Sp(2m, F)`, the quotient `Sp(2m, F) ⧸ Z` is not
a power-cograph group. -/
theorem not_isPCG_psp_of_two_le_quotient {m : ℕ} (hm : 2 ≤ m) {F : Type*} [Field F] [Finite F]
    (Z : Subgroup (Matrix.symplecticGroup (Fin m) F)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (Matrix.symplecticGroup (Fin m) F)) :
    ¬ IsPCG (Matrix.symplecticGroup (Fin m) F ⧸ Z) := by
  by_cases h2 : (2 : F) = 0
  · exact not_isPCG_sp_char2 hm h2 Z hZ
  · exact not_isPCG_sp_odd hm h2 Z hZ

/-- **Section 5.3 (`PSp(2m, F)` for `m ≥ 2`)**: for every `m ≥ 2` and every finite field `F`,
`PSp(2m, F)` is not a power-cograph group. -/
theorem not_isPCG_psp_of_two_le {m : ℕ} (hm : 2 ≤ m) {F : Type*} [Field F] [Finite F] :
    ¬ IsPCG (ProjectiveSymplecticGroup m F) :=
  not_isPCG_psp_of_two_le_quotient hm _ le_rfl

/-- **Theorem 5.6 (`PSp(4, F)`)**: for every finite field `F`, `PSp(4, F)` is not a power-cograph
group. -/
theorem thm_5_6 {F : Type*} [Field F] [Finite F] :
    ¬ IsPCG (ProjectiveSymplecticGroup 2 F) :=
  not_isPCG_psp_of_two_le (by decide)

end Symplectic

section HigherRankSL

/-- **Section 5.3 (`PSL(n, F)` for `n ≥ 4`, general central quotient)**: for every `n ≥ 4`, every
finite field `F`, and every central subgroup `Z ≤ center SL(n, F)`, the quotient `SL(n, F) ⧸ Z` is
not a power-cograph group. -/
theorem not_isPCG_psl_of_four_le_quotient {n : ℕ} (hn : 4 ≤ n) {F : Type*} [Field F] [Finite F]
    (Z : Subgroup (Matrix.SpecialLinearGroup (Fin n) F)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)) :
    ¬ IsPCG (Matrix.SpecialLinearGroup (Fin n) F ⧸ Z) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h03 : i0 ≠ i3 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i3] at this; omega
  have h12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have h13 : i1 ≠ i3 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i3] at this; omega
  have h23 : i2 ≠ i3 := fun h ↦ by have := congrArg Fin.val h; dsimp [i2, i3] at this; omega
  by_cases h2 : (2 : F) = 0
  · have hchar2 : CharP F 2 := by
      have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h2
      have hrc : ringChar F = 2 :=
        (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left CharP.ringChar_ne_one
      exact hrc ▸ ringChar.charP F
    let idx : Fin 4 → Fin n := ![i0, i1, i2, i3]
    have hidx_inj : Function.Injective idx := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp [idx, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
          h12.symm, h13.symm, h23.symm] at hab ⊢
    let z2 : ZMod 2 →+* F := ZMod.castHom (by decide : 2 ∣ 2) F
    let embed (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) : Matrix (Fin n) (Fin n) F :=
      fun u v ↦
        if hu : ∃ a : Fin 4, idx a = u then
          if hv : ∃ b : Fin 4, idx b = v then z2 (A hu.choose hv.choose) else 0
        else if u = v then 1 else 0
    have hembed_idx : ∀ (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) (a b : Fin 4),
        embed A (idx a) (idx b) = z2 (A a b) := by
      intro A a b
      have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
      have hb : ∃ y : Fin 4, idx y = idx b := ⟨b, rfl⟩
      dsimp only [embed]
      simp only [ha, hb, ↓reduceDIte, hidx_inj ha.choose_spec, hidx_inj hb.choose_spec]
    have hembed_mul : ∀ A B : Matrix (Fin 4) (Fin 4) (ZMod 2),
        embed (A * B) = embed A * embed B := by
      intro A B
      ext u v
      rw [Matrix.mul_apply]
      by_cases hu : ∃ a : Fin 4, idx a = u
      · obtain ⟨a, rfl⟩ := hu
        have hsum : ∑ l : Fin n, embed A (idx a) l * embed B l v =
            ∑ c : Fin 4, embed A (idx a) (idx c) * embed B (idx c) v := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
          · exact Finset.sum_image (fun _ _ _ _ h ↦ hidx_inj h)
          · intro l _ hl
            have hnone : ¬ ∃ c : Fin 4, idx c = l := fun ⟨c, hc⟩ ↦
              hl (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
            have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
            dsimp only [embed]
            simp only [ha, hnone, ↓reduceDIte, zero_mul]
        rw [hsum]
        by_cases hv : ∃ b : Fin 4, idx b = v
        · obtain ⟨b, rfl⟩ := hv
          rw [hembed_idx]
          simp_rw [hembed_idx, Matrix.mul_apply, map_sum, map_mul]
        · dsimp only [embed]
          have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
          simp only [ha, hv, ↓reduceDIte]
          symm
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hc : ∃ x : Fin 4, idx x = idx c := ⟨c, rfl⟩
          simp only [hc, ↓reduceDIte, mul_zero]
      · rw [Finset.sum_eq_single u (fun l _ hlu ↦ by
          dsimp only [embed]; simp only [hu, hlu.symm, ↓reduceDIte, ↓reduceIte, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        dsimp only [embed]
        simp only [hu, ↓reduceDIte, ↓reduceIte, one_mul]
    have hembed_one : embed 1 = 1 := by
      ext u v
      by_cases hu : ∃ a : Fin 4, idx a = u
      · obtain ⟨a, rfl⟩ := hu
        by_cases hv : ∃ b : Fin 4, idx b = v
        · obtain ⟨b, rfl⟩ := hv
          rw [hembed_idx, Matrix.one_apply, Matrix.one_apply]
          by_cases hab : a = b <;> simp [hab, hidx_inj.eq_iff]
        · dsimp only [embed]
          have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
          have hne : idx a ≠ v := fun h ↦ hv ⟨a, h⟩
          simp only [ha, hv, Matrix.one_apply, hne, ↓reduceDIte, ↓reduceIte]
      · dsimp only [embed]
        simp only [hu, Matrix.one_apply, ↓reduceDIte]
    have hembed_tv : ∀ a b : Fin 4, a ≠ b →
        embed (Matrix.transvection a b (1 : ZMod 2)) =
          Matrix.transvection (idx a) (idx b) (1 : F) := by
      intro a b hab
      ext u v
      by_cases hu : ∃ x : Fin 4, idx x = u
      · obtain ⟨x, rfl⟩ := hu
        by_cases hv : ∃ y : Fin 4, idx y = v
        · obtain ⟨y, rfl⟩ := hv
          rw [hembed_idx]
          unfold Matrix.transvection
          simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply, map_add,
            hidx_inj.eq_iff]
          split_ifs <;> simp
        · unfold Matrix.transvection
          dsimp only [embed]
          have hx : ∃ t : Fin 4, idx t = idx x := ⟨x, rfl⟩
          have hne1 : idx x ≠ v := fun h ↦ hv ⟨x, h⟩
          have hne2 : ¬ (idx a = idx x ∧ idx b = v) := fun ⟨_, h⟩ ↦ hv ⟨b, h⟩
          simp only [hx, hv, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply,
            hne1, hne2, ↓reduceDIte, ↓reduceIte, add_zero]
      · unfold Matrix.transvection
        dsimp only [embed]
        have hne : ¬ (idx a = u ∧ idx b = v) := fun ⟨h, _⟩ ↦ hu ⟨a, h⟩
        simp only [hu, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply, hne,
          ↓reduceDIte, ↓reduceIte, add_zero]
    let g4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 0, 0, 1; 0, 1, 1, 0; 0, 0, 1, 0; 1, 0, 0, 0]
    let h4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 0, 1, 1; 1, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0]
    let q4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
    have hg4_fac : g4 = Matrix.transvection (3 : Fin 4) 0 1 *
        Matrix.transvection (0 : Fin 4) 3 1 * Matrix.transvection (1 : Fin 4) 2 1 := by decide
    have hh4_fac : h4 = Matrix.transvection (0 : Fin 4) 2 1 *
        Matrix.transvection (1 : Fin 4) 3 1 * Matrix.transvection (3 : Fin 4) 0 1 *
        Matrix.transvection (0 : Fin 4) 3 1 := by decide
    have hq4_fac : q4 = Matrix.transvection (0 : Fin 4) 3 1 *
        Matrix.transvection (3 : Fin 4) 0 1 * Matrix.transvection (0 : Fin 4) 3 1 *
        Matrix.transvection (1 : Fin 4) 2 1 * Matrix.transvection (2 : Fin 4) 1 1 *
        Matrix.transvection (1 : Fin 4) 2 1 := by decide
    have hg_det : (embed g4).det = 1 := by
      rw [hg4_fac, hembed_mul, hembed_mul, Matrix.det_mul, Matrix.det_mul,
        hembed_tv _ _ (by decide), hembed_tv _ _ (by decide), hembed_tv _ _ (by decide),
        Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
        Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
        Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)), mul_one, mul_one]
    have hh_det : (embed h4).det = 1 := by
      rw [hh4_fac, hembed_mul, hembed_mul, hembed_mul, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_mul, hembed_tv _ _ (by decide), hembed_tv _ _ (by decide),
        hembed_tv _ _ (by decide), hembed_tv _ _ (by decide),
        Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
        Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
        Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
        Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
        mul_one, mul_one, mul_one]
    have hq_det : (embed q4).det = 1 := by
      rw [hq4_fac, hembed_mul, hembed_mul, hembed_mul, hembed_mul, hembed_mul,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
        hembed_tv _ _ (by decide), hembed_tv _ _ (by decide), hembed_tv _ _ (by decide),
        hembed_tv _ _ (by decide),
        Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
        Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
        Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
        Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
        mul_one, mul_one, mul_one, mul_one, mul_one]
    let g : SL(n, F) := ⟨embed g4, hg_det⟩
    let h : SL(n, F) := ⟨embed h4, hh_det⟩
    let qM : SL(n, F) := ⟨embed q4, hq_det⟩
    have hpow_embed : ∀ (x : SL(n, F)) (A : Matrix (Fin 4) (Fin 4) (ZMod 2)),
        ((x : Matrix (Fin n) (Fin n) F) = embed A) →
        ∀ k : ℕ, ((x ^ k : SL(n, F)) : Matrix (Fin n) (Fin n) F) = embed (A ^ k) := by
      intro x A hx k
      induction k with
      | zero => simpa using hembed_one.symm
      | succ k ih =>
        rw [pow_succ, pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hx, hembed_mul]
    have hg6 : g ^ 6 = 1 := by
      apply Subtype.ext
      rw [hpow_embed g g4 rfl 6, show g4 ^ 6 = 1 from by decide, hembed_one]; rfl
    have hh6 : h ^ 6 = 1 := by
      apply Subtype.ext
      rw [hpow_embed h h4 rfl 6, show h4 ^ 6 = 1 from by decide, hembed_one]; rfl
    have hg3_eq_h3 : g ^ 3 = h ^ 3 := by
      apply Subtype.ext
      rw [hpow_embed g g4 rfl 3, hpow_embed h h4 rfl 3, show g4 ^ 3 = h4 ^ 3 from by decide]
    let π := QuotientGroup.mk' Z
    have hz2_dich : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have hnot_cent : ∀ (x y : SL(n, F)) (A B : Matrix (Fin 4) (Fin 4) (ZMod 2)),
        ((x : Matrix (Fin n) (Fin n) F) = embed A) →
        ((y : Matrix (Fin n) (Fin n) F) = embed B) →
        (∃ a b : Fin 4, (A * B) a b ≠ (B * A) a b) → π x ≠ 1 := by
      intro x y A B hx hy ⟨a, b, hab⟩ h1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
      refine not_mem_central_of_not_comm Z hZ (y := y) ?_ h1
      intro hcomm
      have hij := congrArg (fun u : SL(n, F) ↦
        ((u : Matrix (Fin n) (Fin n) F) (idx a) (idx b))) hcomm
      simp only [Matrix.SpecialLinearGroup.coe_mul, hx, hy, ← hembed_mul, hembed_idx] at hij
      apply hab
      rcases hz2_dich ((A * B) a b) with h1' | h1' <;>
        rcases hz2_dich ((B * A) a b) with h2' | h2'
      · rw [h1', h2']
      · rw [h1', h2', map_zero, map_one] at hij; exact absurd hij zero_ne_one
      · rw [h1', h2', map_one, map_zero] at hij; exact absurd hij one_ne_zero
      · rw [h1', h2']
    have hg3_ne1 : (π g) ^ 3 ≠ 1 := by
      rw [← map_pow]
      exact hnot_cent (g ^ 3) qM (g4 ^ 3) q4 (hpow_embed g g4 rfl 3) rfl ⟨1, 1, by decide⟩
    have hg2_ne1 : (π g) ^ 2 ≠ 1 := by
      rw [← map_pow]
      exact hnot_cent (g ^ 2) h (g4 ^ 2) h4 (hpow_embed g g4 rfl 2) rfl ⟨0, 2, by decide⟩
    have hh2_ne1 : (π h) ^ 2 ≠ 1 := by
      rw [← map_pow]
      exact hnot_cent (h ^ 2) g (h4 ^ 2) g4 (hpow_embed h h4 rfl 2) rfl ⟨0, 2, by decide⟩
    have hqg6 : orderOf (π g) = 6 :=
      ord_eq_six (by rw [← map_pow, hg6, map_one]) hg2_ne1 hg3_ne1
    have hqh6 : orderOf (π h) = 6 :=
      ord_eq_six (by rw [← map_pow, hh6, map_one]) hh2_ne1
        (by rw [← map_pow, ← hg3_eq_h3, map_pow]; exact hg3_ne1)
    have hnot_zpow : (π g) ^ 2 ∉ zpowers ((π h) ^ 2) := by
      intro hmem
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hord_h2 : orderOf ((π h) ^ 2) = 3 := by
        rw [orderOf_pow_eq_div hqh6 (by decide) (by decide)]
      have hnn : 0 ≤ t % 3 := Int.emod_nonneg t (by decide)
      have hmod : ((π h) ^ 2) ^ t = ((π h) ^ 2) ^ (t % 3).toNat := by
        have hdiv : 3 * (t / 3) + t % 3 = t := Int.mul_ediv_add_emod t 3
        have h3z : ((π h) ^ 2) ^ (3 : ℤ) = 1 := by
          rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, ← hord_h2, pow_orderOf_eq_one]
        calc ((π h) ^ 2) ^ t
            = ((π h) ^ 2) ^ (3 * (t / 3) + t % 3) := by rw [hdiv]
          _ = (((π h) ^ 2) ^ (3 : ℤ)) ^ (t / 3) * ((π h) ^ 2) ^ (t % 3) := by
              rw [_root_.zpow_add, _root_.zpow_mul]
          _ = ((π h) ^ 2) ^ (t % 3) := by rw [h3z, _root_.one_zpow, one_mul]
          _ = ((π h) ^ 2) ^ (t % 3).toNat := by
              conv_lhs => rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
      rw [hmod] at ht
      have hlt3 : (t % 3).toNat < 3 := by
        have := Int.emod_lt_of_pos t (by decide : (0 : ℤ) < 3)
        omega
      interval_cases r' : (t % 3).toNat
      · simp only [pow_zero] at ht
        exact hg2_ne1 ht.symm
      · have heq : π (g ^ 2 * h ^ 4) = 1 := by
          rw [map_mul, map_pow, map_pow, ← ht, pow_one, ← pow_add, ← map_pow, hh6, map_one]
        exact hnot_cent (g ^ 2 * h ^ 4) qM (g4 ^ 2 * h4 ^ 4) q4
          (by rw [Matrix.SpecialLinearGroup.coe_mul, hpow_embed g g4 rfl 2,
            hpow_embed h h4 rfl 4, hembed_mul]) rfl ⟨1, 1, by decide⟩ heq
      · have heq : π (g ^ 2 * h ^ 2) = 1 := by
          rw [map_mul, map_pow, map_pow, ← ht, ← pow_mul, ← pow_add, ← map_pow, hh6, map_one]
        exact hnot_cent (g ^ 2 * h ^ 2) qM (g4 ^ 2 * h4 ^ 2) q4
          (by rw [Matrix.SpecialLinearGroup.coe_mul, hpow_embed g g4 rfl 2,
            hpow_embed h h4 rfl 2, hembed_mul]) rfl ⟨0, 1, by decide⟩ heq
    exact thm_3_1.mpr ⟨π g, π h, 2, 3, 3, Nat.prime_two, by decide, by decide, by decide,
      hqg6, hqh6, by rw [← map_pow, ← map_pow, hg3_eq_h3], fun _ ↦ hnot_zpow⟩
  · let mkM (a b c d : F) : Matrix (Fin n) (Fin n) F :=
      Matrix.of fun x y ↦
        if x = i0 ∧ y = i0 then a
        else if x = i0 ∧ y = i1 then b
        else if x = i1 ∧ y = i0 then c
        else if x = i1 ∧ y = i1 then d
        else if x = y then 1 else 0
    have hmkM_mul : ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : F,
        mkM a₁ b₁ c₁ d₁ * mkM a₂ b₂ c₂ d₂ =
          mkM (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
              (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
      intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
      ext x y
      rw [Matrix.mul_apply]
      by_cases hx0 : x = i0
      · subst hx0
        rw [Finset.sum_eq_add i0 i1 h01
          (fun l _ ⟨hl0, hl1⟩ ↦ by simp [mkM, hl0, hl1, Ne.symm hl0])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hy0 : y = i0
        · subst hy0; simp [mkM, h01, h01.symm]
        · by_cases hy1 : y = i1
          · subst hy1; simp [mkM, h01.symm]
          · simp [mkM, h01, h01.symm, hy0, hy1, Ne.symm hy0, Ne.symm hy1]
      · by_cases hx1 : x = i1
        · subst hx1
          rw [Finset.sum_eq_add i0 i1 h01
            (fun l _ ⟨hl0, hl1⟩ ↦ by simp [mkM, h01.symm, hl0, hl1, Ne.symm hl1])
            (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
          by_cases hy0 : y = i0
          · subst hy0; simp [mkM, h01, h01.symm]
          · by_cases hy1 : y = i1
            · subst hy1; simp [mkM, h01, h01.symm]
            · simp [mkM, h01, h01.symm, hy0, hy1, Ne.symm hy0, Ne.symm hy1]
        · rw [Finset.sum_eq_single x
            (fun l _ hlx ↦ by simp [mkM, hx0, hx1, Ne.symm hlx])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [mkM, hx0, hx1]
    have hmkM_one : mkM 1 0 0 1 = 1 := by
      ext x y
      by_cases hx0 : x = i0
      · subst hx0
        by_cases hy0 : y = i0
        · subst hy0; simp [mkM]
        · by_cases hy1 : y = i1
          · subst hy1; simp [mkM, h01, h01.symm]
          · simp [mkM, Matrix.one_apply, hy0, hy1]
      · by_cases hx1 : x = i1
        · subst hx1
          by_cases hy0 : y = i0
          · subst hy0; simp [mkM, h01, h01.symm]
          · by_cases hy1 : y = i1
            · subst hy1; simp [mkM, h01.symm]
            · simp [mkM, Matrix.one_apply, hy0, hy1]
        · simp [mkM, Matrix.one_apply, hx0, hx1]
    have htv1 : ∀ c : F, mkM 1 c 0 1 = Matrix.transvection i0 i1 c := by
      intro c; ext x y
      simp only [mkM, Matrix.of_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
        Matrix.single]
      by_cases hx0 : x = i0
      · subst hx0
        by_cases hy0 : y = i0
        · subst hy0; simp [h01.symm]
        · by_cases hy1 : y = i1
          · subst hy1; simp [h01, h01.symm]
          · simp [h01, hy0, hy1, Ne.symm hy0, Ne.symm hy1]
      · by_cases hx1 : x = i1
        · subst hx1
          by_cases hy0 : y = i0
          · subst hy0; simp [h01, h01.symm]
          · by_cases hy1 : y = i1
            · subst hy1; simp [h01, h01.symm]
            · simp [h01.symm, hy0, hy1, Ne.symm hy1]
        · simp [hx0, hx1, Ne.symm hx0]
    have htv2 : ∀ c : F, mkM 1 0 c 1 = Matrix.transvection i1 i0 c := by
      intro c; ext x y
      simp only [mkM, Matrix.of_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
        Matrix.single]
      by_cases hx0 : x = i0
      · subst hx0
        by_cases hy0 : y = i0
        · subst hy0; simp [h01.symm]
        · by_cases hy1 : y = i1
          · subst hy1; simp [h01, h01.symm]
          · simp [h01, hy0, hy1, Ne.symm hy0]
      · by_cases hx1 : x = i1
        · subst hx1
          by_cases hy0 : y = i0
          · subst hy0; simp [h01, h01.symm]
          · by_cases hy1 : y = i1
            · subst hy1; simp [h01, h01.symm]
            · simp [h01.symm, hy0, hy1, Ne.symm hy0, Ne.symm hy1]
        · simp [hx0, hx1, Ne.symm hx1]
    have hh_det : (mkM 0 (-1) 1 1).det = 1 := by
      have hfac : mkM 0 (-1) 1 1 = mkM 1 (-1) 0 1 * mkM 1 0 1 1 := by
        rw [hmkM_mul]; ring_nf
      rw [hfac, Matrix.det_mul, htv1, htv2, Matrix.det_transvection_of_ne i0 i1 h01,
        Matrix.det_transvection_of_ne i1 i0 h01.symm, mul_one]
    have hg_det : (mkM 0 (-1) 1 0).det = 1 := by
      have hfac : mkM 0 (-1) 1 0 = mkM 0 (-1) 1 1 * mkM 1 (-1) 0 1 := by
        rw [hmkM_mul]; ring_nf
      rw [hfac, Matrix.det_mul, hh_det, htv1, Matrix.det_transvection_of_ne i0 i1 h01, mul_one]
    let g : SL(n, F) := ⟨mkM 0 (-1) 1 0, hg_det⟩
    let h : SL(n, F) := ⟨mkM 0 (-1) 1 1, hh_det⟩
    let t : SL(n, F) := ⟨Matrix.transvection i0 i2 1, Matrix.det_transvection_of_ne i0 i2 h02 1⟩
    have hg2_val : ((g ^ 2 : SL(n, F)) : Matrix (Fin n) (Fin n) F) = mkM (-1) 0 0 (-1) := by
      rw [sq, Matrix.SpecialLinearGroup.coe_mul]
      change mkM 0 (-1) 1 0 * mkM 0 (-1) 1 0 = _; rw [hmkM_mul]; ring_nf
    have hg4 : g ^ 4 = 1 := by
      have h4 : g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
      rw [h4, sq]
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, hg2_val, hmkM_mul]
      change mkM _ _ _ _ = 1
      simpa using hmkM_one
    have hh2_val : ((h ^ 2 : SL(n, F)) : Matrix (Fin n) (Fin n) F) = mkM (-1) (-1) 1 0 := by
      rw [sq, Matrix.SpecialLinearGroup.coe_mul]
      change mkM 0 (-1) 1 1 * mkM 0 (-1) 1 1 = _; rw [hmkM_mul]; ring_nf
    have hh3 : h ^ 3 = g ^ 2 := by
      have h3 : h ^ 3 = h ^ 2 * h := by rw [← pow_succ]
      rw [h3]
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, hh2_val, hg2_val]
      change mkM (-1) (-1) 1 0 * mkM 0 (-1) 1 1 = _; rw [hmkM_mul]; ring_nf
    have hh6 : h ^ 6 = 1 := by
      have h6 : h ^ 6 = (h ^ 3) ^ 2 := by rw [← pow_mul]
      have h4 : g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
      rw [h6, hh3, ← h4, hg4]
    let π := QuotientGroup.mk' Z
    have hg2_ne1 : (π g) ^ 2 ≠ 1 := by
      rw [ne_eq, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      refine not_mem_central_of_not_comm Z hZ (y := t) fun hcomm ↦ ?_
      have h02' := congrArg (fun x : SL(n, F) ↦ ((x : Matrix (Fin n) (Fin n) F) i0 i2)) hcomm
      simp only [Matrix.SpecialLinearGroup.coe_mul, hg2_val] at h02'
      change (mkM (-1) 0 0 (-1) * Matrix.transvection i0 i2 (1 : F)) i0 i2 =
        (Matrix.transvection i0 i2 (1 : F) * mkM (-1) 0 0 (-1)) i0 i2 at h02'
      rw [Matrix.mul_apply, Matrix.mul_apply] at h02'
      rw [Finset.sum_eq_single i0 (fun l _ hl ↦ by simp [mkM, h01, hl, Ne.symm hl])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single i2 (fun l _ hl ↦ by
          simp [mkM, h02.symm, h12.symm, hl])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at h02'
      have h02'' : (-1 : F) = 1 := by
        simpa [mkM, Matrix.transvection, Matrix.single, h01, h02, h02.symm, h12.symm] using h02'
      exact h2 (by linear_combination -h02'')
    have hh2_ne1 : (π h) ^ 2 ≠ 1 := by
      rw [ne_eq, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      refine not_mem_central_of_not_comm Z hZ (y := g) fun hcomm ↦ ?_
      have h01' := congrArg (fun x : SL(n, F) ↦ ((x : Matrix (Fin n) (Fin n) F) i0 i1)) hcomm
      simp only [Matrix.SpecialLinearGroup.coe_mul, hh2_val] at h01'
      change (mkM (-1) (-1) 1 0 * mkM 0 (-1) 1 0) i0 i1 =
        (mkM 0 (-1) 1 0 * mkM (-1) (-1) 1 0) i0 i1 at h01'
      rw [hmkM_mul, hmkM_mul] at h01'
      simp [mkM, h01.symm] at h01'
    have hqg4 : orderOf (π g) = 4 :=
      ord_eq_four (by rw [← map_pow, hg4, map_one]) hg2_ne1
    have hqh6 : orderOf (π h) = 6 :=
      ord_eq_six (by rw [← map_pow, hh6, map_one]) hh2_ne1
        (by rw [← map_pow, hh3, map_pow]; exact hg2_ne1)
    exact not_isPCG_of_four_six_eq hqg4 hqh6 (by rw [← map_pow, ← map_pow, hh3])

/-- **Section 5.3 (`PSL(n, F)` for `n ≥ 4`)**: for every `n ≥ 4` and every finite field `F`,
`PSL(n, F)` is not a power-cograph group. -/
theorem not_isPCG_psl_of_four_le {n : ℕ} (hn : 4 ≤ n) {F : Type*} [Field F] [Finite F] :
    ¬ IsPCG (Matrix.ProjectiveSpecialLinearGroup (Fin n) F) :=
  not_isPCG_psl_of_four_le_quotient hn _ le_rfl

end HigherRankSL

end Papers.arxiv_2106_14217
