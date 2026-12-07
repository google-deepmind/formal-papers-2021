module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Simion Breaz and Yiqiang Zhou,
"When is every non central-unit a sum of two nilpotents?", arXiv:2101.05449 (v3),
https://arxiv.org/abs/2101.05449. Original paper copyright (c) 2021 Simion Breaz and
Yiqiang Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.RingTheory.SimpleRing.Corner
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2101_05449.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Non-Commutative Simple Rings with the `2`-Nil-Sum Property and Matrix Counterexamples

This module constructs a non-commutative simple unital ring satisfying the `2`-nil-sum property,
proves that full matrix rings of size `n ≥ 2` over nontrivial commutative rings fail the
`2`-nil-sum property, and records the `2 × 2` real quaternion nilpotent matrix witness showing that
traces of nilpotent matrices over division rings need neither vanish nor remain invariant under
similarity:

* **Fillmore's zero-diagonal similarity theorem and `2`-nilgood trace-zero matrices**: over any
  ring, every hollow square matrix (`∀ i, A i i = 0`) splits into strictly upper- and strictly
  lower-triangular nilpotent summands
  (`Papers.arxiv_2101_05449.isTwoNilgoodElem_of_diag_eq_zero`).
  Over any field `F` and size `2 ≤ n`, every non-scalar matrix `A : Matrix (Fin n) (Fin n) F` of
  trace `0` is similar to a hollow matrix
  (`Papers.arxiv_2101_05449.exists_units_conj_diag_eq_zero`) and is therefore `2`-nilgood
  (`Papers.arxiv_2101_05449.isTwoNilgoodElem_of_trace_eq_zero`).
* **Dyadic matrix colimit over `ZMod 2`**: the directed colimit
  `Papers.arxiv_2101_05449.DyadicF2DirectLimit` of `2^n × 2^n` matrix rings over `ZMod 2` along
  block-diagonal doubling homomorphisms `Papers.arxiv_2101_05449.dyadicMatrixF2Hom`
  (`A ↦ diag(A, A)`) is a non-commutative simple unital ring satisfying
  `Papers.arxiv_2101_05449.HasTwoNilSum`
  (`Papers.arxiv_2101_05449.exists_isSimpleRing_hasTwoNilSum_not_mul_comm`).
* **Failure of `Papers.arxiv_2101_05449.HasTwoNilSum` on matrix rings over commutative rings and
  quaternion witness**: over any commutative ring `R`, `2`-nilgood matrices have nilpotent trace
  (`Papers.arxiv_2101_05449.isNilpotent_trace_of_isTwoNilgoodElem`), so `Matrix (Fin n) (Fin n) R`
  fails `Papers.arxiv_2101_05449.HasTwoNilSum` whenever `[Nontrivial R]` and `2 ≤ n`
  (`Papers.arxiv_2101_05449.not_hasTwoNilSum_of_commRing`,
  `Papers.arxiv_2101_05449.not_hasTwoNilSum_of_field`). Over `Quaternion ℝ`,
  `Papers.arxiv_2101_05449.quaternionNilpotentMatrix` satisfies `A ^ 2 = 0` and
  `Matrix.trace A ≠ 0` while shear conjugation sends `A` to a strictly upper-triangular trace-zero
  matrix (`Papers.arxiv_2101_05449.quaternionShear_conj_quaternionNilpotentMatrix`).

## Main declarations

* `Papers.arxiv_2101_05449.isTwoNilgoodElem_of_diag_eq_zero`,
  `Papers.arxiv_2101_05449.exists_units_conj_diag_eq_zero`,
  `Papers.arxiv_2101_05449.isTwoNilgoodElem_of_trace_eq_zero`: hollow matrices are `2`-nilgood,
  Fillmore's zero-diagonal similarity theorem, and `2`-nilgoodness of non-scalar trace-zero
  matrices over fields.
* `Papers.arxiv_2101_05449.dyadicMatrixF2Hom`,
  `Papers.arxiv_2101_05449.DyadicF2DirectLimit`,
  `Papers.arxiv_2101_05449.instIsSimpleRingDyadicF2DirectLimit`,
  `Papers.arxiv_2101_05449.hasTwoNilSum_dyadicF2DirectLimit`,
  `Papers.arxiv_2101_05449.not_mul_comm_dyadicF2DirectLimit`,
  `Papers.arxiv_2101_05449.exists_isSimpleRing_hasTwoNilSum_not_mul_comm`: the non-commutative
  simple unital ring $\varinjlim_n M_{2^n}(\mathbb{F}_2)$ satisfying the `2`-nil-sum property.
* `Papers.arxiv_2101_05449.isNilpotent_trace_of_isTwoNilgoodElem`,
  `Papers.arxiv_2101_05449.not_hasTwoNilSum_of_commRing`,
  `Papers.arxiv_2101_05449.not_hasTwoNilSum_of_field`: trace nilpotency of `2`-nilgood matrices
  and failure of `Papers.arxiv_2101_05449.HasTwoNilSum` for `n × n` matrices (`n ≥ 2`) over
  nontrivial commutative rings and fields.
* `Papers.arxiv_2101_05449.quaternionNilpotentMatrix`,
  `Papers.arxiv_2101_05449.quaternionShearMatrix`,
  `Papers.arxiv_2101_05449.quaternionShearInvMatrix`,
  `Papers.arxiv_2101_05449.quaternionNilpotentMatrix_sq`,
  `Papers.arxiv_2101_05449.trace_quaternionNilpotentMatrix_ne_zero`,
  `Papers.arxiv_2101_05449.quaternionShear_conj_quaternionNilpotentMatrix`: square-zero `2 × 2`
  real quaternion matrix with nonzero trace conjugate to a hollow strictly upper-triangular
  matrix.

## Source correspondence

* `main.tex`, Section 3 (lines 208--230):
  * `` (lines 208--217) and cited result of Breaz--C\u{a}lug\u{a}reanu:
    `Papers.arxiv_2101_05449.isTwoNilgoodElem_of_diag_eq_zero`,
    `Papers.arxiv_2101_05449.exists_units_conj_diag_eq_zero`,
    `Papers.arxiv_2101_05449.isTwoNilgoodElem_of_trace_eq_zero`,
    `Papers.arxiv_2101_05449.dyadicMatrixF2Hom`,
    `Papers.arxiv_2101_05449.DyadicF2DirectLimit`,
    `Papers.arxiv_2101_05449.instIsSimpleRingDyadicF2DirectLimit`,
    `Papers.arxiv_2101_05449.hasTwoNilSum_dyadicF2DirectLimit`,
    `Papers.arxiv_2101_05449.not_mul_comm_dyadicF2DirectLimit`,
    `Papers.arxiv_2101_05449.exists_isSimpleRing_hasTwoNilSum_not_mul_comm`.
  * Unlabelled matrix example over fields and commutative rings (lines 221--223):
    `Papers.arxiv_2101_05449.isNilpotent_trace_of_isTwoNilgoodElem`,
    `Papers.arxiv_2101_05449.not_hasTwoNilSum_of_commRing`,
    `Papers.arxiv_2101_05449.not_hasTwoNilSum_of_field` (using
    `Matrix.isNilpotent_trace_of_isNilpotent` from Mathlib).
  * Quaternion `2 × 2` nilpotent matrix remark (lines 225--229):
    `Papers.arxiv_2101_05449.quaternionNilpotentMatrix`,
    `Papers.arxiv_2101_05449.quaternionShearMatrix`,
    `Papers.arxiv_2101_05449.quaternionShearInvMatrix`,
    `Papers.arxiv_2101_05449.quaternionNilpotentMatrix_sq`,
    `Papers.arxiv_2101_05449.trace_quaternionNilpotentMatrix_ne_zero`,
    `Papers.arxiv_2101_05449.quaternionShear_conj_quaternionNilpotentMatrix`.

## Implementation notes

* In Section 3 (lines 221--223), `Papers.arxiv_2101_05449.not_hasTwoNilSum_of_commRing` includes
  `[Nontrivial R]` to make explicit the standard nonzero-ring convention on the base commutative
  ring `R`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05449

/-! ### Fillmore's zero-diagonal similarity theorem and `2`-nilgood trace-zero matrices -/

section ZeroDiagonalSimilarity

private lemma pow_strictLower_apply_eq_zero {R : Type*} [Ring R] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) R} (hL : ∀ i j : Fin n, i ≤ j → L i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), i.1 < j.1 + k → (L ^ k) i j = 0
  | 0, i, j, hij => by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [Matrix.one_apply_ne hne]
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrj : r ≤ j
    · rw [hL r j hrj, mul_zero]
    · have hik : i.1 < r.1 + k := by
        have hlt : j.1 < r.1 := Nat.lt_of_not_ge hrj
        omega
      rw [pow_strictLower_apply_eq_zero hL k i r hik, zero_mul]

/-- Every square matrix over a ring whose diagonal entries all vanish is `2`-nilgood, decomposing
into its strictly upper-triangular and strictly lower-triangular parts. -/
theorem isTwoNilgoodElem_of_diag_eq_zero {R : Type*} [Ring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hdiag : ∀ i : Fin n, A i i = 0) :
    IsTwoNilgoodElem A := by
  let U : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if i < j then A i j else 0
  let L : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if j < i then A i j else 0
  have hU : IsNilpotent U :=
    Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero
      (fun i j hji ↦ by
        change j < i at hji
        simp [U, not_lt_of_gt hji])
      (fun i ↦ by simp [U])
  have hL : IsNilpotent L :=
    ⟨n, Matrix.ext fun i j ↦ pow_strictLower_apply_eq_zero
      (fun r s hrs ↦ by simp [L, not_lt.mpr hrs]) n i j (by omega)⟩
  rw [isTwoNilgoodElem_iff]
  refine ⟨U, L, hU, hL, ?_⟩
  ext i j
  simp only [U, L, Matrix.add_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_left hij, ite_eq_right (not_lt_of_gt hij), add_zero]
  · rw [ite_eq_right (lt_irrefl i), add_zero, hdiag i]
  · rw [ite_eq_right (not_lt_of_gt hji), ite_eq_left hji, zero_add]

private lemma units_conj_pow {R : Type*} [Ring R] (U : Rˣ) (x : R) :
    ∀ k : ℕ, (U⁻¹.1 * x * U.1) ^ k = U⁻¹.1 * x ^ k * U.1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ, units_conj_pow U x k]
    simp [mul_assoc]

private def permUnit (R : Type*) [Ring R] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Matrix (Fin n) (Fin n) R)ˣ where
  val := Matrix.of fun i j ↦ (1 : Matrix (Fin n) (Fin n) R) (π i) j
  inv := Matrix.of fun i j ↦ (1 : Matrix (Fin n) (Fin n) R) (π.symm i) j
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (π i)]
    · simp [Matrix.one_apply]
    · intro k _ hk
      simp [Matrix.one_apply, hk.symm]
    · exact fun h ↦ absurd (Finset.mem_univ (π i)) h
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm i)]
    · simp [Matrix.one_apply]
    · intro k _ hk
      simp [Matrix.one_apply, hk.symm]
    · exact fun h ↦ absurd (Finset.mem_univ (π.symm i)) h

private lemma permUnit_conj_apply {R : Type*} [Ring R] {n : ℕ} (π : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((permUnit R π).1 * A * (permUnit R π)⁻¹.1) i j = A (π i) (π j) := by
  have hinv : (permUnit R π)⁻¹.1 =
      Matrix.of fun r s ↦ (1 : Matrix (Fin n) (Fin n) R) (π.symm r) s := rfl
  rw [hinv]
  simp only [permUnit, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (π j)]
  · rw [Finset.sum_eq_single (π i)]
    · simp [Matrix.one_apply]
    · intro k _ hk
      simp [hk.symm]
    · exact fun h ↦ absurd (Finset.mem_univ (π i)) h
  · intro k _ hk
    have hne : π.symm k ≠ j := fun h ↦ hk (by simpa using congrArg π h)
    simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ (π j)) h

private def transvectionUnit (R : Type*) [Ring R] {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : R) :
    (Matrix (Fin n) (Fin n) R)ˣ where
  val := 1 + Matrix.single i j c
  inv := 1 + Matrix.single i j (-c)
  val_inv := by
    have hmul :
        Matrix.single i j c * Matrix.single i j (-c) = (0 : Matrix (Fin n) (Fin n) R) := by
      simp [hij.symm]
    rw [add_mul, one_mul, mul_add, mul_one, hmul, add_zero, add_assoc, ← Matrix.single_add,
      neg_add_cancel, Matrix.single_zero, add_zero]
  inv_val := by
    have hmul :
        Matrix.single i j (-c) * Matrix.single i j c = (0 : Matrix (Fin n) (Fin n) R) := by
      simp [hij.symm]
    rw [add_mul, one_mul, mul_add, mul_one, hmul, add_zero, add_assoc, ← Matrix.single_add,
      add_neg_cancel, Matrix.single_zero, add_zero]

private lemma exists_units_conj_entry_one_zero_ne_zero {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) F} (hns : ¬ ∃ c : F, A = Matrix.scalar (Fin n) c) :
    ∃ U : (Matrix (Fin n) (Fin n) F)ˣ, (U.1 * A * U⁻¹.1) ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  by_cases hoff : ∃ r s : Fin n, r ≠ s ∧ A r s ≠ 0
  · obtain ⟨r, s, hrs, hArs⟩ := hoff
    let π₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ s
    have ht0 : π₁.symm r ≠ i₀ := by
      intro h
      apply hrs
      simpa [π₁] using congrArg π₁ h
    let π₂ : Equiv.Perm (Fin n) := Equiv.swap i₁ (π₁.symm r)
    have hπ₂0 : π₂ i₀ = i₀ := Equiv.swap_apply_of_ne_of_ne hi01 ht0.symm
    let π : Equiv.Perm (Fin n) := π₂.trans π₁
    have hπ0 : π i₀ = s := by
      change π₁ (π₂ i₀) = s
      rw [hπ₂0]
      exact Equiv.swap_apply_left i₀ s
    have hπ1 : π i₁ = r := by
      change π₁ (π₂ i₁) = r
      rw [Equiv.swap_apply_left]
      exact π₁.apply_symm_apply r
    refine ⟨permUnit F π, ?_⟩
    rw [permUnit_conj_apply]
    change A (π i₁) (π i₀) ≠ 0
    rwa [hπ1, hπ0]
  · push Not at hoff
    have hnd : ∃ k : Fin n, A k k ≠ A i₀ i₀ := by
      by_contra hall
      push Not at hall
      refine hns ⟨A i₀ i₀, ?_⟩
      ext r s
      by_cases hrs : r = s
      · subst hrs; simp [hall r]
      · simp [hoff r s hrs, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hrs]
    obtain ⟨k, hk⟩ := hnd
    have hk0 : k ≠ i₀ := fun h ↦ hk (by rw [h])
    let π : Equiv.Perm (Fin n) := Equiv.swap i₁ k
    have hπ0 : π i₀ = i₀ := Equiv.swap_apply_of_ne_of_ne hi01 hk0.symm
    have hπ1 : π i₁ = k := Equiv.swap_apply_left i₁ k
    let B := (permUnit F π).1 * A * (permUnit F π)⁻¹.1
    have hB_off : ∀ r s : Fin n, r ≠ s → B r s = 0 := by
      intro r s hrs
      dsimp only [B]
      rw [permUnit_conj_apply]
      exact hoff (π r) (π s) (π.injective.ne hrs)
    let T := transvectionUnit F hi01.symm 1
    refine ⟨T * permUnit F π, ?_⟩
    have hconj : (T * permUnit F π).1 * A * (T * permUnit F π)⁻¹.1 = T.1 * B * T⁻¹.1 := by
      simp [B, mul_assoc]
    rw [hconj]
    have hTval : T.1 = 1 + Matrix.single i₁ i₀ (1 : F) := rfl
    have hTinv : T⁻¹.1 = 1 + Matrix.single i₁ i₀ (-1 : F) := rfl
    change ((T.1 * B) * T⁻¹.1) i₁ i₀ ≠ 0
    rw [hTval, hTinv, add_mul, one_mul, mul_add, mul_one, Matrix.add_apply, Matrix.add_apply]
    have h1 : (Matrix.single i₁ i₀ (1 : F) * B) i₁ i₀ = B i₀ i₀ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
      · simp
      · intro m _ hm
        rw [Matrix.single_apply_of_col_ne _ _ hm.symm, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ i₀) h
    have h2 : ((B + Matrix.single i₁ i₀ (1 : F) * B) * Matrix.single i₁ i₀ (-1 : F)) i₁ i₀ =
        -(B i₁ i₁ + (Matrix.single i₁ i₀ (1 : F) * B) i₁ i₁) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
      · simp
      · intro m _ hm
        rw [Matrix.single_apply_of_row_ne hm.symm, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ i₁) h
    have h3 : (Matrix.single i₁ i₀ (1 : F) * B) i₁ i₁ = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
      · simp [hB_off i₀ i₁ hi01]
      · intro m _ hm
        rw [Matrix.single_apply_of_col_ne _ _ hm.symm, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ i₀) h
    change B i₁ i₀ + (Matrix.single i₁ i₀ (1 : F) * B) i₁ i₀ +
        ((B + Matrix.single i₁ i₀ (1 : F) * B) * Matrix.single i₁ i₀ (-1 : F)) i₁ i₀ ≠ 0
    rw [hB_off i₁ i₀ hi01.symm, zero_add, h1, h2, h3, add_zero]
    have hB00 : B i₀ i₀ = A i₀ i₀ := by
      dsimp only [B]
      rw [permUnit_conj_apply, hπ0]
    have hB11 : B i₁ i₁ = A k k := by
      dsimp only [B]
      rw [permUnit_conj_apply, hπ1]
    rw [hB00, hB11]
    exact fun h ↦ hk (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)).symm

private noncomputable def colZeroNormUnit {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (u : Fin n → F) (hu : u ⟨1, by omega⟩ ≠ 0) : (Matrix (Fin n) (Fin n) F)ˣ := by
  let i₁ : Fin n := ⟨1, by omega⟩
  have hu₁ : u i₁ ≠ 0 := hu
  let Q : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j ↦ if j = i₁ then u i else if i = j then 1 else 0
  let Qinv : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j ↦
      if j = i₁ then (if i = i₁ then (u i₁)⁻¹ else -(u i * (u i₁)⁻¹))
      else if i = j then 1 else 0
  refine ⟨Qinv, Q, ?_, ?_⟩
  · ext i j
    simp only [Q, Qinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hj : j = i₁
    · subst hj
      simp only [↓reduceIte]
      by_cases hi : i = i₁
      · subst hi
        rw [Finset.sum_eq_single i₁]
        · simp [inv_mul_cancel₀ hu₁]
        · intro k _ hk
          rw [ite_eq_right hk, ite_eq_right hk.symm, zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ i₁) h
      · have hsub : ∀ k : Fin n, k ∉ ({i, i₁} : Finset (Fin n)) →
            (if k = i₁ then if i = i₁ then (u i₁)⁻¹ else -(u i * (u i₁)⁻¹)
              else if i = k then 1 else 0) * u k = 0 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [hk.2, Ne.symm hk.1]
        rw [← Finset.sum_subset (Finset.subset_univ ({i, i₁} : Finset (Fin n)))
          (fun k _ hk ↦ hsub k hk), Finset.sum_pair hi]
        simp [hi, mul_assoc, inv_mul_cancel₀ hu₁]
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hk
        simp [hk]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
  · ext i j
    simp only [Q, Qinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hj : j = i₁
    · subst hj
      simp only [↓reduceIte]
      by_cases hi : i = i₁
      · subst hi
        rw [Finset.sum_eq_single i₁]
        · simp [mul_inv_cancel₀ hu₁]
        · intro k _ hk
          rw [ite_eq_right hk, ite_eq_right hk.symm, zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ i₁) h
      · have hsub : ∀ k : Fin n, k ∉ ({i, i₁} : Finset (Fin n)) →
            (if k = i₁ then u i else if i = k then 1 else 0) *
              (if k = i₁ then (u i₁)⁻¹ else -(u k * (u i₁)⁻¹)) = 0 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [hk.2, Ne.symm hk.1]
        rw [← Finset.sum_subset (Finset.subset_univ ({i, i₁} : Finset (Fin n)))
          (fun k _ hk ↦ hsub k hk), Finset.sum_pair hi]
        simp [hi]
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hk
        simp [hk]
      · exact fun h ↦ absurd (Finset.mem_univ j) h

private lemma colZeroNormUnit_conj_col_zero {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) F} (hu : A ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0) (i : Fin n) :
    ((colZeroNormUnit hn (fun r ↦ A r ⟨0, by omega⟩) hu).1 * A *
        (colZeroNormUnit hn (fun r ↦ A r ⟨0, by omega⟩) hu)⁻¹.1) i ⟨0, by omega⟩ =
      if i = ⟨1, by omega⟩ then 1 else 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let U := colZeroNormUnit hn (fun r ↦ A r i₀) hu
  have hUinv : ∀ k : Fin n, U⁻¹.1 k i₀ = if k = i₀ then 1 else 0 := by
    intro k
    change (if i₀ = i₁ then A k i₀ else if k = i₀ then 1 else 0) = if k = i₀ then 1 else 0
    simp [hi01]
  have hUinv1 : ∀ k : Fin n, U⁻¹.1 k i₁ = A k i₀ := by
    intro k
    change (if i₁ = i₁ then A k i₀ else if k = i₁ then 1 else 0) = A k i₀
    simp
  have hstep1 : (U.1 * A * U⁻¹.1) i i₀ = (U.1 * A) i i₀ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
    · rw [hUinv i₀, ite_eq_left rfl, mul_one]
    · intro k _ hk
      rw [hUinv k, ite_eq_right hk, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  have hstep2 : (U.1 * A) i i₀ = (U.1 * U⁻¹.1) i i₁ := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hUinv1 k]
  change (U.1 * A * U⁻¹.1) i i₀ = if i = i₁ then 1 else 0
  rw [hstep1, hstep2, Units.mul_inv]
  rfl

private def liftSuccMatrix {R : Type*} [Ring R] {m : ℕ}
    (X : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ X i' j') j) i

private lemma liftSuccMatrix_one {R : Type*} [Ring R] {m : ℕ} :
    liftSuccMatrix (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [liftSuccMatrix, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftSuccMatrix_mul {R : Type*} [Ring R] {m : ℕ}
    (X Y : Matrix (Fin m) (Fin m) R) :
    liftSuccMatrix (X * Y) = liftSuccMatrix X * liftSuccMatrix Y := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [liftSuccMatrix, Matrix.mul_apply]

private def liftSuccUnit {R : Type*} [Ring R] {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) R)ˣ) : (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ where
  val := liftSuccMatrix V.1
  inv := liftSuccMatrix V⁻¹.1
  val_inv := by rw [← liftSuccMatrix_mul, Units.mul_inv, liftSuccMatrix_one]
  inv_val := by rw [← liftSuccMatrix_mul, Units.inv_mul, liftSuccMatrix_one]

private lemma liftSuccUnit_conj_zero_zero {R : Type*} [Ring R] {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) R)ˣ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    ((liftSuccUnit V).1 * M * (liftSuccUnit V)⁻¹.1) 0 0 = M 0 0 := by
  have hinv : (liftSuccUnit V)⁻¹.1 = liftSuccMatrix V⁻¹.1 := rfl
  rw [hinv]
  simp only [liftSuccUnit, Matrix.mul_apply, Fin.sum_univ_succ, liftSuccMatrix, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, one_mul,
    mul_one]

private lemma liftSuccUnit_conj_succ_succ {R : Type*} [Ring R] {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) R)ˣ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i j : Fin m) :
    ((liftSuccUnit V).1 * M * (liftSuccUnit V)⁻¹.1) i.succ j.succ =
      (V.1 * (Matrix.of fun r s : Fin m ↦ M r.succ s.succ) * V⁻¹.1) i j := by
  have hinv : (liftSuccUnit V)⁻¹.1 = liftSuccMatrix V⁻¹.1 := rfl
  rw [hinv]
  simp only [liftSuccUnit, Matrix.mul_apply, Fin.sum_univ_succ, liftSuccMatrix, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add]

/-- **Fillmore's zero-diagonal similarity theorem**: over any field `F` and size `2 ≤ n`, every
non-scalar `n × n` matrix of trace `0` is conjugate by a unit in `(Matrix (Fin n) (Fin n) F)ˣ` to a
matrix with zero diagonal. -/
theorem exists_units_conj_diag_eq_zero {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) F} (htr : Matrix.trace A = 0)
    (hns : ¬ ∃ c : F, A = Matrix.scalar (Fin n) c) :
    ∃ U : (Matrix (Fin n) (Fin n) F)ˣ, ∀ i : Fin n, (U.1 * A * U⁻¹.1) i i = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero =>
    obtain ⟨U₁, hU₁⟩ := exists_units_conj_entry_one_zero_ne_zero hn hns
    let A₁ := U₁.1 * A * U₁⁻¹.1
    let U₂ := colZeroNormUnit hn (fun r ↦ A₁ r ⟨0, by omega⟩) hU₁
    let M := U₂.1 * A₁ * U₂⁻¹.1
    have hM_col : ∀ i : Fin 2, M i 0 = if i = ⟨1, by omega⟩ then 1 else 0 :=
      colZeroNormUnit_conj_col_zero hn hU₁
    have hM00 : M 0 0 = 0 := by simpa using hM_col 0
    have htrM : Matrix.trace M = 0 := by
      simp only [M, A₁, Matrix.trace_units_conj, htr]
    rw [Matrix.trace_fin_two, hM00, zero_add] at htrM
    refine ⟨U₂ * U₁, fun i ↦ ?_⟩
    have hconj : (U₂ * U₁).1 * A * (U₂ * U₁)⁻¹.1 = M := by simp [M, A₁, mul_assoc]
    rw [hconj]
    fin_cases i
    · exact hM00
    · exact htrM
  | succ k ih =>
    let m := k + 2
    have hm : 2 ≤ m := by omega
    obtain ⟨U₁, hU₁⟩ := exists_units_conj_entry_one_zero_ne_zero hn hns
    let A₁ := U₁.1 * A * U₁⁻¹.1
    let U₂ := colZeroNormUnit hn (fun r ↦ A₁ r ⟨0, by omega⟩) hU₁
    let M := U₂.1 * A₁ * U₂⁻¹.1
    have hM_col : ∀ i : Fin (m + 1), M i 0 = if i = ⟨1, by omega⟩ then 1 else 0 :=
      colZeroNormUnit_conj_col_zero hn hU₁
    have hM00 : M 0 0 = 0 := by simpa using hM_col 0
    have hM10 : M ⟨1, by omega⟩ 0 = 1 := by simpa using hM_col ⟨1, by omega⟩
    have hM20 : M ⟨2, by omega⟩ 0 = 0 := by
      have h21 : (⟨2, by omega⟩ : Fin (m + 1)) ≠ ⟨1, by omega⟩ :=
        fun h ↦ by simpa using congrArg Fin.val h
      simpa [h21] using hM_col ⟨2, by omega⟩
    have htrM : Matrix.trace M = 0 := by
      simp only [M, A₁, Matrix.trace_units_conj, htr]
    let B : Matrix (Fin m) (Fin m) F := Matrix.of fun r s ↦ M r.succ s.succ
    have hfinish : ∀ (U₀ : (Matrix (Fin (m + 1)) (Fin (m + 1)) F)ˣ),
        let N := U₀.1 * M * U₀⁻¹.1
        N 0 0 = 0 →
        (¬ ∃ c : F, (Matrix.of fun r s : Fin m ↦ N r.succ s.succ) = Matrix.scalar (Fin m) c) →
        ∃ U : (Matrix (Fin (m + 1)) (Fin (m + 1)) F)ˣ,
          ∀ i : Fin (m + 1), (U.1 * A * U⁻¹.1) i i = 0 := by
      intro U₀ N hN00 hNns
      let B' : Matrix (Fin m) (Fin m) F := Matrix.of fun r s ↦ N r.succ s.succ
      have htrN : Matrix.trace N = 0 := by simp only [N, Matrix.trace_units_conj, htrM]
      have htrB' : Matrix.trace B' = 0 := by
        have hsplit : Matrix.trace N = N 0 0 + Matrix.trace B' := by
          simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, B']
        rw [htrN, hN00, zero_add] at hsplit
        exact hsplit.symm
      obtain ⟨V, hV⟩ := ih hm htrB' hNns
      let W := liftSuccUnit V
      refine ⟨W * U₀ * U₂ * U₁, fun i ↦ ?_⟩
      have hconj : (W * U₀ * U₂ * U₁).1 * A * (W * U₀ * U₂ * U₁)⁻¹.1 = W.1 * N * W⁻¹.1 := by
        simp [N, M, A₁, mul_assoc]
      rw [hconj]
      cases i using Fin.cases with
      | zero => rw [liftSuccUnit_conj_zero_zero, hN00]
      | succ r => rw [liftSuccUnit_conj_succ_succ]; exact hV r
    by_cases hBsc : ∃ c : F, B = Matrix.scalar (Fin m) c
    · obtain ⟨c, hc⟩ := hBsc
      have hM12 : M ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 := by
        have h01m : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ :=
          fun h ↦ by simpa using congrArg Fin.val h
        have hB01 : B ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
          rw [hc, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h01m]
        exact hB01
      let i₂ : Fin (m + 1) := ⟨2, by omega⟩
      have h02 : (0 : Fin (m + 1)) ≠ i₂ :=
        fun h ↦ by simpa [i₂] using congrArg Fin.val h
      let S := transvectionUnit F h02 1
      let N := S.1 * M * S⁻¹.1
      have hSval : S.1 = 1 + Matrix.single (0 : Fin (m + 1)) i₂ (1 : F) := rfl
      have hSinv : S⁻¹.1 = 1 + Matrix.single (0 : Fin (m + 1)) i₂ (-1 : F) := rfl
      have hN00 : N 0 0 = 0 := by
        change ((S.1 * M) * S⁻¹.1) 0 0 = 0
        rw [hSval, hSinv, mul_add, mul_one, Matrix.add_apply]
        have hright : ((1 + Matrix.single (0 : Fin (m + 1)) i₂ (1 : F)) * M *
            Matrix.single (0 : Fin (m + 1)) i₂ (-1 : F)) 0 0 = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp [h02.symm]
        rw [hright, add_zero, add_mul, one_mul, Matrix.add_apply, hM00, zero_add]
        rw [Matrix.mul_apply, Finset.sum_eq_single i₂]
        · simp [i₂, hM20]
        · intro r _ hr
          simp [hr.symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      have hN12 : N ⟨1, by omega⟩ i₂ = -1 := by
        have h10_ne : (⟨1, by omega⟩ : Fin (m + 1)) ≠ 0 :=
          fun h ↦ by simpa using congrArg Fin.val h
        have hSM1 : ∀ s : Fin (m + 1), (S.1 * M) ⟨1, by omega⟩ s = M ⟨1, by omega⟩ s := by
          intro s
          rw [hSval, add_mul, one_mul, Matrix.add_apply]
          have hzero :
              (Matrix.single (0 : Fin (m + 1)) i₂ (1 : F) * M) ⟨1, by omega⟩ s = 0 := by
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [Matrix.single_apply_of_row_ne h10_ne.symm, zero_mul]
          rw [hzero, add_zero]
        change ((S.1 * M) * S⁻¹.1) ⟨1, by omega⟩ i₂ = -1
        rw [hSinv, mul_add, mul_one, Matrix.add_apply, hSM1, hM12, zero_add]
        rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
        · rw [hSM1 0, hM10]
          simp
        · intro r _ hr
          rw [Matrix.single_apply_of_row_ne hr.symm, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ 0) h
      have hNns :
          ¬ ∃ d : F, (Matrix.of fun r s : Fin m ↦ N r.succ s.succ) = Matrix.scalar (Fin m) d := by
        rintro ⟨d, hd⟩
        have h01m : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ :=
          fun h ↦ by simpa using congrArg Fin.val h
        have hentry := congrFun (congrFun hd ⟨0, by omega⟩) ⟨1, by omega⟩
        simp only [Matrix.of_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h01m] at hentry
        have hN12' : N (⟨0, by omega⟩ : Fin m).succ (⟨1, by omega⟩ : Fin m).succ = -1 := hN12
        rw [hN12'] at hentry
        exact one_ne_zero (neg_eq_zero.mp hentry)
      exact hfinish S hN00 hNns
    · refine hfinish 1 (by simpa using hM00) ?_
      simpa [B] using hBsc

/-- Over any field `F` and size `2 ≤ n`, every non-scalar `n × n` matrix of trace `0` is a sum of
two nilpotent matrices (`Papers.arxiv_2101_05449.IsTwoNilgoodElem`). -/
theorem isTwoNilgoodElem_of_trace_eq_zero {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) F} (htr : Matrix.trace A = 0)
    (hns : ¬ ∃ c : F, A = Matrix.scalar (Fin n) c) :
    IsTwoNilgoodElem A := by
  obtain ⟨U, hdiag⟩ := exists_units_conj_diag_eq_zero hn htr hns
  have hgood := isTwoNilgoodElem_of_diag_eq_zero hdiag
  rw [isTwoNilgoodElem_iff] at hgood ⊢
  obtain ⟨N₁, N₂, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, hsum⟩ := hgood
  refine ⟨U⁻¹.1 * N₁ * U.1, U⁻¹.1 * N₂ * U.1,
    ⟨k₁, by rw [units_conj_pow, hk₁, mul_zero, zero_mul]⟩,
    ⟨k₂, by rw [units_conj_pow, hk₂, mul_zero, zero_mul]⟩, ?_⟩
  calc
    A = U⁻¹.1 * (U.1 * A * U⁻¹.1) * U.1 := by simp [mul_assoc]
    _ = U⁻¹.1 * (N₁ + N₂) * U.1 := by rw [hsum]
    _ = U⁻¹.1 * N₁ * U.1 + U⁻¹.1 * N₂ * U.1 := by simp [mul_add, add_mul]

end ZeroDiagonalSimilarity

/-! ### Non-commutative simple ring with the `2`-nil-sum property -/

section DyadicF2Colimit

/-- Unital block-diagonal transition homomorphism
`Matrix (Fin m → Bool) (Fin m → Bool) (ZMod 2) →+* Matrix (Fin n → Bool) (Fin n → Bool) (ZMod 2)`
(`m ≤ n`) replicating `2^m × 2^m` matrices over `ZMod 2` along the trailing `n - m` binary
coordinates (`A ↦ diag(A, A)` at each step `n ↦ n + 1`). -/
def dyadicMatrixF2Hom (m n : ℕ) (h : m ≤ n) :
    Matrix (Fin m → Bool) (Fin m → Bool) (ZMod 2) →+*
      Matrix (Fin n → Bool) (Fin n → Bool) (ZMod 2) where
  toFun X := Matrix.of fun i j ↦
    if ∀ k : Fin n, m ≤ k.1 → i k = j k then
      X (fun k ↦ i (Fin.castLE h k)) (fun k ↦ j (Fin.castLE h k))
    else 0
  map_one' := by
    ext i j; simp only [Matrix.of_apply, Matrix.one_apply]
    by_cases htail : ∀ k : Fin n, m ≤ k.1 → i k = j k
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd htail hn]
      have heq : ((fun k ↦ i (Fin.castLE h k)) = fun k ↦ j (Fin.castLE h k)) ↔ i = j := by
        refine ⟨fun hinit ↦ funext fun k ↦ ?_, fun hij ↦ by rw [hij]⟩
        by_cases hkm : k.1 < m
        · exact congrFun hinit ⟨k.1, hkm⟩
        · exact htail k (Nat.le_of_not_lt hkm)
      simp only [heq]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp htail,
        ite_eq_right_iff.mpr fun hij ↦ absurd (fun k _ ↦ congrFun hij k) htail]
  map_mul' X Y := by
    ext i j; simp only [Matrix.of_apply, Matrix.mul_apply]
    let e : (Fin n → Bool) ≃ (Fin m → Bool) × ({k : Fin n // m ≤ k.1} → Bool) :=
      { toFun := fun v ↦ (fun k ↦ v (Fin.castLE h k), fun k ↦ v k.1)
        invFun := fun p k ↦
          if hkm : k.1 < m then p.1 ⟨k.1, hkm⟩ else p.2 ⟨k, Nat.le_of_not_lt hkm⟩
        left_inv := fun v ↦ funext fun k ↦ by dsimp; split_ifs <;> rfl
        right_inv := fun ⟨u, w⟩ ↦ Prod.ext
          (funext fun k ↦ by simp [k.2])
          (funext fun ⟨k, hk⟩ ↦ by simp [Nat.not_lt.mpr hk]) }
    conv_rhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    by_cases htail : ∀ k : Fin n, m ≤ k.1 → i k = j k
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd htail hn]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single (fun k : {k : Fin n // m ≤ k.1} ↦ i k.1)]
      · have h1 : ∀ k : Fin n, m ≤ k.1 → i k = e.symm (u, fun k ↦ i k.1) k := fun k hk ↦ by
          simp [e, Nat.not_lt.mpr hk]
        have h2 : ∀ k : Fin n, m ≤ k.1 → e.symm (u, fun k ↦ i k.1) k = j k :=
          fun k hk ↦ (h1 k hk).symm.trans (htail k hk)
        have hu : (fun k : Fin m ↦ e.symm (u, fun k ↦ i k.1) (Fin.castLE h k)) = u :=
          funext fun k ↦ by simp [e, k.2]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn, hu]
      · intro w _ hw
        have hnot : ¬ ∀ k : Fin n, m ≤ k.1 → i k = e.symm (u, w) k := fun hall ↦ hw <| by
          ext ⟨k, hk⟩; have hk' := hall k hk; simp [e, Nat.not_lt.mpr hk] at hk'; exact hk'.symm
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot, zero_mul]
      · simp
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp htail]; symm
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases h1 : ∀ k : Fin n, m ≤ k.1 → i k = e.symm (u, w) k
      · have h2 : ¬ ∀ k : Fin n, m ≤ k.1 → e.symm (u, w) k = j k :=
          fun h2 ↦ htail fun k hk ↦ (h1 k hk).trans (h2 k hk)
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1, zero_mul]
  map_zero' := by ext; simp
  map_add' X Y := by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

/-- Definitional matrix formula for `Papers.arxiv_2101_05449.dyadicMatrixF2Hom`. -/
theorem dyadicMatrixF2Hom_def (m n : ℕ) (h : m ≤ n)
    (X : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod 2)) :
    dyadicMatrixF2Hom m n h X = Matrix.of fun i j ↦
      if ∀ k : Fin n, m ≤ k.1 → i k = j k then
        X (fun k ↦ i (Fin.castLE h k)) (fun k ↦ j (Fin.castLE h k))
      else 0 := by
  dsimp [dyadicMatrixF2Hom]

@[simp, grind =]
theorem dyadicMatrixF2Hom_apply (m n : ℕ) (h : m ≤ n)
    (X : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod 2)) (i j : Fin n → Bool) :
    dyadicMatrixF2Hom m n h X i j =
      if ∀ k : Fin n, m ≤ k.1 → i k = j k then
        X (fun k ↦ i (Fin.castLE h k)) (fun k ↦ j (Fin.castLE h k))
      else 0 := by
  dsimp [dyadicMatrixF2Hom]

/-- `DirectedSystem` instance for the `2^n × 2^n` matrix tower over `ZMod 2`. -/
scoped instance instDirectedSystemDyadicMatrixF2Hom :
    DirectedSystem (fun n ↦ Matrix (Fin n → Bool) (Fin n → Bool) (ZMod 2))
      (dyadicMatrixF2Hom · · ·) where
  map_self n X := by
    ext i j
    have hvac : ∀ k : Fin n, n ≤ k.1 → i k = j k := fun k hk ↦ absurd k.2 (Nat.not_lt.mpr hk)
    rw [dyadicMatrixF2Hom_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hvac hn]; rfl
  map_map {k j i} hij hjk X := by
    ext u v; simp only [dyadicMatrixF2Hom_apply]
    have hiff : ((∀ r : Fin k, j ≤ r.1 → u r = v r) ∧
        ∀ r : Fin j, i ≤ r.1 → u (Fin.castLE hjk r) = v (Fin.castLE hjk r)) ↔
        (∀ r : Fin k, i ≤ r.1 → u r = v r) := by
      refine ⟨fun ⟨h1, h2⟩ r hr ↦ ?_, fun h ↦ ?_⟩
      · by_cases hrj : r.1 < j
        · exact h2 ⟨r.1, hrj⟩ hr
        · exact h1 r (Nat.le_of_not_lt hrj)
      · exact ⟨fun r hr ↦ h r (hij.trans hr), fun r hr ↦ h (Fin.castLE hjk r) hr⟩
    by_cases h1 : ∀ r : Fin k, j ≤ r.1 → u r = v r
    · by_cases h2 : ∀ r : Fin j, i ≤ r.1 → u (Fin.castLE hjk r) = v (Fin.castLE hjk r)
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mp ⟨h1, h2⟩) hn]; rfl
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp h2,
          ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mpr hp).2 h2]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1,
        ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mpr hp).1 h1]

open scoped Papers.arxiv_2101_05449

/-- The directed colimit $\varinjlim_{n \in \mathbb{N}} M_{2^n}(\mathbb{F}_2)$ of `2^n × 2^n`
matrix rings over `ZMod 2` along the block-diagonal doubling maps `A ↦ diag(A, A)`. -/
abbrev DyadicF2DirectLimit : Type :=
  _root_.DirectLimit (fun n : ℕ ↦ Matrix (Fin n → Bool) (Fin n → Bool) (ZMod 2)) dyadicMatrixF2Hom

/-- `Papers.arxiv_2101_05449.DyadicF2DirectLimit` is a simple unital ring as a directed colimit
of simple unital matrix rings over `ZMod 2`. -/
scoped instance instIsSimpleRingDyadicF2DirectLimit :
    IsSimpleRing DyadicF2DirectLimit := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact inferInstance

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma trace_dyadicMatrixF2Hom_succ (n : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) (ZMod 2)) :
    Matrix.trace (dyadicMatrixF2Hom n (n + 1) (Nat.le_succ n) A) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, dyadicMatrixF2Hom_apply, implies_true, ↓reduceIte]
  let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun v ↦ (v (Fin.last n), fun k ↦ v (Fin.castLE (Nat.le_succ n) k))
      invFun := fun p k ↦ if hk : k.1 < n then p.2 ⟨k.1, hk⟩ else p.1
      left_inv := fun v ↦ funext fun k ↦ by
        dsimp
        by_cases hk : k.1 < n
        · rw [ite_eq_left hk]
        · rw [ite_eq_right hk]
          have hlast : k = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hlast]
      right_inv := fun ⟨b, u⟩ ↦ Prod.ext (by simp) (funext fun k ↦ by simp [k.2]) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
  have hrestr : ∀ (b : Bool) (u : Fin n → Bool),
      (fun k : Fin n ↦ e.symm (b, u) (Fin.castLE (Nat.le_succ n) k)) = u :=
    fun b u ↦ funext fun k ↦ by simp [e, k.2]
  simp only [hrestr, zmod_two_add_self]

/-- The simple unital matrix colimit `Papers.arxiv_2101_05449.DyadicF2DirectLimit` satisfies
`Papers.arxiv_2101_05449.HasTwoNilSum`: every non-central-unit embeds at the next dyadic level as
a non-scalar matrix of trace `0` over `ZMod 2`, hence is a sum of two nilpotent elements. -/
theorem hasTwoNilSum_dyadicF2DirectLimit : HasTwoNilSum DyadicF2DirectLimit := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [hasTwoNilSum_iff]
  intro r hr
  let G : ℕ → Type := fun k ↦ Matrix (Fin k → Bool) (Fin k → Bool) (ZMod 2)
  let φ := _root_.DirectLimit.Ring.of G dyadicMatrixF2Hom
  obtain ⟨n, A, rfl⟩ := _root_.DirectLimit.exists_eq_mk dyadicMatrixF2Hom r
  change ¬ IsCentralUnit (φ n A) at hr
  change IsTwoNilgoodElem (φ n A)
  by_cases hA0 : A = 0
  · rw [hA0, map_zero]
    exact isTwoNilgoodElem_zero
  · have hA1 : A ≠ 1 := by
      intro h1
      rw [h1, map_one] at hr
      exact hr isCentralUnit_one
    let B := dyadicMatrixF2Hom n (n + 1) (Nat.le_succ n) A
    have hφB : φ (n + 1) B = φ n A :=
      _root_.DirectLimit.Ring.of_f (G := G) (f := dyadicMatrixF2Hom) (Nat.le_succ n) A
    rw [← hφB]
    let e := Fintype.equivFin (Fin (n + 1) → Bool)
    let ψ := Matrix.reindexAlgEquiv (ZMod 2) (ZMod 2) e
    have hcard : 2 ≤ Fintype.card (Fin (n + 1) → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have htr : Matrix.trace (ψ B) = 0 := by
      change Matrix.trace (Matrix.reindex e e B) = 0
      have htr_re : Matrix.trace (Matrix.reindex e e B) = Matrix.trace B := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact e.symm.sum_comp fun v ↦ B v v
      rw [htr_re, trace_dyadicMatrixF2Hom_succ]
    have hns : ¬ ∃ c : ZMod 2,
        ψ B = Matrix.scalar (Fin (Fintype.card (Fin (n + 1) → Bool))) c := by
      rintro ⟨c, hc⟩
      have hsc : Matrix.scalar (Fin (Fintype.card (Fin (n + 1) → Bool))) c =
          ψ (algebraMap (ZMod 2) (Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) (ZMod 2)) c) :=
        (ψ.commutes c).symm
      have hB : B =
          algebraMap (ZMod 2) (Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) (ZMod 2)) c :=
        ψ.injective (hc.trans hsc)
      have hinj := _root_.DirectLimit.transition_injective dyadicMatrixF2Hom
        n (n + 1) (Nat.le_succ n)
      have hc01 : c = 0 ∨ c = 1 := by
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hc01 with rfl | rfl
      · rw [map_zero] at hB
        exact hA0 (hinj (by simpa [B] using hB))
      · rw [map_one] at hB
        exact hA1 (hinj (by simpa [B] using hB))
    have hgoodψ : IsTwoNilgoodElem (ψ B) :=
      isTwoNilgoodElem_of_trace_eq_zero hcard htr hns
    have hgoodB : IsTwoNilgoodElem B := by
      simpa using hgoodψ.map ψ.symm.toRingHom
    exact hgoodB.map (φ (n + 1))

/-- `Papers.arxiv_2101_05449.DyadicF2DirectLimit` is non-commutative, witnessed by the elementary
`2 × 2` matrices `E_{0, 1}` and `E_{1, 0}` at stage `1`. -/
theorem not_mul_comm_dyadicF2DirectLimit : ¬ ∀ a b : DyadicF2DirectLimit, a * b = b * a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hcomm
  let φ := _root_.DirectLimit.Ring.of
    (fun k : ℕ ↦ Matrix (Fin k → Bool) (Fin k → Bool) (ZMod 2)) dyadicMatrixF2Hom
  let v₀ : Fin 1 → Bool := fun _ ↦ false
  let v₁ : Fin 1 → Bool := fun _ ↦ true
  have hv01 : v₀ ≠ v₁ := fun h ↦ Bool.false_ne_true (congrFun h 0)
  let E₀₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) (ZMod 2) := Matrix.single v₀ v₁ 1
  let E₁₀ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) (ZMod 2) := Matrix.single v₁ v₀ 1
  have hinj := _root_.DirectLimit.Ring.of_injective dyadicMatrixF2Hom 1
  have heq : E₀₁ * E₁₀ = E₁₀ * E₀₁ := by
    apply hinj
    simpa [φ, map_mul] using hcomm (φ 1 E₀₁) (φ 1 E₁₀)
  have hentry := congrFun (congrFun heq v₀) v₀
  have hlhs : (E₀₁ * E₁₀) v₀ v₀ = 1 := by
    simp [E₀₁, E₁₀]
  have hrhs : (E₁₀ * E₀₁) v₀ v₀ = 0 := by
    simp [E₀₁, E₁₀, hv01.symm]
  rw [hlhs, hrhs] at hentry
  exact one_ne_zero hentry

/-- There exists a non-commutative simple unital ring satisfying the `2`-nil-sum property. -/
theorem exists_isSimpleRing_hasTwoNilSum_not_mul_comm :
    ∃ (R : Type) (_ : Ring R),
      IsSimpleRing R ∧ HasTwoNilSum R ∧ ¬ ∀ a b : R, a * b = b * a :=
  ⟨DyadicF2DirectLimit, inferInstance, inferInstance,
    hasTwoNilSum_dyadicF2DirectLimit, not_mul_comm_dyadicF2DirectLimit⟩

end DyadicF2Colimit

/-! ### Failure of `Papers.arxiv_2101_05449.HasTwoNilSum` on matrices over commutative rings and
quaternion witness -/

section CommRingCounterexample

/-- Over any commutative ring `R`, every `2`-nilgood square matrix `A : Matrix (Fin n) (Fin n) R`
has nilpotent trace. -/
theorem isNilpotent_trace_of_isTwoNilgoodElem {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsTwoNilgoodElem A) :
    IsNilpotent (Matrix.trace A) := by
  rw [isTwoNilgoodElem_iff] at hA
  obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := hA
  rw [Matrix.trace_add]
  exact (Commute.all _ _).isNilpotent_add
    (Matrix.isNilpotent_trace_of_isNilpotent hB₁)
    (Matrix.isNilpotent_trace_of_isNilpotent hB₂)

/-- Over any nontrivial commutative ring `R`, `Matrix (Fin n) (Fin n) R` does not satisfy the
`2`-nil-sum property for `2 ≤ n`, as `E_{0, 0}` is a non-central idempotent of unit trace `1`. -/
theorem not_hasTwoNilSum_of_commRing {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 2 ≤ n) : ¬ HasTwoNilSum (Matrix (Fin n) (Fin n) R) := by
  intro hR
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let E : Matrix (Fin n) (Fin n) R := Matrix.single i₀ i₀ 1
  let F : Matrix (Fin n) (Fin n) R := Matrix.single i₀ i₁ 1
  have hnc : ¬ IsCentralUnit E := by
    rw [isCentralUnit_iff]
    rintro ⟨hcent, _⟩
    have hcomm := Subring.mem_center_iff.mp hcent F
    have hentry := congrFun (congrFun hcomm i₀) i₁
    have hlhs : (F * E) i₀ i₁ = 0 := by
      simp [E, F, hi01.symm]
    have hrhs : (E * F) i₀ i₁ = 1 := by
      simp [E, F]
    rw [hlhs, hrhs] at hentry
    exact zero_ne_one hentry
  have hgood : IsTwoNilgoodElem E := (hasTwoNilSum_iff.mp hR) E hnc
  have hnil : IsNilpotent (Matrix.trace E) := isNilpotent_trace_of_isTwoNilgoodElem hgood
  have htrE : Matrix.trace E = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_eq_single i₀]
    · simp [E]
    · intro k _ hk
      simp [E, Matrix.single_apply_of_row_ne hk.symm]
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  rw [htrE] at hnil
  obtain ⟨k, hk⟩ := hnil
  rw [one_pow] at hk
  exact one_ne_zero hk

/-- Over any field `F`, `Matrix (Fin n) (Fin n) F` does not satisfy the `2`-nil-sum property for
`2 ≤ n`. -/
theorem not_hasTwoNilSum_of_field {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasTwoNilSum (Matrix (Fin n) (Fin n) F) :=
  not_hasTwoNilSum_of_commRing hn

end CommRingCounterexample

section QuaternionNilpotentWitness

/-- The square-zero `2 × 2` real quaternion matrix
$\begin{pmatrix} \mathbf{i} & \mathbf{j} \\ -\mathbf{j} & \mathbf{i} \end{pmatrix}$ of nonzero
trace $2\mathbf{i}$. -/
def quaternionNilpotentMatrix : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  Matrix.of ![![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩], ![-⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩]]

/-- Definitional formula for `Papers.arxiv_2101_05449.quaternionNilpotentMatrix`. -/
theorem quaternionNilpotentMatrix_def :
    quaternionNilpotentMatrix =
      (Matrix.of ![![(⟨0, 1, 0, 0⟩ : Quaternion ℝ), ⟨0, 0, 1, 0⟩],
        ![-⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩]]) := by
  dsimp [quaternionNilpotentMatrix]

@[simp, grind =]
theorem quaternionNilpotentMatrix_apply (i j : Fin 2) :
    quaternionNilpotentMatrix i j =
      (![![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩], ![-⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩]] :
        Fin 2 → Fin 2 → Quaternion ℝ) i j := by
  dsimp [quaternionNilpotentMatrix]

/-- The lower-unitriangular `2 × 2` real quaternion shear matrix
$\begin{pmatrix} 1 & 0 \\ \mathbf{k} & 1 \end{pmatrix}$. -/
def quaternionShearMatrix : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  Matrix.of ![![1, 0], ![⟨0, 0, 0, 1⟩, 1]]

/-- Definitional formula for `Papers.arxiv_2101_05449.quaternionShearMatrix`. -/
theorem quaternionShearMatrix_def :
    quaternionShearMatrix =
      (Matrix.of ![![(1 : Quaternion ℝ), 0], ![⟨0, 0, 0, 1⟩, 1]]) := by
  dsimp [quaternionShearMatrix]

@[simp, grind =]
theorem quaternionShearMatrix_apply (i j : Fin 2) :
    quaternionShearMatrix i j =
      (![![1, 0], ![⟨0, 0, 0, 1⟩, 1]] : Fin 2 → Fin 2 → Quaternion ℝ) i j := by
  dsimp [quaternionShearMatrix]

/-- The inverse lower-unitriangular `2 × 2` real quaternion shear matrix
$\begin{pmatrix} 1 & 0 \\ -\mathbf{k} & 1 \end{pmatrix}$. -/
def quaternionShearInvMatrix : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  Matrix.of ![![1, 0], ![-⟨0, 0, 0, 1⟩, 1]]

/-- Definitional formula for `Papers.arxiv_2101_05449.quaternionShearInvMatrix`. -/
theorem quaternionShearInvMatrix_def :
    quaternionShearInvMatrix =
      (Matrix.of ![![(1 : Quaternion ℝ), 0], ![-⟨0, 0, 0, 1⟩, 1]]) := by
  dsimp [quaternionShearInvMatrix]

@[simp, grind =]
theorem quaternionShearInvMatrix_apply (i j : Fin 2) :
    quaternionShearInvMatrix i j =
      (![![1, 0], ![-⟨0, 0, 0, 1⟩, 1]] : Fin 2 → Fin 2 → Quaternion ℝ) i j := by
  dsimp [quaternionShearInvMatrix]

/-- `Papers.arxiv_2101_05449.quaternionShearMatrix` and
`Papers.arxiv_2101_05449.quaternionShearInvMatrix` are right inverses. -/
@[simp]
theorem quaternionShearMatrix_mul_inv :
    quaternionShearMatrix * quaternionShearInvMatrix = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- `Papers.arxiv_2101_05449.quaternionShearInvMatrix` and
`Papers.arxiv_2101_05449.quaternionShearMatrix` are left inverses. -/
@[simp]
theorem quaternionShearInvMatrix_mul :
    quaternionShearInvMatrix * quaternionShearMatrix = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- `Papers.arxiv_2101_05449.quaternionNilpotentMatrix` has square equal to `0`. -/
@[simp]
theorem quaternionNilpotentMatrix_sq : quaternionNilpotentMatrix ^ 2 = 0 := by
  rw [sq]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Despite `Papers.arxiv_2101_05449.quaternionNilpotentMatrix ^ 2 = 0`,
`Matrix.trace Papers.arxiv_2101_05449.quaternionNilpotentMatrix` equals `2i ≠ 0`, witnessing
that nilpotent matrices over division rings can have nonzero trace. -/
theorem trace_quaternionNilpotentMatrix_ne_zero :
    Matrix.trace quaternionNilpotentMatrix ≠ 0 := by
  intro h
  have him : (Matrix.trace quaternionNilpotentMatrix).imI = (0 : Quaternion ℝ).imI :=
    congrArg QuaternionAlgebra.imI h
  norm_num [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at him

/-- Conjugating `Papers.arxiv_2101_05449.quaternionNilpotentMatrix` (trace `2i ≠ 0`) by
`Papers.arxiv_2101_05449.quaternionShearMatrix` and
`Papers.arxiv_2101_05449.quaternionShearInvMatrix` yields the strictly upper-triangular matrix
`[[0, j], [0, 0]]` of trace `0`, witnessing non-invariance of trace under similarity over division
rings. -/
theorem quaternionShear_conj_quaternionNilpotentMatrix :
    quaternionShearMatrix * quaternionNilpotentMatrix * quaternionShearInvMatrix =
      Matrix.of ![![0, ⟨0, 0, 1, 0⟩], ![0, 0]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

end QuaternionNilpotentWitness

end Papers.arxiv_2101_05449
