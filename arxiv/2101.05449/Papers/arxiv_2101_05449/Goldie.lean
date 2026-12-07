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

public import PaperLib.RingTheory.LocalRing.Semilocal.Basic
public import PaperLib.RingTheory.LocalRing.Semilocal.Semipotent
public import PaperLib.RingTheory.LocalRing.Semilocal.UniformSimple
public import Papers.arxiv_2101_05449.Defs

import PaperLib.RingTheory.OreLocalization.SemiprimeGoldie
import Mathlib.Algebra.Field.Opposite
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import Papers.arxiv_2101_05449.DivisionMatrix
import Papers.arxiv_2101_05449.Reduction

/-!
# Simple Right Goldie Rings with the `2`-Nil-Sum Property and Commutativity Applications

This module proves the classification of simple right Goldie rings satisfying the `2`-nil-sum
property, the characterization of matrix rings over division rings with the `2`-nil-sum property,
and the resulting commutativity corollaries under finiteness conditions:

* **Simple right Goldie theorem and matrix characterization**: every simple right Goldie ring `R`
  satisfying `Papers.arxiv_2101_05449.HasTwoNilSum R` is a field (`IsField R`); consequently, for
  `n ≥ 1` and a division ring `D`, `Matrix (Fin n) (Fin n) D` satisfies
  `Papers.arxiv_2101_05449.HasTwoNilSum` if and only if `n = 1` and `IsField D`.
* **Commutativity corollaries**: combining the simple right Goldie theorem with the Reduction
  Theorem and the Hart--Koh, Beidar, and semilocal Artinian collapse theorems shows that every ring
  with `Papers.arxiv_2101_05449.HasTwoNilSum` is commutative whenever it contains a uniform right
  ideal, is semipotent of bounded nilpotency index, or is semilocal.

## Main declarations

* `Papers.arxiv_2101_05449.isField_of_isRightGoldieRing_of_hasTwoNilSum`,
  `Papers.arxiv_2101_05449.hasTwoNilSum_iff_isField_of_isRightGoldieRing`: simple right Goldie
  rings with the `2`-nil-sum property are fields.
* `Papers.arxiv_2101_05449.matrix_hasTwoNilSum_iff_eq_one_and_isField`:
  `Matrix (Fin n) (Fin n) D` (`n ≥ 1`) has the `2`-nil-sum property if and only if `n = 1` and
  `IsField D`.
* `Papers.arxiv_2101_05449.mul_comm_of_hasTwoNilSum_of_exists_isUniform`,
  `Papers.arxiv_2101_05449.mul_comm_of_hasTwoNilSum_of_exists_uniform_rightIdeal`,
  `Papers.arxiv_2101_05449.mul_comm_of_hasTwoNilSum_of_isSemilocalRing`, and the bounded
  nilpotency index semipotent corollary: commutativity of `2`-nil-sum rings under uniform right
  ideal, semipotent bounded-index, or semilocal hypotheses.
* `Papers.arxiv_2101_05449.nonvacuous_isField_of_isRightGoldieRing_of_hasTwoNilSum`,
  `Papers.arxiv_2101_05449.nonvacuous_cor3_10_zmod_four`: standing-hypothesis non-vacuity
  witnesses on `ℚ` and `ZMod 4`.

## Source correspondence

* `main.tex`, Section 3 (lines 371--445):
  * `` (lines 371--391):
    `Papers.arxiv_2101_05449.isField_of_isRightGoldieRing_of_hasTwoNilSum`,
    `Papers.arxiv_2101_05449.hasTwoNilSum_iff_isField_of_isRightGoldieRing`.
  * Section 3, Remark (lines 397--399):
    `Papers.arxiv_2101_05449.matrix_hasTwoNilSum_iff_eq_one_and_isField` (with `[NeZero n]` for
    positive matrix size `n ≥ 1`).
  * `` (lines 426--445):
    `Papers.arxiv_2101_05449.mul_comm_of_hasTwoNilSum_of_exists_isUniform`,
    `Papers.arxiv_2101_05449.mul_comm_of_hasTwoNilSum_of_exists_uniform_rightIdeal`,
    `Papers.arxiv_2101_05449.mul_comm_of_hasTwoNilSum_of_isSemilocalRing`, and the bounded
    nilpotency index semipotent commutativity corollary.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05449

open scoped BigOperators Matrix nonZeroDivisors
open PaperLib

/-! ### Simple right Goldie rings with the `2`-nil-sum property and matrix characterization -/

private lemma false_of_hasTwoNilSum_of_rightOrder_matrix_ge_two {R D : Type*} [Ring R]
    [DivisionRing D] {n : ℕ} (hn : 2 ≤ n) (hN : HasTwoNilSum R)
    (φ : R →+* Matrix (Fin n) (Fin n) D)
    (hφ_frac : ∀ M : Matrix (Fin n) (Fin n) D, ∃ u s : R, IsUnit (φ s) ∧ M * φ s = φ u) :
    False := by
  classical
  let 𝒜 (k : Fin n) : Set (Matrix (Fin n) (Fin n) D) :=
    {A | A ∈ φ.range ∧ A ≠ 0 ∧ ∀ i j : Fin n, i ≠ k → A i j = 0}
  have h𝒜_nonempty : ∀ k : Fin n, (𝒜 k).Nonempty := fun k ↦ by
    let E : Matrix (Fin n) (Fin n) D := Matrix.of fun i j ↦ if i = k ∧ j = k then 1 else 0
    obtain ⟨u, s, hs_unit, hEs⟩ := hφ_frac E
    refine ⟨φ u, ⟨u, rfl⟩, fun hu0 ↦ ?_, fun i j hi ↦ ?_⟩
    · obtain ⟨us, hus⟩ := hs_unit
      have hE0 : E = 0 := by
        calc E = (E * us.1) * us⁻¹.1 := by simp
          _ = 0 := by rw [hus, hEs, hu0, zero_mul]
      have h10 : (1 : D) = 0 := by simpa [E] using congrFun (congrFun hE0 k) k
      exact one_ne_zero h10
    · rw [← hEs, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun m _ ↦ by simp [E, hi]
  have h𝒜_diag_zero : ∀ (k : Fin n) (B : Matrix (Fin n) (Fin n) D), B ∈ 𝒜 k → B k k = 0 := by
    rintro k _ ⟨⟨b, rfl⟩, _, hBrow⟩
    have hnot_unit_B : ¬ IsUnit (φ b) := by
      rintro ⟨ub, hub⟩
      let r : Fin n := if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hrk : r ≠ k := by
        intro h
        have := congrArg Fin.val h
        by_cases hk0 : k.1 = 0
        · simp [r, hk0] at this
        · simp [r, hk0, eq_comm] at this
      have h10 : (1 : D) = 0 := by
        have hrr : ((φ b) * ub⁻¹.1) r r = (1 : Matrix (Fin n) (Fin n) D) r r := by
          rw [← hub, Units.mul_inv]
        rw [Matrix.one_apply_eq, Matrix.mul_apply] at hrr
        rw [← hrr]
        exact Finset.sum_eq_zero fun m _ ↦ by rw [hBrow r m hrk, zero_mul]
      exact one_ne_zero h10
    have hnot_cu : ¬ IsCentralUnit b := fun hc ↦
      hnot_unit_B ((isCentralUnit_iff.mp hc).2.map φ)
    have hnilgood : IsTwoNilgoodElem (φ b) :=
      (hasTwoNilSum_iff.mp hN b hnot_cu).map φ
    exact (isTwoNilgoodElem_iff_diag_eq_zero_of_single_row k hBrow).mp hnilgood
  let S (k : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ ∃ A ∈ 𝒜 k, A k j ≠ 0
  have hS_ne : ∀ k : Fin n, (S k).Nonempty := fun k ↦ by
    obtain ⟨A, hA⟩ := h𝒜_nonempty k
    have hex : ∃ j : Fin n, A k j ≠ 0 := by
      by_contra! hall
      refine hA.2.1 (Matrix.ext fun i j ↦ ?_)
      by_cases hi : i = k
      · subst hi; exact hall j
      · exact hA.2.2 i j hi
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, A, hA, hj⟩⟩
  let colIdx (k : Fin n) : Fin n := (S k).min' (hS_ne k)
  have hcol_mem : ∀ k : Fin n, ∃ A ∈ 𝒜 k, A k (colIdx k) ≠ 0 := fun k ↦
    (Finset.mem_filter.mp (Finset.min'_mem (S k) (hS_ne k))).2
  have hcol_ne_self : ∀ k : Fin n, colIdx k ≠ k := fun k h ↦ by
    obtain ⟨A, hA, hAk⟩ := hcol_mem k
    rw [h] at hAk
    exact hAk (h𝒜_diag_zero k A hA)
  have hcol_strict : ∀ k : Fin n, colIdx k < colIdx (colIdx k) := fun k ↦ by
    obtain ⟨A, hA, hAk⟩ := hcol_mem k
    obtain ⟨B, hB, hBk⟩ := hcol_mem (colIdx k)
    have hAB_row : ∀ i j : Fin n, i ≠ k → (A * B) i j = 0 := fun i j hi ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [hA.2.2 i m hi, zero_mul]
    have hAB_entry : (A * B) k (colIdx (colIdx k)) ≠ 0 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single (colIdx k)]
      · exact mul_ne_zero hAk hBk
      · intro m hm
        rw [hB.2.2 m _ hm, mul_zero]
    have hAB_ne : A * B ≠ 0 := fun h0 ↦ hAB_entry (by simp [h0])
    have hAB_mem : A * B ∈ 𝒜 k := ⟨Subring.mul_mem φ.range hA.1 hB.1, hAB_ne, hAB_row⟩
    have hle : colIdx k ≤ colIdx (colIdx k) :=
      Finset.min'_le (S k) (colIdx (colIdx k))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A * B, hAB_mem, hAB_entry⟩)
    exact lt_of_le_of_ne hle (hcol_ne_self (colIdx k)).symm
  let seq : ℕ → Fin n := fun m ↦ colIdx^[m + 1] ⟨0, by omega⟩
  have hseq_bound : ∀ m : ℕ, m ≤ (seq m).1 := fun m ↦ by
    induction m with
    | zero => omega
    | succ m ih =>
      have hlt : seq m < seq (m + 1) := by
        dsimp only [seq]
        rw [Function.iterate_succ_apply' colIdx (m + 1), Function.iterate_succ_apply' colIdx m]
        exact hcol_strict _
      have hlt_val : (seq m).1 < (seq (m + 1)).1 := hlt
      omega
  have hcontr := hseq_bound n
  have hlt_n := (seq n).2
  omega

/-- **Breaz--Zhou Theorem for Simple Right Goldie Rings**: every simple right Goldie ring `R`
satisfying the `2`-nil-sum property (`Papers.arxiv_2101_05449.HasTwoNilSum R`) is a field
(`IsField R`). -/
theorem isField_of_isRightGoldieRing_of_hasTwoNilSum {R : Type*} [Ring R] [IsSimpleRing R]
    (hG : IsRightGoldieRing R) (hN : HasTwoNilSum R) : IsField R := by
  have hp_op : IsPrimeRing Rᵐᵒᵖ := inferInstance
  have hG_op : IsLeftGoldieRing Rᵐᵒᵖ :=
    isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mp hG
  let _ : OreLocalization.OreSet (Rᵐᵒᵖ)⁰ :=
    (IsPrimeRing.toIsSemiprimeRing (R := Rᵐᵒᵖ)).oreSetLeftGoldie hG_op
  let h_op : Rᵐᵒᵖ →+* GoldieQuotient Rᵐᵒᵖ := OreLocalization.numeratorRingHom
  have hh_op : OreLocalization.IsLeftOreLocalization (Rᵐᵒᵖ)⁰ h_op :=
    GoldieQuotient.isLeftOreLocalization_numeratorRingHom
  obtain ⟨n, hn_neZero, D₀, hD₀_div, ⟨e₀⟩⟩ :=
    IsPrimeRing.exists_ringEquiv_matrix_divisionRing_goldieQuotient hp_op hG_op
  let _ : NeZero n := hn_neZero
  let _ : DivisionRing D₀ := hD₀_div
  let D := D₀ᵐᵒᵖ
  let ψ : R →+* (GoldieQuotient Rᵐᵒᵖ)ᵐᵒᵖ :=
    { toFun := fun r ↦ MulOpposite.op (h_op (MulOpposite.op r))
      map_one' := by simp
      map_mul' := fun a b ↦ by rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [map_add] }
  let e_op : (GoldieQuotient Rᵐᵒᵖ)ᵐᵒᵖ ≃+* (Matrix (Fin n) (Fin n) D₀)ᵐᵒᵖ :=
    { toFun := fun q ↦ MulOpposite.op (e₀ q.unop)
      invFun := fun M ↦ MulOpposite.op (e₀.symm M.unop)
      left_inv := fun q ↦ by simp
      right_inv := fun M ↦ by simp
      map_mul' := fun q₁ q₂ ↦ by simp [← MulOpposite.op_mul]
      map_add' := fun q₁ q₂ ↦ by simp }
  let e_mat : (GoldieQuotient Rᵐᵒᵖ)ᵐᵒᵖ ≃+* Matrix (Fin n) (Fin n) D :=
    e_op.trans RingEquiv.mopMatrix.symm
  let φ : R →+* Matrix (Fin n) (Fin n) D := e_mat.toRingHom.comp ψ
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    MulOpposite.op_injective (hh_op.injective (MulOpposite.op_injective (e_mat.injective hab)))
  have hφ_frac : ∀ M : Matrix (Fin n) (Fin n) D,
      ∃ u s : R, IsUnit (φ s) ∧ M * φ s = φ u := fun M ↦ by
    obtain ⟨a_op, s_op, hs_eq⟩ := hh_op.exists_mul_eq (e_mat.symm M).unop
    refine ⟨a_op.unop, (s_op : Rᵐᵒᵖ).unop, ?_, ?_⟩
    · have hu_op : IsUnit (ψ (s_op : Rᵐᵒᵖ).unop) := by
        change IsUnit (MulOpposite.op (h_op s_op))
        exact (hh_op.isUnit s_op).op
      exact hu_op.map e_mat
    · have hψ : e_mat.symm M * ψ (s_op : Rᵐᵒᵖ).unop = ψ a_op.unop := by
        change (e_mat.symm M) * MulOpposite.op (h_op s_op) = MulOpposite.op (h_op a_op)
        rw [← MulOpposite.op_unop (e_mat.symm M), ← MulOpposite.op_mul, hs_eq]
      calc M * φ (s_op : Rᵐᵒᵖ).unop
          = e_mat (e_mat.symm M) * e_mat (ψ (s_op : Rᵐᵒᵖ).unop) := by
            rw [e_mat.apply_symm_apply]; rfl
        _ = e_mat (e_mat.symm M * ψ (s_op : Rᵐᵒᵖ).unop) := (map_mul e_mat _ _).symm
        _ = φ a_op.unop := by rw [hψ]; rfl
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases eq_or_lt_of_le hn_pos with h1 | hn2
  · subst h1
    let φ₁ : R →+* D := Matrix.uniqueRingEquiv.toRingHom.comp φ
    have hφ₁_inj : Function.Injective φ₁ := Matrix.uniqueRingEquiv.injective.comp hφ_inj
    have hRed : IsReduced R := ⟨fun r hr ↦ hφ₁_inj (by rw [(hr.map φ₁).eq_zero, map_zero])⟩
    exact hasTwoNilSum_iff_isField_of_isReduced.mp hN
  · exact False.elim (false_of_hasTwoNilSum_of_rightOrder_matrix_ge_two hn2 hN φ hφ_frac)

/-- A simple right Goldie ring `R` satisfies the `2`-nil-sum property if and only if `R` is a
field. -/
theorem hasTwoNilSum_iff_isField_of_isRightGoldieRing {R : Type*} [Ring R] [IsSimpleRing R]
    (hG : IsRightGoldieRing R) : HasTwoNilSum R ↔ IsField R :=
  ⟨isField_of_isRightGoldieRing_of_hasTwoNilSum hG, HasTwoNilSum.of_isField⟩

/-- For a division ring `D` and `n ≥ 1` (`[NeZero n]`), the matrix ring
`Matrix (Fin n) (Fin n) D` satisfies `Papers.arxiv_2101_05449.HasTwoNilSum` if and only if
`n = 1` and `IsField D`. -/
theorem matrix_hasTwoNilSum_iff_eq_one_and_isField {D : Type*} [DivisionRing D] {n : ℕ}
    [NeZero n] : HasTwoNilSum (Matrix (Fin n) (Fin n) D) ↔ n = 1 ∧ IsField D := by
  refine ⟨fun hN ↦ ?_, ?_⟩
  · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
    have hG : IsRightGoldieRing (Matrix (Fin n) (Fin n) D) :=
      IsSimpleRing.isRightGoldieRing_of_isSemilocalRing
    have hF : IsField (Matrix (Fin n) (Fin n) D) :=
      isField_of_isRightGoldieRing_of_hasTwoNilSum hG hN
    have hn1 : n = 1 := by
      by_contra hn_ne
      have hn2 : 2 ≤ n := by
        have := NeZero.ne n
        omega
      let E₀₁ : Matrix (Fin n) (Fin n) D :=
        Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else 0
      let E₁₀ : Matrix (Fin n) (Fin n) D :=
        Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 0 then 1 else 0
      have hcomm := congrFun (congrFun (hF.mul_comm E₀₁ E₁₀) ⟨0, by omega⟩) ⟨0, by omega⟩
      have hlhs : (E₀₁ * E₁₀) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
        rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨1, by omega⟩]
        · simp [E₀₁, E₁₀]
        · intro s hs
          have hs1 : s.1 ≠ 1 := fun h ↦ hs (Fin.ext h)
          simp [E₀₁, hs1]
      have hrhs : (E₁₀ * E₀₁) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun s _ ↦ by simp [E₁₀]
      rw [hlhs, hrhs] at hcomm
      exact one_ne_zero hcomm
    subst hn1
    let e : Matrix (Fin 1) (Fin 1) D ≃+* D := Matrix.uniqueRingEquiv
    refine ⟨rfl,
      { exists_pair_ne := exists_pair_ne D
        mul_comm := fun a b ↦ by
          calc a * b = e (e.symm a * e.symm b) := by rw [map_mul, e.apply_symm_apply,
                e.apply_symm_apply]
            _ = e (e.symm b * e.symm a) := by rw [hF.mul_comm]
            _ = b * a := by rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
        mul_inv_cancel := fun {a} ha ↦ ⟨a⁻¹, mul_inv_cancel₀ ha⟩ }⟩
  · rintro ⟨rfl, hD⟩
    exact (hasTwoNilSum_iff_of_ringEquiv
      (Matrix.uniqueRingEquiv (m := Fin 1) (A := D))).mpr (HasTwoNilSum.of_isField hD)

/-! ### Commutativity corollaries for rings with the `2`-nil-sum property -/

private theorem mul_comm_of_hasTwoNilSum_of_imp_isRightGoldieRing {R : Type*} [Ring R]
    (hR : HasTwoNilSum R) (hG : IsSimpleRing R → IsRightGoldieRing R) (a b : R) :
    a * b = b * a := by
  rcases hR.isSimpleRing_or_mul_comm with hS | hcomm
  · exact (isField_of_isRightGoldieRing_of_hasTwoNilSum (hG hS) hR).mul_comm a b
  · exact hcomm a b

/-- Every ring `R` satisfying the `2`-nil-sum property that contains a uniform right ideal
(`∃ I : Submodule Rᵐᵒᵖ R, Module.IsUniform Rᵐᵒᵖ I`) is commutative. -/
theorem mul_comm_of_hasTwoNilSum_of_exists_isUniform {R : Type*} [Ring R]
    (hR : HasTwoNilSum R) (hU : ∃ I : Submodule Rᵐᵒᵖ R, Module.IsUniform Rᵐᵒᵖ I)
    (a b : R) : a * b = b * a :=
  mul_comm_of_hasTwoNilSum_of_imp_isRightGoldieRing hR
    (fun _ ↦ IsSimpleRing.isRightGoldieRing_of_exists_isUniform hU) a b

/-- Every ring `R` satisfying the `2`-nil-sum property that contains a nonzero right ideal in which
any two nonzero right subideals have nonzero intersection is commutative. -/
theorem mul_comm_of_hasTwoNilSum_of_exists_uniform_rightIdeal {R : Type*} [Ring R]
    (hR : HasTwoNilSum R)
    (hU : ∃ I : Submodule Rᵐᵒᵖ R,
      I ≠ ⊥ ∧ ∀ J₁ J₂ : Submodule Rᵐᵒᵖ R, J₁ ≤ I → J₂ ≤ I → J₁ ≠ ⊥ → J₂ ≠ ⊥ → J₁ ⊓ J₂ ≠ ⊥)
    (a b : R) : a * b = b * a :=
  mul_comm_of_hasTwoNilSum_of_imp_isRightGoldieRing hR
    (fun _ ↦ IsSimpleRing.isRightGoldieRing_of_exists_uniform_rightIdeal hU) a b

/-- Every semipotent ring `R` of bounded nilpotency index satisfying the `2`-nil-sum property is
commutative. -/
theorem mul_comm_of_hasTwoNilSum_of_isSemipotentRing_of_hasBoundedNilpotencyIndex {R : Type*}
    [Ring R] [IsSemipotentRing R] (hR : HasTwoNilSum R) (hb : HasBoundedNilpotencyIndex R)
    (a b : R) : a * b = b * a :=
  mul_comm_of_hasTwoNilSum_of_imp_isRightGoldieRing hR
    (fun _ ↦ IsSimpleRing.isRightGoldieRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex hb)
    a b

/-- Every semilocal ring `R` satisfying the `2`-nil-sum property is commutative. -/
theorem mul_comm_of_hasTwoNilSum_of_isSemilocalRing {R : Type*} [Ring R] [IsSemilocalRing R]
    (hR : HasTwoNilSum R) (a b : R) : a * b = b * a :=
  mul_comm_of_hasTwoNilSum_of_imp_isRightGoldieRing hR
    (fun _ ↦ IsSimpleRing.isRightGoldieRing_of_isSemilocalRing) a b

/-! ### Standing-hypothesis non-vacuity witnesses -/

/-- Standing-hypothesis non-vacuity witness for
`Papers.arxiv_2101_05449.isField_of_isRightGoldieRing_of_hasTwoNilSum`: `ℚ` is a simple right
Goldie ring satisfying `Papers.arxiv_2101_05449.HasTwoNilSum` (and is a field). -/
theorem nonvacuous_isField_of_isRightGoldieRing_of_hasTwoNilSum :
    IsSimpleRing ℚ ∧ IsRightGoldieRing ℚ ∧ HasTwoNilSum ℚ ∧ IsField ℚ :=
  ⟨inferInstance, IsSimpleRing.isRightGoldieRing_of_isSemilocalRing,
    hasTwoNilSum_of_field, Field.toIsField ℚ⟩

/-- Standing-hypothesis non-vacuity witness for the commutativity corollaries
`Papers.arxiv_2101_05449.mul_comm_of_hasTwoNilSum_of_exists_isUniform`,
`Papers.arxiv_2101_05449.mul_comm_of_hasTwoNilSum_of_isSemilocalRing`, and the bounded
nilpotency index semipotent corollary: `ZMod 4` is a nontrivial non-field ring satisfying
`Papers.arxiv_2101_05449.HasTwoNilSum`, admitting a uniform right ideal (`⊤`), and being
semipotent of bounded nilpotency index as well as semilocal. -/
theorem nonvacuous_cor3_10_zmod_four :
    Nontrivial (ZMod 4) ∧ HasTwoNilSum (ZMod 4) ∧
      (∃ I : Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4), Module.IsUniform (ZMod 4)ᵐᵒᵖ I) ∧
      IsSemipotentRing (ZMod 4) ∧ HasBoundedNilpotencyIndex (ZMod 4) ∧
      IsSemilocalRing (ZMod 4) ∧ ∀ a b : ZMod 4, a * b = b * a := by
  have hnt : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have hlocal : IsLocalRing (ZMod 4) := IsLocalRing.of_nonunits_add fun {a b} ha hb hab ↦ by
    have hu1 : IsUnit (1 : ZMod 4) := isUnit_one
    have hu3 : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
    fin_cases a <;> fin_cases b
    all_goals first
      | exact ha hu1
      | exact ha hu3
      | exact hb hu1
      | exact hb hu3
      | (obtain ⟨u, hu⟩ := hab
         have h2 : (u : ZMod 4) * 2 = 0 := by rw [hu]; decide
         have h0 : (2 : ZMod 4) = 0 := by
           calc (2 : ZMod 4) = ↑u⁻¹ * ((u : ZMod 4) * 2) := by simp
             _ = 0 := by rw [h2, mul_zero]
         exact absurd h0 (by decide))
  have : IsLocalRing (ZMod 4) := hlocal
  have hbnd : HasBoundedNilpotencyIndex (ZMod 4) := by
    refine hasBoundedNilpotencyIndex_iff.mpr ⟨2, by decide, fun a ha ↦ ?_⟩
    obtain ⟨k, hk⟩ := ha
    fin_cases a
    · decide
    · change (1 : ZMod 4) ^ k = 0 at hk
      rw [one_pow] at hk
      exact absurd hk (by decide)
    · decide
    · have hu3 : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
      change (3 : ZMod 4) ^ k = 0 at hk
      have h0 : IsUnit (0 : ZMod 4) := hk ▸ hu3.pow k
      exact absurd (isUnit_zero_iff.mp h0) (by decide)
  have hunif : Module.IsUniform (ZMod 4)ᵐᵒᵖ (⊤ : Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4)) := by
    have h2_mem : ∀ J : Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4), J ≠ ⊥ → (2 : ZMod 4) ∈ J := by
      intro J hJ
      have hex : ∃ x ∈ J, x ≠ 0 := by
        by_contra! h
        apply hJ
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨fun hx ↦ h x hx, fun hx ↦ hx ▸ J.zero_mem⟩
      obtain ⟨x, hxJ, hx0⟩ := hex
      fin_cases x
      · exact absurd rfl hx0
      · have h2 : MulOpposite.op (2 : ZMod 4) • (1 : ZMod 4) = (2 : ZMod 4) := by decide
        exact h2 ▸ J.smul_mem (MulOpposite.op (2 : ZMod 4)) hxJ
      · exact hxJ
      · have h2 : MulOpposite.op (2 : ZMod 4) • (3 : ZMod 4) = (2 : ZMod 4) := by decide
        exact h2 ▸ J.smul_mem (MulOpposite.op (2 : ZMod 4)) hxJ
    refine Submodule.isUniform_iff_ne_bot_and_forall_le_inf_ne_bot.mpr ⟨?_, ?_⟩
    · intro hbot
      have h1 : (1 : ZMod 4) ∈ (⊥ : Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4)) := hbot ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at h1
      exact absurd h1 (by decide)
    · intro J₁ J₂ _ _ hJ₁ hJ₂ hinf
      have h2 : (2 : ZMod 4) ∈ (⊥ : Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4)) :=
        hinf ▸ Submodule.mem_inf.mpr ⟨h2_mem J₁ hJ₁, h2_mem J₂ hJ₂⟩
      rw [Submodule.mem_bot] at h2
      exact absurd h2 (by decide)
  exact ⟨hnt, hasTwoNilSum_zmod_four, ⟨⊤, hunif⟩,
    IsLocalRing.isSemipotentRing, hbnd, inferInstance, mul_comm⟩

end Papers.arxiv_2101_05449
