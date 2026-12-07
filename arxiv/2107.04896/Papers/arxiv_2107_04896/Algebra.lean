module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai and Wei Huang, "Euclidean Algebras", arXiv:2107.04896v2 (v1, 2021-07-10),
https://arxiv.org/abs/2107.04896. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Euclidean Algebras: Algebraic Structure and Matrix Representation

This module formalizes Sections 2 and 3 of Xingde Dai and Wei Huang, *Euclidean Algebras*
(`arXiv:2107.04896v2`, 2021-07-10): the negacyclic shift operator `g` on `ℝ^n`, its cyclic
matrix group `G_n` of order `2n`, the commutative matrix subalgebra `M_n = ℝ[g]`, the linear
isomorphism `varsigMatrix` / `varsigEquiv`, and the Euclidean algebra `EuclideanAlgebra n`
with its Hilbert, topological, measure-theoretic, and algebraic structure.

## Main declarations

- **Shift operator and powers**: `EuclideanAlgebra.shiftMatrix`,
  `EuclideanAlgebra.shiftLinearMap`, `EuclideanAlgebra.shiftMatrix_pow_apply`,
  `EuclideanAlgebra.shiftMatrix_pow_eq_fromBlocks`, `EuclideanAlgebra.shiftMatrix_pow_n`,
  `EuclideanAlgebra.shiftMatrix_pow_two_mul_n`.
- **Cyclic group `G_n` & matrix subalgebra `M_n`**: `EuclideanAlgebra.shiftUnit`,
  `EuclideanAlgebra.shiftGroup`, `EuclideanAlgebra.natCard_shiftGroup`,
  `EuclideanAlgebra.shiftSubalgebra`, `EuclideanAlgebra.shiftSubalgebra_toSubmodule_eq_span_fin`,
  `EuclideanAlgebra.shiftSubalgebra_toSubmodule_eq_span_two_mul`,
  `EuclideanAlgebra.shiftSubalgebraBasis`, `EuclideanAlgebra.finrank_shiftSubalgebra`,
  `EuclideanAlgebra.inv_mem_shiftSubalgebra`.
- **Matrix representation & carrier**: `EuclideanAlgebra.varsigMatrix`,
  `EuclideanAlgebra.varsigMatrix_apply`, `EuclideanAlgebra.varsigEquiv`, `EuclideanAlgebra`,
  `EuclideanAlgebra.toEuclideanEquiv`, `EuclideanAlgebra.measurePreserving_toEuclideanEquiv`,
  `EuclideanAlgebra.measurePreserving_ofLp_toEuclidean`, `EuclideanAlgebra.contDiff_mul`.
- **Algebraic structure & Section 3 remarks**: `EuclideanAlgebra.rfield_algebra`,
  `EuclideanAlgebra.varsigAlgEquiv`, `EuclideanAlgebra.algEquivPolyQuot`,
  `EuclideanAlgebra.basisFun`, `EuclideanAlgebra.basisVec`, `EuclideanAlgebra.coord`,
  `EuclideanAlgebra.coordL`, `EuclideanAlgebra.basisVec_mul_basisVec`, `EuclideanAlgebra.genW`,
  `EuclideanAlgebra.genW_pow`, `EuclideanAlgebra.genW_pow_n`, `EuclideanAlgebra.isUnit_genW`,
  `EuclideanAlgebra.inv_genW_pow`, `EuclideanAlgebra.dist_eq_sqrt_sum_sq`,
  `EuclideanAlgebra.detNorm`, `EuclideanAlgebra.detNorm_one`, `EuclideanAlgebra.detNorm_mul`,
  `EuclideanAlgebra.detNorm_smul`, `EuclideanAlgebra.equivComplex`,
  `EuclideanAlgebra.detNorm_two_eq`, `EuclideanAlgebra.mul_eq_zero_iff_two`,
  `EuclideanAlgebra.varsigRow`, `EuclideanAlgebra.norm_varsigRow_eq`,
  `EuclideanAlgebra.coord_mul_eq_inner`, `EuclideanAlgebra.mul_eq_vecMul_varsigMatrix`.

## Source correspondence

All references are to `main.tex` (`arXiv:2107.04896v2`):
- Section 2 (`\label{ss:multiplication}`): `shiftMatrix` through `varsigEquiv`, `varsigAlgEquiv`,
  `algEquivPolyQuot`; Theorem `\label{thm:rfield}` (`rfield_algebra`); Table `\eqref{eqn:mt}`
  (`basisVec_mul_basisVec`).
- Section 3, Remarks 1–5 & Lemma `\label{lm:linear}`: `dist_eq_sqrt_sum_sq`, `detNorm`,
  `equivComplex`, `detNorm_two_eq`, `mul_eq_zero_iff_two`, `varsigRow`, `norm_varsigRow_eq`,
  `coord_mul_eq_inner`, `mul_eq_vecMul_varsigMatrix`.

-/

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_2107_04896

/-- The `n`-dimensional real Euclidean algebra `ℝ_n`: `EuclideanSpace ℝ (Fin n)` equipped with
negacyclic shift multiplication. -/
@[ext]
structure EuclideanAlgebra (n : ℕ) where
  /-- The underlying vector in `EuclideanSpace ℝ (Fin n)`. -/
  toEuclidean : EuclideanSpace ℝ (Fin n)

namespace EuclideanAlgebra

/-! ### Shift matrix and shift endomorphism -/

section ShiftMatrix

/-- The `n × n` negacyclic shift matrix `g` with `1` on the superdiagonal (`i + 1 = j`), `-1`
at `(n - 1, 0)`, and `0` elsewhere. -/
def shiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = j.1 then 1 else if j.1 = 0 ∧ i.1 + 1 = n then -1 else 0

/-- Entrywise formula for `shiftMatrix n`. -/
theorem shiftMatrix_apply (n : ℕ) (i j : Fin n) :
    shiftMatrix n i j =
      if i.1 + 1 = j.1 then 1 else if j.1 = 0 ∧ i.1 + 1 = n then -1 else 0 := rfl

@[simp] theorem shiftMatrix_apply_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    shiftMatrix n i ⟨0, hn⟩ = if i.1 + 1 = n then -1 else 0 := by simp [shiftMatrix_apply]

@[simp] theorem shiftMatrix_apply_of_pos {n : ℕ} {i j : Fin n} (hj : 0 < j.1) :
    shiftMatrix n i j = if i.1 + 1 = j.1 then 1 else 0 := by simp [shiftMatrix_apply, hj.ne']

/-- The negacyclic shift endomorphism on `EuclideanSpace ℝ (Fin n)` induced by `shiftMatrix n`. -/
noncomputable def shiftLinearMap (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (shiftMatrix n)

/-- Defining formula for `shiftLinearMap n`. -/
theorem shiftLinearMap_def (n : ℕ) :
    shiftLinearMap n = Matrix.toEuclideanLin (shiftMatrix n) := rfl

/-- Coordinatewise action of `shiftLinearMap n`. -/
theorem shiftLinearMap_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    shiftLinearMap n x i =
      if hi : i.1 + 1 < n then x ⟨i.1 + 1, hi⟩
      else -x ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := by
  have hi_lt := i.isLt
  have hn0 : 0 < n := Nat.zero_lt_of_lt hi_lt
  rw [shiftLinearMap_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
    · simp
    · intro j _ hj
      simp [shiftMatrix_apply, show i.1 + 1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm), hi.ne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hin : i.1 + 1 = n := by omega
    rw [Finset.sum_eq_single ⟨0, hn0⟩]
    · simp [shiftMatrix_apply, hin, hn0.ne']
    · intro j _ hj
      simp [shiftMatrix_apply, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h),
        show i.1 + 1 ≠ j.1 by omega]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- On `ℝ^n` for `n ≥ 2`, `shiftLinearMap n` sends `e₀` to `-e_{n - 1}`. -/
theorem shiftLinearMap_basisFun_zero {n : ℕ} (hn : 2 ≤ n) :
    shiftLinearMap n (EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩) =
      -EuclideanSpace.basisFun (Fin n) ℝ ⟨n - 1, by omega⟩ := by
  ext i
  rw [shiftLinearMap_apply]
  split_ifs with hi
  · simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.ext_iff]; omega
  · have : i.1 = n - 1 := by omega
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.ext_iff, this]

/-- On `ℝ^n` for `n ≥ 2`, `shiftLinearMap n` sends `e_{k + 1}` to `e_k`. -/
theorem shiftLinearMap_basisFun_succ {n k : ℕ} (hk : k + 1 < n) :
    shiftLinearMap n (EuclideanSpace.basisFun (Fin n) ℝ ⟨k + 1, hk⟩) =
      EuclideanSpace.basisFun (Fin n) ℝ ⟨k, by omega⟩ := by
  ext i
  have hi_lt := i.isLt
  rw [shiftLinearMap_apply]
  split_ifs with hi
  · simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.ext_iff]
    by_cases hik : i.1 = k <;> simp [hik]
  · simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.ext_iff]
    simp [show i.1 ≠ k by omega]

private lemma mul_shiftMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (A * shiftMatrix n) i j =
      if j.1 = 0 then -A i ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt j.isLt) zero_lt_one⟩
      else A i ⟨j.1 - 1, by omega⟩ := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt j.isLt
  rw [Matrix.mul_apply]
  by_cases hj : j.1 = 0
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩]
    · simp [shiftMatrix_apply, hj, hn0.ne', show n - 1 + 1 = n by omega]
    · intro k _ hk
      simp [shiftMatrix_apply, hj, show k.1 + 1 ≠ n from fun h ↦ hk (Fin.ext (by simp; omega))]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj
    simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
    · simp [shiftMatrix_apply_of_pos hj_pos, show j.1 - 1 + 1 = j.1 by omega]
    · intro k _ hk
      simp [shiftMatrix_apply_of_pos hj_pos,
        show k.1 + 1 ≠ j.1 from fun h ↦ hk (Fin.ext (by simp; omega))]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Explicit entrywise formula for `(shiftMatrix n ^ ℓ) i j` when `ℓ < n`. -/
theorem shiftMatrix_pow_apply {n ℓ : ℕ} (hℓ : ℓ < n) (i j : Fin n) :
    (shiftMatrix n ^ ℓ) i j =
      if i.1 + ℓ = j.1 then 1 else if j.1 + n = i.1 + ℓ then -1 else 0 := by
  induction ℓ generalizing i j with
  | zero =>
    have := i.isLt
    simp only [pow_zero, Matrix.one_apply, Fin.ext_iff, add_zero]
    split_ifs <;> first | rfl | omega
  | succ ℓ ih =>
    have hi := i.isLt; have hj_lt := j.isLt
    rw [pow_succ, mul_shiftMatrix_apply]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]; rw [ih (Nat.lt_of_succ_lt hℓ)]; dsimp only
      split_ifs <;> first | contradiction | omega | ring
    · simp only [hj, ↓reduceIte]; rw [ih (Nat.lt_of_succ_lt hℓ)]; dsimp only
      split_ifs <;> first | omega | rfl

/-- Block decomposition of `shiftMatrix n ^ ℓ` for `0 < ℓ ≤ n - 1` as
`[O  I_{n - ℓ}; -I_ℓ  O']`. -/
theorem shiftMatrix_pow_submatrix_eq_fromBlocks {n ℓ : ℕ} (hℓ0 : 0 < ℓ) (hℓn : ℓ ≤ n - 1) :
    (shiftMatrix n ^ ℓ).submatrix
        (finSumFinEquiv.trans (finCongr (by omega : (n - ℓ) + ℓ = n)))
        (finSumFinEquiv.trans (finCongr (by omega : ℓ + (n - ℓ) = n))) =
      Matrix.fromBlocks (0 : Matrix (Fin (n - ℓ)) (Fin ℓ) ℝ) 1 (-1) 0 := by
  have hℓ : ℓ < n := by omega
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> have hi := i.isLt <;> have hj := j.isLt <;>
    simp only [Matrix.submatrix_apply, Equiv.trans_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finCongr_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, Fin.ext_iff] <;>
    rw [shiftMatrix_pow_apply hℓ] <;>
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] <;>
    split_ifs <;> first | omega | simp

/-- Reindexed block form `shiftMatrix n ^ ℓ = reindex e₁ e₂ [O  I_{n - ℓ}; -I_ℓ  O']` for
`0 < ℓ ≤ n - 1`. -/
theorem shiftMatrix_pow_eq_fromBlocks {n ℓ : ℕ} (hℓ0 : 0 < ℓ) (hℓn : ℓ ≤ n - 1) :
    shiftMatrix n ^ ℓ =
      Matrix.reindex
        (finSumFinEquiv.trans (finCongr (by omega : (n - ℓ) + ℓ = n)))
        (finSumFinEquiv.trans (finCongr (by omega : ℓ + (n - ℓ) = n)))
        (Matrix.fromBlocks (0 : Matrix (Fin (n - ℓ)) (Fin ℓ) ℝ) 1 (-1) 0) := by
  let eRow := finSumFinEquiv.trans (finCongr (by omega : (n - ℓ) + ℓ = n))
  let eCol := finSumFinEquiv.trans (finCongr (by omega : ℓ + (n - ℓ) = n))
  ext i j
  have h := congrFun (congrFun (shiftMatrix_pow_submatrix_eq_fromBlocks hℓ0 hℓn)
    (eRow.symm i)) (eCol.symm j)
  simpa [eRow, eCol, Matrix.reindex_apply] using h

/-- `shiftMatrix n ^ n = -1` for every `n`. -/
theorem shiftMatrix_pow_n (n : ℕ) : shiftMatrix n ^ n = -1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Subsingleton.elim _ _
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    ext i j
    have hi := i.isLt; have hj_lt := j.isLt
    rw [show shiftMatrix n ^ n = shiftMatrix n ^ (n - 1) * shiftMatrix n by
      rw [← pow_succ, Nat.sub_add_cancel hn1], mul_shiftMatrix_apply]
    simp only [Matrix.neg_apply, Matrix.one_apply, Fin.ext_iff]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]; rw [shiftMatrix_pow_apply (by omega)]; dsimp only
      split_ifs <;> first | omega | ring
    · simp only [hj, ↓reduceIte]; rw [shiftMatrix_pow_apply (by omega)]; dsimp only
      split_ifs <;> first | omega | simp

/-- `shiftMatrix n ^ (2 * n) = 1` for every `n`. -/
theorem shiftMatrix_pow_two_mul_n (n : ℕ) : shiftMatrix n ^ (2 * n) = 1 := by
  rw [mul_comm, pow_mul, shiftMatrix_pow_n, neg_one_sq]

/-- Periodicity with sign flip: `shiftMatrix n ^ (n + k) = -(shiftMatrix n ^ k)`. -/
theorem shiftMatrix_pow_n_add (n k : ℕ) : shiftMatrix n ^ (n + k) = -(shiftMatrix n ^ k) := by
  rw [pow_add, shiftMatrix_pow_n, neg_one_mul]

end ShiftMatrix

/-! ### The cyclic shift group `G_n` -/

section ShiftGroup

/-- The shift matrix `shiftMatrix n` as a unit in `Matrix (Fin n) (Fin n) ℝ`. -/
def shiftUnit (n : ℕ) : (Matrix (Fin n) (Fin n) ℝ)ˣ where
  val := shiftMatrix n
  inv := shiftMatrix n ^ (2 * n - 1)
  val_inv := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact Subsingleton.elim _ _
    · rw [← pow_succ', Nat.sub_add_cancel (by omega), shiftMatrix_pow_two_mul_n]
  inv_val := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact Subsingleton.elim _ _
    · rw [← pow_succ, Nat.sub_add_cancel (by omega), shiftMatrix_pow_two_mul_n]

@[simp]
theorem coe_shiftUnit (n : ℕ) : (shiftUnit n : Matrix (Fin n) (Fin n) ℝ) = shiftMatrix n := rfl

/-- The cyclic subgroup `G_n` of `(Matrix (Fin n) (Fin n) ℝ)ˣ` generated by `shiftUnit n`. -/
def shiftGroup (n : ℕ) : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  Subgroup.zpowers (shiftUnit n)

/-- Defining formula for `shiftGroup n`. -/
theorem shiftGroup_def (n : ℕ) : shiftGroup n = Subgroup.zpowers (shiftUnit n) := rfl

/-- Membership in `shiftGroup n` means being an integer power of `shiftUnit n`. -/
theorem mem_shiftGroup_iff {n : ℕ} {A : (Matrix (Fin n) (Fin n) ℝ)ˣ} :
    A ∈ shiftGroup n ↔ ∃ k : ℤ, shiftUnit n ^ k = A :=
  Subgroup.mem_zpowers_iff

/-- `shiftGroup n` is cyclic. -/
instance instIsCyclicShiftGroup (n : ℕ) : IsCyclic (shiftGroup n) :=
  Subgroup.isCyclic_zpowers (shiftUnit n)

/-- Commutative group structure on `shiftGroup n`. -/
noncomputable instance instCommGroupShiftGroup (n : ℕ) : CommGroup (shiftGroup n) :=
  { (inferInstance : Group (shiftGroup n)) with
    mul_comm := fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
      exact Subtype.ext ((Commute.refl (shiftUnit n)).zpow_zpow i j) }

/-- For `1 ≤ n`, the multiplicative order of `shiftUnit n` is `2 * n`. -/
theorem orderOf_shiftUnit {n : ℕ} (hn : 1 ≤ n) : orderOf (shiftUnit n) = 2 * n := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨Units.ext (by simpa using shiftMatrix_pow_two_mul_n n), fun k hk_lt hk_pos hpow ↦ ?_⟩
  have hmat := congrArg (fun u : (Matrix (Fin n) (Fin n) ℝ)ˣ ↦
    (u : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩) hpow
  simp only [Units.val_pow_eq_pow_val, coe_shiftUnit, Units.val_one, Matrix.one_apply_eq] at hmat
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · rw [shiftMatrix_pow_apply hkn] at hmat; simp only [zero_add] at hmat
    split_ifs at hmat <;> first | omega | norm_num at hmat
  · rw [shiftMatrix_pow_n] at hmat; norm_num at hmat
  · obtain ⟨m, rfl⟩ : ∃ m, k = n + m := ⟨k - n, (Nat.add_sub_cancel' hnk.le).symm⟩
    rw [shiftMatrix_pow_n_add, Matrix.neg_apply, shiftMatrix_pow_apply (by omega)] at hmat
    simp only [zero_add] at hmat
    split_ifs at hmat <;> first | omega | norm_num at hmat

/-- For `1 ≤ n`, the cyclic shift group `shiftGroup n` has cardinality `2 * n`. -/
theorem natCard_shiftGroup {n : ℕ} (hn : 1 ≤ n) : Nat.card (shiftGroup n) = 2 * n := by
  rw [shiftGroup_def, Nat.card_zpowers, orderOf_shiftUnit hn]

/-- `shiftGroup n` is finite for every `n`. -/
instance instFiniteShiftGroup (n : ℕ) : Finite (shiftGroup n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Finite.of_subsingleton
  · exact Nat.finite_of_card_ne_zero (by rw [natCard_shiftGroup (Nat.pos_of_ne_zero hn)]; omega)

end ShiftGroup

/-! ### The commutative matrix subalgebra `M_n` -/

section ShiftSubalgebra

/-- The real subalgebra `M_n` of `Matrix (Fin n) (Fin n) ℝ` generated by `shiftMatrix n`. -/
noncomputable def shiftSubalgebra (n : ℕ) : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Algebra.adjoin ℝ {shiftMatrix n}

/-- Defining formula for `shiftSubalgebra n`. -/
theorem shiftSubalgebra_def (n : ℕ) :
    shiftSubalgebra n = Algebra.adjoin ℝ {shiftMatrix n} := rfl

/-- Multiplication in `shiftSubalgebra n` is commutative. -/
instance instIsMulCommutativeShiftSubalgebra (n : ℕ) : IsMulCommutative (shiftSubalgebra n) :=
  Algebra.isMulCommutative_adjoin_singleton ℝ (shiftMatrix n)

/-- Commutative ring structure on `shiftSubalgebra n`. -/
noncomputable instance instCommRingShiftSubalgebra (n : ℕ) : CommRing (shiftSubalgebra n) :=
  { (inferInstance : Ring (shiftSubalgebra n)) with
    mul_comm := (instIsMulCommutativeShiftSubalgebra n).is_comm.comm }

/-- `shiftMatrix n` belongs to `shiftSubalgebra n`. -/
theorem shiftMatrix_mem_shiftSubalgebra (n : ℕ) : shiftMatrix n ∈ shiftSubalgebra n :=
  Algebra.self_mem_adjoin_singleton ℝ (shiftMatrix n)

/-- Every natural power `shiftMatrix n ^ k` belongs to `shiftSubalgebra n`. -/
theorem shiftMatrix_pow_mem_shiftSubalgebra (n k : ℕ) : shiftMatrix n ^ k ∈ shiftSubalgebra n :=
  Subalgebra.pow_mem (shiftSubalgebra n) (shiftMatrix_mem_shiftSubalgebra n) k

/-- The underlying `ℝ`-subspace of `shiftSubalgebra n` equals the linear span of
`{shiftMatrix n ^ ℓ | ℓ : Fin n}`. -/
theorem shiftSubalgebra_toSubmodule_eq_span_fin (n : ℕ) :
    (shiftSubalgebra n).toSubmodule =
      Submodule.span ℝ (Set.range fun ℓ : Fin n ↦ shiftMatrix n ^ (ℓ : ℕ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Subsingleton.elim _ _
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [shiftSubalgebra_def, Algebra.adjoin_eq_span, Submodule.span_le]
      intro A hA
      rw [SetLike.mem_coe, Submonoid.mem_closure_singleton] at hA
      obtain ⟨k, rfl⟩ := hA
      have hdecomp : shiftMatrix n ^ k =
          ((-1 : ℝ) ^ (k / n)) • shiftMatrix n ^ (⟨k % n, Nat.mod_lt k hn_pos⟩ : Fin n).1 := by
        calc
          shiftMatrix n ^ k = shiftMatrix n ^ (n * (k / n) + k % n) := by rw [Nat.div_add_mod]
          _ = (shiftMatrix n ^ n) ^ (k / n) * shiftMatrix n ^ (k % n) := by rw [pow_add, pow_mul]
          _ = ((-1 : ℝ) ^ (k / n)) • shiftMatrix n ^ (⟨k % n, Nat.mod_lt k hn_pos⟩ : Fin n).1 := by
            rw [shiftMatrix_pow_n, ← map_one (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ)), ← map_neg,
              ← map_pow, ← Algebra.smul_def]
      rw [SetLike.mem_coe, hdecomp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k % n, Nat.mod_lt k hn_pos⟩, rfl⟩)
    · rintro _ ⟨ℓ, rfl⟩; exact shiftMatrix_pow_mem_shiftSubalgebra n ℓ

/-- The underlying `ℝ`-subspace of `shiftSubalgebra n` equals the linear span of
`{shiftMatrix n ^ ℓ | ℓ : Fin (2 * n)}`. -/
theorem shiftSubalgebra_toSubmodule_eq_span_two_mul (n : ℕ) :
    (shiftSubalgebra n).toSubmodule =
      Submodule.span ℝ (Set.range fun ℓ : Fin (2 * n) ↦ shiftMatrix n ^ (ℓ : ℕ)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [shiftSubalgebra_toSubmodule_eq_span_fin]
    exact Submodule.span_mono (by rintro _ ⟨ℓ, rfl⟩; exact ⟨Fin.castLE (by omega) ℓ, rfl⟩)
  · rintro _ ⟨ℓ, rfl⟩; exact shiftMatrix_pow_mem_shiftSubalgebra n ℓ

private lemma shiftMatrix_pow_zero_row {n : ℕ} (ℓ j : Fin n) :
    (shiftMatrix n ^ (ℓ : ℕ)) ⟨0, Nat.zero_lt_of_lt ℓ.isLt⟩ j = if ℓ = j then 1 else 0 := by
  rw [shiftMatrix_pow_apply ℓ.isLt]
  have hℓ := ℓ.isLt
  simp only [zero_add, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

private lemma linearIndependent_shiftSubalgebra_powers (n : ℕ) :
    LinearIndependent ℝ
      (fun ℓ : Fin n ↦ (⟨shiftMatrix n ^ (ℓ : ℕ), shiftMatrix_pow_mem_shiftSubalgebra n ℓ⟩ :
        shiftSubalgebra n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hj := congrArg (fun A : shiftSubalgebra n ↦
    (A : Matrix (Fin n) (Fin n) ℝ) ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j) hc
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    shiftMatrix_pow_zero_row] at hj
  simpa using hj

/-- The canonical basis `{g⁰, g¹, …, gⁿ⁻¹}` of the matrix subalgebra `M_n = shiftSubalgebra n`. -/
@[no_expose] noncomputable def shiftSubalgebraBasis (n : ℕ) :
    Module.Basis (Fin n) ℝ (shiftSubalgebra n) :=
  Module.Basis.mk (linearIndependent_shiftSubalgebra_powers n) (by
    intro ⟨A, hA⟩ _
    have hmem : A ∈ Submodule.span ℝ (Set.range fun ℓ : Fin n ↦ shiftMatrix n ^ (ℓ : ℕ)) := by
      rw [← shiftSubalgebra_toSubmodule_eq_span_fin]; exact hA
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem ⊢
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, Subtype.ext ?_⟩
    simpa [Finsupp.sum, AddSubmonoidClass.coe_finsetSum] using hc)

@[simp]
theorem shiftSubalgebraBasis_apply (n : ℕ) (ℓ : Fin n) :
    (shiftSubalgebraBasis n ℓ : Matrix (Fin n) (Fin n) ℝ) = shiftMatrix n ^ (ℓ : ℕ) := by
  simp [shiftSubalgebraBasis]

@[simp]
theorem shiftSubalgebraBasis_repr_apply (n : ℕ) (A : shiftSubalgebra n) (j : Fin n) :
    (shiftSubalgebraBasis n).repr A j =
      (A : Matrix (Fin n) (Fin n) ℝ) ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j := by
  have hj := congrArg (fun B : shiftSubalgebra n ↦
    (B : Matrix (Fin n) (Fin n) ℝ) ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j)
    ((shiftSubalgebraBasis n).sum_repr A)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, shiftSubalgebraBasis_apply, shiftMatrix_pow_zero_row] at hj
  simpa using hj

/-- `shiftSubalgebra n` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalShiftSubalgebra (n : ℕ) :
    FiniteDimensional ℝ (shiftSubalgebra n) :=
  Module.Finite.of_basis (shiftSubalgebraBasis n)

/-- The matrix subalgebra `M_n = shiftSubalgebra n` has real dimension `n`. -/
@[simp]
theorem finrank_shiftSubalgebra (n : ℕ) : Module.finrank ℝ (shiftSubalgebra n) = n := by
  rw [Module.finrank_eq_card_basis (shiftSubalgebraBasis n), Fintype.card_fin]

/-- Closure of `M_n = shiftSubalgebra n` under matrix inversion via the Cayley–Hamilton theorem:
if `A ∈ shiftSubalgebra n` and `A.det ≠ 0`, then `A⁻¹ ∈ shiftSubalgebra n`. -/
theorem inv_mem_shiftSubalgebra {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ shiftSubalgebra n) (hdet : A.det ≠ 0) :
    A⁻¹ ∈ shiftSubalgebra n := by
  let p : Polynomial ℝ := A.charpoly
  have haev : A * Polynomial.aeval A p.divX +
      algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (p.coeff 0) = 0 := by
    calc
      A * Polynomial.aeval A p.divX + algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (p.coeff 0)
          = Polynomial.aeval A (Polynomial.X * p.divX + Polynomial.C (p.coeff 0)) := by
            simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      _ = Polynomial.aeval A p := by rw [Polynomial.X_mul_divX_add]
      _ = 0 := Matrix.aeval_self_charpoly A
  have hcoeff0 : p.coeff 0 ≠ 0 := fun h0 ↦
    hdet (by rw [Matrix.det_eq_sign_charpoly_coeff A, h0, mul_zero])
  let B : Matrix (Fin n) (Fin n) ℝ := -(p.coeff 0)⁻¹ • Polynomial.aeval A p.divX
  have hAB : A * B = 1 := by
    have hmul : A * Polynomial.aeval A p.divX =
        -(p.coeff 0 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [← Algebra.algebraMap_eq_smul_one]; exact eq_neg_of_add_eq_zero_left haev
    calc
      A * B = -(p.coeff 0)⁻¹ • (A * Polynomial.aeval A p.divX) := by simp [B]
      _ = ((p.coeff 0)⁻¹ * p.coeff 0) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [hmul, smul_neg, neg_smul, neg_neg, smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ hcoeff0, one_smul]
  have hinv : A⁻¹ = B := by
    calc
      A⁻¹ = A⁻¹ * (A * B) := by rw [hAB, Matrix.mul_one]
      _ = B := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A (Ne.isUnit hdet),
        Matrix.one_mul]
  rw [hinv]
  exact Subalgebra.smul_mem (shiftSubalgebra n)
    (Algebra.adjoin_singleton_le (by simpa [shiftSubalgebra_def] using hA)
      (Polynomial.aeval_mem_adjoin_singleton (R := ℝ) (x := A) (p := p.divX))) _

end ShiftSubalgebra

/-! ### The matrix representation `varsigMatrix` and linear isomorphism `varsigEquiv` -/

section Varsig

/-- The linear representation `ς : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ`
sending `u ↦ ∑ ℓ : Fin n, u ℓ • shiftMatrix n ^ (ℓ : ℕ)`. -/
noncomputable def varsigMatrix (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun u := ∑ ℓ : Fin n, u ℓ • shiftMatrix n ^ (ℓ : ℕ)
  map_add' _ _ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Defining formula for `varsigMatrix`. -/
theorem varsigMatrix_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    varsigMatrix n u = ∑ ℓ : Fin n, u ℓ • shiftMatrix n ^ (ℓ : ℕ) := rfl

/-- Explicit entrywise formula for `varsigMatrix n u i j`: `u (j - i)` if `i ≤ j`, and
`-u (n + j - i)` if `j < i`. -/
theorem varsigMatrix_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    varsigMatrix n u i j =
      if h : i.1 ≤ j.1 then u ⟨j.1 - i.1, by omega⟩
      else -u ⟨n + j.1 - i.1, by omega⟩ := by
  have hi := i.isLt; have hj := j.isLt
  rw [varsigMatrix_def, Matrix.sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j.1 - i.1, by omega⟩]
    · simp [shiftMatrix_pow_apply (by omega : j.1 - i.1 < n), show i.1 + (j.1 - i.1) = j.1 by omega]
    · intro ℓ _ hℓ
      simp [shiftMatrix_pow_apply ℓ.isLt,
        show i.1 + ℓ.1 ≠ j.1 from fun eq ↦ hℓ (Fin.ext (by simp; omega)),
        show j.1 + n ≠ i.1 + ℓ.1 by have := ℓ.isLt; omega]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_single ⟨n + j.1 - i.1, by omega⟩]
    · simp [shiftMatrix_pow_apply (by omega : n + j.1 - i.1 < n),
        show i.1 + (n + j.1 - i.1) ≠ j.1 by omega, show j.1 + n = i.1 + (n + j.1 - i.1) by omega]
    · intro ℓ _ hℓ
      simp [shiftMatrix_pow_apply ℓ.isLt, show i.1 + ℓ.1 ≠ j.1 by omega,
        show j.1 + n ≠ i.1 + ℓ.1 from fun eq ↦ hℓ (Fin.ext (by simp; omega))]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Upper-triangular entries (`i ≤ j`) of `varsigMatrix n u`. -/
theorem varsigMatrix_apply_of_le {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) {i j : Fin n}
    (h : i.1 ≤ j.1) :
    varsigMatrix n u i j = u ⟨j.1 - i.1, by omega⟩ := by
  rw [varsigMatrix_apply, dite_eq_left_of_eq_true (eq_true h)]

/-- Strictly lower-triangular entries (`j < i`) of `varsigMatrix n u`. -/
theorem varsigMatrix_apply_of_lt {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) {i j : Fin n}
    (h : j.1 < i.1) :
    varsigMatrix n u i j = -u ⟨n + j.1 - i.1, by omega⟩ := by
  rw [varsigMatrix_apply, dite_eq_right_of_eq_false (eq_false (not_le.mpr h))]

/-- Row `0` of `varsigMatrix n u` recovers the coordinates of `u`. -/
@[simp]
theorem varsigMatrix_zero_row {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    varsigMatrix n u ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j = u j := by
  rw [varsigMatrix_apply_of_le u (Nat.zero_le _)]; simp

@[simp]
theorem varsigMatrix_single (n : ℕ) (ℓ : Fin n) (r : ℝ) :
    varsigMatrix n (EuclideanSpace.single ℓ r) = r • shiftMatrix n ^ (ℓ : ℕ) := by
  rw [varsigMatrix_def, Finset.sum_eq_single ℓ]
  · simp
  · intro k _ hk; simp [hk]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- `varsigMatrix n` maps the `ℓ`-th standard basis vector to `shiftMatrix n ^ (ℓ : ℕ)`. -/
theorem varsigMatrix_basisFun (n : ℕ) (ℓ : Fin n) :
    varsigMatrix n (EuclideanSpace.basisFun (Fin n) ℝ ℓ) = shiftMatrix n ^ (ℓ : ℕ) := by
  simp [EuclideanSpace.basisFun_apply]

/-- Every matrix `varsigMatrix n u` lies in `shiftSubalgebra n`. -/
theorem varsigMatrix_mem_shiftSubalgebra (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    varsigMatrix n u ∈ shiftSubalgebra n := by
  rw [varsigMatrix_def]
  exact Subalgebra.sum_mem (shiftSubalgebra n) fun ℓ _ ↦
    Subalgebra.smul_mem (shiftSubalgebra n) (shiftMatrix_pow_mem_shiftSubalgebra n ℓ) (u ℓ)

/-- The `ℝ`-linear isomorphism `varsigEquiv n : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] shiftSubalgebra n`
identifying `ℝ^n` with `M_n`. -/
noncomputable def varsigEquiv (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] shiftSubalgebra n :=
  LinearEquiv.ofLinearMap
    { toFun := fun u ↦ ⟨varsigMatrix n u, varsigMatrix_mem_shiftSubalgebra n u⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (varsigMatrix n) u v)
      map_smul' := fun r u ↦ Subtype.ext (map_smul (varsigMatrix n) r u) }
    { toFun := fun A ↦ WithLp.toLp 2 fun j : Fin n ↦
        (A : Matrix (Fin n) (Fin n) ℝ) ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
    (LinearMap.ext fun A ↦ Subtype.ext <| by
      have hsum := (shiftSubalgebraBasis n).sum_repr A
      conv_rhs => rw [← hsum]
      simp [varsigMatrix_def, AddSubmonoidClass.coe_finsetSum])
    (LinearMap.ext fun _ ↦ by ext j; simp)

@[simp]
theorem coe_varsigEquiv (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    (varsigEquiv n u : Matrix (Fin n) (Fin n) ℝ) = varsigMatrix n u := rfl

@[simp]
theorem varsigEquiv_symm_apply (n : ℕ) (A : shiftSubalgebra n) (j : Fin n) :
    (varsigEquiv n).symm A j =
      (A : Matrix (Fin n) (Fin n) ℝ) ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j := rfl

end Varsig

/-! ### Algebraic, Hilbert, topological, and measure-theoretic structure on `EuclideanAlgebra n` -/

section Structure

@[simp] theorem mk_toEuclidean {n : ℕ} (x : EuclideanAlgebra n) :
    (⟨x.toEuclidean⟩ : EuclideanAlgebra n) = x := rfl
@[simp] theorem toEuclidean_mk {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (⟨v⟩ : EuclideanAlgebra n).toEuclidean = v := rfl

/-- `EuclideanAlgebra.toEuclidean` is injective. -/
theorem toEuclidean_injective (n : ℕ) :
    Function.Injective (EuclideanAlgebra.toEuclidean :
      EuclideanAlgebra n → EuclideanSpace ℝ (Fin n)) :=
  fun _ _ h ↦ EuclideanAlgebra.ext h

/-- Commutative ring structure on `EuclideanAlgebra n` transported along `varsigEquiv n`. -/
noncomputable instance instCommRing (n : ℕ) : CommRing (EuclideanAlgebra n) where
  add u v := ⟨u.toEuclidean + v.toEuclidean⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toEuclidean⟩
  sub u v := ⟨u.toEuclidean - v.toEuclidean⟩
  nsmul k u := ⟨k • u.toEuclidean⟩
  zsmul k u := ⟨k • u.toEuclidean⟩
  one := ⟨(varsigEquiv n).symm 1⟩
  mul u v := ⟨(varsigEquiv n).symm (varsigEquiv n u.toEuclidean * varsigEquiv n v.toEuclidean)⟩
  npow k u := ⟨(varsigEquiv n).symm (varsigEquiv n u.toEuclidean ^ k)⟩
  natCast k := ⟨(varsigEquiv n).symm (k : shiftSubalgebra n)⟩
  intCast k := ⟨(varsigEquiv n).symm (k : shiftSubalgebra n)⟩
  add_assoc _ _ _ := EuclideanAlgebra.ext (add_assoc _ _ _)
  zero_add _ := EuclideanAlgebra.ext (zero_add _)
  add_zero _ := EuclideanAlgebra.ext (add_zero _)
  nsmul_zero u := EuclideanAlgebra.ext (zero_smul ℕ u.toEuclidean)
  nsmul_succ k u := EuclideanAlgebra.ext (by
    change (k + 1) • u.toEuclidean = k • u.toEuclidean + u.toEuclidean; rw [add_smul, one_smul])
  zsmul_zero' u := EuclideanAlgebra.ext (zero_smul ℤ u.toEuclidean)
  zsmul_succ' k u := EuclideanAlgebra.ext (by
    change ((k : ℤ) + 1) • u.toEuclidean = (k : ℤ) • u.toEuclidean + u.toEuclidean
    rw [add_smul, one_smul])
  zsmul_neg' k u := EuclideanAlgebra.ext (by
    change Int.negSucc k • u.toEuclidean = -((↑(k + 1) : ℤ) • u.toEuclidean)
    rw [Int.negSucc_eq, neg_smul]; push_cast; rfl)
  neg_add_cancel _ := EuclideanAlgebra.ext (neg_add_cancel _)
  add_comm _ _ := EuclideanAlgebra.ext (add_comm _ _)
  sub_eq_add_neg _ _ := EuclideanAlgebra.ext (sub_eq_add_neg _ _)
  mul_assoc u v w := toEuclidean_injective n (by
    change (varsigEquiv n).symm (varsigEquiv n ((varsigEquiv n).symm (varsigEquiv n u.toEuclidean *
      varsigEquiv n v.toEuclidean)) * varsigEquiv n w.toEuclidean) =
      (varsigEquiv n).symm (varsigEquiv n u.toEuclidean * varsigEquiv n ((varsigEquiv n).symm
        (varsigEquiv n v.toEuclidean * varsigEquiv n w.toEuclidean)))
    simp only [LinearEquiv.apply_symm_apply, mul_assoc])
  one_mul _ := toEuclidean_injective n (by
    change (varsigEquiv n).symm (varsigEquiv n ((varsigEquiv n).symm 1) * _) = _; simp)
  mul_one _ := toEuclidean_injective n (by
    change (varsigEquiv n).symm (_ * varsigEquiv n ((varsigEquiv n).symm 1)) = _; simp)
  zero_mul _ := toEuclidean_injective n (by
    change (varsigEquiv n).symm (varsigEquiv n 0 * _) = 0; simp)
  mul_zero _ := toEuclidean_injective n (by
    change (varsigEquiv n).symm (_ * varsigEquiv n 0) = 0; simp)
  npow_zero _ := toEuclidean_injective n (by
    change (varsigEquiv n).symm (_ ^ 0) = (varsigEquiv n).symm 1; simp)
  npow_succ _ _ := toEuclidean_injective n (by
    change (varsigEquiv n).symm (_ ^ _) =
      (varsigEquiv n).symm (varsigEquiv n ((varsigEquiv n).symm _) * _)
    simp [pow_succ])
  left_distrib _ _ _ := toEuclidean_injective n (by
    change (varsigEquiv n).symm (_ * varsigEquiv n (_ + _)) =
      (varsigEquiv n).symm (_ * _) + (varsigEquiv n).symm (_ * _); simp [mul_add])
  right_distrib _ _ _ := toEuclidean_injective n (by
    change (varsigEquiv n).symm (varsigEquiv n (_ + _) * _) =
      (varsigEquiv n).symm (_ * _) + (varsigEquiv n).symm (_ * _); simp [add_mul])
  natCast_zero := toEuclidean_injective n (by
    change (varsigEquiv n).symm ((0 : ℕ) : shiftSubalgebra n) = 0; simp)
  natCast_succ _ := toEuclidean_injective n (by
    change (varsigEquiv n).symm ((_ + 1 : ℕ) : shiftSubalgebra n) =
      (varsigEquiv n).symm (_ : shiftSubalgebra n) + (varsigEquiv n).symm 1; simp)
  intCast_ofNat _ := rfl
  intCast_negSucc _ := toEuclidean_injective n (by
    change (varsigEquiv n).symm (Int.negSucc _ : shiftSubalgebra n) =
      -((varsigEquiv n).symm ((_ + 1 : ℕ) : shiftSubalgebra n)); simp [Int.cast_negSucc])
  mul_comm _ _ := toEuclidean_injective n (by
    change (varsigEquiv n).symm (_ * _) = (varsigEquiv n).symm (_ * _); rw [mul_comm])

/-- `ℝ`-algebra structure on `EuclideanAlgebra n`. -/
noncomputable instance instAlgebraReal (n : ℕ) : Algebra ℝ (EuclideanAlgebra n) where
  smul r x := ⟨r • x.toEuclidean⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨(varsigEquiv n).symm (algebraMap ℝ (shiftSubalgebra n) r)⟩
      map_one' := toEuclidean_injective n (by
        change (varsigEquiv n).symm (algebraMap ℝ (shiftSubalgebra n) 1) = (varsigEquiv n).symm 1
        simp)
      map_mul' := fun _ _ ↦ toEuclidean_injective n (by
        change (varsigEquiv n).symm (algebraMap ℝ (shiftSubalgebra n) (_ * _)) =
          (varsigEquiv n).symm (varsigEquiv n ((varsigEquiv n).symm _) *
            varsigEquiv n ((varsigEquiv n).symm _)); simp)
      map_zero' := toEuclidean_injective n (by
        change (varsigEquiv n).symm (algebraMap ℝ (shiftSubalgebra n) 0) = 0; simp)
      map_add' := fun _ _ ↦ toEuclidean_injective n (by
        change (varsigEquiv n).symm (algebraMap ℝ (shiftSubalgebra n) (_ + _)) =
          (varsigEquiv n).symm _ + (varsigEquiv n).symm _; simp) }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := toEuclidean_injective n (by
    change _ • _ = (varsigEquiv n).symm (varsigEquiv n ((varsigEquiv n).symm _) * _)
    simp [← Algebra.smul_def])

/-- Euclidean `L²` norm structure on `EuclideanAlgebra n`. -/
noncomputable instance instNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (EuclideanAlgebra n) :=
  fast_instance% NormedAddCommGroup.induced (EuclideanAlgebra n) (EuclideanSpace ℝ (Fin n))
    ({ toFun := EuclideanAlgebra.toEuclidean
       invFun := EuclideanAlgebra.mk
       left_inv := fun ⟨_⟩ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl } : EuclideanAlgebra n ≃+ EuclideanSpace ℝ (Fin n))
    (fun _ _ h ↦ EuclideanAlgebra.ext h)

/-- Real inner product space structure on `EuclideanAlgebra n`. -/
noncomputable instance instInnerProductSpace (n : ℕ) :
    InnerProductSpace ℝ (EuclideanAlgebra n) where
  norm_smul_le r x := by
    change ‖r • x.toEuclidean‖ ≤ ‖r‖ * ‖x.toEuclidean‖; exact norm_smul_le r x.toEuclidean
  inner x y := ⟪x.toEuclidean, y.toEuclidean⟫_ℝ
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.toEuclidean
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.toEuclidean y.toEuclidean
  add_left x y z := InnerProductSpace.add_left x.toEuclidean y.toEuclidean z.toEuclidean
  smul_left x y r := InnerProductSpace.smul_left x.toEuclidean y.toEuclidean r

@[simp] theorem toEuclidean_zero {n : ℕ} : (0 : EuclideanAlgebra n).toEuclidean = 0 := rfl
@[simp] theorem toEuclidean_add {n : ℕ} (x y : EuclideanAlgebra n) :
    (x + y).toEuclidean = x.toEuclidean + y.toEuclidean := rfl
@[simp] theorem toEuclidean_sub {n : ℕ} (x y : EuclideanAlgebra n) :
    (x - y).toEuclidean = x.toEuclidean - y.toEuclidean := rfl
@[simp] theorem toEuclidean_neg {n : ℕ} (x : EuclideanAlgebra n) :
    (-x).toEuclidean = -x.toEuclidean := rfl
@[simp] theorem toEuclidean_smul {n : ℕ} (r : ℝ) (x : EuclideanAlgebra n) :
    (r • x).toEuclidean = r • x.toEuclidean := rfl
@[simp] theorem toEuclidean_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → EuclideanAlgebra n) :
    (∑ i ∈ s, f i).toEuclidean = ∑ i ∈ s, (f i).toEuclidean := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
@[simp] theorem toEuclidean_one {n : ℕ} :
    (1 : EuclideanAlgebra n).toEuclidean = (varsigEquiv n).symm 1 := rfl
@[simp] theorem toEuclidean_mul {n : ℕ} (u v : EuclideanAlgebra n) :
    (u * v).toEuclidean =
      (varsigEquiv n).symm (varsigEquiv n u.toEuclidean * varsigEquiv n v.toEuclidean) := rfl
@[simp] theorem norm_eq_norm_toEuclidean {n : ℕ} (x : EuclideanAlgebra n) :
    ‖x‖ = ‖x.toEuclidean‖ := rfl
@[simp] theorem dist_eq_dist_toEuclidean {n : ℕ} (x y : EuclideanAlgebra n) :
    dist x y = dist x.toEuclidean y.toEuclidean := rfl
@[simp] theorem inner_eq_inner_toEuclidean {n : ℕ} (x y : EuclideanAlgebra n) :
    ⟪x, y⟫_ℝ = ⟪x.toEuclidean, y.toEuclidean⟫_ℝ := rfl

/-- The canonical linear isometry equivalence `EuclideanAlgebra n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`.
-/
noncomputable def toEuclideanEquiv (n : ℕ) :
    EuclideanAlgebra n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := EuclideanAlgebra.toEuclidean
  invFun := EuclideanAlgebra.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp] theorem toEuclideanEquiv_apply {n : ℕ} (x : EuclideanAlgebra n) :
    toEuclideanEquiv n x = x.toEuclidean := rfl
@[simp] theorem toEuclideanEquiv_symm_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (toEuclideanEquiv n).symm v = ⟨v⟩ := rfl

/-- `EuclideanAlgebra n` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (EuclideanAlgebra n) :=
  Module.Finite.equiv (toEuclideanEquiv n).toLinearEquiv.symm
/-- `EuclideanAlgebra n` is a complete metric space. -/
instance instCompleteSpace (n : ℕ) : CompleteSpace (EuclideanAlgebra n) :=
  FiniteDimensional.completeSpace ℝ (EuclideanAlgebra n)
/-- `EuclideanAlgebra n` is a proper metric space. -/
instance instProperSpace (n : ℕ) : ProperSpace (EuclideanAlgebra n) :=
  FiniteDimensional.proper ℝ (EuclideanAlgebra n)
/-- `EuclideanAlgebra n` is locally compact. -/
instance instLocallyCompactSpace (n : ℕ) : LocallyCompactSpace (EuclideanAlgebra n) :=
  inferInstance
/-- `EuclideanAlgebra n` has a second-countable topology. -/
instance instSecondCountableTopology (n : ℕ) : SecondCountableTopology (EuclideanAlgebra n) :=
  inferInstance
/-- Borel measurable space structure on `EuclideanAlgebra n`. -/
noncomputable instance instMeasurableSpace (n : ℕ) : MeasurableSpace (EuclideanAlgebra n) :=
  borel (EuclideanAlgebra n)
/-- `EuclideanAlgebra n` is a Borel space. -/
instance instBorelSpace (n : ℕ) : BorelSpace (EuclideanAlgebra n) := ⟨rfl⟩
/-- Lebesgue measure space structure on `EuclideanAlgebra n`. -/
noncomputable instance instMeasureSpace (n : ℕ) :
    MeasureTheory.MeasureSpace (EuclideanAlgebra n) where
  volume := MeasureTheory.Measure.map (toEuclideanEquiv n).symm
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
/-- Ambient `volume` on `EuclideanAlgebra n` is an additive Haar measure. -/
instance instIsAddHaarMeasureVolume (n : ℕ) :
    MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanAlgebra n)) :=
  (toEuclideanEquiv n).toContinuousLinearEquiv.symm.isAddHaarMeasure_map MeasureTheory.volume

/-- The linear isometry `toEuclideanEquiv n` preserves Lebesgue volume. -/
theorem measurePreserving_toEuclideanEquiv (n : ℕ) :
    MeasureTheory.MeasurePreserving (toEuclideanEquiv n)
      MeasureTheory.volume MeasureTheory.volume where
  measurable := (toEuclideanEquiv n).continuous.measurable
  map_eq := by
    change MeasureTheory.Measure.map (toEuclideanEquiv n)
      (MeasureTheory.Measure.map (toEuclideanEquiv n).symm MeasureTheory.volume) =
      MeasureTheory.volume
    rw [MeasureTheory.Measure.map_map (toEuclideanEquiv n).continuous.measurable
      (toEuclideanEquiv n).symm.continuous.measurable]
    simp

/-- The inverse linear isometry `(toEuclideanEquiv n).symm` preserves Lebesgue volume. -/
theorem measurePreserving_toEuclideanEquiv_symm (n : ℕ) :
    MeasureTheory.MeasurePreserving (toEuclideanEquiv n).symm
      MeasureTheory.volume MeasureTheory.volume where
  measurable := (toEuclideanEquiv n).symm.continuous.measurable
  map_eq := rfl

/-- Extracting raw coordinates `x ↦ x.toEuclidean.ofLp` is measure-preserving onto Lebesgue
measure on `Fin n → ℝ`. -/
theorem measurePreserving_ofLp_toEuclidean (n : ℕ) :
    MeasureTheory.MeasurePreserving (fun x : EuclideanAlgebra n ↦ x.toEuclidean.ofLp)
      MeasureTheory.volume MeasureTheory.volume :=
  (PiLp.volume_preserving_ofLp (Fin n)).comp (measurePreserving_toEuclideanEquiv n)

/-- Multiplication in `EuclideanAlgebra n` as a continuous bilinear map. -/
noncomputable def mulCLM (n : ℕ) :
    EuclideanAlgebra n →L[ℝ] EuclideanAlgebra n →L[ℝ] EuclideanAlgebra n :=
  LinearMap.toContinuousLinearMap
    (((LinearMap.toContinuousLinearMap :
      (EuclideanAlgebra n →ₗ[ℝ] EuclideanAlgebra n) ≃ₗ[ℝ]
        (EuclideanAlgebra n →L[ℝ] EuclideanAlgebra n))).toLinearMap.comp
      (LinearMap.mul ℝ (EuclideanAlgebra n)))

@[simp] theorem mulCLM_apply {n : ℕ} (u v : EuclideanAlgebra n) : mulCLM n u v = u * v := rfl

/-- Multiplication `(u, v) ↦ u * v` in `EuclideanAlgebra n` is smooth (`ContDiff ℝ ∞`). -/
@[fun_prop]
theorem contDiff_mul (n : ℕ) :
    ContDiff ℝ ∞ (fun p : EuclideanAlgebra n × EuclideanAlgebra n ↦ p.1 * p.2) :=
  (mulCLM n).isBoundedBilinearMap.contDiff

/-- Multiplication in `EuclideanAlgebra n` is jointly continuous. -/
instance instContinuousMul (n : ℕ) : ContinuousMul (EuclideanAlgebra n) where
  continuous_mul := (mulCLM n).isBoundedBilinearMap.continuous

/-- `EuclideanAlgebra n` is a topological ring. -/
instance instIsTopologicalRing (n : ℕ) : IsTopologicalRing (EuclideanAlgebra n) where

end Structure

/-! ### Standard basis, coordinates, algebra isomorphisms, and multiplication table -/

section BasisAndAlgebra

/-- The standard basis `{e₀, …, e_{n-1}}` of `EuclideanAlgebra n`. -/
noncomputable def basisFun (n : ℕ) : Module.Basis (Fin n) ℝ (EuclideanAlgebra n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (toEuclideanEquiv n).symm.toLinearEquiv

/-- The `i`-th standard basis vector `e_i` of `EuclideanAlgebra n`. -/
noncomputable def basisVec (n : ℕ) (i : Fin n) : EuclideanAlgebra n :=
  ⟨EuclideanSpace.basisFun (Fin n) ℝ i⟩

@[simp] theorem basisFun_apply (n : ℕ) (i : Fin n) : basisFun n i = basisVec n i := rfl
@[simp] theorem toEuclidean_basisVec (n : ℕ) (i : Fin n) :
    (basisVec n i).toEuclidean = EuclideanSpace.basisFun (Fin n) ℝ i := rfl
@[simp] theorem basisFun_repr (n : ℕ) (x : EuclideanAlgebra n) (i : Fin n) :
    (basisFun n).repr x i = x.toEuclidean i := rfl

theorem basisVec_apply (n : ℕ) (i j : Fin n) :
    (basisVec n i).toEuclidean j = if j = i then 1 else 0 := by
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- The real vector space dimension of `EuclideanAlgebra n` is `n`. -/
@[simp] theorem finrank_euclideanAlgebra (n : ℕ) : Module.finrank ℝ (EuclideanAlgebra n) = n := by
  rw [Module.finrank_eq_card_basis (basisFun n), Fintype.card_fin]

/-- For `1 ≤ n`, the first basis vector `basisVec n ⟨0, hn⟩` is the multiplicative identity `1`. -/
@[simp] theorem basisVec_zero_eq_one {n : ℕ} (hn : 1 ≤ n) :
    basisVec n ⟨0, hn⟩ = 1 := by
  apply toEuclidean_injective
  rw [toEuclidean_basisVec, toEuclidean_one, LinearEquiv.eq_symm_apply]
  apply Subtype.ext
  change varsigMatrix n (EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩) = 1
  rw [varsigMatrix_basisFun, Fin.val_mk, pow_zero]

/-- The `m`-th Euclidean coordinate functional `coord m x = x.toEuclidean m`. -/
def coord {n : ℕ} (m : Fin n) (x : EuclideanAlgebra n) : ℝ :=
  x.toEuclidean m

/-- Defining formula for `coord`. -/
theorem coord_def {n : ℕ} (m : Fin n) (x : EuclideanAlgebra n) :
    coord m x = x.toEuclidean m := rfl

/-- The `m`-th coordinate functional as a continuous `ℝ`-linear map `EuclideanAlgebra n →L[ℝ] ℝ`. -/
noncomputable def coordL {n : ℕ} (m : Fin n) : EuclideanAlgebra n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) m).comp
    (toEuclideanEquiv n).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem coordL_apply {n : ℕ} (m : Fin n) (x : EuclideanAlgebra n) :
    coordL m x = coord m x := rfl
@[simp] theorem coord_zero {n : ℕ} (m : Fin n) : coord m (0 : EuclideanAlgebra n) = 0 := rfl
@[simp] theorem coord_add {n : ℕ} (m : Fin n) (x y : EuclideanAlgebra n) :
    coord m (x + y) = coord m x + coord m y := rfl
@[simp] theorem coord_sub {n : ℕ} (m : Fin n) (x y : EuclideanAlgebra n) :
    coord m (x - y) = coord m x - coord m y := rfl
@[simp] theorem coord_neg {n : ℕ} (m : Fin n) (x : EuclideanAlgebra n) :
    coord m (-x) = -coord m x := rfl
@[simp] theorem coord_smul {n : ℕ} (m : Fin n) (r : ℝ) (x : EuclideanAlgebra n) :
    coord m (r • x) = r * coord m x := rfl
@[simp] theorem coord_basisVec {n : ℕ} (m i : Fin n) :
    coord m (basisVec n i) = if m = i then 1 else 0 := basisVec_apply n i m

/-- Basis expansion `x = ∑ m, coord m x • basisVec n m`. -/
theorem sum_coord_smul_basisVec {n : ℕ} (x : EuclideanAlgebra n) :
    ∑ m : Fin n, coord m x • basisVec n m = x := by
  simpa [coord_def, basisFun_apply] using (basisFun n).sum_repr x

/-- Coordinate projection `coord m` is continuous. -/
@[fun_prop] theorem continuous_coord {n : ℕ} (m : Fin n) : Continuous (coord (n := n) m) :=
  (coordL m).continuous
/-- Coordinate projection `coord m` is `C^k` smooth over `ℝ`. -/
@[fun_prop] theorem contDiff_coord {n : ℕ} (m : Fin n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (coord (n := n) m) :=
  (coordL m).contDiff (𝕜 := ℝ)

/-- The `ℝ`-algebra isomorphism `EuclideanAlgebra n ≃ₐ[ℝ] shiftSubalgebra n`. -/
noncomputable def varsigAlgEquiv (n : ℕ) : EuclideanAlgebra n ≃ₐ[ℝ] shiftSubalgebra n where
  toFun u := varsigEquiv n u.toEuclidean
  invFun A := ⟨(varsigEquiv n).symm A⟩
  left_inv u := by simp
  right_inv A := by simp
  map_mul' u v := by simp
  map_add' u v := by simp
  commutes' r := by
    change varsigEquiv n ((varsigEquiv n).symm (algebraMap ℝ (shiftSubalgebra n) r)) =
      algebraMap ℝ (shiftSubalgebra n) r
    simp

@[simp] theorem varsigAlgEquiv_apply (n : ℕ) (u : EuclideanAlgebra n) :
    varsigAlgEquiv n u = varsigEquiv n u.toEuclidean := rfl
@[simp] theorem varsigAlgEquiv_symm_apply (n : ℕ) (A : shiftSubalgebra n) :
    (varsigAlgEquiv n).symm A = ⟨(varsigEquiv n).symm A⟩ := rfl
@[simp] theorem coe_varsigAlgEquiv (n : ℕ) (u : EuclideanAlgebra n) :
    (varsigAlgEquiv n u : Matrix (Fin n) (Fin n) ℝ) = varsigMatrix n u.toEuclidean := rfl

/-- `varsigAlgEquiv n` sends `basisVec n ℓ` to `shiftMatrix n ^ (ℓ : ℕ)`. -/
theorem coe_varsigAlgEquiv_basisVec (n : ℕ) (ℓ : Fin n) :
    (varsigAlgEquiv n (basisVec n ℓ) : Matrix (Fin n) (Fin n) ℝ) = shiftMatrix n ^ (ℓ : ℕ) := by
  change varsigMatrix n (EuclideanSpace.basisFun (Fin n) ℝ ℓ) = shiftMatrix n ^ (ℓ : ℕ)
  exact varsigMatrix_basisFun n ℓ

private lemma evalShiftQuot_vanish (n : ℕ) (p : Polynomial ℝ)
    (hp : p ∈ Ideal.span {(Polynomial.X : Polynomial ℝ) ^ n + 1}) :
    Polynomial.aeval
      (⟨shiftMatrix n, shiftMatrix_mem_shiftSubalgebra n⟩ : shiftSubalgebra n) p = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  obtain ⟨q, rfl⟩ := hp
  have hroot : (⟨shiftMatrix n, shiftMatrix_mem_shiftSubalgebra n⟩ : shiftSubalgebra n) ^ n +
      1 = 0 := Subtype.ext (by simp [shiftMatrix_pow_n])
  rw [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one, hroot, zero_mul]

private noncomputable def evalShiftQuot (n : ℕ) :
    (Polynomial ℝ ⧸ Ideal.span {(Polynomial.X : Polynomial ℝ) ^ n + 1}) →ₐ[ℝ]
      shiftSubalgebra n :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ n + 1})
    (Polynomial.aeval (⟨shiftMatrix n, shiftMatrix_mem_shiftSubalgebra n⟩ : shiftSubalgebra n))
    (evalShiftQuot_vanish n)

private lemma evalShiftQuot_mk (n : ℕ) (p : Polynomial ℝ) :
    evalShiftQuot n (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ n + 1}) p) =
      Polynomial.aeval
        (⟨shiftMatrix n, shiftMatrix_mem_shiftSubalgebra n⟩ : shiftSubalgebra n) p :=
  AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ n + 1})
      (Polynomial.aeval (⟨shiftMatrix n, shiftMatrix_mem_shiftSubalgebra n⟩ :
        shiftSubalgebra n)) (evalShiftQuot_vanish n)) p

private theorem evalShiftQuot_bijective (n : ℕ) : Function.Bijective (evalShiftQuot n) := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · have htop : (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ 0 + 1} :
          Ideal (Polynomial ℝ)) = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        have hmul := Ideal.mul_mem_left (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ 0 + 1})
          (Polynomial.C (2⁻¹ : ℝ)) (Ideal.subset_span (Set.mem_singleton _))
        have h1 : Polynomial.C (2⁻¹ : ℝ) * ((Polynomial.X : Polynomial ℝ) ^ 0 + 1) = 1 := by
          simp only [pow_zero]; rw [← map_one Polynomial.C, ← map_add, ← map_mul]; norm_num
        rwa [h1] at hmul
      have : Subsingleton (Polynomial ℝ ⧸ Ideal.span {(Polynomial.X : Polynomial ℝ) ^ 0 + 1}) :=
        Ideal.Quotient.subsingleton_iff.mpr htop
      exact fun _ _ _ ↦ Subsingleton.elim _ _
    · rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      let f : Polynomial ℝ := Polynomial.X ^ n + 1
      have hf_monic : f.Monic := Polynomial.monic_X_pow_add_C 1 hn
      let r : Polynomial ℝ := p %ₘ f
      have hr_deg : r.natDegree < n := by
        rcases eq_or_ne r 0 with hr0 | hr0
        · rw [hr0, Polynomial.natDegree_zero]; exact Nat.pos_of_ne_zero hn
        · rw [← Polynomial.natDegree_X_pow_add_C (n := n) (r := (1 : ℝ))]
          exact Polynomial.natDegree_lt_natDegree hr0 (Polynomial.degree_modByMonic_lt p hf_monic)
      have hp_mk : Ideal.Quotient.mk (Ideal.span {f}) p = Ideal.Quotient.mk (Ideal.span {f}) r :=
        Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨p /ₘ f,
          (eq_sub_iff_add_eq'.mpr (Polynomial.modByMonic_add_div p f)).symm⟩)
      have hr_eval : Polynomial.aeval
          (⟨shiftMatrix n, shiftMatrix_mem_shiftSubalgebra n⟩ : shiftSubalgebra n) r = 0 := by
        rw [← evalShiftQuot_mk n r]; simpa [f, ← hp_mk] using hq
      have hr_sum : r = ∑ ℓ : Fin n, Polynomial.C (r.coeff ℓ) * Polynomial.X ^ (ℓ : ℕ) := by
        calc
          r = ∑ i ∈ Finset.range n, Polynomial.monomial i (r.coeff i) :=
            Polynomial.as_sum_range' r n hr_deg
          _ = ∑ ℓ : Fin n, Polynomial.monomial (ℓ : ℕ) (r.coeff ℓ) :=
            (Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.monomial i (r.coeff i)) n).symm
          _ = ∑ ℓ : Fin n, Polynomial.C (r.coeff ℓ) * Polynomial.X ^ (ℓ : ℕ) :=
            Finset.sum_congr rfl fun ℓ _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm
      have hlin : ∑ ℓ : Fin n, r.coeff ℓ • shiftSubalgebraBasis n ℓ = 0 := by
        have hr_eval' : Polynomial.aeval
            (⟨shiftMatrix n, shiftMatrix_mem_shiftSubalgebra n⟩ : shiftSubalgebra n)
            (∑ ℓ : Fin n, Polynomial.C (r.coeff ℓ) * Polynomial.X ^ (ℓ : ℕ)) = 0 := by
          simpa only [← hr_sum] using hr_eval
        simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          ← Algebra.smul_def] at hr_eval'
        convert hr_eval' using 2 with ℓ; ext i j; simp
      have hcoeff : ∀ ℓ : Fin n, r.coeff ℓ = 0 :=
        Fintype.linearIndependent_iff.mp (shiftSubalgebraBasis n).linearIndependent _ hlin
      have hr0 : r = 0 := by rw [hr_sum]; simp [hcoeff]
      rw [hp_mk, hr0, map_zero]
  · intro A
    refine ⟨Ideal.Quotient.mk _ (∑ ℓ : Fin n, Polynomial.C ((shiftSubalgebraBasis n).repr A ℓ) *
      Polynomial.X ^ (ℓ : ℕ)), Subtype.ext ?_⟩
    have hsum := (shiftSubalgebraBasis n).sum_repr A
    change (Polynomial.aeval
      (⟨shiftMatrix n, shiftMatrix_mem_shiftSubalgebra n⟩ : shiftSubalgebra n)
      (∑ ℓ : Fin n, Polynomial.C ((shiftSubalgebraBasis n).repr A ℓ) *
        Polynomial.X ^ (ℓ : ℕ)) : Matrix (Fin n) (Fin n) ℝ) = A
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      ← Algebra.smul_def, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    conv_rhs => rw [← hsum]
    simp [AddSubmonoidClass.coe_finsetSum]

/-- The `ℝ`-algebra isomorphism `EuclideanAlgebra n ≃ₐ[ℝ] Polynomial ℝ ⧸ Ideal.span {X ^ n + 1}`.
-/
@[no_expose] noncomputable def algEquivPolyQuot (n : ℕ) :
    EuclideanAlgebra n ≃ₐ[ℝ] Polynomial ℝ ⧸ Ideal.span {(Polynomial.X : Polynomial ℝ) ^ n + 1} :=
  (varsigAlgEquiv n).trans (AlgEquiv.ofBijective (evalShiftQuot n) (evalShiftQuot_bijective n)).symm

/-- For `n ≥ 2`, `EuclideanAlgebra n` is an `n`-dimensional commutative unital `ℝ`-algebra with
multiplicative identity `basisVec n ⟨0, _⟩`. -/
theorem rfield_algebra {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (EuclideanAlgebra n) = n ∧
      (1 : EuclideanAlgebra n) = basisVec n ⟨0, by omega⟩ ∧
      (∀ u v : EuclideanAlgebra n, u * v = v * u) ∧
      (∀ u : EuclideanAlgebra n,
        u * basisVec n ⟨0, by omega⟩ = u ∧ basisVec n ⟨0, by omega⟩ * u = u) := by
  refine ⟨finrank_euclideanAlgebra n, (basisVec_zero_eq_one (by omega)).symm, mul_comm,
    fun u ↦ ?_⟩
  rw [basisVec_zero_eq_one (by omega), mul_one, one_mul]; exact ⟨rfl, rfl⟩

/-- Multiplication table of the standard basis in `EuclideanAlgebra n`. -/
theorem basisVec_mul_basisVec {n : ℕ} (i j : Fin n) :
    basisVec n i * basisVec n j =
      if h : i.1 + j.1 < n then basisVec n ⟨i.1 + j.1, h⟩
      else -basisVec n ⟨i.1 + j.1 - n, by omega⟩ := by
  apply (varsigAlgEquiv n).injective
  apply Subtype.ext
  have hlhs : ((varsigAlgEquiv n (basisVec n i * basisVec n j) : shiftSubalgebra n) :
      Matrix (Fin n) (Fin n) ℝ) = shiftMatrix n ^ (i.1 + j.1) := by
    rw [map_mul, Subalgebra.coe_mul, coe_varsigAlgEquiv_basisVec, coe_varsigAlgEquiv_basisVec,
      ← pow_add]
  rw [hlhs]
  split_ifs with h
  · exact (coe_varsigAlgEquiv_basisVec n ⟨i.1 + j.1, h⟩).symm
  · have hpow : shiftMatrix n ^ (i.1 + j.1) = -(shiftMatrix n ^ (i.1 + j.1 - n)) := by
      rw [← shiftMatrix_pow_n_add, Nat.add_sub_cancel' (not_lt.mp h)]
    rw [hpow, map_neg, Subalgebra.coe_neg, coe_varsigAlgEquiv_basisVec]

/-- Product of standard basis vectors when `i + j < n`. -/
theorem basisVec_mul_basisVec_of_lt {n : ℕ} {i j : Fin n} (h : i.1 + j.1 < n) :
    basisVec n i * basisVec n j = basisVec n ⟨i.1 + j.1, h⟩ := by
  rw [basisVec_mul_basisVec, dite_eq_left_of_eq_true (eq_true h)]

/-- Product of standard basis vectors when `n ≤ i + j`. -/
theorem basisVec_mul_basisVec_of_le {n : ℕ} {i j : Fin n} (h : n ≤ i.1 + j.1) :
    basisVec n i * basisVec n j = -basisVec n ⟨i.1 + j.1 - n, by omega⟩ := by
  rw [basisVec_mul_basisVec, dite_eq_right_of_eq_false (eq_false (not_lt.mpr h))]

/-- The canonical shift generator `w = basisVec n ⟨1, hn⟩` of `EuclideanAlgebra n` for `n ≥ 2`. -/
noncomputable def genW (n : ℕ) (hn : 2 ≤ n) : EuclideanAlgebra n :=
  basisVec n ⟨1, hn⟩

/-- Defining formula for `genW`. -/
theorem genW_def (n : ℕ) (hn : 2 ≤ n) : genW n hn = basisVec n ⟨1, hn⟩ := rfl

/-- `varsigAlgEquiv n` maps `genW n hn` to `shiftMatrix n`. -/
theorem coe_varsigAlgEquiv_genW (n : ℕ) (hn : 2 ≤ n) :
    (varsigAlgEquiv n (genW n hn) : Matrix (Fin n) (Fin n) ℝ) = shiftMatrix n := by
  simp [genW_def]

/-- For `k < n`, `(genW n hn) ^ k = basisVec n ⟨k, hk⟩`. -/
theorem genW_pow {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k < n) :
    genW n hn ^ k = basisVec n ⟨k, hk⟩ := by
  apply (varsigAlgEquiv n).injective; apply Subtype.ext
  rw [map_pow, Subalgebra.coe_pow, coe_varsigAlgEquiv_genW, coe_varsigAlgEquiv_basisVec]

/-- `(genW n hn) ^ n = -1`. -/
theorem genW_pow_n {n : ℕ} (hn : 2 ≤ n) : genW n hn ^ n = -1 := by
  apply (varsigAlgEquiv n).injective; apply Subtype.ext
  rw [map_pow, Subalgebra.coe_pow, coe_varsigAlgEquiv_genW, map_neg, map_one,
    Subalgebra.coe_neg, OneMemClass.coe_one, shiftMatrix_pow_n]

/-- `(genW n hn) ^ (2 * n) = 1`. -/
theorem genW_pow_two_mul_n {n : ℕ} (hn : 2 ≤ n) : genW n hn ^ (2 * n) = 1 := by
  rw [mul_comm, pow_mul, genW_pow_n hn, neg_one_sq]

/-- For `0 ≤ j ≤ n`, `genW n hn ^ j * (-genW n hn ^ (n - j)) = 1`. -/
theorem genW_pow_mul_neg_pow_sub {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ n) :
    genW n hn ^ j * (-genW n hn ^ (n - j)) = 1 := by
  rw [mul_neg, ← pow_add, Nat.add_sub_cancel' hj, genW_pow_n hn, neg_neg]

/-- `genW n hn` is a unit in `EuclideanAlgebra n`. -/
theorem isUnit_genW {n : ℕ} (hn : 2 ≤ n) : IsUnit (genW n hn) :=
  IsUnit.of_pow_eq_one (genW_pow_two_mul_n hn) (by omega)

/-- For `0 ≤ j ≤ n`, the inverse of `(genW n hn) ^ j` is `-(genW n hn) ^ (n - j)`. -/
theorem inv_genW_pow {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ n) :
    Ring.inverse (genW n hn ^ j) = -genW n hn ^ (n - j) := by
  have hunit : IsUnit (genW n hn ^ j) := (isUnit_genW hn).pow j
  rw [← one_mul (-genW n hn ^ (n - j)), ← Ring.inverse_mul_cancel _ hunit, mul_assoc,
    genW_pow_mul_neg_pow_sub hn hj, mul_one]

/-- Unit-power form of `inv_genW_pow`. -/
theorem unit_genW_zpow_neg {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ n) :
    (((isUnit_genW hn).unit ^ (-(j : ℤ)) : (EuclideanAlgebra n)ˣ) : EuclideanAlgebra n) =
      -genW n hn ^ (n - j) := by
  have hunit : (isUnit_genW hn).unit ^ (-(j : ℤ)) = ((isUnit_genW hn).pow j).unit⁻¹ := by
    rw [zpow_neg, zpow_natCast]; congr 1; ext; simp
  rw [hunit, ← Ring.inverse_unit]
  exact inv_genW_pow hn hj

@[simp]
theorem algEquivPolyQuot_genW {n : ℕ} (hn : 2 ≤ n) :
    algEquivPolyQuot n (genW n hn) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ n + 1}) Polynomial.X := by
  rw [algEquivPolyQuot, AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.ofBijective_apply]
  change varsigAlgEquiv n (genW n hn) = evalShiftQuot n (Ideal.Quotient.mk _ Polynomial.X)
  rw [evalShiftQuot_mk]
  apply Subtype.ext
  rw [coe_varsigAlgEquiv_genW]
  simp

end BasisAndAlgebra

/-! ### Metric, determinant norm, complex case `n = 2`, and linear multiplication form -/

section Remarks

/-- Euclidean distance formula in coordinates: `dist x a = √(∑ j, (coord j x - coord j a) ^ 2)`.
-/
theorem dist_eq_sqrt_sum_sq {n : ℕ} (x a : EuclideanAlgebra n) :
    dist x a = √(∑ j : Fin n, (coord j x - coord j a) ^ 2) := by
  rw [dist_eq_dist_toEuclidean, EuclideanSpace.dist_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Real.dist_eq, sq_abs, coord_def, coord_def]

/-- Euclidean norm formula in coordinates: `‖x‖ = √(∑ j, coord j x ^ 2)`. -/
theorem norm_eq_sqrt_sum_sq {n : ℕ} (x : EuclideanAlgebra n) :
    ‖x‖ = √(∑ j : Fin n, coord j x ^ 2) := by
  simpa [coord_zero] using dist_eq_sqrt_sum_sq x 0

/-- The determinant norm `‖x‖_det := |det ς(x)|` on `EuclideanAlgebra n`. -/
noncomputable def detNorm {n : ℕ} (x : EuclideanAlgebra n) : ℝ :=
  |Matrix.det (varsigMatrix n x.toEuclidean)|

/-- Defining formula for `detNorm`. -/
theorem detNorm_def {n : ℕ} (x : EuclideanAlgebra n) :
    detNorm x = |Matrix.det (varsigMatrix n x.toEuclidean)| := rfl

/-- `detNorm x` is always nonnegative. -/
theorem detNorm_nonneg {n : ℕ} (x : EuclideanAlgebra n) : 0 ≤ detNorm x := abs_nonneg _

@[simp] theorem detNorm_zero {n : ℕ} (hn : 1 ≤ n) : detNorm (0 : EuclideanAlgebra n) = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; simp [detNorm_def]

@[simp] theorem detNorm_one {n : ℕ} : detNorm (1 : EuclideanAlgebra n) = 1 := by
  rw [detNorm_def]
  have h1 : varsigMatrix n (1 : EuclideanAlgebra n).toEuclidean = 1 :=
    congrArg Subtype.val (map_one (varsigAlgEquiv n))
  rw [h1, Matrix.det_one, abs_one]

/-- Multiplicativity of `detNorm`: `detNorm (x * y) = detNorm x * detNorm y`. -/
theorem detNorm_mul {n : ℕ} (x y : EuclideanAlgebra n) :
    detNorm (x * y) = detNorm x * detNorm y := by
  have hmul : varsigMatrix n (x * y).toEuclidean =
      varsigMatrix n x.toEuclidean * varsigMatrix n y.toEuclidean :=
    congrArg Subtype.val (map_mul (varsigAlgEquiv n) x y)
  rw [detNorm_def, hmul, Matrix.det_mul, abs_mul, detNorm_def, detNorm_def]

/-- Homogeneity of `detNorm`: `detNorm (r • x) = |r| ^ n * detNorm x`. -/
theorem detNorm_smul {n : ℕ} (r : ℝ) (x : EuclideanAlgebra n) :
    detNorm (r • x) = |r| ^ n * detNorm x := by
  rw [detNorm_def, toEuclidean_smul, map_smul, Matrix.det_smul, Fintype.card_fin, abs_mul,
    abs_pow, detNorm_def]

/-- `detNorm` is continuous on `EuclideanAlgebra n`. -/
@[fun_prop] theorem continuous_detNorm (n : ℕ) : Continuous (detNorm (n := n)) := by
  unfold detNorm
  let L : EuclideanAlgebra n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (varsigMatrix n).comp (toEuclideanEquiv n).toLinearMap
  exact continuous_abs.comp (Continuous.matrix_det L.continuous_of_finiteDimensional)

/-- An element `x` of `EuclideanAlgebra n` is a unit if and only if `det (varsigMatrix n x) ≠ 0`.
-/
theorem isUnit_iff_det_varsigMatrix_ne_zero {n : ℕ} {x : EuclideanAlgebra n} :
    IsUnit x ↔ (varsigMatrix n x.toEuclidean).det ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    let f : EuclideanAlgebra n →+* Matrix (Fin n) (Fin n) ℝ :=
      (Subalgebra.val (shiftSubalgebra n)).toRingHom.comp (varsigAlgEquiv n).toRingHom
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ((Units.isUnit u).map f))
  · intro hdet
    have hinv : (varsigMatrix n x.toEuclidean)⁻¹ ∈ shiftSubalgebra n :=
      inv_mem_shiftSubalgebra (varsigMatrix_mem_shiftSubalgebra n x.toEuclidean) hdet
    refine isUnit_iff_exists_inv.mpr ⟨(varsigAlgEquiv n).symm
      ⟨(varsigMatrix n x.toEuclidean)⁻¹, hinv⟩, ?_⟩
    apply (varsigAlgEquiv n).injective; apply Subtype.ext
    simpa using Matrix.mul_nonsing_inv _ (Ne.isUnit hdet)

/-- An element `x` of `EuclideanAlgebra n` is a unit if and only if `detNorm x ≠ 0`. -/
theorem isUnit_iff_detNorm_ne_zero {n : ℕ} {x : EuclideanAlgebra n} :
    IsUnit x ↔ detNorm x ≠ 0 := by
  rw [isUnit_iff_det_varsigMatrix_ne_zero, detNorm_def, ne_eq, ← abs_eq_zero]

private lemma varsigMatrix_fin_two (x : EuclideanAlgebra 2) (i j : Fin 2) :
    varsigMatrix 2 x.toEuclidean i j =
      if i = 0 then (if j = 0 then coord 0 x else coord 1 x)
      else (if j = 0 then -coord 1 x else coord 0 x) := by
  fin_cases i <;> fin_cases j <;> simp [varsigMatrix_apply, coord_def]

/-- Explicit `ℝ`-algebra isomorphism `EuclideanAlgebra 2 ≃ₐ[ℝ] ℂ`. -/
noncomputable def equivComplex : EuclideanAlgebra 2 ≃ₐ[ℝ] ℂ where
  toFun x := ⟨coord 0 x, coord 1 x⟩
  invFun z := ⟨WithLp.toLp 2 ![z.re, z.im]⟩
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := Complex.ext rfl rfl
  map_mul' x y := by
    have hmul (j : Fin 2) : coord j (x * y) =
        ((varsigMatrix 2 x.toEuclidean * varsigMatrix 2 y.toEuclidean) 0 j) := by
      have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 j)
        (congrArg Subtype.val (map_mul (varsigAlgEquiv 2) x y))
      simp [coord_def] at h ⊢
    have h0 := hmul 0
    have h1 := hmul 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, varsigMatrix_fin_two] at h0 h1
    apply Complex.ext
    · simp [h0]; ring
    · simp [h1]
  map_add' _ _ := Complex.ext rfl rfl
  commutes' r := by
    have hr : algebraMap ℝ (EuclideanAlgebra 2) r = r • 1 := Algebra.algebraMap_eq_smul_one r
    have h10 : coord 0 (1 : EuclideanAlgebra 2) = 1 := by
      rw [← basisVec_zero_eq_one (by decide : 1 ≤ 2)]; simp
    have h11 : coord 1 (1 : EuclideanAlgebra 2) = 0 := by
      rw [← basisVec_zero_eq_one (by decide : 1 ≤ 2)]; simp
    apply Complex.ext <;> simp [hr, h10, h11]

@[simp] theorem equivComplex_apply (x : EuclideanAlgebra 2) :
    equivComplex x = ⟨coord 0 x, coord 1 x⟩ := rfl
@[simp] theorem equivComplex_symm_apply (z : ℂ) :
    equivComplex.symm z = ⟨WithLp.toLp 2 ![z.re, z.im]⟩ := rfl

/-- For `n = 2`, `detNorm x = x₀² + x₁²`. -/
theorem detNorm_two_eq (x : EuclideanAlgebra 2) :
    detNorm x = coord 0 x ^ 2 + coord 1 x ^ 2 := by
  have hdet : (varsigMatrix 2 x.toEuclidean).det = coord 0 x ^ 2 + coord 1 x ^ 2 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [Matrix.det_fin_two]; simp only [varsigMatrix_fin_two, ↓reduceIte, h10]; ring
  rw [detNorm_def, hdet, abs_of_nonneg (by positivity)]

/-- For `n = 2`, `detNorm x = ‖x‖ ^ 2`. -/
theorem detNorm_two_eq_norm_sq (x : EuclideanAlgebra 2) :
    detNorm x = ‖x‖ ^ 2 := by
  rw [detNorm_two_eq, norm_eq_norm_toEuclidean, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- `EuclideanAlgebra 2` has no nontrivial zero divisors. -/
theorem mul_eq_zero_iff_two (x y : EuclideanAlgebra 2) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  rw [← equivComplex.injective.eq_iff, map_mul, map_zero, mul_eq_zero]
  simp only [← map_zero equivComplex, equivComplex.injective.eq_iff]

/-- The `j`-th column of `varsigMatrix n v.toEuclidean` (equivalently the `j`-th row of
`(varsigMatrix n v.toEuclidean)ᵀ`), viewed as an element of `EuclideanAlgebra n`. -/
noncomputable def varsigRow {n : ℕ} (v : EuclideanAlgebra n) (j : Fin n) :
    EuclideanAlgebra n :=
  ⟨WithLp.toLp 2 fun i ↦ (varsigMatrix n v.toEuclidean)ᵀ j i⟩

/-- Defining formula for `varsigRow`. -/
theorem varsigRow_def {n : ℕ} (v : EuclideanAlgebra n) (j : Fin n) :
    varsigRow v j = ⟨WithLp.toLp 2 fun i ↦ (varsigMatrix n v.toEuclidean)ᵀ j i⟩ := rfl

@[simp] theorem coord_varsigRow {n : ℕ} (v : EuclideanAlgebra n) (j i : Fin n) :
    coord i (varsigRow v j) = (varsigMatrix n v.toEuclidean) i j := rfl

private def flipShiftPerm {n : ℕ} (j : Fin n) : Equiv.Perm (Fin n) where
  toFun i := if h : i.1 ≤ j.1 then ⟨j.1 - i.1, by omega⟩ else ⟨n + j.1 - i.1, by omega⟩
  invFun i := if h : i.1 ≤ j.1 then ⟨j.1 - i.1, by omega⟩ else ⟨n + j.1 - i.1, by omega⟩
  left_inv i := by
    have hi := i.isLt; have hj := j.isLt; ext; dsimp only
    by_cases h1 : i.1 ≤ j.1
    · simp [h1, show j.1 - i.1 ≤ j.1 by omega]; omega
    · simp [h1, show ¬(n + j.1 - i.1 ≤ j.1) by omega]; omega
  right_inv i := by
    have hi := i.isLt; have hj := j.isLt; ext; dsimp only
    by_cases h1 : i.1 ≤ j.1
    · simp [h1, show j.1 - i.1 ≤ j.1 by omega]; omega
    · simp [h1, show ¬(n + j.1 - i.1 ≤ j.1) by omega]; omega

/-- Each row `varsigRow v j` of `(varsigMatrix n v)ᵀ` has the same Euclidean norm as `v`. -/
theorem norm_varsigRow_eq {n : ℕ} (v : EuclideanAlgebra n) (j : Fin n) :
    ‖varsigRow v j‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [norm_eq_norm_toEuclidean, EuclideanSpace.real_norm_sq_eq, varsigRow_def]
  have hsq : ∀ i : Fin n,
      (WithLp.toLp 2 (fun k ↦ (varsigMatrix n v.toEuclidean)ᵀ j k) i) ^ 2 =
        (v.toEuclidean (flipShiftPerm j i)) ^ 2 := by
    intro i; simp only [Matrix.transpose_apply, varsigMatrix_apply, flipShiftPerm, Equiv.coe_fn_mk]
    split_ifs <;> simp
  simp_rw [hsq]
  exact Equiv.sum_comp (flipShiftPerm j) (fun k ↦ (v.toEuclidean k) ^ 2)

/-- The `j`-th coordinate of `u * v` equals the inner product `⟪u, varsigRow v j⟫_ℝ`. -/
theorem coord_mul_eq_inner {n : ℕ} (u v : EuclideanAlgebra n) (j : Fin n) :
    coord j (u * v) = ⟪u, varsigRow v j⟫_ℝ := by
  have hj : (varsigMatrix n (u * v).toEuclidean) ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j =
      (varsigMatrix n u.toEuclidean * varsigMatrix n v.toEuclidean)
        ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j :=
    congrFun (congrFun (congrArg Subtype.val (map_mul (varsigAlgEquiv n) u v)) _) j
  rw [varsigMatrix_zero_row, Matrix.mul_apply] at hj
  rw [coord_def, hj]
  simp only [varsigMatrix_zero_row, inner, star_trivial, varsigRow_def, toEuclidean_mk,
    PiLp.toLp_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Linear matrix representation of multiplication: the raw coordinate vector of `u * v` equals
`v.toEuclidean.ofLp ᵥ* varsigMatrix n u.toEuclidean`. -/
theorem mul_eq_vecMul_varsigMatrix {n : ℕ} (u v : EuclideanAlgebra n) :
    (u * v).toEuclidean.ofLp = Matrix.vecMul v.toEuclidean.ofLp (varsigMatrix n u.toEuclidean) := by
  ext j
  rw [Matrix.vecMul_apply_eq_sum]
  have hmul := coord_mul_eq_inner v u j
  rw [mul_comm v u] at hmul
  rw [← coord_def, hmul]
  simp [PiLp.inner_apply, mul_comm, varsigRow_def]

/-- Euclidean-vector version of `mul_eq_vecMul_varsigMatrix`. -/
theorem toEuclidean_mul_eq_toLp_vecMul {n : ℕ} (u v : EuclideanAlgebra n) :
    (u * v).toEuclidean =
      WithLp.toLp 2 (Matrix.vecMul v.toEuclidean.ofLp (varsigMatrix n u.toEuclidean)) :=
  WithLp.ofLp_injective 2 (mul_eq_vecMul_varsigMatrix u v)

/-- Submultiplicative Euclidean norm bound `‖u * v‖ ≤ √n * ‖u‖ * ‖v‖`. -/
theorem norm_mul_le {n : ℕ} (u v : EuclideanAlgebra n) :
    ‖u * v‖ ≤ √n * ‖u‖ * ‖v‖ := by
  have hsq : ‖u * v‖ ^ 2 ≤ (√n * ‖u‖ * ‖v‖) ^ 2 := by
    calc
      ‖u * v‖ ^ 2 = ∑ j : Fin n, (coord j (u * v)) ^ 2 := by
        rw [norm_eq_norm_toEuclidean, EuclideanSpace.real_norm_sq_eq]; rfl
      _ = ∑ j : Fin n, ⟪u, varsigRow v j⟫_ℝ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [coord_mul_eq_inner]
      _ ≤ ∑ j : Fin n, (‖u‖ * ‖varsigRow v j‖) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          sq_le_sq.mpr (by simpa using abs_real_inner_le_norm u (varsigRow v j))
      _ = ∑ _j : Fin n, (‖u‖ * ‖v‖) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_varsigRow_eq]
      _ = n * (‖u‖ * ‖v‖) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (√n * ‖u‖ * ‖v‖) ^ 2 := by
        rw [mul_assoc, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_pow]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- In the standard basis `basisFun n`, left multiplication `x ↦ u * x` has matrix
`(varsigMatrix n u.toEuclidean)ᵀ`. -/
theorem toMatrix_mulLeft {n : ℕ} (u : EuclideanAlgebra n) :
    LinearMap.toMatrix (basisFun n) (basisFun n) (LinearMap.mul ℝ (EuclideanAlgebra n) u) =
      (varsigMatrix n u.toEuclidean)ᵀ := by
  ext j i
  rw [LinearMap.toMatrix_apply, Matrix.transpose_apply, LinearMap.mul_apply', basisFun_apply,
    basisFun_repr, ← coord_def]
  have h := congrFun (mul_eq_vecMul_varsigMatrix u (basisVec n i)) j
  rw [← coord_def] at h
  rw [h, Matrix.vecMul_apply_eq_sum]
  simp

/-- The determinant of left multiplication `x ↦ u * x` equals `Matrix.det (varsigMatrix n u)`. -/
theorem det_mulLeft {n : ℕ} (u : EuclideanAlgebra n) :
    (LinearMap.mul ℝ (EuclideanAlgebra n) u).det = Matrix.det (varsigMatrix n u.toEuclidean) := by
  rw [← LinearMap.det_toMatrix (basisFun n), toMatrix_mulLeft, Matrix.det_transpose]

end Remarks

end EuclideanAlgebra

end Papers.arxiv_2107_04896
