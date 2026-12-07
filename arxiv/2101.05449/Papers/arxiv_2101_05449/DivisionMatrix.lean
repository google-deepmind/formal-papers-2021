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

public import PaperLib.RingTheory.LocalRing.Semilocal.Semipotent
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2101_05449.Defs

import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# Hessenberg Matrix Powers, Block-Unit Conjugation, and Single-Row `2`-Nilgood Matrices

Over a division ring `D`, nilpotent matrices need not have zero trace, and matrix trace is not
invariant under similarity when `D` is noncommutative. To analyze sums of two nilpotents in
matrix rings `Matrix (Fin n) (Fin n) D` and in right orders thereof, Breaz and Zhou study powers of
unit-subdiagonal upper Hessenberg matrices and block-diagonal similarity transformations fixing the
first basis coordinate.

This module establishes the matrix-theoretic lemmas over rings and division rings:

* **Powers of unit-subdiagonal upper Hessenberg matrices**: for any `n × n` matrix `A` over a ring
  `R` with `1` on the first subdiagonal (`i.1 = j.1 + 1`) and `0` strictly below it
  (`j.1 + 1 < i.1`), the power `A ^ k` vanishes below the `k`-th subdiagonal, equals `1` on the
  `k`-th subdiagonal, and has partial diagonal sums along the `(k - 1)`-th subdiagonal; in
  particular, `(A ^ n) (n - 1) 0 = Matrix.trace A` for `2 ≤ n`.
* **Block-unit Hessenberg reduction over division rings**: if `2 ≤ n` and `X` is an `n × n` matrix
  over a division ring `D` whose first column has a nonzero entry below row `0`, there exists an
  invertible block-diagonal matrix `U = diag(1, V)` (`V ∈ GL_{n - 1}(D)`) and an integer
  `1 < k ≤ n` putting the leading `k × k` block of `U X U⁻¹` into unit-subdiagonal upper Hessenberg
  form while annihilating its bottom-left `(n - k) × k` block.
* **Single-row matrices as sums of two nilpotents**: an `n × n` matrix `A` over a division ring `D`
  supported in a single row `k` is a sum of two nilpotent matrices if and only if `A k k = 0`.

## Main declarations

* `Papers.arxiv_2101_05449.matrix_pow_eq_zero_of_isNilpotent`: every nilpotent `n × n` matrix `A`
  over a division ring satisfies `A ^ n = 0`.
* `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg`,
  `Papers.arxiv_2101_05449.isUnitSubdiagUpperHessenberg_def`,
  `Papers.arxiv_2101_05449.isUnitSubdiagUpperHessenberg_iff`,
  `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg.pow_apply_eq_zero`,
  `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg.pow_apply_eq_one`,
  `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg.pow_apply_eq_sum_diag`,
  `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg.pow_apply_col_zero`,
  `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg.pow_self_last_zero_eq_trace`:
  unit-subdiagonal upper Hessenberg matrices and subdiagonal/trace formulas for their powers.
* `Papers.arxiv_2101_05449.exists_blockUnit_conj_upperHessenberg`: similarity conjugation by
  `U = diag(1, V)` into block upper-triangular Hessenberg form over a division ring.
* `Papers.arxiv_2101_05449.isTwoNilgoodElem_iff_diag_eq_zero_of_single_row`: characterization of
  single-row matrices that are sums of two nilpotents over a division ring.

## Source correspondence

* `main.tex`, Section 3 (lines 233--367):
  * `` (lines 233--242): `Papers.arxiv_2101_05449.matrix_pow_eq_zero_of_isNilpotent`
    (recalling `Matrix.pow_eq_zero_of_isNilpotent` from
    `PaperLib.RingTheory.Semilocal.Semipotent`).
  * `` (lines 245--258): `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg`,
    `Papers.arxiv_2101_05449.isUnitSubdiagUpperHessenberg_def`,
    `Papers.arxiv_2101_05449.isUnitSubdiagUpperHessenberg_iff`,
    `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg.pow_apply_eq_zero`,
    `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg.pow_apply_eq_one`,
    `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg.pow_apply_eq_sum_diag`,
    `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg.pow_apply_col_zero`,
    `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg.pow_self_last_zero_eq_trace`.
  * `` (lines 259--338):
    `Papers.arxiv_2101_05449.exists_blockUnit_conj_upperHessenberg`.
  * `` (lines 344--367):
    `Papers.arxiv_2101_05449.isTwoNilgoodElem_iff_diag_eq_zero_of_single_row`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05449

open scoped BigOperators Matrix

/-- **Lemma 3.3 (``)**: if `A : Matrix (Fin n) (Fin n) D` over a division ring `D`
is nilpotent, then `A ^ n = 0`. -/
theorem matrix_pow_eq_zero_of_isNilpotent {D : Type*} [DivisionRing D] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) D} (hA : IsNilpotent A) : A ^ n = 0 :=
  PaperLib.Matrix.pow_eq_zero_of_isNilpotent hA

/-! ### Unit-subdiagonal upper Hessenberg matrices and their powers -/

section UpperHessenbergDefs

variable {R : Type*} [Zero R] [One R] {n : ℕ}

/-- An `n × n` matrix `A` is *unit-subdiagonal upper Hessenberg* if every entry on the first
subdiagonal (`i.1 = j.1 + 1`) equals `1` and every entry strictly below the first subdiagonal
(`j.1 + 1 < i.1`) equals `0`. -/
@[expose] def IsUnitSubdiagUpperHessenberg (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j : Fin n, i.1 = j.1 + 1 → A i j = 1) ∧ (∀ i j : Fin n, j.1 + 1 < i.1 → A i j = 0)

/-- Definitional expansion of `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg`. -/
theorem isUnitSubdiagUpperHessenberg_def (A : Matrix (Fin n) (Fin n) R) :
    IsUnitSubdiagUpperHessenberg A =
      ((∀ i j : Fin n, i.1 = j.1 + 1 → A i j = 1) ∧
        (∀ i j : Fin n, j.1 + 1 < i.1 → A i j = 0)) := rfl

/-- Unfolding characterization of `Papers.arxiv_2101_05449.IsUnitSubdiagUpperHessenberg`. -/
@[grind =]
theorem isUnitSubdiagUpperHessenberg_iff {A : Matrix (Fin n) (Fin n) R} :
    IsUnitSubdiagUpperHessenberg A ↔
      (∀ i j : Fin n, i.1 = j.1 + 1 → A i j = 1) ∧
        (∀ i j : Fin n, j.1 + 1 < i.1 → A i j = 0) := Iff.rfl

end UpperHessenbergDefs

section UpperHessenbergPowers

variable {R : Type*} [Ring R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}

/-- If `A` is unit-subdiagonal upper Hessenberg, every entry of `A ^ k` strictly below the `k`-th
subdiagonal (`j.1 + k < i.1`) vanishes. -/
theorem IsUnitSubdiagUpperHessenberg.pow_apply_eq_zero (hA : IsUnitSubdiagUpperHessenberg A) :
    ∀ {k : ℕ} {i j : Fin n}, j.1 + k < i.1 → (A ^ k) i j = 0
  | 0, i, j, hij => by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [hne]
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : j.1 + 1 < s.1
    · rw [(isUnitSubdiagUpperHessenberg_iff.mp hA).2 s j hs, mul_zero]
    · rw [hA.pow_apply_eq_zero (by omega : s.1 + k < i.1), zero_mul]

/-- If `A` is unit-subdiagonal upper Hessenberg, every entry of `A ^ k` on the `k`-th subdiagonal
(`i.1 = j.1 + k`) equals `1`. -/
theorem IsUnitSubdiagUpperHessenberg.pow_apply_eq_one (hA : IsUnitSubdiagUpperHessenberg A) :
    ∀ {k : ℕ} {i j : Fin n}, i.1 = j.1 + k → (A ^ k) i j = 1
  | 0, i, j, hij => by
    have heq : i = j := Fin.ext (by omega)
    simp [heq]
  | k + 1, i, j, hij => by
    have hj1 : j.1 + 1 < n := by omega
    let s₀ : Fin n := ⟨j.1 + 1, hj1⟩
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_eq_single s₀]
    · rw [hA.pow_apply_eq_one (show i.1 = s₀.1 + k by dsimp [s₀]; omega),
        (isUnitSubdiagUpperHessenberg_iff.mp hA).1 s₀ j rfl, mul_one]
    · intro s hs
      have hs_ne : s.1 ≠ j.1 + 1 := fun h ↦ hs (Fin.ext h)
      by_cases hlt : j.1 + 1 < s.1
      · rw [(isUnitSubdiagUpperHessenberg_iff.mp hA).2 s j hlt, mul_zero]
      · rw [hA.pow_apply_eq_zero (by omega : s.1 + k < i.1), zero_mul]

/-- If `A` is unit-subdiagonal upper Hessenberg, every entry of `A ^ k` on the `(k - 1)`-th
subdiagonal (`i.1 + 1 = j.1 + k`) equals the partial diagonal sum `∑_{j ≤ m ≤ i} A m m`. -/
theorem IsUnitSubdiagUpperHessenberg.pow_apply_eq_sum_diag (hA : IsUnitSubdiagUpperHessenberg A) :
    ∀ {k : ℕ} {i j : Fin n}, i.1 + 1 = j.1 + k →
      (A ^ k) i j = ∑ m : Fin n with j.1 ≤ m.1 ∧ m.1 ≤ i.1, A m m
  | 0, i, j, hij => by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    have hemp : ({m : Fin n | j.1 ≤ m.1 ∧ m.1 ≤ i.1} : Finset (Fin n)) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [pow_zero, Matrix.one_apply_ne hne, hemp, Finset.sum_empty]
  | k + 1, i, j, hij => by
    have hik : i.1 = j.1 + k := by omega
    rw [pow_succ, Matrix.mul_apply]
    by_cases hj1 : j.1 + 1 < n
    · let s₁ : Fin n := ⟨j.1 + 1, hj1⟩
      have hjs₁ : j ≠ s₁ := fun h ↦ by
        have := congrArg Fin.val h
        dsimp [s₁] at this
        omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjs₁.symm, Finset.mem_univ s₁⟩)]
      have hrest :
          ∑ s ∈ (Finset.univ.erase j).erase s₁, (A ^ k) i s * A s j = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hs_ne_s₁ : s ≠ s₁ := (Finset.mem_erase.mp hs).1
        have hs_ne_j : s ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        have hs_val1 : s.1 ≠ j.1 + 1 := fun h ↦ hs_ne_s₁ (Fin.ext h)
        have hs_val0 : s.1 ≠ j.1 := fun h ↦ hs_ne_j (Fin.ext h)
        by_cases hlt : j.1 + 1 < s.1
        · rw [(isUnitSubdiagUpperHessenberg_iff.mp hA).2 s j hlt, mul_zero]
        · rw [hA.pow_apply_eq_zero (by omega : s.1 + k < i.1), zero_mul]
      rw [hrest, add_zero, hA.pow_apply_eq_one hik, one_mul,
        (isUnitSubdiagUpperHessenberg_iff.mp hA).1 s₁ j rfl, mul_one,
        hA.pow_apply_eq_sum_diag (show i.1 + 1 = s₁.1 + k by dsimp [s₁]; omega)]
      have hj_mem : j ∈ ({m : Fin n | j.1 ≤ m.1 ∧ m.1 ≤ i.1} : Finset (Fin n)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [← Finset.add_sum_erase _ _ hj_mem]
      congr 2
      ext m
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, s₁]
      omega
    · have hij_eq : i = j := Fin.ext (by omega)
      subst hij_eq
      have hk0 : k = 0 := by omega
      subst hk0
      rw [Fintype.sum_eq_single i]
      · rw [pow_zero, Matrix.one_apply_eq, one_mul]
        have hsing : ({m : Fin n | i.1 ≤ m.1 ∧ m.1 ≤ i.1} : Finset (Fin n)) = {i} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hsing, Finset.sum_singleton]
      · intro s hs
        rw [pow_zero, Matrix.one_apply_ne hs.symm, zero_mul]

/-- For `1 ≤ k ≤ n`, the `(k - 1, 0)`-entry of `A ^ k` for a unit-subdiagonal upper Hessenberg
matrix `A` equals the sum of its first `k` diagonal entries. -/
theorem IsUnitSubdiagUpperHessenberg.pow_apply_col_zero (hA : IsUnitSubdiagUpperHessenberg A)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (A ^ k) ⟨k - 1, by omega⟩ ⟨0, by omega⟩ = ∑ m : Fin n with m.1 < k, A m m := by
  rw [hA.pow_apply_eq_sum_diag (by simp; omega)]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- For `2 ≤ n`, the `(n - 1, 0)`-entry of `A ^ n` for a unit-subdiagonal upper Hessenberg matrix
`A` equals `Matrix.trace A`. -/
theorem IsUnitSubdiagUpperHessenberg.pow_self_last_zero_eq_trace
    (hA : IsUnitSubdiagUpperHessenberg A) (hn : 2 ≤ n) :
    (A ^ n) ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = Matrix.trace A := by
  rw [hA.pow_apply_col_zero (by omega) le_rfl]
  have huniv : ({m : Fin n | m.1 < n} : Finset (Fin n)) = Finset.univ := by
    ext m
    simp
  rw [huniv]
  rfl

end UpperHessenbergPowers

/-! ### Block-unit similarity into upper Hessenberg form over division rings -/

section BlockUpperHessenberg

private def liftTailMatrix {R : Type*} [Zero R] [One R] (N d : ℕ)
    (W : Matrix (Fin (N - d)) (Fin (N - d)) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦
    if hi : d ≤ i.1 then
      if hj : d ≤ j.1 then
        W ⟨i.1 - d, by omega⟩ ⟨j.1 - d, by omega⟩
      else 0
    else if i = j then 1 else 0

private lemma liftTailMatrix_apply_of_lt_left {R : Type*} [Zero R] [One R] {N d : ℕ}
    (W : Matrix (Fin (N - d)) (Fin (N - d)) R) {i j : Fin N} (hi : i.1 < d) :
    liftTailMatrix N d W i j = if i = j then 1 else 0 := by
  have hni : ¬ d ≤ i.1 := by omega
  simp [liftTailMatrix, hni]

private lemma liftTailMatrix_apply_of_lt_right {R : Type*} [Zero R] [One R] {N d : ℕ}
    (W : Matrix (Fin (N - d)) (Fin (N - d)) R) {i j : Fin N} (hj : j.1 < d) :
    liftTailMatrix N d W i j = if i = j then 1 else 0 := by
  have hnj : ¬ d ≤ j.1 := by omega
  by_cases hi : d ≤ i.1
  · have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [liftTailMatrix, hi, hnj, hne]
  · simp [liftTailMatrix, hi]

private lemma liftTailMatrix_apply_of_le {R : Type*} [Zero R] [One R] {N d : ℕ}
    (W : Matrix (Fin (N - d)) (Fin (N - d)) R) {i j : Fin N} (hi : d ≤ i.1) (hj : d ≤ j.1) :
    liftTailMatrix N d W i j = W ⟨i.1 - d, by omega⟩ ⟨j.1 - d, by omega⟩ := by
  simp [liftTailMatrix, hi, hj]

private lemma liftTailMatrix_one {R : Type*} [Zero R] [One R] (N d : ℕ) :
    liftTailMatrix N d (1 : Matrix (Fin (N - d)) (Fin (N - d)) R) = 1 := by
  ext i j
  by_cases hi : d ≤ i.1
  · by_cases hj : d ≤ j.1
    · rw [liftTailMatrix_apply_of_le _ hi hj]
      simp only [Matrix.one_apply, Fin.ext_iff]
      split_ifs with h1 h2
      · rfl
      · exfalso; exact h2 (by omega)
      · exfalso; exact h1 (by omega)
      · rfl
    · rw [liftTailMatrix_apply_of_lt_right _ (by omega)]
      simp only [Matrix.one_apply]
  · rw [liftTailMatrix_apply_of_lt_left _ (by omega)]
    simp only [Matrix.one_apply]

private lemma liftTailMatrix_mul {R : Type*} [Semiring R] (N d : ℕ)
    (W₁ W₂ : Matrix (Fin (N - d)) (Fin (N - d)) R) :
    liftTailMatrix N d (W₁ * W₂) = liftTailMatrix N d W₁ * liftTailMatrix N d W₂ := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : d ≤ i.1
  · by_cases hj : d ≤ j.1
    · rw [liftTailMatrix_apply_of_le _ hi hj, Matrix.mul_apply]
      have hsplit :
          ∑ s : Fin N, liftTailMatrix N d W₁ i s * liftTailMatrix N d W₂ s j =
            ∑ s : Fin N with d ≤ s.1, liftTailMatrix N d W₁ i s * liftTailMatrix N d W₂ s j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs with hs
        · rfl
        · rw [liftTailMatrix_apply_of_lt_right _ (by omega)]
          have hne : i ≠ s := fun h ↦ by subst h; omega
          simp [hne]
      rw [hsplit]
      refine Finset.sum_bij (fun (t : Fin (N - d)) _ ↦ (⟨d + t.1, by omega⟩ : Fin N))
        (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, show d ≤ d + t.1 by omega⟩)
        (fun t₁ _ t₂ _ h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega))
        (fun s hs ↦ ⟨⟨s.1 - d, by
          have hs' : d ≤ s.1 := (Finset.mem_filter.mp hs).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by
            have hs' : d ≤ s.1 := (Finset.mem_filter.mp hs).2; dsimp; omega)⟩)
        (fun t _ ↦ ?_)
      rw [liftTailMatrix_apply_of_le _ hi (by dsimp; omega),
        liftTailMatrix_apply_of_le _ (by dsimp; omega) hj]
      have ht : (⟨d + t.1 - d, by omega⟩ : Fin (N - d)) = t := Fin.ext (by dsimp; omega)
      simp only [ht]
    · rw [liftTailMatrix_apply_of_lt_right _ (by omega)]
      have hne : i ≠ j := fun h ↦ by subst h; omega
      simp only [hne, ↓reduceIte]
      refine (Finset.sum_eq_zero fun s _ ↦ ?_).symm
      by_cases hs : d ≤ s.1
      · rw [liftTailMatrix_apply_of_lt_right W₂ (by omega)]
        have hsj : s ≠ j := fun h ↦ by subst h; omega
        simp [hsj]
      · rw [liftTailMatrix_apply_of_lt_right W₁ (by omega)]
        have his : i ≠ s := fun h ↦ by subst h; omega
        simp [his]
  · rw [liftTailMatrix_apply_of_lt_left _ (by omega), Fintype.sum_eq_single i]
    · rw [liftTailMatrix_apply_of_lt_left _ (by omega),
        liftTailMatrix_apply_of_lt_left _ (by omega)]
      simp only [↓reduceIte, one_mul]
    · intro s hs
      rw [liftTailMatrix_apply_of_lt_left _ (by omega)]
      simp only [hs.symm, ↓reduceIte, zero_mul]

private def liftTailMonoidHom {R : Type*} [Semiring R] (N d : ℕ) :
    Matrix (Fin (N - d)) (Fin (N - d)) R →* Matrix (Fin N) (Fin N) R where
  toFun := liftTailMatrix N d
  map_one' := liftTailMatrix_one N d
  map_mul' := liftTailMatrix_mul N d

private def liftTailUnit {R : Type*} [Semiring R] (N d : ℕ) :
    (Matrix (Fin (N - d)) (Fin (N - d)) R)ˣ →* (Matrix (Fin N) (Fin N) R)ˣ :=
  Units.map (liftTailMonoidHom N d)

private lemma liftTailMatrix_succ_comp {R : Type*} [Zero R] [One R] {n l : ℕ} (hn : 1 ≤ n)
    (W : Matrix (Fin ((n - 1) - l)) (Fin ((n - 1) - l)) R) (i j : Fin n) :
    liftTailMatrix n 1 (liftTailMatrix (n - 1) l W) i j =
      if hi : l + 1 ≤ i.1 then
        if hj : l + 1 ≤ j.1 then
          W ⟨i.1 - (l + 1), by omega⟩ ⟨j.1 - (l + 1), by omega⟩
        else 0
      else if i = j then 1 else 0 := by
  by_cases hi1 : 1 ≤ i.1
  · by_cases hj1 : 1 ≤ j.1
    · rw [liftTailMatrix_apply_of_le _ hi1 hj1]
      by_cases hil : l + 1 ≤ i.1
      · by_cases hjl : l + 1 ≤ j.1
        · simp only [hil, hjl, ↓reduceDIte]
          rw [liftTailMatrix_apply_of_le W (by dsimp; omega) (by dsimp; omega)]
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        · simp only [hil, hjl, ↓reduceDIte]
          rw [liftTailMatrix_apply_of_lt_right W (by dsimp; omega)]
          have hne : (⟨i.1 - 1, by omega⟩ : Fin (n - 1)) ≠ ⟨j.1 - 1, by omega⟩ :=
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
      · simp only [hil, ↓reduceDIte]
        rw [liftTailMatrix_apply_of_lt_left W (by dsimp; omega)]
        simp only [Fin.ext_iff]
        split_ifs with h1 h2
        · rfl
        · exfalso; exact h2 (by omega)
        · exfalso; exact h1 (by omega)
        · rfl
    · rw [liftTailMatrix_apply_of_lt_right _ (by omega)]
      by_cases hil : l + 1 ≤ i.1
      · have hnjl : ¬ l + 1 ≤ j.1 := by omega
        have hne : i ≠ j := fun h ↦ by subst h; omega
        simp [hil, hnjl, hne]
      · simp [hil]
  · rw [liftTailMatrix_apply_of_lt_left _ (by omega)]
    have hnil : ¬ l + 1 ≤ i.1 := by omega
    simp [hnil]

private lemma exists_unit_mulVec_eq_single_zero {D : Type*} [DivisionRing D] {m : ℕ}
    (hm : 1 ≤ m) {v : Fin m → D} (hv : ∃ r : Fin m, v r ≠ 0) :
    ∃ W : (Matrix (Fin m) (Fin m) D)ˣ,
      ∀ i : Fin m, (W.1 *ᵥ v) i = if i.1 = 0 then 1 else 0 := by
  classical
  obtain ⟨r, hr⟩ := hv
  let z₀ : Fin m := ⟨0, hm⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap z₀ r
  let P : Matrix (Fin m) (Fin m) D := Matrix.of fun i j ↦ if j = σ i then 1 else 0
  have hPP : P * P = 1 := by
    ext i k
    rw [Matrix.mul_apply, Fintype.sum_eq_single (σ i)]
    · simp [P, σ, Matrix.one_apply, eq_comm]
    · intro j hj
      simp [P, hj]
  let P_u : (Matrix (Fin m) (Fin m) D)ˣ := ⟨P, P, hPP, hPP⟩
  let S : Matrix (Fin m) (Fin m) D := Matrix.diagonal fun i ↦ if i = z₀ then (v r)⁻¹ else 1
  let S_inv : Matrix (Fin m) (Fin m) D := Matrix.diagonal fun i ↦ if i = z₀ then v r else 1
  have hSS₁ : S * S_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij hiz₀
    · exact inv_mul_cancel₀ hr
    · exact mul_one 1
    · rfl
  have hSS₂ : S_inv * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij hiz₀
    · exact mul_inv_cancel₀ hr
    · exact mul_one 1
    · rfl
  let S_u : (Matrix (Fin m) (Fin m) D)ˣ := ⟨S, S_inv, hSS₁, hSS₂⟩
  let w : Fin m → D := S *ᵥ (P *ᵥ v)
  have hw0 : w z₀ = 1 := by
    have hpv : (P *ᵥ v) z₀ = v r := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single r]
      · simp [P, σ]
      · intro j hj
        have hne : j ≠ σ z₀ := by simpa [σ] using hj
        simp [P, hne]
    dsimp only [w]
    rw [Matrix.mulVec_diagonal]
    simp only [↓reduceIte]
    rw [hpv, inv_mul_cancel₀ hr]
  let N : Matrix (Fin m) (Fin m) D :=
    Matrix.of fun i j ↦ if i ≠ z₀ ∧ j = z₀ then w i else 0
  have hNN : N * N = 0 := by
    ext i k
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = z₀
    · subst hj; simp [N]
    · simp [N, hj]
  have hEE₁ : (1 - N) * (1 + N) = 1 := by
    rw [mul_add, mul_one, sub_mul, one_mul, hNN, sub_zero, sub_add_cancel]
  have hEE₂ : (1 + N) * (1 - N) = 1 := by
    rw [mul_sub, mul_one, add_mul, one_mul, hNN, add_zero, add_sub_cancel_right]
  let E_u : (Matrix (Fin m) (Fin m) D)ˣ := ⟨1 - N, 1 + N, hEE₁, hEE₂⟩
  refine ⟨E_u * S_u * P_u, fun i ↦ ?_⟩
  have hmulv : ((E_u * S_u * P_u).1 *ᵥ v) i = ((1 - N) *ᵥ w) i := by
    change (((1 - N) * S * P) *ᵥ v) i = ((1 - N) *ᵥ (S *ᵥ (P *ᵥ v))) i
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hmulv, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  have hNw : (N *ᵥ w) i = if i ≠ z₀ then w i else 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single z₀]
    · by_cases hi : i = z₀
      · subst hi; simp [N]
      · simp [N, hi, hw0]
    · intro j hj
      simp [N, hj]
  rw [hNw]
  by_cases hi : i = z₀
  · subst hi
    simp [z₀, hw0]
  · have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi, hi0]

private lemma hessenberg_step_conj {D : Type*} [DivisionRing D] {n l : ℕ} (hn : 2 ≤ n)
    (hln : l + 1 < n) {M : Matrix (Fin n) (Fin n) D}
    (hM_one : ∀ i j : Fin n, j.1 < l → i.1 = j.1 + 1 → M i j = 1)
    (hM_zero : ∀ i j : Fin n, j.1 < l → j.1 + 1 < i.1 → M i j = 0)
    (hcol : ∃ i : Fin n, l < i.1 ∧ M i ⟨l, by omega⟩ ≠ 0) :
    ∃ W : (Matrix (Fin ((n - 1) - l)) (Fin ((n - 1) - l)) D)ˣ,
      let U_s := liftTailUnit n 1 (liftTailUnit (n - 1) l W)
      (∀ i j : Fin n, j.1 < l + 1 → i.1 = j.1 + 1 → (U_s.1 * M * U_s⁻¹.1) i j = 1) ∧
      (∀ i j : Fin n, j.1 < l + 1 → j.1 + 1 < i.1 → (U_s.1 * M * U_s⁻¹.1) i j = 0) := by
  let m := (n - 1) - l
  have hm : 1 ≤ m := by omega
  let v : Fin m → D := fun t ↦ M ⟨l + 1 + t.1, by omega⟩ ⟨l, by omega⟩
  have hv : ∃ r : Fin m, v r ≠ 0 := by
    obtain ⟨i, hi, hne⟩ := hcol
    refine ⟨⟨i.1 - (l + 1), by omega⟩, ?_⟩
    have heq : (⟨l + 1 + (i.1 - (l + 1)), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    simpa [v, heq] using hne
  obtain ⟨W, hW⟩ := exists_unit_mulVec_eq_single_zero hm hv
  refine ⟨W, ?_⟩
  intro U_s
  have hU_val : ∀ i j : Fin n, U_s.1 i j =
      if hi : l + 1 ≤ i.1 then
        if hj : l + 1 ≤ j.1 then
          W.1 ⟨i.1 - (l + 1), by omega⟩ ⟨j.1 - (l + 1), by omega⟩
        else 0
      else if i = j then 1 else 0 :=
    liftTailMatrix_succ_comp (by omega) W.1
  have hU_inv_col : ∀ s j : Fin n, j.1 < l + 1 → U_s⁻¹.1 s j =
      if s = j then 1 else 0 := by
    intro s j hj
    have hinv := liftTailMatrix_succ_comp (n := n) (l := l) (by omega) W⁻¹.1 s j
    change liftTailMatrix n 1 (liftTailMatrix (n - 1) l W⁻¹.1) s j = _
    rw [hinv]
    by_cases hs : l + 1 ≤ s.1
    · have hnj : ¬ l + 1 ≤ j.1 := by omega
      have hne : s ≠ j := fun h ↦ by subst h; omega
      simp [hs, hnj, hne]
    · simp [hs]
  have hright : ∀ r j : Fin n, j.1 < l + 1 →
      ((U_s.1 * M) * U_s⁻¹.1) r j = (U_s.1 * M) r j := by
    intro r j hj
    rw [Matrix.mul_apply, Fintype.sum_eq_single j]
    · rw [hU_inv_col j j hj]
      simp only [↓reduceIte, mul_one]
    · intro s hs
      rw [hU_inv_col s j hj]
      simp only [hs, ↓reduceIte, mul_zero]
  have hleft_prev : ∀ i j : Fin n, j.1 < l → (U_s.1 * M) i j = M i j := by
    intro i j hj
    rw [Matrix.mul_apply]
    by_cases hi : l + 1 ≤ i.1
    · rw [hM_zero i j hj (by omega)]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [hU_val i s]
      simp only [hi, ↓reduceDIte]
      by_cases hs : l + 1 ≤ s.1
      · simp only [hs, ↓reduceDIte]
        rw [hM_zero s j hj (by omega), mul_zero]
      · simp only [hs, ↓reduceDIte, zero_mul]
    · rw [Fintype.sum_eq_single i]
      · rw [hU_val i i]
        simp only [hi, ↓reduceDIte, ↓reduceIte, one_mul]
      · intro s hs
        rw [hU_val i s]
        simp only [hi, ↓reduceDIte, hs.symm, ↓reduceIte, zero_mul]
  have hleft_curr : ∀ i : Fin n, l + 1 ≤ i.1 →
      (U_s.1 * M) i ⟨l, by omega⟩ = if i.1 = l + 1 then 1 else 0 := by
    intro i hi
    rw [Matrix.mul_apply]
    have hfilt :
        ∑ s : Fin n, U_s.1 i s * M s ⟨l, by omega⟩ =
          ∑ s : Fin n with l + 1 ≤ s.1, U_s.1 i s * M s ⟨l, by omega⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hs
      · rfl
      · rw [hU_val i s]
        simp only [hi, hs, ↓reduceDIte, zero_mul]
    rw [hfilt]
    have hbij :
        (∑ s : Fin n with l + 1 ≤ s.1, U_s.1 i s * M s ⟨l, by omega⟩) =
          (W.1 *ᵥ v) ⟨i.1 - (l + 1), by omega⟩ := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_bij (fun s hs ↦ (⟨s.1 - (l + 1), by
          have hs' := (Finset.mem_filter.mp hs).2; omega⟩ : Fin m))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun s₁ hs₁ s₂ hs₂ h ↦ Fin.ext (by
          have hs₁' := (Finset.mem_filter.mp hs₁).2
          have hs₂' := (Finset.mem_filter.mp hs₂).2
          have := congrArg (Fin.val : Fin m → ℕ) h; dsimp at this; omega))
        (fun t _ ↦ ⟨⟨l + 1 + t.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun s hs ↦ ?_)
      have hs' := (Finset.mem_filter.mp hs).2
      rw [hU_val i s]
      simp only [hi, hs', ↓reduceDIte]
      have hs_eq : (⟨l + 1 + (s.1 - (l + 1)), by omega⟩ : Fin n) = s := Fin.ext (by dsimp; omega)
      simp only [v, hs_eq]
    rw [hbij, hW ⟨i.1 - (l + 1), by omega⟩]
    change (if i.1 - (l + 1) = 0 then (1 : D) else 0) = if i.1 = l + 1 then 1 else 0
    split_ifs with h1 h2
    · rfl
    · exfalso; omega
    · exfalso; omega
    · rfl
  let l_fin : Fin n := ⟨l, by omega⟩
  refine ⟨fun i j hj hij ↦ ?_, fun i j hj hij ↦ ?_⟩
  · rw [hright i j hj]
    by_cases hjl : j.1 < l
    · rw [hleft_prev i j hjl]
      exact hM_one i j hjl hij
    · have hjeq : j = l_fin := Fin.ext (by dsimp [l_fin]; omega)
      rw [hjeq]
      have hi_le : l + 1 ≤ i.1 := by omega
      rw [hleft_curr i hi_le]
      have heq : i.1 = l + 1 := by omega
      simp only [heq, ↓reduceIte]
  · rw [hright i j hj]
    by_cases hjl : j.1 < l
    · rw [hleft_prev i j hjl]
      exact hM_zero i j hjl hij
    · have hjeq : j = l_fin := Fin.ext (by dsimp [l_fin]; omega)
      rw [hjeq]
      have hi_le : l + 1 ≤ i.1 := by omega
      rw [hleft_curr i hi_le]
      have hne : i.1 ≠ l + 1 := by omega
      simp only [hne, ↓reduceIte]

private lemma exists_hessenberg_from_step {D : Type*} [DivisionRing D] {n : ℕ} (hn : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) D) :
    ∀ (d l : ℕ), 1 ≤ l → l < n → n - 1 - l ≤ d →
      ∀ V : (Matrix (Fin (n - 1)) (Fin (n - 1)) D)ˣ,
        (∀ i j : Fin n, j.1 < l → i.1 = j.1 + 1 →
          ((liftTailUnit n 1 V).1 * X * (liftTailUnit n 1 V)⁻¹.1) i j = 1) →
        (∀ i j : Fin n, j.1 < l → j.1 + 1 < i.1 →
          ((liftTailUnit n 1 V).1 * X * (liftTailUnit n 1 V)⁻¹.1) i j = 0) →
        ∃ (V' : (Matrix (Fin (n - 1)) (Fin (n - 1)) D)ˣ) (k : ℕ),
          1 < k ∧ k ≤ n ∧
          (∀ i j : Fin n, i.1 < k → j.1 < k → i.1 = j.1 + 1 →
            ((liftTailUnit n 1 V').1 * X * (liftTailUnit n 1 V')⁻¹.1) i j = 1) ∧
          (∀ i j : Fin n, i.1 < k → j.1 < k → j.1 + 1 < i.1 →
            ((liftTailUnit n 1 V').1 * X * (liftTailUnit n 1 V')⁻¹.1) i j = 0) ∧
          (∀ i j : Fin n, k ≤ i.1 → j.1 < k →
            ((liftTailUnit n 1 V').1 * X * (liftTailUnit n 1 V')⁻¹.1) i j = 0)
  | 0, l, hl1, hln, hd, V, h1, h0 => by
    refine ⟨V, l + 1, by omega, by omega,
      fun i j hi _ hij ↦ h1 i j (by omega) hij,
      fun i j hi _ hij ↦ h0 i j (by omega) hij,
      fun i j hi hj ↦ absurd hi (by omega)⟩
  | d + 1, l, hl1, hln, hd, V, h1, h0 => by
    let M := (liftTailUnit n 1 V).1 * X * (liftTailUnit n 1 V)⁻¹.1
    by_cases hcol : ∃ i : Fin n, l < i.1 ∧ M i ⟨l, hln⟩ ≠ 0
    · have hl1n : l + 1 < n := by
        obtain ⟨i, hi, _⟩ := hcol
        omega
      obtain ⟨W, hW1, hW0⟩ := hessenberg_step_conj hn hl1n h1 h0 hcol
      let V_next := liftTailUnit (n - 1) l W * V
      have hconj_eq :
          (liftTailUnit n 1 V_next).1 * X * (liftTailUnit n 1 V_next)⁻¹.1 =
            (liftTailUnit n 1 (liftTailUnit (n - 1) l W)).1 * M *
              (liftTailUnit n 1 (liftTailUnit (n - 1) l W))⁻¹.1 := by
        dsimp only [V_next, M]
        simp only [map_mul, Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
      refine exists_hessenberg_from_step hn X d (l + 1) (by omega) hl1n (by omega) V_next
        (fun i j hj hij ↦ by rw [hconj_eq]; exact hW1 i j hj hij)
        (fun i j hj hij ↦ by rw [hconj_eq]; exact hW0 i j hj hij)
    · push Not at hcol
      refine ⟨V, l + 1, by omega, by omega,
        fun i j hi _ hij ↦ h1 i j (by omega) hij,
        fun i j hi _ hij ↦ h0 i j (by omega) hij,
        fun i j hi hj ↦ ?_⟩
      by_cases hjl : j.1 < l
      · exact h0 i j hjl (by omega)
      · have hjeq : j = ⟨l, hln⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]
        exact hcol i (by omega)

/-- For `2 ≤ n` and any matrix `X : Matrix (Fin n) (Fin n) D` over a division ring `D` whose first
column has a nonzero entry below row `0`, there exist an invertible `(n - 1) × (n - 1)` matrix `V`,
the corresponding invertible block-diagonal matrix `U = diag(1, V)`, and an integer `1 < k ≤ n`
such that `U * X * U⁻¹` has a unit-subdiagonal upper Hessenberg top-left `k × k` block and a zero
bottom-left `(n - k) × k` block. -/
theorem exists_blockUnit_conj_upperHessenberg {D : Type*} [DivisionRing D] {n : ℕ}
    (hn : 2 ≤ n) {X : Matrix (Fin n) (Fin n) D}
    (hβ : ∃ i : Fin n, 0 < i.1 ∧ X i ⟨0, by omega⟩ ≠ 0) :
    ∃ (V : (Matrix (Fin (n - 1)) (Fin (n - 1)) D)ˣ)
      (U : (Matrix (Fin n) (Fin n) D)ˣ) (k : ℕ),
      1 < k ∧ k ≤ n ∧
      U.1 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 ∧
      (∀ j : Fin n, 0 < j.1 → U.1 ⟨0, by omega⟩ j = 0) ∧
      (∀ i : Fin n, 0 < i.1 → U.1 i ⟨0, by omega⟩ = 0) ∧
      (∀ i j : Fin (n - 1), U.1 ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ = V.1 i j) ∧
      (∀ i j : Fin n, i.1 < k → j.1 < k → i.1 = j.1 + 1 → (U.1 * X * U⁻¹.1) i j = 1) ∧
      (∀ i j : Fin n, i.1 < k → j.1 < k → j.1 + 1 < i.1 → (U.1 * X * U⁻¹.1) i j = 0) ∧
      (∀ i j : Fin n, k ≤ i.1 → j.1 < k → (U.1 * X * U⁻¹.1) i j = 0) := by
  obtain ⟨W₀, hW₀_1, hW₀_0⟩ := hessenberg_step_conj (l := 0) hn (by omega)
    (fun _ _ hj _ ↦ absurd hj (by omega))
    (fun _ _ hj _ ↦ absurd hj (by omega))
    hβ
  let V₁ : (Matrix (Fin (n - 1)) (Fin (n - 1)) D)ˣ := liftTailUnit (n - 1) 0 W₀
  obtain ⟨V, k, hk1, hkn, h_sub, h_below, h_bot⟩ :=
    exists_hessenberg_from_step hn X (n - 2) 1 le_rfl (by omega) (by omega) V₁ hW₀_1 hW₀_0
  refine ⟨V, liftTailUnit n 1 V, k, hk1, hkn, ?_, ?_, ?_, ?_, h_sub, h_below, h_bot⟩
  · change liftTailMatrix n 1 V.1 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1
    rw [liftTailMatrix_apply_of_lt_left _ (by simp)]
    simp only [↓reduceIte]
  · intro j hj
    change liftTailMatrix n 1 V.1 ⟨0, by omega⟩ j = 0
    have hne : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [liftTailMatrix_apply_of_lt_left _ (by simp)]
    simp only [hne, ↓reduceIte]
  · intro i hi
    change liftTailMatrix n 1 V.1 i ⟨0, by omega⟩ = 0
    have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [liftTailMatrix_apply_of_lt_right _ (by simp)]
    simp only [hne, ↓reduceIte]
  · intro i j
    change liftTailMatrix n 1 V.1 ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ = V.1 i j
    rw [liftTailMatrix_apply_of_le _ (by simp) (by simp)]
    have hi' : (⟨(⟨i.1 + 1, by omega⟩ : Fin n).1 - 1, by omega⟩ : Fin (n - 1)) = i :=
      Fin.ext (by simp)
    have hj' : (⟨(⟨j.1 + 1, by omega⟩ : Fin n).1 - 1, by omega⟩ : Fin (n - 1)) = j :=
      Fin.ext (by simp)
    rw [hi', hj']

end BlockUpperHessenberg

/-! ### Single-row matrices as sums of two nilpotents -/

section SingleRowTwoNilgood

private lemma pow_apply_col_zero_of_tail_eq_zero {D : Type*} [Ring D] {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) D}
    (hcol : ∀ i : Fin n, 0 < i.1 → M i ⟨0, hn⟩ = 0) :
    ∀ (m : ℕ) (i : Fin n),
      (M ^ m) i ⟨0, hn⟩ = if i = ⟨0, hn⟩ then (M ⟨0, hn⟩ ⟨0, hn⟩) ^ m else 0
  | 0, i => by simp [Matrix.one_apply]
  | m + 1, i => by
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_eq_single ⟨0, hn⟩]
    · rw [pow_apply_col_zero_of_tail_eq_zero hn hcol m ⟨0, hn⟩]
      simp only [↓reduceIte]
      by_cases hi : i = ⟨0, hn⟩
      · subst hi
        simp only [↓reduceIte, pow_succ']
      · have hi0 : 0 < i.1 := by
          have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
          omega
        simp only [hi, ↓reduceIte]
        rw [hcol i hi0, zero_mul]
    · intro s hs
      rw [pow_apply_col_zero_of_tail_eq_zero hn hcol m s]
      simp only [hs, ↓reduceIte, mul_zero]

private lemma inv_blockUnit_col_zero {D : Type*} [Ring D] {n : ℕ} (hn : 2 ≤ n)
    {V : (Matrix (Fin (n - 1)) (Fin (n - 1)) D)ˣ} {U : (Matrix (Fin n) (Fin n) D)ˣ}
    (hU00 : U.1 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1)
    (hU0j : ∀ j : Fin n, 0 < j.1 → U.1 ⟨0, by omega⟩ j = 0)
    (hUi0 : ∀ i : Fin n, 0 < i.1 → U.1 i ⟨0, by omega⟩ = 0)
    (hUij : ∀ i j : Fin (n - 1), U.1 ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ = V.1 i j) :
    U⁻¹.1 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 ∧
      ∀ i : Fin n, 0 < i.1 → U⁻¹.1 i ⟨0, by omega⟩ = 0 := by
  let z₀ : Fin n := ⟨0, by omega⟩
  let U_inv' : Matrix (Fin n) (Fin n) D := liftTailMatrix n 1 V⁻¹.1
  have hmul : U.1 * U_inv' = 1 := by
    have hU_eq : U.1 = liftTailMatrix n 1 V.1 := by
      ext i j
      by_cases hi : 1 ≤ i.1
      · by_cases hj : 1 ≤ j.1
        · rw [liftTailMatrix_apply_of_le _ hi hj]
          have hi' : i = ⟨(⟨i.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hj' : j = ⟨(⟨j.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          conv_lhs => rw [hi', hj']
          exact hUij _ _
        · have hj0 : j = z₀ := Fin.ext (by dsimp [z₀]; omega)
          rw [hj0, hUi0 i (by omega), liftTailMatrix_apply_of_lt_right _ (by simp [z₀])]
          have hne : i ≠ z₀ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [z₀] at this; omega
          simp [hne]
      · have hi0 : i = z₀ := Fin.ext (by dsimp [z₀]; omega)
        rw [hi0, liftTailMatrix_apply_of_lt_left _ (by simp [z₀])]
        by_cases hj : j = z₀
        · rw [hj]; simpa [z₀] using hU00
        · have hjpos : 0 < j.1 := by
            have hne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
            omega
          rw [hU0j j hjpos]
          simp only [Ne.symm hj, ↓reduceIte]
    rw [hU_eq]
    dsimp only [U_inv']
    rw [← liftTailMatrix_mul, Units.mul_inv, liftTailMatrix_one]
  have hinv_eq : U⁻¹.1 = U_inv' := by
    calc U⁻¹.1 = U⁻¹.1 * (U.1 * U_inv') := by rw [hmul, mul_one]
      _ = (U⁻¹.1 * U.1) * U_inv' := (Matrix.mul_assoc _ _ _).symm
      _ = U_inv' := by rw [Units.inv_mul, one_mul]
  rw [hinv_eq]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · dsimp only [U_inv']
    rw [liftTailMatrix_apply_of_lt_left _ (by simp)]
    simp only [↓reduceIte]
  · dsimp only [U_inv']
    rw [liftTailMatrix_apply_of_lt_right _ (by simp)]
    have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne, ↓reduceIte]

private def topLeftBlock {R : Type*} {m n : ℕ} (hmn : m ≤ n)
    (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ M (Fin.castLE hmn i) (Fin.castLE hmn j)

private lemma topLeftBlock_mul_of_bot_zero {R : Type*} [Semiring R] {m n : ℕ} (hmn : m ≤ n)
    {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h₂ : ∀ i j : Fin n, m ≤ i.1 → j.1 < m → M₂ i j = 0) :
    topLeftBlock hmn (M₁ * M₂) = topLeftBlock hmn M₁ * topLeftBlock hmn M₂ := by
  ext i j
  simp only [topLeftBlock, Matrix.of_apply, Matrix.mul_apply]
  have hfilt :
      ∑ s : Fin n, M₁ (Fin.castLE hmn i) s * M₂ s (Fin.castLE hmn j) =
        ∑ s : Fin n with s.1 < m, M₁ (Fin.castLE hmn i) s * M₂ s (Fin.castLE hmn j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hs
    · rfl
    · rw [h₂ s (Fin.castLE hmn j) (by omega) j.2, mul_zero]
  rw [hfilt]
  refine Finset.sum_bij (fun s hs ↦ (⟨s.1, (Finset.mem_filter.mp hs).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun t _ ↦ ⟨Fin.castLE hmn t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩,
      Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma topLeftBlock_pow_of_bot_zero {R : Type*} [Semiring R] {m n : ℕ} (hmn : m ≤ n)
    {M : Matrix (Fin n) (Fin n) R}
    (hM : ∀ i j : Fin n, m ≤ i.1 → j.1 < m → M i j = 0) :
    ∀ p : ℕ, topLeftBlock hmn (M ^ p) = (topLeftBlock hmn M) ^ p
  | 0 => by
    ext i j
    simp [topLeftBlock, Matrix.one_apply, Fin.castLE_inj]
  | p + 1 => by
    rw [pow_succ, topLeftBlock_mul_of_bot_zero hmn hM, topLeftBlock_pow_of_bot_zero hmn hM p,
      pow_succ]

private lemma isNilpotent_conj_unit {R : Type*} [Ring R] {U : Rˣ} {x : R}
    (hx : IsNilpotent x) : IsNilpotent (U.1 * x * U⁻¹.1) := by
  obtain ⟨p, hp⟩ := hx
  refine ⟨p, ?_⟩
  have hpow : ∀ q : ℕ, (U.1 * x * U⁻¹.1) ^ q = U.1 * x ^ q * U⁻¹.1 := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      calc (U.1 * x * U⁻¹.1) ^ (q + 1)
          = (U.1 * x ^ q * U⁻¹.1) * (U.1 * x * U⁻¹.1) := by rw [pow_succ, ih]
        _ = U.1 * x ^ q * (U⁻¹.1 * U.1) * x * U⁻¹.1 := by simp only [mul_assoc]
        _ = U.1 * x ^ (q + 1) * U⁻¹.1 := by rw [Units.inv_mul, mul_one, mul_assoc U.1, ← pow_succ]
  rw [hpow p, hp, mul_zero, zero_mul]

private lemma diag_zero_eq_zero_of_row_zero_add_nilpotent {D : Type*} [DivisionRing D] {n : ℕ}
    (hn : 2 ≤ n) {A' X Y : Matrix (Fin n) (Fin n) D}
    (hA'_row : ∀ i j : Fin n, 0 < i.1 → A' i j = 0)
    (hX : IsNilpotent X) (hY : IsNilpotent Y) (hXY : A' = X + Y) :
    A' ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
  let z₀ : Fin n := ⟨0, by omega⟩
  by_cases hβ : ∃ i : Fin n, 0 < i.1 ∧ X i z₀ ≠ 0
  · obtain ⟨V, U, m, hm1, hmn, hU00, hU0j, hUi0, hUij, hX_one, hX_zero, hX_bot⟩ :=
      exists_blockUnit_conj_upperHessenberg hn hβ
    obtain ⟨hUinv00, hUinvi0⟩ := inv_blockUnit_col_zero hn hU00 hU0j hUi0 hUij
    let X' := U.1 * X * U⁻¹.1
    let Y' := U.1 * Y * U⁻¹.1
    let A'' := U.1 * A' * U⁻¹.1
    have hUA'_row : ∀ i s : Fin n, 0 < i.1 → (U.1 * A') i s = 0 := fun i s hi ↦ by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : r = z₀
      · subst hr; rw [hUi0 i hi, zero_mul]
      · have hr0 : 0 < r.1 := by
          have hne : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
          omega
        rw [hA'_row r s hr0, mul_zero]
    have hA''_row : ∀ i j : Fin n, 0 < i.1 → A'' i j = 0 := fun i j hi ↦ by
      dsimp only [A'']
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun s _ ↦ by rw [hUA'_row i s hi, zero_mul]
    have hA''_00 : A'' z₀ z₀ = A' z₀ z₀ := by
      have hUA'_0 : ∀ s : Fin n, (U.1 * A') z₀ s = A' z₀ s := fun s ↦ by
        rw [Matrix.mul_apply, Fintype.sum_eq_single z₀]
        · rw [hU00, one_mul]
        · intro r hr
          have hr0 : 0 < r.1 := by
            have hne : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
            omega
          rw [hU0j r hr0, zero_mul]
      dsimp only [A'']
      rw [Matrix.mul_apply, Fintype.sum_eq_single z₀]
      · rw [hUA'_0 z₀, hUinv00, mul_one]
      · intro s hs
        have hs0 : 0 < s.1 := by
          have hne : s.1 ≠ 0 := fun h0 ↦ hs (Fin.ext h0)
          omega
        rw [hUinvi0 s hs0, mul_zero]
    have hsub_eq : X' - A'' = -Y' := by
      dsimp only [X', Y', A'']
      rw [hXY]
      simp [mul_add, add_mul]
    have hsub_bot : ∀ i j : Fin n, m ≤ i.1 → j.1 < m → (X' - A'') i j = 0 := fun i j hi hj ↦ by
      dsimp only [X']
      rw [Matrix.sub_apply, hX_bot i j hi hj, hA''_row i j (by omega), sub_zero]
    let B₁ : Matrix (Fin m) (Fin m) D := topLeftBlock hmn X'
    let B₂ : Matrix (Fin m) (Fin m) D := topLeftBlock hmn (X' - A'')
    have hB₁_nil : IsNilpotent B₁ := by
      obtain ⟨p, hp⟩ := isNilpotent_conj_unit (U := U) hX
      refine ⟨p, ?_⟩
      rw [← topLeftBlock_pow_of_bot_zero hmn hX_bot p, hp]
      ext i j; rfl
    have hB₂_nil : IsNilpotent B₂ := by
      obtain ⟨p, hp⟩ := (isNilpotent_conj_unit (U := U) hY).neg
      refine ⟨p, ?_⟩
      change (topLeftBlock hmn (X' - A'')) ^ p = 0
      rw [← topLeftBlock_pow_of_bot_zero hmn hsub_bot p, hsub_eq, hp]
      ext i j; rfl
    have hB₁_hess : IsUnitSubdiagUpperHessenberg B₁ :=
      isUnitSubdiagUpperHessenberg_iff.mpr
        ⟨fun i j hij ↦ hX_one (Fin.castLE hmn i) (Fin.castLE hmn j) i.2 j.2 hij,
          fun i j hij ↦ hX_zero (Fin.castLE hmn i) (Fin.castLE hmn j) i.2 j.2 hij⟩
    have hB₂_hess : IsUnitSubdiagUpperHessenberg B₂ := by
      refine isUnitSubdiagUpperHessenberg_iff.mpr ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
      · dsimp only [B₂, topLeftBlock, X']
        rw [Matrix.of_apply, Matrix.sub_apply,
          hX_one (Fin.castLE hmn i) (Fin.castLE hmn j) i.2 j.2 hij,
          hA''_row (Fin.castLE hmn i) (Fin.castLE hmn j) (by simp; omega), sub_zero]
      · dsimp only [B₂, topLeftBlock, X']
        rw [Matrix.of_apply, Matrix.sub_apply,
          hX_zero (Fin.castLE hmn i) (Fin.castLE hmn j) i.2 j.2 hij,
          hA''_row (Fin.castLE hmn i) (Fin.castLE hmn j) (by simp; omega), sub_zero]
    have htr₁ : Matrix.trace B₁ = 0 := by
      rw [← hB₁_hess.pow_self_last_zero_eq_trace (by omega),
        PaperLib.Matrix.pow_eq_zero_of_isNilpotent hB₁_nil, Matrix.zero_apply]
    have htr₂ : Matrix.trace B₂ = 0 := by
      rw [← hB₂_hess.pow_self_last_zero_eq_trace (by omega),
        PaperLib.Matrix.pow_eq_zero_of_isNilpotent hB₂_nil, Matrix.zero_apply]
    have hdiff_tr : Matrix.trace B₁ - Matrix.trace B₂ = A' z₀ z₀ := by
      change (∑ t : Fin m, B₁ t t) - ∑ t : Fin m, B₂ t t = A' z₀ z₀
      rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single ⟨0, by omega⟩]
      · dsimp only [B₁, B₂, topLeftBlock]
        have hz : Fin.castLE hmn (⟨0, by omega⟩ : Fin m) = z₀ := Fin.ext rfl
        rw [Matrix.of_apply, Matrix.of_apply, hz, Matrix.sub_apply, sub_sub_cancel, hA''_00]
      · intro t ht
        have ht0 : 0 < t.1 := by
          have hne : t.1 ≠ 0 := fun h0 ↦ ht (Fin.ext h0)
          omega
        dsimp only [B₁, B₂, topLeftBlock]
        rw [Matrix.of_apply, Matrix.of_apply, Matrix.sub_apply,
          hA''_row (Fin.castLE hmn t) (Fin.castLE hmn t) ht0, sub_zero, sub_self]
    rw [← hdiff_tr, htr₁, htr₂, sub_zero]
  · push Not at hβ
    have hY_col : ∀ i : Fin n, 0 < i.1 → Y i z₀ = 0 := fun i hi ↦ by
      have h0 := hA'_row i z₀ hi
      rw [hXY, Matrix.add_apply, hβ i hi, zero_add] at h0
      exact h0
    have hX00 : X z₀ z₀ = 0 := by
      obtain ⟨p, hp⟩ := hX
      have hpow := pow_apply_col_zero_of_tail_eq_zero z₀.2 hβ p z₀
      dsimp only [z₀] at hpow
      rw [hp, Matrix.zero_apply] at hpow
      simp only [↓reduceIte] at hpow
      exact IsNilpotent.eq_zero ⟨p, hpow.symm⟩
    have hY00 : Y z₀ z₀ = 0 := by
      obtain ⟨p, hp⟩ := hY
      have hpow := pow_apply_col_zero_of_tail_eq_zero z₀.2 hY_col p z₀
      dsimp only [z₀] at hpow
      rw [hp, Matrix.zero_apply] at hpow
      simp only [↓reduceIte] at hpow
      exact IsNilpotent.eq_zero ⟨p, hpow.symm⟩
    rw [show A' ⟨0, by omega⟩ ⟨0, by omega⟩ = A' z₀ z₀ from rfl,
      hXY, Matrix.add_apply, hX00, hY00, add_zero]

/-- Over a division ring `D`, an `n × n` matrix `A` whose `k`-th row is its only possibly nonzero
row is `2`-nilgood (a sum of two nilpotent matrices) if and only if `A k k = 0`. -/
theorem isTwoNilgoodElem_iff_diag_eq_zero_of_single_row {D : Type*} [DivisionRing D]
    {n : ℕ} (k : Fin n) {A : Matrix (Fin n) (Fin n) D}
    (hA : ∀ i j : Fin n, i ≠ k → A i j = 0) :
    IsTwoNilgoodElem A ↔ A k k = 0 := by
  refine ⟨fun h ↦ ?_, fun hkk ↦ ?_⟩
  · have hn_pos : 1 ≤ n := by have := k.2; omega
    rcases eq_or_lt_of_le hn_pos with h1 | hn2
    · subst h1
      have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      let e : Matrix (Fin 1) (Fin 1) D ≃+* D := Matrix.uniqueRingEquiv
      obtain ⟨b₁, b₂, hb₁, hb₂, heq⟩ := isTwoNilgoodElem_iff.mp (h.map e)
      rw [hb₁.eq_zero, hb₂.eq_zero, add_zero] at heq
      exact heq
    · classical
      have hn : 2 ≤ n := hn2
      let z₀ : Fin n := ⟨0, by omega⟩
      let σ : Equiv.Perm (Fin n) := Equiv.swap z₀ k
      let eσ : Matrix (Fin n) (Fin n) D ≃+* Matrix (Fin n) (Fin n) D :=
        Matrix.reindexRingEquiv D σ
      let A' : Matrix (Fin n) (Fin n) D := eσ A
      have hA'_00 : A' z₀ z₀ = A k k := by simp [A', eσ, σ]
      have hA'_row : ∀ i j : Fin n, 0 < i.1 → A' i j = 0 := fun i j hi ↦ by
        have hiz : i ≠ z₀ := fun h0 ↦ by subst h0; simp [z₀] at hi
        have hσi : σ.symm i ≠ k := by
          rw [Equiv.symm_swap]
          intro hsk
          apply hiz
          have := congrArg (Equiv.swap z₀ k) hsk
          simpa using this
        exact hA (σ.symm i) (σ.symm j) hσi
      obtain ⟨X, Y, hX, hY, hXY⟩ := isTwoNilgoodElem_iff.mp (h.map eσ)
      rw [← hA'_00]
      exact diag_zero_eq_zero_of_row_zero_add_nilpotent hn hA'_row hX hY hXY
  · have hsq : A ^ 2 = 0 := by
      rw [sq]
      ext i j
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hs : s = k
      · subst hs
        by_cases hi : i = s
        · subst hi; rw [hkk, zero_mul]
        · rw [hA i s hi, zero_mul]
      · rw [hA s j hs, mul_zero]
    exact isTwoNilgoodElem_of_isNilpotent ⟨2, hsq⟩

end SingleRowTwoNilgood

end Papers.arxiv_2101_05449
