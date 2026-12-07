module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Geiselhart, Ahmed Elkelesh, Moustafa
   Ebada, Sebastian Cammerer, Stephan ten Brink, "On the Automorphism Group of Polar Codes",
   arXiv:2101.09679 (v1), https://arxiv.org/abs/2101.09679. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2101_09679.MonomialCode

/-!
# Block Partitions, Block Lower-Triangular Matrices, and the BLTA Group

This module formalizes the block-matrix and affine-group structures from Section IV of Geiselhart
et al., *On the Automorphism Group of Polar Codes* (`arXiv:2101.09679v3`):

* Interval partitions `BlockPartition n` of `[0, n - 1]`, cumulative interval starts `blockStart`,
  the block index function `blockIndex`, and the extreme partitions `singletonsPartition` and
  `singleBlockPartition` (`\label{gamma}`).
* Block lower-triangular matrices `IsBlockLowerTriangular`, equivalence with Mathlib's
  `Matrix.BlockTriangular`, closure under identity, multiplication, and matrix inversion, and
  invertibility in terms of diagonal blocks `diagBlock` (`\label{fig:BLT_Structure}`).
* The affine coordinate permutation map `affineCoordPerm`, the block lower-triangular affine
  subgroup `BLTA s`, its specializations `LTA n` and `GA n`, and the block-permutation subgroup
  `blockPermSubgroup s`.

## Main declarations

* `Papers.«arxiv-2101.09679».BlockPartition`,
  `Papers.«arxiv-2101.09679».BlockPartition.blockStart`,
  `Papers.«arxiv-2101.09679».BlockPartition.blockIndex`,
  `Papers.«arxiv-2101.09679».singletonsPartition`,
  `Papers.«arxiv-2101.09679».singleBlockPartition`.
* `Papers.«arxiv-2101.09679».IsBlockLowerTriangular`,
  `Papers.«arxiv-2101.09679».isBlockLowerTriangular_iff_blockTriangular`,
  `Papers.«arxiv-2101.09679».isBlockLowerTriangular_one`,
  `Papers.«arxiv-2101.09679».IsBlockLowerTriangular.mul`,
  `Papers.«arxiv-2101.09679».diagBlock`,
  `Papers.«arxiv-2101.09679».isUnit_det_iff_diagBlocks`,
  `Papers.«arxiv-2101.09679».IsBlockLowerTriangular.inv`.
* `Papers.«arxiv-2101.09679».affineCoordPerm`, `Papers.«arxiv-2101.09679».BLTA`,
  `Papers.«arxiv-2101.09679».LTA`, `Papers.«arxiv-2101.09679».GA`,
  `Papers.«arxiv-2101.09679».blockVarPermSubgroup`,
  `Papers.«arxiv-2101.09679».blockPermSubgroup`.

## Source correspondence

* `PolarAutomorphisms.tex` (`\label{gamma}`,
  `\label{fig:BLT_Structure}`).

## Formalization notes

None.
-/

@[expose] public section

open Finset Matrix OrderDual Submodule

namespace Papers.arxiv_2101_09679

/-! ### 1. Block partitions and block indices -/

section BlockPartitions

/-- An ordered partition of `[0, n - 1]` into `m` contiguous sub-intervals of positive sizes
`s_0, ..., s_{m-1}` summing to `n` (`\label{gamma}`). -/
@[ext]
structure BlockPartition (n : ℕ) where
  /-- Number of contiguous sub-intervals. -/
  m : ℕ
  /-- Size `s_k > 0` of the `k`-th sub-interval. -/
  sizes : Fin m → ℕ
  /-- Positivity of every block size. -/
  pos : ∀ k : Fin m, 0 < sizes k
  /-- Total size equals `n`. -/
  sum_eq : ∑ k : Fin m, sizes k = n

/-- Cumulative interval start `γ_k = ∑ i < k, s_i` (`\label{gamma}`). -/
def BlockPartition.blockStart {n : ℕ} (s : BlockPartition n) (k : Fin s.m) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < k), s.sizes i

/-- Definitional formula for `BlockPartition.blockStart`. -/
theorem BlockPartition.blockStart_def {n : ℕ} (s : BlockPartition n) (k : Fin s.m) :
    s.blockStart k = ∑ i ∈ Finset.univ.filter (· < k), s.sizes i :=
  rfl

/-- The first block starts at `0`. -/
@[simp]
theorem BlockPartition.blockStart_zero {n : ℕ} (s : BlockPartition n) (hm : 0 < s.m) :
    s.blockStart ⟨0, hm⟩ = 0 := by
  have hempty : (Finset.univ.filter fun i : Fin s.m ↦ i < ⟨0, hm⟩) = ∅ := by
    ext i
    simp [Fin.lt_def]
  simp [blockStart_def, hempty]

/-- Advancing one block adds `s.sizes k` to `blockStart`. -/
theorem BlockPartition.blockStart_succ {n : ℕ} (s : BlockPartition n) {k : ℕ}
    (hk : k + 1 < s.m) :
    s.blockStart ⟨k + 1, hk⟩ = s.blockStart ⟨k, by omega⟩ + s.sizes ⟨k, by omega⟩ := by
  have hsplit : (Finset.univ.filter fun i : Fin s.m ↦ i < ⟨k + 1, hk⟩) =
      insert ⟨k, by omega⟩ (Finset.univ.filter fun i : Fin s.m ↦ i < ⟨k, by omega⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  have hnotmem : (⟨k, by omega⟩ : Fin s.m) ∉
      Finset.univ.filter fun i : Fin s.m ↦ i < ⟨k, by omega⟩ := by
    simp [Fin.lt_def]
  rw [blockStart_def, hsplit, Finset.sum_insert hnotmem, add_comm]
  rfl

/-- `blockStart` is strictly monotone in the block index. -/
theorem BlockPartition.blockStart_strictMono {n : ℕ} (s : BlockPartition n) :
    StrictMono s.blockStart := by
  intro a b hab
  have hssub : (Finset.univ.filter fun i : Fin s.m ↦ i < a) ⊂
      Finset.univ.filter fun i : Fin s.m ↦ i < b := by
    refine ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans hab
    · have ha : a ∈ Finset.univ.filter fun i : Fin s.m ↦ i < b := by
        simp [hab]
      have ha' := hsub ha
      simp at ha'
  calc
    s.blockStart a < s.blockStart a + s.sizes a := Nat.lt_add_of_pos_right (s.pos a)
    _ ≤ s.blockStart b := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin s.m ↦ i < a) {a} := by
        simp
      have hsub2 : (Finset.univ.filter fun i : Fin s.m ↦ i < a) ∪ {a} ⊆
          Finset.univ.filter fun i : Fin s.m ↦ i < b := by
        intro i hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hi ⊢
        rcases hi with hlt | rfl
        · exact hlt.trans hab
        · exact hab
      have hsum := Finset.sum_le_sum_of_subset (f := s.sizes) hsub2
      rwa [Finset.sum_union hdisj, Finset.sum_singleton] at hsum

/-- `blockStart` is monotone in the block index. -/
theorem BlockPartition.blockStart_mono {n : ℕ} (s : BlockPartition n) :
    Monotone s.blockStart :=
  s.blockStart_strictMono.monotone

/-- Every interval `[γ_k, γ_k + s_k)` ends at most at `n`. -/
theorem BlockPartition.blockStart_add_size_le {n : ℕ} (s : BlockPartition n) (k : Fin s.m) :
    s.blockStart k + s.sizes k ≤ n := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin s.m ↦ i < k) {k} := by simp
  calc
    s.blockStart k + s.sizes k =
        ∑ i ∈ (Finset.univ.filter fun i : Fin s.m ↦ i < k) ∪ {k}, s.sizes i := by
      rw [blockStart_def, Finset.sum_union hdisj, Finset.sum_singleton]
    _ ≤ ∑ i : Fin s.m, s.sizes i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = n := s.sum_eq

/-- For `m > 0`, the last block ends at `n`. -/
theorem BlockPartition.blockStart_last_add_size {n : ℕ} (s : BlockPartition n) (hm : 0 < s.m) :
    s.blockStart ⟨s.m - 1, by omega⟩ + s.sizes ⟨s.m - 1, by omega⟩ = n := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin s.m ↦ i < ⟨s.m - 1, by omega⟩)
      {⟨s.m - 1, by omega⟩} := by simp
  have huniv : (Finset.univ.filter fun i : Fin s.m ↦ i < ⟨s.m - 1, by omega⟩) ∪
      {⟨s.m - 1, by omega⟩} = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, iff_true]
    omega
  rw [blockStart_def, ← Finset.sum_singleton s.sizes, ← Finset.sum_union hdisj, huniv, s.sum_eq]

/-- Positivity of the block count `s.m` whenever `Fin n` is inhabited. -/
theorem BlockPartition.m_pos_of_fin {n : ℕ} (s : BlockPartition n) (i : Fin n) :
    0 < s.m := by
  by_contra hm
  have hm0 : s.m = 0 := by omega
  have hsum := s.sum_eq
  have hempty : IsEmpty (Fin s.m) := ⟨fun k ↦ by have := k.isLt; omega⟩
  rw [Finset.sum_eq_zero (fun k _ ↦ (hempty.false k).elim)] at hsum
  have hi := i.isLt
  omega

/-- Non-emptiness of the candidate blocks `{ k | γ_k ≤ i }`. -/
theorem BlockPartition.startCandidates_nonempty {n : ℕ} (s : BlockPartition n) (i : Fin n) :
    (Finset.univ.filter fun k : Fin s.m ↦ s.blockStart k ≤ i.val).Nonempty := by
  refine ⟨⟨0, s.m_pos_of_fin i⟩, ?_⟩
  simp [BlockPartition.blockStart_zero]

/-- The block index function `k(i) = max { k | i ≥ γ_k }` returning the sub-interval containing
`i : Fin n`. -/
def BlockPartition.blockIndex {n : ℕ} (s : BlockPartition n) (i : Fin n) : Fin s.m :=
  (Finset.univ.filter fun k : Fin s.m ↦ s.blockStart k ≤ i.val).max'
    (s.startCandidates_nonempty i)

/-- Characterization `k(i) = max { k | i ≥ γ_k }`. -/
theorem BlockPartition.blockIndex_eq_max' {n : ℕ} (s : BlockPartition n) (i : Fin n) :
    s.blockIndex i =
      (Finset.univ.filter fun k : Fin s.m ↦ s.blockStart k ≤ i.val).max'
        (s.startCandidates_nonempty i) :=
  rfl

/-- `k ≤ k(i)` holds if and only if `γ_k ≤ i`. -/
theorem BlockPartition.le_blockIndex_iff {n : ℕ} (s : BlockPartition n) (k : Fin s.m) (i : Fin n) :
    k ≤ s.blockIndex i ↔ s.blockStart k ≤ i.val := by
  constructor
  · intro hk
    have hmem := Finset.max'_mem
      (Finset.univ.filter fun j : Fin s.m ↦ s.blockStart j ≤ i.val)
      (s.startCandidates_nonempty i)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact (s.blockStart_mono hk).trans hmem
  · intro hle
    have hmem : k ∈ Finset.univ.filter fun j : Fin s.m ↦ s.blockStart j ≤ i.val := by
      simp [hle]
    exact Finset.le_max' _ k hmem

/-- `i` lies in `[γ_{k(i)}, γ_{k(i)} + s_{k(i)})`. -/
theorem BlockPartition.blockIndex_bounds {n : ℕ} (s : BlockPartition n) (i : Fin n) :
    s.blockStart (s.blockIndex i) ≤ i.val ∧
      i.val < s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) := by
  refine ⟨(s.le_blockIndex_iff (s.blockIndex i) i).mp le_rfl, ?_⟩
  by_contra hnot
  have hge : s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) ≤ i.val := by omega
  have hm : 0 < s.m := s.m_pos_of_fin i
  by_cases hlast : (s.blockIndex i).val = s.m - 1
  · have hidx : s.blockIndex i = ⟨s.m - 1, by omega⟩ := Fin.ext hlast
    rw [hidx, s.blockStart_last_add_size hm] at hge
    exact Nat.not_lt_of_ge hge i.isLt
  · have hk1 : (s.blockIndex i).val + 1 < s.m := by
      have := (s.blockIndex i).isLt
      omega
    let k' : Fin s.m := ⟨(s.blockIndex i).val + 1, hk1⟩
    have hstart : s.blockStart k' =
        s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) := by
      simpa [k'] using s.blockStart_succ hk1
    have hle' : k' ≤ s.blockIndex i := (s.le_blockIndex_iff k' i).mpr (hstart ▸ hge)
    have hlt' : (s.blockIndex i).val < k'.val := by simp [k']
    exact Nat.not_lt_of_ge hle' hlt'

/-- Unique characterization of `blockIndex`: `k(i) = k` iff `γ_k ≤ i < γ_k + s_k`. -/
theorem BlockPartition.blockIndex_eq_iff {n : ℕ} (s : BlockPartition n) (i : Fin n) (k : Fin s.m) :
    s.blockIndex i = k ↔ s.blockStart k ≤ i.val ∧ i.val < s.blockStart k + s.sizes k := by
  constructor
  · rintro rfl
    exact s.blockIndex_bounds i
  · rintro ⟨hlo, hhi⟩
    have h1 : k ≤ s.blockIndex i := (s.le_blockIndex_iff k i).mpr hlo
    have h2 : s.blockIndex i ≤ k := by
      by_contra hnot
      have hlt : k < s.blockIndex i := lt_of_not_ge hnot
      have hlt_val : k.val < (s.blockIndex i).val := hlt
      have hk1 : k.val + 1 < s.m := by
        have := (s.blockIndex i).isLt
        omega
      let k' : Fin s.m := ⟨k.val + 1, hk1⟩
      have hk'le : k' ≤ s.blockIndex i := by
        change k.val + 1 ≤ (s.blockIndex i).val
        omega
      have hstart : s.blockStart k' ≤ i.val := (s.le_blockIndex_iff k' i).mp hk'le
      have hstart' := s.blockStart_succ hk1
      change s.blockStart k' = s.blockStart ⟨k.val, by omega⟩ + s.sizes ⟨k.val, by omega⟩ at hstart'
      have hk_eq : (⟨k.val, by omega⟩ : Fin s.m) = k := Fin.ext rfl
      rw [hk_eq] at hstart'
      omega
    exact le_antisymm h2 h1

/-- `blockIndex` is monotone in `i`. -/
theorem BlockPartition.blockIndex_mono {n : ℕ} (s : BlockPartition n) :
    Monotone s.blockIndex := by
  intro i j hij
  exact (s.le_blockIndex_iff (s.blockIndex i) j).mpr
    ((s.blockIndex_bounds i).1.trans hij)

/-- The singleton partition `s = [1, ..., 1]` of `[0, n - 1]`. -/
def singletonsPartition (n : ℕ) : BlockPartition n where
  m := n
  sizes := fun _ ↦ 1
  pos := fun _ ↦ Nat.zero_lt_one
  sum_eq := by simp

@[simp]
theorem singletonsPartition_m (n : ℕ) : (singletonsPartition n).m = n := rfl

@[simp]
theorem singletonsPartition_sizes (n : ℕ) (k : Fin n) :
    (singletonsPartition n).sizes k = 1 := rfl

@[simp]
theorem singletonsPartition_blockStart (n : ℕ) (k : Fin n) :
    (singletonsPartition n).blockStart k = k.val := by
  change ∑ i ∈ Finset.univ.filter (· < k), (1 : ℕ) = k.val
  have heq : (Finset.univ.filter fun i : Fin n ↦ i < k) = Finset.Iio k := by
    ext i; simp
  rw [heq]
  simp [Fin.card_Iio]

@[simp]
theorem singletonsPartition_blockIndex (n : ℕ) (i : Fin n) :
    (singletonsPartition n).blockIndex i = i := by
  apply (BlockPartition.blockIndex_eq_iff (singletonsPartition n) i i).mpr
  simp

/-- The single-block partition `s = [n]` of `[0, n - 1]` for `0 < n`. -/
def singleBlockPartition (n : ℕ) (hn : 0 < n) : BlockPartition n where
  m := 1
  sizes := fun _ ↦ n
  pos := fun _ ↦ hn
  sum_eq := by simp

@[simp]
theorem singleBlockPartition_m (n : ℕ) (hn : 0 < n) : (singleBlockPartition n hn).m = 1 := rfl

@[simp]
theorem singleBlockPartition_sizes (n : ℕ) (hn : 0 < n) (k : Fin 1) :
    (singleBlockPartition n hn).sizes k = n := rfl

@[simp]
theorem singleBlockPartition_blockStart (n : ℕ) (hn : 0 < n) (k : Fin 1) :
    (singleBlockPartition n hn).blockStart k = 0 := by
  fin_cases k
  exact (singleBlockPartition n hn).blockStart_zero Nat.zero_lt_one

@[simp]
theorem singleBlockPartition_blockIndex (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (singleBlockPartition n hn).blockIndex i = ⟨0, Nat.zero_lt_one⟩ := by
  apply (BlockPartition.blockIndex_eq_iff (singleBlockPartition n hn) i ⟨0, Nat.zero_lt_one⟩).mpr
  simp

end BlockPartitions

/-! ### 2. Block lower-triangular matrices and Properties 1–3 -/

section BlockLowerTriangular

/-- An `n × n` matrix `A` is *block lower-triangular* with respect to `s : BlockPartition n` if all
entries strictly to the right of the block diagonal vanish: `a_{i,j} = 0` whenever
`j ≥ γ_{k(i)} + s_{k(i)}` (`\label{fig:BLT_Structure}`). -/
def IsBlockLowerTriangular {n : ℕ} {R : Type*} [Zero R]
    (s : BlockPartition n) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) ≤ j.val → A i j = 0

/-- Definitional formula for `IsBlockLowerTriangular`. -/
theorem isBlockLowerTriangular_def {n : ℕ} {R : Type*} [Zero R]
    (s : BlockPartition n) (A : Matrix (Fin n) (Fin n) R) :
    IsBlockLowerTriangular s A ↔
      ∀ i j : Fin n, s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) ≤ j.val → A i j = 0 :=
  Iff.rfl

private lemma BlockPartition.blockIndex_lt_iff_start_add_size_le {n : ℕ} (s : BlockPartition n)
    (i j : Fin n) :
    s.blockIndex i < s.blockIndex j ↔
      s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) ≤ j.val := by
  constructor
  · intro hij
    have hk1 : (s.blockIndex i).val + 1 < s.m := by
      have := (s.blockIndex j).isLt
      have : (s.blockIndex i).val < (s.blockIndex j).val := hij
      omega
    let k' : Fin s.m := ⟨(s.blockIndex i).val + 1, hk1⟩
    have hk'le : k' ≤ s.blockIndex j := by
      change (s.blockIndex i).val + 1 ≤ (s.blockIndex j).val
      have : (s.blockIndex i).val < (s.blockIndex j).val := hij
      omega
    have hstart : s.blockStart k' ≤ j.val := (s.le_blockIndex_iff k' j).mp hk'le
    simpa [k', s.blockStart_succ hk1] using hstart
  · intro hle
    by_contra hnot
    have hji : s.blockIndex j ≤ s.blockIndex i := le_of_not_gt hnot
    have hj_lt := (s.blockIndex_bounds j).2
    have hmon : s.blockStart (s.blockIndex j) + s.sizes (s.blockIndex j) ≤
        s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) := by
      rcases eq_or_lt_of_le hji with heq | hlt
      · rw [heq]
      · have hk1 : (s.blockIndex j).val + 1 < s.m := by
          have := (s.blockIndex i).isLt
          have : (s.blockIndex j).val < (s.blockIndex i).val := hlt
          omega
        let k' : Fin s.m := ⟨(s.blockIndex j).val + 1, hk1⟩
        have hk'le : k' ≤ s.blockIndex i := by
          change (s.blockIndex j).val + 1 ≤ (s.blockIndex i).val
          have : (s.blockIndex j).val < (s.blockIndex i).val := hlt
          omega
        calc
          s.blockStart (s.blockIndex j) + s.sizes (s.blockIndex j) = s.blockStart k' := by
            simpa [k'] using (s.blockStart_succ hk1).symm
          _ ≤ s.blockStart (s.blockIndex i) := s.blockStart_mono hk'le
          _ ≤ s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) := Nat.le_add_right _ _
    omega

/-- Equivalence between `IsBlockLowerTriangular s A` and Mathlib's
`A.BlockTriangular (OrderDual.toDual ∘ s.blockIndex)`. -/
theorem isBlockLowerTriangular_iff_blockTriangular {n : ℕ} {R : Type*} [Zero R]
    (s : BlockPartition n) (A : Matrix (Fin n) (Fin n) R) :
    IsBlockLowerTriangular s A ↔ A.BlockTriangular (OrderDual.toDual ∘ s.blockIndex) := by
  constructor
  · intro h i j hij
    exact h i j ((s.blockIndex_lt_iff_start_add_size_le i j).mp (toDual_lt_toDual.mp hij))
  · intro h i j hle
    exact h (toDual_lt_toDual.mpr ((s.blockIndex_lt_iff_start_add_size_le i j).mpr hle))

/-- The identity matrix is block lower-triangular for every partition. -/
theorem isBlockLowerTriangular_one {n : ℕ} {R : Type*} [Zero R] [One R]
    (s : BlockPartition n) :
    IsBlockLowerTriangular s (1 : Matrix (Fin n) (Fin n) R) :=
  (isBlockLowerTriangular_iff_blockTriangular s 1).mpr blockTriangular_one

/-- Property 1: The product of two block lower-triangular matrices is block lower-triangular with
the same block structure. -/
theorem IsBlockLowerTriangular.mul {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {s : BlockPartition n} {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsBlockLowerTriangular s A) (hB : IsBlockLowerTriangular s B) :
    IsBlockLowerTriangular s (A * B) :=
  (isBlockLowerTriangular_iff_blockTriangular s (A * B)).mpr
    (((isBlockLowerTriangular_iff_blockTriangular s A).mp hA).mul
      ((isBlockLowerTriangular_iff_blockTriangular s B).mp hB))

/-- Diagonal block `D_{k,k}` of size `s_k × s_k` extracted from `A` on the `k`-th sub-interval. -/
def diagBlock {n : ℕ} {R : Type*} (s : BlockPartition n)
    (A : Matrix (Fin n) (Fin n) R) (k : Fin s.m) :
    Matrix (Fin (s.sizes k)) (Fin (s.sizes k)) R :=
  Matrix.of fun a b : Fin (s.sizes k) ↦
    A ⟨s.blockStart k + a.val, Nat.lt_of_lt_of_le (by have := a.isLt; omega)
        (s.blockStart_add_size_le k)⟩
      ⟨s.blockStart k + b.val, Nat.lt_of_lt_of_le (by have := b.isLt; omega)
        (s.blockStart_add_size_le k)⟩

@[simp]
theorem diagBlock_apply {n : ℕ} {R : Type*} (s : BlockPartition n)
    (A : Matrix (Fin n) (Fin n) R) (k : Fin s.m) (a b : Fin (s.sizes k)) :
    diagBlock s A k a b =
      A ⟨s.blockStart k + a.val, Nat.lt_of_lt_of_le (by have := a.isLt; omega)
          (s.blockStart_add_size_le k)⟩
        ⟨s.blockStart k + b.val, Nat.lt_of_lt_of_le (by have := b.isLt; omega)
          (s.blockStart_add_size_le k)⟩ :=
  rfl

/-- Index equivalence identifying `Fin (s.sizes k)` with the fiber
`{ i : Fin n // (OrderDual.toDual ∘ s.blockIndex) i = toDual k }`. -/
def blockIndexDualEquiv {n : ℕ} (s : BlockPartition n) (k : Fin s.m) :
    Fin (s.sizes k) ≃ { i : Fin n // (OrderDual.toDual ∘ s.blockIndex) i = toDual k } where
  toFun a :=
    ⟨⟨s.blockStart k + a.val, Nat.lt_of_lt_of_le (by have := a.isLt; omega)
        (s.blockStart_add_size_le k)⟩,
      congrArg OrderDual.toDual ((s.blockIndex_eq_iff _ k).mpr
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left a.isLt (s.blockStart k)⟩)⟩
  invFun i :=
    ⟨i.1.val - s.blockStart k, by
      have hb := ((s.blockIndex_eq_iff i.1 k).mp (OrderDual.toDual.injective i.2))
      omega⟩
  left_inv a := by
    ext
    simp
  right_inv i := by
    ext
    have hb := ((s.blockIndex_eq_iff i.1 k).mp (OrderDual.toDual.injective i.2)).1
    simp [Nat.add_sub_of_le hb]

/-- The determinant of a block lower-triangular matrix is the product of the determinants of its
diagonal blocks `D_{k,k}`. -/
theorem IsBlockLowerTriangular.det_eq_prod_diagBlocks {n : ℕ} {R : Type*} [CommRing R]
    {s : BlockPartition n} {A : Matrix (Fin n) (Fin n) R}
    (hA : IsBlockLowerTriangular s A) :
    A.det = ∏ k : Fin s.m, (diagBlock s A k).det := by
  have hbt := (isBlockLowerTriangular_iff_blockTriangular s A).mp hA
  rw [hbt.det_fintype]
  let e : Fin s.m ≃ (Fin s.m)ᵒᵈ := OrderDual.toDual
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have heq : diagBlock s A k =
      (A.toSquareBlock (OrderDual.toDual ∘ s.blockIndex) (toDual k)).reindex
        (blockIndexDualEquiv s k).symm (blockIndexDualEquiv s k).symm := by
    ext a b
    simp [diagBlock_apply, toSquareBlock_def, blockIndexDualEquiv]
  rw [heq, Matrix.det_reindex_self]

/-- Property 2: A block lower-triangular matrix is invertible if and only if every diagonal block
`D_{k,k}` is invertible. -/
theorem isUnit_det_iff_diagBlocks {n : ℕ} {R : Type*} [CommRing R]
    {s : BlockPartition n} {A : Matrix (Fin n) (Fin n) R}
    (hA : IsBlockLowerTriangular s A) :
    IsUnit A.det ↔ ∀ k : Fin s.m, IsUnit (diagBlock s A k).det := by
  rw [hA.det_eq_prod_diagBlocks, IsUnit.prod_iff]
  simp

/-- Property 3: The inverse of an invertible block lower-triangular matrix is block
lower-triangular with the same block structure. -/
theorem IsBlockLowerTriangular.inv {n : ℕ} {R : Type*} [CommRing R]
    {s : BlockPartition n} {A : Matrix (Fin n) (Fin n) R} [Invertible A]
    (hA : IsBlockLowerTriangular s A) :
    IsBlockLowerTriangular s A⁻¹ :=
  (isBlockLowerTriangular_iff_blockTriangular s A⁻¹).mpr
    (blockTriangular_inv_of_blockTriangular
      ((isBlockLowerTriangular_iff_blockTriangular s A).mp hA))

/-- Property 3 for `Matrix.GeneralLinearGroup`: the inverse of an invertible block
lower-triangular matrix is block lower-triangular. -/
theorem IsBlockLowerTriangular.inv_gl {n : ℕ} {R : Type*} [CommRing R]
    {s : BlockPartition n} {A : Matrix.GeneralLinearGroup (Fin n) R}
    (hA : IsBlockLowerTriangular s A.val) :
    IsBlockLowerTriangular s (A⁻¹).val := by
  let _ : Invertible A.val := ⟨(A⁻¹).val, A.inv_mul, A.mul_inv⟩
  have hinv : (A⁻¹).val = A.val⁻¹ := invOf_eq_nonsing_inv A.val
  rw [hinv]
  exact hA.inv

/-- For `singletonsPartition n`, `IsBlockLowerTriangular` coincides with Mathlib's
`Matrix.IsLowerTriangular`. -/
theorem isBlockLowerTriangular_singletonsPartition_iff {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) :
    IsBlockLowerTriangular (singletonsPartition n) A ↔ A.IsLowerTriangular := by
  constructor
  · intro h i j hij
    apply h i j
    simp only [singletonsPartition_blockIndex, singletonsPartition_blockStart,
      singletonsPartition_sizes]
    exact hij
  · intro h i j hle
    simp only [singletonsPartition_blockIndex, singletonsPartition_blockStart,
      singletonsPartition_sizes] at hle
    exact @h i j hle

/-- Every `n × n` matrix is block lower-triangular for `singleBlockPartition n hn`. -/
theorem isBlockLowerTriangular_singleBlockPartition {n : ℕ} {R : Type*} [Zero R]
    (hn : 0 < n) (A : Matrix (Fin n) (Fin n) R) :
    IsBlockLowerTriangular (singleBlockPartition n hn) A := by
  intro i j hle
  have hidx : (singleBlockPartition n hn).blockIndex i = ⟨0, Nat.zero_lt_one⟩ :=
    singleBlockPartition_blockIndex n hn i
  rw [hidx] at hle
  change 0 + n ≤ j.val at hle
  have hj := j.isLt
  omega

end BlockLowerTriangular

/-! ### 3. Block lower-triangular affine group (`BLTA`) -/

section BLTAGroup

/-- Invertible affine transformation `x ↦ A x + b` on `Fin n → ZMod 2`. -/
def affineVecEquiv {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (b : Fin n → ZMod 2) : Equiv.Perm (Fin n → ZMod 2) where
  toFun x := A.val.mulVec x + b
  invFun y := (A⁻¹).val.mulVec (y - b)
  left_inv x := by
    simp [Matrix.mulVec_mulVec]
  right_inv y := by
    simp [Matrix.mulVec_mulVec]

@[simp]
theorem affineVecEquiv_apply {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (b x : Fin n → ZMod 2) :
    affineVecEquiv A b x = A.val.mulVec x + b :=
  rfl

/-- Coordinate permutation on `Fin (2 ^ n)` induced by `x ↦ A x + b` via `binEquiv n`. -/
def affineCoordPerm {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (b : Fin n → ZMod 2) : Equiv.Perm (Fin (2 ^ n)) :=
  (binEquiv n).trans ((affineVecEquiv A b).trans (binEquiv n).symm)

/-- Action of `affineCoordPerm A b` on `binToFin x`. -/
@[simp]
theorem affineCoordPerm_binToFin {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (b x : Fin n → ZMod 2) :
    affineCoordPerm A b (binToFin x) = binToFin (A.val.mulVec x + b) := by
  ext
  simp [affineCoordPerm]

/-- Identity law for `affineCoordPerm`. -/
@[simp]
theorem affineCoordPerm_one_zero {n : ℕ} :
    affineCoordPerm (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) 0 = 1 := by
  ext j
  obtain ⟨x, rfl⟩ := (binEquiv n).symm.surjective j
  simp [Equiv.Perm.one_def]

/-- Composition law for `affineCoordPerm`. -/
theorem affineCoordPerm_mul {n : ℕ}
    (A B : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (a b : Fin n → ZMod 2) :
    affineCoordPerm A a * affineCoordPerm B b =
      affineCoordPerm (A * B) (A.val.mulVec b + a) := by
  ext j
  obtain ⟨x, rfl⟩ := (binEquiv n).symm.surjective j
  simp [Equiv.Perm.mul_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- Inverse law for `affineCoordPerm`. -/
theorem affineCoordPerm_inv {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (a : Fin n → ZMod 2) :
    (affineCoordPerm A a)⁻¹ = affineCoordPerm A⁻¹ (-((A⁻¹).val.mulVec a)) := by
  apply inv_eq_of_mul_eq_one_right
  rw [affineCoordPerm_mul, mul_inv_cancel, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    A.mul_inv, Matrix.one_mulVec, neg_add_cancel, affineCoordPerm_one_zero]

/-- The block lower-triangular affine group `BLTA(s, n)` as a subgroup of
`Equiv.Perm (Fin (2 ^ n))` (`\label{eq:lemma_join}`). -/
def BLTA {n : ℕ} (s : BlockPartition n) : Subgroup (Equiv.Perm (Fin (2 ^ n))) where
  carrier := {g | ∃ (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (b : Fin n → ZMod 2),
    IsBlockLowerTriangular s A.val ∧ affineCoordPerm A b = g}
  one_mem' := ⟨1, 0, isBlockLowerTriangular_one s, affineCoordPerm_one_zero⟩
  mul_mem' := by
    rintro _ _ ⟨A, a, hA, rfl⟩ ⟨B, b, hB, rfl⟩
    exact ⟨A * B, A.val.mulVec b + a, hA.mul hB, (affineCoordPerm_mul A B a b).symm⟩
  inv_mem' := by
    rintro _ ⟨A, a, hA, rfl⟩
    exact ⟨A⁻¹, -((A⁻¹).val.mulVec a), hA.inv_gl, (affineCoordPerm_inv A a).symm⟩

/-- Membership characterization for `BLTA s`. -/
@[simp, grind =]
theorem mem_blta_iff {n : ℕ} {s : BlockPartition n} {g : Equiv.Perm (Fin (2 ^ n))} :
    g ∈ BLTA s ↔ ∃ (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (b : Fin n → ZMod 2),
      IsBlockLowerTriangular s A.val ∧ affineCoordPerm A b = g :=
  Iff.rfl

/-- `affineCoordPerm A b ∈ BLTA s` whenever `IsBlockLowerTriangular s A.val`. -/
theorem affineCoordPerm_mem_blta {n : ℕ} {s : BlockPartition n}
    {A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)} (hA : IsBlockLowerTriangular s A.val)
    (b : Fin n → ZMod 2) :
    affineCoordPerm A b ∈ BLTA s :=
  ⟨A, b, hA, rfl⟩

/-- The lower-triangular affine group `LTA(2, n) = BLTA([1, ..., 1], n)`. -/
def LTA (n : ℕ) : Subgroup (Equiv.Perm (Fin (2 ^ n))) :=
  BLTA (singletonsPartition n)

/-- Definitional formula for `LTA n`. -/
theorem LTA_def (n : ℕ) : LTA n = BLTA (singletonsPartition n) :=
  rfl

/-- Membership characterization for `LTA n`. -/
@[simp, grind =]
theorem mem_lta_iff {n : ℕ} {g : Equiv.Perm (Fin (2 ^ n))} :
    g ∈ LTA n ↔ ∃ (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (b : Fin n → ZMod 2),
      A.val.IsLowerTriangular ∧ affineCoordPerm A b = g := by
  simp [LTA, mem_blta_iff, isBlockLowerTriangular_singletonsPartition_iff]

/-- The general affine group `GA(2, n)` of all invertible affine coordinate permutations on
`Fin n → ZMod 2`. -/
def GA (n : ℕ) : Subgroup (Equiv.Perm (Fin (2 ^ n))) where
  carrier := {g | ∃ (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (b : Fin n → ZMod 2),
    affineCoordPerm A b = g}
  one_mem' := ⟨1, 0, affineCoordPerm_one_zero⟩
  mul_mem' := by
    rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
    exact ⟨A * B, A.val.mulVec b + a, (affineCoordPerm_mul A B a b).symm⟩
  inv_mem' := by
    rintro _ ⟨A, a, rfl⟩
    exact ⟨A⁻¹, -((A⁻¹).val.mulVec a), (affineCoordPerm_inv A a).symm⟩

/-- For `0 < n`, `GA n` coincides with `BLTA (singleBlockPartition n hn)`. -/
theorem ga_eq_blta_singleBlockPartition (n : ℕ) (hn : 0 < n) :
    GA n = BLTA (singleBlockPartition n hn) := by
  ext g
  simp [GA, mem_blta_iff, isBlockLowerTriangular_singleBlockPartition hn]

/-- Subgroup of variable permutations preserving every block of `s`. -/
def blockVarPermSubgroup {n : ℕ} (s : BlockPartition n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | ∀ i : Fin n, s.blockIndex (π i) = s.blockIndex i}
  one_mem' _ := rfl
  mul_mem' {π₁ π₂} h₁ h₂ i := by
    rw [Equiv.Perm.mul_apply, h₁, h₂]
  inv_mem' {π} hπ i := by
    have h := hπ (π⁻¹ i)
    simpa using h.symm

@[simp, grind =]
theorem mem_blockVarPermSubgroup_iff {n : ℕ} {s : BlockPartition n} {π : Equiv.Perm (Fin n)} :
    π ∈ blockVarPermSubgroup s ↔ ∀ i : Fin n, s.blockIndex (π i) = s.blockIndex i :=
  Iff.rfl

/-- The block-permutation subgroup `P_s(n)` of `Equiv.Perm (Fin (2 ^ n))`, defined as the image of
`blockVarPermSubgroup s` under `coordPermOfVarPermHom n`. -/
def blockPermSubgroup {n : ℕ} (s : BlockPartition n) : Subgroup (Equiv.Perm (Fin (2 ^ n))) :=
  (blockVarPermSubgroup s).map (coordPermOfVarPermHom n)

@[simp, grind =]
theorem mem_blockPermSubgroup_iff {n : ℕ} {s : BlockPartition n} {g : Equiv.Perm (Fin (2 ^ n))} :
    g ∈ blockPermSubgroup s ↔
      ∃ π : Equiv.Perm (Fin n),
        (∀ i : Fin n, s.blockIndex (π i) = s.blockIndex i) ∧ coordPermOfVarPerm π = g :=
  Iff.rfl

/-- Permutation matrix in `GL_n(ZMod 2)` associated to `π : Equiv.Perm (Fin n)`, acting on vectors
by `(permGL π).val.mulVec x = x ∘ π.symm`. -/
def permGL {n : ℕ} (π : Equiv.Perm (Fin n)) : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) where
  val := Matrix.of fun i j : Fin n ↦ if π j = i then 1 else 0
  inv := Matrix.of fun i j : Fin n ↦ if π.symm j = i then 1 else 0
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm i)]
    · by_cases hij : i = j
      · subst hij
        simp
      · have hne : π.symm j ≠ π.symm i := fun h ↦ hij (π.symm.injective h).symm
        simp [Matrix.of_apply, hne, Matrix.one_apply_ne hij]
    · intro k _ hk
      have hne : π k ≠ i := fun h ↦ hk (by
        calc
          k = π.symm (π k) := (Equiv.symm_apply_apply π k).symm
          _ = π.symm i := by rw [h])
      simp [Matrix.of_apply, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (π i)]
    · by_cases hij : i = j
      · subst hij
        simp
      · have hne : π j ≠ π i := fun h ↦ hij (π.injective h).symm
        simp [Matrix.of_apply, hne, Matrix.one_apply_ne hij]
    · intro k _ hk
      have hne : π.symm k ≠ i := fun h ↦ hk (by
        calc
          k = π (π.symm k) := (Equiv.apply_symm_apply π k).symm
          _ = π i := by rw [h])
      simp [Matrix.of_apply, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim

@[simp]
theorem permGL_val_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    (permGL π).val i j = if π j = i then 1 else 0 :=
  rfl

@[simp]
theorem permGL_mulVec {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) :
    (permGL π).val.mulVec x = x ∘ π.symm := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (π.symm i)]
  · simp
  · intro j _ hj
    have hne : π j ≠ i := fun h ↦ hj (by
      calc
        j = π.symm (π j) := (Equiv.symm_apply_apply π j).symm
        _ = π.symm i := by rw [h])
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- `coordPermOfVarPerm π` coincides with the linear affine coordinate permutation
`affineCoordPerm (permGL π) 0`. -/
theorem coordPermOfVarPerm_eq_affineCoordPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    coordPermOfVarPerm π = affineCoordPerm (permGL π) 0 := by
  ext j
  obtain ⟨x, rfl⟩ := (binEquiv n).symm.surjective j
  simp

/-- Every block-preserving variable permutation induces an element of `BLTA s`. -/
theorem blockPermSubgroup_le_blta {n : ℕ} (s : BlockPartition n) :
    blockPermSubgroup s ≤ BLTA s := by
  rintro _ ⟨π, hπ, rfl⟩
  refine ⟨permGL π, 0, ?_, (coordPermOfVarPerm_eq_affineCoordPerm π).symm⟩
  rw [isBlockLowerTriangular_iff_blockTriangular]
  intro i j hij
  rw [permGL_val_apply]
  split_ifs with hp
  · subst hp
    have hne : s.blockIndex (π j) ≠ s.blockIndex j := ne_of_lt (toDual_lt_toDual.mp hij)
    exact (hne (hπ j)).elim
  · rfl

/-- `LTA n` is contained in `BLTA s` for every partition `s`. -/
theorem lta_le_blta {n : ℕ} (s : BlockPartition n) :
    LTA n ≤ BLTA s := by
  intro g hg
  rcases mem_lta_iff.mp hg with ⟨A, b, hA, rfl⟩
  refine ⟨A, b, ?_, rfl⟩
  rw [isBlockLowerTriangular_iff_blockTriangular]
  intro i j hij
  have hij' : s.blockIndex i < s.blockIndex j := toDual_lt_toDual.mp hij
  have hlt : i < j := by
    have h1 := (s.blockIndex_bounds i).2
    have h2 := (s.blockIndex_bounds j).1
    have h3 := (s.blockIndex_lt_iff_start_add_size_le i j).mp hij'
    exact Fin.lt_def.mpr (by omega)
  exact @hA i j hlt

end BLTAGroup

end Papers.arxiv_2101_09679
