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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2101_09679.BLTA

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Counting and Sampling in Block Lower-Triangular Affine Groups

This module formalizes Section IV-A, Section IV-B, and the exact `BLTA(s, n)` group-order entries
of Tables I and II in Geiselhart et al., *On the Automorphism Group of Polar Codes*
(`arXiv:2101.09679v3`):

* Exact cardinality `numInvertibleBLTWhole` and `numInvertibleBLT` of invertible block
  lower-triangular binary matrices (`\label{eq:num_whole_perspective}`,
  `\label{eq:num_block_perspective}`), their equality, and the resulting exact group order
  `Nat.card (BLTA s) = 2 ^ n * numInvertibleBLT s`, together with specializations to `LTA n` and
  `GA n`.
* Invertibility success probabilities `pSuccGL` and `pSuccBLT` (`\label{eq:psucc_gl}`,
  `\label{eq:psucc_blt}`), convergence of `pSuccGL n` to its infimum `pSuccGLLimit`, numerical
  bounds `0.28878 < pSuccGLLimit < 0.28879`, decay
  `pSuccBLT (singletonsPartition n) = 2 ^ (-n) → 0`, and the block-wise diagonal sampling bound
  `pSuccGL n ≤ pSuccGL (s.sizes k)`.
* Exact group-order computations for the block partitions in Table I (`n = 8`) and Table II
  (`n = 7`).

## Main declarations

* `Papers.«arxiv-2101.09679».numInvertibleBLTWhole`,
  `Papers.«arxiv-2101.09679».numInvertibleBLT`,
  `Papers.«arxiv-2101.09679».numInvertibleBLTWhole_eq_numInvertibleBLT`,
  `Papers.«arxiv-2101.09679».natCard_invertibleBLT`,
  `Papers.«arxiv-2101.09679».natCard_blta`,
  `Papers.«arxiv-2101.09679».natCard_lta`,
  `Papers.«arxiv-2101.09679».natCard_ga`.
* `Papers.«arxiv-2101.09679».pSuccGL`,
  `Papers.«arxiv-2101.09679».pSuccGL_eq_card_div`,
  `Papers.«arxiv-2101.09679».pSuccGLLimit`,
  `Papers.«arxiv-2101.09679».tendsto_pSuccGL`,
  `Papers.«arxiv-2101.09679».pSuccGLLimit_bounds`,
  `Papers.«arxiv-2101.09679».pSuccBLT`,
  `Papers.«arxiv-2101.09679».pSuccBLT_eq_prod`,
  `Papers.«arxiv-2101.09679».two_zpow_neg_le_pSuccBLT`,
  `Papers.«arxiv-2101.09679».pSuccBLT_singletonsPartition`,
  `Papers.«arxiv-2101.09679».tendsto_pSuccBLT_singletonsPartition`,
  `Papers.«arxiv-2101.09679».pSuccGL_le_block_diag`.

## Source correspondence

* `PolarAutomorphisms.tex` (`\label{eq:num_whole_perspective}`,
  `\label{eq:num_block_perspective}`, `\label{eq:psucc_gl}`, `\label{eq:psucc_blt}`,
  `\label{tab:code_props_256}`, `\label{tab:code_props_128}`).

## Formalization notes

None.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2101_09679

/-! ### 1. Counting invertible block lower-triangular matrices and `|BLTA(s, n)|` -/

section Counting

/-- Number of invertible block lower-triangular binary matrices over `ZMod 2` for a block
partition `s`, written from the whole-matrix row-by-row perspective
(`N_IBLT(s) = ∏_{i=0}^{n-1} (2^{γ_{k(i)} + s_{k(i)}} - 2^i)`,
`\label{eq:num_whole_perspective}`). -/
@[expose] def numInvertibleBLTWhole {n : ℕ} (s : BlockPartition n) : ℕ :=
  ∏ i : Fin n, (2 ^ (s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i)) - 2 ^ i.val)

/-- Definitional formula for `numInvertibleBLTWhole`. -/
theorem numInvertibleBLTWhole_def {n : ℕ} (s : BlockPartition n) :
    numInvertibleBLTWhole s =
      ∏ i : Fin n, (2 ^ (s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i)) - 2 ^ i.val) :=
  rfl

/-- Number of invertible block lower-triangular binary matrices over `ZMod 2` for a block
partition `s`, written from the block-matrix perspective
(`N_IBLT(s) = ∏_{k=0}^{m-1} (2^{γ_k · s_k} ∏_{i'=0}^{s_k - 1} (2^{s_k} - 2^{i'}))`,
`\label{eq:num_block_perspective}`). -/
@[expose] def numInvertibleBLT {n : ℕ} (s : BlockPartition n) : ℕ :=
  ∏ k : Fin s.m,
    2 ^ (s.blockStart k * s.sizes k) * ∏ i' ∈ Finset.range (s.sizes k), (2 ^ s.sizes k - 2 ^ i')

/-- Definitional formula for `numInvertibleBLT`. -/
theorem numInvertibleBLT_def {n : ℕ} (s : BlockPartition n) :
    numInvertibleBLT s =
      ∏ k : Fin s.m,
        2 ^ (s.blockStart k * s.sizes k) *
          ∏ i' ∈ Finset.range (s.sizes k), (2 ^ s.sizes k - 2 ^ i') :=
  rfl

/-- Equality between the whole-matrix and block-matrix counting formulas for invertible block
lower-triangular matrices (`\label{eq:num_whole_perspective}`,
`\label{eq:num_block_perspective}`). -/
theorem numInvertibleBLTWhole_eq_numInvertibleBLT {n : ℕ} (s : BlockPartition n) :
    numInvertibleBLTWhole s = numInvertibleBLT s := by
  rw [numInvertibleBLTWhole_def, numInvertibleBLT_def]
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := s.blockIndex) (t := (Finset.univ : Finset (Fin s.m))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hfiber :
      (∏ i ∈ Finset.univ.filter fun i : Fin n ↦ s.blockIndex i = k,
          (2 ^ (s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i)) - 2 ^ i.val)) =
        ∏ i' ∈ Finset.range (s.sizes k),
          (2 ^ (s.blockStart k) * (2 ^ s.sizes k - 2 ^ i')) := by
    refine (Finset.prod_bij
      (fun (i' : ℕ) (hi' : i' ∈ Finset.range (s.sizes k)) ↦
        (⟨s.blockStart k + i',
          Nat.lt_of_lt_of_le (by have := Finset.mem_range.mp hi'; omega)
            (s.blockStart_add_size_le k)⟩ : Fin n))
      ?_ ?_ ?_ ?_).symm
    · intro i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply (s.blockIndex_eq_iff _ k).mpr
      have := Finset.mem_range.mp hi'
      dsimp
      omega
    · intro i₁ _ i₂ _ heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hb := (s.blockIndex_eq_iff i k).mp hi
      refine ⟨i.val - s.blockStart k, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      dsimp
      omega
    · intro i' hi'
      have hidx : s.blockIndex ⟨s.blockStart k + i',
          Nat.lt_of_lt_of_le (by have := Finset.mem_range.mp hi'; omega)
            (s.blockStart_add_size_le k)⟩ = k := by
        apply (s.blockIndex_eq_iff _ k).mpr
        have := Finset.mem_range.mp hi'
        dsimp
        omega
      simp only [hidx]
      rw [pow_add, pow_add, ← Nat.mul_sub]
  rw [hfiber, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]

private lemma gl_cast_apply {m : ℕ} {sz : Fin m → ℕ}
    (D : ∀ k : Fin m, Matrix.GeneralLinearGroup (Fin (sz k)) (ZMod 2))
    {k₁ k₂ : Fin m} (hk : k₁ = k₂)
    (r₁ c₁ : Fin (sz k₁)) (r₂ c₂ : Fin (sz k₂))
    (hr : r₁.val = r₂.val) (hc : c₁.val = c₂.val) :
    (D k₁).val r₁ c₁ = (D k₂).val r₂ c₂ := by
  subst hk
  cases Fin.ext hr
  cases Fin.ext hc
  rfl

private lemma rectMatrix_cast_apply {m : ℕ} {sz₁ sz₂ : Fin m → ℕ}
    (L : ∀ k : Fin m, Matrix (Fin (sz₁ k)) (Fin (sz₂ k)) (ZMod 2))
    {k₁ k₂ : Fin m} (hk : k₁ = k₂)
    (r₁ : Fin (sz₁ k₁)) (c₁ : Fin (sz₂ k₁)) (r₂ : Fin (sz₁ k₂)) (c₂ : Fin (sz₂ k₂))
    (hr : r₁.val = r₂.val) (hc : c₁.val = c₂.val) :
    L k₁ r₁ c₁ = L k₂ r₂ c₂ := by
  subst hk
  cases Fin.ext hr
  cases Fin.ext hc
  rfl

private lemma blockIndex_add_eq {n : ℕ} (s : BlockPartition n) (k : Fin s.m)
    (r : Fin (s.sizes k)) (hp : s.blockStart k + r.val < n) :
    s.blockIndex ⟨s.blockStart k + r.val, hp⟩ = k :=
  (s.blockIndex_eq_iff _ k).mpr
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩

private def assembleBLT {n : ℕ} (s : BlockPartition n)
    (D : ∀ k : Fin s.m, Matrix.GeneralLinearGroup (Fin (s.sizes k)) (ZMod 2))
    (L : ∀ k : Fin s.m, Matrix (Fin (s.sizes k)) (Fin (s.blockStart k)) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j : Fin n ↦
    let k := s.blockIndex i
    have hlo : s.blockStart k ≤ i.val := (s.blockIndex_bounds i).1
    have hhi : i.val < s.blockStart k + s.sizes k := (s.blockIndex_bounds i).2
    let r : Fin (s.sizes k) := ⟨i.val - s.blockStart k, by omega⟩
    if hj₁ : j.val < s.blockStart k then
      L k r ⟨j.val, hj₁⟩
    else if hj₂ : j.val < s.blockStart k + s.sizes k then
      (D k).val r ⟨j.val - s.blockStart k, by omega⟩
    else
      0

private lemma assembleBLT_isBlockLowerTriangular {n : ℕ} (s : BlockPartition n)
    (D : ∀ k : Fin s.m, Matrix.GeneralLinearGroup (Fin (s.sizes k)) (ZMod 2))
    (L : ∀ k : Fin s.m, Matrix (Fin (s.sizes k)) (Fin (s.blockStart k)) (ZMod 2)) :
    IsBlockLowerTriangular s (assembleBLT s D L) := by
  intro i j hle
  dsimp [assembleBLT]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private lemma assembleBLT_diag {n : ℕ} (s : BlockPartition n)
    (D : ∀ k : Fin s.m, Matrix.GeneralLinearGroup (Fin (s.sizes k)) (ZMod 2))
    (L : ∀ k : Fin s.m, Matrix (Fin (s.sizes k)) (Fin (s.blockStart k)) (ZMod 2))
    (k : Fin s.m) (r c : Fin (s.sizes k))
    (hr : s.blockStart k + r.val < n) (hc : s.blockStart k + c.val < n) :
    assembleBLT s D L ⟨s.blockStart k + r.val, hr⟩ ⟨s.blockStart k + c.val, hc⟩ =
      (D k).val r c := by
  have hidx : s.blockIndex ⟨s.blockStart k + r.val, hr⟩ = k := blockIndex_add_eq s k r hr
  dsimp [assembleBLT]
  rw [dite_eq_right (by rw [hidx]; omega),
    dite_eq_left (by rw [hidx]; have := c.isLt; omega)]
  exact gl_cast_apply D hidx _ _ _ _
    (by dsimp; rw [hidx]; omega) (by dsimp; rw [hidx]; omega)

private lemma assembleBLT_subdiag {n : ℕ} (s : BlockPartition n)
    (D : ∀ k : Fin s.m, Matrix.GeneralLinearGroup (Fin (s.sizes k)) (ZMod 2))
    (L : ∀ k : Fin s.m, Matrix (Fin (s.sizes k)) (Fin (s.blockStart k)) (ZMod 2))
    (k : Fin s.m) (r : Fin (s.sizes k)) (c : Fin (s.blockStart k))
    (hr : s.blockStart k + r.val < n) (hc : c.val < n) :
    assembleBLT s D L ⟨s.blockStart k + r.val, hr⟩ ⟨c.val, hc⟩ = L k r c := by
  have hidx : s.blockIndex ⟨s.blockStart k + r.val, hr⟩ = k := blockIndex_add_eq s k r hr
  dsimp [assembleBLT]
  rw [dite_eq_left (by rw [hidx]; exact c.isLt)]
  exact rectMatrix_cast_apply L hidx _ _ _ _ (by dsimp; rw [hidx]; omega) rfl

private lemma assembleBLT_apply_of_lt {n : ℕ} (s : BlockPartition n)
    (D : ∀ k : Fin s.m, Matrix.GeneralLinearGroup (Fin (s.sizes k)) (ZMod 2))
    (L : ∀ k : Fin s.m, Matrix (Fin (s.sizes k)) (Fin (s.blockStart k)) (ZMod 2))
    {i j : Fin n} (hj : j.val < s.blockStart (s.blockIndex i)) :
    assembleBLT s D L i j =
      L (s.blockIndex i) ⟨i.val - s.blockStart (s.blockIndex i), by
        have := (s.blockIndex_bounds i).1
        have := (s.blockIndex_bounds i).2
        omega⟩ ⟨j.val, hj⟩ := by
  dsimp [assembleBLT]
  rw [dite_eq_left hj]

private lemma assembleBLT_apply_of_diag {n : ℕ} (s : BlockPartition n)
    (D : ∀ k : Fin s.m, Matrix.GeneralLinearGroup (Fin (s.sizes k)) (ZMod 2))
    (L : ∀ k : Fin s.m, Matrix (Fin (s.sizes k)) (Fin (s.blockStart k)) (ZMod 2))
    {i j : Fin n} (hj₁ : ¬j.val < s.blockStart (s.blockIndex i))
    (hj₂ : j.val < s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i)) :
    assembleBLT s D L i j =
      (D (s.blockIndex i)).val
        ⟨i.val - s.blockStart (s.blockIndex i), by
          have := (s.blockIndex_bounds i).1
          have := (s.blockIndex_bounds i).2
          omega⟩
        ⟨j.val - s.blockStart (s.blockIndex i), by omega⟩ := by
  dsimp [assembleBLT]
  rw [dite_eq_right hj₁, dite_eq_left hj₂]

/-- Decomposes an invertible block lower-triangular binary matrix into its family of invertible
diagonal blocks `D_{k,k} ∈ GL(Fin s_k, ZMod 2)` and strictly sub-diagonal rectangular blocks
`L_k : Matrix (Fin s_k) (Fin γ_k) (ZMod 2)`. -/
private noncomputable def invertibleBLTEquiv {n : ℕ} (s : BlockPartition n) :
    { A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) // IsBlockLowerTriangular s A.val } ≃
      (∀ k : Fin s.m, Matrix.GeneralLinearGroup (Fin (s.sizes k)) (ZMod 2)) ×
        (∀ k : Fin s.m, Matrix (Fin (s.sizes k)) (Fin (s.blockStart k)) (ZMod 2)) where
  toFun A :=
    (fun k ↦
      have hdet : IsUnit A.1.val.det := ⟨Units.map Matrix.detMonoidHom A.1, rfl⟩
      Matrix.nonsingInvUnit (diagBlock s A.1.val k)
        ((isUnit_det_iff_diagBlocks A.2).mp hdet k),
     fun k ↦ Matrix.of fun (r : Fin (s.sizes k)) (c : Fin (s.blockStart k)) ↦
      A.1.val
        ⟨s.blockStart k + r.val,
          Nat.lt_of_lt_of_le (by have := r.isLt; omega) (s.blockStart_add_size_le k)⟩
        ⟨c.val,
          Nat.lt_of_lt_of_le c.isLt
            (Nat.le_trans (Nat.le_add_right _ _) (s.blockStart_add_size_le k))⟩)
  invFun p :=
    let M := assembleBLT s p.1 p.2
    have hM_blt : IsBlockLowerTriangular s M :=
      assembleBLT_isBlockLowerTriangular s p.1 p.2
    have hM_diag : ∀ k : Fin s.m, diagBlock s M k = (p.1 k).val := by
      intro k
      ext r c
      rw [diagBlock_apply]
      exact assembleBLT_diag s p.1 p.2 k r c _ _
    have hM_det : IsUnit M.det := by
      refine (isUnit_det_iff_diagBlocks hM_blt).mpr fun k ↦ ?_
      rw [hM_diag k]
      exact ⟨Units.map Matrix.detMonoidHom (p.1 k), rfl⟩
    ⟨Matrix.nonsingInvUnit M hM_det, hM_blt⟩
  left_inv A := by
    ext i j
    dsimp only [Matrix.nonsingInvUnit, unitOfInvertible]
    set k := s.blockIndex i
    have hlo : s.blockStart k ≤ i.val := (s.blockIndex_bounds i).1
    have hhi : i.val < s.blockStart k + s.sizes k := (s.blockIndex_bounds i).2
    by_cases hj₁ : j.val < s.blockStart k
    · rw [assembleBLT_apply_of_lt s _ _ hj₁, Matrix.of_apply]
      have hi_eq : (⟨s.blockStart k + (i.val - s.blockStart k),
          Nat.lt_of_lt_of_le (by omega) (s.blockStart_add_size_le k)⟩ : Fin n) = i :=
        Fin.ext (by dsimp; omega)
      have hj_eq : (⟨j.val, Nat.lt_of_lt_of_le hj₁
          (Nat.le_trans (Nat.le_add_right _ _) (s.blockStart_add_size_le k))⟩ : Fin n) = j :=
        Fin.ext rfl
      rw [hi_eq, hj_eq]
    · by_cases hj₂ : j.val < s.blockStart k + s.sizes k
      · rw [assembleBLT_apply_of_diag s _ _ hj₁ hj₂]
        change (diagBlock s A.1.val k) ⟨i.val - s.blockStart k, _⟩ ⟨j.val - s.blockStart k, _⟩ =
          A.1.val i j
        rw [diagBlock_apply]
        have hi_eq : (⟨s.blockStart k + (i.val - s.blockStart k),
            Nat.lt_of_lt_of_le (by omega) (s.blockStart_add_size_le k)⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        have hj_eq : (⟨s.blockStart k + (j.val - s.blockStart k),
            Nat.lt_of_lt_of_le (by omega) (s.blockStart_add_size_le k)⟩ : Fin n) = j :=
          Fin.ext (by dsimp; omega)
        rw [hi_eq, hj_eq]
      · have hj₁' : ¬j.val < s.blockStart (s.blockIndex i) := hj₁
        have hj₂' : ¬j.val < s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) := hj₂
        have hge : s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) ≤ j.val := by
          change s.blockStart k + s.sizes k ≤ j.val
          omega
        dsimp [assembleBLT]
        rw [dite_eq_right hj₁', dite_eq_right hj₂']
        exact (A.2 i j hge).symm
  right_inv p := by
    rcases p with ⟨D, L⟩
    ext k r c
    · dsimp only [Matrix.nonsingInvUnit, unitOfInvertible]
      rw [diagBlock_apply]
      exact assembleBLT_diag s D L k r c _ _
    · dsimp only [Matrix.nonsingInvUnit, unitOfInvertible]
      rw [Matrix.of_apply]
      exact assembleBLT_subdiag s D L k r c _ _

/-- Exact count of invertible block lower-triangular matrices in `GL(n, F_2)` for a block
partition `s` (`\label{eq:num_block_perspective}`). -/
theorem natCard_invertibleBLT {n : ℕ} (s : BlockPartition n) :
    Nat.card { A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) // IsBlockLowerTriangular s A.val } =
      numInvertibleBLT s := by
  rw [Nat.card_congr (invertibleBLTEquiv s), Nat.card_prod, Nat.card_pi, Nat.card_pi,
    ← Finset.prod_mul_distrib, numInvertibleBLT_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [mul_comm, Matrix.card_GL_field, ZMod.card,
    Fin.prod_univ_eq_prod_range (fun i' ↦ 2 ^ s.sizes k - 2 ^ i') (s.sizes k)]
  congr 1
  change Nat.card (Fin (s.sizes k) → Fin (s.blockStart k) → ZMod 2) =
    2 ^ (s.blockStart k * s.sizes k)
  rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← pow_mul, mul_comm]

/-- Injectivity of `(A, b) ↦ affineCoordPerm A b` on `GL(n, F_2) × (Fin n → ZMod 2)`. -/
theorem affineCoordPerm_injective {n : ℕ} :
    Function.Injective
      (fun p : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) × (Fin n → ZMod 2) ↦
        affineCoordPerm p.1 p.2) := by
  rintro ⟨A₁, b₁⟩ ⟨A₂, b₂⟩ heq
  have hb : b₁ = b₂ := by
    have h0 := congrFun (congrArg DFunLike.coe heq) (binToFin (0 : Fin n → ZMod 2))
    simp only [affineCoordPerm_binToFin, Matrix.mulVec_zero, zero_add] at h0
    simpa using congrArg finToBin h0
  subst hb
  have hA : A₁ = A₂ := by
    apply Units.ext
    ext i j
    have hj := congrFun (congrArg DFunLike.coe heq) (binToFin (Pi.single j (1 : ZMod 2)))
    simp only [affineCoordPerm_binToFin] at hj
    have hv := congrArg (fun idx ↦ finToBin idx i) hj
    simp only [finToBin_binToFin, Pi.add_apply] at hv
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv
  exact Prod.ext hA rfl

/-- Exact order `|BLTA(s, n)| = 2^n · N_IBLT(s)` of the block lower-triangular affine group
(Section IV-A). -/
theorem natCard_blta {n : ℕ} (s : BlockPartition n) :
    Nat.card (BLTA s) = 2 ^ n * numInvertibleBLT s := by
  let f :
      { A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) // IsBlockLowerTriangular s A.val } ×
        (Fin n → ZMod 2) → BLTA s :=
    fun p ↦ ⟨affineCoordPerm p.1.1 p.2, affineCoordPerm_mem_blta p.1.2 p.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨A₁, hA₁⟩, b₁⟩ ⟨⟨A₂, hA₂⟩, b₂⟩ h
      have h' : affineCoordPerm A₁ b₁ = affineCoordPerm A₂ b₂ := congrArg Subtype.val h
      have hp := @affineCoordPerm_injective n (A₁, b₁) (A₂, b₂) h'
      rcases Prod.mk.inj hp with ⟨hA, hb⟩
      exact Prod.ext (Subtype.ext hA) hb
    · rintro ⟨g, hg⟩
      rcases mem_blta_iff.mp hg with ⟨A, b, hA, rfl⟩
      exact ⟨⟨⟨A, hA⟩, b⟩, rfl⟩
  calc
    Nat.card (BLTA s) =
        Nat.card
          ({ A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) // IsBlockLowerTriangular s A.val } ×
            (Fin n → ZMod 2)) :=
      (Nat.card_congr (Equiv.ofBijective f hbij)).symm
    _ = Nat.card
          { A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) // IsBlockLowerTriangular s A.val } *
          Nat.card (Fin n → ZMod 2) :=
      Nat.card_prod _ _
    _ = numInvertibleBLT s * 2 ^ n := by
      rw [natCard_invertibleBLT, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    _ = 2 ^ n * numInvertibleBLT s := mul_comm _ _

/-- Exact order `|LTA(2, n)| = 2^n · 2^{n(n - 1)/2}` of the lower-triangular affine group
(Section IV-A). -/
theorem natCard_lta (n : ℕ) :
    Nat.card (LTA n) = 2 ^ n * 2 ^ (n * (n - 1) / 2) := by
  rw [LTA_def, natCard_blta, numInvertibleBLT_def]
  congr 1
  change (∏ k : Fin n, 2 ^ ((singletonsPartition n).blockStart k * 1) *
    ∏ i' ∈ Finset.range 1, (2 ^ 1 - 2 ^ i')) = 2 ^ (n * (n - 1) / 2)
  simp only [singletonsPartition_blockStart, mul_one, Finset.prod_range_one, pow_one, pow_zero,
    Nat.reduceSub, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) n, Finset.sum_range_id]

/-- Exact order `|GA(2, n)| = 2^n · ∏_{i'=0}^{n-1} (2^n - 2^{i'})` of the general affine group
for `0 < n` (Section IV-A). -/
theorem natCard_ga (n : ℕ) (hn : 0 < n) :
    Nat.card (GA n) = 2 ^ n * ∏ i ∈ Finset.range n, (2 ^ n - 2 ^ i) := by
  rw [ga_eq_blta_singleBlockPartition n hn, natCard_blta, numInvertibleBLT_def]
  congr 1
  change (∏ k : Fin 1, 2 ^ ((singleBlockPartition n hn).blockStart k * n) *
    ∏ i' ∈ Finset.range n, (2 ^ n - 2 ^ i')) = ∏ i ∈ Finset.range n, (2 ^ n - 2 ^ i)
  simp only [singleBlockPartition_blockStart, zero_mul, pow_zero, one_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_one]

end Counting

/-! ### 2. Sampling success probabilities and asymptotic bounds -/

section Sampling

/-- Success probability `p_{succ,GL}(n) = ∏_{i'=1}^n (1 - 2^{-i'})` that a uniformly random
`n × n` binary matrix over `ZMod 2` is invertible (`\label{eq:psucc_gl}`). -/
@[expose] noncomputable def pSuccGL (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, (1 - (2 : ℝ) ^ (-(i : ℤ)))

/-- Definitional formula for `pSuccGL`. -/
theorem pSuccGL_def (n : ℕ) :
    pSuccGL n = ∏ i ∈ Finset.Icc 1 n, (1 - (2 : ℝ) ^ (-(i : ℤ))) :=
  rfl

@[simp]
theorem pSuccGL_zero : pSuccGL 0 = 1 := by
  simp [pSuccGL_def]

theorem pSuccGL_succ (n : ℕ) :
    pSuccGL (n + 1) = pSuccGL n * (1 - (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) := by
  rw [pSuccGL_def, pSuccGL_def, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

/-- Ratio identity `|GL(n, F_2)| / 2^{n^2} = ∏_{i'=1}^n (1 - 2^{-i'})` (`\label{eq:psucc_gl}`). -/
theorem pSuccGL_eq_card_div (n : ℕ) :
    ((∏ i ∈ Finset.range n, (2 ^ n - 2 ^ i : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ (n ^ 2) = pSuccGL n := by
  have hprod :
      ((∏ i ∈ Finset.range n, (2 ^ n - 2 ^ i : ℕ) : ℕ) : ℝ) =
        (2 : ℝ) ^ (n ^ 2) * ∏ i ∈ Finset.range n, (1 - (2 : ℝ) ^ (-((n - i : ℕ) : ℤ))) := by
    rw [Nat.cast_prod]
    have hterm :
        ∀ i ∈ Finset.range n,
          ((2 ^ n - 2 ^ i : ℕ) : ℝ) =
            (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-((n - i : ℕ) : ℤ))) := by
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (le_of_lt hin)), Nat.cast_pow,
        Nat.cast_pow, Nat.cast_ofNat, mul_sub, mul_one, ← zpow_natCast (2 : ℝ) n,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast (2 : ℝ) i]
      congr 2
      omega
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← pow_mul, ← sq]
  rw [hprod, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), pSuccGL_def]
  refine Finset.prod_bij (fun (i : ℕ) (hi : i ∈ Finset.range n) ↦ n - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hin := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_range.mp hi₁
    have h2 := Finset.mem_range.mp hi₂
    omega
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    refine ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

/-- `pSuccGL n` is strictly positive for all `n`. -/
theorem pSuccGL_pos (n : ℕ) : 0 < pSuccGL n := by
  rw [pSuccGL_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hpow : (1 : ℝ) < (2 : ℝ) ^ i := one_lt_pow₀ (by norm_num) (by omega)
  have hlt : (2 : ℝ) ^ (-(i : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ hpow
  linarith

/-- `pSuccGL` is strictly decreasing in `n`. -/
theorem pSuccGL_strictAnti : StrictAnti pSuccGL := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [pSuccGL_succ]
  have hlt : 1 - (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < 1 := by
    have hpos : 0 < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := zpow_pos (by norm_num) _
    linarith
  exact mul_lt_of_lt_one_right (pSuccGL_pos n) hlt

/-- `pSuccGL` is antitone in `n`. -/
theorem pSuccGL_antitone : Antitone pSuccGL :=
  pSuccGL_strictAnti.antitone

/-- Asymptotic invertible-matrix density `lim_{n → ∞} ∏_{i'=1}^n (1 - 2^{-i'}) ≈ 0.288788...`
(`\label{eq:psucc_gl}`). -/
noncomputable def pSuccGLLimit : ℝ :=
  ⨅ n : ℕ, pSuccGL n

private lemma bddBelow_range_pSuccGL : BddBelow (Set.range pSuccGL) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact (pSuccGL_pos n).le⟩

/-- `pSuccGL n` converges to `pSuccGLLimit` as `n → ∞` (`\label{eq:psucc_gl}`). -/
theorem tendsto_pSuccGL :
    Filter.Tendsto pSuccGL Filter.atTop (nhds pSuccGLLimit) :=
  tendsto_atTop_ciInf pSuccGL_antitone bddBelow_range_pSuccGL

/-- `pSuccGLLimit` lower-bounds `pSuccGL n` for every `n`. -/
theorem pSuccGLLimit_le (n : ℕ) : pSuccGLLimit ≤ pSuccGL n :=
  ciInf_le bddBelow_range_pSuccGL n

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf_nonneg : ∀ i ∈ s, 0 ≤ f i) (hf_sum : ∑ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf_nonneg a (Finset.mem_insert_self a s)
    have hs_nonneg : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf_nonneg i (Finset.mem_insert_of_mem hi)
    have hS_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs_nonneg
    have hS_le : ∑ i ∈ s, f i ≤ 1 := by
      rw [Finset.sum_insert ha] at hf_sum
      linarith
    have hfa_le : f a ≤ 1 := by
      rw [Finset.sum_insert ha] at hf_sum
      linarith
    have hih := ih hs_nonneg hS_le
    have hmul : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private lemma tail_geom_sum_eq (N k : ℕ) :
    ∑ j ∈ Finset.Icc (N + 1) (N + k), (2 : ℝ) ^ (-(j : ℤ)) =
      (2 : ℝ) ^ (-(N : ℤ)) - (2 : ℝ) ^ (-((N + k : ℕ) : ℤ)) := by
  induction k with
  | zero =>
    have hempty : Finset.Icc (N + 1) (N + 0) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty]
    simp
  | succ k ih =>
    have hsplit : Finset.Icc (N + 1) (N + (k + 1)) =
        insert (N + k + 1) (Finset.Icc (N + 1) (N + k)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + k + 1 ∉ Finset.Icc (N + 1) (N + k) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    have htwo : (2 : ℝ) ^ (-((N + k : ℕ) : ℤ)) =
        2 * (2 : ℝ) ^ (-((N + k + 1 : ℕ) : ℤ)) := by
      have hexp : (-((N + k : ℕ) : ℤ)) = 1 + (-((N + k + 1 : ℕ) : ℤ)) := by omega
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    have hassoc : N + (k + 1) = N + k + 1 := by omega
    rw [hassoc]
    linarith

private lemma tail_prod_ge (N k : ℕ) :
    1 - (2 : ℝ) ^ (-(N : ℤ)) ≤ ∏ j ∈ Finset.Icc (N + 1) (N + k), (1 - (2 : ℝ) ^ (-(j : ℤ))) := by
  have hsum_eq := tail_geom_sum_eq N k
  have hsum_le : ∑ j ∈ Finset.Icc (N + 1) (N + k), (2 : ℝ) ^ (-(j : ℤ)) ≤
      (2 : ℝ) ^ (-(N : ℤ)) := by
    rw [hsum_eq]
    have hpos : 0 ≤ (2 : ℝ) ^ (-((N + k : ℕ) : ℤ)) := zpow_nonneg (by norm_num) _
    linarith
  have hle1 : (2 : ℝ) ^ (-(N : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hweier := one_sub_sum_le_prod_one_sub (Finset.Icc (N + 1) (N + k))
    (fun j ↦ (2 : ℝ) ^ (-(j : ℤ))) (fun j _ ↦ zpow_nonneg (by norm_num) _) (hsum_le.trans hle1)
  linarith

private lemma pSuccGL_split (N k : ℕ) :
    pSuccGL (N + k) = pSuccGL N * ∏ j ∈ Finset.Icc (N + 1) (N + k), (1 - (2 : ℝ) ^ (-(j : ℤ))) := by
  induction k with
  | zero =>
    have hempty : Finset.Icc (N + 1) (N + 0) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty]
    simp
  | succ k ih =>
    have hsplit : Finset.Icc (N + 1) (N + (k + 1)) =
        insert (N + k + 1) (Finset.Icc (N + 1) (N + k)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + k + 1 ∉ Finset.Icc (N + 1) (N + k) := by simp
    have hnk : N + (k + 1) = (N + k) + 1 := by omega
    conv_lhs => rw [hnk]
    rw [pSuccGL_succ, ih, hsplit, Finset.prod_insert hnotmem]
    ring

private lemma pSuccGL_eq_ratCast (n : ℕ) :
    pSuccGL n = ((∏ i ∈ Finset.Icc 1 n, (1 - (2 : ℚ) ^ (-(i : ℤ))) : ℚ) : ℝ) := by
  rw [pSuccGL_def, Rat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

private def ratProdAux : ℕ → ℚ
  | 0 => 1
  | n + 1 => ratProdAux n * (1 - (2 : ℚ) ^ (-((n + 1 : ℕ) : ℤ)))

private lemma ratProdAux_eq (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, (1 - (2 : ℚ) ^ (-(i : ℤ)))) = ratProdAux n := by
  induction n with
  | zero => simp [ratProdAux]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, ratProdAux]

private lemma pSuccGL_18_eq :
    pSuccGL 18 = ((∏ i ∈ Finset.Icc (1 : ℕ) 18, (1 - (2 : ℚ) ^ (-(i : ℤ))) : ℚ) : ℝ) :=
  pSuccGL_eq_ratCast 18

private lemma rat_prod_18_upper :
    (∏ i ∈ Finset.Icc (1 : ℕ) 18, (1 - (2 : ℚ) ^ (-(i : ℤ)))) < (28879 : ℚ) / 100000 := by
  rw [ratProdAux_eq 18]
  norm_num [ratProdAux]

private lemma rat_prod_18_lower :
    (28878 : ℚ) / 100000 <
      (∏ i ∈ Finset.Icc (1 : ℕ) 18, (1 - (2 : ℚ) ^ (-(i : ℤ)))) * (1 - (2 : ℚ) ^ (-18 : ℤ)) := by
  rw [ratProdAux_eq 18]
  norm_num [ratProdAux]

/-- Numerical enclosure `0.28878 < pSuccGLLimit < 0.28879` (`\label{eq:psucc_gl}`). -/
theorem pSuccGLLimit_bounds :
    (0.28878 : ℝ) < pSuccGLLimit ∧ pSuccGLLimit < (0.28879 : ℝ) := by
  have h18_upper : pSuccGL 18 < (0.28879 : ℝ) := by
    rw [pSuccGL_18_eq]
    have hcast :
        (((∏ i ∈ Finset.Icc (1 : ℕ) 18, (1 - (2 : ℚ) ^ (-(i : ℤ))) : ℚ) : ℝ)) <
          (((28879 : ℚ) / 100000 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr rat_prod_18_upper
    exact lt_of_lt_of_eq hcast (by norm_num)
  have h18_lower : (0.28878 : ℝ) < pSuccGL 18 * (1 - (2 : ℝ) ^ (-18 : ℤ)) := by
    rw [pSuccGL_18_eq]
    have hcast :
        (((28878 : ℚ) / 100000 : ℚ) : ℝ) <
          (((∏ i ∈ Finset.Icc (1 : ℕ) 18, (1 - (2 : ℚ) ^ (-(i : ℤ)))) *
              (1 - (2 : ℚ) ^ (-18 : ℤ)) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr rat_prod_18_lower
    have hlo_eq : (((28878 : ℚ) / 100000 : ℚ) : ℝ) = (0.28878 : ℝ) := by norm_num
    have hhi_eq :
        (((∏ i ∈ Finset.Icc (1 : ℕ) 18, (1 - (2 : ℚ) ^ (-(i : ℤ)))) *
            (1 - (2 : ℚ) ^ (-18 : ℤ)) : ℚ) : ℝ) =
          ((∏ i ∈ Finset.Icc (1 : ℕ) 18, (1 - (2 : ℚ) ^ (-(i : ℤ))) : ℚ) : ℝ) *
            (1 - (2 : ℝ) ^ (-18 : ℤ)) := by
      rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_zpow]
      norm_num
    rwa [hlo_eq, hhi_eq] at hcast
  refine ⟨?_, lt_of_le_of_lt (pSuccGLLimit_le 18) h18_upper⟩
  have hlow_all : ∀ n : ℕ, pSuccGL 18 * (1 - (2 : ℝ) ^ (-18 : ℤ)) ≤ pSuccGL n := by
    intro n
    by_cases hn : n ≤ 18
    · have h1 : pSuccGL 18 ≤ pSuccGL n := pSuccGL_antitone hn
      have h2 : pSuccGL 18 * (1 - (2 : ℝ) ^ (-18 : ℤ)) ≤ pSuccGL 18 :=
        mul_le_of_le_one_right (pSuccGL_pos 18).le (by norm_num)
      exact h2.trans h1
    · have hsplit := pSuccGL_split 18 (n - 18)
      have hnk : 18 + (n - 18) = n := by omega
      rw [hnk] at hsplit
      rw [hsplit]
      have htail : (1 - (2 : ℝ) ^ (-18 : ℤ)) ≤
          ∏ j ∈ Finset.Icc (18 + 1) n, (1 - (2 : ℝ) ^ (-(j : ℤ))) := by
        rw [← hnk]
        exact tail_prod_ge 18 (n - 18)
      have hpos : 0 ≤ pSuccGL 18 := (pSuccGL_pos 18).le
      exact mul_le_mul_of_nonneg_left htail hpos
  exact lt_of_lt_of_le h18_lower (le_ciInf hlow_all)

/-- Every `pSuccGL n` exceeds `0.28878` (`\label{eq:psucc_gl}`). -/
theorem pSuccGL_gt_const (n : ℕ) : (0.28878 : ℝ) < pSuccGL n :=
  lt_of_lt_of_le pSuccGLLimit_bounds.1 (pSuccGLLimit_le n)

/-- Success probability `p_{succ,BLT}(s) = N_IBLT(s) / ∏_{i=0}^{n-1} 2^{γ_{k(i)} + s_{k(i)}}`
that a uniformly random block lower-triangular binary matrix is invertible
(`\label{eq:psucc_blt}`). -/
@[expose] noncomputable def pSuccBLT {n : ℕ} (s : BlockPartition n) : ℝ :=
  (numInvertibleBLTWhole s : ℝ) /
    ∏ i : Fin n, (2 : ℝ) ^ (s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i))

/-- Definitional formula for `pSuccBLT`. -/
theorem pSuccBLT_def {n : ℕ} (s : BlockPartition n) :
    pSuccBLT s =
      (numInvertibleBLTWhole s : ℝ) /
        ∏ i : Fin n, (2 : ℝ) ^ (s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i)) :=
  rfl

/-- Product formula `p_{succ,BLT}(s) = ∏_{i=0}^{n-1} (1 - 2^{i - γ_{k(i)} - s_{k(i)}})`
(`\label{eq:psucc_blt}`). -/
theorem pSuccBLT_eq_prod {n : ℕ} (s : BlockPartition n) :
    pSuccBLT s =
      ∏ i : Fin n,
        (1 - (2 : ℝ) ^
          ((i.val : ℤ) - (s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) : ℤ))) := by
  rw [pSuccBLT_def, numInvertibleBLTWhole_def, Nat.cast_prod]
  have hnum :
      (∏ i : Fin n,
          ((2 ^ (s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i)) - 2 ^ i.val : ℕ) : ℝ)) =
        (∏ i : Fin n, (2 : ℝ) ^ (s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i))) *
          ∏ i : Fin n,
            (1 - (2 : ℝ) ^
              ((i.val : ℤ) - (s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) : ℤ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi := (s.blockIndex_bounds i).2
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (le_of_lt hi)), Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, mul_sub, mul_one, ← zpow_natCast (2 : ℝ),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast (2 : ℝ) i.val]
    congr 2
    omega
  have hden_ne :
      (∏ i : Fin n, (2 : ℝ) ^ (s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact pow_ne_zero _ (by norm_num)
  rw [hnum, mul_div_cancel_left₀ _ hden_ne]

private lemma real_prod_le_prod {ι : Type*} (t : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ t, 0 ≤ f i) (hfg : ∀ i ∈ t, f i ≤ g i) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t' ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t')
    have hfga := hfg a (Finset.mem_insert_self a t')
    have ht_nonneg : 0 ≤ ∏ i ∈ t', f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih ht_nonneg (hfa.trans hfga)

/-- Lower bound `2^{-n} ≤ p_{succ,BLT}(s)` for every block partition `s`
(`\label{eq:psucc_blt}`). -/
theorem two_zpow_neg_le_pSuccBLT {n : ℕ} (s : BlockPartition n) :
    (2 : ℝ) ^ (-(n : ℤ)) ≤ pSuccBLT s := by
  rw [pSuccBLT_eq_prod]
  have hconst : (2 : ℝ) ^ (-(n : ℤ)) = ∏ _i : Fin n, (1 - (2 : ℝ) ^ (-1 : ℤ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hhalf : 1 - (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
    rw [hhalf, ← zpow_natCast, ← zpow_mul]
    congr 1
    omega
  rw [hconst]
  refine real_prod_le_prod Finset.univ _ _ (fun _ _ ↦ by norm_num) fun i _ ↦ ?_
  have hi := (s.blockIndex_bounds i).2
  have hexp :
      (i.val : ℤ) - (s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) : ℤ) ≤ -1 := by
    omega
  have hpow :
      (2 : ℝ) ^ ((i.val : ℤ) - (s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) : ℤ)) ≤
        (2 : ℝ) ^ (-1 : ℤ) :=
    (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hexp
  linarith

/-- For the singleton partition `s = [1, ..., 1]`, `p_{succ,BLT}(s) = 2^{-n}`
(`\label{eq:psucc_blt}`). -/
theorem pSuccBLT_singletonsPartition (n : ℕ) :
    pSuccBLT (singletonsPartition n) = (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [pSuccBLT_eq_prod]
  simp only [singletonsPartition_blockIndex, singletonsPartition_blockStart,
    singletonsPartition_sizes, Nat.cast_one]
  have hprod :
      (∏ i : Fin n, (1 - (2 : ℝ) ^ ((i.val : ℤ) - (i.val + 1 : ℤ)))) =
        ∏ _i : Fin n, (2 : ℝ) ^ (-1 : ℤ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hexp : (i.val : ℤ) - (i.val + 1 : ℤ) = -1 := by omega
    rw [hexp]
    norm_num
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ← zpow_mul]
  congr 1
  omega

/-- Exponential decay `p_{succ,BLT}([1, ..., 1]) → 0` as `n → ∞` (`\label{eq:psucc_blt}`). -/
theorem tendsto_pSuccBLT_singletonsPartition :
    Filter.Tendsto (fun n : ℕ ↦ pSuccBLT (singletonsPartition n)) Filter.atTop (nhds 0) := by
  simp_rw [pSuccBLT_singletonsPartition]
  have hpow : (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) = fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n := by
    ext n
    rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
  rw [hpow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Each diagonal block `D_{k,k}` of size `s_k` has invertibility probability
`pSuccGL (s.sizes k) ≥ pSuccGL n` (Section IV-B). -/
theorem pSuccGL_le_block_diag {n : ℕ} (s : BlockPartition n) (k : Fin s.m) :
    pSuccGL n ≤ pSuccGL (s.sizes k) := by
  have hk : s.sizes k ≤ n :=
    Nat.le_trans (Nat.le_add_left _ _) (s.blockStart_add_size_le k)
  exact pSuccGL_antitone hk

/-- Combined diagonal sampling bound `0.28878 < pSuccGLLimit ≤ pSuccGL n ≤ pSuccGL (s.sizes k)`
for every block `k` (Section IV-B). -/
theorem block_diag_sampling_bounds {n : ℕ} (s : BlockPartition n) (k : Fin s.m) :
    (0.28878 : ℝ) < pSuccGLLimit ∧
      pSuccGLLimit ≤ pSuccGL n ∧
      pSuccGL n ≤ pSuccGL (s.sizes k) :=
  ⟨pSuccGLLimit_bounds.1, pSuccGLLimit_le n, pSuccGL_le_block_diag s k⟩

/-- Worst-case attainment `pSuccGL ((singleBlockPartition n hn).sizes ⟨0, _⟩) = pSuccGL n` for
`s = [n]` (Section IV-B). -/
theorem pSuccGL_singleBlockPartition (n : ℕ) (hn : 0 < n) :
    pSuccGL ((singleBlockPartition n hn).sizes ⟨0, Nat.zero_lt_one⟩) = pSuccGL n :=
  rfl

end Sampling

/-! ### 3. Concrete group orders in Tables I and II -/

section ConcreteTables

/-- The sum of elements of a `List ℕ` indexed by `Fin l.length` equals `l.sum`. -/
theorem sum_fin_list : ∀ (l : List ℕ), ∑ k : Fin l.length, l[k] = l.sum
  | [] => by simp
  | a :: t => by
    change ∑ k : Fin (t.length + 1), (a :: t)[k] = (a :: t).sum
    rw [Fin.sum_univ_succ]
    simp

/-- Constructs a `BlockPartition sizes.sum` from a list of positive block sizes. -/
@[expose] def blockPartitionOfList (sizes : List ℕ) (hpos : ∀ x ∈ sizes, 0 < x) :
    BlockPartition sizes.sum where
  m := sizes.length
  sizes := fun k ↦ sizes[k]
  pos := fun k ↦ hpos sizes[k] (List.getElem_mem k.isLt)
  sum_eq := sum_fin_list sizes

/-- Table I (`(256, 128)`, `n = 8`), Bhattacharyya design at `1 dB` (`s = [2, 1, 1, 1, 1, 1, 1]`):
`|BLTA(s, 8)| = 206,158,430,208 ≈ 2.06 · 10^{11}` (`\label{tab:code_props_256}`). -/
theorem table1_bhat_1dB_card :
    Nat.card (BLTA (blockPartitionOfList [2, 1, 1, 1, 1, 1, 1] (by decide))) = 206158430208 := by
  rw [natCard_blta]
  decide

/-- Table I (`(256, 128)`, `n = 8`), `I_min = {31, 99}` (`s = [5, 3]`):
`|BLTA(s, 8)| = 14,091,959,496,867,840 ≈ 1.41 · 10^{16}` (`\label{tab:code_props_256}`). -/
theorem table1_psmc_5_3_card :
    Nat.card (BLTA (blockPartitionOfList [5, 3] (by decide))) = 14091959496867840 := by
  rw [natCard_blta]
  decide

/-- Table I (`(256, 128)`, `n = 8`), `I_min = {31, 57}` (`s = [3, 5]`):
`|BLTA(s, 8)| = 14,091,959,496,867,840 ≈ 1.41 · 10^{16}` (`\label{tab:code_props_256}`). -/
theorem table1_psmc_3_5_card :
    Nat.card (BLTA (blockPartitionOfList [3, 5] (by decide))) = 14091959496867840 := by
  rw [natCard_blta]
  decide

/-- Table II (`(128, 64)`, `n = 7`), Bhattacharyya design at `1 dB` (`s = [2, 2, 1, 1, 1]`):
`|BLTA(s, 7)| = 2,415,919,104 ≈ 2.42 · 10^9` (`\label{tab:code_props_128}`). -/
theorem table2_bhat_1dB_card :
    Nat.card (BLTA (blockPartitionOfList [2, 2, 1, 1, 1] (by decide))) = 2415919104 := by
  rw [natCard_blta]
  decide

/-- Table II (`(128, 64)`, `n = 7`), `I_min = {27, 56}` (`s = [3, 4]`):
`|BLTA(s, 7)| = 1,775,700,541,440 ≈ 1.78 · 10^{12}` (`\label{tab:code_props_128}`). -/
theorem table2_psmc_3_4_card :
    Nat.card (BLTA (blockPartitionOfList [3, 4] (by decide))) = 1775700541440 := by
  rw [natCard_blta]
  decide

/-- Table II (`(128, 64)`, `n = 7`), `I_min = {23, 112}` (`s = [4, 3]`):
`|BLTA(s, 7)| = 1,775,700,541,440 ≈ 1.78 · 10^{12}` (`\label{tab:code_props_128}`). -/
theorem table2_psmc_4_3_card :
    Nat.card (BLTA (blockPartitionOfList [4, 3] (by decide))) = 1775700541440 := by
  rw [natCard_blta]
  decide

/-- Table II (`(128, 64)`, `n = 7`), `RM(3, 7)` (`s = [7]`):
`|BLTA(s, 7)| = 20,972,799,094,947,840 ≈ 2.10 · 10^{16}` (`\label{tab:code_props_128}`). -/
theorem table2_rm37_card :
    Nat.card (BLTA (blockPartitionOfList [7] (by decide))) = 20972799094947840 := by
  rw [natCard_blta]
  decide

end ConcreteTables

end Papers.arxiv_2101_09679
