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

public import Papers.arxiv_2101_09679.LTAAut
public import Papers.arxiv_2101_09679.Stabilizer.Algorithm

/-!
# Block Reversal, Block LUP Decomposition, and the BLTA Join Theorem

This module formalizes Section IV (Lemma 1 and Theorem 2) of Geiselhart et al.,
*On the Automorphism Group of Polar Codes* (`arXiv:2101.09679v3`):

* The block-reversal variable permutation `blockReversalVarPerm` and its permutation matrix
  `blockReversalGL` (`\label{eq:pbr}`), together with the conjugation identity
  `L₂ = P_BR(s) * U * P_BR(s)` turning a block lower-triangular matrix `U` with upper-triangular
  diagonal blocks into a lower-triangular matrix `L₂`.
* Block-preserving LUP factorization `permGL P * A = L * U`
  (`exists_lup_of_isBlockLowerTriangular`) and the five-factor decomposition
  `A = permGL P₁ * L₁ * blockReversalGL s * L₂ * blockReversalGL s`
  (`exists_five_factor_blta`) for invertible block lower-triangular matrices over `𝔽₂`.
* **Lemma 1** (`blta_eq_sup_blockPerm_lta`): `BLTA s = blockPermSubgroup s ⊔ LTA n`
  (`\label{eq:lemma_join}`).
* **Theorem 2** (`blta_le_permutationAut_of_blockVarPermSubgroup_le`,
  `blta_stabPartition_le_permutationAut`): containment `BLTA s ≤ Aut(C)` for any block partition
  `s` whose block-preserving permutations stabilize `I`, and in particular for the stabilizer
  partition `stabPartition I` (`\label{eq:blta_is_aut}`), together with the Reed–Muller
  specialization `ga_le_permutationAut_reedMuller`.

## Main declarations

* `Papers.«arxiv-2101.09679».blockReversalVarPerm`,
  `Papers.«arxiv-2101.09679».val_blockReversalVarPerm`,
  `Papers.«arxiv-2101.09679».blockIndex_blockReversalVarPerm`,
  `Papers.«arxiv-2101.09679».blockReversalVarPerm_mem_blockVarPermSubgroup`.
* `Papers.«arxiv-2101.09679».blockReversalGL`,
  `Papers.«arxiv-2101.09679».blockReversalGL_apply`,
  `Papers.«arxiv-2101.09679».blockReversalGL_mul_self`,
  `Papers.«arxiv-2101.09679».isLowerTriangular_blockReversalGL_conj`.
* `Papers.«arxiv-2101.09679».exists_lup_of_isBlockLowerTriangular`,
  `Papers.«arxiv-2101.09679».exists_five_factor_blta`.
* `Papers.«arxiv-2101.09679».blta_eq_sup_blockPerm_lta`,
  `Papers.«arxiv-2101.09679».blta_le_permutationAut_of_blockVarPermSubgroup_le`,
  `Papers.«arxiv-2101.09679».blta_stabPartition_le_permutationAut`,
  `Papers.«arxiv-2101.09679».ga_le_permutationAut_reedMuller`,
  `Papers.«arxiv-2101.09679».mem_permutationAut_of_mem_blta`,
  `Papers.«arxiv-2101.09679».blta_nonvacuity_exampleCode`.

## Source correspondence

* `PolarAutomorphisms.tex` (`\label{eq:lemma_join}`,
  `\label{eq:pbr}`, `\label{eq:blta_is_aut}`).

## Formalization notes

None.
-/

@[expose] public section

open Finset Matrix OrderDual Submodule

namespace Papers.arxiv_2101_09679

/-! ### 1. Block-reversal permutation `P_BR(s)` -/

section BlockReversal

theorem blockReversal_lt {n : ℕ} (s : BlockPartition n) (i : Fin n) :
    2 * s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) - 1 - i.val < n := by
  have hb := s.blockIndex_bounds i
  have hle := s.blockStart_add_size_le (s.blockIndex i)
  omega

private lemma blockIndex_blockReversalAux {n : ℕ} (s : BlockPartition n) (i : Fin n) :
    s.blockIndex ⟨2 * s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) - 1 - i.val,
      blockReversal_lt s i⟩ = s.blockIndex i := by
  rw [BlockPartition.blockIndex_eq_iff]
  have hb := s.blockIndex_bounds i
  dsimp only
  omega

theorem blockReversalAux_involutive {n : ℕ} (s : BlockPartition n) :
    Function.Involutive (fun i : Fin n ↦
      (⟨2 * s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) - 1 - i.val,
        blockReversal_lt s i⟩ : Fin n)) := by
  intro i
  ext
  have hb := s.blockIndex_bounds i
  have hidx := blockIndex_blockReversalAux s i
  dsimp only at hidx ⊢
  rw [hidx]
  omega

/-- Variable permutation `π_BR(s)` reversing the order of indices within each sub-interval
`[γ_k, γ_k + s_k)` of `s` (`\label{eq:pbr}`). -/
def blockReversalVarPerm {n : ℕ} (s : BlockPartition n) : Equiv.Perm (Fin n) where
  toFun i :=
    ⟨2 * s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) - 1 - i.val,
      blockReversal_lt s i⟩
  invFun i :=
    ⟨2 * s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) - 1 - i.val,
      blockReversal_lt s i⟩
  left_inv := blockReversalAux_involutive s
  right_inv := blockReversalAux_involutive s

/-- Value formula `(π_BR(s)(i)) = 2 * γ_{k(i)} + s_{k(i)} - 1 - i` (`\label{eq:pbr}`). -/
@[simp]
theorem val_blockReversalVarPerm {n : ℕ} (s : BlockPartition n) (i : Fin n) :
    (blockReversalVarPerm s i).val =
      2 * s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) - 1 - i.val :=
  rfl

/-- `blockReversalVarPerm s` preserves the block index of every coordinate. -/
@[simp]
theorem blockIndex_blockReversalVarPerm {n : ℕ} (s : BlockPartition n) (i : Fin n) :
    s.blockIndex (blockReversalVarPerm s i) = s.blockIndex i :=
  blockIndex_blockReversalAux s i

/-- `blockReversalVarPerm s` is an involution. -/
theorem blockReversalVarPerm_involutive {n : ℕ} (s : BlockPartition n) :
    Function.Involutive (blockReversalVarPerm s) :=
  blockReversalAux_involutive s

/-- The inverse of `blockReversalVarPerm s` is itself. -/
@[simp]
theorem blockReversalVarPerm_symm {n : ℕ} (s : BlockPartition n) :
    (blockReversalVarPerm s).symm = blockReversalVarPerm s :=
  rfl

/-- `blockReversalVarPerm s` lies in the block-preserving variable permutation subgroup. -/
theorem blockReversalVarPerm_mem_blockVarPermSubgroup {n : ℕ} (s : BlockPartition n) :
    blockReversalVarPerm s ∈ blockVarPermSubgroup s :=
  blockIndex_blockReversalVarPerm s

/-- The block-reversal permutation matrix `P_BR(s) ∈ GL_n(ZMod 2)` (`\label{eq:pbr}`). -/
def blockReversalGL {n : ℕ} (s : BlockPartition n) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 2) :=
  permGL (blockReversalVarPerm s)

/-- Definitional formula for `blockReversalGL`. -/
theorem blockReversalGL_def {n : ℕ} (s : BlockPartition n) :
    blockReversalGL s = permGL (blockReversalVarPerm s) :=
  rfl

/-- Entrywise characterization of `P_BR(s)` matching Eq. (`\label{eq:pbr}`). -/
@[simp]
theorem blockReversalGL_apply {n : ℕ} (s : BlockPartition n) (i j : Fin n) :
    (blockReversalGL s).val i j =
      if j.val = 2 * s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) - 1 - i.val
      then 1 else 0 := by
  rw [blockReversalGL_def, permGL_val_apply]
  have hiff : blockReversalVarPerm s j = i ↔
      j.val = 2 * s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) - 1 - i.val := by
    constructor
    · rintro rfl
      rw [← val_blockReversalVarPerm s (blockReversalVarPerm s j),
        blockReversalVarPerm_involutive s j]
    · intro hval
      have hj : j = blockReversalVarPerm s i := Fin.ext (by
        rw [val_blockReversalVarPerm]
        exact hval)
      rw [hj, blockReversalVarPerm_involutive s i]
  by_cases h : blockReversalVarPerm s j = i
  · simp [h, hiff.mp h]
  · have h' : j.val ≠
        2 * s.blockStart (s.blockIndex i) + s.sizes (s.blockIndex i) - 1 - i.val :=
      fun heq ↦ h (hiff.mpr heq)
    simp [h, h']

private lemma permGL_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    permGL (π₁ * π₂) = permGL π₁ * permGL π₂ := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, Matrix.mul_apply, permGL_val_apply, Finset.sum_eq_single (π₂ j)]
  · simp [Equiv.Perm.mul_apply]
    rfl
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

private lemma permGL_one {n : ℕ} :
    permGL (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Units.ext
  ext i j
  simp [permGL_val_apply, Matrix.one_apply, eq_comm]

private lemma permGL_inv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permGL π⁻¹ = (permGL π)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← permGL_mul, mul_inv_cancel, permGL_one]

/-- `P_BR(s) * P_BR(s) = I`, i.e., `P_BR(s) = P_BR(s)⁻¹`. -/
theorem blockReversalGL_mul_self {n : ℕ} (s : BlockPartition n) :
    blockReversalGL s * blockReversalGL s = 1 := by
  rw [blockReversalGL_def, ← permGL_mul]
  have hsq : blockReversalVarPerm s * blockReversalVarPerm s = 1 := by
    ext i
    exact congrArg Fin.val (blockReversalVarPerm_involutive s i)
  rw [hsq, permGL_one]

/-- `P_BR(s)⁻¹ = P_BR(s)`. -/
@[simp]
theorem blockReversalGL_inv {n : ℕ} (s : BlockPartition n) :
    (blockReversalGL s)⁻¹ = blockReversalGL s :=
  (eq_inv_of_mul_eq_one_right (blockReversalGL_mul_self s)).symm

/-- Conjugating any matrix `U` by `P_BR(s)` reverses row and column indices within each block. -/
theorem blockReversalGL_conj_apply {n : ℕ} (s : BlockPartition n)
    (U : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    ((blockReversalGL s).val * U * (blockReversalGL s).val) i j =
      U (blockReversalVarPerm s i) (blockReversalVarPerm s j) := by
  let π := blockReversalVarPerm s
  have hleft : ∀ b : Fin n, ((blockReversalGL s).val * U) i b = U (π i) b := by
    intro b
    rw [Matrix.mul_apply, Finset.sum_eq_single (π i)]
    · have hpi : π (π i) = i := blockReversalVarPerm_involutive s i
      simp [blockReversalGL_def, permGL_val_apply, π, hpi]
    · intro a _ ha
      have hne : π a ≠ i := fun h ↦ ha (by
        calc
          a = π (π a) := (blockReversalVarPerm_involutive s a).symm
          _ = π i := by rw [h])
      simp [blockReversalGL_def, permGL_val_apply, π, hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  rw [Matrix.mul_apply, Finset.sum_eq_single (π j)]
  · rw [hleft (π j)]
    simp [blockReversalGL_def, permGL_val_apply, π]
  · intro b _ hb
    simp [blockReversalGL_def, permGL_val_apply, π, Ne.symm hb]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Conjugating a block lower-triangular matrix `U` whose diagonal blocks are upper-triangular by
`P_BR(s)` produces a conventional lower-triangular matrix `L₂ = P_BR(s) * U * P_BR(s)`. -/
theorem isLowerTriangular_blockReversalGL_conj {n : ℕ} (s : BlockPartition n)
    {U : Matrix (Fin n) (Fin n) (ZMod 2)} (hU : IsBlockLowerTriangular s U)
    (hdiag : ∀ i j : Fin n, s.blockIndex i = s.blockIndex j → j < i → U i j = 0) :
    ((blockReversalGL s).val * U * (blockReversalGL s).val).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := toDual_lt_toDual.mp hij
  rw [blockReversalGL_conj_apply]
  have hmono : s.blockIndex i ≤ s.blockIndex j := s.blockIndex_mono (le_of_lt hij')
  rcases lt_or_eq_of_le hmono with hlt | heq
  · have hbt := (isBlockLowerTriangular_iff_blockTriangular s U).mp hU
    apply hbt
    change OrderDual.toDual (s.blockIndex (blockReversalVarPerm s j)) <
      OrderDual.toDual (s.blockIndex (blockReversalVarPerm s i))
    rw [toDual_lt_toDual]
    simpa only [blockIndex_blockReversalVarPerm] using hlt
  · have hblk : s.blockIndex (blockReversalVarPerm s i) =
        s.blockIndex (blockReversalVarPerm s j) := by
      simpa only [blockIndex_blockReversalVarPerm] using heq
    have hrev : blockReversalVarPerm s j < blockReversalVarPerm s i := by
      rw [Fin.lt_def, val_blockReversalVarPerm, val_blockReversalVarPerm, ← heq]
      have hb := s.blockIndex_bounds j
      rw [← heq] at hb
      have hij_val : i.val < j.val := hij'
      omega
    exact hdiag _ _ hblk hrev

end BlockReversal

/-! ### 2. Block-preserving LUP factorization over `𝔽₂` -/

section BlockLUP

private def transvBelow (n c : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :=
  Subgroup.closure
    {T : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) |
      ∃ (i j : Fin n) (hji : j < i), j.val < c ∧ T = lowerTransvectionGL i j hji}

private lemma transvBelow_mono {n c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    transvBelow n c₁ ≤ transvBelow n c₂ := by
  apply Subgroup.closure_mono
  rintro _ ⟨i, j, hji, hjc, rfl⟩
  exact ⟨i, j, hji, Nat.lt_of_lt_of_le hjc hc, rfl⟩

private lemma transvBelow_isLowerTriangular {n c : ℕ}
    {L : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)} (hL : L ∈ transvBelow n c) :
    L.val.IsLowerTriangular := by
  refine Subgroup.closure_induction
    (p := fun T _ ↦ T.val.IsLowerTriangular) ?_ ?_ ?_ ?_ hL
  · rintro _ ⟨i, j, hji, _, rfl⟩
    rw [lowerTransvectionGL_val, Matrix.IsLowerTriangular]
    exact Matrix.blockTriangular_transvection' (toDual_le_toDual.mpr (le_of_lt hji)) 1
  · exact Matrix.blockTriangular_one
  · intro A B _ _ hA hB
    exact hA.mul hB
  · intro A _ hA
    let _ : Invertible A.val := ⟨(A⁻¹).val, A.inv_mul, A.mul_inv⟩
    have hinv : (A⁻¹).val = A.val⁻¹ := invOf_eq_nonsing_inv A.val
    rw [hinv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hA

private lemma permGL_conj_lowerTransvectionGL {n : ℕ} (π : Equiv.Perm (Fin n))
    {i j : Fin n} (hji : j < i) (hπji : π j < π i) :
    permGL π * lowerTransvectionGL i j hji * (permGL π)⁻¹ =
      lowerTransvectionGL (π i) (π j) hπji := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  ext r c
  rw [Units.val_mul, Units.val_mul, lowerTransvectionGL_val, lowerTransvectionGL_val]
  have hleft : ((permGL π).val * Matrix.transvection i j (1 : ZMod 2)) r c =
      Matrix.transvection i j (1 : ZMod 2) (π.symm r) c := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm r)]
    · simp [permGL_val_apply]
    · intro a _ ha
      have hne : π a ≠ r := fun h ↦ ha (by
        calc
          a = π.symm (π a) := (Equiv.symm_apply_apply π a).symm
          _ = π.symm r := by rw [h])
      simp [permGL_val_apply, hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hright : (Matrix.transvection (π i) (π j) (1 : ZMod 2) * (permGL π).val) r c =
      Matrix.transvection (π i) (π j) (1 : ZMod 2) r (π c) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π c)]
    · simp [permGL_val_apply]
    · intro b _ hb
      simp [permGL_val_apply, Ne.symm hb]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  rw [hleft, hright, Matrix.transvection, Matrix.transvection]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    π.injective.eq_iff, Equiv.symm_apply_eq, Equiv.eq_symm_apply]

private lemma permGL_swap_conj_mem_transvBelow {n : ℕ} {c r : Fin n} (hcr : c ≤ r)
    {L : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)} (hL : L ∈ transvBelow n c.val) :
    permGL (Equiv.swap c r) * L * (permGL (Equiv.swap c r))⁻¹ ∈ transvBelow n c.val := by
  let π := Equiv.swap c r
  refine Subgroup.closure_induction
    (p := fun T _ ↦ permGL π * T * (permGL π)⁻¹ ∈ transvBelow n c.val) ?_ ?_ ?_ ?_ hL
  · rintro _ ⟨i, j, hji, hjc, rfl⟩
    have hj_ne_c : j ≠ c := fun h ↦ by subst h; exact Nat.lt_irrefl _ hjc
    have hj_ne_r : j ≠ r := fun h ↦ by
      have hjr_val : j.val = r.val := congrArg Fin.val h
      have hcr_val : c.val ≤ r.val := hcr
      omega
    have hπj : π j = j := Equiv.swap_apply_of_ne_of_ne hj_ne_c hj_ne_r
    have hπji : π j < π i := by
      rw [hπj]
      by_cases hic : i = c
      · rw [hic] at hji
        rw [hic, Equiv.swap_apply_left]
        exact lt_of_lt_of_le hji hcr
      · by_cases hir : i = r
        · rw [hir, Equiv.swap_apply_right]
          exact Fin.lt_def.mpr hjc
        · rw [Equiv.swap_apply_of_ne_of_ne hic hir]
          exact hji
    rw [permGL_conj_lowerTransvectionGL π hji hπji]
    refine Subgroup.subset_closure ⟨π i, π j, hπji, ?_, rfl⟩
    rw [hπj]
    exact hjc
  · simp
  · intro A B _ _ hA hB
    have heq : permGL π * (A * B) * (permGL π)⁻¹ =
        (permGL π * A * (permGL π)⁻¹) * (permGL π * B * (permGL π)⁻¹) := by
      group
    rw [heq]
    exact Subgroup.mul_mem _ hA hB
  · intro A _ hA
    have heq : permGL π * A⁻¹ * (permGL π)⁻¹ = (permGL π * A * (permGL π)⁻¹)⁻¹ := by
      group
    rw [heq]
    exact Subgroup.inv_mem _ hA

private def ColEliminatedBelow {n : ℕ} (s : BlockPartition n) (d : ℕ)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ j : Fin n, j.val < d → ∀ i : Fin n, s.blockIndex i = s.blockIndex j → j < i → M i j = 0

private lemma zmod2_eq_zero_of_ne_one {x : ZMod 2} (hx : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl hx

private lemma exists_nonzero_subdiag_col_of_unit_det {m : ℕ}
    {D : Matrix (Fin m) (Fin m) (ZMod 2)} (hD : IsUnit D.det)
    {c' : ℕ} (hc' : c' < m)
    (hprev : ∀ a b : Fin m, b.val < c' → c' ≤ a.val → D a b = 0) :
    ∃ a : Fin m, c' ≤ a.val ∧ D a ⟨c', hc'⟩ = 1 := by
  by_contra hnone
  have hzero : ∀ a b : Fin m, b.val ≤ c' → c' ≤ a.val → D a b = 0 := by
    intro a b hb ha
    rcases lt_or_eq_of_le hb with hlt | heq
    · exact hprev a b hlt ha
    · have hbeq : b = ⟨c', hc'⟩ := Fin.ext heq
      subst hbeq
      exact zmod2_eq_zero_of_ne_one fun h1 ↦ hnone ⟨a, ha, h1⟩
  let f : (Fin (c' + 1) → ZMod 2) → (Fin c' → ZMod 2) :=
    fun w a ↦ ∑ b : Fin (c' + 1), w b * D ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  have hcard : Fintype.card (Fin c' → ZMod 2) < Fintype.card (Fin (c' + 1) → ZMod 2) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self c')
  obtain ⟨w₁, w₂, hwne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let w : Fin (c' + 1) → ZMod 2 := w₁ - w₂
  have hw_ne_zero : w ≠ 0 := sub_ne_zero.mpr hwne
  have hw_ker : ∀ a : Fin c',
      ∑ b : Fin (c' + 1), D ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ * w b = 0 := by
    intro a
    have hrow := congrFun hfeq a
    dsimp [f] at hrow
    have hsub : (∑ b : Fin (c' + 1), w₁ b * D ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) -
        (∑ b : Fin (c' + 1), w₂ b * D ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) = 0 :=
      sub_eq_zero.mpr hrow
    rw [← Finset.sum_sub_distrib] at hsub
    rw [← hsub]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [w, Pi.sub_apply]
    ring
  let v : Fin m → ZMod 2 := fun j ↦ if hj : j.val < c' + 1 then w ⟨j.val, hj⟩ else 0
  have hv_ne_zero : v ≠ 0 := by
    intro hv0
    apply hw_ne_zero
    ext b
    have hb := congrFun hv0 ⟨b.val, by omega⟩
    dsimp [v] at hb
    rw [ite_eq_left b.isLt] at hb
    exact hb
  have hDv : D.mulVec v = 0 := by
    ext a
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases ha : a.val < c'
    · rw [← hw_ker ⟨a.val, ha⟩]
      have hsum : (∑ j : Fin m, D a j * v j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < c' + 1),
            D a j * v j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.val < c' + 1)]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬j.val < c' + 1),
            D a j * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hnot : ¬j.val < c' + 1 := (Finset.mem_filter.mp hj).2
          dsimp [v]
          split_ifs
          exact mul_zero _
        rw [h2, add_zero]
      rw [hsum]
      refine Finset.sum_bij
        (fun (j : Fin m) (hj : j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < c' + 1)) ↦
          (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (c' + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by
          have := congrArg Fin.val h
          exact this))
        (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩,
          Fin.ext rfl⟩)
        (fun j hj ↦ by
          have hlt : j.val < c' + 1 := (Finset.mem_filter.mp hj).2
          dsimp [v]
          split_ifs
          rfl)
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.val < c' + 1
      · rw [hzero a j (by omega) (by omega), zero_mul]
      · dsimp [v]
        split_ifs
        exact mul_zero _
  have hv0 : v = 0 := by
    calc
      v = (1 : Matrix (Fin m) (Fin m) (ZMod 2)).mulVec v := (Matrix.one_mulVec v).symm
      _ = (D⁻¹ * D).mulVec v := by rw [Matrix.nonsing_inv_mul D hD]
      _ = D⁻¹.mulVec (D.mulVec v) := (Matrix.mulVec_mulVec v D⁻¹ D).symm
      _ = 0 := by rw [hDv, Matrix.mulVec_zero]
  exact hv_ne_zero hv0

private lemma exists_pivot_in_block {n : ℕ} (s : BlockPartition n)
    {M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)}
    (hM : IsBlockLowerTriangular s M.val) (c : Fin n)
    (helim : ColEliminatedBelow s c.val M.val) :
    ∃ r : Fin n, s.blockIndex r = s.blockIndex c ∧ c ≤ r ∧ M.val r c = 1 := by
  let k := s.blockIndex c
  have hdetM : IsUnit M.val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact M.det.isUnit
  have hdetD : IsUnit (diagBlock s M.val k).det :=
    (isUnit_det_iff_diagBlocks hM).mp hdetM k
  have hb := s.blockIndex_bounds c
  let c' := c.val - s.blockStart k
  have hc' : c' < s.sizes k := by dsimp [c', k]; omega
  obtain ⟨a, ha_ge, ha_one⟩ :=
      exists_nonzero_subdiag_col_of_unit_det hdetD hc' fun a b hbc hac ↦ by
    rw [diagBlock_apply]
    let ia : Fin n := ⟨s.blockStart k + a.val,
      Nat.lt_of_lt_of_le (by have := a.isLt; omega) (s.blockStart_add_size_le k)⟩
    let jb : Fin n := ⟨s.blockStart k + b.val,
      Nat.lt_of_lt_of_le (by have := b.isLt; omega) (s.blockStart_add_size_le k)⟩
    have hia : s.blockIndex ia = k := (s.blockIndex_eq_iff ia k).mpr
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left a.isLt _⟩
    have hjb : s.blockIndex jb = k := (s.blockIndex_eq_iff jb k).mpr
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left b.isLt _⟩
    have hjbc : jb.val < c.val := by
      have h1 : jb.val = s.blockStart k + b.val := rfl
      have h2 : s.blockStart k ≤ c.val := hb.1
      have hbc' : b.val < c' := hbc
      dsimp [c', k] at hbc' ⊢
      omega
    have hjba : jb < ia := by
      rw [Fin.lt_def]
      change s.blockStart k + b.val < s.blockStart k + a.val
      have hbc' : b.val < c' := hbc
      have hac' : c' ≤ a.val := hac
      omega
    exact helim jb hjbc ia (hia.trans hjb.symm) hjba
  let r : Fin n := ⟨s.blockStart k + a.val,
    Nat.lt_of_lt_of_le (by have := a.isLt; omega) (s.blockStart_add_size_le k)⟩
  have hrk : s.blockIndex r = k := (s.blockIndex_eq_iff r k).mpr
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left a.isLt _⟩
  have hcr : c ≤ r := by
    rw [Fin.le_def]
    dsimp [r, c', k] at ha_ge ⊢
    omega
  have hc_eq : (⟨s.blockStart k + c',
      Nat.lt_of_lt_of_le (by omega) (s.blockStart_add_size_le k)⟩ : Fin n) = c := by
    ext
    dsimp [c', k]
    omega
  refine ⟨r, hrk, hcr, ?_⟩
  rw [diagBlock_apply, hc_eq] at ha_one
  exact ha_one

private lemma swap_mem_blockVarPermSubgroup {n : ℕ} (s : BlockPartition n) {c r : Fin n}
    (hcr : s.blockIndex r = s.blockIndex c) :
    Equiv.swap c r ∈ blockVarPermSubgroup s := by
  intro i
  by_cases hic : i = c
  · subst hic
    simpa [Equiv.swap_apply_left] using hcr
  · by_cases hir : i = r
    · subst hir
      simpa [Equiv.swap_apply_right] using hcr.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hic hir]

private lemma permGL_swap_mul_apply {n : ℕ} (c r : Fin n)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    ((permGL (Equiv.swap c r)).val * M) i j = M (Equiv.swap c r i) j := by
  let π := Equiv.swap c r
  rw [Matrix.mul_apply, Finset.sum_eq_single (π i)]
  · have hpi : π (π i) = i := Equiv.swap_apply_self c r i
    simp [permGL_val_apply, π, hpi]
  · intro a _ ha
    have hne : π a ≠ i := fun h ↦ ha (by
      calc
        a = π (π a) := (Equiv.swap_apply_self c r a).symm
        _ = π i := by rw [h])
    simp [permGL_val_apply, π, hne]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

private lemma lowerTransvection_mul_col_step {n : ℕ} (s : BlockPartition n)
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hM : IsBlockLowerTriangular s M)
    {c i : Fin n} (hci : c < i) (hblk : s.blockIndex i = s.blockIndex c)
    (hMc : M c c = 1) (hMi : M i c = 1)
    (helim : ColEliminatedBelow s c.val M) :
    IsBlockLowerTriangular s (Matrix.transvection i c (1 : ZMod 2) * M) ∧
      (Matrix.transvection i c (1 : ZMod 2) * M) c c = 1 ∧
      ColEliminatedBelow s c.val (Matrix.transvection i c (1 : ZMod 2) * M) ∧
      (Matrix.transvection i c (1 : ZMod 2) * M) i c = 0 ∧
      ∀ i' : Fin n, i' ≠ i →
        (Matrix.transvection i c (1 : ZMod 2) * M) i' c = M i' c := by
  have hentry : ∀ r col : Fin n,
      (Matrix.transvection i c (1 : ZMod 2) * M) r col =
        if r = i then M i col + M c col else M r col := by
    intro r col
    rw [Matrix.transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    by_cases hri : r = i
    · subst hri
      rw [Finset.sum_eq_single c]
      · simp
      · intro s' _ hsc
        simp [Ne.symm hsc]
      · intro hnot
        exact (hnot (Finset.mem_univ c)).elim
    · rw [Finset.sum_eq_zero]
      · simp [hri]
      · intro s' _
        simp [Ne.symm hri]
  have hT_blt : IsBlockLowerTriangular s (Matrix.transvection i c (1 : ZMod 2)) := by
    rw [isBlockLowerTriangular_iff_blockTriangular]
    intro a b hab
    have hab' : s.blockIndex a < s.blockIndex b := toDual_lt_toDual.mp hab
    have halt : a < b := by
      have ha_mono : s.blockIndex a < s.blockIndex b := hab'
      by_contra hba
      have hba' : b ≤ a := le_of_not_gt hba
      have hle := s.blockIndex_mono hba'
      exact Nat.not_lt_of_ge hle ha_mono
    exact Matrix.blockTriangular_transvection' (toDual_le_toDual.mpr (le_of_lt hci)) 1
      (toDual_lt_toDual.mpr halt)
  refine ⟨hT_blt.mul hM, ?_, ?_, ?_, fun i' hi' ↦ ?_⟩
  · rw [hentry c c]
    have hci_ne : c ≠ i := ne_of_lt hci
    simp [hci_ne, hMc]
  · intro j hjc r hrblk hjr
    rw [hentry r j]
    split_ifs with hri
    · subst hri
      have hMij : M r j = 0 := helim j hjc r hrblk hjr
      have hjc' : j < c := Fin.lt_def.mpr hjc
      have hMcj : M c j = 0 := helim j hjc c (hblk.symm.trans hrblk) hjc'
      rw [hMij, hMcj, add_zero]
    · exact helim j hjc r hrblk hjr
  · rw [hentry i c]
    simp [hMi, hMc]
    rfl
  · rw [hentry i' c]
    simp [hi']

private lemma exists_elim_col_below {n : ℕ} (s : BlockPartition n)
    {M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)}
    (hM : IsBlockLowerTriangular s M.val) (c : Fin n)
    (hMc : M.val c c = 1) (helim : ColEliminatedBelow s c.val M.val) :
    ∃ E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
      E ∈ transvBelow n (c.val + 1) ∧
      IsBlockLowerTriangular s (E * M).val ∧
      ColEliminatedBelow s (c.val + 1) (E * M).val := by
  suffices h : ∀ (S : Finset (Fin n)),
      (∀ i ∈ S, s.blockIndex i = s.blockIndex c ∧ c < i) →
      ∀ (N : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)),
        IsBlockLowerTriangular s N.val → N.val c c = 1 →
        ColEliminatedBelow s c.val N.val →
        (∀ i : Fin n, s.blockIndex i = s.blockIndex c → c < i → N.val i c = 1 → i ∈ S) →
        ∃ E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
          E ∈ transvBelow n (c.val + 1) ∧
          IsBlockLowerTriangular s (E * N).val ∧
          ColEliminatedBelow s (c.val + 1) (E * N).val by
    refine h
      (Finset.univ.filter fun i : Fin n ↦
        s.blockIndex i = s.blockIndex c ∧ c < i ∧ M.val i c = 1)
      (fun i hi ↦ ⟨(Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2.1⟩)
      M hM hMc helim
      (fun i hblk hci hMic ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hblk, hci, hMic⟩)
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _ N hN hNc helimN hzero
    refine ⟨1, Subgroup.one_mem _, by simpa using hN, ?_⟩
    simp only [one_mul]
    intro j hj i hblk hji
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact helimN j hlt i hblk hji
    · have hjc : j = c := Fin.ext heq
      subst hjc
      exact zmod2_eq_zero_of_ne_one fun h1 ↦ by simpa using hzero i hblk hji h1
  | insert i S' hiS' ih =>
    intro hS N hN hNc helimN hsub
    obtain ⟨hblk, hci⟩ := hS i (Finset.mem_insert_self i S')
    by_cases hNic : N.val i c = 1
    · obtain ⟨hN', hN'c, helimN', hN'ic, hN'other⟩ :=
        lowerTransvection_mul_col_step s hN hci hblk hNc hNic helimN
      let T := lowerTransvectionGL i c hci
      have hT_mem : T ∈ transvBelow n (c.val + 1) :=
        Subgroup.subset_closure ⟨i, c, hci, Nat.lt_succ_self c.val, rfl⟩
      have hTN_blt : IsBlockLowerTriangular s (T * N).val := by
        simpa [T, Units.val_mul, lowerTransvectionGL_val] using hN'
      have hTN_c : (T * N).val c c = 1 := by
        simpa [T, Units.val_mul, lowerTransvectionGL_val] using hN'c
      have hTN_elim : ColEliminatedBelow s c.val (T * N).val := by
        simpa [T, Units.val_mul, lowerTransvectionGL_val] using helimN'
      obtain ⟨E', hE'mem, hE'N, hE'elim⟩ := ih
        (fun s' hs' ↦ hS s' (Finset.mem_insert_of_mem hs'))
        (T * N) hTN_blt hTN_c hTN_elim
        (fun s' hs'blk hcs' hNs' ↦ by
          have hs'ne : s' ≠ i := fun h ↦ by
            subst h
            have hval : (Matrix.transvection s' c (1 : ZMod 2) * N.val) s' c = 1 := by
              simpa [T, Units.val_mul, lowerTransvectionGL_val] using hNs'
            rw [hN'ic] at hval
            exact zero_ne_one hval
          have hval : (Matrix.transvection i c (1 : ZMod 2) * N.val) s' c = 1 := by
            simpa [T, Units.val_mul, lowerTransvectionGL_val] using hNs'
          rw [hN'other s' hs'ne] at hval
          rcases Finset.mem_insert.mp (hsub s' hs'blk hcs' hval) with rfl | hs'mem
          · exact (hs'ne rfl).elim
          · exact hs'mem)
      refine ⟨E' * T, Subgroup.mul_mem _ hE'mem hT_mem, ?_, ?_⟩
      · simpa [mul_assoc] using hE'N
      · simpa [mul_assoc] using hE'elim
    · exact ih (fun s' hs' ↦ hS s' (Finset.mem_insert_of_mem hs')) N hN hNc helimN
        fun s' hs'blk hcs' hNs' ↦ by
          have hs'ne : s' ≠ i := fun h ↦ by subst h; exact hNic hNs'
          rcases Finset.mem_insert.mp (hsub s' hs'blk hcs' hNs') with rfl | hs'mem
          · exact (hs'ne rfl).elim
          · exact hs'mem

/-- Block-preserving LUP decomposition over `𝔽₂`: every invertible block lower-triangular matrix `A`
admits a factorization `permGL P * A = L * U` where `P` preserves every block of `s`, `L` is
lower-triangular, `U` is block lower-triangular, and every diagonal block of `U` is
upper-triangular. -/
theorem exists_lup_of_isBlockLowerTriangular {n : ℕ} (s : BlockPartition n)
    {A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)}
    (hA : IsBlockLowerTriangular s A.val) :
    ∃ (P : Equiv.Perm (Fin n)) (L U : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)),
      P ∈ blockVarPermSubgroup s ∧
      L.val.IsLowerTriangular ∧
      IsBlockLowerTriangular s U.val ∧
      (∀ i j : Fin n, s.blockIndex i = s.blockIndex j → j < i → U.val i j = 0) ∧
      permGL P * A = L * U := by
  suffices h : ∀ d ≤ n,
      ∃ (P : Equiv.Perm (Fin n)) (L M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)),
        P ∈ blockVarPermSubgroup s ∧
        L ∈ transvBelow n d ∧
        IsBlockLowerTriangular s M.val ∧
        ColEliminatedBelow s d M.val ∧
        permGL P * A = L * M by
    obtain ⟨P, L, U, hP, hL, hU, helim, hPA⟩ := h n le_rfl
    refine ⟨P, L, U, hP, transvBelow_isLowerTriangular hL, hU, ?_, hPA⟩
    intro i j hblk hji
    exact helim j j.isLt i hblk hji
  intro d hd
  induction d with
  | zero =>
    refine ⟨1, 1, A, Subgroup.one_mem _, Subgroup.one_mem _, hA, ?_, ?_⟩
    · intro j hj
      omega
    · rw [permGL_one]
  | succ d ih =>
    obtain ⟨P, L, M, hP, hL, hM, helim, hPA⟩ := ih (by omega)
    let c : Fin n := ⟨d, hd⟩
    obtain ⟨r, hrblk, hcr, hMrc⟩ := exists_pivot_in_block s hM c helim
    let π := Equiv.swap c r
    have hπ : π ∈ blockVarPermSubgroup s := swap_mem_blockVarPermSubgroup s hrblk
    let M₁ := permGL π * M
    have hπ_blt : IsBlockLowerTriangular s (permGL π).val := by
      rw [isBlockLowerTriangular_iff_blockTriangular]
      intro i j hij
      rw [permGL_val_apply]
      split_ifs with hp
      · subst hp
        have hne : s.blockIndex (π j) ≠ s.blockIndex j := ne_of_lt (toDual_lt_toDual.mp hij)
        exact (hne (hπ j)).elim
      · rfl
    have hM₁_blt : IsBlockLowerTriangular s M₁.val := hπ_blt.mul hM
    have hM₁_cc : M₁.val c c = 1 := by
      change ((permGL π).val * M.val) c c = 1
      rw [permGL_swap_mul_apply]
      have hπc : π c = r := Equiv.swap_apply_left c r
      rw [hπc]
      exact hMrc
    have hM₁_elim : ColEliminatedBelow s c.val M₁.val := by
      intro j hjc i hblk hji
      change ((permGL π).val * M.val) i j = 0
      rw [permGL_swap_mul_apply]
      have hπi_blk : s.blockIndex (π i) = s.blockIndex j := (hπ i).trans hblk
      have hjπi : j < π i := by
        by_cases hic : i = c
        · rw [hic, Equiv.swap_apply_left]
          exact lt_of_lt_of_le (Fin.lt_def.mpr hjc) hcr
        · by_cases hir : i = r
          · rw [hir, Equiv.swap_apply_right]
            exact Fin.lt_def.mpr hjc
          · rw [Equiv.swap_apply_of_ne_of_ne hic hir]
            exact hji
      exact helim j hjc (π i) hπi_blk hjπi
    obtain ⟨E, hEmem, hEM₁_blt, hEM₁_elim⟩ := exists_elim_col_below s hM₁_blt c hM₁_cc hM₁_elim
    let L' := permGL π * L * (permGL π)⁻¹
    have hL' : L' ∈ transvBelow n c.val := permGL_swap_conj_mem_transvBelow hcr hL
    have hL'E : L' * E⁻¹ ∈ transvBelow n (d + 1) :=
      Subgroup.mul_mem _ (transvBelow_mono (Nat.le_succ d) hL') (Subgroup.inv_mem _ hEmem)
    refine ⟨π * P, L' * E⁻¹, E * M₁, Subgroup.mul_mem _ hπ hP, hL'E, hEM₁_blt, hEM₁_elim, ?_⟩
    calc
      permGL (π * P) * A = permGL π * (permGL P * A) := by rw [permGL_mul, mul_assoc]
      _ = permGL π * (L * M) := by rw [hPA]
      _ = (permGL π * L * (permGL π)⁻¹) * (permGL π * M) := by group
      _ = L' * M₁ := rfl
      _ = (L' * E⁻¹) * (E * M₁) := by group

end BlockLUP

/-! ### 3. Five-factor decomposition, Lemma 1, and Theorem 2 -/

section JoinAndTheorem2

/-- Five-factor decomposition `A = P₁ * L₁ * P_BR(s) * L₂ * P_BR(s)` of any invertible block
lower-triangular matrix over `𝔽₂`, with `P₁` block-preserving and `L₁, L₂` lower-triangular. -/
theorem exists_five_factor_blta {n : ℕ} (s : BlockPartition n)
    {A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)}
    (hA : IsBlockLowerTriangular s A.val) :
    ∃ (P₁ : Equiv.Perm (Fin n)) (L₁ L₂ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)),
      P₁ ∈ blockVarPermSubgroup s ∧
      L₁.val.IsLowerTriangular ∧
      L₂.val.IsLowerTriangular ∧
      A = permGL P₁ * L₁ * blockReversalGL s * L₂ * blockReversalGL s := by
  obtain ⟨P, L, U, hP, hL, hU, hUdiag, hPA⟩ := exists_lup_of_isBlockLowerTriangular s hA
  let L₂ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) :=
    blockReversalGL s * U * blockReversalGL s
  have hL₂ : L₂.val.IsLowerTriangular := by
    change ((blockReversalGL s).val * U.val * (blockReversalGL s).val).IsLowerTriangular
    exact isLowerTriangular_blockReversalGL_conj s hU hUdiag
  have hU_eq : U = blockReversalGL s * L₂ * blockReversalGL s := by
    dsimp [L₂]
    calc
      U = 1 * U * 1 := by rw [one_mul, mul_one]
      _ = (blockReversalGL s * blockReversalGL s) * U *
            (blockReversalGL s * blockReversalGL s) := by
          rw [blockReversalGL_mul_self]
      _ = blockReversalGL s * (blockReversalGL s * U * blockReversalGL s) *
            blockReversalGL s := by group
  refine ⟨P⁻¹, L, L₂, Subgroup.inv_mem _ hP, hL, hL₂, ?_⟩
  calc
    A = (permGL P)⁻¹ * (permGL P * A) := by group
    _ = permGL P⁻¹ * (L * U) := by rw [permGL_inv, hPA]
    _ = permGL P⁻¹ * (L * (blockReversalGL s * L₂ * blockReversalGL s)) := by rw [hU_eq]
    _ = permGL P⁻¹ * L * blockReversalGL s * L₂ * blockReversalGL s := by group

private lemma affineCoordPerm_linear_mul {n : ℕ}
    (A B : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    affineCoordPerm (A * B) 0 = affineCoordPerm A 0 * affineCoordPerm B 0 := by
  rw [affineCoordPerm_mul, Matrix.mulVec_zero, add_zero]

/-- **Lemma 1** (`\label{eq:lemma_join}`): For every block partition `s`, `BLTA(s, n)` equals the
join `blockPermSubgroup s ⊔ LTA n` generated by block permutations and lower-triangular affine
transformations. -/
theorem blta_eq_sup_blockPerm_lta {n : ℕ} (s : BlockPartition n) :
    BLTA s = blockPermSubgroup s ⊔ LTA n := by
  apply le_antisymm
  · rintro _ ⟨A, b, hA, rfl⟩
    have hsplit : affineCoordPerm A b = affineCoordPerm 1 b * affineCoordPerm A 0 := by
      rw [affineCoordPerm_mul, one_mul, Units.val_one, Matrix.one_mulVec, zero_add]
    rw [hsplit]
    refine Subgroup.mul_mem _ ?_ ?_
    · apply Subgroup.mem_sup_right
      exact ⟨1, b, isBlockLowerTriangular_one _, rfl⟩
    · obtain ⟨P₁, L₁, L₂, hP₁, hL₁, hL₂, rfl⟩ := exists_five_factor_blta s hA
      repeat rw [affineCoordPerm_linear_mul]
      have hP₁_mem : affineCoordPerm (permGL P₁) 0 ∈ blockPermSubgroup s :=
        ⟨P₁, hP₁, by
          change coordPermOfVarPerm P₁ = affineCoordPerm (permGL P₁) 0
          exact coordPermOfVarPerm_eq_affineCoordPerm P₁⟩
      have hPbr_mem : affineCoordPerm (blockReversalGL s) 0 ∈ blockPermSubgroup s :=
        ⟨blockReversalVarPerm s, blockReversalVarPerm_mem_blockVarPermSubgroup s, by
          change coordPermOfVarPerm (blockReversalVarPerm s) =
            affineCoordPerm (permGL (blockReversalVarPerm s)) 0
          exact coordPermOfVarPerm_eq_affineCoordPerm (blockReversalVarPerm s)⟩
      have hL₁_mem : affineCoordPerm L₁ 0 ∈ LTA n :=
        mem_lta_iff.mpr ⟨L₁, 0, hL₁, rfl⟩
      have hL₂_mem : affineCoordPerm L₂ 0 ∈ LTA n :=
        mem_lta_iff.mpr ⟨L₂, 0, hL₂, rfl⟩
      exact Subgroup.mul_mem _
        (Subgroup.mul_mem _
          (Subgroup.mul_mem _
            (Subgroup.mul_mem _
              (Subgroup.mem_sup_left hP₁_mem)
              (Subgroup.mem_sup_right hL₁_mem))
            (Subgroup.mem_sup_left hPbr_mem))
          (Subgroup.mem_sup_right hL₂_mem))
        (Subgroup.mem_sup_left hPbr_mem)
  · exact sup_le (blockPermSubgroup_le_blta s) (lta_le_blta s)

/-- **Theorem 2** (`\label{eq:blta_is_aut}`): Let `C = monomialCode n I` be a decreasing monomial
code and `s : BlockPartition n` a block partition whose block-preserving permutations lie in
`monomialStab I`. Then `BLTA s` is contained in `TauCeti.permutationAut (monomialCode n I)`. -/
theorem blta_le_permutationAut_of_blockVarPermSubgroup_le {n : ℕ}
    {I : Finset (Finset (Fin n))} (hI : IsDecreasingMonomialSet I)
    {s : BlockPartition n} (hs : blockVarPermSubgroup s ≤ monomialStab I) :
    BLTA s ≤ (TauCeti.permutationAut (monomialCode n I)).comap (funCongrLeftPermHom n) := by
  rw [blta_eq_sup_blockPerm_lta s]
  refine sup_le ?_ (lta_le_permutationAut hI)
  rintro _ ⟨π, hπ, rfl⟩
  rw [Subgroup.mem_comap, funCongrLeftPermHom_apply]
  exact coordPermOfVarPerm_mem_permutationAut (hs hπ)

/-- **Theorem 2** (`\label{eq:blta_is_aut}`): Let `C = monomialCode n I` be a decreasing monomial
code in `n` variables with information set `I`, and let `s = stabPartition I` be the block
structure of `monomialStab I` produced by Algorithm 1. Then `BLTA s` is contained in
`TauCeti.permutationAut (monomialCode n I)`. -/
theorem blta_stabPartition_le_permutationAut {n : ℕ}
    {I : Finset (Finset (Fin n))} (hI : IsDecreasingMonomialSet I) :
    BLTA (stabPartition I) ≤
      (TauCeti.permutationAut (monomialCode n I)).comap (funCongrLeftPermHom n) :=
  blta_le_permutationAut_of_blockVarPermSubgroup_le hI
    (stabilizer_eq_blockVarPermSubgroup hI).ge

/-- Specialization of **Theorem 2** to Reed–Muller codes (`0 < n`): every affine permutation in
`GA(2, n)` induces a permutation automorphism of the Reed–Muller monomial code `RM(r, n)`. -/
theorem ga_le_permutationAut_reedMuller {n : ℕ} (hn : 0 < n) (r : ℕ) :
    GA n ≤
      (TauCeti.permutationAut
        (monomialCode n (Finset.univ.filter fun S : Finset (Fin n) ↦ #S ≤ r))).comap
        (funCongrLeftPermHom n) := by
  rw [ga_eq_blta_singleBlockPartition n hn]
  refine blta_le_permutationAut_of_blockVarPermSubgroup_le
    (reedMuller_isDecreasingMonomialSet r n) fun π _ ↦ ?_
  rw [mem_monomialStab_iff]
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  rw [permMonomial_def, Finset.card_image_of_injective _ π.injective]
  exact hS

/-- Every element `g ∈ BLTA s` induces a permutation automorphism of a decreasing monomial code
whenever `blockVarPermSubgroup s ≤ monomialStab I` (`\label{eq:blta_is_aut}`). -/
theorem mem_permutationAut_of_mem_blta {n : ℕ}
    {I : Finset (Finset (Fin n))} (hI : IsDecreasingMonomialSet I)
    {s : BlockPartition n} (hs : blockVarPermSubgroup s ≤ monomialStab I)
    {g : Equiv.Perm (Fin (2 ^ n))} (hg : g ∈ BLTA s) :
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) g.symm ∈
      TauCeti.permutationAut (monomialCode n I) :=
  blta_le_permutationAut_of_blockVarPermSubgroup_le hI hs hg

private lemma orderEmb_pair_eq_fin4 {a b : Fin 4} (hab : a < b) :
    ({a, b} : Finset (Fin 4)).orderEmbOfFin rfl ⟨0, by
      rw [Finset.card_pair (ne_of_lt hab)]; omega⟩ = a ∧
      ({a, b} : Finset (Fin 4)).orderEmbOfFin rfl ⟨1, by
        rw [Finset.card_pair (ne_of_lt hab)]; omega⟩ = b := by
  have hcard : #({a, b} : Finset (Fin 4)) = 2 := Finset.card_pair (ne_of_lt hab)
  let x := ({a, b} : Finset (Fin 4)).orderEmbOfFin rfl ⟨0, by omega⟩
  let y := ({a, b} : Finset (Fin 4)).orderEmbOfFin rfl ⟨1, by omega⟩
  have hlt : x < y := ({a, b} : Finset (Fin 4)).orderEmbOfFin rfl |>.strictMono
    (by rw [Fin.lt_def]; exact Nat.zero_lt_one)
  have hx : x ∈ ({a, b} : Finset (Fin 4)) := Finset.orderEmbOfFin_mem _ rfl _
  have hy : y ∈ ({a, b} : Finset (Fin 4)) := Finset.orderEmbOfFin_mem _ rfl _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
  · exact absurd (hx0 ▸ hy0 ▸ hlt) (lt_irrefl _)
  · exact ⟨hx0, hy1⟩
  · exact absurd (hab.trans (hx1 ▸ hy0 ▸ hlt)) (lt_irrefl _)
  · exact absurd (hx1 ▸ hy1 ▸ hlt) (lt_irrefl _)

private lemma mem_generated13_fin4_iff (f : Finset (Fin 4)) :
    f ∈ generatedMonomialSet {({1, 3} : Finset (Fin 4))} ↔ #f ≤ 2 ∧ f ≠ {2, 3} := by
  simp only [mem_generatedMonomialSet, Finset.mem_singleton, exists_eq_left]
  have h13 := orderEmb_pair_eq_fin4 (by decide : (1 : Fin 4) < 3)
  constructor
  · intro h
    refine ⟨(card_le_of_monomialLE h).trans (by decide), fun h23 ↦ ?_⟩
    subst h23
    have hcard : #({2, 3} : Finset (Fin 4)) = #({1, 3} : Finset (Fin 4)) := by decide
    have h0 := (monomialLE_iff_of_card_eq hcard).mp h ⟨0, by decide⟩
    have h23 := orderEmb_pair_eq_fin4 (by decide : (2 : Fin 4) < 3)
    have h0_2 : ({2, 3} : Finset (Fin 4)).orderEmbOfFin rfl ⟨0, by decide⟩ = 2 := h23.1
    have h0_1 : ({1, 3} : Finset (Fin 4)).orderEmbOfFin rfl
        ((⟨0, by decide⟩ : Fin #({2, 3} : Finset (Fin 4))).cast hcard) = 1 := h13.1
    rw [h0_2, h0_1] at h0
    exact absurd h0 (by decide)
  · rintro ⟨hc, hne⟩
    have hc_cases : #f = 0 ∨ #f = 1 ∨ #f = 2 := by omega
    rcases hc_cases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]
      exact monomialLE_of_subset (Finset.empty_subset _)
    · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
      refine ⟨{3}, by decide, rfl, fun j ↦ ?_⟩
      have ha : ({a} : Finset (Fin 4)).orderEmbOfFin rfl j = a :=
        Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ rfl _)
      have h3 : ∀ k, ({3} : Finset (Fin 4)).orderEmbOfFin rfl k = 3 := fun k ↦
        Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ rfl k)
      rw [ha, h3]
      exact Fin.is_le a
    · refine ⟨{1, 3}, Finset.Subset.refl _, h2.trans (by decide), fun j ↦ ?_⟩
      let a := f.orderEmbOfFin rfl ⟨0, by omega⟩
      let b := f.orderEmbOfFin rfl ⟨1, by omega⟩
      have hab : a < b := (f.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
      have ha : a ∈ f := Finset.orderEmbOfFin_mem f rfl _
      have hb : b ∈ f := Finset.orderEmbOfFin_mem f rfl _
      have ha_le : a ≤ 1 := by
        by_contra ha_gt
        have ha2 : 2 ≤ a := by omega
        have hb3 : b ≤ 3 := Fin.is_le b
        have ha2_eq : a = 2 := by omega
        have hb3_eq : b = 3 := by omega
        have hsub : ({2, 3} : Finset (Fin 4)) ⊆ f := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ha2_eq ▸ ha
          · exact hb3_eq ▸ hb
        exact hne (Finset.eq_of_subset_of_card_le hsub (by simp [h2])).symm
      have hj_cases : j.val = 0 ∨ j.val = 1 := by omega
      rcases hj_cases with hj0 | hj1
      · have hj_eq : j = ⟨0, by rw [h2]; decide⟩ := Fin.ext hj0
        rw [hj_eq]
        change a ≤ ({1, 3} : Finset (Fin 4)).orderEmbOfFin rfl _
        have hr1 : ({1, 3} : Finset (Fin 4)).orderEmbOfFin rfl
            ((⟨0, by rw [h2]; decide⟩ : Fin #f).cast (h2.trans (by decide))) = 1 := h13.1
        rw [hr1]
        exact ha_le
      · have hj_eq : j = ⟨1, by rw [h2]; decide⟩ := Fin.ext hj1
        rw [hj_eq]
        change b ≤ ({1, 3} : Finset (Fin 4)).orderEmbOfFin rfl _
        have hr3 : ({1, 3} : Finset (Fin 4)).orderEmbOfFin rfl
            ((⟨1, by rw [h2]; decide⟩ : Fin #f).cast (h2.trans (by decide))) = 3 := h13.2
        rw [hr3]
        exact Fin.is_le b

/-- Joint non-vacuity witness on the genuine `(16, 10)` decreasing monomial code generated by
`I_min = {x_1 x_3}` (`n = 4`): Algorithm 1 produces `findBlockSizes I = [2, 2]`, the group
`BLTA (stabPartition I)` satisfies `LTA 4 < BLTA (stabPartition I) < GA 4`, and the coordinate
permutation induced by `(0, 1)` lies in `BLTA (stabPartition I)` and
`TauCeti.permutationAut (monomialCode 4 I)` while lying outside `LTA 4`. -/
theorem blta_nonvacuity_exampleCode :
    let I : Finset (Finset (Fin 4)) := generatedMonomialSet {({1, 3} : Finset (Fin 4))}
    let g := coordPermOfVarPerm (Equiv.swap (0 : Fin 4) 1)
    IsDecreasingMonomialSet I ∧
      findBlockSizes I = [2, 2] ∧
      LTA 4 < BLTA (stabPartition I) ∧
      BLTA (stabPartition I) < GA 4 ∧
      g ∈ BLTA (stabPartition I) ∧
      g ∉ LTA 4 ∧
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) g.symm ∈
        TauCeti.permutationAut (monomialCode 4 I) := by
  dsimp only
  let I : Finset (Finset (Fin 4)) := generatedMonomialSet {({1, 3} : Finset (Fin 4))}
  have hI : IsDecreasingMonomialSet I := isDecreasingMonomialSet_generatedMonomialSet _
  have hstab_swap : ∀ π : Equiv.Perm (Fin 4),
      permMonomial π ({2, 3} : Finset (Fin 4)) = {2, 3} → π ∈ monomialStab I := by
    intro π h23 f hf
    rw [mem_generated13_fin4_iff] at hf ⊢
    refine ⟨?_, ?_⟩
    · rw [permMonomial_def, Finset.card_image_of_injective _ π.injective]
      exact hf.1
    · intro himg
      have hinv := congrArg (permMonomial π⁻¹) (himg.trans h23.symm)
      rw [permMonomial_inv_permMonomial, permMonomial_inv_permMonomial] at hinv
      exact hf.2 hinv
  have h01 : Equiv.swap (0 : Fin 4) 1 ∈ monomialStab I := hstab_swap _ (by
    ext i; fin_cases i <;> decide)
  have h23 : Equiv.swap (2 : Fin 4) 3 ∈ monomialStab I := hstab_swap _ (by
    ext i; fin_cases i <;> decide)
  have h02 : Equiv.swap (0 : Fin 4) 2 ∉ monomialStab I := by
    intro h
    have hmem := mem_monomialStab_iff.mp h {0, 3} ((mem_generated13_fin4_iff _).mpr (by decide))
    have himg : permMonomial (Equiv.swap (0 : Fin 4) 2) {0, 3} = {2, 3} := by
      ext i; fin_cases i <;> decide
    rw [himg, mem_generated13_fin4_iff] at hmem
    exact hmem.2 rfl
  have h03 : Equiv.swap (0 : Fin 4) 3 ∉ monomialStab I := by
    intro h
    have hmem := mem_monomialStab_iff.mp h {0, 2} ((mem_generated13_fin4_iff _).mpr (by decide))
    have himg : permMonomial (Equiv.swap (0 : Fin 4) 3) {0, 2} = {2, 3} := by
      ext i; fin_cases i <;> decide
    rw [himg, mem_generated13_fin4_iff] at hmem
    exact hmem.2 rfl
  have hmax0 : findMaxBlockEnd I 0 (by omega) 3 (by omega) = 1 := by
    rw [findMaxBlockEnd_succ_of_notMem I 0 (by omega) 2 (by omega) (by omega) h03,
      findMaxBlockEnd_succ_of_notMem I 0 (by omega) 1 (by omega) (by omega) h02,
      findMaxBlockEnd_succ_of_mem I 0 (by omega) 0 (by omega) (by omega) h01]
  have hmax2 : findMaxBlockEnd I 2 (by omega) 3 (by omega) = 3 :=
    findMaxBlockEnd_succ_of_mem I 2 (by omega) 2 (by omega) (by omega) h23
  have hsizes : findBlockSizes I = [2, 2] := by
    rw [findBlockSizes_def, findBlockSizesAux_of_lt I (by omega : 0 < 4)]
    simp only [hmax0]
    rw [findBlockSizesAux_of_lt I (by omega : 2 < 4)]
    simp only [hmax2]
    rw [findBlockSizesAux_of_le I (by omega : 4 ≤ 4)]
  let g := coordPermOfVarPerm (Equiv.swap (0 : Fin 4) 1)
  have hg_blta : g ∈ BLTA (stabPartition I) := by
    apply blockPermSubgroup_le_blta
    refine ⟨Equiv.swap 0 1, ?_, rfl⟩
    rw [← stabilizer_eq_blockVarPermSubgroup hI]
    exact h01
  have hg_not_lta : g ∉ LTA 4 := by
    rw [coordPermOfVarPerm_mem_lta_iff]
    decide
  have hg_aut : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) g.symm ∈
      TauCeti.permutationAut (monomialCode 4 I) := by
    have hmem := blta_stabPartition_le_permutationAut hI hg_blta
    rw [Subgroup.mem_comap, funCongrLeftPermHom_apply] at hmem
    exact hmem
  have hlta_lt : LTA 4 < BLTA (stabPartition I) :=
    lt_of_le_not_ge (lta_le_blta _) (fun hle ↦ hg_not_lta (hle hg_blta))
  have hblta_le_ga : BLTA (stabPartition I) ≤ GA 4 := by
    rintro _ ⟨A, b, _, rfl⟩
    exact ⟨A, b, rfl⟩
  have h02_not_blta : coordPermOfVarPerm (Equiv.swap (0 : Fin 4) 2) ∉ BLTA (stabPartition I) := by
    intro hmem
    rcases mem_blta_iff.mp hmem with ⟨A, b, hA, hab⟩
    have h0 := DFunLike.congr_fun hab (binToFin (0 : Fin 4 → ZMod 2))
    rw [affineCoordPerm_binToFin, Matrix.mulVec_zero, zero_add] at h0
    have h0' : coordPermOfVarPerm (Equiv.swap (0 : Fin 4) 2) (binToFin (0 : Fin 4 → ZMod 2)) =
        binToFin (0 : Fin 4 → ZMod 2) := by
      rw [coordPermOfVarPerm_binToFin]
      rfl
    rw [h0'] at h0
    have hb : b = 0 := by simpa using congrArg finToBin h0
    subst hb
    have hmat : (permGL (Equiv.swap (0 : Fin 4) 2)).val = A.val := by
      ext i j
      have hj := DFunLike.congr_fun hab (binToFin (Pi.single j (1 : ZMod 2)))
      rw [affineCoordPerm_binToFin, add_zero, coordPermOfVarPerm_eq_affineCoordPerm,
        affineCoordPerm_binToFin, add_zero] at hj
      have hv := congrArg (fun idx ↦ finToBin idx i) hj
      simp only [finToBin_binToFin] at hv
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv.symm
    have hblt_perm : IsBlockLowerTriangular (stabPartition I)
        (permGL (Equiv.swap (0 : Fin 4) 2)).val := hmat ▸ hA
    rw [isBlockLowerTriangular_permGL_iff, ← stabilizer_eq_blockVarPermSubgroup hI] at hblt_perm
    exact h02 hblt_perm
  have h02_ga : coordPermOfVarPerm (Equiv.swap (0 : Fin 4) 2) ∈ GA 4 :=
    ⟨permGL (Equiv.swap 0 2), 0, (coordPermOfVarPerm_eq_affineCoordPerm _).symm⟩
  have hblta_lt_ga : BLTA (stabPartition I) < GA 4 :=
    lt_of_le_not_ge hblta_le_ga (fun hle ↦ h02_not_blta (hle h02_ga))
  exact ⟨hI, hsizes, hlta_lt, hblta_lt_ga, hg_blta, hg_not_lta, hg_aut⟩

end JoinAndTheorem2

end Papers.arxiv_2101_09679
