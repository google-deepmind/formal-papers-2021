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

public import Papers.arxiv_2101_09679.BLTA
public import Papers.arxiv_2101_09679.Stabilizer.MainTheorem

/-!
# Block Intervals, Algorithm 1, and Stabilizer Partition Corollary

This module formalizes the block-interval decomposition, **Algorithm 1**, and the stabilizer
partition **Corollary** from Section III of Geiselhart et al.,
*On the Automorphism Group of Polar Codes* (`arXiv:2101.09679v3`):

* Contiguous block intervals `BlockPartition.blockInterval`, their cardinality `s_k`
  (`\label{eq:sk}`), the decomposition
  `blockVarPermSubgroup s = ⨆ k, intervalPermSubgroup (s.blockInterval k)`, and the
  interval-merging lemma `intervalPermSubgroup_Icc_sup`.
* **Algorithm 1** (`findBlockSizes`, `\label{alg:stab}`) and its induced partition
  `stabPartition I`, proving `stabilizer_eq_blockVarPermSubgroup` and
  `stabilizer_eq_iSup_blockInterval` (`\label{eq:stab_corollary}`).

## Main declarations

* `Papers.«arxiv-2101.09679».BlockPartition.blockInterval`,
  `Papers.«arxiv-2101.09679».BlockPartition.card_blockInterval`,
  `Papers.«arxiv-2101.09679».iSup_intervalPermSubgroup_blockInterval`,
  `Papers.«arxiv-2101.09679».intervalPermSubgroup_Icc_sup`.
* `Papers.«arxiv-2101.09679».findMaxBlockEnd`,
  `Papers.«arxiv-2101.09679».findBlockSizes`,
  `Papers.«arxiv-2101.09679».stabPartition`,
  `Papers.«arxiv-2101.09679».stabilizer_eq_blockVarPermSubgroup`,
  `Papers.«arxiv-2101.09679».stabilizer_eq_iSup_blockInterval`.

## Source correspondence

* `PolarAutomorphisms.tex` (Section III, `\label{eq:stab_corollary}`,
  `\label{eq:sk}`, `\label{alg:stab}`).

## Formalization notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2101_09679

/-! ### 1. Block intervals, interval merging, and Algorithm 1 -/

section BlockIntervalsAndAlgorithm1

/-- The `k`-th contiguous variable interval `Ω_k = {i : Fin n | k(i) = k}` of `s : BlockPartition n`
(`\label{eq:sk}`). -/
@[expose] def BlockPartition.blockInterval {n : ℕ} (s : BlockPartition n) (k : Fin s.m) :
    Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ s.blockIndex i = k

/-- Definitional formula for `BlockPartition.blockInterval`. -/
theorem BlockPartition.blockInterval_def {n : ℕ} (s : BlockPartition n) (k : Fin s.m) :
    s.blockInterval k = Finset.univ.filter fun i : Fin n ↦ s.blockIndex i = k :=
  rfl

/-- Membership characterization `i ∈ Ω_k ↔ γ_k ≤ i < γ_k + s_k`. -/
theorem BlockPartition.mem_blockInterval_iff {n : ℕ} (s : BlockPartition n) (k : Fin s.m)
    (i : Fin n) :
    i ∈ s.blockInterval k ↔ s.blockStart k ≤ i.val ∧ i.val < s.blockStart k + s.sizes k := by
  simp only [blockInterval, Finset.mem_filter, Finset.mem_univ, true_and]
  exact s.blockIndex_eq_iff i k

/-- `s.blockInterval k` equals the closed interval `[γ_k, γ_k + s_k - 1]`. -/
theorem BlockPartition.blockInterval_eq_Icc {n : ℕ} (s : BlockPartition n) (k : Fin s.m) :
    s.blockInterval k =
      Finset.Icc
        ⟨s.blockStart k,
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (s.pos k)) (s.blockStart_add_size_le k)⟩
        ⟨s.blockStart k + s.sizes k - 1, by
          have hk1 := s.pos k
          have hk2 := s.blockStart_add_size_le k
          omega⟩ := by
  ext i
  rw [mem_blockInterval_iff, Finset.mem_Icc, Fin.le_def, Fin.le_def]
  dsimp
  have hk1 := s.pos k
  omega

/-- Equation (`\label{eq:sk}`): the cardinality of `s.blockInterval k` is `s.sizes k`. -/
@[simp]
theorem BlockPartition.card_blockInterval {n : ℕ} (s : BlockPartition n) (k : Fin s.m) :
    #(s.blockInterval k) = s.sizes k := by
  rw [s.blockInterval_eq_Icc, Fin.card_Icc]
  dsimp
  have hk1 := s.pos k
  omega

/-- The block intervals `s.blockInterval k` cover `Finset.univ`. -/
@[simp]
theorem BlockPartition.biUnion_blockInterval {n : ℕ} (s : BlockPartition n) :
    Finset.univ.biUnion s.blockInterval = Finset.univ := by
  ext i
  simp [blockInterval]

/-- Distinct block intervals `s.blockInterval k` and `s.blockInterval l` are disjoint. -/
theorem BlockPartition.disjoint_blockInterval {n : ℕ} (s : BlockPartition n) {k l : Fin s.m}
    (hkl : k ≠ l) :
    Disjoint (s.blockInterval k) (s.blockInterval l) := by
  rw [Finset.disjoint_left]
  intro i hik hil
  simp only [blockInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hik hil
  exact hkl (hik.symm.trans hil)

private def restrictToBlock {n : ℕ} (s : BlockPartition n) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ blockVarPermSubgroup s) (k : Fin s.m) : Equiv.Perm (Fin n) where
  toFun i := if s.blockIndex i = k then π i else i
  invFun i := if s.blockIndex i = k then π⁻¹ i else i
  left_inv i := by
    dsimp
    by_cases hik : s.blockIndex i = k
    · have hπik : s.blockIndex (π i) = k := (hπ i).trans hik
      simp [hik, hπik]
    · simp [hik]
  right_inv i := by
    dsimp
    by_cases hik : s.blockIndex i = k
    · have hinv_ik : s.blockIndex (π⁻¹ i) = k := by
        have h1 := hπ (π⁻¹ i)
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
        exact h1.symm.trans hik
      rw [Equiv.Perm.inv_def] at hinv_ik
      simp [hik, hinv_ik]
    · simp [hik]

private lemma restrictToBlock_mem_intervalPermSubgroup {n : ℕ} (s : BlockPartition n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ blockVarPermSubgroup s) (k : Fin s.m) :
    restrictToBlock s hπ k ∈ intervalPermSubgroup (s.blockInterval k) := by
  intro i hi
  simp only [BlockPartition.blockInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  dsimp [restrictToBlock]
  split_ifs
  rfl

/-- The join of the interval symmetric subgroups `S(Ω_k)` over all blocks `k : Fin s.m` equals the
block-preserving variable permutation subgroup `blockVarPermSubgroup s`. -/
theorem iSup_intervalPermSubgroup_blockInterval {n : ℕ} (s : BlockPartition n) :
    (⨆ k : Fin s.m, intervalPermSubgroup (s.blockInterval k)) = blockVarPermSubgroup s := by
  apply le_antisymm
  · refine iSup_le fun k π hπ i ↦ ?_
    by_cases hik : s.blockIndex i = k
    · rw [hik]
      by_contra hne
      have hnot : π i ∉ s.blockInterval k := by
        simp [BlockPartition.blockInterval, hne]
      have hfix : π⁻¹ (π i) = π i := inv_mem hπ (π i) hnot
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hfix
      exact hne (hfix ▸ hik)
    · have hnot : i ∉ s.blockInterval k := by
        simp [BlockPartition.blockInterval, hik]
      rw [hπ i hnot]
  · intro π hπ
    have hcomm : ((Finset.univ : Finset (Fin s.m)) : Set (Fin s.m)).Pairwise
        (Function.onFun Commute (restrictToBlock s hπ)) := by
      intro k₁ _ k₂ _ hne
      refine (Equiv.Perm.disjoint_iff_disjoint_support.mpr ?_).commute
      exact (s.disjoint_blockInterval hne).mono
        (mem_intervalPermSubgroup_iff_support_subset.mp
          (restrictToBlock_mem_intervalPermSubgroup s hπ k₁))
        (mem_intervalPermSubgroup_iff_support_subset.mp
          (restrictToBlock_mem_intervalPermSubgroup s hπ k₂))
    have hprod_eq : ∀ (S : Finset (Fin s.m))
        (hc : (S : Set (Fin s.m)).Pairwise (Function.onFun Commute (restrictToBlock s hπ))),
        (S.noncommProd (restrictToBlock s hπ) hc) =
          fun i ↦ if s.blockIndex i ∈ S then π i else i := by
      intro S
      induction S using Finset.cons_induction_on with
      | empty =>
        intro _
        ext i
        simp
      | cons k S' hkS' ih =>
        intro hc
        ext i
        rw [Finset.noncommProd_cons, Equiv.Perm.mul_apply, ih (hc.mono (Finset.subset_cons hkS'))]
        dsimp [restrictToBlock]
        by_cases hik : s.blockIndex i = k
        · simp [hik, hkS']
        · by_cases hiS' : s.blockIndex i ∈ S'
          · have hπik : s.blockIndex (π i) ≠ k := by
              rw [hπ i]
              exact hik
            simp [hik, hiS', hπik]
          · simp [hik, hiS']
    have hpi_eq :
        (Finset.univ : Finset (Fin s.m)).noncommProd (restrictToBlock s hπ) hcomm = π := by
      ext i
      rw [hprod_eq]
      simp
    rw [← hpi_eq]
    have hmem_prod : ∀ (S : Finset (Fin s.m))
        (hc : (S : Set (Fin s.m)).Pairwise (Function.onFun Commute (restrictToBlock s hπ))),
        S.noncommProd (restrictToBlock s hπ) hc ∈
          ⨆ k : Fin s.m, intervalPermSubgroup (s.blockInterval k) := by
      intro S
      induction S using Finset.cons_induction_on with
      | empty =>
        intro _
        rw [Finset.noncommProd_empty]
        exact Subgroup.one_mem _
      | cons k S' hkS' ih =>
        intro hc
        rw [Finset.noncommProd_cons]
        exact Subgroup.mul_mem _
          (le_iSup (fun k ↦ intervalPermSubgroup (s.blockInterval k)) k
            (restrictToBlock_mem_intervalPermSubgroup s hπ k))
          (ih (hc.mono (Finset.subset_cons hkS')))
    exact hmem_prod Finset.univ hcomm

/-- Interval-merging lemma (Corollary proof): if two closed intervals `[a₁, b₁]` and `[a₂, b₂]`
overlap, then any subgroup containing both `intervalPermSubgroup [a₁, b₁]` and
`intervalPermSubgroup [a₂, b₂]` contains `intervalPermSubgroup [min a₁ a₂, max b₁ b₂]`. -/
theorem intervalPermSubgroup_Icc_sup {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n}
    (hne : (Finset.Icc a₁ b₁ ∩ Finset.Icc a₂ b₂).Nonempty)
    {H : Subgroup (Equiv.Perm (Fin n))}
    (hH₁ : intervalPermSubgroup (Finset.Icc a₁ b₁) ≤ H)
    (hH₂ : intervalPermSubgroup (Finset.Icc a₂ b₂) ≤ H) :
    intervalPermSubgroup (Finset.Icc (min a₁ a₂) (max b₁ b₂)) ≤ H := by
  refine intervalPermSubgroup_Icc_le_of_adj_swap_mem fun i hi hlo hhi ↦ ?_
  rcases hne with ⟨z, hz⟩
  rw [Finset.mem_inter, Finset.mem_Icc, Finset.mem_Icc] at hz
  have hz1 : a₁.1 ≤ z.1 ∧ z.1 ≤ b₁.1 := hz.1
  have hz2 : a₂.1 ≤ z.1 ∧ z.1 ≤ b₂.1 := hz.2
  have hmin : a₁.1 ≤ i ∨ a₂.1 ≤ i := by
    rcases le_total a₁ a₂ with ha | ha
    · left
      rw [min_eq_left ha] at hlo
      exact hlo
    · right
      rw [min_eq_right ha] at hlo
      exact hlo
  have hmax : i + 1 ≤ b₁.1 ∨ i + 1 ≤ b₂.1 := by
    rcases le_total b₁ b₂ with hb | hb
    · right
      rw [max_eq_right hb] at hhi
      exact hhi
    · left
      rw [max_eq_left hb] at hhi
      exact hhi
  by_cases hiz : i + 1 ≤ z.1
  · rcases hmin with ha₁ | ha₂
    · refine hH₁ (swap_mem_intervalPermSubgroup ?_ ?_)
      · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; dsimp; omega
      · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; dsimp; omega
    · refine hH₂ (swap_mem_intervalPermSubgroup ?_ ?_)
      · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; dsimp; omega
      · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; dsimp; omega
  · rcases hmax with hb₁ | hb₂
    · refine hH₁ (swap_mem_intervalPermSubgroup ?_ ?_)
      · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; dsimp; omega
      · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; dsimp; omega
    · refine hH₂ (swap_mem_intervalPermSubgroup ?_ ?_)
      · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; dsimp; omega
      · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; dsimp; omega

/-- Inner downward search of **Algorithm 1** (`\label{alg:stab}`): starting from `i₁ ≥ i₀`,
returns the largest index `j` with `i₀ ≤ j ≤ i₁` such that `(i₀, j) ∈ monomialStab I`. -/
def findMaxBlockEnd {n : ℕ} (I : Finset (Finset (Fin n)))
    (i₀ : ℕ) (hi₀ : i₀ < n) : (i₁ : ℕ) → i₁ < n → ℕ
  | 0, hi₁ =>
    let _ : DecidablePred (· ∈ monomialStab I) := fun π ↦
      inferInstanceAs (Decidable (∀ S ∈ I, permMonomial π S ∈ I))
    if Equiv.swap ⟨i₀, hi₀⟩ ⟨0, hi₁⟩ ∈ monomialStab I then 0 else i₀
  | k + 1, hi₁ =>
    if hk : i₀ ≤ k + 1 then
      let _ : DecidablePred (· ∈ monomialStab I) := fun π ↦
        inferInstanceAs (Decidable (∀ S ∈ I, permMonomial π S ∈ I))
      if Equiv.swap ⟨i₀, hi₀⟩ ⟨k + 1, hi₁⟩ ∈ monomialStab I then k + 1
      else findMaxBlockEnd I i₀ hi₀ k (by omega)
    else i₀

private lemma findMaxBlockEnd_bounds {n : ℕ} (I : Finset (Finset (Fin n)))
    (i₀ : ℕ) (hi₀ : i₀ < n) :
    ∀ (i₁ : ℕ) (hi₁ : i₁ < n), i₀ ≤ i₁ →
      i₀ ≤ findMaxBlockEnd I i₀ hi₀ i₁ hi₁ ∧ findMaxBlockEnd I i₀ hi₀ i₁ hi₁ ≤ i₁
  | 0, hi₁, hle => by
    simp only [findMaxBlockEnd]
    split_ifs <;> omega
  | k + 1, hi₁, hle => by
    simp only [findMaxBlockEnd, hle, ↓reduceDIte]
    split_ifs with hmem
    · omega
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        apply hmem
        have hfin : (⟨i₀, hi₀⟩ : Fin n) = ⟨k + 1, hi₁⟩ := Fin.ext heq
        rw [hfin, Equiv.swap_self]
        exact (monomialStab I).one_mem
      · have ih := findMaxBlockEnd_bounds I i₀ hi₀ k (by omega) (by omega)
        omega

private lemma findMaxBlockEnd_swap_mem {n : ℕ} (I : Finset (Finset (Fin n)))
    (i₀ : ℕ) (hi₀ : i₀ < n) :
    ∀ (i₁ : ℕ) (hi₁ : i₁ < n), i₀ ≤ i₁ →
      ∀ (hm : findMaxBlockEnd I i₀ hi₀ i₁ hi₁ < n),
        Equiv.swap ⟨i₀, hi₀⟩ ⟨findMaxBlockEnd I i₀ hi₀ i₁ hi₁, hm⟩ ∈ monomialStab I
  | 0, hi₁, hle, hm => by
    simp only [findMaxBlockEnd] at hm ⊢
    split_ifs at hm ⊢ with hmem
    · exact hmem
    · have hi0 : i₀ = 0 := by omega
      subst hi0
      rw [Equiv.swap_self]
      exact (monomialStab I).one_mem
  | k + 1, hi₁, hle, hm => by
    simp only [findMaxBlockEnd, hle, ↓reduceDIte] at hm ⊢
    split_ifs at hm ⊢ with hmem
    · exact hmem
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        apply hmem
        have hfin : (⟨i₀, hi₀⟩ : Fin n) = ⟨k + 1, hi₁⟩ := Fin.ext heq
        rw [hfin, Equiv.swap_self]
        exact (monomialStab I).one_mem
      · exact findMaxBlockEnd_swap_mem I i₀ hi₀ k (by omega) (by omega) hm

private lemma findMaxBlockEnd_maximal {n : ℕ} (I : Finset (Finset (Fin n)))
    (i₀ : ℕ) (hi₀ : i₀ < n) :
    ∀ (i₁ : ℕ) (hi₁ : i₁ < n), i₀ ≤ i₁ →
      ∀ (j : ℕ) (hj : j < n),
        findMaxBlockEnd I i₀ hi₀ i₁ hi₁ < j → j ≤ i₁ →
        Equiv.swap ⟨i₀, hi₀⟩ ⟨j, hj⟩ ∉ monomialStab I
  | 0, hi₁, hle, j, hj, hgt, hji => by
    omega
  | k + 1, hi₁, hle, j, hj, hgt, hji => by
    simp only [findMaxBlockEnd, hle, ↓reduceDIte] at hgt
    split_ifs at hgt with hmem
    · omega
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        apply hmem
        have hfin : (⟨i₀, hi₀⟩ : Fin n) = ⟨k + 1, hi₁⟩ := Fin.ext heq
        rw [hfin, Equiv.swap_self]
        exact (monomialStab I).one_mem
      · rcases eq_or_lt_of_le hji with rfl | hjk
        · exact hmem
        · exact findMaxBlockEnd_maximal I i₀ hi₀ k (by omega) (by omega) j hj hgt (by omega)

/-- If `(i₀, k + 1) ∈ monomialStab I`, then `findMaxBlockEnd` selects `k + 1`. -/
theorem findMaxBlockEnd_succ_of_mem {n : ℕ} (I : Finset (Finset (Fin n)))
    (i₀ : ℕ) (hi₀ : i₀ < n) (k : ℕ) (hk : k + 1 < n) (hle : i₀ ≤ k + 1)
    (hmem : Equiv.swap ⟨i₀, hi₀⟩ ⟨k + 1, hk⟩ ∈ monomialStab I) :
    findMaxBlockEnd I i₀ hi₀ (k + 1) hk = k + 1 := by
  rw [findMaxBlockEnd, dite_eq_left hle]
  split_ifs
  rfl

/-- If `(i₀, k + 1) ∉ monomialStab I` and `i₀ ≤ k + 1`, then `findMaxBlockEnd` steps down to
`k`. -/
theorem findMaxBlockEnd_succ_of_notMem {n : ℕ} (I : Finset (Finset (Fin n)))
    (i₀ : ℕ) (hi₀ : i₀ < n) (k : ℕ) (hk : k + 1 < n) (hle : i₀ ≤ k + 1)
    (hmem : Equiv.swap ⟨i₀, hi₀⟩ ⟨k + 1, hk⟩ ∉ monomialStab I) :
    findMaxBlockEnd I i₀ hi₀ (k + 1) hk = findMaxBlockEnd I i₀ hi₀ k (by omega) := by
  rw [findMaxBlockEnd, dite_eq_left hle]
  split_ifs
  rfl

/-- Outer loop of **Algorithm 1** (`\label{alg:stab}`): starting from index `i₀ ≤ n`, computes the
list of block sizes `[s_k]` partitioning `[i₀, n - 1]`. -/
def findBlockSizesAux {n : ℕ} (I : Finset (Finset (Fin n))) : ℕ → List ℕ
  | i₀ =>
    if hi₀ : i₀ < n then
      let i₁ := findMaxBlockEnd I i₀ hi₀ (n - 1) (by omega)
      have hlt : n - (i₁ + 1) < n - i₀ := by
        have hlo := (findMaxBlockEnd_bounds I i₀ hi₀ (n - 1) (by omega) (by omega)).1
        omega
      (i₁ - i₀ + 1) :: findBlockSizesAux I (i₁ + 1)
    else []
termination_by i₀ => n - i₀

/-- Recursive step equation for `findBlockSizesAux` when `i₀ < n`. -/
theorem findBlockSizesAux_of_lt {n : ℕ} (I : Finset (Finset (Fin n)))
    {i₀ : ℕ} (hi₀ : i₀ < n) :
    findBlockSizesAux I i₀ =
      (findMaxBlockEnd I i₀ hi₀ (n - 1) (by omega) - i₀ + 1) ::
        findBlockSizesAux I (findMaxBlockEnd I i₀ hi₀ (n - 1) (by omega) + 1) := by
  rw [findBlockSizesAux.eq_def, dite_eq_left hi₀]

/-- Base-case equation for `findBlockSizesAux` when `n ≤ i₀`. -/
theorem findBlockSizesAux_of_le {n : ℕ} (I : Finset (Finset (Fin n)))
    {i₀ : ℕ} (hi₀ : n ≤ i₀) :
    findBlockSizesAux I i₀ = [] := by
  rw [findBlockSizesAux.eq_def, dite_eq_right (Nat.not_lt.mpr hi₀)]

/-- **Algorithm 1** (`\label{alg:stab}`): computes the list of sub-interval sizes
`s = [s_0, ..., s_{m-1}]` describing `monomialStab I`. -/
@[expose] def findBlockSizes {n : ℕ} (I : Finset (Finset (Fin n))) : List ℕ :=
  findBlockSizesAux I 0

/-- Definitional formula for `findBlockSizes`. -/
theorem findBlockSizes_def {n : ℕ} (I : Finset (Finset (Fin n))) :
    findBlockSizes I = findBlockSizesAux I 0 :=
  rfl

private lemma findBlockSizesAux_props {n : ℕ} (I : Finset (Finset (Fin n))) :
    ∀ (d i₀ : ℕ), i₀ ≤ n → n - i₀ = d →
      (∀ sz ∈ findBlockSizesAux I i₀, 0 < sz) ∧
      (findBlockSizesAux I i₀).sum = n - i₀ ∧
      ∀ (k : ℕ) (hk : k < (findBlockSizesAux I i₀).length),
        let γ := i₀ + ((findBlockSizesAux I i₀).take k).sum
        let sz := (findBlockSizesAux I i₀)[k]
        γ + sz ≤ n ∧
        (∀ (hγ : γ < n) (hend : γ + sz - 1 < n),
          Equiv.swap ⟨γ, hγ⟩ ⟨γ + sz - 1, hend⟩ ∈ monomialStab I) ∧
        (∀ (j : ℕ) (hγ : γ < n) (hj : j < n),
          γ + sz ≤ j → Equiv.swap ⟨γ, hγ⟩ ⟨j, hj⟩ ∉ monomialStab I) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i₀ hi₀_le hd
    rw [findBlockSizesAux.eq_def]
    by_cases hi₀ : i₀ < n
    · simp only [hi₀, ↓reduceDIte]
      let i₁ := findMaxBlockEnd I i₀ hi₀ (n - 1) (by omega)
      have hb := findMaxBlockEnd_bounds I i₀ hi₀ (n - 1) (by omega) (by omega)
      have hlt : n - (i₁ + 1) < d := by omega
      rcases ih (n - (i₁ + 1)) hlt (i₁ + 1) (by omega) rfl with ⟨hpos_tl, hsum_tl, hblk_tl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro sz hsz
        simp only [List.mem_cons] at hsz
        rcases hsz with rfl | hsz_tl
        · omega
        · exact hpos_tl sz hsz_tl
      · rw [List.sum_cons, hsum_tl]
        omega
      · intro k hk
        rcases k with _ | k'
        · simp only [List.take_zero, List.sum_nil, add_zero, List.getElem_cons_zero]
          refine ⟨by omega, fun hγ hend ↦ ?_, fun j hγ hj hj_ge ↦ ?_⟩
          · have hend_eq : (⟨i₀ + (i₁ - i₀ + 1) - 1, hend⟩ : Fin n) = ⟨i₁, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hend_eq]
            exact findMaxBlockEnd_swap_mem I i₀ hi₀ (n - 1) (by omega) (by omega) (by omega)
          · exact findMaxBlockEnd_maximal I i₀ hi₀ (n - 1) (by omega) (by omega) j hj
              (by omega) (by omega)
        · simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
          have htl := hblk_tl k' hk
          dsimp only at htl
          have hγ' :
              i₀ + ((findMaxBlockEnd I i₀ hi₀ (n - 1) (by omega) - i₀ + 1) +
                ((findBlockSizesAux I (i₁ + 1)).take k').sum) =
                i₁ + 1 + ((findBlockSizesAux I (i₁ + 1)).take k').sum := by
            dsimp only [i₁]; omega
          refine ⟨by rw [hγ']; exact htl.1, fun hγ hend ↦ ?_, fun j hγ hj hj_ge ↦ ?_⟩
          · have h1 := htl.2.1 (hγ' ▸ hγ) (hγ' ▸ hend)
            have hs1 :
                (⟨i₀ + ((findMaxBlockEnd I i₀ hi₀ (n - 1) (by omega) - i₀ + 1) +
                    ((findBlockSizesAux I (i₁ + 1)).take k').sum), hγ⟩ : Fin n) =
                  ⟨i₁ + 1 + ((findBlockSizesAux I (i₁ + 1)).take k').sum, hγ' ▸ hγ⟩ :=
              Fin.ext (by dsimp only; exact hγ')
            have hs2 :
                (⟨i₀ + ((findMaxBlockEnd I i₀ hi₀ (n - 1) (by omega) - i₀ + 1) +
                    ((findBlockSizesAux I (i₁ + 1)).take k').sum) +
                    (findBlockSizesAux I (i₁ + 1))[k'] - 1, hend⟩ : Fin n) =
                  ⟨i₁ + 1 + ((findBlockSizesAux I (i₁ + 1)).take k').sum +
                    (findBlockSizesAux I (i₁ + 1))[k'] - 1, hγ' ▸ hend⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hs1, hs2]
            exact h1
          · have h2 := htl.2.2 j (hγ' ▸ hγ) hj (hγ' ▸ hj_ge)
            have hs1 :
                (⟨i₀ + ((findMaxBlockEnd I i₀ hi₀ (n - 1) (by omega) - i₀ + 1) +
                    ((findBlockSizesAux I (i₁ + 1)).take k').sum), hγ⟩ : Fin n) =
                  ⟨i₁ + 1 + ((findBlockSizesAux I (i₁ + 1)).take k').sum, hγ' ▸ hγ⟩ :=
              Fin.ext (by dsimp only; exact hγ')
            rw [hs1]
            exact h2
    · simp only [hi₀, ↓reduceDIte, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        List.sum_nil, List.length_nil, true_and]
      refine ⟨by omega, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩

/-- The `BlockPartition n` constructed from `findBlockSizes I` (Algorithm 1, `\label{alg:stab}`). -/
def stabPartition {n : ℕ} (I : Finset (Finset (Fin n))) : BlockPartition n where
  m := (findBlockSizes I).length
  sizes k := (findBlockSizes I)[k.val]
  pos k := (findBlockSizesAux_props I n 0 (Nat.zero_le n) rfl).1 _ (List.getElem_mem k.isLt)
  sum_eq := by
    have hsum := (findBlockSizesAux_props I n 0 (Nat.zero_le n) rfl).2.1
    rw [Fin.sum_univ_getElem]
    simpa [findBlockSizes] using hsum

/-- `findBlockSizes I` coincides with `List.ofFn (stabPartition I).sizes`. -/
theorem findBlockSizes_eq_list_ofFn_sizes {n : ℕ} (I : Finset (Finset (Fin n))) :
    findBlockSizes I = List.ofFn (stabPartition I).sizes := by
  apply List.ext_getElem
  · simp [stabPartition]
  · intro i hi₁ hi₂
    simp [stabPartition]

private lemma list_sum_take_succ : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length),
    (L.take (k + 1)).sum = (L.take k).sum + L[k]
  | [], _, hk => (Nat.not_lt_zero _ hk).elim
  | x :: xs, 0, _ => by simp
  | x :: xs, k + 1, hk => by
    simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
    rw [list_sum_take_succ xs k (Nat.lt_of_succ_lt_succ hk), Nat.add_assoc]

private lemma stabPartition_blockStart_eq_sum_take {n : ℕ} (I : Finset (Finset (Fin n)))
    (k : Fin (stabPartition I).m) :
    (stabPartition I).blockStart k = ((findBlockSizes I).take k.val).sum := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    simp [BlockPartition.blockStart_zero]
  | succ k ih =>
    have hk' : k < (findBlockSizes I).length := by
      change k < (stabPartition I).m
      omega
    rw [(stabPartition I).blockStart_succ hk, ih (by omega), list_sum_take_succ _ k hk']
    rfl

private lemma stabPartition_endpoint_swap_mem {n : ℕ} (I : Finset (Finset (Fin n)))
    (k : Fin (stabPartition I).m) :
    let s := stabPartition I
    Equiv.swap
      ⟨s.blockStart k,
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (s.pos k)) (s.blockStart_add_size_le k)⟩
      ⟨s.blockStart k + s.sizes k - 1, by
        have hk1 := s.pos k
        have hk2 := s.blockStart_add_size_le k
        omega⟩ ∈ monomialStab I := by
  have hprop := (findBlockSizesAux_props I n 0 (Nat.zero_le n) rfl).2.2 k.val k.isLt
  dsimp only [findBlockSizes] at hprop ⊢
  have hγ : (stabPartition I).blockStart k = 0 + ((findBlockSizesAux I 0).take k.val).sum := by
    rw [zero_add]
    exact stabPartition_blockStart_eq_sum_take I k
  have hsz : (stabPartition I).sizes k = (findBlockSizesAux I 0)[k.val] := rfl
  have hpos := (stabPartition I).pos k
  have hle := (stabPartition I).blockStart_add_size_le k
  have h1 : (⟨(stabPartition I).blockStart k,
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) hle⟩ : Fin n) =
      ⟨0 + ((findBlockSizesAux I 0).take k.val).sum, by omega⟩ :=
    Fin.ext (by dsimp only; exact hγ)
  have h2 : (⟨(stabPartition I).blockStart k + (stabPartition I).sizes k - 1, by omega⟩ : Fin n) =
      ⟨0 + ((findBlockSizesAux I 0).take k.val).sum + (findBlockSizesAux I 0)[k.val] - 1,
        by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [h1, h2]
  exact hprop.2.1 _ _

private lemma stabPartition_endpoint_swap_maximal {n : ℕ} (I : Finset (Finset (Fin n)))
    (k : Fin (stabPartition I).m) (j : Fin n)
    (hj : (stabPartition I).blockStart k + (stabPartition I).sizes k ≤ j.val) :
    Equiv.swap
      ⟨(stabPartition I).blockStart k,
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ((stabPartition I).pos k))
          ((stabPartition I).blockStart_add_size_le k)⟩
      j ∉ monomialStab I := by
  have hprop := (findBlockSizesAux_props I n 0 (Nat.zero_le n) rfl).2.2 k.val k.isLt
  dsimp only [findBlockSizes] at hprop
  have hγ : (stabPartition I).blockStart k = 0 + ((findBlockSizesAux I 0).take k.val).sum := by
    rw [zero_add]
    exact stabPartition_blockStart_eq_sum_take I k
  have hsz : (stabPartition I).sizes k = (findBlockSizesAux I 0)[k.val] := rfl
  have hpos := (stabPartition I).pos k
  have hle := (stabPartition I).blockStart_add_size_le k
  have h1 : (⟨(stabPartition I).blockStart k,
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) hle⟩ : Fin n) =
      ⟨0 + ((findBlockSizesAux I 0).take k.val).sum, by omega⟩ :=
    Fin.ext (by dsimp only; exact hγ)
  rw [h1]
  exact hprop.2.2 j.val (by omega) j.isLt (by omega)

end BlockIntervalsAndAlgorithm1

/-! ### 2. Main stabilizer characterization (Corollary, `\label{eq:stab_corollary}`) -/

section StabilizerCorollary

private lemma mem_intervalDisjointDecomp_of_isCycle {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hcyc : σ.IsCycle) :
    σ ∈ intervalDisjointDecomp σ := by
  classical
  have hcf : σ.cycleFactorsFinset = {σ} := hcyc.cycleFactorsFinset_eq_singleton
  have hσ_mem : σ ∈ σ.cycleFactorsFinset := by simp [hcf]
  rw [mem_intervalDisjointDecomp_iff]
  refine ⟨σ, hσ_mem, ?_⟩
  have hcomp : cycleComponent σ σ = {σ} := by
    apply Finset.Subset.antisymm
    · exact (cycleComponent_subset_cycleFactorsFinset σ σ).trans (by simp [hcf])
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact mem_cycleComponent_iff.mpr ⟨hσ_mem, Relation.ReflTransGen.refl⟩
  rw [prodCycleSubset_def,
    Finset.noncommProd_congr hcomp (fun _ _ ↦ rfl)
      (by rw [hcomp, Finset.coe_singleton]; exact Set.pairwise_singleton _ _),
    Finset.noncommProd_singleton, id_eq]

private lemma blockVarPermSubgroup_stabPartition_le {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : IsDecreasingMonomialSet I) :
    blockVarPermSubgroup (stabPartition I) ≤ monomialStab I := by
  rw [← iSup_intervalPermSubgroup_blockInterval]
  refine iSup_le fun k ↦ ?_
  let s := stabPartition I
  let a : Fin n := ⟨s.blockStart k,
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (s.pos k)) (s.blockStart_add_size_le k)⟩
  let b : Fin n := ⟨s.blockStart k + s.sizes k - 1, by
    have hk1 := s.pos k
    have hk2 := s.blockStart_add_size_le k
    omega⟩
  have hab_le : a ≤ b := Fin.le_def.mpr (by dsimp [a, b]; have := s.pos k; omega)
  rw [s.blockInterval_eq_Icc]
  change intervalPermSubgroup (Finset.Icc a b) ≤ monomialStab I
  rcases eq_or_lt_of_le hab_le with hab_eq | hab_lt
  · intro π hπ
    have h1 : π = 1 := by
      refine Equiv.Perm.ext fun i ↦ ?_
      by_cases hia : i = a
      · rw [hia]
        by_contra hne
        have hnot : π a ∉ Finset.Icc a b := by
          rw [← hab_eq, Finset.Icc_self, Finset.mem_singleton]
          exact hne
        have hfix : π⁻¹ (π a) = π a := inv_mem hπ (π a) hnot
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hfix
        exact hne hfix.symm
      · apply hπ i
        rw [← hab_eq, Finset.Icc_self, Finset.mem_singleton]
        exact hia
    rw [h1]
    exact (monomialStab I).one_mem
  · have hswap_mem : Equiv.swap a b ∈ monomialStab I := stabPartition_endpoint_swap_mem I k
    have hcyc : (Equiv.swap a b).IsCycle := Equiv.Perm.isCycle_swap (ne_of_lt hab_lt)
    have hdecomp : Equiv.swap a b ∈ intervalDisjointDecomp (Equiv.swap a b) :=
      mem_intervalDisjointDecomp_of_isCycle hcyc
    have hthm1 := stabilizer_interval_group_le hI hswap_mem
    have hle := le_iSup₂ (f := fun ρ (_ : ρ ∈ intervalDisjointDecomp (Equiv.swap a b)) ↦
      intervalPermSubgroup (permInterval ρ)) (Equiv.swap a b) hdecomp
    rw [permInterval_swap hab_lt] at hle
    exact hle.trans hthm1

private lemma monomialStab_le_blockVarPermSubgroup_stabPartition {n : ℕ}
    {I : Finset (Finset (Fin n))} (hI : IsDecreasingMonomialSet I) :
    monomialStab I ≤ blockVarPermSubgroup (stabPartition I) := by
  intro π hπ
  by_contra hnot
  rw [mem_blockVarPermSubgroup_iff, not_forall] at hnot
  rcases hnot with ⟨x₀, hx₀⟩
  let s := stabPartition I
  let badBlocks : Finset (Fin s.m) := Finset.univ.filter fun k : Fin s.m ↦
    ∃ i ∈ s.blockInterval k, π i ∉ s.blockInterval k
  have hbad_ne : badBlocks.Nonempty := by
    refine ⟨s.blockIndex x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀, ?_, ?_⟩⟩
    · simp [BlockPartition.blockInterval]
    · simp only [BlockPartition.blockInterval, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx₀
  let k := badBlocks.min' hbad_ne
  have hk_mem := Finset.min'_mem badBlocks hbad_ne
  rcases (Finset.mem_filter.mp hk_mem).2 with ⟨x, hx_int, hπx_not_int⟩
  have hprev_img : ∀ k' : Fin s.m, k' < k →
      (s.blockInterval k').image π = s.blockInterval k' := by
    intro k' hk'
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      by_contra hnot_y
      have hk'_bad : k' ∈ badBlocks :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, hnot_y⟩
      exact not_lt_of_ge (Finset.min'_le badBlocks k' hk'_bad) hk'
    · rw [Finset.card_image_of_injective _ π.injective]
  have hπx_gt : s.blockStart k + s.sizes k ≤ (π x).val := by
    have hx_bounds := (s.mem_blockInterval_iff k x).mp hx_int
    have hπx_not_bounds := mt (s.mem_blockInterval_iff k (π x)).mpr hπx_not_int
    by_cases hlt : (π x).val < s.blockStart k
    · exfalso
      let k' := s.blockIndex (π x)
      have hk'_lt : k' < k := by
        by_contra hge
        have hle : k ≤ k' := le_of_not_gt hge
        have hstart_le : s.blockStart k ≤ (π x).val := (s.le_blockIndex_iff k (π x)).mp hle
        omega
      have hπx_in_k' : π x ∈ (s.blockInterval k').image π := by
        rw [hprev_img k' hk'_lt]
        simp [BlockPartition.blockInterval, k']
      rcases Finset.mem_image.mp hπx_in_k' with ⟨y, hy_in_k', hy_eq⟩
      have hyx : y = x := π.injective hy_eq
      rw [hyx] at hy_in_k'
      exact Finset.disjoint_left.mp (s.disjoint_blockInterval (ne_of_lt hk'_lt)) hy_in_k' hx_int
    · omega
  have hx_bounds := (s.mem_blockInterval_iff k x).mp hx_int
  have hπx_ne : π x ≠ x := fun h ↦ by
    have : (π x).val = x.val := congrArg Fin.val h
    omega
  have hx_supp : x ∈ π.support := Equiv.Perm.mem_support.mpr hπx_ne
  rw [Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset] at hx_supp
  rcases hx_supp with ⟨σ, hσ, hxσ_supp⟩
  have hσ_agree : ∀ y ∈ σ.support, σ y = π y :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hσ).2
  have hπx_eq_σx : π x = σ x := (hσ_agree x hxσ_supp).symm
  have hπxσ_supp : π x ∈ σ.support := by
    rw [hπx_eq_σx]
    exact Equiv.Perm.apply_mem_support.mpr hxσ_supp
  let ρ := prodCycleSubset (cycleComponent π σ) (cycleComponent_subset_cycleFactorsFinset π σ)
  have hρ_mem : ρ ∈ intervalDisjointDecomp π :=
    mem_intervalDisjointDecomp_iff.mpr ⟨σ, hσ, rfl⟩
  have hρ_ne : ρ ≠ 1 := mem_intervalDisjointDecomp_ne_one hρ_mem
  have hσ_mem_comp : σ ∈ cycleComponent π σ :=
    mem_cycleComponent_iff.mpr ⟨hσ, Relation.ReflTransGen.refl⟩
  have hx_ρ : x ∈ permInterval ρ := by
    rw [permInterval_prodCycleComponent hσ]
    exact Finset.mem_biUnion.mpr ⟨σ, hσ_mem_comp, support_subset_permInterval σ hxσ_supp⟩
  have hπx_ρ : π x ∈ permInterval ρ := by
    rw [permInterval_prodCycleComponent hσ]
    exact Finset.mem_biUnion.mpr ⟨σ, hσ_mem_comp, support_subset_permInterval σ hπxσ_supp⟩
  let a : Fin n := ⟨s.blockStart k,
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (s.pos k)) (s.blockStart_add_size_le k)⟩
  let b : Fin n := ⟨s.blockStart k + s.sizes k - 1, by
    have hk1 := s.pos k
    have hk2 := s.blockStart_add_size_le k
    omega⟩
  let l := permMin ρ hρ_ne
  let r := permMax ρ hρ_ne
  have hI₁ : intervalPermSubgroup (Finset.Icc a b) ≤ monomialStab I := by
    rw [← s.blockInterval_eq_Icc k]
    exact (le_iSup (fun j ↦ intervalPermSubgroup (s.blockInterval j)) k).trans
      ((iSup_intervalPermSubgroup_blockInterval s).le.trans
        (blockVarPermSubgroup_stabPartition_le hI))
  have hI₂ : intervalPermSubgroup (Finset.Icc l r) ≤ monomialStab I := by
    rw [← permInterval_of_ne_one hρ_ne]
    exact (le_iSup₂ (f := fun ρ' (_ : ρ' ∈ intervalDisjointDecomp π) ↦
      intervalPermSubgroup (permInterval ρ')) ρ hρ_mem).trans (stabilizer_interval_group_le hI hπ)
  have hx_inter : x ∈ Finset.Icc a b ∩ Finset.Icc l r := by
    rw [Finset.mem_inter, ← s.blockInterval_eq_Icc k, ← permInterval_of_ne_one hρ_ne]
    exact ⟨hx_int, hx_ρ⟩
  have hmerged : intervalPermSubgroup (Finset.Icc (min a l) (max b r)) ≤ monomialStab I :=
    intervalPermSubgroup_Icc_sup ⟨x, hx_inter⟩ hI₁ hI₂
  have hπx_lr : l ≤ π x ∧ π x ≤ r := by
    rw [← Finset.mem_Icc, ← permInterval_of_ne_one hρ_ne]
    exact hπx_ρ
  have hab_le : a ≤ b := Fin.le_def.mpr (by dsimp [a, b]; have := s.pos k; omega)
  have ha_mem : a ∈ Finset.Icc (min a l) (max b r) := by
    rw [Finset.mem_Icc]
    exact ⟨min_le_left a l, hab_le.trans (le_max_left b r)⟩
  have hr_mem : r ∈ Finset.Icc (min a l) (max b r) := by
    rw [Finset.mem_Icc]
    exact ⟨(min_le_right a l).trans (hπx_lr.1.trans hπx_lr.2), le_max_right b r⟩
  have hswap_ar : Equiv.swap a r ∈ monomialStab I :=
    hmerged (swap_mem_intervalPermSubgroup ha_mem hr_mem)
  have hr_ge : (stabPartition I).blockStart k + (stabPartition I).sizes k ≤ r.val := by
    have hπx_r : (π x).val ≤ r.val := hπx_lr.2
    dsimp only [s] at hπx_gt
    omega
  exact stabPartition_endpoint_swap_maximal I k r hr_ge hswap_ar

/-- **Corollary** (`\label{eq:stab_corollary}`), block-subgroup form: for any decreasing monomial
set `I`, `monomialStab I` coincides with the block-preserving variable permutation subgroup
`blockVarPermSubgroup (stabPartition I)` determined by Algorithm 1. -/
theorem stabilizer_eq_blockVarPermSubgroup {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : IsDecreasingMonomialSet I) :
    monomialStab I = blockVarPermSubgroup (stabPartition I) :=
  le_antisymm
    (monomialStab_le_blockVarPermSubgroup_stabPartition hI)
    (blockVarPermSubgroup_stabPartition_le hI)

/-- **Corollary** (`\label{eq:stab_corollary}`), interval-join form: for any decreasing monomial
set `I`, `monomialStab I = ⨆ k, intervalPermSubgroup ((stabPartition I).blockInterval k)` where
`(stabPartition I).blockInterval k` partitions `Fin n` into pairwise disjoint contiguous intervals
of sizes `findBlockSizes I`. -/
theorem stabilizer_eq_iSup_blockInterval {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : IsDecreasingMonomialSet I) :
    monomialStab I =
      ⨆ k : Fin (stabPartition I).m, intervalPermSubgroup ((stabPartition I).blockInterval k) := by
  rw [stabilizer_eq_blockVarPermSubgroup hI, iSup_intervalPermSubgroup_blockInterval]

end StabilizerCorollary

end Papers.arxiv_2101_09679
