module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keller Blackwell, Mary Wootters, "A Note on
   the Permuted Puzzles Toy Conjecture", arXiv:2108.07885 (v2),
   https://arxiv.org/abs/2108.07885. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.MultiOutput
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2108_07885.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# Streaming Gaussian Elimination and Polynomial Circuit Size of the Rank Distinguisher

Explicit polynomial-size De Morgan Boolean circuit synthesis for the matrix-rank distinguisher of
Keller Blackwell and Mary Wootters, "A Note on the Permuted Puzzles Toy Conjecture"
(`arXiv:2108.07885v2`, Section 2), proved under standard Lean axioms.

## Main declarations

- `IsStaircase`, `linearIndependent_of_isStaircase`, `finrank_span_of_isStaircase`: staircase
  pivot-table invariant over an arbitrary field `F` and linear independence of active pivot rows.
- `sweepStep`, `isStaircase_sweepStep`, `sweepStep_zero_le`, `span_sweepStep`: single-column
  streaming Gaussian elimination step and its staircase, prefix-zero, and row-span invariants.
- `insertRow`, `insertAllRows`, `card_pivots_insertAllRows_eq_rank`: row-by-row streaming Gaussian
  elimination over `Matrix (Fin m) (Fin N) F` computing `M.rank` as the active pivot count.
- `oneHot`, `distinguisherCircuitBound`, `hasCircuitSize_distinguisherBool`,
  `distinguisherSizePoly`, `hasCircuitSize_distinguisherBool_poly`: one-hot finite-field gate
  synthesis and explicit polynomial De Morgan circuit size bounds for `distinguisherBool`.

## Source correspondence

- `note.tex` (`arXiv:2108.07885v2`), Section 2 (lines 38--46):
  efficiency of the matrix-rank distinguisher as a polynomial-size De Morgan Boolean circuit
  family.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07885

open scoped BigOperators
open BooleanCircuit

/-! ### Part 1: Streaming staircase Gaussian elimination over a field -/

/-- Staircase pivot-table invariant on a Boolean mask `has : Fin N → Bool` and row table
`P : Fin N → Fin N → F`: every active pivot row `j` vanishes strictly before column `j` and has
unit diagonal entry `P j j = 1`. -/
def IsStaircase {F : Type*} [Zero F] [One F] {N : ℕ}
    (has : Fin N → Bool) (P : Fin N → Fin N → F) : Prop :=
  (∀ j k : Fin N, has j = true → k < j → P j k = 0) ∧
    (∀ j : Fin N, has j = true → P j j = 1)

/-- Definitional unfolding of `IsStaircase`. -/
theorem isStaircase_def {F : Type*} [Zero F] [One F] {N : ℕ}
    (has : Fin N → Bool) (P : Fin N → Fin N → F) :
    IsStaircase has P =
      ((∀ j k : Fin N, has j = true → k < j → P j k = 0) ∧
        (∀ j : Fin N, has j = true → P j j = 1)) := by rfl

/-- Characterization of `IsStaircase has P`. -/
@[simp] theorem isStaircase_iff {F : Type*} [Zero F] [One F] {N : ℕ}
    {has : Fin N → Bool} {P : Fin N → Fin N → F} :
    IsStaircase has P ↔
      (∀ j k : Fin N, has j = true → k < j → P j k = 0) ∧
        (∀ j : Fin N, has j = true → P j j = 1) := Iff.rfl

/-- The empty pivot mask `(fun _ ↦ false)` and zero row table satisfy `IsStaircase`. -/
theorem isStaircase_empty {F : Type*} [Zero F] [One F] {N : ℕ} :
    IsStaircase (fun _ : Fin N ↦ false) (0 : Fin N → Fin N → F) :=
  ⟨fun _ _ h _ ↦ Bool.noConfusion h, fun _ h ↦ Bool.noConfusion h⟩

/-- Active pivot rows of a staircase table `(has, P)` are linearly independent over `F`. -/
theorem linearIndependent_of_isStaircase {F : Type*} [Field F] {N : ℕ}
    {has : Fin N → Bool} {P : Fin N → Fin N → F} (h : IsStaircase has P) :
    LinearIndependent F (fun j : { j : Fin N // has j = true } ↦ P j.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨j₁, hj₁⟩ := hne
  let S : Finset (Fin N) :=
    Finset.univ.filter (fun j : Fin N ↦ ∃ hj : has j = true, c ⟨j, hj⟩ ≠ 0)
  have hSne : S.Nonempty := ⟨j₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₁.2, hj₁⟩⟩
  let j₀ : Fin N := S.min' hSne
  obtain ⟨hj₀, hcj₀⟩ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have heval : (∑ j : { j : Fin N // has j = true }, c j • P j.1) j₀ = 0 := by rw [hc]; rfl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
  rw [Finset.sum_eq_single ⟨j₀, hj₀⟩] at heval
  · rw [h.2 j₀ hj₀, mul_one] at heval; exact hcj₀ heval
  · intro j _ hjne
    rcases lt_trichotomy j.1 j₀ with hlt | heq | hgt
    · have hcj : c j = 0 := by
        by_contra hcj_ne
        have hmem : j.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, hcj_ne⟩
        exact not_le_of_gt hlt (S.min'_le j.1 hmem)
      rw [hcj, zero_mul]
    · exact absurd (Subtype.ext heq) hjne
    · rw [h.1 j.1 j₀ j.2 hgt, mul_zero]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- The `F`-span of active pivot rows in a staircase table has dimension equal to the number of
active pivots. -/
theorem finrank_span_of_isStaircase {F : Type*} [Field F] {N : ℕ}
    {has : Fin N → Bool} {P : Fin N → Fin N → F} (h : IsStaircase has P) :
    Module.finrank F
        (Submodule.span F (Set.range fun j : { j : Fin N // has j = true } ↦ P j.1)) =
      (Finset.univ.filter (fun j : Fin N ↦ has j = true)).card := by
  rw [finrank_span_eq_card (linearIndependent_of_isStaircase h), Fintype.card_subtype]

/-- Single-column Gaussian elimination step at column `j : Fin N` on state `(has, P, r)`:
eliminates column `j` using `P j` if pivot `j` is present, or normalizes and installs `r` at pivot
`j` if `r j ≠ 0`. -/
noncomputable def sweepStep {F : Type*} [Field F] {N : ℕ} (j : Fin N)
    (st : (Fin N → Bool) × (Fin N → Fin N → F) × (Fin N → F)) :
    (Fin N → Bool) × (Fin N → Fin N → F) × (Fin N → F) := by
  classical
  exact
    let has := st.1; let P := st.2.1; let r := st.2.2
    if has j = true then (has, P, r - r j • P j)
    else if r j ≠ 0 then (Function.update has j true, Function.update P j ((r j)⁻¹ • r), 0)
    else (has, P, r)

/-- Evaluation of `sweepStep j` when pivot `j` is already active (`has j = true`). -/
theorem sweepStep_of_has {F : Type*} [Field F] {N : ℕ} (j : Fin N)
    {has : Fin N → Bool} (P : Fin N → Fin N → F) (r : Fin N → F) (hj : has j = true) :
    sweepStep j (has, P, r) = (has, P, r - r j • P j) := by
  classical simp [sweepStep, hj]

/-- Evaluation of `sweepStep j` when `has j = false` and `r j ≠ 0`. -/
theorem sweepStep_of_ne_zero {F : Type*} [Field F] {N : ℕ} (j : Fin N)
    {has : Fin N → Bool} (P : Fin N → Fin N → F) {r : Fin N → F}
    (hj : has j = false) (hrj : r j ≠ 0) :
    sweepStep j (has, P, r) =
      (Function.update has j true, Function.update P j ((r j)⁻¹ • r), 0) := by
  classical simp [sweepStep, hj, hrj]

/-- Evaluation of `sweepStep j` when `has j = false` and `r j = 0`. -/
theorem sweepStep_of_eq_zero {F : Type*} [Field F] {N : ℕ} (j : Fin N)
    {has : Fin N → Bool} (P : Fin N → Fin N → F) {r : Fin N → F}
    (hj : has j = false) (hrj : r j = 0) :
    sweepStep j (has, P, r) = (has, P, r) := by
  classical simp [sweepStep, hj, hrj]

private abbrev pivotRange {F : Type*} {N : ℕ} (has : Fin N → Bool) (P : Fin N → Fin N → F) :
    Set (Fin N → F) :=
  Set.range fun i : { i : Fin N // has i = true } ↦ P i.1

/-- `sweepStep j` preserves `IsStaircase` when the incoming vector `r` vanishes strictly before
column `j`. -/
theorem isStaircase_sweepStep {F : Type*} [Field F] {N : ℕ} (j : Fin N)
    {has : Fin N → Bool} {P : Fin N → Fin N → F} {r : Fin N → F}
    (hSt : IsStaircase has P) (hr : ∀ k : Fin N, k.val < j.val → r k = 0) :
    IsStaircase (sweepStep j (has, P, r)).1 (sweepStep j (has, P, r)).2.1 := by
  cases hhj : has j
  · by_cases hrj : r j = 0
    · rw [sweepStep_of_eq_zero j P hhj hrj]; exact hSt
    · rw [sweepStep_of_ne_zero j P hhj hrj]
      refine ⟨fun i k hi hki ↦ ?_, fun i hi ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij; simp [hr k hki]
        · simp only [Function.update_of_ne hij] at hi ⊢; exact hSt.1 i k hi hki
      · by_cases hij : i = j
        · subst hij; simp [inv_mul_cancel₀ hrj]
        · simp only [Function.update_of_ne hij] at hi ⊢; exact hSt.2 i hi
  · rw [sweepStep_of_has j P r hhj]; exact hSt

/-- After `sweepStep j`, the residual vector vanishes on all columns `k ≤ j`. -/
theorem sweepStep_zero_le {F : Type*} [Field F] {N : ℕ} (j : Fin N)
    {has : Fin N → Bool} {P : Fin N → Fin N → F} {r : Fin N → F}
    (hSt : IsStaircase has P) (hr : ∀ k : Fin N, k.val < j.val → r k = 0) :
    ∀ k : Fin N, k.val ≤ j.val → (sweepStep j (has, P, r)).2.2 k = 0 := by
  intro k hkj
  cases hhj : has j
  · by_cases hrj : r j = 0
    · rw [sweepStep_of_eq_zero j P hhj hrj]
      rcases Nat.lt_or_eq_of_le hkj with hlt | heq
      · exact hr k hlt
      · exact Fin.ext heq ▸ hrj
    · rw [sweepStep_of_ne_zero j P hhj hrj]; rfl
  · rw [sweepStep_of_has j P r hhj]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases Nat.lt_or_eq_of_le hkj with hlt | heq
    · rw [hr k hlt, hSt.1 j k hhj hlt, mul_zero, sub_zero]
    · obtain rfl : k = j := Fin.ext heq
      rw [hSt.2 k hhj, mul_one, sub_self]

/-- `sweepStep j` preserves the `F`-span of the active pivot rows and the residual row. -/
theorem span_sweepStep {F : Type*} [Field F] {N : ℕ} (j : Fin N)
    {has : Fin N → Bool} {P : Fin N → Fin N → F} {r : Fin N → F} :
    Submodule.span F
        ((Set.range fun i : { i : Fin N // (sweepStep j (has, P, r)).1 i = true } ↦
            (sweepStep j (has, P, r)).2.1 i.1) ∪
          {(sweepStep j (has, P, r)).2.2}) =
      Submodule.span F
        ((Set.range fun i : { i : Fin N // has i = true } ↦ P i.1) ∪ {r}) := by
  cases hhj : has j
  · by_cases hrj : r j = 0
    · rw [sweepStep_of_eq_zero j P hhj hrj]
    · rw [sweepStep_of_ne_zero j P hhj hrj]
      dsimp only
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro v (⟨⟨i, hi⟩, rfl⟩ | hv)
        · by_cases hij : i = j
          · subst hij; simp only [Function.update_self]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_union_right _ rfl))
          · simp only [Function.update_of_ne hij] at hi ⊢
            exact Submodule.subset_span (Set.mem_union_left _ ⟨⟨i, hi⟩, rfl⟩)
        · obtain rfl : v = 0 := Set.mem_singleton_iff.mp hv
          exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro v (⟨⟨i, hi⟩, rfl⟩ | hv)
        · have hij : i ≠ j := fun heq ↦ Bool.false_ne_true (hhj.symm.trans (heq ▸ hi))
          have hi' : Function.update has j true i = true := by simpa [hij] using hi
          have hmem : P i ∈
              pivotRange (Function.update has j true) (Function.update P j ((r j)⁻¹ • r)) :=
            ⟨⟨i, hi'⟩, Function.update_of_ne hij _ P⟩
          exact Submodule.subset_span (Set.mem_union_left _ hmem)
        · rw [Set.mem_singleton_iff.mp hv]
          have hj' : Function.update has j true j = true := Function.update_self j true has
          have hmem : (r j)⁻¹ • r ∈
              pivotRange (Function.update has j true) (Function.update P j ((r j)⁻¹ • r)) :=
            ⟨⟨j, hj'⟩, Function.update_self j ((r j)⁻¹ • r) P⟩
          have hsm := Submodule.smul_mem
            (Submodule.span F
              (pivotRange (Function.update has j true) (Function.update P j ((r j)⁻¹ • r)) ∪ {0}))
            (r j) (Submodule.subset_span (Set.mem_union_left _ hmem))
          rwa [smul_inv_smul₀ hrj r] at hsm
  · rw [sweepStep_of_has j P r hhj]
    dsimp only
    have hPj : P j ∈ pivotRange has P := ⟨⟨j, hhj⟩, rfl⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v (hv | hv)
      · exact Submodule.subset_span (Set.mem_union_left _ hv)
      · obtain rfl : v = r - r j • P j := Set.mem_singleton_iff.mp hv
        exact sub_mem (Submodule.subset_span (Set.mem_union_right _ rfl))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_union_left _ hPj)))
    · rw [Submodule.span_le]
      rintro v (hv | hv)
      · exact Submodule.subset_span (Set.mem_union_left _ hv)
      · rw [Set.mem_singleton_iff.mp hv]
        have hadd := add_mem
          (Submodule.subset_span (R := F)
            (Set.mem_union_right (pivotRange has P) (Set.mem_singleton (r - r j • P j))))
          (Submodule.smul_mem _ (r j) (Submodule.subset_span (Set.mem_union_left _ hPj)))
        rwa [sub_add_cancel] at hadd

private noncomputable def sweepPrefix {F : Type*} [Field F] {N : ℕ}
    (st : (Fin N → Bool) × (Fin N → Fin N → F)) (r₀ : Fin N → F) (k : ℕ) (hk : k ≤ N) :
    (Fin N → Bool) × (Fin N → Fin N → F) × (Fin N → F) :=
  Fin.foldl k (fun s (j : Fin k) ↦ sweepStep ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ s)
    (st.1, st.2, r₀)

private lemma sweepPrefix_invariants {F : Type*} [Field F] {N : ℕ}
    (st : (Fin N → Bool) × (Fin N → Fin N → F)) (r₀ : Fin N → F)
    (hSt : IsStaircase st.1 st.2) (k : ℕ) (hk : k ≤ N) :
    let res := sweepPrefix st r₀ k hk
    IsStaircase res.1 res.2.1 ∧
      (∀ idx : Fin N, idx.val < k → res.2.2 idx = 0) ∧
      Submodule.span F (pivotRange res.1 res.2.1 ∪ {res.2.2}) =
        Submodule.span F (pivotRange st.1 st.2 ∪ {r₀}) := by
  induction k with
  | zero => exact ⟨hSt, fun _ hlt ↦ absurd hlt (Nat.not_lt_zero _), rfl⟩
  | succ k ih =>
    obtain ⟨hSt_k, hr_k, hsp_k⟩ := ih (Nat.le_of_succ_le hk)
    have hstep : sweepPrefix st r₀ (k + 1) hk =
        sweepStep ⟨k, hk⟩ (sweepPrefix st r₀ k (Nat.le_of_succ_le hk)) := by
      simp [sweepPrefix, Fin.foldl_succ_last]
    rw [hstep]
    exact ⟨isStaircase_sweepStep ⟨k, hk⟩ hSt_k hr_k,
      fun idx hlt ↦ sweepStep_zero_le ⟨k, hk⟩ hSt_k hr_k idx (Nat.lt_succ_iff.mp hlt),
      (span_sweepStep ⟨k, hk⟩).trans hsp_k⟩

/-- Inserts a row vector `r₀ : Fin N → F` into a staircase table `st = (has, P)` by sweeping
`sweepStep` across all `N` columns. -/
noncomputable def insertRow {F : Type*} [Field F] {N : ℕ}
    (st : (Fin N → Bool) × (Fin N → Fin N → F)) (r₀ : Fin N → F) :
    (Fin N → Bool) × (Fin N → Fin N → F) :=
  let res := Fin.foldl N (fun s j ↦ sweepStep j s) (st.1, st.2, r₀)
  (res.1, res.2.1)

/-- Definitional unfolding of `insertRow`. -/
theorem insertRow_def {F : Type*} [Field F] {N : ℕ}
    (st : (Fin N → Bool) × (Fin N → Fin N → F)) (r₀ : Fin N → F) :
    insertRow st r₀ =
      let res := Fin.foldl N (fun s j ↦ sweepStep j s) (st.1, st.2, r₀)
      (res.1, res.2.1) := by rfl

/-- `insertRow` preserves the `IsStaircase` invariant. -/
theorem isStaircase_insertRow {F : Type*} [Field F] {N : ℕ}
    {st : (Fin N → Bool) × (Fin N → Fin N → F)} (r₀ : Fin N → F)
    (hSt : IsStaircase st.1 st.2) :
    IsStaircase (insertRow st r₀).1 (insertRow st r₀).2 :=
  (sweepPrefix_invariants st r₀ hSt N le_rfl).1

/-- `insertRow st r₀` updates the active pivot span by adjoining `r₀`. -/
theorem span_insertRow {F : Type*} [Field F] {N : ℕ}
    {st : (Fin N → Bool) × (Fin N → Fin N → F)} (r₀ : Fin N → F)
    (hSt : IsStaircase st.1 st.2) :
    Submodule.span F
        (Set.range fun i : { i : Fin N // (insertRow st r₀).1 i = true } ↦
          (insertRow st r₀).2 i.1) =
      Submodule.span F
        ((Set.range fun i : { i : Fin N // st.1 i = true } ↦ st.2 i.1) ∪ {r₀}) := by
  obtain ⟨_, hr_zero, hsp⟩ := sweepPrefix_invariants st r₀ hSt N le_rfl
  have hres0 : (sweepPrefix st r₀ N le_rfl).2.2 = 0 := funext fun idx ↦ hr_zero idx idx.isLt
  have heq : (sweepPrefix st r₀ N le_rfl).1 = (insertRow st r₀).1 ∧
      (sweepPrefix st r₀ N le_rfl).2.1 = (insertRow st r₀).2 := ⟨rfl, rfl⟩
  rw [hres0, heq.1, heq.2, Set.union_singleton, Submodule.span_insert_zero] at hsp
  exact hsp

/-- Streaming Gaussian elimination over all `m` rows of `M : Matrix (Fin m) (Fin N) F` starting
from the empty staircase table. -/
noncomputable def insertAllRows {F : Type*} [Field F] {m N : ℕ}
    (M : Matrix (Fin m) (Fin N) F) : (Fin N → Bool) × (Fin N → Fin N → F) :=
  Fin.foldl m (fun st i ↦ insertRow st (M i)) (fun _ ↦ false, 0)

/-- Definitional unfolding of `insertAllRows`. -/
theorem insertAllRows_def {F : Type*} [Field F] {m N : ℕ} (M : Matrix (Fin m) (Fin N) F) :
    insertAllRows M = Fin.foldl m (fun st i ↦ insertRow st (M i)) (fun _ ↦ false, 0) := by rfl

private noncomputable def insertRowsPrefix {F : Type*} [Field F] {m N : ℕ}
    (M : Matrix (Fin m) (Fin N) F) (k : ℕ) (hk : k ≤ m) :
    (Fin N → Bool) × (Fin N → Fin N → F) :=
  Fin.foldl k (fun st (i : Fin k) ↦ insertRow st (M.row ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩))
    (fun _ ↦ false, 0)

private lemma insertRowsPrefix_invariants {F : Type*} [Field F] {m N : ℕ}
    (M : Matrix (Fin m) (Fin N) F) (k : ℕ) (hk : k ≤ m) :
    let st := insertRowsPrefix M k hk
    IsStaircase st.1 st.2 ∧
      Submodule.span F (pivotRange st.1 st.2) =
        Submodule.span F { v : Fin N → F |
          ∃ (i : ℕ) (hi : i < k), M.row ⟨i, Nat.lt_of_lt_of_le hi hk⟩ = v } := by
  induction k with
  | zero =>
    refine ⟨isStaircase_empty, ?_⟩
    dsimp only [insertRowsPrefix, Fin.foldl_zero]
    have hemp1 : pivotRange (fun _ : Fin N ↦ false) (0 : Fin N → Fin N → F) = ∅ := by ext v; simp
    have hemp2 : { v : Fin N → F |
        ∃ (i : ℕ) (hi : i < 0), M.row ⟨i, Nat.lt_of_lt_of_le hi hk⟩ = v } = ∅ := by ext v; simp
    rw [hemp1, hemp2]
  | succ k ih =>
    obtain ⟨hSt_k, hsp_k⟩ := ih (Nat.le_of_succ_le hk)
    have hstep : insertRowsPrefix M (k + 1) hk =
        insertRow (insertRowsPrefix M k (Nat.le_of_succ_le hk)) (M.row ⟨k, hk⟩) := by
      simp [insertRowsPrefix, Fin.foldl_succ_last]
    dsimp only
    rw [hstep]
    refine ⟨isStaircase_insertRow (M.row ⟨k, hk⟩) hSt_k, ?_⟩
    rw [span_insertRow (M.row ⟨k, hk⟩) hSt_k, Submodule.span_union, hsp_k, ← Submodule.span_union]
    congr 1; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, rfl⟩
      · exact Or.inr rfl

/-- `insertAllRows M` satisfies the `IsStaircase` invariant. -/
theorem isStaircase_insertAllRows {F : Type*} [Field F] {m N : ℕ}
    (M : Matrix (Fin m) (Fin N) F) :
    IsStaircase (insertAllRows M).1 (insertAllRows M).2 :=
  (insertRowsPrefix_invariants M m le_rfl).1

/-- The active pivot rows of `insertAllRows M` span the row space of `M`. -/
theorem span_insertAllRows {F : Type*} [Field F] {m N : ℕ}
    (M : Matrix (Fin m) (Fin N) F) :
    Submodule.span F
        (Set.range fun i : { i : Fin N // (insertAllRows M).1 i = true } ↦
          (insertAllRows M).2 i.1) =
      Submodule.span F (Set.range M.row) := by
  have hsp := (insertRowsPrefix_invariants M m le_rfl).2
  have heq : insertRowsPrefix M m le_rfl = insertAllRows M := rfl
  rw [heq] at hsp
  refine hsp.trans ?_
  congr 1; ext v
  exact ⟨fun ⟨i, hi, hv⟩ ↦ ⟨⟨i, hi⟩, hv⟩, fun ⟨idx, hv⟩ ↦ ⟨idx.val, idx.isLt, hv⟩⟩

/-- The number of active pivots returned by `insertAllRows M` equals `M.rank`. -/
theorem card_pivots_insertAllRows_eq_rank {F : Type*} [Field F] {m N : ℕ}
    (M : Matrix (Fin m) (Fin N) F) :
    (Finset.univ.filter (fun j : Fin N ↦ (insertAllRows M).1 j = true)).card = M.rank := by
  rw [← finrank_span_of_isStaircase (isStaircase_insertAllRows M), span_insertAllRows,
    Matrix.rank_eq_finrank_span_row]

/-! ### Part 2: One-hot finite-field arithmetic and Boolean circuit synthesis -/

/-- One-hot Boolean encoding of an element `x : F` as `fun a ↦ decide (x = a)`. -/
noncomputable def oneHot {F : Type*} (x : F) : F → Bool :=
  fun a ↦ by classical exact decide (x = a)

/-- Definitional unfolding of `oneHot`. -/
theorem oneHot_def {F : Type*} (x : F) :
    oneHot x = fun a ↦ @decide (x = a) (Classical.propDecidable _) := by rfl

/-- Coordinate `a` of `oneHot x` is `true` iff `x = a`. -/
@[simp] theorem oneHot_apply_eq_true {F : Type*} (x a : F) :
    oneHot x a = true ↔ x = a := by classical simp [oneHot]

/-- Coordinate `a` of `oneHot x` is `false` iff `x ≠ a`. -/
@[simp] theorem oneHot_apply_eq_false {F : Type*} (x a : F) :
    oneHot x a = false ↔ x ≠ a := by classical simp [oneHot]

/-- Negation in `F` permutes `oneHot` coordinates via `a ↦ -a` with zero gates. -/
theorem oneHot_neg {F : Type*} [AddGroup F] (x a : F) :
    oneHot (-x) a = oneHot x (-a) := by
  rw [Bool.eq_iff_iff, oneHot_apply_eq_true, oneHot_apply_eq_true, neg_eq_iff_eq_neg]

/-- Field inversion on `F` permutes `oneHot` coordinates via `a ↦ a⁻¹` (including `0⁻¹ = 0`) with
zero gates. -/
theorem oneHot_inv {F : Type*} [Field F] (x a : F) :
    oneHot x⁻¹ a = oneHot x a⁻¹ := by
  rw [Bool.eq_iff_iff, oneHot_apply_eq_true, oneHot_apply_eq_true, inv_eq_iff_eq_inv]

private lemma hasCircuitSize_var {α : Type*} (x : α) :
    HasCircuitSize (fun v : α → Bool ↦ v x) 0 :=
  hasCircuitSize_iff.mpr ⟨Circuit.var x, by simp, Circuit.computes_iff.mpr fun _ ↦ by simp⟩

private lemma hasCircuitSize_not_var {α : Type*} (x : α) :
    HasCircuitSize (fun v : α → Bool ↦ !v x) 1 :=
  hasCircuitSize_iff.mpr ⟨(Circuit.var x).compl, by simp,
    Circuit.computes_iff.mpr fun _ ↦ by simp [Bool.compl_eq_bnot]⟩

private lemma hasCircuitSize_and_vars {α : Type*} (x y : α) :
    HasCircuitSize (fun v : α → Bool ↦ v x && v y) 1 :=
  hasCircuitSize_iff.mpr ⟨(Circuit.var x).inf (Circuit.var y), by simp,
    Circuit.computes_iff.mpr fun _ ↦ by simp⟩

private lemma hasCircuitSize_congr {α : Type*} {f₁ f₂ : (α → Bool) → Bool} {s : ℕ}
    (h : HasCircuitSize f₁ s) (heq : ∀ v, f₁ v = f₂ v) : HasCircuitSize f₂ s := by
  rcases hasCircuitSize_iff.mp h with ⟨C, hs, hc⟩
  exact hasCircuitSize_iff.mpr ⟨C, hs,
    Circuit.computes_iff.mpr fun v ↦ (Circuit.computes_iff.mp hc v).trans (heq v)⟩

private def fieldAddOp {F : Type*} [AddCommGroup F] [Fintype F]
    (v : F ⊕ F → Bool) (c : F) : Bool :=
  decide (∃ a ∈ (Finset.univ : Finset F), (v (.inl a) && v (.inr (c - a))) = true)

private lemma fieldAddOp_oneHot {F : Type*} [AddCommGroup F] [Fintype F] (x y : F) :
    fieldAddOp (Sum.elim (oneHot x) (oneHot y)) = oneHot (x + y) := by
  ext c
  rw [fieldAddOp, Bool.eq_iff_iff, decide_eq_true_eq, oneHot_apply_eq_true]
  simp only [Finset.mem_univ, Sum.elim_inl, Sum.elim_inr, Bool.and_eq_true, oneHot_apply_eq_true,
    true_and]
  exact ⟨fun ⟨a, hxa, hyc⟩ ↦ by subst hxa; rw [hyc, add_sub_cancel],
    fun hxy ↦ ⟨x, rfl, by rw [← hxy, add_sub_cancel_left]⟩⟩

private lemma hasMultiCircuitSize_fieldAddOp {F : Type*} [AddCommGroup F] [Fintype F] :
    HasMultiCircuitSize (fieldAddOp (F := F)) (2 * (Fintype.card F) ^ 2) := by
  have hcoord : ∀ c : F, HasCircuitSize (fun v : F ⊕ F → Bool ↦ fieldAddOp v c)
      (2 * Fintype.card F) := fun c ↦
    (hasCircuitSize_finset_any (Finset.univ : Finset F) (b := 1)
      (g := fun a (v : F ⊕ F → Bool) ↦ v (.inl a) && v (.inr (c - a)))
      (fun a _ ↦ hasCircuitSize_and_vars (α := F ⊕ F) (.inl a) (.inr (c - a)))).mono
      (by rw [Finset.card_univ]; omega)
  exact (HasMultiCircuitSize.pi_single hcoord).mono (by ring_nf; omega)

private def fieldSubOp {F : Type*} [AddCommGroup F] [Fintype F]
    (v : F ⊕ F → Bool) : F → Bool :=
  fieldAddOp (fun w ↦ v (Sum.map id Neg.neg w))

private lemma fieldSubOp_oneHot {F : Type*} [AddCommGroup F] [Fintype F] (x y : F) :
    fieldSubOp (Sum.elim (oneHot x) (oneHot y)) = oneHot (x - y) := by
  have hneg : (fun w : F ⊕ F ↦ (Sum.elim (oneHot x) (oneHot y)) (Sum.map id Neg.neg w)) =
      Sum.elim (oneHot x) (oneHot (-y)) := by ext (a | a) <;> [rfl; simp [oneHot_neg]]
  rw [fieldSubOp, hneg, fieldAddOp_oneHot, sub_eq_add_neg]

private lemma hasMultiCircuitSize_fieldSubOp {F : Type*} [AddCommGroup F] [Fintype F] :
    HasMultiCircuitSize (fieldSubOp (F := F)) (2 * (Fintype.card F) ^ 2) := by
  refine (((HasMultiCircuitSize.relabel (B := Bool)
    (Sum.map (id : F → F) (Neg.neg : F → F))).comp hasMultiCircuitSize_fieldAddOp).mono ?_).congr
    fun _ ↦ rfl
  omega

private noncomputable def mulPairs {F : Type*} [Mul F] [Fintype F] (c : F) : Finset (F × F) := by
  classical exact (Finset.univ : Finset (F × F)).filter (fun ab ↦ ab.1 * ab.2 = c)

private noncomputable def fieldMulOp {F : Type*} [Mul F] [Fintype F]
    (v : F ⊕ F → Bool) (c : F) : Bool :=
  decide (∃ ab ∈ mulPairs c, (v (.inl ab.1) && v (.inr ab.2)) = true)

private lemma fieldMulOp_oneHot {F : Type*} [Mul F] [Fintype F] (x y : F) :
    fieldMulOp (Sum.elim (oneHot x) (oneHot y)) = oneHot (x * y) := by
  classical
  ext c
  rw [fieldMulOp, Bool.eq_iff_iff, decide_eq_true_eq, oneHot_apply_eq_true]
  simp only [mulPairs, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl, Sum.elim_inr,
    Bool.and_eq_true, oneHot_apply_eq_true]
  exact ⟨fun ⟨⟨a, b⟩, hab, hxa, hyb⟩ ↦ by subst hxa; subst hyb; exact hab,
    fun hxy ↦ ⟨(x, y), hxy, rfl, rfl⟩⟩

private lemma hasMultiCircuitSize_fieldMulOp {F : Type*} [Mul F] [Fintype F] :
    HasMultiCircuitSize (fieldMulOp (F := F)) (2 * (Fintype.card F) ^ 3) := by
  have hcoord : ∀ c : F, HasCircuitSize (fun v : F ⊕ F → Bool ↦ fieldMulOp v c)
      (2 * (Fintype.card F) ^ 2) := by
    intro c
    have hany := hasCircuitSize_finset_any (mulPairs c) (b := 1)
      (g := fun ab (v : F ⊕ F → Bool) ↦ v (.inl ab.1) && v (.inr ab.2))
      (fun ab _ ↦ hasCircuitSize_and_vars (α := F ⊕ F) (.inl ab.1) (.inr ab.2))
    have hcard : (mulPairs c).card ≤ (Fintype.card F) ^ 2 := by
      classical
      calc (mulPairs c).card ≤ (Finset.univ : Finset (F × F)).card := Finset.card_filter_le _ _
        _ = (Fintype.card F) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
    exact hany.mono (by omega)
  exact (HasMultiCircuitSize.pi_single hcoord).mono (by ring_nf; omega)

/-! ### Part 3: Circuit synthesis for streaming Gaussian elimination -/

private abbrev TableWire (F : Type*) (N : ℕ) : Type _ := Fin N ⊕ (Fin N × Fin N × F)
private abbrev SweepWire (F : Type*) (N : ℕ) : Type _ := TableWire F N ⊕ (Fin N × F)

private noncomputable def encodeVec {F : Type*} {N : ℕ} (r : Fin N → F) : Fin N × F → Bool :=
  fun ka ↦ oneHot (r ka.1) ka.2

private noncomputable def encodeTable {F : Type*} {N : ℕ}
    (st : (Fin N → Bool) × (Fin N → Fin N → F)) : TableWire F N → Bool :=
  Sum.elim st.1 (fun ika ↦ oneHot (st.2 ika.1 ika.2.1) ika.2.2)

private noncomputable def encodeSweep {F : Type*} {N : ℕ}
    (s : (Fin N → Bool) × (Fin N → Fin N → F) × (Fin N → F)) : SweepWire F N → Bool :=
  Sum.elim (encodeTable (s.1, s.2.1)) (encodeVec s.2.2)

private noncomputable def branch1Op {F : Type*} [Field F] [Fintype F] {N : ℕ} (j : Fin N)
    (v : SweepWire F N → Bool) : SweepWire F N → Bool :=
  Sum.elim (fun w ↦ v (.inl w)) fun ka ↦
    fieldSubOp (Sum.elim (fun a ↦ v (.inr (ka.1, a)))
      (fieldMulOp (Sum.elim (fun a ↦ v (.inr (j, a)))
        (fun a ↦ v (.inl (.inr (j, ka.1, a))))))) ka.2

private lemma branch1Op_encodeSweep {F : Type*} [Field F] [Fintype F] {N : ℕ} (j : Fin N)
    (has : Fin N → Bool) (P : Fin N → Fin N → F) (r : Fin N → F) :
    branch1Op j (encodeSweep (has, P, r)) = encodeSweep (has, P, r - r j • P j) := by
  ext (w | ⟨k, a⟩)
  · rfl
  · dsimp only [branch1Op, encodeSweep, encodeTable, encodeVec, Sum.elim_inr, Sum.elim_inl]
    rw [fieldMulOp_oneHot, fieldSubOp_oneHot]; rfl

private lemma hasMultiCircuitSize_branch1Op {F : Type*} [Field F] [Fintype F] {N : ℕ}
    (j : Fin N) :
    HasMultiCircuitSize (branch1Op (F := F) (N := N) j)
      (N * (2 * (Fintype.card F) ^ 3 + 2 * (Fintype.card F) ^ 2)) := by
  have hcoord : ∀ k : Fin N, HasMultiCircuitSize
      (fun (v : SweepWire F N → Bool) (a : F) ↦
        fieldSubOp (Sum.elim (fun b ↦ v (.inr (k, b)))
          (fieldMulOp (Sum.elim (fun b ↦ v (.inr (j, b)))
            (fun b ↦ v (.inl (.inr (j, k, b))))))) a)
      (2 * (Fintype.card F) ^ 3 + 2 * (Fintype.card F) ^ 2) := by
    intro k
    let selMul : F ⊕ F → SweepWire F N :=
      Sum.elim (fun b ↦ .inr (j, b)) (fun b ↦ .inl (.inr (j, k, b)))
    have hmul : HasMultiCircuitSize
        (fun v : SweepWire F N → Bool ↦
          fieldMulOp (Sum.elim (fun b ↦ v (.inr (j, b)))
            (fun b ↦ v (.inl (.inr (j, k, b))))))
        (2 * (Fintype.card F) ^ 3) := by
      refine (((HasMultiCircuitSize.relabel (B := Bool) selMul).comp
        hasMultiCircuitSize_fieldMulOp).mono (by omega)).congr fun v ↦ ?_
      congr 1; ext (b | b) <;> rfl
    have hrk := HasMultiCircuitSize.relabel (B := Bool)
      (fun b : F ↦ (Sum.inr (k, b) : SweepWire F N))
    exact (((hrk.pair hmul).comp hasMultiCircuitSize_fieldSubOp).mono
      (by omega)).congr fun _ ↦ rfl
  have hvec := HasMultiCircuitSize.pi_fun hcoord
  rw [Fintype.card_fin] at hvec
  have htbl := HasMultiCircuitSize.relabel (B := Bool)
    (fun w : TableWire F N ↦ (Sum.inl w : SweepWire F N))
  exact ((htbl.pair hvec).mono (by omega)).congr fun _ ↦ rfl

private noncomputable def branch2Op {F : Type*} [Field F] [Fintype F] {N : ℕ} (j : Fin N)
    (v : SweepWire F N → Bool) : SweepWire F N → Bool :=
  let has' : Fin N → Bool := fun i ↦
    match (if i = j then Sum.inl true else Sum.inr (Sum.inl (Sum.inl i))) with
    | .inl b => b | .inr x => v x
  let scaled : Fin N × F → Bool := fun ka ↦
    fieldMulOp (Sum.elim (fun a ↦ v (.inr (j, a⁻¹))) (fun a ↦ v (.inr (ka.1, a)))) ka.2
  let P' : Fin N × Fin N × F → Bool := fun ika ↦
    Sum.elim v scaled
      (if ika.1 = j then .inr (ika.2.1, ika.2.2) else .inl (.inl (.inr ika)))
  Sum.elim (Sum.elim has' P') (encodeVec (0 : Fin N → F))

private lemma branch2Op_encodeSweep {F : Type*} [Field F] [Fintype F] {N : ℕ} (j : Fin N)
    (has : Fin N → Bool) (P : Fin N → Fin N → F) (r : Fin N → F) :
    branch2Op j (encodeSweep (has, P, r)) =
      encodeSweep (Function.update has j true, Function.update P j ((r j)⁻¹ • r), 0) := by
  ext ((i | ⟨i, k, a⟩) | ⟨k, a⟩)
  · dsimp only [branch2Op, encodeSweep, encodeTable, Sum.elim_inl]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · dsimp only [branch2Op, encodeSweep, encodeTable, encodeVec, Sum.elim_inl, Sum.elim_inr]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Sum.elim_inr, Function.update_self]
      have hinv : (fun b : F ↦ oneHot (r i) b⁻¹) = oneHot (r i)⁻¹ :=
        funext fun b ↦ (oneHot_inv (r i) b).symm
      rw [hinv, fieldMulOp_oneHot]; rfl
    · simp [hij]
  · rfl

private lemma hasMultiCircuitSize_branch2Op {F : Type*} [Field F] [Fintype F] {N : ℕ}
    (j : Fin N) :
    HasMultiCircuitSize (branch2Op (F := F) (N := N) j) (N * (2 * (Fintype.card F) ^ 3)) := by
  have hhas := HasMultiCircuitSize.of_wire_bool (α := SweepWire F N)
    (fun i : Fin N ↦ if i = j then Sum.inl true else Sum.inr (Sum.inl (Sum.inl i)))
  have hscale_k : ∀ k : Fin N, HasMultiCircuitSize
      (fun (v : SweepWire F N → Bool) (a : F) ↦
        fieldMulOp (Sum.elim (fun b ↦ v (.inr (j, b⁻¹))) (fun b ↦ v (.inr (k, b)))) a)
      (2 * (Fintype.card F) ^ 3) := by
    intro k
    refine (((HasMultiCircuitSize.relabel (B := Bool)
        (Sum.elim (fun b : F ↦ (Sum.inr (j, b⁻¹) : SweepWire F N))
          (fun b : F ↦ .inr (k, b)))).comp hasMultiCircuitSize_fieldMulOp).mono
      (by omega)).congr fun v ↦ ?_
    congr 1; ext (b | b) <;> rfl
  have hscaled := HasMultiCircuitSize.pi_fun hscale_k
  rw [Fintype.card_fin] at hscaled
  let routeP : Fin N × Fin N × F → SweepWire F N ⊕ (Fin N × F) := fun ika ↦
    if ika.1 = j then .inr (ika.2.1, ika.2.2) else .inl (.inl (.inr ika))
  have hP := ((HasMultiCircuitSize.id (α := SweepWire F N) (B := Bool)).pair hscaled).comp
    (HasMultiCircuitSize.relabel (B := Bool) routeP)
  have hzero := HasMultiCircuitSize.const_bool (α := SweepWire F N) (encodeVec (0 : Fin N → F))
  exact (((hhas.pair hP).pair hzero).mono (by omega)).congr fun _ ↦ by
    ext ((i | ⟨i, k, a⟩) | ⟨k, a⟩)
    · dsimp only [branch2Op, Sum.elim_inl]; split_ifs <;> rfl
    · dsimp only [branch2Op, routeP, Sum.elim_inl, Sum.elim_inr]
    · rfl

private def sweepStepCost (N q : ℕ) : ℕ :=
  N * (2 * q ^ 3 + 2 * q ^ 2) +
    (1 + N * (2 * q ^ 3) + 4 * (N + N * (N * q) + N * q)) +
    4 * (N + N * (N * q) + N * q)

private noncomputable def sweepStepOp {F : Type*} [Field F] [Fintype F] {N : ℕ} (j : Fin N)
    (v : SweepWire F N → Bool) (w : SweepWire F N) : Bool :=
  bif v (.inl (.inl j)) then branch1Op j v w
  else bif !v (.inr (j, 0)) then branch2Op j v w else v w

private lemma sweepStepOp_encodeSweep {F : Type*} [Field F] [Fintype F] {N : ℕ} (j : Fin N)
    (s : (Fin N → Bool) × (Fin N → Fin N → F) × (Fin N → F)) :
    sweepStepOp j (encodeSweep s) = encodeSweep (sweepStep j s) := by
  rcases s with ⟨has, P, r⟩
  ext w; dsimp only [sweepStepOp]
  have hhas : encodeSweep (has, P, r) (.inl (.inl j)) = has j := rfl
  rw [hhas]
  cases hhj : has j
  · by_cases hrj : r j = 0
    · have hr0 : encodeSweep (has, P, r) (.inr (j, 0)) = true :=
        (oneHot_apply_eq_true (r j) 0).mpr hrj
      rw [hr0, sweepStep_of_eq_zero j P hhj hrj]; rfl
    · have hr0 : encodeSweep (has, P, r) (.inr (j, 0)) = false :=
        (oneHot_apply_eq_false (r j) 0).mpr hrj
      rw [hr0, sweepStep_of_ne_zero j P hhj hrj]
      exact congrFun (branch2Op_encodeSweep j has P r) w
  · rw [sweepStep_of_has j P r hhj]; exact congrFun (branch1Op_encodeSweep j has P r) w

private lemma hasMultiCircuitSize_sweepStepOp {F : Type*} [Field F] [Fintype F] {N : ℕ}
    (j : Fin N) :
    HasMultiCircuitSize (sweepStepOp (F := F) (N := N) j) (sweepStepCost N (Fintype.card F)) := by
  have hinner := HasMultiCircuitSize.mux_bool
    (hasCircuitSize_not_var (.inr (j, (0 : F)) : SweepWire F N))
    (hasMultiCircuitSize_branch2Op j)
    (HasMultiCircuitSize.id (α := SweepWire F N) (B := Bool))
  have houter := HasMultiCircuitSize.mux_bool
    (hasCircuitSize_var (.inl (.inl j) : SweepWire F N))
    (hasMultiCircuitSize_branch1Op j) hinner
  refine (houter.mono ?_).congr fun _ ↦ rfl
  have hcard : Fintype.card (SweepWire F N) =
      N + N * (N * Fintype.card F) + N * Fintype.card F := by
    simp [SweepWire, TableWire, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [hcard]; dsimp only [sweepStepCost]; omega

private lemma foldl_comm_encode {α β : Type*} (enc : α → β) (n : ℕ)
    (stepA : Fin n → α → α) (stepB : Fin n → β → β)
    (hcomm : ∀ (i : Fin n) (x : α), stepB i (enc x) = enc (stepA i x)) (x₀ : α) :
    Fin.foldl n (fun b i ↦ stepB i b) (enc x₀) =
      enc (Fin.foldl n (fun a i ↦ stepA i a) x₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last,
      ih (fun i ↦ stepA i.castSucc) (fun i ↦ stepB i.castSucc)
        (fun i x ↦ hcomm i.castSucc x), hcomm (Fin.last n)]

private noncomputable def insertRowOp {F : Type*} [Field F] [Fintype F] {N : ℕ}
    (v : SweepWire F N → Bool) : TableWire F N → Bool :=
  fun w ↦ (Fin.foldl N (fun acc j ↦ sweepStepOp j acc) v) (.inl w)

private lemma insertRowOp_encode {F : Type*} [Field F] [Fintype F] {N : ℕ}
    (st : (Fin N → Bool) × (Fin N → Fin N → F)) (r₀ : Fin N → F) :
    insertRowOp (Sum.elim (encodeTable st) (encodeVec r₀)) = encodeTable (insertRow st r₀) := by
  have hfold := foldl_comm_encode (encodeSweep (F := F) (N := N)) N
    (fun j s ↦ sweepStep j s) (fun j v ↦ sweepStepOp j v) sweepStepOp_encodeSweep
    (st.1, st.2, r₀)
  ext w
  change (Fin.foldl N (fun acc j ↦ sweepStepOp j acc) (encodeSweep (st.1, st.2, r₀))) (.inl w) =
    encodeTable (insertRow st r₀) w
  rw [hfold]; rfl

private lemma hasMultiCircuitSize_insertRowOp {F : Type*} [Field F] [Fintype F] {N : ℕ} :
    HasMultiCircuitSize (insertRowOp (F := F) (N := N))
      (N * sweepStepCost N (Fintype.card F)) :=
  (((HasMultiCircuitSize.foldl (n := N)
      (fun j ↦ hasMultiCircuitSize_sweepStepOp (F := F) (N := N) j)).comp
    (HasMultiCircuitSize.relabel (B := Bool)
      (fun w : TableWire F N ↦ (Sum.inl w : SweepWire F N)))).mono (by omega)).congr fun _ ↦ rfl

private noncomputable def bitRowMatrix {F α : Type*} [Field F] {m N : ℕ} (e : α ≃ Fin N)
    (b : (Fin m × α) → Bool) : Matrix (Fin m) (Fin N) F :=
  Matrix.of fun i k ↦ if b (i, e.symm k) = true then 1 else 0

private noncomputable def extractRowOp {F α : Type*} [Field F] {m N : ℕ}
    (e : α ≃ Fin N) (i : Fin m) (b : (Fin m × α) → Bool) : Fin N × F → Bool :=
  fun ka ↦ bif b (i, e.symm ka.1) then oneHot (1 : F) ka.2 else oneHot (0 : F) ka.2

private lemma extractRowOp_eq_encodeVec {F α : Type*} [Field F] {m N : ℕ}
    (e : α ≃ Fin N) (i : Fin m) (b : (Fin m × α) → Bool) :
    extractRowOp (F := F) e i b = encodeVec (bitRowMatrix (F := F) e b i) := by
  ext ⟨k, a⟩
  dsimp only [extractRowOp, encodeVec, bitRowMatrix, Matrix.of_apply]
  cases b (i, e.symm k) <;> rfl

private lemma hasMultiCircuitSize_extractRowOp {F α : Type*} [Field F] [Fintype F] {m N : ℕ}
    (e : α ≃ Fin N) (i : Fin m) :
    HasMultiCircuitSize (extractRowOp (F := F) e i) (4 * N * Fintype.card F) := by
  have hcoord : ∀ k : Fin N, HasMultiCircuitSize
      (fun (b : (Fin m × α) → Bool) (a : F) ↦
        bif b (i, e.symm k) then oneHot (1 : F) a else oneHot (0 : F) a)
      (4 * Fintype.card F) := fun k ↦
    ((HasMultiCircuitSize.mux_bool
      (hasCircuitSize_var (i, e.symm k))
      (HasMultiCircuitSize.const_bool (oneHot (1 : F)))
      (HasMultiCircuitSize.const_bool (oneHot (0 : F)))).mono (by omega)).congr fun _ ↦ rfl
  have hpi := HasMultiCircuitSize.pi_fun hcoord
  rw [Fintype.card_fin] at hpi
  exact (hpi.mono (by ring_nf; omega)).congr fun _ ↦ rfl

private lemma exists_hasMultiCircuitSize_insertRowsPrefix {F α : Type*} [Field F] [Fintype F]
    {m N : ℕ} (e : α ≃ Fin N) (k : ℕ) (hk : k ≤ m) :
    ∃ f : ((Fin m × α) → Bool) → (TableWire F N → Bool),
      HasMultiCircuitSize f
        (k * (N * sweepStepCost N (Fintype.card F) + 4 * N * Fintype.card F)) ∧
        ∀ b, f b = encodeTable (insertRowsPrefix (bitRowMatrix (F := F) e b) k hk) := by
  induction k with
  | zero =>
    exact ⟨fun _ ↦ encodeTable (fun _ ↦ false, (0 : Fin N → Fin N → F)),
      (HasMultiCircuitSize.const_bool _).mono (by omega), fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨fk, hfk_sz, hfk_ev⟩ := ih (Nat.le_of_succ_le hk)
    let fk1 : ((Fin m × α) → Bool) → (TableWire F N → Bool) :=
      fun b ↦ insertRowOp (Sum.elim (fk b) (extractRowOp (F := F) e ⟨k, hk⟩ b))
    refine ⟨fk1, ?_, fun b ↦ ?_⟩
    · have hcomb := (hfk_sz.pair (hasMultiCircuitSize_extractRowOp (F := F) e ⟨k, hk⟩)).comp
        (hasMultiCircuitSize_insertRowOp (F := F) (N := N))
      exact (hcomb.mono (by ring_nf; omega)).congr fun _ ↦ rfl
    · dsimp only [fk1]
      rw [hfk_ev b, extractRowOp_eq_encodeVec, insertRowOp_encode]
      simp [insertRowsPrefix, Fin.foldl_succ_last, Matrix.row]

/-! ### Part 4: One-hot pivot counter and polynomial circuit bound -/

private def natOneHot (N c : ℕ) : Fin (N + 1) → Bool := fun t ↦ decide (c = t.val)

private def shiftOneHot (N : ℕ) (v : Fin (N + 1) → Bool) (t : Fin (N + 1)) : Bool :=
  match (if h : t.val = 0 then Sum.inl false else Sum.inr ⟨t.val - 1, by omega⟩) with
  | .inl b => b | .inr s => v s

private lemma shiftOneHot_natOneHot (N c : ℕ) :
    shiftOneHot N (natOneHot N c) = natOneHot N (c + 1) := by
  ext ⟨t, ht⟩; dsimp only [shiftOneHot, natOneHot]
  by_cases h0 : t = 0
  · subst h0; simp
  · simp only [h0, ↓reduceDIte]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; omega

private lemma exists_hasMultiCircuitSize_countPrefix (N : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ N),
      ∃ f : (Fin N → Bool) → (Fin (N + 1) → Bool),
        HasMultiCircuitSize f (k * (4 * (N + 1))) ∧
          ∀ has : Fin N → Bool, f has =
            natOneHot N
              (((Finset.univ : Finset (Fin k)).filter
                (fun j ↦ has ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ = true)).card) := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨fun _ ↦ natOneHot N 0, (HasMultiCircuitSize.const_bool _).mono (by omega),
      fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨fk, hfk_sz, hfk_ev⟩ := ih (Nat.le_of_succ_le hk)
    let stepMux : (Unit ⊕ Fin (N + 1) → Bool) → (Fin (N + 1) → Bool) :=
      fun w t ↦ bif w (.inl ()) then shiftOneHot N (fun s ↦ w (.inr s)) t else w (.inr t)
    have hstepMux : HasMultiCircuitSize stepMux (4 * (N + 1)) := by
      have hsh : HasMultiCircuitSize
          (fun (w : Unit ⊕ Fin (N + 1) → Bool) (t : Fin (N + 1)) ↦
            shiftOneHot N (fun s ↦ w (.inr s)) t) 0 := by
        refine (HasMultiCircuitSize.of_wire_bool (α := Unit ⊕ Fin (N + 1))
          (fun t : Fin (N + 1) ↦
            if h : t.val = 0 then Sum.inl false
            else Sum.inr (.inr ⟨t.val - 1, by omega⟩))).congr fun w ↦ ?_
        ext t; dsimp only [shiftOneHot]; split_ifs <;> rfl
      have helse := HasMultiCircuitSize.relabel (B := Bool)
        (fun t : Fin (N + 1) ↦ (Sum.inr t : Unit ⊕ Fin (N + 1)))
      have hmux := HasMultiCircuitSize.mux_bool
        (hasCircuitSize_var (Sum.inl () : Unit ⊕ Fin (N + 1))) hsh helse
      exact (hmux.mono (by rw [Fintype.card_fin]; omega)).congr fun _ ↦ rfl
    have hbit := HasMultiCircuitSize.of_hasCircuitSize (hasCircuitSize_var (⟨k, hk⟩ : Fin N))
    have hcomb := (hbit.pair hfk_sz).comp hstepMux
    refine ⟨fun has ↦ stepMux (Sum.elim (fun _ ↦ has ⟨k, hk⟩) (fk has)),
      (hcomb.mono (by ring_nf; omega)).congr fun _ ↦ rfl, fun has ↦ ?_⟩
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    have hcard :
        ((Finset.univ : Finset (Fin (k + 1))).filter
            (fun j ↦ has ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ = true)).card =
          ((Finset.univ : Finset (Fin k)).filter
              (fun j ↦ has ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk'⟩ = true)).card +
            if has ⟨k, hk⟩ = true then 1 else 0 := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]; rfl
    dsimp only [stepMux]
    rw [hcard, hfk_ev has]
    cases hhk : has ⟨k, hk⟩
    · simp
    · simp only [↓reduceIte]; exact shiftOneHot_natOneHot N _

private lemma hasCircuitSize_count_lt (N T : ℕ) :
    HasCircuitSize
      (fun has : Fin N → Bool ↦
        decide ((Finset.univ.filter (fun j : Fin N ↦ has j = true)).card < T))
      ((4 * N + 1) * (N + 1)) := by
  obtain ⟨fN, hfN_sz, hfN_ev⟩ := exists_hasMultiCircuitSize_countPrefix N N le_rfl
  let ST : Finset (Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (N + 1))).filter (fun t ↦ t.val < T)
  have hany := hasCircuitSize_finset_any ST (b := 0)
    (g := fun t (cnt : Fin (N + 1) → Bool) ↦ cnt t) (fun t _ ↦ hasCircuitSize_var t)
  have hST_card : ST.card ≤ N + 1 :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin (N + 1))
  have hany' := hany.mono (t := N + 1) (by omega)
  have hcomp :=
    (hfN_sz.comp (HasMultiCircuitSize.of_hasCircuitSize hany')).hasCircuitSize_apply ()
  refine (hasCircuitSize_congr hcomp fun has ↦ ?_).mono (by ring_nf; omega)
  have hev : fN has =
      natOneHot N ((Finset.univ.filter (fun j : Fin N ↦ has j = true)).card) := hfN_ev has
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, hev]
  set c := (Finset.univ.filter (fun j : Fin N ↦ has j = true)).card
  have hc_le : c ≤ N := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin N)
  refine ⟨fun ⟨t, ht, hct⟩ ↦ ?_, fun hcT ↦
    ⟨⟨c, Nat.lt_succ_of_le hc_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcT⟩,
      decide_eq_true rfl⟩⟩
  have htT : t.val < T := (Finset.mem_filter.mp ht).2
  have hceqt : c = t.val := of_decide_eq_true hct
  omega

/-- Explicit gate-count upper bound `m * (20 * q ^ 7) + 10 * q ^ 4 + 10` for the rank-threshold
distinguisher over a finite field of cardinality `q` on `m` permuted graphs. -/
def distinguisherCircuitBound (m q : ℕ) : ℕ :=
  m * (20 * q ^ 7) + 10 * q ^ 4 + 10

/-- Unapplied definitional unfolding of `distinguisherCircuitBound`. -/
theorem distinguisherCircuitBound_def :
    distinguisherCircuitBound = fun m q ↦ m * (20 * q ^ 7) + 10 * q ^ 4 + 10 := by rfl

/-- Pointwise evaluation of `distinguisherCircuitBound m q`. -/
@[simp] theorem distinguisherCircuitBound_apply (m q : ℕ) :
    distinguisherCircuitBound m q = m * (20 * q ^ 7) + 10 * q ^ 4 + 10 := by rfl

private lemma exact_gate_bound_le (m q : ℕ) (hq : 2 ≤ q) :
    m * (q * q * sweepStepCost (q * q) q + 4 * (q * q) * q) +
        (4 * (q * q) + 1) * (q * q + 1) ≤ distinguisherCircuitBound m q := by
  have h1 : 1 ≤ q := by omega
  have hp27 : q ^ 2 ≤ q ^ 7 := Nat.pow_le_pow_right h1 (by decide)
  have hp6 : 2 * q ^ 6 ≤ q ^ 7 :=
    (Nat.mul_le_mul_right (q ^ 6) hq).trans_eq (by ring)
  have hp5 : 8 * q ^ 5 ≤ 2 * q ^ 7 := by
    have h4 : 4 ≤ q ^ 2 := by simpa using Nat.pow_le_pow_left hq 2
    exact (by ring : 8 * q ^ 5 = 2 * (4 * q ^ 5)).trans_le
      ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (q ^ 5) h4)).trans_eq (by ring))
  have hp4 : 8 * q ^ 4 ≤ q ^ 7 := by
    have h8 : 8 ≤ q ^ 3 := by simpa using Nat.pow_le_pow_left hq 3
    exact (Nat.mul_le_mul_right (q ^ 4) h8).trans_eq (by ring)
  have hp3 : 4 * q ^ 3 ≤ q ^ 7 := by
    have h16 : 16 ≤ q ^ 4 := by simpa using Nat.pow_le_pow_left hq 4
    exact (Nat.mul_le_mul_right (q ^ 3) (by omega : 4 ≤ q ^ 4)).trans_eq (by ring)
  have hrow : q * q * sweepStepCost (q * q) q + 4 * (q * q) * q ≤ 20 * q ^ 7 := by
    have hexp : q * q * sweepStepCost (q * q) q + 4 * (q * q) * q =
        12 * q ^ 7 + 2 * q ^ 6 + 8 * q ^ 5 + 8 * q ^ 4 + 4 * q ^ 3 + q ^ 2 := by
      dsimp only [sweepStepCost]; ring
    rw [hexp]; omega
  have hcnt : (4 * (q * q) + 1) * (q * q + 1) ≤ 10 * q ^ 4 + 10 := by
    have hp24 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right h1 (by decide)
    have hexp : (4 * (q * q) + 1) * (q * q + 1) = 4 * q ^ 4 + 5 * q ^ 2 + 1 := by ring
    rw [hexp]; omega
  have hmrow := Nat.mul_le_mul_left m hrow
  rw [distinguisherCircuitBound_apply]; omega

/-- Over any finite field `F` and sample count `m`, `distinguisherBool` has an explicit De Morgan
Boolean circuit of size at most `distinguisherCircuitBound m (Fintype.card F)`. -/
theorem hasCircuitSize_distinguisherBool {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    HasCircuitSize (distinguisherBool (F := F) (m := m))
      (distinguisherCircuitBound m (Fintype.card F)) := by
  let N := Fintype.card (F × F)
  let e : F × F ≃ Fin N := Fintype.equivFin (F × F)
  obtain ⟨fm, hfm_sz, hfm_ev⟩ :=
    exists_hasMultiCircuitSize_insertRowsPrefix (F := F) (m := m) e m le_rfl
  have hmask : HasMultiCircuitSize
      (fun (b : (Fin m × (F × F)) → Bool) (j : Fin N) ↦ fm b (.inl j))
      (m * (N * sweepStepCost N (Fintype.card F) + 4 * N * Fintype.card F)) :=
    ((hfm_sz.comp (HasMultiCircuitSize.relabel (B := Bool)
      (fun j : Fin N ↦ (Sum.inl j : TableWire F N)))).mono (by omega)).congr fun _ ↦ rfl
  have hcnt := hasCircuitSize_count_lt N (rankThreshold F)
  have htot := (hmask.comp (HasMultiCircuitSize.of_hasCircuitSize hcnt)).hasCircuitSize_apply ()
  refine (hasCircuitSize_congr htot fun b ↦ ?_).mono ?_
  · have hhas_eq : ∀ j : Fin N, fm b (.inl j) =
        (insertAllRows (bitRowMatrix (F := F) e b)).1 j := fun j ↦ congrFun (hfm_ev b) (.inl j)
    change decide ((Finset.univ.filter (fun j : Fin N ↦ fm b (.inl j) = true)).card <
      rankThreshold F) = distinguisherBool b
    simp only [hhas_eq, card_pivots_insertAllRows_eq_rank]
    have hmat : bitRowMatrix (F := F) e b =
        (indicatorMatrix (puzzleToBool.symm b)).submatrix (Equiv.refl (Fin m)) e.symm := by
      ext i k; simp [bitRowMatrix]
    rw [hmat, Matrix.rank_submatrix, Bool.eq_iff_iff, decide_eq_true_eq,
      distinguisherBool_eq_true_iff]
  · rw [show N = Fintype.card F * Fintype.card F from Fintype.card_prod F F]
    exact exact_gate_bound_le m (Fintype.card F) (two_le_card F)

/-- Explicit polynomial `2560 X^114 + 160 X^8 + 10 ∈ ℕ[X]` bounding the De Morgan circuit size of
`distinguisherBool` when `m = λ^100` and `|F| ≤ 2 λ^2`. -/
noncomputable def distinguisherSizePoly : Polynomial ℕ :=
  Polynomial.C 2560 * Polynomial.X ^ 114 + Polynomial.C 160 * Polynomial.X ^ 8 + Polynomial.C 10

/-- Definitional unfolding of `distinguisherSizePoly`. -/
theorem distinguisherSizePoly_def :
    distinguisherSizePoly =
      Polynomial.C 2560 * Polynomial.X ^ 114 +
        Polynomial.C 160 * Polynomial.X ^ 8 + Polynomial.C 10 := by rfl

/-- Evaluating `distinguisherSizePoly` at `lam` yields `2560 * lam ^ 114 + 160 * lam ^ 8 + 10`. -/
@[simp] theorem distinguisherSizePoly_eval (lam : ℕ) :
    distinguisherSizePoly.eval lam = 2560 * lam ^ 114 + 160 * lam ^ 8 + 10 := by
  simp [distinguisherSizePoly_def]

/-- Whenever `|F| ≤ 2 λ^2`, the `m = λ^100` rank-threshold distinguisher `distinguisherBool` has
De Morgan circuit size at most `distinguisherSizePoly.eval λ`. -/
theorem hasCircuitSize_distinguisherBool_poly {F : Type*} [Field F] [Fintype F] (lam : ℕ)
    (hq : Fintype.card F ≤ 2 * lam ^ 2) :
    HasCircuitSize (distinguisherBool (F := F) (m := lam ^ 100))
      (distinguisherSizePoly.eval lam) := by
  refine (hasCircuitSize_distinguisherBool (F := F) (lam ^ 100)).mono ?_
  rw [distinguisherCircuitBound_apply, distinguisherSizePoly_eval]
  set q := Fintype.card F
  have hq7 : q ^ 7 ≤ 128 * lam ^ 14 :=
    (Nat.pow_le_pow_left hq 7).trans_eq (by ring)
  have hq4 : q ^ 4 ≤ 16 * lam ^ 8 :=
    (Nat.pow_le_pow_left hq 4).trans_eq (by ring)
  have hm : lam ^ 100 * (20 * q ^ 7) ≤ 2560 * lam ^ 114 :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 20 hq7)).trans_eq (by ring)
  omega

end Papers.arxiv_2108_07885
