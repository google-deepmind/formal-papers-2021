module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey B. Remmel and
   Sittipong Thamrongpairoj, "Positional Marked Patterns in Permutations",
   arXiv:2102.03867 (v4), https://arxiv.org/abs/2102.03867 (DOI: 10.46298/dmtcs.7171).
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_03867.Symmetries

/-!
# Last Ascent, Last Descent, Zero Insertion/Deletion, and Refined Generating Polynomials

Shared permutation infrastructure and refined generating polynomials for the proof of
`1\underline{2}34 \equiv_{pmp} 1\underline{2}43` in Section 4.2 (`\label{len4}`) of
Jeffrey B. Remmel and Sittipong Thamrongpairoj, *Positional Marked Patterns in Permutations*,
`arXiv:2102.03867v4` (`pmp.tex`).

## Main declarations

- **Last-ascent / last-descent and zero-insertion/deletion infrastructure**:
  `lastAscentPos`, `lastAscentPos_eq_iff`,
  `lastAscentPos_eq_zero_iff_eq_revPerm`, `gt_of_lastAscentPos_eq`,
  `lastDescentPos`, `lastDescentPos_eq_iff`,
  `lastDescentPos_eq_zero_iff_eq_one`, `lt_of_lastDescentPos_eq`,
  `insertZero`, `deleteZero`,
  `pmpCount_pmp1234At2_insertZero_of_symm_zero_lt`,
  `pmpCount_pmp1243At2_insertZero_of_symm_zero_lt`,
  `pmpCount_pmp1234At2_insertZero_last`,
  `pmpCount_pmp1234At2_insertZero_of_tail_anti`,
  `pmpCount_pmp1243At2_insertZero_of_tail_mono`,
  `pmpCount_pmp1234At2_deleteOne_eq`,
  `pmpCount_pmp1243At2_deleteOne_eq`.
- **Refined generating polynomials (`\label{start_t1}`, `\label{start_t2}`)**:
  `MarkedPattern.genPoly1234At2ByAscent`, `MarkedPattern.genPoly1234At2ByAscentMin`,
  `MarkedPattern.genPoly1243At2ByDescent`, `MarkedPattern.genPoly1243At2ByDescentMin`,
  `MarkedPattern.pmpGenPoly_pmp1234At2`, `MarkedPattern.pmpGenPoly_pmp1243At2`,
  `MarkedPattern.genPoly1234At2ByAscent_eq_sum`,
  `MarkedPattern.genPoly1243At2ByDescent_eq_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

/-! ### 1. Last Ascent, Last Descent, and Zero Insertion/Deletion -/

section LastAscentDescent

/-- The 1-indexed position of the last ascent of `σ : Perm (Fin n)` (so `1 ≤ s ≤ n - 1` when
an ascent exists), or `0` if `σ` has no ascent. -/
def lastAscentPos {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  (σ.ascentSet.sup fun i ↦ i.val + 1)

theorem lastAscentPos_def {n : ℕ} (σ : Perm (Fin n)) :
    lastAscentPos σ = σ.ascentSet.sup (fun i ↦ i.val + 1) := rfl

/-- `lastAscentPos σ ≤ n - 1` for all `σ : Perm (Fin n)`. -/
theorem lastAscentPos_le {n : ℕ} (σ : Perm (Fin n)) : lastAscentPos σ ≤ n - 1 := by
  rw [lastAscentPos_def, Finset.sup_le_iff]
  intro i hi
  obtain ⟨hlt, _⟩ := (Equiv.Perm.isAscentAt_iff σ i).mp ((Equiv.Perm.mem_ascentSet_iff σ i).mp hi)
  omega

/-- `lastAscentPos σ = 0` iff `σ` has no ascents. -/
theorem lastAscentPos_eq_zero_iff {n : ℕ} (σ : Perm (Fin n)) :
    lastAscentPos σ = 0 ↔ σ.ascentSet = ∅ := by
  rw [lastAscentPos_def, ← Nat.le_zero, Finset.sup_le_iff]
  constructor
  · intro h
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    have := h i hi
    omega
  · intro h i hi
    rw [h] at hi
    exact absurd hi (Finset.notMem_empty i)

/-- `lastAscentPos σ = 0` iff `σ = Fin.revPerm`. -/
theorem lastAscentPos_eq_zero_iff_eq_revPerm {n : ℕ} (σ : Perm (Fin n)) :
    lastAscentPos σ = 0 ↔ σ = Fin.revPerm := by
  rw [lastAscentPos_eq_zero_iff]
  constructor
  · intro h
    have hanti : ∀ i j : Fin n, i < j → σ j < σ i := by
      have hadj : ∀ k : ℕ, ∀ hk : k + 1 < n,
          σ ⟨k + 1, hk⟩ < σ ⟨k, by omega⟩ := fun k hk ↦ by
        have hnot : (⟨k, by omega⟩ : Fin n) ∉ σ.ascentSet := h ▸ Finset.notMem_empty _
        rw [Equiv.Perm.mem_ascentSet_iff, Equiv.Perm.isAscentAt_iff] at hnot
        push Not at hnot
        have hle := hnot hk
        have hne : σ ⟨k, by omega⟩ ≠ σ ⟨k + 1, hk⟩ := fun heq ↦ by
          have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
        exact lt_of_le_of_ne hle hne.symm
      intro i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show i.val < j.val from hij)
      have hstep : ∀ m : ℕ, ∀ hm : i.val + m + 1 < n,
          σ ⟨i.val + m + 1, hm⟩ < σ i := by
        intro m
        induction m with
        | zero => intro hm; exact hadj i.val hm
        | succ m ih =>
          intro hm
          exact (hadj (i.val + m + 1) hm).trans (ih (by omega))
      have hj_eq : (⟨i.val + d + 1, by rw [← hd]; exact j.isLt⟩ : Fin n) = j :=
        Fin.ext (by dsimp; omega)
      rw [← hj_eq]
      exact hstep d (by rw [← hd]; exact j.isLt)
    have hsm : StrictMono (Fin.revPerm.trans σ) := fun a b hab ↦
      hanti (Fin.rev b) (Fin.rev a) (Fin.rev_lt_rev.mpr hab)
    have hid : Fin.revPerm.trans σ = 1 := Equiv.ext (fun i ↦ congrFun hsm.eq_id i)
    rw [Equiv.ext_iff]
    intro i
    have hi := congrArg (fun f : Perm (Fin n) ↦ f i.rev) hid
    simpa [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] using hi
  · rintro rfl
    ext i
    simp only [Equiv.Perm.mem_ascentSet_iff, Equiv.Perm.isAscentAt_iff, Fin.revPerm_apply,
      Finset.notMem_empty, iff_false, not_exists]
    intro h
    simp only [Fin.lt_def, Fin.val_rev]
    omega

/-- There is a unique permutation in `Perm (Fin n)` with `lastAscentPos = 0`. -/
theorem card_filter_lastAscentPos_zero (n : ℕ) :
    (Finset.univ.filter (fun σ : Perm (Fin n) ↦ lastAscentPos σ = 0)).card = 1 := by
  have heq : Finset.univ.filter (fun σ : Perm (Fin n) ↦ lastAscentPos σ = 0) = {Fin.revPerm} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      lastAscentPos_eq_zero_iff_eq_revPerm]
  rw [heq, Finset.card_singleton]

/-- Characterization of `lastAscentPos σ = s` for `1 ≤ s`. -/
theorem lastAscentPos_eq_iff {n s : ℕ} (hs : 1 ≤ s) (σ : Perm (Fin n)) :
    lastAscentPos σ = s ↔
      (∃ hs' : s < n, σ ⟨s - 1, by omega⟩ < σ ⟨s, hs'⟩ ∧
        ∀ k : ℕ, s ≤ k → ∀ hk : k + 1 < n, σ ⟨k + 1, hk⟩ < σ ⟨k, by omega⟩) := by
  rw [lastAscentPos_def]
  constructor
  · intro heq
    have hne : σ.ascentSet.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.sup_empty] at heq
      change 0 = s at heq
      omega
    obtain ⟨i₀, hi₀, hsup⟩ := σ.ascentSet.exists_mem_eq_sup hne (fun i : Fin n ↦ i.val + 1)
    have hi₀_val : i₀.val + 1 = s := by rw [← heq, hsup]
    obtain ⟨hi₀_lt, hlt⟩ :=
      (Equiv.Perm.isAscentAt_iff σ i₀).mp ((Equiv.Perm.mem_ascentSet_iff σ i₀).mp hi₀)
    have hs_lt : s < n := by omega
    refine ⟨hs_lt, ?_, ?_⟩
    · have hi0_eq : i₀ = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi1_eq : (⟨i₀.val + 1, hi₀_lt⟩ : Fin n) = ⟨s, hs_lt⟩ := Fin.ext (by dsimp; omega)
      rwa [← hi0_eq, ← hi1_eq]
    · intro k hk1 hk2
      have hnot : (⟨k, by omega⟩ : Fin n) ∉ σ.ascentSet := fun hmem ↦ by
        have hle : k + 1 ≤ σ.ascentSet.sup (fun i ↦ i.val + 1) :=
          Finset.le_sup (f := fun i : Fin n ↦ i.val + 1) hmem
        rw [heq] at hle
        omega
      rw [Equiv.Perm.mem_ascentSet_iff, Equiv.Perm.isAscentAt_iff] at hnot
      push Not at hnot
      have hle := hnot hk2
      have hne' : σ ⟨k, by omega⟩ ≠ σ ⟨k + 1, hk2⟩ := fun h' ↦ by
        have := congrArg Fin.val (σ.injective h'); dsimp at this; omega
      exact lt_of_le_of_ne hle hne'.symm
  · rintro ⟨hs', hlt, hdesc⟩
    have hmem : (⟨s - 1, by omega⟩ : Fin n) ∈ σ.ascentSet := by
      rw [Equiv.Perm.mem_ascentSet_iff, Equiv.Perm.isAscentAt_iff]
      refine ⟨by dsimp; omega, ?_⟩
      simpa only [Nat.sub_add_cancel hs] using hlt
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro i hi
      by_contra hgt
      have hge : s ≤ i.val := by omega
      obtain ⟨hlti, hasc⟩ :=
        (Equiv.Perm.isAscentAt_iff σ i).mp ((Equiv.Perm.mem_ascentSet_iff σ i).mp hi)
      have hd := hdesc i.val hge hlti
      exact lt_asymm hasc hd
    · have hle := Finset.le_sup (f := fun i : Fin n ↦ i.val + 1) hmem
      dsimp at hle
      omega

/-- The 1-indexed position of the last descent of `σ : Perm (Fin n)` (so `1 ≤ s ≤ n - 1` when
a descent exists), or `0` if `σ` has no descent. -/
def lastDescentPos {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  (σ.descentSet.sup fun i ↦ i.val + 1)

theorem lastDescentPos_def {n : ℕ} (σ : Perm (Fin n)) :
    lastDescentPos σ = σ.descentSet.sup (fun i ↦ i.val + 1) := rfl

/-- `lastDescentPos σ ≤ n - 1` for all `σ : Perm (Fin n)`. -/
theorem lastDescentPos_le {n : ℕ} (σ : Perm (Fin n)) : lastDescentPos σ ≤ n - 1 := by
  rw [lastDescentPos_def, Finset.sup_le_iff]
  intro i hi
  obtain ⟨hlt, _⟩ := (Equiv.Perm.isDescentAt_iff σ i).mp ((Equiv.Perm.mem_descentSet_iff σ i).mp hi)
  omega

/-- `lastDescentPos σ = 0` iff `σ` has no descents. -/
theorem lastDescentPos_eq_zero_iff {n : ℕ} (σ : Perm (Fin n)) :
    lastDescentPos σ = 0 ↔ σ.descentSet = ∅ := by
  rw [lastDescentPos_def, ← Nat.le_zero, Finset.sup_le_iff]
  constructor
  · intro h
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    have := h i hi
    omega
  · intro h i hi
    rw [h] at hi
    exact absurd hi (Finset.notMem_empty i)

/-- `lastDescentPos σ = 0` iff `σ = 1`. -/
theorem lastDescentPos_eq_zero_iff_eq_one {n : ℕ} (σ : Perm (Fin n)) :
    lastDescentPos σ = 0 ↔ σ = 1 := by
  rw [lastDescentPos_eq_zero_iff]
  constructor
  · intro h
    have hsm : StrictMono σ := by
      have hadj : ∀ k : ℕ, ∀ hk : k + 1 < n,
          σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩ := fun k hk ↦ by
        have hnot : (⟨k, by omega⟩ : Fin n) ∉ σ.descentSet := h ▸ Finset.notMem_empty _
        rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hnot
        push Not at hnot
        have hle := hnot hk
        have hne : σ ⟨k + 1, hk⟩ ≠ σ ⟨k, by omega⟩ := fun heq ↦ by
          have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
        exact lt_of_le_of_ne hle hne.symm
      intro i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show i.val < j.val from hij)
      have hstep : ∀ m : ℕ, ∀ hm : i.val + m + 1 < n,
          σ i < σ ⟨i.val + m + 1, hm⟩ := by
        intro m
        induction m with
        | zero => intro hm; exact hadj i.val hm
        | succ m ih =>
          intro hm
          exact (ih (by omega)).trans (hadj (i.val + m + 1) hm)
      have hj_eq : (⟨i.val + d + 1, by rw [← hd]; exact j.isLt⟩ : Fin n) = j :=
        Fin.ext (by dsimp; omega)
      rw [← hj_eq]
      exact hstep d (by rw [← hd]; exact j.isLt)
    exact Equiv.ext (fun i ↦ congrFun hsm.eq_id i)
  · rintro rfl
    exact Equiv.Perm.descentSet_perm_one n

/-- There is a unique permutation in `Perm (Fin n)` with `lastDescentPos = 0`. -/
theorem card_filter_lastDescentPos_zero (n : ℕ) :
    (Finset.univ.filter (fun σ : Perm (Fin n) ↦ lastDescentPos σ = 0)).card = 1 := by
  have heq : Finset.univ.filter (fun σ : Perm (Fin n) ↦ lastDescentPos σ = 0) = {1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      lastDescentPos_eq_zero_iff_eq_one]
  rw [heq, Finset.card_singleton]

/-- Characterization of `lastDescentPos σ = s` for `1 ≤ s`. -/
theorem lastDescentPos_eq_iff {n s : ℕ} (hs : 1 ≤ s) (σ : Perm (Fin n)) :
    lastDescentPos σ = s ↔
      (∃ hs' : s < n, σ ⟨s, hs'⟩ < σ ⟨s - 1, by omega⟩ ∧
        ∀ k : ℕ, s ≤ k → ∀ hk : k + 1 < n, σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩) := by
  rw [lastDescentPos_def]
  constructor
  · intro heq
    have hne : σ.descentSet.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.sup_empty] at heq
      change 0 = s at heq
      omega
    obtain ⟨i₀, hi₀, hsup⟩ := σ.descentSet.exists_mem_eq_sup hne (fun i : Fin n ↦ i.val + 1)
    have hi₀_val : i₀.val + 1 = s := by rw [← heq, hsup]
    obtain ⟨hi₀_lt, hlt⟩ :=
      (Equiv.Perm.isDescentAt_iff σ i₀).mp ((Equiv.Perm.mem_descentSet_iff σ i₀).mp hi₀)
    have hs_lt : s < n := by omega
    refine ⟨hs_lt, ?_, ?_⟩
    · have hi0_eq : i₀ = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi1_eq : (⟨i₀.val + 1, hi₀_lt⟩ : Fin n) = ⟨s, hs_lt⟩ := Fin.ext (by dsimp; omega)
      rwa [← hi0_eq, ← hi1_eq]
    · intro k hk1 hk2
      have hnot : (⟨k, by omega⟩ : Fin n) ∉ σ.descentSet := fun hmem ↦ by
        have hle : k + 1 ≤ σ.descentSet.sup (fun i ↦ i.val + 1) :=
          Finset.le_sup (f := fun i : Fin n ↦ i.val + 1) hmem
        rw [heq] at hle
        omega
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hnot
      push Not at hnot
      have hle := hnot hk2
      have hne' : σ ⟨k + 1, hk2⟩ ≠ σ ⟨k, by omega⟩ := fun h' ↦ by
        have := congrArg Fin.val (σ.injective h'); dsimp at this; omega
      exact lt_of_le_of_ne hle hne'.symm
  · rintro ⟨hs', hlt, hasc⟩
    have hmem : (⟨s - 1, by omega⟩ : Fin n) ∈ σ.descentSet := by
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
      refine ⟨by dsimp; omega, ?_⟩
      simpa only [Nat.sub_add_cancel hs] using hlt
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro i hi
      by_contra hgt
      have hge : s ≤ i.val := by omega
      obtain ⟨hlti, hdesc⟩ :=
        (Equiv.Perm.isDescentAt_iff σ i).mp ((Equiv.Perm.mem_descentSet_iff σ i).mp hi)
      have ha := hasc i.val hge hlti
      exact lt_asymm hdesc ha
    · have hle := Finset.le_sup (f := fun i : Fin n ↦ i.val + 1) hmem
      dsimp at hle
      omega

/-- Tail monotonicity after the last descent: if `lastDescentPos σ = s` and `s ≤ a < b`, then
`σ a < σ b`. -/
theorem lt_of_lastDescentPos_eq {n s : ℕ} (hs : 1 ≤ s) {σ : Perm (Fin n)}
    (h : lastDescentPos σ = s) {a b : Fin n} (ha : s ≤ a.val) (hab : a < b) : σ a < σ b := by
  obtain ⟨_, _, hasc⟩ := (lastDescentPos_eq_iff hs σ).mp h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show a.val < b.val from hab)
  have hstep : ∀ m : ℕ, ∀ hm : a.val + m + 1 < n, σ a < σ ⟨a.val + m + 1, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; exact hasc a.val ha hm
    | succ m ih =>
      intro hm
      exact (ih (by omega)).trans (hasc (a.val + m + 1) (by omega) hm)
  have hb_eq : (⟨a.val + d + 1, by rw [← hd]; exact b.isLt⟩ : Fin n) = b :=
    Fin.ext (by dsimp; omega)
  rw [← hb_eq]
  exact hstep d (by rw [← hd]; exact b.isLt)

/-- Tail anti-monotonicity after the last ascent: if `lastAscentPos σ = s` and `s ≤ a < b`, then
`σ b < σ a`. -/
theorem gt_of_lastAscentPos_eq {n s : ℕ} (hs : 1 ≤ s) {σ : Perm (Fin n)}
    (h : lastAscentPos σ = s) {a b : Fin n} (ha : s ≤ a.val) (hab : a < b) : σ b < σ a := by
  obtain ⟨_, _, hdesc⟩ := (lastAscentPos_eq_iff hs σ).mp h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show a.val < b.val from hab)
  have hstep : ∀ m : ℕ, ∀ hm : a.val + m + 1 < n, σ ⟨a.val + m + 1, hm⟩ < σ a := by
    intro m
    induction m with
    | zero => intro hm; exact hdesc a.val ha hm
    | succ m ih =>
      intro hm
      exact (hdesc (a.val + m + 1) (by omega) hm).trans (ih (by omega))
  have hb_eq : (⟨a.val + d + 1, by rw [← hd]; exact b.isLt⟩ : Fin n) = b :=
    Fin.ext (by dsimp; omega)
  rw [← hb_eq]
  exact hstep d (by rw [← hd]; exact b.isLt)

/-- Insert `0 : Fin (n + 1)` at position `j : Fin (n + 1)` into `w : Perm (Fin n)` and shift
existing values up by `1`. -/
def insertZero {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) : Perm (Fin (n + 1)) where
  toFun := j.succAboveCases 0 fun i ↦ (w i).succ
  invFun := Fin.cases j fun v ↦ j.succAbove (w.symm v)
  left_inv x := Fin.succAboveCases j (by simp) (fun i ↦ by simp) x
  right_inv y := Fin.cases (by simp) (fun v ↦ by simp) y

theorem insertZero_def {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) :
    insertZero w j =
      { toFun := j.succAboveCases 0 fun i ↦ (w i).succ
        invFun := Fin.cases j fun v ↦ j.succAbove (w.symm v)
        left_inv := fun x ↦ Fin.succAboveCases j (by simp) (fun i ↦ by simp) x
        right_inv := fun y ↦ Fin.cases (by simp) (fun v ↦ by simp) y } := rfl

@[simp, grind =] theorem insertZero_apply_self {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) :
    insertZero w j j = 0 := by simp [insertZero_def]
@[simp, grind =] theorem insertZero_apply_succAbove {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1))
    (i : Fin n) : insertZero w j (j.succAbove i) = (w i).succ := by simp [insertZero_def]
@[simp, grind =] theorem insertZero_symm_zero {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) :
    (insertZero w j).symm 0 = j := by simp [insertZero_def]
@[simp, grind =] theorem insertZero_symm_succ {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1))
    (v : Fin n) : (insertZero w j).symm v.succ = j.succAbove (w.symm v) := by simp [insertZero_def]

/-- Delete the minimum value `0 : Fin (n + 1)` from `u : Perm (Fin (n + 1))` and shift remaining
values down by `1`. -/
def deleteZero {n : ℕ} (u : Perm (Fin (n + 1))) : Perm (Fin n) :=
  let j := u.symm 0
  have hne_zero : ∀ i : Fin n, u (j.succAbove i) ≠ 0 := fun i h ↦
    j.succAbove_ne i (u.injective (h.trans (u.apply_symm_apply _).symm))
  have hne_j : ∀ v : Fin n, u.symm v.succ ≠ j := fun v h ↦
    Fin.succ_ne_zero v (u.symm.injective h)
  { toFun := fun i ↦ (u (j.succAbove i)).pred (hne_zero i)
    invFun := fun v ↦ (finSuccAboveEquiv j).symm ⟨u.symm v.succ, hne_j v⟩
    left_inv := fun i ↦ by
      apply (finSuccAboveEquiv j).injective; ext
      simp only [Equiv.apply_symm_apply, finSuccAboveEquiv_apply, Fin.succ_pred,
        Equiv.symm_apply_apply]
    right_inv := fun v ↦ by
      apply Fin.succ_injective
      have hs : j.succAbove ((finSuccAboveEquiv j).symm ⟨u.symm v.succ, hne_j v⟩) =
          u.symm v.succ :=
        congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨u.symm v.succ, hne_j v⟩)
      simp only [Fin.succ_pred, hs, Equiv.apply_symm_apply] }

@[simp, grind =] theorem succ_deleteZero {n : ℕ} (u : Perm (Fin (n + 1))) (i : Fin n) :
    (deleteZero u i).succ = u ((u.symm 0).succAbove i) := by simp [deleteZero]
@[simp, grind =] theorem deleteZero_insertZero {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) :
    deleteZero (insertZero w j) = w := by
  ext i; have h := succ_deleteZero (insertZero w j) i
  rw [insertZero_symm_zero, insertZero_apply_succAbove] at h
  exact congrArg Fin.val (Fin.succ_injective _ h)
@[simp, grind =] theorem insertZero_deleteZero {n : ℕ} (u : Perm (Fin (n + 1))) :
    insertZero (deleteZero u) (u.symm 0) = u := by
  ext x; refine Fin.succAboveCases (u.symm 0) ?_ (fun i ↦ ?_) x
  · rw [insertZero_apply_self, Equiv.apply_symm_apply]
  · rw [insertZero_apply_succAbove, succ_deleteZero]

private lemma hasPmpMatch_pmp1234At2_insertZero_self {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) :
    ¬ HasPmpMatch (insertZero w j) MarkedPattern.pmp1234At2 j := by
  rw [hasPmpMatch_pmp1234At2_iff]
  rintro ⟨i, _, _, _, _, _, hi, _⟩
  rw [insertZero_apply_self] at hi
  exact Fin.not_lt_zero _ hi

private lemma hasPmpMatch_pmp1243At2_insertZero_self {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) :
    ¬ HasPmpMatch (insertZero w j) MarkedPattern.pmp1243At2 j := by
  rw [hasPmpMatch_pmp1243At2_iff]
  rintro ⟨i, _, _, _, _, _, hi, _⟩
  rw [insertZero_apply_self] at hi
  exact Fin.not_lt_zero _ hi

private lemma hasPmpMatch_pmp1234At2_insertZero_of_symm_zero_lt {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (h0 : (w.symm 0).val < j.val) (i : Fin (n + 1)) :
    HasPmpMatch (insertZero w j) MarkedPattern.pmp1234At2 (j.succAbove i) ↔
      HasPmpMatch w MarkedPattern.pmp1234At2 i := by
  rw [hasPmpMatch_pmp1234At2_iff, hasPmpMatch_pmp1234At2_iff]
  constructor
  · rintro ⟨a, k, l, haℓ, hℓk, hkl, hva, hvk, hvl⟩
    have hkj : k ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hvk
      exact Fin.not_lt_zero _ (lt_trans hva hvk)
    have hlj : l ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hvl
      exact Fin.not_lt_zero _ (lt_trans (lt_trans hva hvk) hvl)
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
    have hik : i < k' := Fin.succAbove_lt_succAbove_iff.mp hℓk
    have hkl' : k' < l' := Fin.succAbove_lt_succAbove_iff.mp hkl
    simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hvk hvl
    by_cases haj : a = j
    · subst a
      have hj_lt_i : j < j.succAbove i := haℓ
      have hi_ge : j.val ≤ i.val := by
        by_contra hlt
        have hcast : i.castSucc < j := Fin.lt_def.mpr (by simp; omega)
        rw [Fin.succAbove_of_castSucc_lt j i hcast] at hj_lt_i
        exact lt_asymm hcast hj_lt_i
      have h0i : w.symm 0 < i := Fin.lt_def.mpr (lt_of_lt_of_le h0 hi_ge)
      have hv0 : w (w.symm 0) < w i := by
        rw [Equiv.apply_symm_apply]
        exact Fin.pos_iff_ne_zero.mpr fun hwi ↦ by
          have : i = w.symm 0 := w.injective (hwi.trans (w.apply_symm_apply 0).symm)
          exact h0i.ne' this
      exact ⟨w.symm 0, k', l', h0i, hik, hkl', hv0, hvk, hvl⟩
    · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq haj
      simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hva
      exact ⟨a', k', l', Fin.succAbove_lt_succAbove_iff.mp haℓ, hik, hkl', hva, hvk, hvl⟩
  · rintro ⟨a', k', l', ha'i, hik', hk'l', hva', hvk', hvl'⟩
    refine ⟨j.succAbove a', j.succAbove k', j.succAbove l',
      Fin.succAbove_lt_succAbove_iff.mpr ha'i, Fin.succAbove_lt_succAbove_iff.mpr hik',
      Fin.succAbove_lt_succAbove_iff.mpr hk'l', ?_, ?_, ?_⟩
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hva'
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hvk'
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hvl'

private lemma hasPmpMatch_pmp1243At2_insertZero_of_symm_zero_lt {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (h0 : (w.symm 0).val < j.val) (i : Fin (n + 1)) :
    HasPmpMatch (insertZero w j) MarkedPattern.pmp1243At2 (j.succAbove i) ↔
      HasPmpMatch w MarkedPattern.pmp1243At2 i := by
  rw [hasPmpMatch_pmp1243At2_iff, hasPmpMatch_pmp1243At2_iff]
  constructor
  · rintro ⟨a, k, l, haℓ, hℓk, hkl, hva, hvl, hlk⟩
    have hkj : k ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hlk
      exact Fin.not_lt_zero _ (lt_trans (lt_trans hva hvl) hlk)
    have hlj : l ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hvl
      exact Fin.not_lt_zero _ (lt_trans hva hvl)
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
    have hik : i < k' := Fin.succAbove_lt_succAbove_iff.mp hℓk
    have hkl' : k' < l' := Fin.succAbove_lt_succAbove_iff.mp hkl
    simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hvl hlk
    by_cases haj : a = j
    · subst a
      have hj_lt_i : j < j.succAbove i := haℓ
      have hi_ge : j.val ≤ i.val := by
        by_contra hlt
        have hcast : i.castSucc < j := Fin.lt_def.mpr (by simp; omega)
        rw [Fin.succAbove_of_castSucc_lt j i hcast] at hj_lt_i
        exact lt_asymm hcast hj_lt_i
      have h0i : w.symm 0 < i := Fin.lt_def.mpr (lt_of_lt_of_le h0 hi_ge)
      have hv0 : w (w.symm 0) < w i := by
        rw [Equiv.apply_symm_apply]
        exact Fin.pos_iff_ne_zero.mpr fun hwi ↦ by
          have : i = w.symm 0 := w.injective (hwi.trans (w.apply_symm_apply 0).symm)
          exact h0i.ne' this
      exact ⟨w.symm 0, k', l', h0i, hik, hkl', hv0, hvl, hlk⟩
    · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq haj
      simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hva
      exact ⟨a', k', l', Fin.succAbove_lt_succAbove_iff.mp haℓ, hik, hkl', hva, hvl, hlk⟩
  · rintro ⟨a', k', l', ha'i, hik', hk'l', hva', hvl', hlk'⟩
    refine ⟨j.succAbove a', j.succAbove k', j.succAbove l',
      Fin.succAbove_lt_succAbove_iff.mpr ha'i, Fin.succAbove_lt_succAbove_iff.mpr hik',
      Fin.succAbove_lt_succAbove_iff.mpr hk'l', ?_, ?_, ?_⟩
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hva'
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hvl'
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hlk'

/-- Under `h0 : (w.symm 0).val < j.val`, inserting `0` at `j` preserves `pmpCount pmp1234At2`. -/
theorem pmpCount_pmp1234At2_insertZero_of_symm_zero_lt {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (h0 : (w.symm 0).val < j.val) :
    pmpCount (insertZero w j) MarkedPattern.pmp1234At2 = pmpCount w MarkedPattern.pmp1234At2 := by
  rw [pmpCount_def, pmpCount_def]
  refine (Finset.card_bij (fun i _ ↦ j.succAbove i) ?_
    (fun _ _ _ _ h ↦ j.succAbove_right_injective h) ?_).symm
  · intro i hi
    rw [mem_pmpMatchSet_iff] at hi ⊢
    exact (hasPmpMatch_pmp1234At2_insertZero_of_symm_zero_lt w j h0 i).mpr hi
  · intro x hx
    rw [mem_pmpMatchSet_iff] at hx
    have hxj : x ≠ j := fun h ↦ hasPmpMatch_pmp1234At2_insertZero_self w j (h ▸ hx)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
    refine ⟨i, ?_, rfl⟩
    rw [mem_pmpMatchSet_iff]
    exact (hasPmpMatch_pmp1234At2_insertZero_of_symm_zero_lt w j h0 i).mp hx

/-- Under `h0 : (w.symm 0).val < j.val`, inserting `0` at `j` preserves `pmpCount pmp1243At2`. -/
theorem pmpCount_pmp1243At2_insertZero_of_symm_zero_lt {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (h0 : (w.symm 0).val < j.val) :
    pmpCount (insertZero w j) MarkedPattern.pmp1243At2 = pmpCount w MarkedPattern.pmp1243At2 := by
  rw [pmpCount_def, pmpCount_def]
  refine (Finset.card_bij (fun i _ ↦ j.succAbove i) ?_
    (fun _ _ _ _ h ↦ j.succAbove_right_injective h) ?_).symm
  · intro i hi
    rw [mem_pmpMatchSet_iff] at hi ⊢
    exact (hasPmpMatch_pmp1243At2_insertZero_of_symm_zero_lt w j h0 i).mpr hi
  · intro x hx
    rw [mem_pmpMatchSet_iff] at hx
    have hxj : x ≠ j := fun h ↦ hasPmpMatch_pmp1243At2_insertZero_self w j (h ▸ hx)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
    refine ⟨i, ?_, rfl⟩
    rw [mem_pmpMatchSet_iff]
    exact (hasPmpMatch_pmp1243At2_insertZero_of_symm_zero_lt w j h0 i).mp hx

private lemma hasPmpMatch_pmp1234At2_insertZero_last {n : ℕ} (w : Perm (Fin (n + 1)))
    (i : Fin (n + 1)) :
    HasPmpMatch (insertZero w (Fin.last (n + 1))) MarkedPattern.pmp1234At2 i.castSucc ↔
      HasPmpMatch w MarkedPattern.pmp1234At2 i := by
  rw [hasPmpMatch_pmp1234At2_iff, hasPmpMatch_pmp1234At2_iff]
  constructor
  · rintro ⟨a, k, l, hai, hik, hkl, hva, hvk, hvl⟩
    have hal : a ≠ Fin.last (n + 1) :=
      (hai.trans (Fin.castSucc_lt_last i)).ne
    have hkl_last : k ≠ Fin.last (n + 1) := (hkl.trans_le (Fin.le_last l)).ne
    have hll_last : l ≠ Fin.last (n + 1) := by
      intro h; rw [h, insertZero_apply_self] at hvl
      exact Fin.not_lt_zero _ (lt_trans (lt_trans hva hvk) hvl)
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hal
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkl_last
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hll_last
    have hi_eq : (Fin.last (n + 1)).succAbove i = i.castSucc := by simp
    rw [← hi_eq] at hai hik hva hvk
    simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hva hvk hvl
    exact ⟨a', k', l', Fin.succAbove_lt_succAbove_iff.mp hai,
      Fin.succAbove_lt_succAbove_iff.mp hik, Fin.succAbove_lt_succAbove_iff.mp hkl, hva, hvk, hvl⟩
  · rintro ⟨a', k', l', ha'i, hik', hk'l', hva', hvk', hvl'⟩
    refine ⟨a'.castSucc, k'.castSucc, l'.castSucc,
      Fin.castSucc_lt_castSucc_iff.mpr ha'i, Fin.castSucc_lt_castSucc_iff.mpr hik',
      Fin.castSucc_lt_castSucc_iff.mpr hk'l', ?_, ?_, ?_⟩
    · have h1 : a'.castSucc = (Fin.last (n + 1)).succAbove a' := by simp
      have h2 : i.castSucc = (Fin.last (n + 1)).succAbove i := by simp
      rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
      exact hva'
    · have h1 : i.castSucc = (Fin.last (n + 1)).succAbove i := by simp
      have h2 : k'.castSucc = (Fin.last (n + 1)).succAbove k' := by simp
      rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
      exact hvk'
    · have h1 : k'.castSucc = (Fin.last (n + 1)).succAbove k' := by simp
      have h2 : l'.castSucc = (Fin.last (n + 1)).succAbove l' := by simp
      rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
      exact hvl'

/-- Inserting `0` at the last position `Fin.last (n + 1)` preserves `pmpCount pmp1234At2`. -/
theorem pmpCount_pmp1234At2_insertZero_last {n : ℕ} (w : Perm (Fin (n + 1))) :
    pmpCount (insertZero w (Fin.last (n + 1))) MarkedPattern.pmp1234At2 =
      pmpCount w MarkedPattern.pmp1234At2 := by
  rw [pmpCount_def, pmpCount_def]
  refine (Finset.card_bij (fun i _ ↦ i.castSucc) ?_
    (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h) ?_).symm
  · intro i hi
    rw [mem_pmpMatchSet_iff] at hi ⊢
    exact (hasPmpMatch_pmp1234At2_insertZero_last w i).mpr hi
  · intro x hx
    rw [mem_pmpMatchSet_iff] at hx
    have hxn : x ≠ Fin.last (n + 1) :=
      fun h ↦ hasPmpMatch_pmp1234At2_insertZero_self w (Fin.last (n + 1)) (h ▸ hx)
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hxn
    simp only [Fin.succAbove_last] at hi
    subst hi
    refine ⟨i, ?_, rfl⟩
    rw [mem_pmpMatchSet_iff]
    exact (hasPmpMatch_pmp1234At2_insertZero_last w i).mp hx

private lemma hasPmpMatch_pmp1234At2_insertZero_of_tail_anti {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2))
    (htail : ∀ k l : Fin (n + 2), j < k → k < l → insertZero w j l < insertZero w j k)
    (i : Fin (n + 1)) :
    HasPmpMatch (insertZero w j) MarkedPattern.pmp1234At2 (j.succAbove i) ↔
      HasPmpMatch w MarkedPattern.pmp1234At2 i := by
  rw [hasPmpMatch_pmp1234At2_iff, hasPmpMatch_pmp1234At2_iff]
  constructor
  · rintro ⟨a, k, l, hai, hik, hkl, hva, hvk, hvl⟩
    have hkj : k ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hvk
      exact Fin.not_lt_zero _ (lt_trans hva hvk)
    have hlj : l ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hvl
      exact Fin.not_lt_zero _ (lt_trans (lt_trans hva hvk) hvl)
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
    have hik' : i < k' := Fin.succAbove_lt_succAbove_iff.mp hik
    have hkl' : k' < l' := Fin.succAbove_lt_succAbove_iff.mp hkl
    have haj : a ≠ j := fun h ↦ by
      rw [h] at hai
      have hjk : j < j.succAbove k' := hai.trans hik
      exact lt_asymm hvl (htail (j.succAbove k') (j.succAbove l') hjk hkl)
    simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hvk hvl
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq haj
    simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hva
    exact ⟨a', k', l', Fin.succAbove_lt_succAbove_iff.mp hai, hik', hkl', hva, hvk, hvl⟩
  · rintro ⟨a', k', l', ha'i, hik', hk'l', hva', hvk', hvl'⟩
    refine ⟨j.succAbove a', j.succAbove k', j.succAbove l',
      Fin.succAbove_lt_succAbove_iff.mpr ha'i, Fin.succAbove_lt_succAbove_iff.mpr hik',
      Fin.succAbove_lt_succAbove_iff.mpr hk'l', ?_, ?_, ?_⟩
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hva'
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hvk'
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hvl'

/-- Inserting `0` at `j` preserves `pmpCount pmp1234At2` when the tail after `j` is strictly
decreasing. -/
theorem pmpCount_pmp1234At2_insertZero_of_tail_anti {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2))
    (htail : ∀ k l : Fin (n + 2), j < k → k < l → insertZero w j l < insertZero w j k) :
    pmpCount (insertZero w j) MarkedPattern.pmp1234At2 = pmpCount w MarkedPattern.pmp1234At2 := by
  rw [pmpCount_def, pmpCount_def]
  refine (Finset.card_bij (fun i _ ↦ j.succAbove i) ?_
    (fun _ _ _ _ h ↦ j.succAbove_right_injective h) ?_).symm
  · intro i hi
    rw [mem_pmpMatchSet_iff] at hi ⊢
    exact (hasPmpMatch_pmp1234At2_insertZero_of_tail_anti w j htail i).mpr hi
  · intro x hx
    rw [mem_pmpMatchSet_iff] at hx
    have hxj : x ≠ j := fun h ↦ hasPmpMatch_pmp1234At2_insertZero_self w j (h ▸ hx)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
    refine ⟨i, ?_, rfl⟩
    rw [mem_pmpMatchSet_iff]
    exact (hasPmpMatch_pmp1234At2_insertZero_of_tail_anti w j htail i).mp hx

private lemma hasPmpMatch_pmp1243At2_insertZero_of_tail_mono {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2))
    (htail : ∀ k l : Fin (n + 2), j < k → k < l → insertZero w j k < insertZero w j l)
    (i : Fin (n + 1)) :
    HasPmpMatch (insertZero w j) MarkedPattern.pmp1243At2 (j.succAbove i) ↔
      HasPmpMatch w MarkedPattern.pmp1243At2 i := by
  rw [hasPmpMatch_pmp1243At2_iff, hasPmpMatch_pmp1243At2_iff]
  constructor
  · rintro ⟨a, k, l, hai, hik, hkl, hva, hvl, hlk⟩
    have hkj : k ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hlk
      exact Fin.not_lt_zero _ (lt_trans (lt_trans hva hvl) hlk)
    have hlj : l ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hvl
      exact Fin.not_lt_zero _ (lt_trans hva hvl)
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
    have hik' : i < k' := Fin.succAbove_lt_succAbove_iff.mp hik
    have hkl' : k' < l' := Fin.succAbove_lt_succAbove_iff.mp hkl
    have haj : a ≠ j := fun h ↦ by
      rw [h] at hai
      have hjk : j < j.succAbove k' := hai.trans hik
      exact lt_asymm hlk (htail (j.succAbove k') (j.succAbove l') hjk hkl)
    simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hvl hlk
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq haj
    simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hva
    exact ⟨a', k', l', Fin.succAbove_lt_succAbove_iff.mp hai, hik', hkl', hva, hvl, hlk⟩
  · rintro ⟨a', k', l', ha'i, hik', hk'l', hva', hvl', hlk'⟩
    refine ⟨j.succAbove a', j.succAbove k', j.succAbove l',
      Fin.succAbove_lt_succAbove_iff.mpr ha'i, Fin.succAbove_lt_succAbove_iff.mpr hik',
      Fin.succAbove_lt_succAbove_iff.mpr hk'l', ?_, ?_, ?_⟩
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hva'
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hvl'
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hlk'

/-- Inserting `0` at `j` preserves `pmpCount pmp1243At2` when the tail after `j` is strictly
increasing. -/
theorem pmpCount_pmp1243At2_insertZero_of_tail_mono {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2))
    (htail : ∀ k l : Fin (n + 2), j < k → k < l → insertZero w j k < insertZero w j l) :
    pmpCount (insertZero w j) MarkedPattern.pmp1243At2 = pmpCount w MarkedPattern.pmp1243At2 := by
  rw [pmpCount_def, pmpCount_def]
  refine (Finset.card_bij (fun i _ ↦ j.succAbove i) ?_
    (fun _ _ _ _ h ↦ j.succAbove_right_injective h) ?_).symm
  · intro i hi
    rw [mem_pmpMatchSet_iff] at hi ⊢
    exact (hasPmpMatch_pmp1243At2_insertZero_of_tail_mono w j htail i).mpr hi
  · intro x hx
    rw [mem_pmpMatchSet_iff] at hx
    have hxj : x ≠ j := fun h ↦ hasPmpMatch_pmp1243At2_insertZero_self w j (h ▸ hx)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
    refine ⟨i, ?_, rfl⟩
    rw [mem_pmpMatchSet_iff]
    exact (hasPmpMatch_pmp1243At2_insertZero_of_tail_mono w j htail i).mp hx

private lemma swap01_lt_iff_of_two_le {n : ℕ} (a b : Fin (n + 2)) (hb : 2 ≤ b.val) :
    Equiv.swap (0 : Fin (n + 2)) 1 a < Equiv.swap (0 : Fin (n + 2)) 1 b ↔ a < b := by
  have hb0 : b ≠ 0 := fun h ↦ by subst h; simp at hb
  have hb1 : b ≠ 1 := fun h ↦ by subst h; simp at hb
  rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]
  by_cases ha0 : a = 0
  · subst ha0; rw [Equiv.swap_apply_left]
    exact iff_of_true (Fin.lt_def.mpr (by change 1 < b.val; omega))
      (Fin.lt_def.mpr (by change 0 < b.val; omega))
  · by_cases ha1 : a = 1
    · subst ha1; rw [Equiv.swap_apply_right]
      exact iff_of_true (Fin.lt_def.mpr (by change 0 < b.val; omega))
        (Fin.lt_def.mpr (by change 1 < b.val; omega))
    · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]

private lemma swap01_lt_iff_of_two_le_left {n : ℕ} (a b : Fin (n + 2)) (ha : 2 ≤ a.val) :
    Equiv.swap (0 : Fin (n + 2)) 1 a < Equiv.swap (0 : Fin (n + 2)) 1 b ↔ a < b := by
  have ha0 : a ≠ 0 := fun h ↦ by subst h; simp at ha
  have ha1 : a ≠ 1 := fun h ↦ by subst h; simp at ha
  rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
  by_cases hb0 : b = 0
  · subst hb0; rw [Equiv.swap_apply_left]
    exact iff_of_false (not_lt_of_ge (Fin.le_def.mpr (by change 1 ≤ a.val; omega)))
      (not_lt_of_ge (Fin.le_def.mpr (by change 0 ≤ a.val; omega)))
  · by_cases hb1 : b = 1
    · subst hb1; rw [Equiv.swap_apply_right]
      exact iff_of_false (not_lt_of_ge (Fin.le_def.mpr (by change 0 ≤ a.val; omega)))
        (not_lt_of_ge (Fin.le_def.mpr (by change 1 ≤ a.val; omega)))
    · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]

private lemma two_le_of_ne_zero_one {n : ℕ} {a : Fin (n + 2)} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    2 ≤ a.val := by
  have hv0 : a.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have hv1 : a.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
  omega

private lemma hasPmpMatch_pmp1234At2_swap01_iff {n : ℕ} (σ : Perm (Fin (n + 2)))
    (h01 : σ.symm 0 < σ.symm 1) {x : Fin (n + 2)} (hx : x ≠ σ.symm 1) :
    HasPmpMatch (Equiv.swap (0 : Fin (n + 2)) 1 * σ) MarkedPattern.pmp1234At2 x ↔
      HasPmpMatch σ MarkedPattern.pmp1234At2 x := by
  rw [hasPmpMatch_pmp1234At2_iff, hasPmpMatch_pmp1234At2_iff]
  by_cases hx0 : x = σ.symm 0
  · subst hx0
    constructor
    · rintro ⟨a, _, _, ha0, _, _, ha, _⟩
      simp only [Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at ha
      have ha' : (Equiv.swap (0 : Fin (n + 2)) 1 (σ a)).val < 1 := ha
      have h0' : Equiv.swap (0 : Fin (n + 2)) 1 (σ a) = 0 :=
        Fin.ext (Nat.lt_one_iff.mp ha')
      have hsa : σ a = 1 := (Equiv.swap (0 : Fin (n + 2)) 1).injective (by simp [h0'])
      have ha1 : a = σ.symm 1 := (Equiv.eq_symm_apply σ).mpr hsa
      exact absurd (ha1 ▸ ha0) h01.asymm
    · rintro ⟨a, _, _, _, _, _, ha, _⟩
      rw [Equiv.apply_symm_apply] at ha
      exact absurd ha (Fin.not_lt_zero _)
  · have hxs0 : σ x ≠ 0 := fun h ↦ hx0 (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
    have hxs1 : σ x ≠ 1 := fun h ↦ hx (σ.injective (h.trans (σ.apply_symm_apply 1).symm))
    have hge2 : 2 ≤ (σ x).val := two_le_of_ne_zero_one hxs0 hxs1
    refine exists₃_congr fun a k l ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
    simp only [Perm.mul_apply]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1' := (swap01_lt_iff_of_two_le (σ a) (σ x) hge2).mp h1
      have h2' := (swap01_lt_iff_of_two_le_left (σ x) (σ k) hge2).mp h2
      have hge2k : 2 ≤ (σ k).val := le_trans hge2 h2'.le
      have h3' := (swap01_lt_iff_of_two_le_left (σ k) (σ l) hge2k).mp h3
      exact ⟨h1', h2', h3'⟩
    · rintro ⟨h1, h2, h3⟩
      have h1' := (swap01_lt_iff_of_two_le (σ a) (σ x) hge2).mpr h1
      have h2' := (swap01_lt_iff_of_two_le_left (σ x) (σ k) hge2).mpr h2
      have hge2k : 2 ≤ (σ k).val := le_trans hge2 h2.le
      have h3' := (swap01_lt_iff_of_two_le_left (σ k) (σ l) hge2k).mpr h3
      exact ⟨h1', h2', h3'⟩

private lemma hasPmpMatch_pmp1243At2_swap01_iff {n : ℕ} (σ : Perm (Fin (n + 2)))
    (h01 : σ.symm 0 < σ.symm 1) {x : Fin (n + 2)} (hx : x ≠ σ.symm 1) :
    HasPmpMatch (Equiv.swap (0 : Fin (n + 2)) 1 * σ) MarkedPattern.pmp1243At2 x ↔
      HasPmpMatch σ MarkedPattern.pmp1243At2 x := by
  rw [hasPmpMatch_pmp1243At2_iff, hasPmpMatch_pmp1243At2_iff]
  by_cases hx0 : x = σ.symm 0
  · subst hx0
    constructor
    · rintro ⟨a, _, _, ha0, _, _, ha, _⟩
      simp only [Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at ha
      have ha' : (Equiv.swap (0 : Fin (n + 2)) 1 (σ a)).val < 1 := ha
      have h0' : Equiv.swap (0 : Fin (n + 2)) 1 (σ a) = 0 :=
        Fin.ext (Nat.lt_one_iff.mp ha')
      have hsa : σ a = 1 := (Equiv.swap (0 : Fin (n + 2)) 1).injective (by simp [h0'])
      have ha1 : a = σ.symm 1 := (Equiv.eq_symm_apply σ).mpr hsa
      exact absurd (ha1 ▸ ha0) h01.asymm
    · rintro ⟨a, _, _, _, _, _, ha, _⟩
      rw [Equiv.apply_symm_apply] at ha
      exact absurd ha (Fin.not_lt_zero _)
  · have hxs0 : σ x ≠ 0 := fun h ↦ hx0 (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
    have hxs1 : σ x ≠ 1 := fun h ↦ hx (σ.injective (h.trans (σ.apply_symm_apply 1).symm))
    have hge2 : 2 ≤ (σ x).val := two_le_of_ne_zero_one hxs0 hxs1
    refine exists₃_congr fun a k l ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
    simp only [Perm.mul_apply]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1' := (swap01_lt_iff_of_two_le (σ a) (σ x) hge2).mp h1
      have h2' := (swap01_lt_iff_of_two_le_left (σ x) (σ l) hge2).mp h2
      have hge2l : 2 ≤ (σ l).val := le_trans hge2 h2'.le
      have h3' := (swap01_lt_iff_of_two_le_left (σ l) (σ k) hge2l).mp h3
      exact ⟨h1', h2', h3'⟩
    · rintro ⟨h1, h2, h3⟩
      have h1' := (swap01_lt_iff_of_two_le (σ a) (σ x) hge2).mpr h1
      have h2' := (swap01_lt_iff_of_two_le_left (σ x) (σ l) hge2).mpr h2
      have hge2l : 2 ≤ (σ l).val := le_trans hge2 h2.le
      have h3' := (swap01_lt_iff_of_two_le_left (σ l) (σ k) hge2l).mpr h3
      exact ⟨h1', h2', h3'⟩

@[simp, grind =] theorem succAbove_symm_zero_deleteZero_succ {n : ℕ}
    (σ : Perm (Fin (n + 2))) :
    (σ.symm 0).succAbove ((deleteZero σ).symm 0) = σ.symm 1 := by
  apply σ.injective
  have h := succ_deleteZero σ ((deleteZero σ).symm 0)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, Equiv.apply_symm_apply]; rfl

/-- Deleting `1` (`Equiv.swap 0 1 * σ` then `deleteZero`) when `σ.symm 0 < σ.symm 1` preserves
`pmpCount pmp1234At2` up to an indicator for whether `σ` matches `pmp1234At2` at `σ.symm 1`. -/
theorem pmpCount_pmp1234At2_deleteOne_eq {n : ℕ} (σ : Perm (Fin (n + 2)))
    (h01 : σ.symm 0 < σ.symm 1) :
    pmpCount σ MarkedPattern.pmp1234At2 =
      pmpCount (deleteZero (Equiv.swap (0 : Fin (n + 2)) 1 * σ)) MarkedPattern.pmp1234At2 +
        if HasPmpMatch σ MarkedPattern.pmp1234At2 (σ.symm 1) then 1 else 0 := by
  let sw : Perm (Fin (n + 2)) := Equiv.swap 0 1
  let σ' := sw * σ
  have hσ'_symm0 : σ'.symm 0 = σ.symm 1 := by
    apply σ'.injective; simp [σ', sw]
  have hσ'_symm1 : σ'.symm 1 = σ.symm 0 := by
    apply σ'.injective; simp [σ', sw]
  have hw0_eq : (σ'.symm 0).succAbove ((deleteZero σ').symm 0) = σ.symm 0 := by
    rw [succAbove_symm_zero_deleteZero_succ, hσ'_symm1]
  have hw0_lt : ((deleteZero σ').symm 0).val < (σ'.symm 0).val := by
    have h1 : (σ'.symm 0).succAbove ((deleteZero σ').symm 0) < σ'.symm 0 := by
      rw [hw0_eq, hσ'_symm0]; exact h01
    by_contra hge
    have hle : σ'.symm 0 ≤ ((deleteZero σ').symm 0).castSucc := Fin.le_def.mpr (by simp; omega)
    have hsucc : σ'.symm 0 ≤ (σ'.symm 0).succAbove ((deleteZero σ').symm 0) := by
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      exact Fin.le_def.mpr (by simp; omega)
    exact not_lt_of_ge hsucc h1
  have hdel : pmpCount σ' MarkedPattern.pmp1234At2 =
      pmpCount (deleteZero σ') MarkedPattern.pmp1234At2 := by
    conv_lhs => rw [← insertZero_deleteZero σ']
    exact pmpCount_pmp1234At2_insertZero_of_symm_zero_lt (deleteZero σ') (σ'.symm 0) hw0_lt
  rw [← hdel, pmpCount_def, pmpCount_def]
  have hnot : ¬ HasPmpMatch σ' MarkedPattern.pmp1234At2 (σ.symm 1) := by
    rw [← hσ'_symm0]
    intro h
    rw [← insertZero_deleteZero σ'] at h
    exact hasPmpMatch_pmp1234At2_insertZero_self (deleteZero σ') (σ'.symm 0) h
  have herase : pmpMatchSet σ MarkedPattern.pmp1234At2 \ {σ.symm 1} =
      pmpMatchSet σ' MarkedPattern.pmp1234At2 := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_pmpMatchSet_iff]
    constructor
    · rintro ⟨hx, hne⟩
      exact (hasPmpMatch_pmp1234At2_swap01_iff σ h01 hne).mpr hx
    · intro hx
      have hne : x ≠ σ.symm 1 := fun h ↦ hnot (h ▸ hx)
      exact ⟨(hasPmpMatch_pmp1234At2_swap01_iff σ h01 hne).mp hx, hne⟩
  split_ifs with hm
  · have hm' : σ.symm 1 ∈ pmpMatchSet σ MarkedPattern.pmp1234At2 :=
      (mem_pmpMatchSet_iff _ _ _).mpr hm
    rw [← Finset.card_erase_add_one hm', ← Finset.sdiff_singleton_eq_erase, herase]
  · have hm' : σ.symm 1 ∉ pmpMatchSet σ MarkedPattern.pmp1234At2 := by
      rw [mem_pmpMatchSet_iff]; exact hm
    rw [← Finset.erase_eq_self.mpr hm', ← Finset.sdiff_singleton_eq_erase, herase, add_zero]

/-- Deleting `1` (`Equiv.swap 0 1 * σ` then `deleteZero`) when `σ.symm 0 < σ.symm 1` preserves
`pmpCount pmp1243At2` up to an indicator for whether `σ` matches `pmp1243At2` at `σ.symm 1`. -/
theorem pmpCount_pmp1243At2_deleteOne_eq {n : ℕ} (σ : Perm (Fin (n + 2)))
    (h01 : σ.symm 0 < σ.symm 1) :
    pmpCount σ MarkedPattern.pmp1243At2 =
      pmpCount (deleteZero (Equiv.swap (0 : Fin (n + 2)) 1 * σ)) MarkedPattern.pmp1243At2 +
        if HasPmpMatch σ MarkedPattern.pmp1243At2 (σ.symm 1) then 1 else 0 := by
  let sw : Perm (Fin (n + 2)) := Equiv.swap 0 1
  let σ' := sw * σ
  have hσ'_symm0 : σ'.symm 0 = σ.symm 1 := by
    apply σ'.injective; simp [σ', sw]
  have hσ'_symm1 : σ'.symm 1 = σ.symm 0 := by
    apply σ'.injective; simp [σ', sw]
  have hw0_eq : (σ'.symm 0).succAbove ((deleteZero σ').symm 0) = σ.symm 0 := by
    rw [succAbove_symm_zero_deleteZero_succ, hσ'_symm1]
  have hw0_lt : ((deleteZero σ').symm 0).val < (σ'.symm 0).val := by
    have h1 : (σ'.symm 0).succAbove ((deleteZero σ').symm 0) < σ'.symm 0 := by
      rw [hw0_eq, hσ'_symm0]; exact h01
    by_contra hge
    have hle : σ'.symm 0 ≤ ((deleteZero σ').symm 0).castSucc := Fin.le_def.mpr (by simp; omega)
    have hsucc : σ'.symm 0 ≤ (σ'.symm 0).succAbove ((deleteZero σ').symm 0) := by
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      exact Fin.le_def.mpr (by simp; omega)
    exact not_lt_of_ge hsucc h1
  have hdel : pmpCount σ' MarkedPattern.pmp1243At2 =
      pmpCount (deleteZero σ') MarkedPattern.pmp1243At2 := by
    conv_lhs => rw [← insertZero_deleteZero σ']
    exact pmpCount_pmp1243At2_insertZero_of_symm_zero_lt (deleteZero σ') (σ'.symm 0) hw0_lt
  rw [← hdel, pmpCount_def, pmpCount_def]
  have hnot : ¬ HasPmpMatch σ' MarkedPattern.pmp1243At2 (σ.symm 1) := by
    rw [← hσ'_symm0]
    intro h
    rw [← insertZero_deleteZero σ'] at h
    exact hasPmpMatch_pmp1243At2_insertZero_self (deleteZero σ') (σ'.symm 0) h
  have herase : pmpMatchSet σ MarkedPattern.pmp1243At2 \ {σ.symm 1} =
      pmpMatchSet σ' MarkedPattern.pmp1243At2 := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_pmpMatchSet_iff]
    constructor
    · rintro ⟨hx, hne⟩
      exact (hasPmpMatch_pmp1243At2_swap01_iff σ h01 hne).mpr hx
    · intro hx
      have hne : x ≠ σ.symm 1 := fun h ↦ hnot (h ▸ hx)
      exact ⟨(hasPmpMatch_pmp1243At2_swap01_iff σ h01 hne).mp hx, hne⟩
  split_ifs with hm
  · have hm' : σ.symm 1 ∈ pmpMatchSet σ MarkedPattern.pmp1243At2 :=
      (mem_pmpMatchSet_iff _ _ _).mpr hm
    rw [← Finset.card_erase_add_one hm', ← Finset.sdiff_singleton_eq_erase, herase]
  · have hm' : σ.symm 1 ∉ pmpMatchSet σ MarkedPattern.pmp1243At2 := by
      rw [mem_pmpMatchSet_iff]; exact hm
    rw [← Finset.erase_eq_self.mpr hm', ← Finset.sdiff_singleton_eq_erase, herase, add_zero]

end LastAscentDescent

/-! ### 2. Refined Generating Polynomials -/

namespace MarkedPattern

section RefinedPolynomials

/-- Kernel helper: `pmpCount σ τ = 0` when no position `ℓ` matches `τ`. -/
theorem pmpCount_eq_zero_of_forall_not {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern)
    (h : ∀ ℓ : Fin n, ¬ HasPmpMatch σ τ ℓ) : pmpCount σ τ = 0 := by
  rw [pmpCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ℓ hℓ
  rw [mem_pmpMatchSet_iff] at hℓ
  exact h ℓ hℓ

/-- Refined generating polynomial `P_{n, τ_1, s}(x)` summing `x^{pmp_{τ_1}(σ)}` over
permutations `σ ∈ S_n` with `lastAscentPos σ = s`. -/
noncomputable def genPoly1234At2ByAscent (n s : ℕ) : Polynomial ℕ :=
  ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = s),
    Polynomial.X ^ (pmpCount σ pmp1234At2)

theorem genPoly1234At2ByAscent_def (n s : ℕ) :
    genPoly1234At2ByAscent n s =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = s),
        Polynomial.X ^ (pmpCount σ pmp1234At2) := rfl

/-- Refined generating polynomial `P_{n, τ_1, s, t}(x)` summing `x^{pmp_{τ_1}(σ)}` over
permutations `σ ∈ S_n` with `lastAscentPos σ = s` and `σ_t = 1` (1-indexed `s` and `t`). -/
noncomputable def genPoly1234At2ByAscentMin (n s t : ℕ) : Polynomial ℕ :=
  ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter
      (fun σ ↦ lastAscentPos σ = s ∧ ∃ h : 0 < n, (σ.symm ⟨0, h⟩).val + 1 = t),
    Polynomial.X ^ (pmpCount σ pmp1234At2)

theorem genPoly1234At2ByAscentMin_def (n s t : ℕ) :
    genPoly1234At2ByAscentMin n s t =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter
          (fun σ ↦ lastAscentPos σ = s ∧ ∃ h : 0 < n, (σ.symm ⟨0, h⟩).val + 1 = t),
        Polynomial.X ^ (pmpCount σ pmp1234At2) := rfl

theorem genPoly1234At2ByAscentMin_succ (n s t : ℕ) :
    genPoly1234At2ByAscentMin (n + 1) s t =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin (n + 1)))).filter
          (fun σ ↦ lastAscentPos σ = s ∧ (σ.symm 0).val + 1 = t),
        Polynomial.X ^ (pmpCount σ pmp1234At2) := by
  rw [genPoly1234At2ByAscentMin_def]
  exact Finset.sum_congr (by ext; simp [Nat.succ_pos n]) fun _ _ ↦ rfl

/-- Refined generating polynomial `P_{n, τ_2, s}(x)` summing `x^{pmp_{τ_2}(σ)}` over
permutations `σ ∈ S_n` with `lastDescentPos σ = s`. -/
noncomputable def genPoly1243At2ByDescent (n s : ℕ) : Polynomial ℕ :=
  ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = s),
    Polynomial.X ^ (pmpCount σ pmp1243At2)

theorem genPoly1243At2ByDescent_def (n s : ℕ) :
    genPoly1243At2ByDescent n s =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = s),
        Polynomial.X ^ (pmpCount σ pmp1243At2) := rfl

/-- Refined generating polynomial `P_{n, τ_2, s, t}(x)` summing `x^{pmp_{τ_2}(σ)}` over
permutations `σ ∈ S_n` with `lastDescentPos σ = s` and `σ_t = 1` (1-indexed `s` and `t`). -/
noncomputable def genPoly1243At2ByDescentMin (n s t : ℕ) : Polynomial ℕ :=
  ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter
      (fun σ ↦ lastDescentPos σ = s ∧ ∃ h : 0 < n, (σ.symm ⟨0, h⟩).val + 1 = t),
    Polynomial.X ^ (pmpCount σ pmp1243At2)

theorem genPoly1243At2ByDescentMin_def (n s t : ℕ) :
    genPoly1243At2ByDescentMin n s t =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter
          (fun σ ↦ lastDescentPos σ = s ∧ ∃ h : 0 < n, (σ.symm ⟨0, h⟩).val + 1 = t),
        Polynomial.X ^ (pmpCount σ pmp1243At2) := rfl

theorem genPoly1243At2ByDescentMin_succ (n s t : ℕ) :
    genPoly1243At2ByDescentMin (n + 1) s t =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin (n + 1)))).filter
          (fun σ ↦ lastDescentPos σ = s ∧ (σ.symm 0).val + 1 = t),
        Polynomial.X ^ (pmpCount σ pmp1243At2) := by
  rw [genPoly1243At2ByDescentMin_def]
  exact Finset.sum_congr (by ext; simp [Nat.succ_pos n]) fun _ _ ↦ rfl

/-- In `S_n`, the `pmp`-generating polynomial of `1\underline{2}34` decomposes over
`s = lastAscentPos σ` as `1 + ∑_{s=1}^{n-1} P_{n, τ_1, s}(x)`. -/
theorem pmpGenPoly_pmp1234At2 (n : ℕ) :
    pmp1234At2.pmpGenPoly n = 1 + ∑ s ∈ Finset.Icc 1 (n - 1), genPoly1234At2ByAscent n s := by
  have hpart : (Finset.univ : Finset (Perm (Fin n))) =
      (Finset.Icc 0 (n - 1)).biUnion
        (fun s ↦ Finset.univ.filter (fun σ : Perm (Fin n) ↦ lastAscentPos σ = s)) := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, true_and,
      true_iff]
    exact ⟨lastAscentPos σ, ⟨Nat.zero_le _, lastAscentPos_le σ⟩, rfl⟩
  have hdisj : (Finset.Icc 0 (n - 1) : Set ℕ).PairwiseDisjoint
      (fun s ↦ (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = s)) := by
    intro s₁ _ s₂ _ hne
    change Disjoint ((Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = s₁))
      ((Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = s₂))
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [pmpGenPoly_def, hpart, Finset.sum_biUnion hdisj]
  have hIcc : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h0_not : 0 ∉ Finset.Icc 1 (n - 1) := by simp
  rw [hIcc, Finset.sum_insert h0_not]
  congr 1
  have hrev_set : (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = 0) =
      {Fin.revPerm} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      lastAscentPos_eq_zero_iff_eq_revPerm]
  rw [hrev_set, Finset.sum_singleton]
  have hcnt : pmpCount (Fin.revPerm : Perm (Fin n)) pmp1234At2 = 0 := by
    refine pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ ?_
    rw [hasPmpMatch_pmp1234At2_iff]
    rintro ⟨i, _, _, hiℓ, _, _, hvi, _⟩
    exact lt_asymm hvi (Fin.rev_lt_rev.mpr hiℓ)
  rw [hcnt, pow_zero]

/-- In `S_n`, the `pmp`-generating polynomial of `1\underline{2}43` decomposes over
`s = lastDescentPos σ` as `1 + ∑_{s=1}^{n-1} P_{n, τ_2, s}(x)`. -/
theorem pmpGenPoly_pmp1243At2 (n : ℕ) :
    pmp1243At2.pmpGenPoly n = 1 + ∑ s ∈ Finset.Icc 1 (n - 1), genPoly1243At2ByDescent n s := by
  have hpart : (Finset.univ : Finset (Perm (Fin n))) =
      (Finset.Icc 0 (n - 1)).biUnion
        (fun s ↦ Finset.univ.filter (fun σ : Perm (Fin n) ↦ lastDescentPos σ = s)) := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, true_and,
      true_iff]
    exact ⟨lastDescentPos σ, ⟨Nat.zero_le _, lastDescentPos_le σ⟩, rfl⟩
  have hdisj : (Finset.Icc 0 (n - 1) : Set ℕ).PairwiseDisjoint
      (fun s ↦ (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = s)) := by
    intro s₁ _ s₂ _ hne
    change Disjoint ((Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = s₁))
      ((Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = s₂))
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [pmpGenPoly_def, hpart, Finset.sum_biUnion hdisj]
  have hIcc : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h0_not : 0 ∉ Finset.Icc 1 (n - 1) := by simp
  rw [hIcc, Finset.sum_insert h0_not]
  congr 1
  have hid_set : (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = 0) =
      {1} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      lastDescentPos_eq_zero_iff_eq_one]
  rw [hid_set, Finset.sum_singleton]
  have hcnt : pmpCount (1 : Perm (Fin n)) pmp1243At2 = 0 := by
    refine pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ ?_
    rw [hasPmpMatch_pmp1243At2_iff]
    rintro ⟨_, k, l, _, hℓk, hkl, _, _, hlk⟩
    simp only [Perm.one_apply] at hlk
    exact lt_asymm hkl hlk
  rw [hcnt, pow_zero]

/-- If `σ : Perm (Fin (n + 1))` has `lastAscentPos σ = s` (`1 ≤ s ≤ n`), then the 1-indexed
position `t = (σ.symm 0).val + 1` of `1` satisfies `1 ≤ t ≤ s` or `t = n + 1`. -/
theorem pos_zero_mem_of_lastAscentPos_eq {n s : ℕ} (hs : 1 ≤ s) (_hsn : s ≤ n)
    {σ : Perm (Fin (n + 1))} (hlast : lastAscentPos σ = s) :
    (σ.symm 0).val + 1 ≤ s ∨ (σ.symm 0).val + 1 = n + 1 := by
  by_contra h
  push Not at h
  rcases h with ⟨hgt, hne⟩
  have hk_lt : (σ.symm 0).val + 1 < n + 1 := by
    have := (σ.symm 0).isLt; omega
  obtain ⟨_, _, hdesc⟩ := (lastAscentPos_eq_iff hs σ).mp hlast
  have hanti := hdesc (σ.symm 0).val (by omega) hk_lt
  have h0 : σ ⟨(σ.symm 0).val, (σ.symm 0).isLt⟩ = 0 := σ.apply_symm_apply 0
  rw [h0] at hanti
  exact Fin.not_lt_zero _ hanti

/-- If `σ : Perm (Fin (n + 1))` has `lastDescentPos σ = s` (`1 ≤ s ≤ n`), then the 1-indexed
position `t = (σ.symm 0).val + 1` of `1` satisfies `1 ≤ t ≤ s - 1` or `t = s + 1`. -/
theorem pos_zero_mem_of_lastDescentPos_eq {n s : ℕ} (hs : 1 ≤ s) (_hsn : s ≤ n)
    {σ : Perm (Fin (n + 1))} (hlast : lastDescentPos σ = s) :
    (σ.symm 0).val + 1 ≤ s - 1 ∨ (σ.symm 0).val + 1 = s + 1 := by
  obtain ⟨hs', hlt_desc, hasc⟩ := (lastDescentPos_eq_iff hs σ).mp hlast
  by_contra h
  push Not at h
  rcases h with ⟨hgt, hne⟩
  by_cases heq_s : (σ.symm 0).val + 1 = s
  · have h0 : σ ⟨s - 1, by omega⟩ = 0 := by
      have : (⟨s - 1, by omega⟩ : Fin (n + 1)) = σ.symm 0 := Fin.ext (by dsimp; omega)
      rw [this, Equiv.apply_symm_apply]
    rw [h0] at hlt_desc
    exact Fin.not_lt_zero _ hlt_desc
  · have hge_s1 : s + 1 ≤ (σ.symm 0).val := by omega
    have hlt_val : σ ⟨(σ.symm 0).val - 1, by omega⟩ < σ ⟨(σ.symm 0).val, (σ.symm 0).isLt⟩ := by
      have hk := hasc ((σ.symm 0).val - 1) (by omega) (by have := (σ.symm 0).isLt; omega)
      have hsub : (σ.symm 0).val - 1 + 1 = (σ.symm 0).val := by omega
      convert hk using 2
      exact Fin.ext (by dsimp; omega)
    have h0 : σ ⟨(σ.symm 0).val, (σ.symm 0).isLt⟩ = 0 := σ.apply_symm_apply 0
    rw [h0] at hlt_val
    exact Fin.not_lt_zero _ hlt_val

/-- Decomposition of `P_{n, τ_1, s}(x)` by the 1-indexed position of `1`: for `1 ≤ s ≤ n - 1`,
`P_{n, τ_1, s}(x) = P_{n, τ_1, s, n}(x) + ∑_{t=1}^s P_{n, τ_1, s, t}(x)`. -/
theorem genPoly1234At2ByAscent_eq_sum (n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n - 1) :
    genPoly1234At2ByAscent n s =
      genPoly1234At2ByAscentMin n s n + ∑ t ∈ Finset.Icc 1 s, genPoly1234At2ByAscentMin n s t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsm : s ≤ m := by omega
  have hsub : (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun σ ↦ lastAscentPos σ = s) =
      (insert (m + 1) (Finset.Icc 1 s)).biUnion (fun t ↦
        (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
          (fun σ ↦ lastAscentPos σ = s ∧ (σ.symm 0).val + 1 = t)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_Icc]
    constructor
    · intro hlast
      rcases pos_zero_mem_of_lastAscentPos_eq hs hsm hlast with hle | heqn
      · exact ⟨(σ.symm 0).val + 1, Or.inr ⟨Nat.succ_pos _, hle⟩, hlast, rfl⟩
      · exact ⟨m + 1, Or.inl rfl, hlast, heqn⟩
    · rintro ⟨_, _, hlast, _⟩; exact hlast
  have hdisj : ((insert (m + 1) (Finset.Icc 1 s) : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun t ↦
      (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun σ ↦ lastAscentPos σ = s ∧ (σ.symm 0).val + 1 = t)) := by
    intro t₁ _ t₂ _ hne
    change Disjoint ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun σ ↦ lastAscentPos σ = s ∧ (σ.symm 0).val + 1 = t₁))
      ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun σ ↦ lastAscentPos σ = s ∧ (σ.symm 0).val + 1 = t₂))
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)
  have hm_not : m + 1 ∉ Finset.Icc 1 s := by
    simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
  rw [genPoly1234At2ByAscent_def, hsub, Finset.sum_biUnion hdisj, Finset.sum_insert hm_not]
  simp only [genPoly1234At2ByAscentMin_succ]

/-- Decomposition of `P_{n, τ_2, s}(x)` by the 1-indexed position of `1`: for `1 ≤ s ≤ n - 1`,
`P_{n, τ_2, s}(x) = P_{n, τ_2, s, s+1}(x) + ∑_{t=1}^{s-1} P_{n, τ_2, s, t}(x)`. -/
theorem genPoly1243At2ByDescent_eq_sum (n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n - 1) :
    genPoly1243At2ByDescent n s =
      genPoly1243At2ByDescentMin n s (s + 1) +
        ∑ t ∈ Finset.Icc 1 (s - 1), genPoly1243At2ByDescentMin n s t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsm : s ≤ m := by omega
  have hsub : (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun σ ↦ lastDescentPos σ = s) =
      (insert (s + 1) (Finset.Icc 1 (s - 1))).biUnion (fun t ↦
        (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
          (fun σ ↦ lastDescentPos σ = s ∧ (σ.symm 0).val + 1 = t)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_Icc]
    constructor
    · intro hlast
      rcases pos_zero_mem_of_lastDescentPos_eq hs hsm hlast with hle | heqs
      · exact ⟨(σ.symm 0).val + 1, Or.inr ⟨Nat.succ_pos _, hle⟩, hlast, rfl⟩
      · exact ⟨s + 1, Or.inl rfl, hlast, heqs⟩
    · rintro ⟨_, _, hlast, _⟩; exact hlast
  have hdisj :
      ((insert (s + 1) (Finset.Icc 1 (s - 1)) : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun t ↦
        (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
          (fun σ ↦ lastDescentPos σ = s ∧ (σ.symm 0).val + 1 = t)) := by
    intro t₁ _ t₂ _ hne
    change Disjoint ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun σ ↦ lastDescentPos σ = s ∧ (σ.symm 0).val + 1 = t₁))
      ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun σ ↦ lastDescentPos σ = s ∧ (σ.symm 0).val + 1 = t₂))
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)
  have hs1_not : s + 1 ∉ Finset.Icc 1 (s - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
  rw [genPoly1243At2ByDescent_def, hsub, Finset.sum_biUnion hdisj, Finset.sum_insert hs1_not]
  simp only [genPoly1243At2ByDescentMin_succ]

end RefinedPolynomials

end MarkedPattern

end Papers.arxiv_2102_03867
