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

public import Papers.arxiv_2102_03867.Defs

import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.List.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Extremal Positional Marked Pattern Matches (Claim 12)

Formalization of Claim 12 of `arXiv:2102.03867v4` (`pmp.tex`,
lines 603–642): bounds on positional match indices, outer position/value sets, deleted-mark and
extracted outer words, and the exact characterization `pmpCount_eq_sub_add_one_iff` of
permutations attaining the maximum `τ`-match count `n - τ.size + 1`.

## Main declarations

- `mark_le_of_hasPmpMatch`, `size_le_of_hasPmpMatch`,
  `pmpCount_le_sub_add_one`, `pmpCount_eq_zero_of_lt`.
- `MarkedPattern.outerPositionsList`, `MarkedPattern.outerPositions`,
  `MarkedPattern.outerValues`, `MarkedPattern.deletedMarkWord`, `outerPermWord`.
- `pmpCount_eq_sub_add_one_iff` (**Claim 12**).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

section MaximalMatchBounds

/-- Every `τ`-match position `i` of `σ : Perm (Fin n)` satisfies `τ.mark.val ≤ i.val` and
`i.val ≤ n - τ.size + τ.mark.val`. -/
theorem mark_le_of_hasPmpMatch {n : ℕ} {σ : Perm (Fin n)} {τ : MarkedPattern} {i : Fin n}
    (h : HasPmpMatch σ τ i) :
    τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val := by
  rw [hasPmpMatch_iff] at h
  rcases h with ⟨e, hmark, _⟩
  have hsz : τ.size = τ.pattern.size := MarkedPattern.size_def τ
  let m : Fin τ.size := τ.mark.cast hsz.symm
  have hm_eq : e m = i := hmark
  have hm_val : m.val = τ.mark.val := rfl
  have hleft : τ.mark.val ≤ i.val := by
    have hcard : (Finset.Iio m).card ≤ (Finset.Iio i).card := by
      refine Finset.card_le_card_of_injOn e (fun j hj ↦ ?_) (fun a _ b _ hab ↦ e.injective hab)
      simp only [Finset.coe_Iio, Set.mem_Iio] at hj ⊢
      exact hm_eq ▸ e.strictMono hj
    simpa [Fin.card_Iio, hm_val] using hcard
  have hright : τ.size - 1 - τ.mark.val ≤ n - 1 - i.val := by
    have hcard : (Finset.Ioi m).card ≤ (Finset.Ioi i).card := by
      refine Finset.card_le_card_of_injOn e (fun j hj ↦ ?_) (fun a _ b _ hab ↦ e.injective hab)
      simp only [Finset.coe_Ioi, Set.mem_Ioi] at hj ⊢
      exact hm_eq ▸ e.strictMono hj
    simpa [Fin.card_Ioi, hm_val] using hcard
  have hle_n : τ.size ≤ n := by
    have hcard : (Finset.univ : Finset (Fin τ.size)).card ≤
        (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card_of_injOn e (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ hab ↦ e.injective hab)
    simpa using hcard
  have hm_lt : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
  have hi_lt : i.val < n := i.isLt
  exact ⟨hleft, by omega⟩

/-- Every `τ`-match of `σ : Perm (Fin n)` forces `τ.size ≤ n`. -/
theorem size_le_of_hasPmpMatch {n : ℕ} {σ : Perm (Fin n)} {τ : MarkedPattern} {i : Fin n}
    (h : HasPmpMatch σ τ i) : τ.size ≤ n := by
  rw [hasPmpMatch_iff] at h
  rcases h with ⟨e, _, _⟩
  have hcard : (Finset.univ : Finset (Fin τ.size)).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card_of_injOn e (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ e.injective hab)
  simpa using hcard

/-- For any `τ : MarkedPattern` and `σ : Perm (Fin n)` with `τ.size ≤ n`,
`pmp_τ(σ) ≤ n - τ.size + 1`. -/
theorem pmpCount_le_sub_add_one {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern)
    (hle : τ.size ≤ n) : pmpCount σ τ ≤ n - τ.size + 1 := by
  rw [pmpCount_def, pmpMatchSet_def]
  have hsub : Finset.univ.filter (HasPmpMatch σ τ) ⊆
      Finset.univ.filter (fun i : Fin n ↦
        τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact mark_le_of_hasPmpMatch hi
  refine (Finset.card_le_card hsub).trans ?_
  have hsz : τ.size = τ.pattern.size := MarkedPattern.size_def τ
  have hm : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
  let f : Fin (n - τ.size + 1) → Fin n := fun j ↦
    ⟨τ.mark.val + j.val, by have hj : j.val < n - τ.size + 1 := j.isLt; omega⟩
  have hsurj : Finset.univ.filter (fun i : Fin n ↦
      τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val) ⊆ Finset.univ.image f := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hi ⊢
    refine ⟨⟨i.val - τ.mark.val, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
  exact (Finset.card_le_card hsurj).trans ((Finset.card_image_le).trans (by simp))

/-- When `n < τ.size`, every `σ : Perm (Fin n)` has `pmp_τ(σ) = 0`. -/
theorem pmpCount_eq_zero_of_lt {n : ℕ} (σ : Perm (Fin n)) {τ : MarkedPattern}
    (hlt : n < τ.size) : pmpCount σ τ = 0 := by
  rw [pmpCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [mem_pmpMatchSet_iff] at hi
  exact not_le_of_gt hlt (size_le_of_hasPmpMatch hi)

end MaximalMatchBounds

namespace MarkedPattern

section OuterData

/-- The ordered list of `τ.size - 1` outer positions in `Fin n` (the `τ.mark.val` positions below
`τ.mark.val` followed by the `τ.size - 1 - τ.mark.val` positions above `n - τ.size + τ.mark.val`).
-/
def outerPositionsList (n : ℕ) (τ : MarkedPattern) : List (Fin n) :=
  (List.finRange n).filter
    (fun i : Fin n ↦ decide (i.val < τ.mark.val ∨ n - τ.size + τ.mark.val < i.val))

/-- The finset of outer positions in `Fin n` for `τ`. -/
def outerPositions (n : ℕ) (τ : MarkedPattern) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.val < τ.mark.val ∨ n - τ.size + τ.mark.val < i.val)

/-- The finset of outer values in `Fin n` for `τ`: values `< (τ.pattern.perm τ.mark).val`
and values `> n - τ.size + (τ.pattern.perm τ.mark).val`. -/
def outerValues (n : ℕ) (τ : MarkedPattern) : Finset (Fin n) :=
  Finset.univ.filter (fun y : Fin n ↦
    y.val < (τ.pattern.perm τ.mark).val ∨
      n - τ.size + (τ.pattern.perm τ.mark).val < y.val)

/-- The deleted-mark pattern word `[τ_0, ..., τ_{ℓ-1}, τ_{ℓ+1}, ..., τ_{k-1}]` as a list in
`Fin τ.pattern.size`. -/
def deletedMarkWord (τ : MarkedPattern) : List (Fin τ.pattern.size) :=
  ((List.finRange τ.pattern.size).filter (fun j : Fin τ.pattern.size ↦ decide (j ≠ τ.mark))).map
    τ.pattern.perm

theorem outerPositionsList_def (n : ℕ) (τ : MarkedPattern) :
    outerPositionsList n τ =
      (List.finRange n).filter
        (fun i : Fin n ↦ decide (i.val < τ.mark.val ∨ n - τ.size + τ.mark.val < i.val)) := rfl

theorem outerPositions_def (n : ℕ) (τ : MarkedPattern) :
    outerPositions n τ =
      Finset.univ.filter
        (fun i : Fin n ↦ i.val < τ.mark.val ∨ n - τ.size + τ.mark.val < i.val) := rfl

theorem outerValues_def (n : ℕ) (τ : MarkedPattern) :
    outerValues n τ =
      Finset.univ.filter (fun y : Fin n ↦
        y.val < (τ.pattern.perm τ.mark).val ∨
          n - τ.size + (τ.pattern.perm τ.mark).val < y.val) := rfl

theorem deletedMarkWord_def (τ : MarkedPattern) :
    deletedMarkWord τ =
      ((List.finRange τ.pattern.size).filter
        (fun j : Fin τ.pattern.size ↦ decide (j ≠ τ.mark))).map τ.pattern.perm := rfl

@[simp, grind =] theorem mem_outerPositionsList {n : ℕ} {τ : MarkedPattern} {i : Fin n} :
    i ∈ outerPositionsList n τ ↔
      i.val < τ.mark.val ∨ n - τ.size + τ.mark.val < i.val := by
  simp [outerPositionsList_def]

@[simp, grind =] theorem mem_outerPositions {n : ℕ} {τ : MarkedPattern} {i : Fin n} :
    i ∈ outerPositions n τ ↔ i.val < τ.mark.val ∨ n - τ.size + τ.mark.val < i.val := by
  simp [outerPositions_def]

@[simp, grind =] theorem mem_outerValues {n : ℕ} {τ : MarkedPattern} {y : Fin n} :
    y ∈ outerValues n τ ↔
      y.val < (τ.pattern.perm τ.mark).val ∨
        n - τ.size + (τ.pattern.perm τ.mark).val < y.val := by
  simp [outerValues_def]

theorem nodup_outerPositionsList (n : ℕ) (τ : MarkedPattern) :
    (outerPositionsList n τ).Nodup :=
  (List.nodup_finRange n).filter _

theorem nodup_deletedMarkWord (τ : MarkedPattern) :
    (deletedMarkWord τ).Nodup :=
  ((List.nodup_finRange τ.pattern.size).filter _).map τ.pattern.perm.injective

theorem toFinset_outerPositionsList (n : ℕ) (τ : MarkedPattern) :
    (outerPositionsList n τ).toFinset = outerPositions n τ := by
  ext i; simp

theorem pairwise_lt_outerPositionsList (n : ℕ) (τ : MarkedPattern) :
    (outerPositionsList n τ).Pairwise (· < ·) := by
  rw [outerPositionsList_def]
  exact (List.pairwise_lt_finRange n).filter _

/-- For `τ.size ≤ n`, `outerPositionsList n τ` has length `τ.size - 1`. -/
theorem length_outerPositionsList {n : ℕ} {τ : MarkedPattern} (hle : τ.size ≤ n) :
    (outerPositionsList n τ).length = τ.size - 1 := by
  rw [← List.toFinset_card_of_nodup (nodup_outerPositionsList n τ), toFinset_outerPositionsList]
  have hsz : τ.size = τ.pattern.size := size_def τ
  have hm : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
  have hcomp : (outerPositions n τ)ᶜ =
      Finset.univ.filter (fun i : Fin n ↦
        τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val) := by
    ext i; simp only [Finset.mem_compl, mem_outerPositions, Finset.mem_filter, Finset.mem_univ,
      true_and]; omega
  have hcard_c : (outerPositions n τ)ᶜ.card = n - τ.size + 1 := by
    rw [hcomp]
    let f : Fin (n - τ.size + 1) → Fin n := fun j ↦ ⟨τ.mark.val + j.val, by omega⟩
    have hf : Function.Injective f := fun a b hab ↦ Fin.ext (by
      have := congrArg Fin.val hab; dsimp [f] at this; omega)
    have heq : Finset.univ.filter (fun i : Fin n ↦
        τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val) = Finset.univ.image f := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨i.val - τ.mark.val, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩,
        fun ⟨j, hj⟩ ↦ by
          have hv := congrArg Fin.val hj; dsimp [f] at hv
          have := j.isLt; exact ⟨by omega, by omega⟩⟩
    rw [heq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hsum : (outerPositions n τ).card + (outerPositions n τ)ᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  rw [hcard_c] at hsum; omega

/-- For `τ.size ≤ n`, `outerPositions n τ` has cardinality `τ.size - 1`. -/
theorem card_outerPositions {n : ℕ} {τ : MarkedPattern} (hle : τ.size ≤ n) :
    (outerPositions n τ).card = τ.size - 1 := by
  rw [← toFinset_outerPositionsList, List.toFinset_card_of_nodup (nodup_outerPositionsList n τ),
    length_outerPositionsList hle]

/-- For `τ.size ≤ n`, `outerValues n τ` has cardinality `τ.size - 1`. -/
theorem card_outerValues {n : ℕ} {τ : MarkedPattern} (hle : τ.size ≤ n) :
    (outerValues n τ).card = τ.size - 1 := by
  let v := (τ.pattern.perm τ.mark).val
  have hsz : τ.size = τ.pattern.size := size_def τ
  have hv : v < τ.size := by rw [hsz]; exact (τ.pattern.perm τ.mark).isLt
  have hcomp : (outerValues n τ)ᶜ =
      Finset.univ.filter (fun y : Fin n ↦ v ≤ y.val ∧ y.val ≤ n - τ.size + v) := by
    ext y; simp only [Finset.mem_compl, mem_outerValues, Finset.mem_filter, Finset.mem_univ,
      true_and]; change ¬ (y.val < v ∨ n - τ.size + v < y.val) ↔ _; omega
  have hcard_c : (outerValues n τ)ᶜ.card = n - τ.size + 1 := by
    rw [hcomp]
    let f : Fin (n - τ.size + 1) → Fin n := fun j ↦ ⟨v + j.val, by omega⟩
    have hf : Function.Injective f := fun a b hab ↦ Fin.ext (by
      have := congrArg Fin.val hab; dsimp [f] at this; omega)
    have heq : Finset.univ.filter (fun y : Fin n ↦ v ≤ y.val ∧ y.val ≤ n - τ.size + v) =
        Finset.univ.image f := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨y.val - v, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩,
        fun ⟨j, hj⟩ ↦ by
          have hyv := congrArg Fin.val hj; dsimp [f] at hyv
          have := j.isLt; exact ⟨by omega, by omega⟩⟩
    rw [heq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hsum : (outerValues n τ).card + (outerValues n τ)ᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  rw [hcard_c] at hsum; omega

/-- Length of `deletedMarkWord τ` equals `τ.size - 1`. -/
theorem length_deletedMarkWord (τ : MarkedPattern) :
    (deletedMarkWord τ).length = τ.size - 1 := by
  rw [deletedMarkWord_def, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange τ.pattern.size).filter _), size_def]
  have hset : ((List.finRange τ.pattern.size).filter
      (fun j : Fin τ.pattern.size ↦ decide (j ≠ τ.mark))).toFinset =
      Finset.univ.erase τ.mark := by
    ext j; simp
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

end OuterData

end MarkedPattern

section Claim12

/-- The extracted outer word `[σ_0, ..., σ_{ℓ-1}, σ_{n-k+ℓ+1}, ..., σ_{n-1}]` of `σ`. -/
def outerPermWord {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) : List (Fin n) :=
  (MarkedPattern.outerPositionsList n τ).map σ

theorem outerPermWord_def {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) :
    outerPermWord σ τ = (MarkedPattern.outerPositionsList n τ).map σ := rfl

theorem nodup_outerPermWord {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) :
    (outerPermWord σ τ).Nodup :=
  (MarkedPattern.nodup_outerPositionsList n τ).map σ.injective

theorem length_outerPermWord {n : ℕ} {σ : Perm (Fin n)} {τ : MarkedPattern} (hle : τ.size ≤ n) :
    (outerPermWord σ τ).length = τ.size - 1 := by
  rw [outerPermWord_def, List.length_map, MarkedPattern.length_outerPositionsList hle]

/-- Canonical position map `Fin (τ.size - 1) → Fin n` enumerating `outerPositionsList n τ` in
strictly increasing order. -/
def outerPosMap (n : ℕ) (τ : MarkedPattern) (hle : τ.size ≤ n) :
    Fin (τ.size - 1) → Fin n :=
  fun r ↦ (MarkedPattern.outerPositionsList n τ)[r.val]'(by
    rw [MarkedPattern.length_outerPositionsList hle]; exact r.isLt)

theorem outerPosMap_strictMono {n : ℕ} (τ : MarkedPattern) (hle : τ.size ≤ n) :
    StrictMono (outerPosMap n τ hle) := fun a b hab ↦
  (List.pairwise_iff_getElem.mp (MarkedPattern.pairwise_lt_outerPositionsList n τ))
    a.val b.val (by rw [MarkedPattern.length_outerPositionsList hle]; exact a.isLt)
    (by rw [MarkedPattern.length_outerPositionsList hle]; exact b.isLt) hab

theorem outerPosMap_val {n : ℕ} (τ : MarkedPattern) (hle : τ.size ≤ n)
    (r : Fin (τ.size - 1)) :
    (outerPosMap n τ hle r).val =
      if r.val < τ.mark.val then r.val else r.val + (n - τ.size + 1) := by
  have hsz : τ.size = τ.pattern.size := MarkedPattern.size_def τ
  have hm : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
  have h1 : MarkedPattern.outerPositionsList n τ =
      (List.finRange n).take τ.mark.val ++
        ((List.finRange n).drop (n - τ.size + τ.mark.val + 1)) := by
    rw [MarkedPattern.outerPositionsList_def]
    have hp1 : ((List.finRange n).filter (fun x : Fin n ↦
        decide (x.val < τ.mark.val ∨ n - τ.size + τ.mark.val < x.val))).SortedLT :=
      ((List.pairwise_lt_finRange n).filter _).sortedLT
    have hsplit : List.finRange n =
        (List.finRange n).take τ.mark.val ++
          (((List.finRange n).drop τ.mark.val).take (n - τ.size + 1) ++
            (List.finRange n).drop (n - τ.size + τ.mark.val + 1)) := by
      conv_lhs => rw [← List.take_append_drop τ.mark.val (List.finRange n)]
      congr 1
      have hdrop : (List.finRange n).drop τ.mark.val =
          ((List.finRange n).drop τ.mark.val).take (n - τ.size + 1) ++
            ((List.finRange n).drop τ.mark.val).drop (n - τ.size + 1) :=
        (List.take_append_drop (n - τ.size + 1) ((List.finRange n).drop τ.mark.val)).symm
      rw [List.drop_drop, show τ.mark.val + (n - τ.size + 1) = n - τ.size + τ.mark.val + 1 by omega]
        at hdrop
      exact hdrop
    have hsub : ((List.finRange n).take τ.mark.val ++
        (List.finRange n).drop (n - τ.size + τ.mark.val + 1)).Sublist (List.finRange n) := by
      conv_rhs => rw [hsplit]
      exact (List.Sublist.refl _).append (List.sublist_append_right _ _)
    have hp2 : ((List.finRange n).take τ.mark.val ++
        (List.finRange n).drop (n - τ.size + τ.mark.val + 1)).SortedLT :=
      ((List.pairwise_lt_finRange n).sublist hsub).sortedLT
    refine List.SortedLT.eq_of_mem_iff hp1 hp2 fun x ↦ ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_append]
    constructor
    · rintro (hx | hx)
      · left; rw [List.mem_iff_getElem]; refine ⟨x.val, by simp; omega, by simp⟩
      · right; rw [List.mem_iff_getElem]
        refine ⟨x.val - (n - τ.size + τ.mark.val + 1), by simp; omega, ?_⟩
        simp only [List.getElem_drop, List.getElem_finRange]; exact Fin.ext (by dsimp; omega)
    · rintro (hx | hx)
      · left; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨k, hk, rfl⟩
        simp only [List.getElem_take, List.getElem_finRange, Fin.cast_mk, Fin.val_mk]
        simp only [List.length_take, List.length_finRange] at hk; omega
      · right; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨k, hk, rfl⟩; simp at hk ⊢; omega
  dsimp only [outerPosMap]
  have htake_len : ((List.finRange n).take τ.mark.val).length = τ.mark.val := by
    rw [List.length_take, List.length_finRange]; omega
  simp_rw [h1]
  by_cases hr : r.val < τ.mark.val
  · rw [List.getElem_append_left (by omega)]; simp [hr]
  · rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_finRange]
    simp only [Fin.val_cast, hr, ↓reduceIte, htake_len]; omega

/-- Canonical index map `Fin (τ.size - 1) → Fin τ.pattern.size` enumerating
`Finset.univ.erase τ.mark` in strictly increasing order. -/
def delMarkIdx (τ : MarkedPattern) (r : Fin (τ.size - 1)) : Fin τ.pattern.size :=
  ⟨if r.val < τ.mark.val then r.val else r.val + 1, by
    have hr : r.val < τ.size - 1 := r.isLt
    have hsz : τ.size = τ.pattern.size := MarkedPattern.size_def τ
    have hm : τ.mark.val < τ.pattern.size := τ.mark.isLt
    split_ifs <;> omega⟩

theorem delMarkIdx_strictMono (τ : MarkedPattern) : StrictMono (delMarkIdx τ) := by
  intro a b hab; dsimp only [delMarkIdx, Fin.lt_def]
  have hab' : a.val < b.val := hab
  have hsz := MarkedPattern.size_def τ; have hm := τ.mark.isLt
  have ha_lt := a.isLt; have hb_lt := b.isLt
  by_cases ha : a.val < τ.mark.val <;> by_cases hb : b.val < τ.mark.val <;> simp [ha, hb] <;> omega

theorem delMarkIdx_ne_mark (τ : MarkedPattern) (r : Fin (τ.size - 1)) :
    delMarkIdx τ r ≠ τ.mark := by
  intro h; have hv := congrArg Fin.val h; dsimp only [delMarkIdx] at hv; split_ifs at hv <;> omega

theorem delMarkIdx_lt_mark_iff (τ : MarkedPattern) (r : Fin (τ.size - 1)) :
    delMarkIdx τ r < τ.mark ↔ r.val < τ.mark.val := by
  dsimp only [delMarkIdx, Fin.lt_def]
  have hsz := MarkedPattern.size_def τ; have hr := r.isLt; have hm := τ.mark.isLt
  by_cases h : r.val < τ.mark.val
  · simp only [h, ↓reduceIte, iff_true]; exact h
  · simp only [h, ↓reduceIte, not_lt, iff_false]; change τ.mark.val ≤ r.val + 1; omega

theorem getElem_deletedMarkWord (τ : MarkedPattern) (r : Fin (τ.size - 1)) :
    (τ.deletedMarkWord)[r.val]'(by
      rw [MarkedPattern.length_deletedMarkWord]; exact r.isLt) =
      τ.pattern.perm (delMarkIdx τ r) := by
  have hfilt : ((List.finRange τ.pattern.size).filter
      (fun j : Fin τ.pattern.size ↦ decide (j ≠ τ.mark))) =
      (List.finRange (τ.size - 1)).map (delMarkIdx τ) := by
    have hm := τ.mark.isLt; have hsz := MarkedPattern.size_def τ
    have hp1 : ((List.finRange τ.pattern.size).filter
        (fun j : Fin τ.pattern.size ↦ decide (j ≠ τ.mark))).SortedLT :=
      ((List.pairwise_lt_finRange _).filter _).sortedLT
    have hp2 : ((List.finRange (τ.size - 1)).map (delMarkIdx τ)).SortedLT := by
      rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      exact (List.pairwise_lt_finRange _).imp (fun h ↦ delMarkIdx_strictMono τ h)
    refine List.SortedLT.eq_of_mem_iff hp1 hp2 fun x ↦ ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
    constructor
    · intro hne
      by_cases hx : x.val < τ.mark.val
      · refine ⟨⟨x.val, by omega⟩, Fin.ext (by simp [delMarkIdx, hx])⟩
      · have hx' : τ.mark.val < x.val := lt_of_le_of_ne (not_lt.mp hx)
          (fun he ↦ hne (Fin.ext he.symm))
        refine ⟨⟨x.val - 1, by have := x.isLt; omega⟩, Fin.ext ?_⟩
        dsimp [delMarkIdx]
        have hn : ¬ x.val - 1 < τ.mark.val := by omega
        simp [hn]; omega
    · rintro ⟨r, rfl⟩; exact delMarkIdx_ne_mark τ r
  simp only [MarkedPattern.deletedMarkWord_def, hfilt, List.getElem_map, List.getElem_finRange,
    Fin.cast_mk, Fin.eta]

private lemma outerPosMap_lt_iff_delMarkIdx_lt {n : ℕ} {τ : MarkedPattern} (hle : τ.size ≤ n)
    {i : Fin n} (hi : τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val)
    (r : Fin (τ.size - 1)) :
    outerPosMap n τ hle r < i ↔ delMarkIdx τ r < τ.mark := by
  have hval := outerPosMap_val τ hle r
  rw [Fin.lt_def, hval, delMarkIdx_lt_mark_iff]
  have hr := r.isLt; have hsz := MarkedPattern.size_def τ
  have hm : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ by omega⟩
  · exact ⟨fun hlt ↦ by omega, fun h' ↦ absurd h' h⟩

private lemma emb_eq_id_below_mark {n : ℕ} {τ : MarkedPattern} (hle : τ.size ≤ n)
    (eL : Fin τ.size ↪o Fin n) (heL_mark : eL (τ.mark.cast (MarkedPattern.size_def τ).symm) =
      ⟨τ.mark.val, by have h := τ.mark.isLt; have hsz := MarkedPattern.size_def τ; omega⟩)
    {j : Fin τ.size} (hj : j < τ.mark.cast (MarkedPattern.size_def τ).symm) :
    eL j = ⟨j.val, by have := j.isLt; omega⟩ := by
  have hsz := MarkedPattern.size_def τ; let m : Fin τ.size := τ.mark.cast hsz.symm
  let posL : Fin n := ⟨τ.mark.val, by have h := τ.mark.isLt; omega⟩
  have heL_m : eL m = posL := heL_mark
  have himg_eq : (Finset.Iio m).image eL = Finset.Iio posL := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rw [Finset.mem_Iio] at ha ⊢; rw [← heL_m]; exact eL.strictMono ha
    · rw [Finset.card_image_of_injective _ eL.injective, Fin.card_Iio, Fin.card_Iio]; rfl
  have hsub_j : (Finset.Iio j).image eL = Finset.Iio (eL j) := by
    ext x; simp only [Finset.mem_image, Finset.mem_Iio]
    refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ eL.strictMono ha, fun hx ↦ ?_⟩
    have hx_posL : x ∈ Finset.Iio posL := by
      rw [Finset.mem_Iio]; exact hx.trans (by rw [← heL_m]; exact eL.strictMono hj)
    rw [← himg_eq, Finset.mem_image] at hx_posL; rcases hx_posL with ⟨a, _, rfl⟩
    exact ⟨a, eL.lt_iff_lt.mp hx, rfl⟩
  have hval := congrArg Finset.card hsub_j
  rw [Finset.card_image_of_injective _ eL.injective, Fin.card_Iio, Fin.card_Iio] at hval
  exact Fin.ext hval.symm

private lemma emb_eq_shift_above_mark {n : ℕ} {τ : MarkedPattern} (hle : τ.size ≤ n)
    (eR : Fin τ.size ↪o Fin n) (heR_mark : eR (τ.mark.cast (MarkedPattern.size_def τ).symm) =
      ⟨n - τ.size + τ.mark.val, by
        have h := τ.mark.isLt; have hsz := MarkedPattern.size_def τ; omega⟩)
    {j : Fin τ.size} (hj : τ.mark.cast (MarkedPattern.size_def τ).symm < j) :
    eR j = ⟨n - τ.size + j.val, by have := j.isLt; omega⟩ := by
  have hsz := MarkedPattern.size_def τ; let m : Fin τ.size := τ.mark.cast hsz.symm
  let posR : Fin n := ⟨n - τ.size + τ.mark.val, by have h := τ.mark.isLt; omega⟩
  have heR_m : eR m = posR := heR_mark
  have himg_eq : (Finset.Ioi m).image eR = Finset.Ioi posR := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rw [Finset.mem_Ioi] at ha ⊢; rw [← heR_m]; exact eR.strictMono ha
    · rw [Finset.card_image_of_injective _ eR.injective, Fin.card_Ioi, Fin.card_Ioi]
      have hm_lt : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
      have hm_val : m.val = τ.mark.val := rfl
      dsimp [posR]; omega
  have hsub_j : (Finset.Ioi j).image eR = Finset.Ioi (eR j) := by
    ext x; simp only [Finset.mem_image, Finset.mem_Ioi]
    refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ eR.strictMono ha, fun hx ↦ ?_⟩
    have hx_gt : posR < x := by rw [← heR_m]; exact (eR.strictMono hj).trans hx
    have hx_posR := Finset.mem_Ioi.mpr hx_gt
    rw [← himg_eq, Finset.mem_image] at hx_posR; rcases hx_posR with ⟨a, _, rfl⟩
    exact ⟨a, eR.lt_iff_lt.mp hx, rfl⟩
  have hval := congrArg Finset.card hsub_j
  rw [Finset.card_image_of_injective _ eR.injective, Fin.card_Ioi, Fin.card_Ioi] at hval
  have hj_lt := j.isLt; have heR_lt := (eR j).isLt; have hm_val : m.val = τ.mark.val := rfl
  have hmj : m.val < j.val := hj; have hm_lt : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
  exact Fin.ext (by change (eR j).val = n - τ.size + j.val; omega)

/-- From pairwise order-isomorphism between `σ ∘ outerPosMap` and `τ.pattern.perm ∘ delMarkIdx`,
deduce equality of `wordReduction`. -/
theorem wordReduction_outerPermWord_eq_of_iso {n : ℕ} {σ : Perm (Fin n)}
    {τ : MarkedPattern} (hle : τ.size ≤ n)
    (hlt_iso : ∀ a b : Fin (τ.size - 1),
      σ (outerPosMap n τ hle a) < σ (outerPosMap n τ hle b) ↔
        τ.pattern.perm (delMarkIdx τ a) < τ.pattern.perm (delMarkIdx τ b)) :
    wordReduction (outerPermWord σ τ) = wordReduction τ.deletedMarkWord := by
  refine List.ext_getElem (by simp [length_outerPermWord hle, MarkedPattern.length_deletedMarkWord])
    fun r hr1 hr2 ↦ ?_
  have hr' : r < τ.size - 1 := by simpa [length_outerPermWord hle] using hr1
  rw [getElem_wordReduction _ r hr1, getElem_wordReduction _ r hr2]
  have hl1 : (outerPermWord σ τ).length = τ.size - 1 := length_outerPermWord hle
  have hl2 : τ.deletedMarkWord.length = τ.size - 1 := MarkedPattern.length_deletedMarkWord τ
  have hel1 : (outerPermWord σ τ)[r]'(by omega) = σ (outerPosMap n τ hle ⟨r, hr'⟩) := by
    simp [outerPermWord_def, outerPosMap]
  have hel2 : τ.deletedMarkWord[r]'(by omega) = τ.pattern.perm (delMarkIdx τ ⟨r, hr'⟩) :=
    getElem_deletedMarkWord τ ⟨r, hr'⟩
  rw [hel1, hel2]
  have hnd1 := nodup_outerPermWord σ τ; have hnd2 := MarkedPattern.nodup_deletedMarkWord τ
  rw [hnd1.dedup, hnd2.dedup, ← List.toFinset_card_of_nodup (hnd1.filter _),
    ← List.toFinset_card_of_nodup (hnd2.filter _)]
  refine Finset.card_bij (fun x hx ↦
      τ.pattern.perm (delMarkIdx τ ⟨(outerPermWord σ τ).idxOf x, by
        have := List.idxOf_lt_length_of_mem (by
          simp only [List.mem_toFinset, List.mem_filter] at hx; exact hx.1)
        omega⟩)) ?_ ?_ ?_
  · intro x hx; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx ⊢
    rcases List.mem_iff_getElem.mp hx.1 with ⟨k, hk, rfl⟩
    have hk' : k < τ.size - 1 := by omega
    have hgetk : (outerPermWord σ τ)[k] = σ (outerPosMap n τ hle ⟨k, hk'⟩) := by
      simp [outerPermWord_def, outerPosMap]
    simp only [hnd1.idxOf_getElem k hk]
    refine ⟨(getElem_deletedMarkWord τ ⟨k, hk'⟩) ▸ List.getElem_mem _,
      (hlt_iso ⟨k, hk'⟩ ⟨r, hr'⟩).mp (hgetk ▸ hx.2)⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [List.mem_toFinset, List.mem_filter] at ha₁ ha₂
    have hi1 := List.idxOf_lt_length_of_mem ha₁.1; have hi2 := List.idxOf_lt_length_of_mem ha₂.1
    have hideq : (outerPermWord σ τ).idxOf a₁ = (outerPermWord σ τ).idxOf a₂ :=
      congrArg Fin.val ((delMarkIdx_strictMono τ).injective (τ.pattern.perm.injective heq))
    rw [← List.getElem_idxOf hi1, ← List.getElem_idxOf hi2]; congr 1
  · intro y hy; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
    rcases List.mem_iff_getElem.mp hy.1 with ⟨k, hk, rfl⟩
    have hk' : k < τ.size - 1 := by omega
    have hy_get := getElem_deletedMarkWord τ ⟨k, hk'⟩
    have hgetk : (outerPermWord σ τ)[k]'(by omega) = σ (outerPosMap n τ hle ⟨k, hk'⟩) := by
      simp [outerPermWord_def, outerPosMap]
    refine ⟨(outerPermWord σ τ)[k]'(by omega), ?_, ?_⟩
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨List.getElem_mem _, hgetk ▸ (hlt_iso ⟨k, hk'⟩ ⟨r, hr'⟩).mpr (hy_get ▸ hy.2)⟩
    · exact (congrArg (fun idx ↦ τ.pattern.perm (delMarkIdx τ idx))
        (Fin.ext (hnd1.idxOf_getElem k (by omega)))).trans hy_get.symm

private lemma side_lt_of_region_card_eq {n : ℕ} {σ : Perm (Fin n)} {τ : MarkedPattern}
    (hle : τ.size ≤ n) (P : Fin (τ.size - 1) → Prop) [DecidablePred P]
    (hσ_outer : ∀ r, (σ (outerPosMap n τ hle r)).val < (τ.pattern.perm τ.mark).val ∨
      n - τ.size + (τ.pattern.perm τ.mark).val < (σ (outerPosMap n τ hle r)).val)
    (hcard : (Finset.univ.filter (fun r : Fin (τ.size - 1) ↦
        P r ∧ (σ (outerPosMap n τ hle r)).val < (τ.pattern.perm τ.mark).val)).card =
      (Finset.univ.filter (fun r : Fin (τ.size - 1) ↦
        P r ∧ (τ.pattern.perm (delMarkIdx τ r)).val < (τ.pattern.perm τ.mark).val)).card)
    (hP_iso : ∀ x y : Fin (τ.size - 1), P x → P y →
      (σ (outerPosMap n τ hle x) < σ (outerPosMap n τ hle y) ↔
        τ.pattern.perm (delMarkIdx τ x) < τ.pattern.perm (delMarkIdx τ y)))
    {r : Fin (τ.size - 1)} (hr : P r) :
    (σ (outerPosMap n τ hle r)).val < (τ.pattern.perm τ.mark).val ↔
      (τ.pattern.perm (delMarkIdx τ r)).val < (τ.pattern.perm τ.mark).val := by
  let v := (τ.pattern.perm τ.mark).val
  constructor
  · intro hσlt; by_contra hτnot
    have hτgt : v < (τ.pattern.perm (delMarkIdx τ r)).val := by
      have hne : (τ.pattern.perm (delMarkIdx τ r)).val ≠ v := fun h ↦
        delMarkIdx_ne_mark τ r (τ.pattern.perm.injective (Fin.ext h))
      omega
    let A := Finset.univ.filter (fun x ↦ P x ∧ (τ.pattern.perm (delMarkIdx τ x)).val < v)
    let B := Finset.univ.filter (fun x ↦ P x ∧ (σ (outerPosMap n τ hle x)).val < v)
    have hsub : insert r A ⊆ B := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hσlt⟩
      · have hxA' := (Finset.mem_filter.mp hxA).2
        have hlt1 : τ.pattern.perm (delMarkIdx τ x) < τ.pattern.perm (delMarkIdx τ r) :=
          Fin.lt_def.mpr (hxA'.2.trans hτgt)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA'.1,
          (Fin.lt_def.mp ((hP_iso x r hxA'.1 hr).mpr hlt1)).trans hσlt⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (fun h ↦ hτnot (Finset.mem_filter.mp h).2.2)] at hc
    have hAB : B.card = A.card := hcard
    omega
  · intro hτlt; by_contra hσnot
    have hσgt : n - τ.size + v < (σ (outerPosMap n τ hle r)).val :=
      (hσ_outer r).resolve_left hσnot
    let A := Finset.univ.filter (fun x ↦ P x ∧ (σ (outerPosMap n τ hle x)).val < v)
    let B := Finset.univ.filter (fun x ↦ P x ∧ (τ.pattern.perm (delMarkIdx τ x)).val < v)
    have hsub : insert r A ⊆ B := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hτlt⟩
      · have hxA' := (Finset.mem_filter.mp hxA).2
        have hlt1 : σ (outerPosMap n τ hle x) < σ (outerPosMap n τ hle r) :=
          Fin.lt_def.mpr (hxA'.2.trans (by omega))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA'.1,
          (Fin.lt_def.mp ((hP_iso x r hxA'.1 hr).mp hlt1)).trans hτlt⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (fun h ↦ hσnot (Finset.mem_filter.mp h).2.2)] at hc
    have hAB : A.card = B.card := hcard
    omega

private lemma orderEmb_eq_of_eq_card_image {n k : ℕ} {Pr : Finset (Fin k)} {Qn : Finset (Fin n)}
    {f1 f2 : Fin k → Fin n} (hf1_sm : StrictMono f1) (hf2_sm : StrictMono f2)
    (hf1_mem : ∀ r ∈ Pr, f1 r ∈ Qn) (hf2_mem : ∀ r ∈ Pr, f2 r ∈ Qn)
    (hcard : Qn.card = Pr.card) {r : Fin k} (hr : r ∈ Pr) : f1 r = f2 r := by
  let g1 : Fin Pr.card → Fin n := fun t ↦ f1 (Pr.orderEmbOfFin rfl t)
  let g2 : Fin Pr.card → Fin n := fun t ↦ f2 (Pr.orderEmbOfFin rfl t)
  have hgeq : g1 = g2 :=
    (Finset.orderEmbOfFin_unique hcard (fun t ↦ hf1_mem _ (Finset.orderEmbOfFin_mem Pr rfl t))
      (fun _ _ h ↦ hf1_sm ((Pr.orderEmbOfFin rfl).strictMono h))).trans
      (Finset.orderEmbOfFin_unique hcard (fun t ↦ hf2_mem _ (Finset.orderEmbOfFin_mem Pr rfl t))
        (fun _ _ h ↦ hf2_sm ((Pr.orderEmbOfFin rfl).strictMono h))).symm
  let t := (Pr.orderIsoOfFin rfl).symm ⟨r, hr⟩
  have ht : Pr.orderEmbOfFin rfl t = r :=
    congrArg Subtype.val ((Pr.orderIsoOfFin rfl).apply_symm_apply ⟨r, hr⟩)
  have hgt := congrFun hgeq t; dsimp only [g1, g2] at hgt; rwa [ht] at hgt

private lemma outerPosMap_lt_val_iff_delMarkIdx_lt_val_of_iso {n : ℕ} {σ : Perm (Fin n)}
    {τ : MarkedPattern} (hle : τ.size ≤ n)
    (himg : (MarkedPattern.outerPositions n τ).image σ = MarkedPattern.outerValues n τ)
    (hlt_iso : ∀ a b : Fin (τ.size - 1),
      σ (outerPosMap n τ hle a) < σ (outerPosMap n τ hle b) ↔
        τ.pattern.perm (delMarkIdx τ a) < τ.pattern.perm (delMarkIdx τ b))
    (r : Fin (τ.size - 1)) :
    (σ (outerPosMap n τ hle r)).val < (τ.pattern.perm τ.mark).val ↔
      (τ.pattern.perm (delMarkIdx τ r)).val < (τ.pattern.perm τ.mark).val := by
  have hsz := MarkedPattern.size_def τ
  let v := (τ.pattern.perm τ.mark).val
  have hv_lt : v < τ.size := by rw [hsz]; exact (τ.pattern.perm τ.mark).isLt
  have hval_outer : ∀ s : Fin (τ.size - 1),
      (σ (outerPosMap n τ hle s)).val < v ∨ n - τ.size + v < (σ (outerPosMap n τ hle s)).val :=
    fun s ↦ by
      have hmem : σ (outerPosMap n τ hle s) ∈ MarkedPattern.outerValues n τ := by
        rw [← himg]; refine Finset.mem_image.mpr ⟨outerPosMap n τ hle s, ?_, rfl⟩
        rw [← MarkedPattern.toFinset_outerPositionsList, List.mem_toFinset]
        exact List.getElem_mem _
      rwa [MarkedPattern.mem_outerValues] at hmem
  have hcnt_lt_σ : (σ (outerPosMap n τ hle r)).val < v ↔
      (Finset.univ.filter (fun t : Fin (τ.size - 1) ↦
        σ (outerPosMap n τ hle t) < σ (outerPosMap n τ hle r))).card < v := by
    have hrank : (Finset.univ.filter (fun t : Fin (τ.size - 1) ↦
        σ (outerPosMap n τ hle t) < σ (outerPosMap n τ hle r))).card =
        (Finset.univ.filter (fun y : Fin n ↦
          y ∈ MarkedPattern.outerValues n τ ∧ y < σ (outerPosMap n τ hle r))).card := by
      refine Finset.card_bij (fun t _ ↦ σ (outerPosMap n τ hle t)) ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        refine ⟨?_, ht⟩; rw [← himg]; refine Finset.mem_image.mpr ⟨outerPosMap n τ hle t, ?_, rfl⟩
        rw [← MarkedPattern.toFinset_outerPositionsList, List.mem_toFinset]
        exact List.getElem_mem _
      · intro _ _ _ _ heq; exact (outerPosMap_strictMono τ hle).injective (σ.injective heq)
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hy_pos := hy.1; rw [← himg, Finset.mem_image] at hy_pos
        rcases hy_pos with ⟨x, hx, rfl⟩
        rw [← MarkedPattern.toFinset_outerPositionsList, List.mem_toFinset,
          List.mem_iff_getElem] at hx
        rcases hx with ⟨k, hk, rfl⟩
        exact ⟨⟨k, by rwa [← MarkedPattern.length_outerPositionsList hle]⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hy.2, rfl⟩
    rw [hrank]
    have hlt_v_card : (Finset.univ.filter (fun y : Fin n ↦ y.val < v)).card = v := by
      rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
    rcases hval_outer r with hs | hs
    · have hsub : Finset.univ.filter (fun y : Fin n ↦
          y ∈ MarkedPattern.outerValues n τ ∧ y < σ (outerPosMap n τ hle r)) ⊂
          Finset.univ.filter (fun y : Fin n ↦ y.val < v) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact (Fin.lt_def.mp hy.2).trans hs, fun heq ↦ ?_⟩
        have hs_mem : σ (outerPosMap n τ hle r) ∈
            Finset.univ.filter (fun y : Fin n ↦
              y ∈ MarkedPattern.outerValues n τ ∧ y < σ (outerPosMap n τ hle r)) := by
          rw [heq]; simp [hs]
        exact lt_irrefl _ (Finset.mem_filter.mp hs_mem).2.2
      exact iff_of_true hs ((Finset.card_lt_card hsub).trans_eq hlt_v_card)
    · have hsub : Finset.univ.filter (fun y : Fin n ↦ y.val < v) ⊆
          Finset.univ.filter (fun y : Fin n ↦
            y ∈ MarkedPattern.outerValues n τ ∧ y < σ (outerPosMap n τ hle r)) := fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨by rw [MarkedPattern.mem_outerValues]; exact Or.inl hy, Fin.lt_def.mpr (by omega)⟩
      exact iff_of_false (by omega) (not_lt.mpr (hlt_v_card ▸ Finset.card_le_card hsub))
  have hcnt_lt_τ : (τ.pattern.perm (delMarkIdx τ r)).val < v ↔
      (Finset.univ.filter (fun t : Fin (τ.size - 1) ↦
        τ.pattern.perm (delMarkIdx τ t) < τ.pattern.perm (delMarkIdx τ r))).card < v := by
    have hrank : (Finset.univ.filter (fun t : Fin (τ.size - 1) ↦
        τ.pattern.perm (delMarkIdx τ t) < τ.pattern.perm (delMarkIdx τ r))).card =
        (Finset.univ.filter (fun z : Fin τ.pattern.size ↦
          z ≠ τ.pattern.perm τ.mark ∧ z < τ.pattern.perm (delMarkIdx τ r))).card := by
      refine Finset.card_bij (fun t _ ↦ τ.pattern.perm (delMarkIdx τ t)) ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨fun h ↦ delMarkIdx_ne_mark τ t (τ.pattern.perm.injective h), ht⟩
      · intro _ _ _ _ heq; exact (delMarkIdx_strictMono τ).injective (τ.pattern.perm.injective heq)
      · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hne : τ.pattern.perm.symm z ≠ τ.mark := fun h ↦ hz.1 ((Equiv.symm_apply_eq _).mp h)
        by_cases hlt : (τ.pattern.perm.symm z).val < τ.mark.val
        · have hz_lt : (τ.pattern.perm.symm z).val < τ.size - 1 := by have := τ.mark.isLt; omega
          have hdel : delMarkIdx τ ⟨(τ.pattern.perm.symm z).val, hz_lt⟩ =
              τ.pattern.perm.symm z := Fin.ext (by simp [delMarkIdx, hlt])
          refine ⟨⟨(τ.pattern.perm.symm z).val, hz_lt⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdel,
              Equiv.apply_symm_apply]; exact hz.2
          · rw [hdel, Equiv.apply_symm_apply]
        · have hm_lt_z : τ.mark.val < (τ.pattern.perm.symm z).val :=
            lt_of_le_of_ne (not_lt.mp hlt) (fun he ↦ hne (Fin.ext he.symm))
          have hz_lt_p := (τ.pattern.perm.symm z).isLt
          have hz_lt_sz : (τ.pattern.perm.symm z).val < τ.size := hsz.symm ▸ hz_lt_p
          have hz_sub_lt : (τ.pattern.perm.symm z).val - 1 < τ.size - 1 := by omega
          have hnot_sub : ¬ (τ.pattern.perm.symm z).val - 1 < τ.mark.val := by omega
          have hdel : delMarkIdx τ ⟨(τ.pattern.perm.symm z).val - 1, hz_sub_lt⟩ =
              τ.pattern.perm.symm z := by
            refine Fin.ext ?_; simp only [delMarkIdx, hnot_sub, ↓reduceIte]; omega
          refine ⟨⟨(τ.pattern.perm.symm z).val - 1, hz_sub_lt⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdel,
              Equiv.apply_symm_apply]; exact hz.2
          · rw [hdel, Equiv.apply_symm_apply]
    rw [hrank]
    have hlt_v_card : (Finset.univ.filter (fun z : Fin τ.pattern.size ↦ z.val < v)).card = v := by
      rw [Fin.card_filter_val_lt, Nat.min_eq_right (by rw [← hsz]; exact hv_lt.le)]
    have hne_s : (τ.pattern.perm (delMarkIdx τ r)).val ≠ v := fun h ↦
      delMarkIdx_ne_mark τ r (τ.pattern.perm.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne_s with hs | hs
    · have hsub : Finset.univ.filter (fun z : Fin τ.pattern.size ↦
          z ≠ τ.pattern.perm τ.mark ∧ z < τ.pattern.perm (delMarkIdx τ r)) ⊂
          Finset.univ.filter (fun z : Fin τ.pattern.size ↦ z.val < v) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact (Fin.lt_def.mp hz.2).trans hs, fun heq ↦ ?_⟩
        have hs_mem : τ.pattern.perm (delMarkIdx τ r) ∈
            Finset.univ.filter (fun z : Fin τ.pattern.size ↦
              z ≠ τ.pattern.perm τ.mark ∧ z < τ.pattern.perm (delMarkIdx τ r)) := by
          rw [heq]; simp [hs]
        exact lt_irrefl _ (Finset.mem_filter.mp hs_mem).2.2
      exact iff_of_true hs ((Finset.card_lt_card hsub).trans_eq hlt_v_card)
    · have hsub : Finset.univ.filter (fun z : Fin τ.pattern.size ↦ z.val < v) ⊆
          Finset.univ.filter (fun z : Fin τ.pattern.size ↦
            z ≠ τ.pattern.perm τ.mark ∧ z < τ.pattern.perm (delMarkIdx τ r)) := fun z hz ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ⟨fun he ↦ by rw [he] at hz; exact lt_irrefl _ hz, Fin.lt_def.mpr (hz.trans hs)⟩
      exact iff_of_false (by omega) (not_lt.mpr (hlt_v_card ▸ Finset.card_le_card hsub))
  rw [hcnt_lt_σ, hcnt_lt_τ]
  have hcard_eq :
      (Finset.univ.filter (fun t : Fin (τ.size - 1) ↦
        σ (outerPosMap n τ hle t) < σ (outerPosMap n τ hle r))).card =
      (Finset.univ.filter (fun t : Fin (τ.size - 1) ↦
        τ.pattern.perm (delMarkIdx τ t) < τ.pattern.perm (delMarkIdx τ r))).card := by
    congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt_iso t r
  rw [hcard_eq]

private lemma outer_iso_of_pmpCount_eq {n : ℕ} {σ : Perm (Fin n)} {τ : MarkedPattern}
    (hle : τ.size ≤ n)
    (hall_match : ∀ i : Fin n,
      HasPmpMatch σ τ i ↔ τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val)
    (himg : (MarkedPattern.outerPositions n τ).image σ = MarkedPattern.outerValues n τ) :
    ∀ a b : Fin (τ.size - 1),
      σ (outerPosMap n τ hle a) < σ (outerPosMap n τ hle b) ↔
        τ.pattern.perm (delMarkIdx τ a) < τ.pattern.perm (delMarkIdx τ b) := by
  have hsz := MarkedPattern.size_def τ
  have hm_lt : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
  let v := (τ.pattern.perm τ.mark).val
  have hv_lt : v < τ.size := by rw [hsz]; exact (τ.pattern.perm τ.mark).isLt
  let m : Fin τ.size := τ.mark.cast hsz.symm
  obtain ⟨eL, heL_mark, heL_iso⟩ :=
    (hasPmpMatch_iff _ _ _).mp ((hall_match ⟨τ.mark.val, by omega⟩).mpr (by dsimp; omega))
  have heL_lt : ∀ j : Fin τ.size, j < m → eL j = ⟨j.val, by omega⟩ := fun j hj ↦
    emb_eq_id_below_mark hle eL heL_mark hj
  obtain ⟨eR, heR_mark, heR_iso⟩ := (hasPmpMatch_iff _ _ _).mp
    ((hall_match ⟨n - τ.size + τ.mark.val, by omega⟩).mpr (by dsimp; omega))
  have heR_gt : ∀ j : Fin τ.size, m < j →
      eR j = ⟨n - τ.size + j.val, by have := j.isLt; omega⟩ := fun j hj ↦
    emb_eq_shift_above_mark hle eR heR_mark hj
  let iv : Fin n := ⟨v, by omega⟩
  let inv_top : Fin n := ⟨n - τ.size + v, by omega⟩
  have hmid_of_val : ∀ y : Fin n, y ∉ MarkedPattern.outerValues n τ →
      τ.mark.val ≤ (σ.symm y).val ∧ (σ.symm y).val ≤ n - τ.size + τ.mark.val := fun y hy ↦ by
    by_contra hnot
    exact hy (himg ▸ Finset.mem_image.mpr ⟨σ.symm y,
      by rw [MarkedPattern.mem_outerPositions]; omega, σ.apply_symm_apply y⟩)
  have hiv_mid := hmid_of_val iv (by
    rw [MarkedPattern.mem_outerValues]; have : iv.val = v := rfl
    change ¬ (iv.val < v ∨ n - τ.size + v < iv.val); omega)
  have htop_mid := hmid_of_val inv_top (by
    rw [MarkedPattern.mem_outerValues]; have : inv_top.val = n - τ.size + v := rfl
    change ¬ (inv_top.val < v ∨ n - τ.size + v < inv_top.val); omega)
  obtain ⟨ev, hev_mark, hev_iso⟩ :=
    (hasPmpMatch_iff _ _ _).mp ((hall_match (σ.symm iv)).mpr hiv_mid)
  obtain ⟨et, het_mark, het_iso⟩ :=
    (hasPmpMatch_iff _ _ _).mp ((hall_match (σ.symm inv_top)).mpr htop_mid)
  have hev_m : ev m = σ.symm iv := hev_mark
  have het_m : et m = σ.symm inv_top := het_mark
  have hev_surj : (Finset.univ.filter (fun j : Fin τ.size ↦
      (τ.pattern.perm (j.cast hsz)).val < v)).image (fun j ↦ σ (ev j)) =
      Finset.univ.filter (fun y : Fin n ↦ y.val < v) := by
    let Sτ := Finset.univ.filter (fun j : Fin τ.size ↦ (τ.pattern.perm (j.cast hsz)).val < v)
    let Sn := Finset.univ.filter (fun y : Fin n ↦ y.val < v)
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      change σ (ev j) < iv; rw [← σ.apply_symm_apply iv, ← hev_m]; exact (hev_iso j m).mpr hj
    · have hinj : (Sτ.image (fun j ↦ σ (ev j))).card = Sτ.card :=
        Finset.card_image_of_injective _ (σ.injective.comp ev.injective)
      have hSτ_card : Sτ.card = v := by
        have heq : Sτ.map ⟨fun j ↦ τ.pattern.perm (j.cast hsz),
            fun a b hab ↦ Fin.ext (Fin.mk.inj (τ.pattern.perm.injective hab))⟩ =
            Finset.Iio (τ.pattern.perm τ.mark) := by
          ext z; simp only [Sτ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Iio]
          exact ⟨fun ⟨_, hj, h⟩ ↦ h ▸ hj, fun hz ↦
            ⟨(τ.pattern.perm.symm z).cast hsz.symm, by simpa [v] using hz,
              Equiv.apply_symm_apply _ _⟩⟩
        rw [← Finset.card_map _ (s := Sτ), heq, Fin.card_Iio]
      have hSn_card : Sn.card = v := by
        simp only [Sn, Fin.card_filter_val_lt, Nat.min_eq_right (by omega : v ≤ n)]
      change Sn.card ≤ (Sτ.image (fun j ↦ σ (ev j))).card; omega
  have hev_outer : ∀ j : Fin τ.size, (τ.pattern.perm (j.cast hsz)).val < v →
      ev j ∈ MarkedPattern.outerPositions n τ := fun j hj ↦ by
    have hlt_iv : σ (ev j) < iv := by
      rw [← σ.apply_symm_apply iv, ← hev_m]; exact (hev_iso j m).mpr hj
    have hmem_v : σ (ev j) ∈ MarkedPattern.outerValues n τ := by
      rw [MarkedPattern.mem_outerValues]; exact Or.inl hlt_iv
    rw [← himg, Finset.mem_image] at hmem_v
    rcases hmem_v with ⟨x, hx, hxeq⟩; rwa [σ.injective hxeq] at hx
  have hσ_outer : ∀ r, (σ (outerPosMap n τ hle r)).val < v ∨
      n - τ.size + v < (σ (outerPosMap n τ hle r)).val := fun r ↦ by
    have hmem : σ (outerPosMap n τ hle r) ∈ MarkedPattern.outerValues n τ := by
      rw [← himg]; refine Finset.mem_image.mpr ⟨outerPosMap n τ hle r, ?_, rfl⟩
      rw [← MarkedPattern.toFinset_outerPositionsList, List.mem_toFinset]; exact List.getElem_mem _
    rwa [MarkedPattern.mem_outerValues] at hmem
  have hside_lt : ∀ r : Fin (τ.size - 1),
      (σ (outerPosMap n τ hle r)).val < v ↔ (τ.pattern.perm (delMarkIdx τ r)).val < v := by
    have hev_preimg : ∀ r : Fin (τ.size - 1), (σ (outerPosMap n τ hle r)).val < v →
        ∃ j : Fin τ.size, (τ.pattern.perm (j.cast hsz)).val < v ∧
          ev j = outerPosMap n τ hle r := fun r hr ↦ by
      have hmem : σ (outerPosMap n τ hle r) ∈ Finset.univ.filter (fun y : Fin n ↦ y.val < v) := by
        simp [hr]
      rw [← hev_surj, Finset.mem_image] at hmem; rcases hmem with ⟨j, hj, hj_eq⟩
      exact ⟨j, (Finset.mem_filter.mp hj).2, σ.injective hj_eq⟩
    have hcard_region : ∀ (P : Fin (τ.size - 1) → Prop) (Q : Fin τ.size → Prop)
        [DecidablePred P] [DecidablePred Q],
        (∀ j, Q j → (τ.pattern.perm (j.cast hsz)).val < v →
          ∃ r, P r ∧ outerPosMap n τ hle r = ev j) →
        (∀ r, P r → (σ (outerPosMap n τ hle r)).val < v →
          ∀ j, ev j = outerPosMap n τ hle r → Q j) →
        (∀ j, Q j → (τ.pattern.perm (j.cast hsz)).val < v →
          ∃ r, P r ∧ delMarkIdx τ r = j.cast hsz) →
        (∀ r, P r → (τ.pattern.perm (delMarkIdx τ r)).val < v →
          Q ((delMarkIdx τ r).cast hsz.symm)) →
        (Finset.univ.filter (fun r : Fin (τ.size - 1) ↦
          P r ∧ (σ (outerPosMap n τ hle r)).val < v)).card =
        (Finset.univ.filter (fun r : Fin (τ.size - 1) ↦
          P r ∧ (τ.pattern.perm (delMarkIdx τ r)).val < v)).card := by
      intro P Q _ _ h1 h2 h3 h4
      have hc1 : (Finset.univ.filter (fun r : Fin (τ.size - 1) ↦
          P r ∧ (σ (outerPosMap n τ hle r)).val < v)).card =
          (Finset.univ.filter (fun j : Fin τ.size ↦
            Q j ∧ (τ.pattern.perm (j.cast hsz)).val < v)).card := by
        refine (Finset.card_bij (fun j hj ↦
            Classical.choose (h1 j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2))
            ?_ ?_ ?_).symm
        · intro j hj; have hj' := (Finset.mem_filter.mp hj).2
          have hs := Classical.choose_spec (h1 j hj'.1 hj'.2)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨hs.1, ?_⟩
          change σ (outerPosMap n τ hle _) < iv
          rw [hs.2, ← σ.apply_symm_apply iv, ← hev_m]; exact (hev_iso j m).mpr hj'.2
        · intro a₁ ha₁ a₂ ha₂ heq
          have ha₁' := (Finset.mem_filter.mp ha₁).2; have ha₂' := (Finset.mem_filter.mp ha₂).2
          have h1a := (Classical.choose_spec (h1 a₁ ha₁'.1 ha₁'.2)).2
          have h2a := (Classical.choose_spec (h1 a₂ ha₂'.1 ha₂'.2)).2
          exact ev.injective (h1a.symm.trans (congrArg (outerPosMap n τ hle) heq |>.trans h2a))
        · intro r hr; have hr' := (Finset.mem_filter.mp hr).2
          obtain ⟨j, hj_val, hj_eq⟩ := hev_preimg r hr'.2
          have hQj := h2 r hr'.1 hr'.2 j hj_eq
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQj, hj_val⟩, ?_⟩
          exact (outerPosMap_strictMono τ hle).injective
            ((Classical.choose_spec (h1 j hQj hj_val)).2.trans hj_eq)
      have hc2 : (Finset.univ.filter (fun r : Fin (τ.size - 1) ↦
          P r ∧ (τ.pattern.perm (delMarkIdx τ r)).val < v)).card =
          (Finset.univ.filter (fun j : Fin τ.size ↦
            Q j ∧ (τ.pattern.perm (j.cast hsz)).val < v)).card := by
        refine (Finset.card_bij (fun j hj ↦
            Classical.choose (h3 j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2))
            ?_ ?_ ?_).symm
        · intro j hj; have hj' := (Finset.mem_filter.mp hj).2
          have hs := Classical.choose_spec (h3 j hj'.1 hj'.2)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hs.1, by rw [hs.2]; exact hj'.2⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          have ha₁' := (Finset.mem_filter.mp ha₁).2; have ha₂' := (Finset.mem_filter.mp ha₂).2
          have h1a := (Classical.choose_spec (h3 a₁ ha₁'.1 ha₁'.2)).2
          have h2a := (Classical.choose_spec (h3 a₂ ha₂'.1 ha₂'.2)).2
          have hcast : a₁.cast hsz = a₂.cast hsz :=
            h1a.symm.trans (congrArg (delMarkIdx τ) heq |>.trans h2a)
          exact Fin.ext (Fin.mk.inj hcast)
        · intro r hr; have hr' := (Finset.mem_filter.mp hr).2
          have hQ := h4 r hr'.1 hr'.2
          refine ⟨(delMarkIdx τ r).cast hsz.symm,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ, hr'.2⟩, ?_⟩
          exact (delMarkIdx_strictMono τ).injective
            (Classical.choose_spec (h3 ((delMarkIdx τ r).cast hsz.symm) hQ hr'.2)).2
      exact hc1.trans hc2.symm
    have hleft_card := hcard_region (fun r ↦ r.val < τ.mark.val) (fun j ↦ j < m)
      (fun j hjm hj_lt ↦ by
        have hevj_lt : ev j < ev m := ev.strictMono hjm
        rw [hev_m] at hevj_lt
        have hpos := hev_outer j hj_lt; rw [MarkedPattern.mem_outerPositions] at hpos
        have hleft : (ev j).val < τ.mark.val := by
          rcases hpos with h1 | h2
          · exact h1
          · have : (ev j).val < (σ.symm iv).val := hevj_lt; omega
        exact ⟨⟨(ev j).val, by omega⟩, hleft, Fin.ext (by rw [outerPosMap_val]; simp [hleft])⟩)
      (fun r hr _ j hj_eq ↦ by
        rw [← ev.lt_iff_lt, hj_eq, hev_m]
        change (outerPosMap n τ hle r).val < (σ.symm iv).val
        rw [outerPosMap_val]; simp [hr]; omega)
      (fun j hjm _ ↦ ⟨⟨j.val, by change j.val < m.val at hjm; omega⟩, hjm,
        Fin.ext (by simp [delMarkIdx, show j.val < τ.mark.val from hjm])⟩)
      (fun r hr _ ↦ by
        change (delMarkIdx τ r).val < τ.mark.val
        simp [delMarkIdx, hr])
    have hright_card := hcard_region (fun r ↦ τ.mark.val ≤ r.val) (fun j ↦ m < j)
      (fun j hmj hj_lt ↦ by
        have hevj_gt : ev m < ev j := ev.strictMono hmj
        rw [hev_m] at hevj_gt
        have hpos := hev_outer j hj_lt; rw [MarkedPattern.mem_outerPositions] at hpos
        have hright : n - τ.size + τ.mark.val < (ev j).val := by
          rcases hpos with h1 | h2
          · have : (σ.symm iv).val < (ev j).val := hevj_gt; omega
          · exact h2
        have hnot : ¬ (ev j).val - (n - τ.size + 1) < τ.mark.val := by omega
        have hevj_lt := (ev j).isLt
        have hr_lt : (ev j).val - (n - τ.size + 1) < τ.size - 1 := by omega
        exact ⟨⟨(ev j).val - (n - τ.size + 1), hr_lt⟩, by dsimp; omega,
          Fin.ext (by rw [outerPosMap_val]; simp [hnot]; omega)⟩)
      (fun r hr _ j hj_eq ↦ by
        rw [← ev.lt_iff_lt, hj_eq, hev_m]
        change (σ.symm iv).val < (outerPosMap n τ hle r).val
        rw [outerPosMap_val]; simp [show ¬ r.val < τ.mark.val by omega]; omega)
      (fun j hmj _ ↦ by
        have hmj' : τ.mark.val < j.val := hmj
        have hnot : ¬ j.val - 1 < τ.mark.val := by omega
        have hj_lt_sz := j.isLt; have hr_lt : j.val - 1 < τ.size - 1 := by omega
        exact ⟨⟨j.val - 1, hr_lt⟩, by dsimp; omega,
          Fin.ext (by simp [delMarkIdx, hnot]; omega)⟩)
      (fun r hr _ ↦ by
        change τ.mark.val < (delMarkIdx τ r).val
        simp [delMarkIdx, show ¬ r.val < τ.mark.val by omega]; omega)
    intro r
    by_cases hr : r.val < τ.mark.val
    · refine side_lt_of_region_card_eq hle (fun x ↦ x.val < τ.mark.val) hσ_outer hleft_card
        (fun x y hx hy ↦ ?_) hr
      have hx_lt : x.val < τ.size := by have := x.isLt; omega
      have hy_lt : y.val < τ.size := by have := y.isLt; omega
      have hex : outerPosMap n τ hle x = eL ⟨x.val, hx_lt⟩ := by
        rw [heL_lt ⟨x.val, hx_lt⟩ (Fin.mk_lt_mk.mpr hx)]
        refine Fin.ext ?_; rw [outerPosMap_val]; simp [hx]
      have hey : outerPosMap n τ hle y = eL ⟨y.val, hy_lt⟩ := by
        rw [heL_lt ⟨y.val, hy_lt⟩ (Fin.mk_lt_mk.mpr hy)]
        refine Fin.ext ?_; rw [outerPosMap_val]; simp [hy]
      have hdx : delMarkIdx τ x = (⟨x.val, hx_lt⟩ : Fin τ.size).cast hsz :=
        Fin.ext (by simp [delMarkIdx, hx])
      have hdy : delMarkIdx τ y = (⟨y.val, hy_lt⟩ : Fin τ.size).cast hsz :=
        Fin.ext (by simp [delMarkIdx, hy])
      rw [hex, hey, hdx, hdy]; exact heL_iso ⟨x.val, hx_lt⟩ ⟨y.val, hy_lt⟩
    · refine side_lt_of_region_card_eq hle (fun x ↦ τ.mark.val ≤ x.val) hσ_outer hright_card
        (fun x y hx hy ↦ ?_) (Nat.le_of_not_lt hr)
      have hx_r : x.val < τ.size - 1 := x.isLt; have hy_r : y.val < τ.size - 1 := y.isLt
      have hx_lt : x.val + 1 < τ.size := by omega
      have hy_lt : y.val + 1 < τ.size := by omega
      have hex : outerPosMap n τ hle x = eR ⟨x.val + 1, hx_lt⟩ := by
        rw [heR_gt ⟨x.val + 1, hx_lt⟩ (Fin.mk_lt_mk.mpr (by omega))]
        refine Fin.ext ?_; rw [outerPosMap_val]; simp [show ¬ x.val < τ.mark.val by omega]; omega
      have hey : outerPosMap n τ hle y = eR ⟨y.val + 1, hy_lt⟩ := by
        rw [heR_gt ⟨y.val + 1, hy_lt⟩ (Fin.mk_lt_mk.mpr (by omega))]
        refine Fin.ext ?_; rw [outerPosMap_val]; simp [show ¬ y.val < τ.mark.val by omega]; omega
      have hdx : delMarkIdx τ x = (⟨x.val + 1, hx_lt⟩ : Fin τ.size).cast hsz :=
        Fin.ext (by simp [delMarkIdx, show ¬ x.val < τ.mark.val by omega])
      have hdy : delMarkIdx τ y = (⟨y.val + 1, hy_lt⟩ : Fin τ.size).cast hsz :=
        Fin.ext (by simp [delMarkIdx, show ¬ y.val < τ.mark.val by omega])
      rw [hex, hey, hdx, hdy]; exact heR_iso ⟨x.val + 1, hx_lt⟩ ⟨y.val + 1, hy_lt⟩
  have hev_eq_outer : ∀ r : Fin (τ.size - 1),
      (τ.pattern.perm (delMarkIdx τ r)).val < v →
        ev ((delMarkIdx τ r).cast hsz.symm) = outerPosMap n τ hle r := fun r hr ↦ by
    let Pr := Finset.univ.filter (fun r : Fin (τ.size - 1) ↦
      (τ.pattern.perm (delMarkIdx τ r)).val < v)
    let Qn := Finset.univ.filter (fun i : Fin n ↦
      i ∈ MarkedPattern.outerPositions n τ ∧ (σ i).val < v)
    have hQn_eq : Qn = Pr.image (outerPosMap n τ hle) := by
      ext i; simp only [Qn, Pr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hp, hl⟩ ↦ ?_, fun ⟨r', hr', he⟩ ↦ ?_⟩
      · rw [← MarkedPattern.toFinset_outerPositionsList, List.mem_toFinset,
          List.mem_iff_getElem] at hp
        rcases hp with ⟨k, hk, rfl⟩
        let r' : Fin (τ.size - 1) := ⟨k, by rwa [← MarkedPattern.length_outerPositionsList hle]⟩
        exact ⟨r', (hside_lt r').mp hl, rfl⟩
      · subst he; refine ⟨?_, (hside_lt r').mpr hr'⟩
        rw [← MarkedPattern.toFinset_outerPositionsList, List.mem_toFinset]
        exact List.getElem_mem _
    exact orderEmb_eq_of_eq_card_image (Pr := Pr) (Qn := Qn)
      (f1 := fun x ↦ ev ((delMarkIdx τ x).cast hsz.symm)) (f2 := outerPosMap n τ hle)
      (fun a b hab ↦ ev.strictMono (delMarkIdx_strictMono τ hab)) (outerPosMap_strictMono τ hle)
      (fun x hx ↦ by
        have hx' : (τ.pattern.perm (delMarkIdx τ x)).val < v := (Finset.mem_filter.mp hx).2
        have hlt_iv : σ (ev ((delMarkIdx τ x).cast hsz.symm)) < iv := by
          rw [← σ.apply_symm_apply iv, ← hev_m]; exact (hev_iso _ m).mpr hx'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hev_outer ((delMarkIdx τ x).cast hsz.symm) (by simpa using hx'), hlt_iv⟩)
      (fun x hx ↦ by rw [hQn_eq]; exact Finset.mem_image_of_mem _ hx)
      (by rw [hQn_eq, Finset.card_image_of_injective _ (outerPosMap_strictMono τ hle).injective])
      (by simpa [Pr] using hr)
  have het_eq_outer : ∀ r : Fin (τ.size - 1),
      v < (τ.pattern.perm (delMarkIdx τ r)).val →
        et ((delMarkIdx τ r).cast hsz.symm) = outerPosMap n τ hle r := fun r hr ↦ by
    let Pr := Finset.univ.filter (fun r : Fin (τ.size - 1) ↦
      v < (τ.pattern.perm (delMarkIdx τ r)).val)
    let Qn := Finset.univ.filter (fun i : Fin n ↦
      i ∈ MarkedPattern.outerPositions n τ ∧ n - τ.size + v < (σ i).val)
    have hQn_eq : Qn = Pr.image (outerPosMap n τ hle) := by
      ext i; simp only [Qn, Pr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hp, hg⟩ ↦ ?_, fun ⟨r', hr', he⟩ ↦ ?_⟩
      · rw [← MarkedPattern.toFinset_outerPositionsList, List.mem_toFinset,
          List.mem_iff_getElem] at hp
        rcases hp with ⟨k, hk, rfl⟩
        let r' : Fin (τ.size - 1) := ⟨k, by rwa [← MarkedPattern.length_outerPositionsList hle]⟩
        refine ⟨r', ?_, rfl⟩
        by_contra hnot
        have hne' : (τ.pattern.perm (delMarkIdx τ r')).val ≠ v := fun h ↦
          delMarkIdx_ne_mark τ r' (τ.pattern.perm.injective (Fin.ext h))
        have hσlt := (hside_lt r').mpr (by omega)
        have hgt' : n - τ.size + v < (σ (outerPosMap n τ hle r')).val := hg
        omega
      · subst he
        have hσ_nlt : ¬ (σ (outerPosMap n τ hle r')).val < v := by rw [hside_lt r']; omega
        refine ⟨?_, (hσ_outer r').resolve_left hσ_nlt⟩
        rw [← MarkedPattern.toFinset_outerPositionsList, List.mem_toFinset]
        exact List.getElem_mem _
    exact orderEmb_eq_of_eq_card_image (Pr := Pr) (Qn := Qn)
      (f1 := fun x ↦ et ((delMarkIdx τ x).cast hsz.symm)) (f2 := outerPosMap n τ hle)
      (fun a b hab ↦ et.strictMono (delMarkIdx_strictMono τ hab)) (outerPosMap_strictMono τ hle)
      (fun x hx ↦ by
        have hx' : v < (τ.pattern.perm (delMarkIdx τ x)).val := (Finset.mem_filter.mp hx).2
        have hgt_top : inv_top < σ (et ((delMarkIdx τ x).cast hsz.symm)) := by
          rw [← σ.apply_symm_apply inv_top, ← het_m]; exact (het_iso m _).mpr hx'
        have hpos : et ((delMarkIdx τ x).cast hsz.symm) ∈ MarkedPattern.outerPositions n τ := by
          have hmem_v :
              σ (et ((delMarkIdx τ x).cast hsz.symm)) ∈ MarkedPattern.outerValues n τ := by
            rw [MarkedPattern.mem_outerValues]; exact Or.inr hgt_top
          rw [← himg, Finset.mem_image] at hmem_v
          rcases hmem_v with ⟨y, hy, hyeq⟩; rwa [σ.injective hyeq] at hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hgt_top⟩)
      (fun x hx ↦ by rw [hQn_eq]; exact Finset.mem_image_of_mem _ hx)
      (by rw [hQn_eq, Finset.card_image_of_injective _ (outerPosMap_strictMono τ hle).injective])
      (by simpa [Pr] using hr)
  intro a b
  have hne_a : (τ.pattern.perm (delMarkIdx τ a)).val ≠ v := fun h ↦
    delMarkIdx_ne_mark τ a (τ.pattern.perm.injective (Fin.ext h))
  have hne_b : (τ.pattern.perm (delMarkIdx τ b)).val ≠ v := fun h ↦
    delMarkIdx_ne_mark τ b (τ.pattern.perm.injective (Fin.ext h))
  rcases lt_or_gt_of_ne hne_a with ha | ha <;> rcases lt_or_gt_of_ne hne_b with hb | hb
  · rw [← hev_eq_outer a ha, ← hev_eq_outer b hb]; exact hev_iso _ _
  · have hσa : (σ (outerPosMap n τ hle a)).val < v := (hside_lt a).mpr ha
    have hσb : n - τ.size + v < (σ (outerPosMap n τ hle b)).val :=
      (hσ_outer b).resolve_left (by rw [hside_lt b]; omega)
    exact iff_of_true (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (ha.trans hb))
  · have hσa : n - τ.size + v < (σ (outerPosMap n τ hle a)).val :=
      (hσ_outer a).resolve_left (by rw [hside_lt a]; omega)
    have hσb : (σ (outerPosMap n τ hle b)).val < v := (hside_lt b).mpr hb
    exact iff_of_false (not_lt.mpr (Fin.le_def.mpr (by omega)))
      (not_lt.mpr (Fin.le_def.mpr (hb.trans ha).le))
  · rw [← het_eq_outer a ha, ← het_eq_outer b hb]; exact het_iso _ _

theorem outer_iso_of_wordReduction_eq {n : ℕ} {σ : Perm (Fin n)} {τ : MarkedPattern}
    (hle : τ.size ≤ n)
    (hred : wordReduction (outerPermWord σ τ) = wordReduction τ.deletedMarkWord) :
    ∀ a b : Fin (τ.size - 1),
      σ (outerPosMap n τ hle a) < σ (outerPosMap n τ hle b) ↔
        τ.pattern.perm (delMarkIdx τ a) < τ.pattern.perm (delMarkIdx τ b) := fun a b ↦ by
  have ha1 : a.val < (outerPermWord σ τ).length := by rw [length_outerPermWord hle]; exact a.isLt
  have hb1 : b.val < (outerPermWord σ τ).length := by rw [length_outerPermWord hle]; exact b.isLt
  have ha2 : a.val < τ.deletedMarkWord.length := by
    rw [MarkedPattern.length_deletedMarkWord]; exact a.isLt
  have hb2 : b.val < τ.deletedMarkWord.length := by
    rw [MarkedPattern.length_deletedMarkWord]; exact b.isLt
  have h1 := (getElem_wordReduction_lt_iff (outerPermWord σ τ) ha1 hb1).symm
  have h2 := (getElem_wordReduction_lt_iff τ.deletedMarkWord ha2 hb2).symm
  have ga : (outerPermWord σ τ)[a.val] = σ (outerPosMap n τ hle a) := by
    simp [outerPermWord_def, outerPosMap]
  have gb : (outerPermWord σ τ)[b.val] = σ (outerPosMap n τ hle b) := by
    simp [outerPermWord_def, outerPosMap]
  rw [← ga, ← gb, ← getElem_deletedMarkWord τ a, ← getElem_deletedMarkWord τ b, h1, h2]
  simp only [hred]

private lemma hasPmpMatch_mid_of_outer {n : ℕ} {σ : Perm (Fin n)} {τ : MarkedPattern}
    (hle : τ.size ≤ n)
    (himg : (MarkedPattern.outerPositions n τ).image σ = MarkedPattern.outerValues n τ)
    (hred : wordReduction (outerPermWord σ τ) = wordReduction τ.deletedMarkWord)
    {i : Fin n} (hi : τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val) :
    HasPmpMatch σ τ i := by
  have hsz := MarkedPattern.size_def τ
  have hm_lt : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
  let v := (τ.pattern.perm τ.mark).val
  have hlt_iso := outer_iso_of_wordReduction_eq hle hred
  have hσi_mid : v ≤ (σ i).val ∧ (σ i).val ≤ n - τ.size + v := by
    have hi_outer : i ∉ MarkedPattern.outerPositions n τ := by
      rw [MarkedPattern.mem_outerPositions]; omega
    have hσi_outer : σ i ∉ MarkedPattern.outerValues n τ := by
      rw [← himg]; intro hm; rcases Finset.mem_image.mp hm with ⟨x, hx, hxeq⟩
      exact hi_outer (σ.injective hxeq ▸ hx)
    rw [MarkedPattern.mem_outerValues] at hσi_outer
    change ¬ ((σ i).val < v ∨ n - τ.size + v < (σ i).val) at hσi_outer; omega
  have hmid_lt : ∀ r : Fin (τ.size - 1),
      σ (outerPosMap n τ hle r) < σ i ↔
        τ.pattern.perm (delMarkIdx τ r) < τ.pattern.perm τ.mark := fun r ↦ by
    have heq := outerPosMap_lt_val_iff_delMarkIdx_lt_val_of_iso hle himg hlt_iso r
    have hne_τ : (τ.pattern.perm (delMarkIdx τ r)).val ≠ v := fun h ↦
      delMarkIdx_ne_mark τ r (τ.pattern.perm.injective (Fin.ext h))
    have hmem : σ (outerPosMap n τ hle r) ∈ MarkedPattern.outerValues n τ := by
      rw [← himg]; refine Finset.mem_image.mpr ⟨outerPosMap n τ hle r, ?_, rfl⟩
      rw [← MarkedPattern.toFinset_outerPositionsList, List.mem_toFinset]; exact List.getElem_mem _
    rw [MarkedPattern.mem_outerValues] at hmem
    rcases lt_or_gt_of_ne hne_τ with hr_lt | hr_gt
    · have hσ_lt := heq.mpr hr_lt
      exact iff_of_true (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr hr_lt)
    · have hσ_gt : n - τ.size + v < (σ (outerPosMap n τ hle r)).val :=
        hmem.resolve_left (by rw [heq]; omega)
      exact iff_of_false (not_lt.mpr (Fin.le_def.mpr (by omega)))
        (not_lt.mpr (Fin.le_def.mpr hr_gt.le))
  let posFun : Fin τ.size → Fin n := fun j ↦
    if hjm : j.val < τ.mark.val then outerPosMap n τ hle ⟨j.val, by omega⟩
    else if hj_eq : j.val = τ.mark.val then i
    else outerPosMap n τ hle ⟨j.val - 1, by have := j.isLt; omega⟩
  have hposFun_mark : posFun (τ.mark.cast hsz.symm) = i := by dsimp only [posFun]; simp
  have hposFun_sm : StrictMono posFun := fun a b hab ↦ by
    have hlt_ab : a.val < b.val := hab; dsimp only [posFun]
    by_cases ha1 : a.val < τ.mark.val <;> by_cases hb1 : b.val < τ.mark.val
    · simp only [ha1, hb1, ↓reduceDIte]
      exact outerPosMap_strictMono τ hle (Fin.mk_lt_mk.mpr hlt_ab)
    · simp only [ha1, hb1, ↓reduceDIte]
      by_cases hb2 : b.val = τ.mark.val
      · simp only [hb2, ↓reduceDIte]
        exact (outerPosMap_lt_iff_delMarkIdx_lt hle hi ⟨a.val, by omega⟩).mpr
          ((delMarkIdx_lt_mark_iff τ ⟨a.val, by omega⟩).mpr ha1)
      · simp only [hb2, ↓reduceDIte]
        exact outerPosMap_strictMono τ hle (Fin.mk_lt_mk.mpr (by omega))
    · exfalso; omega
    · by_cases ha2 : a.val = τ.mark.val
      · have hb2 : ¬ b.val = τ.mark.val := by omega
        have ha1' : ¬ τ.mark.val < τ.mark.val := Nat.lt_irrefl _
        simp only [ha2, ha1', hb1, hb2, ↓reduceDIte]
        have hnot_sub : ¬ b.val - 1 < τ.mark.val := by omega
        have hb_sub : b.val - 1 < τ.size - 1 := by have := b.isLt; omega
        have hlt' := (outerPosMap_lt_iff_delMarkIdx_lt hle hi ⟨b.val - 1, hb_sub⟩).not.mpr
          (by rw [delMarkIdx_lt_mark_iff]; exact hnot_sub)
        rcases lt_or_eq_of_le (not_lt.mp hlt') with hlt_res | heq_res
        · exact hlt_res
        · exfalso
          have hmem : i ∈ MarkedPattern.outerPositions n τ := by
            rw [heq_res, ← MarkedPattern.toFinset_outerPositionsList, List.mem_toFinset]
            exact List.getElem_mem _
          rw [MarkedPattern.mem_outerPositions] at hmem; omega
      · have hb2 : ¬ b.val = τ.mark.val := by omega
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
        exact outerPosMap_strictMono τ hle (Fin.mk_lt_mk.mpr (by omega))
  let toIdx? : Fin τ.size → Option (Fin (τ.size - 1)) := fun j ↦
    if h1 : j.val < τ.mark.val then some ⟨j.val, by omega⟩
    else if h2 : j.val = τ.mark.val then none
    else some ⟨j.val - 1, by have := j.isLt; omega⟩
  have hpos_of_some : ∀ (j : Fin τ.size) (r : Fin (τ.size - 1)), toIdx? j = some r →
      posFun j = outerPosMap n τ hle r ∧ delMarkIdx τ r = j.cast hsz := fun j r h ↦ by
    dsimp only [toIdx?, posFun] at h ⊢
    by_cases h1 : j.val < τ.mark.val
    · simp only [h1, ↓reduceDIte, Option.some.injEq] at h
      subst h; exact ⟨by simp [h1], Fin.ext (by simp [delMarkIdx, h1])⟩
    · by_cases h2 : j.val = τ.mark.val
      · simp [h2] at h
      · simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at h
        have hlt_sz := j.isLt; have hnot_sub : ¬ j.val - 1 < τ.mark.val := by omega
        subst h; exact ⟨by simp [h1, h2], Fin.ext (by simp [delMarkIdx, hnot_sub]; omega)⟩
  have hpos_of_none : ∀ j : Fin τ.size, toIdx? j = none →
      posFun j = i ∧ j.cast hsz = τ.mark := fun j h ↦ by
    dsimp only [toIdx?, posFun] at h ⊢
    by_cases h1 : j.val < τ.mark.val
    · simp only [h1, ↓reduceDIte, reduceCtorEq] at h
    · by_cases h2 : j.val = τ.mark.val
      · exact ⟨by simp [h2], Fin.ext h2⟩
      · simp only [h1, h2, ↓reduceDIte, reduceCtorEq] at h
  have hne_σ : ∀ r, σ i ≠ σ (outerPosMap n τ hle r) := fun r h ↦ by
    have hmem : i ∈ MarkedPattern.outerPositions n τ := by
      rw [σ.injective h, ← MarkedPattern.toFinset_outerPositionsList, List.mem_toFinset]
      exact List.getElem_mem _
    rw [MarkedPattern.mem_outerPositions] at hmem; omega
  have hne_τ : ∀ r, τ.pattern.perm τ.mark ≠ τ.pattern.perm (delMarkIdx τ r) := fun r h ↦
    (delMarkIdx_ne_mark τ r) (τ.pattern.perm.injective h).symm
  rw [hasPmpMatch_iff]
  refine ⟨OrderEmbedding.ofStrictMono posFun hposFun_sm, hposFun_mark, fun a b ↦ ?_⟩
  change σ (posFun a) < σ (posFun b) ↔
    τ.pattern.perm (a.cast hsz) < τ.pattern.perm (b.cast hsz)
  cases ha : toIdx? a with
  | none =>
    obtain ⟨hpa, hma⟩ := hpos_of_none a ha
    cases hb : toIdx? b with
    | none =>
      obtain ⟨hpb, hmb⟩ := hpos_of_none b hb
      rw [hpa, hpb, hma, hmb]
      exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
    | some rb =>
      obtain ⟨hpb, hdb⟩ := hpos_of_some b rb hb
      rw [hpa, hpb, hma, ← hdb]
      exact ⟨fun hlt ↦ lt_of_le_of_ne (not_lt.mp fun hgt ↦ hlt.asymm ((hmid_lt rb).mpr hgt))
          (hne_τ rb),
        fun hlt ↦ lt_of_le_of_ne (not_lt.mp fun hgt ↦ hlt.asymm ((hmid_lt rb).mp hgt))
          (hne_σ rb)⟩
  | some ra =>
    obtain ⟨hpa, hda⟩ := hpos_of_some a ra ha
    cases hb : toIdx? b with
    | none =>
      obtain ⟨hpb, hmb⟩ := hpos_of_none b hb
      rw [hpa, hpb, ← hda, hmb]; exact hmid_lt ra
    | some rb =>
      obtain ⟨hpb, hdb⟩ := hpos_of_some b rb hb
      rw [hpa, hpb, ← hda, ← hdb]; exact hlt_iso ra rb

/-- Exact characterization of maximal `τ`-matches: for `τ.size ≤ n` and `σ : Perm (Fin n)`,
`pmpCount σ τ = n - τ.size + 1` iff `outerPositions n τ` maps under `σ` onto `outerValues n τ` and
`outerPermWord σ τ` has the same word reduction as `deletedMarkWord τ`. -/
theorem pmpCount_eq_sub_add_one_iff {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern)
    (hle : τ.size ≤ n) :
    pmpCount σ τ = n - τ.size + 1 ↔
      (MarkedPattern.outerPositions n τ).image σ = MarkedPattern.outerValues n τ ∧
        wordReduction (outerPermWord σ τ) = wordReduction (MarkedPattern.deletedMarkWord τ) := by
  have hsz := MarkedPattern.size_def τ
  have hm_lt : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
  let v := (τ.pattern.perm τ.mark).val
  have hv_lt : v < τ.size := by rw [hsz]; exact (τ.pattern.perm τ.mark).isLt
  constructor
  · intro hcnt
    have hall_match : ∀ i : Fin n,
        HasPmpMatch σ τ i ↔ τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val := by
      let mid := Finset.univ.filter (fun i : Fin n ↦
        τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val)
      have hmid_card : mid.card = n - τ.size + 1 := by
        have hcomp : mid = (MarkedPattern.outerPositions n τ)ᶜ := by
          ext i; simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
            MarkedPattern.mem_outerPositions]; omega
        rw [hcomp, Finset.card_compl, Fintype.card_fin, MarkedPattern.card_outerPositions hle]
        omega
      have heq_set : pmpMatchSet σ τ = mid := Finset.eq_of_subset_of_card_le
        (fun i hi ↦ by
          simp only [mem_pmpMatchSet_iff] at hi
          simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]
          exact mark_le_of_hasPmpMatch hi)
        (by rw [← pmpCount_def, hcnt, hmid_card])
      intro i; rw [← mem_pmpMatchSet_iff, heq_set]; simp [mid]
    have hval_bounds : ∀ i : Fin n,
        τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val →
          v ≤ (σ i).val ∧ (σ i).val ≤ n - τ.size + v := fun i hi ↦ by
      obtain ⟨e, hmark, hiso⟩ := (hasPmpMatch_iff _ _ _).mp ((hall_match i).mpr hi)
      let m : Fin τ.size := τ.mark.cast hsz.symm
      have hleft : v ≤ (σ i).val := by
        let Sτ := Finset.univ.filter (fun u : Fin τ.size ↦
          τ.pattern.perm (u.cast hsz) < τ.pattern.perm τ.mark)
        have hsub : Finset.Iio (τ.pattern.perm τ.mark) ⊆
            Sτ.map ⟨fun u ↦ τ.pattern.perm (u.cast hsz),
              fun a b hab ↦ Fin.ext (Fin.mk.inj (τ.pattern.perm.injective hab))⟩ := by
          intro x hx; rw [Finset.mem_Iio] at hx
          refine Finset.mem_map.mpr ⟨(τ.pattern.perm.symm x).cast hsz.symm, ?_,
            Equiv.apply_symm_apply _ _⟩
          simp only [Sτ, Finset.mem_filter, Finset.mem_univ, true_and]
          convert hx using 2; simp
        have h1 : v ≤ Sτ.card := by
          simpa only [v, Fin.card_Iio] using (Finset.card_le_card hsub).trans (Finset.card_map _).le
        have h2 : Sτ.card ≤ (Finset.Iio (σ i)).card := by
          refine Finset.card_le_card_of_injOn (fun u ↦ σ (e u)) (fun u hu ↦ ?_)
            (fun a _ b _ hab ↦ e.injective (σ.injective hab))
          have hu' : τ.pattern.perm (u.cast hsz) < τ.pattern.perm τ.mark := by
            simpa only [Sτ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hu
          simp only [Finset.coe_Iio, Set.mem_Iio]; rw [← hmark]; exact (hiso u m).mpr hu'
        simpa only [Fin.card_Iio] using h1.trans h2
      have hright : τ.size - 1 - v ≤ n - 1 - (σ i).val := by
        let Sτ := Finset.univ.filter (fun u : Fin τ.size ↦
          τ.pattern.perm τ.mark < τ.pattern.perm (u.cast hsz))
        have hsub : Finset.Ioi (τ.pattern.perm τ.mark) ⊆
            Sτ.map ⟨fun u ↦ τ.pattern.perm (u.cast hsz),
              fun a b hab ↦ Fin.ext (Fin.mk.inj (τ.pattern.perm.injective hab))⟩ := by
          intro x hx; rw [Finset.mem_Ioi] at hx
          refine Finset.mem_map.mpr ⟨(τ.pattern.perm.symm x).cast hsz.symm, ?_,
            Equiv.apply_symm_apply _ _⟩
          simp only [Sτ, Finset.mem_filter, Finset.mem_univ, true_and]
          convert hx using 2; simp
        have h1 : τ.size - 1 - v ≤ Sτ.card := by
          simpa only [v, Fin.card_Ioi, hsz] using
            (Finset.card_le_card hsub).trans (Finset.card_map _).le
        have h2 : Sτ.card ≤ (Finset.Ioi (σ i)).card := by
          refine Finset.card_le_card_of_injOn (fun u ↦ σ (e u)) (fun u hu ↦ ?_)
            (fun a _ b _ hab ↦ e.injective (σ.injective hab))
          have hu' : τ.pattern.perm τ.mark < τ.pattern.perm (u.cast hsz) := by
            simpa only [Sτ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hu
          simp only [Finset.coe_Ioi, Set.mem_Ioi]; rw [← hmark]; exact (hiso m u).mpr hu'
        simpa only [Fin.card_Ioi] using h1.trans h2
      have hsi : (σ i).val < n := (σ i).isLt; exact ⟨hleft, by omega⟩
    have himg : (MarkedPattern.outerPositions n τ).image σ = MarkedPattern.outerValues n τ := by
      have heq_comp : (MarkedPattern.outerPositions n τ)ᶜ.image σ =
          (MarkedPattern.outerValues n τ)ᶜ := by
        refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
        · rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
          rw [Finset.mem_compl, MarkedPattern.mem_outerPositions] at hi
          rw [Finset.mem_compl, MarkedPattern.mem_outerValues]
          have hvb := hval_bounds i (by omega)
          change ¬ ((σ i).val < v ∨ n - τ.size + v < (σ i).val); omega
        · rw [Finset.card_image_of_injective _ σ.injective, Finset.card_compl, Finset.card_compl,
            Fintype.card_fin, MarkedPattern.card_outerPositions hle,
            MarkedPattern.card_outerValues hle]
      ext y; constructor
      · intro hy; rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        by_contra hnot
        have hnot' : σ i ∈ (MarkedPattern.outerValues n τ)ᶜ := Finset.mem_compl.mpr hnot
        rw [← heq_comp, Finset.mem_image] at hnot'; rcases hnot' with ⟨i', hi', hii'⟩
        have hneq := σ.injective hii'; subst hneq; exact (Finset.mem_compl.mp hi') hi
      · intro hy
        by_cases hpos : σ.symm y ∈ MarkedPattern.outerPositions n τ
        · exact Finset.mem_image.mpr ⟨σ.symm y, hpos, σ.apply_symm_apply y⟩
        · have hyc : y ∈ (MarkedPattern.outerValues n τ)ᶜ := by
            rw [← heq_comp, Finset.mem_image]
            exact ⟨σ.symm y, Finset.mem_compl.mpr hpos, σ.apply_symm_apply y⟩
          exact absurd hy (Finset.mem_compl.mp hyc)
    exact ⟨himg, wordReduction_outerPermWord_eq_of_iso hle
      (outer_iso_of_pmpCount_eq hle hall_match himg)⟩
  · rintro ⟨himg, hred⟩
    have hset : pmpMatchSet σ τ =
        Finset.univ.filter (fun i : Fin n ↦
          τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val) := by
      ext i; simp only [mem_pmpMatchSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨mark_le_of_hasPmpMatch, fun hi ↦ hasPmpMatch_mid_of_outer hle himg hred hi⟩
    rw [pmpCount_def, hset]
    have hcomp : Finset.univ.filter (fun i : Fin n ↦
        τ.mark.val ≤ i.val ∧ i.val ≤ n - τ.size + τ.mark.val) =
        (MarkedPattern.outerPositions n τ)ᶜ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        MarkedPattern.mem_outerPositions]; omega
    rw [hcomp, Finset.card_compl, Fintype.card_fin, MarkedPattern.card_outerPositions hle]; omega

end Claim12

end Papers.arxiv_2102_03867
