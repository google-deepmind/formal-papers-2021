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

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns
public import PaperLib.Combinatorics.PermutationPattern.BursteinConjecture
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.List.Dedup

/-!
# Positional Marked Patterns in Permutations: Core Definitions

Foundational definitions, generating polynomials, quadrant marked mesh pattern connections, and
multi-pattern extensions for positional marked patterns (`arXiv:2102.03867v4`), built directly on
`PatternPerm`, `PatternEmbedding`, `ContainsPattern`, `AvoidsPattern`, and
`PatternPerm.IsWilfEquivalent`.

## Main declarations

- **Word reduction (`wordReduction`)**: `wordReduction`, `wordReductionOneIndexed`, strict-order
  preservation, strict-monotone invariance, `wordReductionOneIndexed_benchmark`, and the
  duplicate-free bridge to `PatternPerm.ofList`.
- **Positional marked patterns (`MarkedPattern`)**: `MarkedPattern`, `MarkedPattern.size`,
  `MarkedPattern.ofSize`, `MarkedPattern.card_ofSize`, `MarkedPattern.ofList`, and canonical
  patterns of length `1`, `2`, `3`, and `4`.
- **Diagrams (`MarkedCell`)**: `MarkedCell`, `MarkedPattern.diagramCell`,
  `markedDiagramCell`.
- **Matching, statistics, and `pmp`-Wilf equivalence**: `HasPmpMatch`,
  `pmpMatchSet`, `pmpCount`, `MarkedPattern.pmpGenPoly`,
  `MarkedPattern.IsPmpWilfEquivalent`, `MarkedPattern.IsPmpWilfEquivalent.isWilfEquivalent`,
  3-index and 4-index match characterizations, and Section 2 benchmark.
- **Quadrant marked mesh patterns and multi-pattern extensions**: `MatchesMMP`,
  `mmpCount`, `matchesMMP_1010_iff`, Section 1 `MMP(2,0,2,0)` benchmark,
  `HasMultiPmpMatch`, `multiPmpMatchSet`, `multiPmpCount`,
  `MarkedPattern.multiPmpGenPoly`, `MarkedPattern.IsMultiPmpWilfEquivalent`, and singleton bridges.

## Source correspondence

Corresponds to Sections 1, 2 (Definitions 4–6), and 6 (multi-pattern definitions and singleton
bridge) of `arXiv:2102.03867v4` (`pmp.tex`):
- Section 1 (`MMP(a,b,c,d)` and `MMP(1,0,1,0)`): `MatchesMMP`, `mmpCount`,
  `matchesMMP_1010_iff`, `mmpCount_1010_eq`,
  `mmpCount_2020_example`.
- Section 2, Definition 4: `MarkedPattern`, `MarkedPattern.size`, `MarkedPattern.ofSize`,
  `MarkedPattern.card_ofSize`, `MarkedPattern.ofList`, `MarkedPattern.pmp1432At2_example`.
- Section 2, Definition 5: `wordReduction`, `wordReductionOneIndexed`,
  `wordReductionOneIndexed_benchmark`.
- Section 2, Definition 6: `HasPmpMatch`, `pmpMatchSet`,
  `pmpCount`, `MarkedPattern.pmpGenPoly`, `MarkedPattern.IsPmpWilfEquivalent`,
  `MarkedPattern.IsPmpWilfEquivalent.isWilfEquivalent`, `pmpCount_1432_benchmark`.
- Section 2, diagram representation: `MarkedCell`, `MarkedPattern.diagramCell`,
  `markedDiagramCell`, `hasPmpMatch_iff_subdiagram`.
- Section 6 (multi-pattern definitions): `HasMultiPmpMatch`,
  `multiPmpMatchSet`, `multiPmpCount`, `MarkedPattern.multiPmpGenPoly`,
  `MarkedPattern.IsMultiPmpWilfEquivalent`, `MarkedPattern.coeff_zero_multiPmpGenPoly`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

/-! ### 1. Word Reduction (`red(w)`) -/


section WordReduction

variable {α : Type*} [LinearOrder α]

/-- Zero-indexed word reduction of a list, replacing the `i`-th smallest distinct entry by `i`. -/
def wordReduction (w : List α) : List ℕ :=
  w.map (fun x ↦ (w.dedup.filter (fun y ↦ decide (y < x))).length)

/-- One-indexed word reduction `red(w)`, replacing the `i`-th smallest distinct entry by `i + 1`. -/
def wordReductionOneIndexed (w : List α) : List ℕ :=
  (wordReduction w).map (· + 1)

theorem wordReduction_def (w : List α) :
    wordReduction w = w.map (fun x ↦ (w.dedup.filter (fun y ↦ decide (y < x))).length) := rfl
theorem wordReductionOneIndexed_def (w : List α) :
    wordReductionOneIndexed w = (wordReduction w).map (· + 1) := rfl
@[simp, grind =] theorem wordReduction_nil : wordReduction ([] : List α) = [] := rfl
@[simp, grind =] theorem wordReductionOneIndexed_nil :
    wordReductionOneIndexed ([] : List α) = [] := rfl
@[simp, grind =] theorem wordReduction_singleton (a : α) : wordReduction [a] = [0] := by
  simp [wordReduction_def]
@[simp, grind =] theorem wordReductionOneIndexed_singleton (a : α) :
    wordReductionOneIndexed [a] = [1] := by
  simp [wordReductionOneIndexed_def]
@[simp, grind =] theorem length_wordReduction (w : List α) :
    (wordReduction w).length = w.length := by simp [wordReduction_def]
@[simp, grind =] theorem length_wordReductionOneIndexed (w : List α) :
    (wordReductionOneIndexed w).length = w.length := by simp [wordReductionOneIndexed_def]
@[simp, grind =] theorem getElem_wordReduction (w : List α) (i : ℕ)
    (hi : i < (wordReduction w).length) :
    (wordReduction w)[i] =
      (w.dedup.filter (fun y ↦ decide (y < w[i]'(by simpa using hi)))).length := by
  simp [wordReduction_def]
@[simp, grind =] theorem getElem_wordReductionOneIndexed (w : List α) (i : ℕ)
    (hi : i < (wordReductionOneIndexed w).length) :
    (wordReductionOneIndexed w)[i] = (wordReduction w)[i]'(by simpa using hi) + 1 := by
  simp [wordReductionOneIndexed_def]

private lemma filter_dedup_eq_toFinset_card (w : List α) (p : α → Bool) :
    (w.dedup.filter p).length = (w.toFinset.filter (fun y ↦ p y = true)).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_dedup w).filter _)]
  congr 1; ext y; simp

private lemma rank_lt_rank_iff_of_mem {w : List α} {a b : α} (ha : a ∈ w) (hb : b ∈ w) :
    (w.dedup.filter (fun y ↦ decide (y < a))).length <
      (w.dedup.filter (fun y ↦ decide (y < b))).length ↔ a < b := by
  have himp : ∀ x y : α, x ∈ w → x < y →
      (w.dedup.filter (fun z ↦ decide (z < x))).length <
        (w.dedup.filter (fun z ↦ decide (z < y))).length := fun x y hx hxy ↦ by
    rw [filter_dedup_eq_toFinset_card, filter_dedup_eq_toFinset_card]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [Finset.mem_filter, decide_eq_true_eq] at hz ⊢; exact ⟨hz.1, hz.2.trans hxy⟩
    · have hmem : x ∈ w.toFinset.filter (fun z ↦ decide (z < x) = true) :=
        heq ▸ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, decide_eq_true hxy⟩
      simp only [Finset.mem_filter, decide_eq_true_eq] at hmem; exact lt_irrefl x hmem.2
  refine ⟨fun hlt ↦ ?_, himp a b ha⟩
  rcases lt_trichotomy a b with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (himp b a hb h) (not_lt_of_gt hlt)

/-- Word reduction preserves strict relative order between any two positions. -/
theorem getElem_wordReduction_lt_iff (w : List α) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) :
    (wordReduction w)[i]'(by simpa using hi) < (wordReduction w)[j]'(by simpa using hj) ↔
      w[i] < w[j] := by
  simp only [getElem_wordReduction]
  exact rank_lt_rank_iff_of_mem (List.getElem_mem hi) (List.getElem_mem hj)

/-- One-indexed word reduction preserves strict relative order between any two positions. -/
theorem getElem_wordReductionOneIndexed_lt_iff (w : List α) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) :
    (wordReductionOneIndexed w)[i]'(by simpa using hi) <
        (wordReductionOneIndexed w)[j]'(by simpa using hj) ↔ w[i] < w[j] := by
  simp only [getElem_wordReductionOneIndexed, Nat.add_lt_add_iff_right]
  exact getElem_wordReduction_lt_iff w hi hj

/-- Word reduction is invariant under strictly monotone maps on the alphabet. -/
theorem wordReduction_map {β : Type*} [LinearOrder β] (w : List α) {f : α → β}
    (hf : StrictMono f) : wordReduction (w.map f) = wordReduction w := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hiw : i < w.length := by simpa using hi
  simp only [getElem_wordReduction, List.getElem_map, filter_dedup_eq_toFinset_card]
  have heq : (w.map f).toFinset = w.toFinset.image f := by ext y; simp
  rw [heq, Finset.filter_image]
  refine Finset.card_image_of_injective _ hf.injective |>.trans ?_
  congr 1; ext z; simp [hf.lt_iff_lt]

/-- One-indexed word reduction is invariant under strictly monotone maps on the alphabet. -/
theorem wordReductionOneIndexed_map {β : Type*} [LinearOrder β] (w : List α) {f : α → β}
    (hf : StrictMono f) : wordReductionOneIndexed (w.map f) = wordReductionOneIndexed w := by
  simp only [wordReductionOneIndexed_def, wordReduction_map w hf]

/-- Every entry of `(wordReduction w)` is strictly less than `w.dedup.length`. -/
theorem getElem_wordReduction_lt_length_dedup (w : List α) {i : ℕ} (hi : i < w.length) :
    (wordReduction w)[i]'(by simpa using hi) < w.dedup.length := by
  rw [getElem_wordReduction, filter_dedup_eq_toFinset_card,
    ← List.toFinset_card_of_nodup w.nodup_dedup]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun h ↦ ?_⟩)
  · simp only [Finset.mem_filter, List.mem_toFinset] at hy ⊢; exact List.mem_dedup.mpr hy.1
  · have hmem : w[i] ∈ w.toFinset.filter (fun y ↦ decide (y < w[i]) = true) :=
      h.symm ▸ (List.mem_toFinset.mpr (List.mem_dedup.mpr (List.getElem_mem hi)))
    simp only [Finset.mem_filter, decide_eq_true_eq] at hmem; exact lt_irrefl _ hmem.2

/-- Every entry of `(wordReduction w)` is strictly less than `w.length`. -/
theorem getElem_wordReduction_lt_length (w : List α) {i : ℕ} (hi : i < w.length) :
    (wordReduction w)[i]'(by simpa using hi) < w.length :=
  (getElem_wordReduction_lt_length_dedup w hi).trans_le w.dedup_sublist.length_le

/-- Concrete word-reduction benchmark: `red(25725) = 12312`. -/
theorem wordReductionOneIndexed_benchmark :
    wordReductionOneIndexed ([2, 5, 7, 2, 5] : List ℕ) = [1, 2, 3, 1, 2] := by decide

/-- A nonempty list has a nonempty one-indexed word reduction. -/
theorem wordReductionOneIndexed_ne_nil {w : List α} (hne : w ≠ []) :
    wordReductionOneIndexed w ≠ [] := fun h ↦ by
  have hlen : (wordReductionOneIndexed w).length = 0 := by simp [h]
  rw [length_wordReductionOneIndexed] at hlen; exact hne (List.length_eq_zero_iff.mp hlen)

/-- Every entry of `(wordReductionOneIndexed w)` lies in `1..(wordReductionOneIndexed w).length`. -/
theorem wordReductionOneIndexed_mem_bounds (w : List α) :
    ∀ x ∈ wordReductionOneIndexed w, 1 ≤ x ∧ x ≤ (wordReductionOneIndexed w).length := by
  intro x hx; simp only [wordReductionOneIndexed_def, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩; rw [List.mem_iff_getElem] at hy; rcases hy with ⟨j, hj, rfl⟩
  have hlt := getElem_wordReduction_lt_length w (by simpa using hj)
  simp only [length_wordReductionOneIndexed]; omega

/-- A duplicate-free list has a duplicate-free one-indexed word reduction. -/
theorem wordReductionOneIndexed_nodup {w : List α} (hnd : w.Nodup) :
    (wordReductionOneIndexed w).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b heq; dsimp only at heq
  have ha' : a.val < w.length := by simpa using a.isLt
  have hb' : b.val < w.length := by simpa using b.isLt
  have hlt : ¬ (wordReductionOneIndexed w)[a.val] < (wordReductionOneIndexed w)[b.val] ∧
      ¬ (wordReductionOneIndexed w)[b.val] < (wordReductionOneIndexed w)[a.val] := by
    rw [heq]; exact ⟨lt_irrefl _, lt_irrefl _⟩
  rw [getElem_wordReductionOneIndexed_lt_iff w ha' hb',
      getElem_wordReductionOneIndexed_lt_iff w hb' ha'] at hlt
  exact Fin.ext (hnd.getElem_inj_iff.mp (le_antisymm (not_lt.mp hlt.2) (not_lt.mp hlt.1)))

/-- For a nonempty duplicate-free word `w`, `PatternPerm.ofList` on `(wordReductionOneIndexed w)`
agrees entrywise with `(wordReduction w)`. -/
theorem val_perm_ofList_wordReductionOneIndexed (w : List α)
    (hne : wordReductionOneIndexed w ≠ [])
    (hbnd : ∀ x ∈ wordReductionOneIndexed w, 1 ≤ x ∧ x ≤ (wordReductionOneIndexed w).length)
    (hnd : (wordReductionOneIndexed w).Nodup) (i : Fin (wordReductionOneIndexed w).length) :
    ((PatternPerm.ofList (wordReductionOneIndexed w) hne hbnd hnd).perm i).val =
      (wordReduction w)[i.val]'(by simpa using i.isLt) := by
  rw [PatternPerm.val_perm_ofList, getElem_wordReductionOneIndexed]; simp

/-- For a nonempty duplicate-free word `w`, `PatternPerm.ofTuple` equals
`PatternPerm.ofList (wordReductionOneIndexed w)`. -/
theorem ofTuple_eq_ofList_wordReductionOneIndexed (w : List α) (hne : w ≠ []) (hnd : w.Nodup) :
    PatternPerm.ofTuple (List.length_pos_of_ne_nil hne)
      (fun i : Fin w.length ↦ w[i.val]) (fun _ _ h ↦ Fin.ext (hnd.getElem_inj_iff.mp h)) =
      PatternPerm.ofList (wordReductionOneIndexed w) (wordReductionOneIndexed_ne_nil hne)
        (wordReductionOneIndexed_mem_bounds w) (wordReductionOneIndexed_nodup hnd) := by
  symm
  refine PatternPerm.ofTuple_eq_of_isOrderIsomorphic (List.length_pos_of_ne_nil hne)
    (fun _ _ h ↦ Fin.ext (hnd.getElem_inj_iff.mp h)) (by simp) fun i j ↦ ?_
  let π := PatternPerm.ofList (wordReductionOneIndexed w) (wordReductionOneIndexed_ne_nil hne)
    (wordReductionOneIndexed_mem_bounds w) (wordReductionOneIndexed_nodup hnd)
  have hpi : ∀ k : Fin w.length,
      (π.perm (k.cast (length_wordReductionOneIndexed w).symm)).val =
        (wordReduction w)[k.val]'(by simp) := fun k ↦
    val_perm_ofList_wordReductionOneIndexed w _ _ _ _
  change (π.perm (i.cast _)).val < (π.perm (j.cast _)).val ↔ w[i.val] < w[j.val]
  rw [hpi i, hpi j]; exact getElem_wordReduction_lt_iff w i.isLt j.isLt

end WordReduction


/-! ### 2. Positional Marked Patterns (`S_k^*`) -/

/-- A positional marked pattern `τ ∈ S_k^*`: a finite nonempty permutation `pattern` (`π(τ)`)
equipped with a 0-indexed marked position `mark : Fin pattern.size` (`u(τ) - 1`). -/
@[ext]
structure MarkedPattern where
  /-- The underlying unmarked permutation `π(τ)`. -/
  pattern : PatternPerm
  /-- The 0-indexed position of the underlined element in `τ`. -/
  mark : Fin pattern.size

namespace MarkedPattern

section Core

/-- The length `k` of a positional marked pattern `τ ∈ S_k^*`. -/
def size (τ : MarkedPattern) : ℕ := τ.pattern.size
theorem size_def (τ : MarkedPattern) : τ.size = τ.pattern.size := rfl
@[simp, grind =] theorem size_mk (π : PatternPerm) (m : Fin π.size) :
    (⟨π, m⟩ : MarkedPattern).size = π.size := rfl
/-- Every positional marked pattern has strictly positive size. -/
theorem size_pos (τ : MarkedPattern) : 0 < τ.size := τ.pattern.size_pos

/-- Two `MarkedPattern` values are equal iff their sizes, permutation entries, and marked
positions agree in `ℕ`. -/
theorem eq_of_size_eq {τ₁ τ₂ : MarkedPattern} (hsz : τ₁.size = τ₂.size)
    (hperm : ∀ i : Fin τ₁.size, (τ₁.pattern.perm i).val = (τ₂.pattern.perm (i.cast hsz)).val)
    (hmark : τ₁.mark.val = τ₂.mark.val) : τ₁ = τ₂ := by
  have hp : τ₁.pattern = τ₂.pattern := PatternPerm.eq_of_size_eq hsz hperm
  cases τ₁ with | mk p₁ m₁ => cases τ₂ with | mk p₂ m₂ =>
    dsimp at hp hmark; subst hp; congr 1; exact Fin.ext hmark

/-- Computable decidable equality on `MarkedPattern`. -/
instance instDecidableEq : DecidableEq MarkedPattern := fun τ₁ τ₂ ↦
  if hp : τ₁.pattern = τ₂.pattern then
    match τ₁, τ₂, hp with
    | ⟨_, m₁⟩, ⟨_, m₂⟩, rfl =>
      if hm : m₁ = m₂ then isTrue (by subst hm; rfl)
      else isFalse (fun h ↦ hm (by cases h; rfl))
  else isFalse (fun h ↦ hp (congrArg pattern h))

/-- Construct a `MarkedPattern` from a nonempty duplicate-free 1-indexed list `l` of elements in
`{1, ..., l.length}` and a 0-indexed mark position `m < l.length`. -/
def ofList (l : List ℕ) (m : ℕ) (hne : l ≠ []) (hnd : l.Nodup)
    (hbnd : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length) (hm : m < l.length) : MarkedPattern where
  pattern := PatternPerm.ofList l hne hbnd hnd
  mark := ⟨m, hm⟩

@[simp, grind =] theorem pattern_ofList (l : List ℕ) (m : ℕ) (hne : l ≠ []) (hnd : l.Nodup)
    (hbnd : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length) (hm : m < l.length) :
    (ofList l m hne hnd hbnd hm).pattern = PatternPerm.ofList l hne hbnd hnd := rfl
@[simp, grind =] theorem size_ofList (l : List ℕ) (m : ℕ) (hne : l ≠ []) (hnd : l.Nodup)
    (hbnd : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length) (hm : m < l.length) :
    (ofList l m hne hnd hbnd hm).size = l.length := rfl
@[simp, grind =] theorem val_mark_ofList (l : List ℕ) (m : ℕ) (hne : l ≠ []) (hnd : l.Nodup)
    (hbnd : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length) (hm : m < l.length) :
    (ofList l m hne hnd hbnd hm).mark.val = m := rfl

/-- The finite set `S_k^*` of all positional marked patterns of size `k` (empty for `k = 0`). -/
def ofSize (k : ℕ) : Finset MarkedPattern :=
  if hk : 0 < k then
    ((Finset.univ : Finset (Equiv.Perm (Fin k))) ×ˢ (Finset.univ : Finset (Fin k))).map
      ⟨fun pm ↦ ⟨PatternPerm.ofPerm hk pm.1, pm.2⟩, fun a b h ↦ by
        have ha1 : a.1 = b.1 := PatternPerm.ofPerm_injective hk (congrArg pattern h)
        have ha2 : a.2.val = b.2.val := congrArg (fun τ ↦ τ.mark.val) h
        exact Prod.ext ha1 (Fin.ext ha2)⟩
  else ∅

@[simp, grind =] theorem ofSize_zero : ofSize 0 = ∅ := by simp [ofSize]

@[simp, grind =] theorem mem_ofSize {k : ℕ} {τ : MarkedPattern} :
    τ ∈ ofSize k ↔ τ.size = k := by
  unfold ofSize
  split_ifs with hk
  · simp only [Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨p, m, h⟩; cases h; rfl
    · intro hsz
      cases τ with | mk pat m => cases pat with | mk n hn p =>
        dsimp only [size_mk] at hsz; subst hsz; exact ⟨p, m, rfl⟩
  · simp only [Finset.notMem_empty, false_iff]; exact fun hsz ↦ hk (hsz ▸ τ.size_pos)

/-- For `k > 0`, `|S_k^*| = k! · k` (and `0` for `k = 0`). -/
theorem card_ofSize_ite (k : ℕ) :
    (ofSize k).card = if 0 < k then k.factorial * k else 0 := by
  unfold ofSize
  split_ifs with hk
  · rw [Finset.card_map, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
  · simp

/-- For `k > 0`, there are `k! · k` positional marked patterns of length `k`. -/
@[simp, grind =] theorem card_ofSize {k : ℕ} (hk : 0 < k) :
    (ofSize k).card = k.factorial * k := by rw [card_ofSize_ite, ite_eq_left hk]

end Core

section CanonicalPatterns

/-- The positional marked pattern `\underline{1}`. -/
def pmp1At1 : MarkedPattern := ⟨PatternPerm.perm1, ⟨0, by decide⟩⟩
/-- The positional marked pattern `\underline{1}2`. -/
def pmp12At1 : MarkedPattern := ⟨PatternPerm.perm12, ⟨0, by decide⟩⟩
/-- The positional marked pattern `1\underline{2}`. -/
def pmp12At2 : MarkedPattern := ⟨PatternPerm.perm12, ⟨1, by decide⟩⟩
/-- The positional marked pattern `\underline{2}1`. -/
def pmp21At1 : MarkedPattern := ⟨PatternPerm.perm21, ⟨0, by decide⟩⟩
/-- The positional marked pattern `2\underline{1}`. -/
def pmp21At2 : MarkedPattern := ⟨PatternPerm.perm21, ⟨1, by decide⟩⟩
/-- The positional marked pattern `\underline{1}23`. -/
def pmp123At1 : MarkedPattern := ⟨PatternPerm.perm123, ⟨0, by decide⟩⟩
/-- The positional marked pattern `1\underline{2}3`. -/
def pmp123At2 : MarkedPattern := ⟨PatternPerm.perm123, ⟨1, by decide⟩⟩
/-- The positional marked pattern `12\underline{3}`. -/
def pmp123At3 : MarkedPattern := ⟨PatternPerm.perm123, ⟨2, by decide⟩⟩
/-- The positional marked pattern `\underline{1}32`. -/
def pmp132At1 : MarkedPattern := ⟨PatternPerm.perm132, ⟨0, by decide⟩⟩
/-- The positional marked pattern `1\underline{3}2`. -/
def pmp132At2 : MarkedPattern := ⟨PatternPerm.perm132, ⟨1, by decide⟩⟩
/-- The positional marked pattern `13\underline{2}`. -/
def pmp132At3 : MarkedPattern := ⟨PatternPerm.perm132, ⟨2, by decide⟩⟩
/-- The positional marked pattern `\underline{2}13`. -/
def pmp213At1 : MarkedPattern := ⟨PatternPerm.perm213, ⟨0, by decide⟩⟩
/-- The positional marked pattern `2\underline{1}3`. -/
def pmp213At2 : MarkedPattern := ⟨PatternPerm.perm213, ⟨1, by decide⟩⟩

/-- The increasing permutation `1234` of length `4`. -/
def perm1234 : PatternPerm := PatternPerm.increasingPerm 4 (by decide)
/-- The permutation `1342` of length `4`. -/
def perm1342 : PatternPerm :=
  PatternPerm.ofList [1, 3, 4, 2] (by decide) (by decide) (by decide)
/-- The permutation `1324` of length `4`. -/
def perm1324 : PatternPerm :=
  PatternPerm.ofList [1, 3, 2, 4] (by decide) (by decide) (by decide)
/-- The permutation `2134` of length `4`. -/
def perm2134 : PatternPerm :=
  PatternPerm.ofList [2, 1, 3, 4] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm1234 : perm1234.size = 4 := rfl
@[simp, grind =] theorem size_perm1342 : perm1342.size = 4 := rfl
@[simp, grind =] theorem size_perm1324 : perm1324.size = 4 := rfl
@[simp, grind =] theorem size_perm2134 : perm2134.size = 4 := rfl
/-- Entry values of `perm1234`. -/
theorem val_perm_perm1234 (i : Fin 4) :
    (perm1234.perm i).val = ([0, 1, 2, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl
/-- Entry values of `perm1342`. -/
theorem val_perm_perm1342 (i : Fin 4) :
    (perm1342.perm i).val = ([0, 2, 3, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl
/-- Entry values of `perm1324`. -/
theorem val_perm_perm1324 (i : Fin 4) :
    (perm1324.perm i).val = ([0, 2, 1, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl
/-- Entry values of `perm2134`. -/
theorem val_perm_perm2134 (i : Fin 4) :
    (perm2134.perm i).val = ([1, 0, 2, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- The positional marked pattern `\underline{1}234`. -/
def pmp1234At1 : MarkedPattern := ⟨perm1234, ⟨0, by decide⟩⟩
/-- The positional marked pattern `1\underline{2}34`. -/
def pmp1234At2 : MarkedPattern := ⟨perm1234, ⟨1, by decide⟩⟩
/-- The positional marked pattern `\underline{1}243`. -/
def pmp1243At1 : MarkedPattern := ⟨PatternPerm.perm1243, ⟨0, by decide⟩⟩
/-- The positional marked pattern `1\underline{2}43`. -/
def pmp1243At2 : MarkedPattern := ⟨PatternPerm.perm1243, ⟨1, by decide⟩⟩
/-- The positional marked pattern `12\underline{4}3`. -/
def pmp1243At3 : MarkedPattern := ⟨PatternPerm.perm1243, ⟨2, by decide⟩⟩
/-- The positional marked pattern `\underline{1}432`. -/
def pmp1432At1 : MarkedPattern := ⟨PatternPerm.perm1432, ⟨0, by decide⟩⟩
/-- The positional marked pattern `1\underline{4}32`. -/
def pmp1432At2 : MarkedPattern := ⟨PatternPerm.perm1432, ⟨1, by decide⟩⟩
/-- The positional marked pattern `14\underline{3}2`. -/
def pmp1432At3 : MarkedPattern := ⟨PatternPerm.perm1432, ⟨2, by decide⟩⟩
/-- The positional marked pattern `\underline{2}143`. -/
def pmp2143At1 : MarkedPattern := ⟨PatternPerm.perm2143, ⟨0, by decide⟩⟩
/-- The positional marked pattern `2\underline{1}43`. -/
def pmp2143At2 : MarkedPattern := ⟨PatternPerm.perm2143, ⟨1, by decide⟩⟩
/-- The positional marked pattern `\underline{1}342`. -/
def pmp1342At1 : MarkedPattern := ⟨perm1342, ⟨0, by decide⟩⟩
/-- The positional marked pattern `1\underline{3}42`. -/
def pmp1342At2 : MarkedPattern := ⟨perm1342, ⟨1, by decide⟩⟩
/-- The positional marked pattern `13\underline{4}2`. -/
def pmp1342At3 : MarkedPattern := ⟨perm1342, ⟨2, by decide⟩⟩
/-- The positional marked pattern `134\underline{2}`. -/
def pmp1342At4 : MarkedPattern := ⟨perm1342, ⟨3, by decide⟩⟩
/-- The positional marked pattern `\underline{2}413`. -/
def pmp2413At1 : MarkedPattern := ⟨PatternPerm.perm2413, ⟨0, by decide⟩⟩
/-- The positional marked pattern `\underline{1}324`. -/
def pmp1324At1 : MarkedPattern := ⟨perm1324, ⟨0, by decide⟩⟩
/-- The positional marked pattern `1\underline{3}24`. -/
def pmp1324At2 : MarkedPattern := ⟨perm1324, ⟨1, by decide⟩⟩
/-- The positional marked pattern `\underline{2}134`. -/
def pmp2134At1 : MarkedPattern := ⟨perm2134, ⟨0, by decide⟩⟩
/-- The positional marked pattern `2\underline{1}34`. -/
def pmp2134At2 : MarkedPattern := ⟨perm2134, ⟨1, by decide⟩⟩

@[simp, grind =] theorem size_pmp1At1 : pmp1At1.size = 1 := rfl
@[simp, grind =] theorem val_mark_pmp1At1 : pmp1At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp12At1 : pmp12At1.size = 2 := rfl
@[simp, grind =] theorem val_mark_pmp12At1 : pmp12At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp12At2 : pmp12At2.size = 2 := rfl
@[simp, grind =] theorem val_mark_pmp12At2 : pmp12At2.mark.val = 1 := rfl
@[simp, grind =] theorem size_pmp21At1 : pmp21At1.size = 2 := rfl
@[simp, grind =] theorem val_mark_pmp21At1 : pmp21At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp21At2 : pmp21At2.size = 2 := rfl
@[simp, grind =] theorem val_mark_pmp21At2 : pmp21At2.mark.val = 1 := rfl
@[simp, grind =] theorem size_pmp123At1 : pmp123At1.size = 3 := rfl
@[simp, grind =] theorem val_mark_pmp123At1 : pmp123At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp123At2 : pmp123At2.size = 3 := rfl
@[simp, grind =] theorem val_mark_pmp123At2 : pmp123At2.mark.val = 1 := rfl
@[simp, grind =] theorem size_pmp123At3 : pmp123At3.size = 3 := rfl
@[simp, grind =] theorem val_mark_pmp123At3 : pmp123At3.mark.val = 2 := rfl
@[simp, grind =] theorem size_pmp132At1 : pmp132At1.size = 3 := rfl
@[simp, grind =] theorem val_mark_pmp132At1 : pmp132At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp132At2 : pmp132At2.size = 3 := rfl
@[simp, grind =] theorem val_mark_pmp132At2 : pmp132At2.mark.val = 1 := rfl
@[simp, grind =] theorem size_pmp132At3 : pmp132At3.size = 3 := rfl
@[simp, grind =] theorem val_mark_pmp132At3 : pmp132At3.mark.val = 2 := rfl
@[simp, grind =] theorem size_pmp213At1 : pmp213At1.size = 3 := rfl
@[simp, grind =] theorem val_mark_pmp213At1 : pmp213At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp213At2 : pmp213At2.size = 3 := rfl
@[simp, grind =] theorem val_mark_pmp213At2 : pmp213At2.mark.val = 1 := rfl
@[simp, grind =] theorem size_pmp1234At1 : pmp1234At1.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1234At1 : pmp1234At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp1234At2 : pmp1234At2.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1234At2 : pmp1234At2.mark.val = 1 := rfl
@[simp, grind =] theorem size_pmp1243At1 : pmp1243At1.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1243At1 : pmp1243At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp1243At2 : pmp1243At2.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1243At2 : pmp1243At2.mark.val = 1 := rfl
@[simp, grind =] theorem size_pmp1243At3 : pmp1243At3.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1243At3 : pmp1243At3.mark.val = 2 := rfl
@[simp, grind =] theorem size_pmp1432At1 : pmp1432At1.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1432At1 : pmp1432At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp1432At2 : pmp1432At2.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1432At2 : pmp1432At2.mark.val = 1 := rfl
@[simp, grind =] theorem size_pmp1432At3 : pmp1432At3.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1432At3 : pmp1432At3.mark.val = 2 := rfl
@[simp, grind =] theorem size_pmp2143At1 : pmp2143At1.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp2143At1 : pmp2143At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp2143At2 : pmp2143At2.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp2143At2 : pmp2143At2.mark.val = 1 := rfl
@[simp, grind =] theorem size_pmp1342At1 : pmp1342At1.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1342At1 : pmp1342At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp1342At2 : pmp1342At2.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1342At2 : pmp1342At2.mark.val = 1 := rfl
@[simp, grind =] theorem size_pmp1342At3 : pmp1342At3.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1342At3 : pmp1342At3.mark.val = 2 := rfl
@[simp, grind =] theorem size_pmp1342At4 : pmp1342At4.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1342At4 : pmp1342At4.mark.val = 3 := rfl
@[simp, grind =] theorem size_pmp2413At1 : pmp2413At1.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp2413At1 : pmp2413At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp1324At1 : pmp1324At1.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1324At1 : pmp1324At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp1324At2 : pmp1324At2.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp1324At2 : pmp1324At2.mark.val = 1 := rfl
@[simp, grind =] theorem size_pmp2134At1 : pmp2134At1.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp2134At1 : pmp2134At1.mark.val = 0 := rfl
@[simp, grind =] theorem size_pmp2134At2 : pmp2134At2.size = 4 := rfl
@[simp, grind =] theorem val_mark_pmp2134At2 : pmp2134At2.mark.val = 1 := rfl

/-- Concrete example for `1\underline{4}32`: underlying pattern `1432` and 1-indexed mark `2`. -/
theorem pmp1432At2_example :
    pmp1432At2.pattern = PatternPerm.perm1432 ∧ pmp1432At2.mark.val + 1 = 2 := ⟨rfl, rfl⟩

end CanonicalPatterns

end MarkedPattern

/-! ### 3. Diagram Representation -/

/-- The filling of a cell in the diagram of a permutation or positional marked pattern. -/
inductive MarkedCell
  /-- Empty cell. -/
  | empty
  /-- Unmarked permutation entry `\times`. -/
  | cross
  /-- Marked (underlined) permutation entry `\circ`. -/
  | circle
  deriving DecidableEq, Repr

namespace MarkedPattern

section Diagram

/-- The `(col, row)` cell of the `k × k` diagram of `τ ∈ S_k^*`: `\circ` if
`τ.pattern.perm col = row` and `col = τ.mark`, `\times` if `τ.pattern.perm col = row` and
`col ≠ τ.mark`, and empty otherwise. -/
def diagramCell (τ : MarkedPattern) (col row : Fin τ.pattern.size) : MarkedCell :=
  if τ.pattern.perm col = row then
    if col = τ.mark then MarkedCell.circle else MarkedCell.cross
  else MarkedCell.empty

theorem diagramCell_def (τ : MarkedPattern) (col row : Fin τ.pattern.size) :
    τ.diagramCell col row =
      if τ.pattern.perm col = row then
        if col = τ.mark then MarkedCell.circle else MarkedCell.cross
      else MarkedCell.empty := rfl

@[simp, grind =] theorem diagramCell_circle_iff (τ : MarkedPattern)
    (col row : Fin τ.pattern.size) :
    τ.diagramCell col row = MarkedCell.circle ↔ τ.pattern.perm col = row ∧ col = τ.mark := by
  unfold diagramCell; split_ifs with h1 h2
  · subst h2; simp [h1]
  · simp [h2]
  · simp [h1]

@[simp, grind =] theorem diagramCell_cross_iff (τ : MarkedPattern)
    (col row : Fin τ.pattern.size) :
    τ.diagramCell col row = MarkedCell.cross ↔ τ.pattern.perm col = row ∧ col ≠ τ.mark := by
  unfold diagramCell; split_ifs with h1 h2
  · simp [h2]
  · simp [h1, h2]
  · simp [h1]

@[simp, grind =] theorem diagramCell_empty_iff (τ : MarkedPattern)
    (col row : Fin τ.pattern.size) :
    τ.diagramCell col row = MarkedCell.empty ↔ τ.pattern.perm col ≠ row := by
  unfold diagramCell; split_ifs with h1 <;> simp [h1]

end Diagram

end MarkedPattern


section Diagram

/-- The `(col, row)` cell of the diagram of `σ : Perm (Fin n)` with column `ℓ` marked `\circ`. -/
def markedDiagramCell {n : ℕ} (σ : Perm (Fin n)) (ℓ col row : Fin n) : MarkedCell :=
  if σ col = row then
    if col = ℓ then MarkedCell.circle else MarkedCell.cross
  else MarkedCell.empty

theorem markedDiagramCell_def {n : ℕ} (σ : Perm (Fin n)) (ℓ col row : Fin n) :
    markedDiagramCell σ ℓ col row =
      if σ col = row then
        if col = ℓ then MarkedCell.circle else MarkedCell.cross
      else MarkedCell.empty := rfl

@[simp, grind =] theorem markedDiagramCell_circle_iff {n : ℕ} (σ : Perm (Fin n))
    (ℓ col row : Fin n) :
    markedDiagramCell σ ℓ col row = MarkedCell.circle ↔ σ col = row ∧ col = ℓ := by
  unfold markedDiagramCell; split_ifs with h1 h2
  · subst h2; simp [h1]
  · simp [h2]
  · simp [h1]

@[simp, grind =] theorem markedDiagramCell_cross_iff {n : ℕ} (σ : Perm (Fin n))
    (ℓ col row : Fin n) :
    markedDiagramCell σ ℓ col row = MarkedCell.cross ↔ σ col = row ∧ col ≠ ℓ := by
  unfold markedDiagramCell; split_ifs with h1 h2
  · simp [h2]
  · simp [h1, h2]
  · simp [h1]

@[simp, grind =] theorem markedDiagramCell_empty_iff {n : ℕ} (σ : Perm (Fin n))
    (ℓ col row : Fin n) :
    markedDiagramCell σ ℓ col row = MarkedCell.empty ↔ σ col ≠ row := by
  unfold markedDiagramCell; split_ifs with h1 <;> simp [h1]

end Diagram

/-! ### 4. Positional Marked Pattern Matching, `pmpCount`, `pmpGenPoly`, and `pmp`-Wilf -/

section PmpMatching

/-- `σ : Perm (Fin n)` has a `τ`-match at `ℓ : Fin n` when a strictly increasing embedding
`e : Fin τ.size ↪o Fin n` maps `τ.mark` to `ℓ` and `i ↦ σ (e i)` is order-isomorphic to
`τ.pattern.perm`. -/
def HasPmpMatch {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) (ℓ : Fin n) : Prop :=
  ∃ e : Fin τ.size ↪o Fin n, e τ.mark = ℓ ∧ IsOrderIsomorphic (fun i ↦ σ (e i)) τ.pattern.perm

theorem hasPmpMatch_def {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) (ℓ : Fin n) :
    HasPmpMatch σ τ ℓ ↔
      ∃ e : Fin τ.size ↪o Fin n,
        e τ.mark = ℓ ∧ IsOrderIsomorphic (fun i ↦ σ (e i)) τ.pattern.perm := Iff.rfl

@[grind =] theorem hasPmpMatch_iff {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern)
    (ℓ : Fin n) :
    HasPmpMatch σ τ ℓ ↔
      ∃ e : Fin τ.size ↪o Fin n,
        e τ.mark = ℓ ∧ IsOrderIsomorphic (fun i ↦ σ (e i)) τ.pattern.perm := Iff.rfl

/-- `HasPmpMatch` expressed in terms of `PatternEmbedding` for positive `n`. -/
theorem hasPmpMatch_iff_exists_patternEmbedding {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n))
    (τ : MarkedPattern) (ℓ : Fin n) :
    HasPmpMatch σ τ ℓ ↔
      ∃ f : PatternEmbedding τ.pattern (PatternPerm.ofPerm hn σ), f τ.mark = ℓ :=
  ⟨fun ⟨e, hmark, hiso⟩ ↦ ⟨⟨e, hiso⟩, hmark⟩,
   fun ⟨f, hmark⟩ ↦ ⟨f.toOrderEmbedding, hmark, f.orderIso_values⟩⟩

/-- Computable decidability of `HasPmpMatch` via `PatternPerm.embeddings`. -/
instance instDecidableHasPmpMatch {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) (ℓ : Fin n) :
    Decidable (HasPmpMatch σ τ ℓ) :=
  if hn : 0 < n then
    decidable_of_iff
      ((PatternPerm.embeddings τ.pattern (PatternPerm.ofPerm hn σ)).filter
        (fun f ↦ f τ.mark = ℓ)).Nonempty
      (by
        rw [Finset.Nonempty]; simp only [Finset.mem_filter]
        exact ⟨fun ⟨f, _, hf⟩ ↦ (hasPmpMatch_iff_exists_patternEmbedding hn σ τ ℓ).mpr ⟨f, hf⟩,
          fun h ↦ let ⟨f, hf⟩ := (hasPmpMatch_iff_exists_patternEmbedding hn σ τ ℓ).mp h
            ⟨f, PatternPerm.mem_embeddings f, hf⟩⟩)
  else isFalse fun ⟨e, _⟩ ↦ hn (Nat.zero_le _ |>.trans_lt (e τ.mark).isLt)

/-- Subdiagram characterization of `HasPmpMatch`. -/
theorem hasPmpMatch_iff_subdiagram {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) (ℓ : Fin n) :
    HasPmpMatch σ τ ℓ ↔
      ∃ (e r : Fin τ.pattern.size ↪o Fin n),
        ∀ col row : Fin τ.pattern.size,
          markedDiagramCell σ ℓ (e col) (r row) = τ.diagramCell col row := by
  constructor
  · rintro ⟨e, hmark, hiso⟩; subst hmark
    let e' : Fin τ.pattern.size ↪o Fin n := e
    let valAt : Fin τ.pattern.size → Fin n := fun v ↦ σ (e' (τ.pattern.perm.symm v))
    have hsm : StrictMono valAt := fun u v huv ↦ by
      dsimp only [valAt]
      exact (hiso _ _).mpr (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact huv)
    let r : Fin τ.pattern.size ↪o Fin n := OrderEmbedding.ofStrictMono valAt hsm
    refine ⟨e', r, fun col row ↦ ?_⟩
    have hr_apply : r (τ.pattern.perm col) = σ (e' col) := by
      change valAt (τ.pattern.perm col) = σ (e' col); dsimp only [valAt]
      rw [Equiv.symm_apply_apply]
    have heq_iff : σ (e' col) = r row ↔ τ.pattern.perm col = row := by
      rw [← hr_apply]; exact r.injective.eq_iff
    by_cases h1 : τ.pattern.perm col = row
    · have h1' : σ (e' col) = r row := heq_iff.mpr h1
      by_cases h2 : col = τ.mark
      · have h2' : e' col = e τ.mark := congrArg e' h2
        rw [(markedDiagramCell_circle_iff _ _ _ _).mpr ⟨h1', h2'⟩,
          (MarkedPattern.diagramCell_circle_iff _ _ _).mpr ⟨h1, h2⟩]
      · have h2' : e' col ≠ e τ.mark := fun h ↦ h2 (e'.injective h)
        rw [(markedDiagramCell_cross_iff _ _ _ _).mpr ⟨h1', h2'⟩,
          (MarkedPattern.diagramCell_cross_iff _ _ _).mpr ⟨h1, h2⟩]
    · have h1' : σ (e' col) ≠ r row := mt heq_iff.mp h1
      rw [(markedDiagramCell_empty_iff _ _ _ _).mpr h1',
        (MarkedPattern.diagramCell_empty_iff _ _ _).mpr h1]
  · rintro ⟨e, r, hcell⟩
    have hmark : e τ.mark = ℓ := by
      have hc := hcell τ.mark (τ.pattern.perm τ.mark)
      have hr : τ.diagramCell τ.mark (τ.pattern.perm τ.mark) = MarkedCell.circle :=
        (MarkedPattern.diagramCell_circle_iff _ _ _).mpr ⟨rfl, rfl⟩
      rw [hr, markedDiagramCell_circle_iff] at hc; exact hc.2
    refine ⟨e, hmark, fun i j ↦ ?_⟩
    have hval : ∀ k : Fin τ.pattern.size, σ (e k) = r (τ.pattern.perm k) := fun k ↦ by
      have hc := hcell k (τ.pattern.perm k)
      by_cases hk : k = τ.mark
      · have hτ := (MarkedPattern.diagramCell_circle_iff τ k (τ.pattern.perm k)).mpr ⟨rfl, hk⟩
        rw [hτ, markedDiagramCell_circle_iff] at hc; exact hc.1
      · have hτ := (MarkedPattern.diagramCell_cross_iff τ k (τ.pattern.perm k)).mpr ⟨rfl, hk⟩
        rw [hτ, markedDiagramCell_cross_iff] at hc; exact hc.1
    change σ (e i) < σ (e j) ↔ τ.pattern.perm i < τ.pattern.perm j
    rw [hval i, hval j]; exact r.lt_iff_lt

/-- Standardization characterization of `HasPmpMatch` via `wordReductionOneIndexed`. -/
theorem hasPmpMatch_iff_wordReduction {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern)
    (ℓ : Fin n) :
    HasPmpMatch σ τ ℓ ↔
      ∃ e : Fin τ.size ↪o Fin n, e τ.mark = ℓ ∧
        let subseq : List (Fin n) := (List.finRange τ.size).map (fun j ↦ σ (e j))
        have hne : subseq ≠ [] := fun h ↦ by
          have hlen := congrArg List.length h
          simp only [subseq, List.length_map, List.length_finRange, List.length_nil] at hlen
          exact τ.size_pos.ne' hlen
        have hnd : subseq.Nodup :=
          (List.nodup_finRange τ.size).map (σ.injective.comp e.injective)
        PatternPerm.ofList (wordReductionOneIndexed subseq)
          (wordReductionOneIndexed_ne_nil hne)
          (wordReductionOneIndexed_mem_bounds subseq)
          (wordReductionOneIndexed_nodup hnd) = τ.pattern := by
  rw [hasPmpMatch_iff]; refine exists_congr fun e ↦ and_congr_right fun _ ↦ ?_; dsimp only
  let subseq : List (Fin n) := (List.finRange τ.size).map (fun j ↦ σ (e j))
  have hne : subseq ≠ [] := fun h ↦ by
    have hlen := congrArg List.length h
    simp only [subseq, List.length_map, List.length_finRange, List.length_nil] at hlen
    exact τ.size_pos.ne' hlen
  have hnd : subseq.Nodup := (List.nodup_finRange τ.size).map (σ.injective.comp e.injective)
  have hsub_len : subseq.length = τ.size := by simp [subseq]
  have hbridge := ofTuple_eq_ofList_wordReductionOneIndexed subseq hne hnd
  have htuple : PatternPerm.ofTuple (List.length_pos_of_ne_nil hne)
      (fun i : Fin subseq.length ↦ subseq[i.val])
      (fun _ _ h ↦ Fin.ext (hnd.getElem_inj_iff.mp h)) =
      PatternPerm.ofTuple τ.size_pos (fun j ↦ σ (e j)) (σ.injective.comp e.injective) := by
    refine PatternPerm.ofTuple_eq_of_isOrderIsomorphic τ.size_pos
      (σ.injective.comp e.injective) hsub_len fun i j ↦ ?_
    have hiso := PatternPerm.isOrderIsomorphic_ofTuple (List.length_pos_of_ne_nil hne)
      (fun k : Fin subseq.length ↦ subseq[k.val])
      (fun _ _ h ↦ Fin.ext (hnd.getElem_inj_iff.mp h))
    refine (hiso (i.cast hsub_len.symm) (j.cast hsub_len.symm)).trans ?_
    simp [subseq]; rfl
  rw [← hbridge, htuple]
  constructor
  · intro hiso
    exact (PatternPerm.ofTuple_eq_of_isOrderIsomorphic τ.size_pos
      (σ.injective.comp e.injective) rfl hiso.symm).symm
  · intro heq
    have hval := (PatternPerm.ext_iff.mp heq).2
    have hiso := (isOrderIsomorphic_def _ _).mp
      (PatternPerm.isOrderIsomorphic_ofTuple τ.size_pos (fun j ↦ σ (e j))
        (σ.injective.comp e.injective))
    refine (isOrderIsomorphic_def _ _).mpr fun i j ↦ (hiso i j).symm.trans ?_
    change ((PatternPerm.ofTuple τ.size_pos (fun j ↦ σ (e j))
        (σ.injective.comp e.injective)).perm i).val <
      ((PatternPerm.ofTuple τ.size_pos (fun j ↦ σ (e j))
        (σ.injective.comp e.injective)).perm j).val ↔
      (τ.pattern.perm i).val < (τ.pattern.perm j).val
    rw [hval i, hval j]; rfl

/-- Any permutation containing a `τ`-match at some position contains `τ.pattern`. -/
theorem containsPattern_of_hasPmpMatch {n : ℕ} {σ : Perm (Fin n)} {τ : MarkedPattern} {ℓ : Fin n}
    (h : HasPmpMatch σ τ ℓ) : σ.ContainsPattern τ.pattern := by
  obtain ⟨e, _, hiso⟩ := h
  exact (Equiv.Perm.containsPattern_iff_exists_orderEmbedding σ τ.pattern).mpr ⟨e, hiso⟩

/-- A permutation contains `τ.pattern` iff it has a `τ`-match at some position `ℓ`. -/
theorem containsPattern_iff_exists_hasPmpMatch {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) :
    σ.ContainsPattern τ.pattern ↔ ∃ ℓ : Fin n, HasPmpMatch σ τ ℓ :=
  ⟨fun h ↦ let ⟨e, hiso⟩ := (Equiv.Perm.containsPattern_iff_exists_orderEmbedding σ τ.pattern).mp h
    ⟨e τ.mark, e, rfl, hiso⟩, fun ⟨_, hℓ⟩ ↦ containsPattern_of_hasPmpMatch hℓ⟩

/-- The finset of positions `ℓ : Fin n` at which `σ` has a `τ`-match. -/
def pmpMatchSet {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) : Finset (Fin n) :=
  Finset.univ.filter (HasPmpMatch σ τ)
theorem pmpMatchSet_def {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) :
    pmpMatchSet σ τ = Finset.univ.filter (HasPmpMatch σ τ) := rfl
@[simp, grind =] theorem mem_pmpMatchSet_iff {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern)
    (ℓ : Fin n) : ℓ ∈ pmpMatchSet σ τ ↔ HasPmpMatch σ τ ℓ := by simp [pmpMatchSet_def]

/-- The positional marked pattern statistic `pmp_τ(σ)`, counting positions `ℓ` with a `τ`-match. -/
def pmpCount {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) : ℕ := (pmpMatchSet σ τ).card
theorem pmpCount_def {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) :
    pmpCount σ τ = (pmpMatchSet σ τ).card := rfl

/-- `pmp_τ(σ) ≤ n` for every `σ ∈ S_n`. -/
theorem pmpCount_le_card {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) : pmpCount σ τ ≤ n := by
  rw [pmpCount_def, pmpMatchSet_def]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- `pmp_τ(σ) = 0` iff `σ` avoids `π(τ)`. -/
theorem pmpCount_eq_zero_iff_avoidsPattern {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) :
    pmpCount σ τ = 0 ↔ σ.AvoidsPattern τ.pattern := by
  rw [pmpCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_pmpMatchSet_iff, Equiv.Perm.avoidsPattern_iff,
    containsPattern_iff_exists_hasPmpMatch, not_exists]

/-- `0 < pmp_τ(σ)` iff `σ` contains `π(τ)`. -/
theorem pmpCount_pos_iff_containsPattern {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) :
    0 < pmpCount σ τ ↔ σ.ContainsPattern τ.pattern := by
  rw [Nat.pos_iff_ne_zero, ne_eq, pmpCount_eq_zero_iff_avoidsPattern, Equiv.Perm.avoidsPattern_iff,
    not_not]

@[simp, grind =] theorem pmpCount_zero {τ : MarkedPattern} (σ : Perm (Fin 0)) :
    pmpCount σ τ = 0 := by
  rw [pmpCount_eq_zero_iff_avoidsPattern]; exact Equiv.Perm.avoidsPattern_zero σ τ.pattern

end PmpMatching

section PmpIndexCharacterizations

private def pos3Fin {α : Type*} (i j k : α) : Fin 3 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k

private def pos4Fin {α : Type*} (i j k l : α) : Fin 4 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l

private lemma hasPmpMatch_triple_iff {n : ℕ} {σ : Perm (Fin n)} {τ : MarkedPattern}
    (hsz : τ.size = 3) (m a b c : Fin 3) (hm : τ.mark.val = m.val)
    (ha : (τ.pattern.perm (a.cast hsz.symm)).val = 0)
    (hb : (τ.pattern.perm (b.cast hsz.symm)).val = 1)
    (hc : (τ.pattern.perm (c.cast hsz.symm)).val = 2) (ℓ : Fin n) :
    HasPmpMatch σ τ ℓ ↔
      ∃ i j k : Fin n, i < j ∧ j < k ∧ pos3Fin i j k m = ℓ ∧
        σ (pos3Fin i j k a) < σ (pos3Fin i j k b) ∧
        σ (pos3Fin i j k b) < σ (pos3Fin i j k c) := by
  cases τ with | mk pat mk => cases pat with | mk sz hszp p =>
    dsimp only [MarkedPattern.size_mk] at hsz; subst hsz
    have hm' : mk = m := Fin.ext hm
    have ha' : p a = 0 := Fin.ext ha; have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    rw [hasPmpMatch_iff]
    constructor
    · rintro ⟨e, he, hiso⟩
      let e' : Fin 3 ↪o Fin n := e; have he' : e' m = ℓ := hm' ▸ he
      have hpos : ∀ t : Fin 3, pos3Fin (e' 0) (e' 1) (e' 2) t = e' t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨e' 0, e' 1, e' 2, e'.strictMono (by decide : (0 : Fin 3) < 1),
        e'.strictMono (by decide : (1 : Fin 3) < 2), by rw [hpos, he'], ?_, ?_⟩
      · rw [hpos, hpos]; exact (hiso a b).mpr (by change p a < p b; rw [ha', hb']; decide)
      · rw [hpos, hpos]; exact (hiso b c).mpr (by change p b < p c; rw [hb', hc']; decide)
    · rintro ⟨i, j, k, hij, hjk, hℓ, hab, hbc⟩
      have hsm_pos : StrictMono (pos3Fin i j k) := by
        rw [Fin.strictMono_iff_lt_succ]; intro t; fin_cases t <;> assumption
      have hsm_val : StrictMono (fun x : Fin 3 ↦ σ (pos3Fin i j k (p.symm x))) := by
        rw [Fin.strictMono_iff_lt_succ]; intro t; fin_cases t
        · simpa [h0, h1] using hab
        · simpa [h1, h2] using hbc
      let emb : Fin 3 ↪o Fin n := OrderEmbedding.ofStrictMono (pos3Fin i j k) hsm_pos
      refine ⟨emb, ?_, fun u v ↦ ?_⟩
      · change pos3Fin i j k mk = ℓ; rw [hm', hℓ]
      · have hlt : σ (pos3Fin i j k (p.symm (p u))) < σ (pos3Fin i j k (p.symm (p v))) ↔
            p u < p v := hsm_val.lt_iff_lt
        have hu : p.symm (p u) = u := Equiv.symm_apply_apply p u
        have hv : p.symm (p v) = v := Equiv.symm_apply_apply p v
        rw [hu, hv] at hlt
        exact hlt

private lemma hasPmpMatch_quad_iff {n : ℕ} {σ : Perm (Fin n)} {τ : MarkedPattern}
    (hsz : τ.size = 4) (m a b c d : Fin 4) (hm : τ.mark.val = m.val)
    (ha : (τ.pattern.perm (a.cast hsz.symm)).val = 0)
    (hb : (τ.pattern.perm (b.cast hsz.symm)).val = 1)
    (hc : (τ.pattern.perm (c.cast hsz.symm)).val = 2)
    (hd : (τ.pattern.perm (d.cast hsz.symm)).val = 3) (ℓ : Fin n) :
    HasPmpMatch σ τ ℓ ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ pos4Fin i j k l m = ℓ ∧
        σ (pos4Fin i j k l a) < σ (pos4Fin i j k l b) ∧
        σ (pos4Fin i j k l b) < σ (pos4Fin i j k l c) ∧
        σ (pos4Fin i j k l c) < σ (pos4Fin i j k l d) := by
  cases τ with | mk pat mk => cases pat with | mk sz hszp p =>
    dsimp only [MarkedPattern.size_mk] at hsz; subst hsz
    have hm' : mk = m := Fin.ext hm
    have ha' : p a = 0 := Fin.ext ha; have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc; have hd' : p d = 3 := Fin.ext hd
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    have h3 : p.symm 3 = d := (Equiv.symm_apply_eq p).mpr hd'.symm
    rw [hasPmpMatch_iff]
    constructor
    · rintro ⟨e, he, hiso⟩
      let e' : Fin 4 ↪o Fin n := e; have he' : e' m = ℓ := hm' ▸ he
      have hpos : ∀ t : Fin 4, pos4Fin (e' 0) (e' 1) (e' 2) (e' 3) t = e' t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨e' 0, e' 1, e' 2, e' 3, e'.strictMono (by decide : (0 : Fin 4) < 1),
        e'.strictMono (by decide : (1 : Fin 4) < 2),
        e'.strictMono (by decide : (2 : Fin 4) < 3), by rw [hpos, he'], ?_, ?_, ?_⟩
      · rw [hpos, hpos]; exact (hiso a b).mpr (by change p a < p b; rw [ha', hb']; decide)
      · rw [hpos, hpos]; exact (hiso b c).mpr (by change p b < p c; rw [hb', hc']; decide)
      · rw [hpos, hpos]; exact (hiso c d).mpr (by change p c < p d; rw [hc', hd']; decide)
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hℓ, hab, hbc, hcd⟩
      have hsm_pos : StrictMono (pos4Fin i j k l) := by
        rw [Fin.strictMono_iff_lt_succ]; intro t; fin_cases t <;> assumption
      have hsm_val : StrictMono (fun x : Fin 4 ↦ σ (pos4Fin i j k l (p.symm x))) := by
        rw [Fin.strictMono_iff_lt_succ]; intro t; fin_cases t
        · simpa [h0, h1] using hab
        · simpa [h1, h2] using hbc
        · simpa [h2, h3] using hcd
      let emb : Fin 4 ↪o Fin n := OrderEmbedding.ofStrictMono (pos4Fin i j k l) hsm_pos
      refine ⟨emb, ?_, fun u v ↦ ?_⟩
      · change pos4Fin i j k l mk = ℓ; rw [hm', hℓ]
      · have hlt : σ (pos4Fin i j k l (p.symm (p u))) < σ (pos4Fin i j k l (p.symm (p v))) ↔
            p u < p v := hsm_val.lt_iff_lt
        have hu : p.symm (p u) = u := Equiv.symm_apply_apply p u
        have hv : p.symm (p v) = v := Equiv.symm_apply_apply p v
        rw [hu, hv] at hlt
        exact hlt

/-- `σ` has a `\underline{1}23`-match at `ℓ` iff there exist `ℓ < j < k` with `σ ℓ < σ j < σ k`.
-/
theorem hasPmpMatch_pmp123At1_iff {n : ℕ} (σ : Perm (Fin n)) (ℓ : Fin n) :
    HasPmpMatch σ MarkedPattern.pmp123At1 ℓ ↔
      ∃ j k : Fin n, ℓ < j ∧ j < k ∧ σ ℓ < σ j ∧ σ j < σ k := by
  rw [hasPmpMatch_triple_iff MarkedPattern.size_pmp123At1 0 0 1 2 rfl rfl rfl rfl]
  exact ⟨fun ⟨_, j, k, h1, h2, rfl, h3, h4⟩ ↦ ⟨j, k, h1, h2, h3, h4⟩,
    fun ⟨j, k, h1, h2, h3, h4⟩ ↦ ⟨ℓ, j, k, h1, h2, rfl, h3, h4⟩⟩

/-- `σ` has a `\underline{1}32`-match at `ℓ` iff there exist `ℓ < j < k` with `σ ℓ < σ k < σ j`.
-/
theorem hasPmpMatch_pmp132At1_iff {n : ℕ} (σ : Perm (Fin n)) (ℓ : Fin n) :
    HasPmpMatch σ MarkedPattern.pmp132At1 ℓ ↔
      ∃ j k : Fin n, ℓ < j ∧ j < k ∧ σ ℓ < σ k ∧ σ k < σ j := by
  rw [hasPmpMatch_triple_iff MarkedPattern.size_pmp132At1 0 0 2 1 rfl rfl rfl rfl]
  exact ⟨fun ⟨_, j, k, h1, h2, rfl, h3, h4⟩ ↦ ⟨j, k, h1, h2, h3, h4⟩,
    fun ⟨j, k, h1, h2, h3, h4⟩ ↦ ⟨ℓ, j, k, h1, h2, rfl, h3, h4⟩⟩

/-- `σ` has a `1\underline{2}3`-match at `ℓ` iff there exist `i < ℓ < k` with `σ i < σ ℓ < σ k`.
-/
theorem hasPmpMatch_pmp123At2_iff {n : ℕ} (σ : Perm (Fin n)) (ℓ : Fin n) :
    HasPmpMatch σ MarkedPattern.pmp123At2 ℓ ↔
      ∃ i k : Fin n, i < ℓ ∧ ℓ < k ∧ σ i < σ ℓ ∧ σ ℓ < σ k := by
  rw [hasPmpMatch_triple_iff MarkedPattern.size_pmp123At2 1 0 1 2 rfl rfl rfl rfl]
  exact ⟨fun ⟨i, _, k, h1, h2, rfl, h3, h4⟩ ↦ ⟨i, k, h1, h2, h3, h4⟩,
    fun ⟨i, k, h1, h2, h3, h4⟩ ↦ ⟨i, ℓ, k, h1, h2, rfl, h3, h4⟩⟩

/-- `σ` has a `1\underline{3}2`-match at `ℓ` iff there exist `i < ℓ < k` with `σ i < σ k < σ ℓ`.
-/
theorem hasPmpMatch_pmp132At2_iff {n : ℕ} (σ : Perm (Fin n)) (ℓ : Fin n) :
    HasPmpMatch σ MarkedPattern.pmp132At2 ℓ ↔
      ∃ i k : Fin n, i < ℓ ∧ ℓ < k ∧ σ i < σ k ∧ σ k < σ ℓ := by
  rw [hasPmpMatch_triple_iff MarkedPattern.size_pmp132At2 1 0 2 1 rfl rfl rfl rfl]
  exact ⟨fun ⟨i, _, k, h1, h2, rfl, h3, h4⟩ ↦ ⟨i, k, h1, h2, h3, h4⟩,
    fun ⟨i, k, h1, h2, h3, h4⟩ ↦ ⟨i, ℓ, k, h1, h2, rfl, h3, h4⟩⟩

/-- `σ` has a `13\underline{2}`-match at `ℓ` iff there exist `i < j < ℓ` with `σ i < σ ℓ < σ j`.
-/
theorem hasPmpMatch_pmp132At3_iff {n : ℕ} (σ : Perm (Fin n)) (ℓ : Fin n) :
    HasPmpMatch σ MarkedPattern.pmp132At3 ℓ ↔
      ∃ i j : Fin n, i < j ∧ j < ℓ ∧ σ i < σ ℓ ∧ σ ℓ < σ j := by
  rw [hasPmpMatch_triple_iff MarkedPattern.size_pmp132At3 2 0 2 1 rfl rfl rfl rfl]
  exact ⟨fun ⟨i, j, _, h1, h2, rfl, h3, h4⟩ ↦ ⟨i, j, h1, h2, h3, h4⟩,
    fun ⟨i, j, h1, h2, h3, h4⟩ ↦ ⟨i, j, ℓ, h1, h2, rfl, h3, h4⟩⟩

/-- `σ` has a `1\underline{2}34`-match at `ℓ` iff there exist `i < ℓ < k < l` with
`σ i < σ ℓ < σ k < σ l`. -/
theorem hasPmpMatch_pmp1234At2_iff {n : ℕ} (σ : Perm (Fin n)) (ℓ : Fin n) :
    HasPmpMatch σ MarkedPattern.pmp1234At2 ℓ ↔
      ∃ i k l : Fin n, i < ℓ ∧ ℓ < k ∧ k < l ∧ σ i < σ ℓ ∧ σ ℓ < σ k ∧ σ k < σ l := by
  rw [hasPmpMatch_quad_iff MarkedPattern.size_pmp1234At2 1 0 1 2 3 rfl rfl rfl rfl rfl]
  exact ⟨fun ⟨i, _, k, l, h1, h2, h3, rfl, h4, h5, h6⟩ ↦ ⟨i, k, l, h1, h2, h3, h4, h5, h6⟩,
    fun ⟨i, k, l, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨i, ℓ, k, l, h1, h2, h3, rfl, h4, h5, h6⟩⟩

/-- `σ` has a `1\underline{2}43`-match at `ℓ` iff there exist `i < ℓ < k < l` with
`σ i < σ ℓ < σ l < σ k`. -/
theorem hasPmpMatch_pmp1243At2_iff {n : ℕ} (σ : Perm (Fin n)) (ℓ : Fin n) :
    HasPmpMatch σ MarkedPattern.pmp1243At2 ℓ ↔
      ∃ i k l : Fin n, i < ℓ ∧ ℓ < k ∧ k < l ∧ σ i < σ ℓ ∧ σ ℓ < σ l ∧ σ l < σ k := by
  rw [hasPmpMatch_quad_iff MarkedPattern.size_pmp1243At2 1 0 1 3 2 rfl rfl rfl rfl rfl]
  exact ⟨fun ⟨i, _, k, l, h1, h2, h3, rfl, h4, h5, h6⟩ ↦ ⟨i, k, l, h1, h2, h3, h4, h5, h6⟩,
    fun ⟨i, k, l, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨i, ℓ, k, l, h1, h2, h3, rfl, h4, h5, h6⟩⟩

/-- `σ` has a `1\underline{4}32`-match at `ℓ` iff there exist `i < ℓ < k < l` with
`σ i < σ l < σ k < σ ℓ`. -/
theorem hasPmpMatch_pmp1432At2_iff {n : ℕ} (σ : Perm (Fin n)) (ℓ : Fin n) :
    HasPmpMatch σ MarkedPattern.pmp1432At2 ℓ ↔
      ∃ i k l : Fin n, i < ℓ ∧ ℓ < k ∧ k < l ∧ σ i < σ l ∧ σ l < σ k ∧ σ k < σ ℓ := by
  rw [hasPmpMatch_quad_iff MarkedPattern.size_pmp1432At2 1 0 3 2 1 rfl rfl rfl rfl rfl]
  exact ⟨fun ⟨i, _, k, l, h1, h2, h3, rfl, h4, h5, h6⟩ ↦ ⟨i, k, l, h1, h2, h3, h4, h5, h6⟩,
    fun ⟨i, k, l, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨i, ℓ, k, l, h1, h2, h3, rfl, h4, h5, h6⟩⟩

end PmpIndexCharacterizations


namespace MarkedPattern

section GenPolyAndWilf

open Polynomial

/-- The generating polynomial `P_{n, τ}(x) = ∑_{σ ∈ S_n} x^{pmp_τ(σ)}`. -/
noncomputable def pmpGenPoly (n : ℕ) (τ : MarkedPattern) : Polynomial ℕ :=
  ∑ σ : Equiv.Perm (Fin n), Polynomial.X ^ pmpCount σ τ

theorem pmpGenPoly_def (n : ℕ) (τ : MarkedPattern) :
    τ.pmpGenPoly n = ∑ σ : Equiv.Perm (Fin n), Polynomial.X ^ pmpCount σ τ := rfl

/-- The coefficient of `x^m` in `P_{n, τ}(x)` counts `σ ∈ S_n` with `pmp_τ(σ) = m`. -/
theorem coeff_pmpGenPoly (n : ℕ) (τ : MarkedPattern) (m : ℕ) :
    (τ.pmpGenPoly n).coeff m =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ pmpCount σ τ = m)).card := by
  rw [pmpGenPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  simpa only [eq_comm (a := m), Nat.cast_id] using
    (Finset.sum_boole (R := ℕ) (fun σ : Equiv.Perm (Fin n) ↦ pmpCount σ τ = m) Finset.univ)

/-- The constant term of `P_{n, τ}(x)` counts `π(τ)`-avoiding permutations in `S_n`. -/
theorem coeff_zero_pmpGenPoly (n : ℕ) (τ : MarkedPattern) :
    (τ.pmpGenPoly n).coeff 0 =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.AvoidsPattern τ.pattern)).card := by
  rw [coeff_pmpGenPoly]; congr 1; ext σ
  simp [pmpCount_eq_zero_iff_avoidsPattern]

/-- Evaluating `P_{n, τ}(x)` at `x = 1` gives `n!`. -/
theorem eval_one_pmpGenPoly (n : ℕ) (τ : MarkedPattern) :
    (τ.pmpGenPoly n).eval 1 = n.factorial := by
  rw [pmpGenPoly_def, Polynomial.eval_finsetSum]; simp [Fintype.card_perm]

/-- The generating polynomial `P_{n, τ}(x)` is never zero. -/
theorem pmpGenPoly_ne_zero (n : ℕ) (τ : MarkedPattern) : τ.pmpGenPoly n ≠ 0 := fun h ↦ by
  have h1 := congrArg (Polynomial.eval 1) h
  rw [eval_one_pmpGenPoly, Polynomial.eval_zero] at h1
  exact Nat.factorial_ne_zero n h1

/-- Two positional marked patterns `τ₁, τ₂` are `pmp`-Wilf equivalent when `P_{n, τ₁} = P_{n, τ₂}`
for all `n : ℕ`. -/
def IsPmpWilfEquivalent (τ₁ τ₂ : MarkedPattern) : Prop :=
  ∀ n : ℕ, τ₁.pmpGenPoly n = τ₂.pmpGenPoly n

theorem isPmpWilfEquivalent_def (τ₁ τ₂ : MarkedPattern) :
    IsPmpWilfEquivalent τ₁ τ₂ ↔ ∀ n : ℕ, τ₁.pmpGenPoly n = τ₂.pmpGenPoly n := Iff.rfl
@[refl] theorem IsPmpWilfEquivalent.refl (τ : MarkedPattern) : IsPmpWilfEquivalent τ τ :=
  fun _ ↦ rfl
@[symm] theorem IsPmpWilfEquivalent.symm {τ₁ τ₂ : MarkedPattern}
    (h : IsPmpWilfEquivalent τ₁ τ₂) : IsPmpWilfEquivalent τ₂ τ₁ := fun n ↦ (h n).symm
@[trans] theorem IsPmpWilfEquivalent.trans {τ₁ τ₂ τ₃ : MarkedPattern}
    (h1 : IsPmpWilfEquivalent τ₁ τ₂) (h2 : IsPmpWilfEquivalent τ₂ τ₃) :
    IsPmpWilfEquivalent τ₁ τ₃ := fun n ↦ (h1 n).trans (h2 n)

/-- Fiber-count characterization of `pmp`-Wilf equivalence. -/
theorem isPmpWilfEquivalent_iff_card_filter (τ₁ τ₂ : MarkedPattern) :
    IsPmpWilfEquivalent τ₁ τ₂ ↔
      ∀ n m : ℕ,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ pmpCount σ τ₁ = m)).card =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ pmpCount σ τ₂ = m)).card :=
  ⟨fun h n m ↦ by rw [← coeff_pmpGenPoly, ← coeff_pmpGenPoly, h n],
   fun h n ↦ by ext m; rw [coeff_pmpGenPoly, coeff_pmpGenPoly, h n m]⟩

/-- A family of `pmpCount`-preserving bijections on `Equiv.Perm (Fin n)` witnesses `pmp`-Wilf
equivalence. -/
theorem isPmpWilfEquivalent_of_equiv {τ₁ τ₂ : MarkedPattern}
    (e : ∀ n : ℕ, Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n))
    (he : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), pmpCount (e n σ) τ₂ = pmpCount σ τ₁) :
    IsPmpWilfEquivalent τ₁ τ₂ := fun n ↦ by
  simp only [pmpGenPoly_def]; exact Fintype.sum_equiv (e n) _ _ fun σ ↦ by rw [he n σ]

/-- Every `pmp`-Wilf equivalence implies classical Wilf-equivalence of the underlying unmarked
patterns. -/
theorem IsPmpWilfEquivalent.isWilfEquivalent {τ₁ τ₂ : MarkedPattern}
    (h : IsPmpWilfEquivalent τ₁ τ₂) : τ₁.pattern.IsWilfEquivalent τ₂.pattern := fun n ↦ by
  rw [← coeff_zero_pmpGenPoly, ← coeff_zero_pmpGenPoly, h n]

end GenPolyAndWilf

end MarkedPattern


/-- Concrete benchmark: for `σ = 26481573 ∈ S_8` and `τ = 1\underline{4}32`, the match
positions are `{1, 3}` (0-indexed) and `pmp_τ(σ) = 2`. -/
theorem pmpCount_1432_benchmark :
    let σ : Perm (Fin 8) :=
      (PatternPerm.ofList [2, 6, 4, 8, 1, 5, 7, 3] (by decide) (by decide) (by decide)).perm
    pmpMatchSet σ MarkedPattern.pmp1432At2 = {1, 3} ∧
      pmpCount σ MarkedPattern.pmp1432At2 = 2 := by
  intro σ
  have hmatch : ∀ ℓ : Fin 8, HasPmpMatch σ MarkedPattern.pmp1432At2 ℓ ↔ ℓ = 1 ∨ ℓ = 3 := fun ℓ ↦ by
    rw [hasPmpMatch_pmp1432At2_iff]; fin_cases ℓ <;> decide
  have hset : pmpMatchSet σ MarkedPattern.pmp1432At2 = {1, 3} := by
    ext ℓ; simp only [mem_pmpMatchSet_iff, hmatch, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨hset, ?_⟩; rw [pmpCount_def, hset]; decide


/-! ### 6. Quadrant Marked Mesh Patterns and Multi-Pattern Extensions -/


section MarkedMeshPatterns

/-- Position `i : Fin n` of `σ : Perm (Fin n)` matches the simple quadrant marked mesh pattern
`MMP(a, b, c, d)`. -/
def MatchesMMP {n : ℕ} (σ : Perm (Fin n)) (a b c d : ℕ) (i : Fin n) : Prop :=
  a ≤ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ σ i < σ j)).card ∧
    b ≤ (Finset.univ.filter (fun j : Fin n ↦ j < i ∧ σ i < σ j)).card ∧
    c ≤ (Finset.univ.filter (fun j : Fin n ↦ j < i ∧ σ j < σ i)).card ∧
    d ≤ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ σ j < σ i)).card

theorem matchesMMP_def {n : ℕ} (σ : Perm (Fin n)) (a b c d : ℕ) (i : Fin n) :
    MatchesMMP σ a b c d i ↔
      a ≤ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ σ i < σ j)).card ∧
      b ≤ (Finset.univ.filter (fun j : Fin n ↦ j < i ∧ σ i < σ j)).card ∧
      c ≤ (Finset.univ.filter (fun j : Fin n ↦ j < i ∧ σ j < σ i)).card ∧
      d ≤ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ σ j < σ i)).card := Iff.rfl

@[simp, grind =] theorem matchesMMP_iff {n : ℕ} (σ : Perm (Fin n)) (a b c d : ℕ) (i : Fin n) :
    MatchesMMP σ a b c d i ↔
      a ≤ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ σ i < σ j)).card ∧
      b ≤ (Finset.univ.filter (fun j : Fin n ↦ j < i ∧ σ i < σ j)).card ∧
      c ≤ (Finset.univ.filter (fun j : Fin n ↦ j < i ∧ σ j < σ i)).card ∧
      d ≤ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ σ j < σ i)).card := Iff.rfl

/-- Computable decidability of `MatchesMMP`. -/
instance instDecidableMatchesMMP {n : ℕ} (σ : Perm (Fin n)) (a b c d : ℕ) (i : Fin n) :
    Decidable (MatchesMMP σ a b c d i) :=
  decidable_of_iff
    (a ≤ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ σ i < σ j)).card ∧
      b ≤ (Finset.univ.filter (fun j : Fin n ↦ j < i ∧ σ i < σ j)).card ∧
      c ≤ (Finset.univ.filter (fun j : Fin n ↦ j < i ∧ σ j < σ i)).card ∧
      d ≤ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ σ j < σ i)).card)
    (matchesMMP_iff σ a b c d i).symm

/-- The quadrant marked mesh pattern statistic `mmp^{(a, b, c, d)}(σ)`. -/
def mmpCount {n : ℕ} (σ : Perm (Fin n)) (a b c d : ℕ) : ℕ :=
  (Finset.univ.filter (MatchesMMP σ a b c d)).card

theorem mmpCount_def {n : ℕ} (σ : Perm (Fin n)) (a b c d : ℕ) :
    mmpCount σ a b c d = (Finset.univ.filter (MatchesMMP σ a b c d)).card := rfl

/-- Matching `MMP(1, 0, 1, 0)` at position `i` coincides with having a `1\underline{2}3`-match at
position `i`. -/
theorem matchesMMP_1010_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    MatchesMMP σ 1 0 1 0 i ↔ HasPmpMatch σ MarkedPattern.pmp123At2 i := by
  rw [matchesMMP_iff, hasPmpMatch_pmp123At2_iff]
  simp only [Nat.zero_le, true_and, and_true, Finset.one_le_card, Finset.Nonempty,
    Finset.mem_filter, Finset.mem_univ]
  exact ⟨fun ⟨⟨k, hki, hik⟩, ⟨j, hji, hji'⟩⟩ ↦ ⟨j, k, hji, hki, hji', hik⟩,
    fun ⟨j, k, hji, hki, hji', hik⟩ ↦ ⟨⟨k, hki, hik⟩, ⟨j, hji, hji'⟩⟩⟩

/-- Equality of quadrant marked mesh pattern count `mmp^{(1, 0, 1, 0)}(σ)` and
`pmp_{1\underline{2}3}(σ)`. -/
theorem mmpCount_1010_eq {n : ℕ} (σ : Perm (Fin n)) :
    mmpCount σ 1 0 1 0 = pmpCount σ MarkedPattern.pmp123At2 := by
  rw [mmpCount_def, pmpCount_def, pmpMatchSet_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact matchesMMP_1010_iff σ i

/-- Concrete benchmark: for `σ = 647913258 ∈ S_9`, position `2` (value `7`) matches
`MMP(2, 0, 2, 0)`, position `5` (value `3`) does not, and `mmp^{(2, 0, 2, 0)}(σ) = 1`. -/
theorem mmpCount_2020_example :
    let σ : Perm (Fin 9) :=
      (PatternPerm.ofList [6, 4, 7, 9, 1, 3, 2, 5, 8] (by decide) (by decide) (by decide)).perm
    MatchesMMP σ 2 0 2 0 ⟨2, by decide⟩ ∧
      ¬ MatchesMMP σ 2 0 2 0 ⟨5, by decide⟩ ∧
      mmpCount σ 2 0 2 0 = 1 := by
  intro σ
  have h1 : MatchesMMP σ 2 0 2 0 ⟨2, by decide⟩ := by
    rw [matchesMMP_iff]; decide
  have h2 : ¬ MatchesMMP σ 2 0 2 0 ⟨5, by decide⟩ := by
    rw [matchesMMP_iff]; decide
  have h3 : mmpCount σ 2 0 2 0 = 1 := by
    have hmem : ∀ i : Fin 9, MatchesMMP σ 2 0 2 0 i ↔ i = ⟨2, by decide⟩ := fun i ↦ by
      rw [matchesMMP_iff]; fin_cases i <;> decide
    have hset : Finset.univ.filter (MatchesMMP σ 2 0 2 0) = {⟨2, by decide⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_singleton]
    rw [mmpCount_def, hset, Finset.card_singleton]
  exact ⟨h1, h2, h3⟩

end MarkedMeshPatterns

section MultiPmpMatching

/-- `σ : Perm (Fin n)` has a `Γ`-match at `ℓ : Fin n` when `σ` has a `τ`-match at `ℓ` for some
`τ ∈ Γ`. -/
def HasMultiPmpMatch {n : ℕ} (σ : Perm (Fin n)) (Γ : Finset MarkedPattern) (ℓ : Fin n) : Prop :=
  ∃ τ ∈ Γ, HasPmpMatch σ τ ℓ

theorem hasMultiPmpMatch_def {n : ℕ} (σ : Perm (Fin n)) (Γ : Finset MarkedPattern) (ℓ : Fin n) :
    HasMultiPmpMatch σ Γ ℓ ↔ ∃ τ ∈ Γ, HasPmpMatch σ τ ℓ := Iff.rfl
@[grind =] theorem hasMultiPmpMatch_iff {n : ℕ} (σ : Perm (Fin n))
    (Γ : Finset MarkedPattern) (ℓ : Fin n) :
    HasMultiPmpMatch σ Γ ℓ ↔ ∃ τ ∈ Γ, HasPmpMatch σ τ ℓ := Iff.rfl

/-- Computable decidability of `HasMultiPmpMatch`. -/
instance instDecidableHasMultiPmpMatch {n : ℕ} (σ : Perm (Fin n))
    (Γ : Finset MarkedPattern) (ℓ : Fin n) : Decidable (HasMultiPmpMatch σ Γ ℓ) :=
  inferInstanceAs (Decidable (∃ τ ∈ Γ, HasPmpMatch σ τ ℓ))

@[simp, grind =] theorem hasMultiPmpMatch_singleton {n : ℕ} (σ : Perm (Fin n))
    (τ : MarkedPattern) (ℓ : Fin n) :
    HasMultiPmpMatch σ {τ} ℓ ↔ HasPmpMatch σ τ ℓ := by simp [hasMultiPmpMatch_def]

/-- The finset of positions `ℓ : Fin n` at which `σ` has a `Γ`-match. -/
def multiPmpMatchSet {n : ℕ} (σ : Perm (Fin n)) (Γ : Finset MarkedPattern) : Finset (Fin n) :=
  Finset.univ.filter (HasMultiPmpMatch σ Γ)
theorem multiPmpMatchSet_def {n : ℕ} (σ : Perm (Fin n)) (Γ : Finset MarkedPattern) :
    multiPmpMatchSet σ Γ = Finset.univ.filter (HasMultiPmpMatch σ Γ) := rfl
@[simp, grind =] theorem mem_multiPmpMatchSet_iff {n : ℕ} (σ : Perm (Fin n))
    (Γ : Finset MarkedPattern) (ℓ : Fin n) :
    ℓ ∈ multiPmpMatchSet σ Γ ↔ HasMultiPmpMatch σ Γ ℓ := by simp [multiPmpMatchSet_def]
@[simp, grind =] theorem multiPmpMatchSet_singleton {n : ℕ} (σ : Perm (Fin n))
    (τ : MarkedPattern) : multiPmpMatchSet σ {τ} = pmpMatchSet σ τ := by ext ℓ; simp

/-- The multi-pattern statistic `pmp_Γ(σ)`, counting positions `ℓ` with a `Γ`-match. -/
def multiPmpCount {n : ℕ} (σ : Perm (Fin n)) (Γ : Finset MarkedPattern) : ℕ :=
  (multiPmpMatchSet σ Γ).card
theorem multiPmpCount_def {n : ℕ} (σ : Perm (Fin n)) (Γ : Finset MarkedPattern) :
    multiPmpCount σ Γ = (multiPmpMatchSet σ Γ).card := rfl
@[simp, grind =] theorem multiPmpCount_singleton {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) :
    multiPmpCount σ {τ} = pmpCount σ τ := by
  rw [multiPmpCount_def, pmpCount_def, multiPmpMatchSet_singleton]

/-- `pmp_Γ(σ) = 0` iff `σ` avoids `π(τ)` for every `τ ∈ Γ`. -/
theorem multiPmpCount_eq_zero_iff {n : ℕ} (σ : Perm (Fin n)) (Γ : Finset MarkedPattern) :
    multiPmpCount σ Γ = 0 ↔ ∀ τ ∈ Γ, σ.AvoidsPattern τ.pattern := by
  rw [multiPmpCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_multiPmpMatchSet_iff, hasMultiPmpMatch_iff, not_exists, not_and,
    Equiv.Perm.avoidsPattern_iff, containsPattern_iff_exists_hasPmpMatch]
  exact ⟨fun h τ hτ ℓ hℓ ↦ h ℓ τ hτ hℓ, fun h ℓ τ hτ hℓ ↦ h τ hτ ℓ hℓ⟩

end MultiPmpMatching


namespace MarkedPattern

section MultiGenPolyAndWilf

/-- The multi-pattern generating polynomial `P_{n, Γ}(x) = ∑_{σ ∈ S_n} x^{pmp_Γ(σ)}`. -/
noncomputable def multiPmpGenPoly (n : ℕ) (Γ : Finset MarkedPattern) : Polynomial ℕ :=
  ∑ σ : Equiv.Perm (Fin n), Polynomial.X ^ multiPmpCount σ Γ

theorem multiPmpGenPoly_def (n : ℕ) (Γ : Finset MarkedPattern) :
    multiPmpGenPoly n Γ = ∑ σ : Equiv.Perm (Fin n), Polynomial.X ^ multiPmpCount σ Γ := rfl
@[simp, grind =] theorem multiPmpGenPoly_singleton (n : ℕ) (τ : MarkedPattern) :
    multiPmpGenPoly n {τ} = τ.pmpGenPoly n := by simp [multiPmpGenPoly_def, pmpGenPoly_def]

/-- The coefficient of `x^m` in `P_{n, Γ}(x)` counts `σ ∈ S_n` with `pmp_Γ(σ) = m`. -/
theorem coeff_multiPmpGenPoly (n : ℕ) (Γ : Finset MarkedPattern) (m : ℕ) :
    (multiPmpGenPoly n Γ).coeff m =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ multiPmpCount σ Γ = m)).card := by
  rw [multiPmpGenPoly_def, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_X_pow]
  simpa only [eq_comm (a := m), Nat.cast_id] using
    (Finset.sum_boole (R := ℕ) (fun σ : Equiv.Perm (Fin n) ↦ multiPmpCount σ Γ = m) Finset.univ)

/-- The constant term of `P_{n, Γ}(x)` counts `σ ∈ S_n` avoiding `π(τ)` for all `τ ∈ Γ`. -/
theorem coeff_zero_multiPmpGenPoly (n : ℕ) (Γ : Finset MarkedPattern) :
    (multiPmpGenPoly n Γ).coeff 0 =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ∀ τ ∈ Γ, σ.AvoidsPattern τ.pattern)).card := by
  rw [coeff_multiPmpGenPoly]; congr 1; ext σ; simp [multiPmpCount_eq_zero_iff]

/-- Two collections `Γ₁, Γ₂` of positional marked patterns are `pmp`-Wilf equivalent when
`P_{n, Γ₁} = P_{n, Γ₂}` for all `n : ℕ`. -/
def IsMultiPmpWilfEquivalent (Γ₁ Γ₂ : Finset MarkedPattern) : Prop :=
  ∀ n : ℕ, multiPmpGenPoly n Γ₁ = multiPmpGenPoly n Γ₂

theorem isMultiPmpWilfEquivalent_def (Γ₁ Γ₂ : Finset MarkedPattern) :
    IsMultiPmpWilfEquivalent Γ₁ Γ₂ ↔ ∀ n : ℕ, multiPmpGenPoly n Γ₁ = multiPmpGenPoly n Γ₂ :=
  Iff.rfl
@[simp, grind =] theorem isMultiPmpWilfEquivalent_singleton_iff (τ₁ τ₂ : MarkedPattern) :
    IsMultiPmpWilfEquivalent {τ₁} {τ₂} ↔ IsPmpWilfEquivalent τ₁ τ₂ := by
  simp [isMultiPmpWilfEquivalent_def, isPmpWilfEquivalent_def]

end MultiGenPolyAndWilf

end MarkedPattern

end Papers.arxiv_2102_03867
