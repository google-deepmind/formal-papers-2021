module
/- Source paper attribution (adapted work):
   Adapted from Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein,
   and Joshua Zelinsky, "Total Difference Chromatic Numbers of Regular Infinite Graphs" ("Total
   Difference Labeling of Regular Infinite Graphs"), arXiv:2107.11706v3,
   https://arxiv.org/abs/2107.11706 (DOI: 10.2140/involve.2023.16.765).
   Copyright © 2021 the authors. Licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see
   Section 5 Disclaimer of Warranties). This Lean 4 file is an AI-generated formalization adapted
   from the source paper with modifications; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.Additive.ThreeAP.StanleySequence
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat

/-!
# Well-Spaced Rows, Non-Averaging Sets, and the Greedy Odlyzko–Stanley Construction

This module develops the foundational arithmetic and greedy-row theory of Section 2 ("Well-spaced
rows and star-elimination") of Benson-Tilsen, Brock, Faunce, Kumar, Stein, and Zelinsky, *Total
Difference Chromatic Numbers of Regular Infinite Graphs* (`arXiv:2107.11706v3`), under standard
Lean axioms:

1. **Well-spaced rows and non-averaging sets**: `IsWellSpacedRow` on `Set ℕ`, `IsWellSpacedFinset`
   on `Finset ℕ` (with decidability), `IsNonAveragingSet` on `Set ℕ`, the exact correspondence
   inserting/removing `0`, and the 4-element comparison witness `{1, 3, 4, 9}` versus
   `{1, 3, 7, 8}`.
2. **Szekeres / Odlyzko–Stanley sequence and greedy well-spaced rows**: `odlyzkoStanley`
   (defined as canonical `StanleySequence.binaryToTernary`, OEIS A005836), 3-AP-freeness of its
   range, the converse ternary digitwise obstruction for elements outside its range, the
   step-by-step `Nat.find` greedy construction `greedyWellSpacedFinset`, and the exact identity
   `greedyWellSpacedFinset n = (Finset.Icc 1 n).image odlyzkoStanley`.
3. **Greedy well-spaced row maximum `OS(n)`**: `greedyWellSpacedMax`, its identity with
   `odlyzkoStanley`, and the logarithmic power bound
   `greedyWellSpacedMax n ≤ 3 ^ Nat.clog 2 n`.

## Main declarations

* `Papers.arxiv_2107_11706.IsWellSpacedRow`,
  `Papers.arxiv_2107_11706.IsNonAveragingSet`,
  `Papers.arxiv_2107_11706.IsWellSpacedFinset`: well-spaced rows of positive integers and
  `0`-containing non-averaging sets, linked by
  `isWellSpacedRow_iff_isNonAveragingSet_insert_zero` and
  `IsNonAveragingSet.sdiff_zero_isWellSpacedRow`.
* `Papers.arxiv_2107_11706.odlyzkoStanley` (`StanleySequence.binaryToTernary`),
  `Papers.arxiv_2107_11706.threeAPFree_range_odlyzkoStanley`,
  `Papers.arxiv_2107_11706.exists_lt_odlyzkoStanley_add_eq_two_mul`,
  `Papers.arxiv_2107_11706.greedyWellSpacedFinset`,
  `Papers.arxiv_2107_11706.greedyWellSpacedFinset_eq_image`: base-2-to-base-3 characterization
  of the greedy well-spaced row algorithm.
* `Papers.arxiv_2107_11706.greedyWellSpacedMax`,
  `Papers.arxiv_2107_11706.greedyWellSpacedMax_eq_odlyzkoStanley`,
  `Papers.arxiv_2107_11706.greedyWellSpacedMax_le_three_pow_clog`: maximum element `OS(n)` of
  the `n`-element greedy well-spaced row and its `3 ^ ⌈log₂ n⌉` upper bound.

## Source correspondence

* Section 2, lines 170–184 & 216–219: `IsWellSpacedRow`, `IsWellSpacedFinset`,
  `IsNonAveragingSet`, `isWellSpacedRow_iff_isNonAveragingSet_insert_zero`,
  `IsNonAveragingSet.sdiff_zero_isWellSpacedRow`,
  `isWellSpacedFinset_four_greedy_and_minimal_witness`.
* Section 2, lines 172–214 & `\label{General greedy bound for a graph}` (arithmetic core):
  `odlyzkoStanley`, `greedyWellSpacedFinset`, `greedyWellSpacedFinset_eq_image`,
  `greedyWellSpacedFinset_four`, `odlyzkoStanley_thirteen`, `greedyWellSpacedMax`,
  `greedyWellSpacedMax_le_three_pow_clog`.

## Formalization notes

* **Binary-to-ternary indexing in Section 2 (lines 209–213) and Algorithm 1 base case (lines
  192–195)**: Line 209 states that for `1 ≤ k ≤ n` one converts `k - 1` to binary and reads the
  result in base `3`, whereas the worked example immediately following (lines 211–212) converts
  `13` itself (`1101₂ ↦ 1101₃ = 37`) for the 13th element (`OS(13) = 37` in the table on line
  248, and `{1, 3, 4, 9}` for `1 ≤ k ≤ 4` on line 183). Converting `k - 1` yields the
  `0`-containing non-averaging set `{0, 1, 3, 4, ...}` (`odlyzkoStanley (1 - 1) = 0`), whereas
  the `k`-th positive element of the greedy well-spaced row is `odlyzkoStanley k`
  (`greedyWellSpacedFinset_eq_image`). Likewise, Algorithm 1 returns an empty array at `n = 1`
  rather than `n = 0`; `greedyWellSpacedFinset` starts from `∅` at `n = 0` so cardinality equals
  `n` for every `n : ℕ`.
-/

public section

namespace Papers.arxiv_2107_11706

open PaperLib

/-! ### 1. Well-spaced rows and non-averaging sets -/

/-- A subset `R ⊆ ℕ` is a **well-spaced row** if every element is positive (`1 ≤ x`), no element
is twice another element (`x ≠ 2 * y`), and no three elements form a nontrivial arithmetic
progression (`ThreeAPFree R`). -/
def IsWellSpacedRow (R : Set ℕ) : Prop :=
  (∀ x ∈ R, 1 ≤ x) ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ 2 * y) ∧ ThreeAPFree R

theorem isWellSpacedRow_def (R : Set ℕ) :
    IsWellSpacedRow R = ((∀ x ∈ R, 1 ≤ x) ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ 2 * y) ∧ ThreeAPFree R) := by
  rw [IsWellSpacedRow]

@[grind =]
theorem isWellSpacedRow_iff {R : Set ℕ} :
    IsWellSpacedRow R ↔ (∀ x ∈ R, 1 ≤ x) ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ 2 * y) ∧ ThreeAPFree R :=
  Iff.rfl

/-- Every element of a well-spaced row is at least `1`. -/
theorem IsWellSpacedRow.one_le {R : Set ℕ} (hR : IsWellSpacedRow R) {x : ℕ} (hx : x ∈ R) :
    1 ≤ x := hR.1 x hx

/-- Zero never belongs to a well-spaced row. -/
theorem IsWellSpacedRow.zero_notMem {R : Set ℕ} (hR : IsWellSpacedRow R) : 0 ∉ R :=
  fun h0 ↦ Nat.not_succ_le_zero 0 (hR.one_le h0)

/-- No element of a well-spaced row is twice another element. -/
theorem IsWellSpacedRow.ne_two_mul {R : Set ℕ} (hR : IsWellSpacedRow R) {x : ℕ} (hx : x ∈ R)
    {y : ℕ} (hy : y ∈ R) : x ≠ 2 * y := hR.2.1 x hx y hy

/-- Every well-spaced row is 3-AP-free. -/
theorem IsWellSpacedRow.threeAPFree {R : Set ℕ} (hR : IsWellSpacedRow R) : ThreeAPFree R := hR.2.2

/-- Subsets of well-spaced rows are well-spaced rows. -/
theorem IsWellSpacedRow.mono {R S : Set ℕ} (hS : IsWellSpacedRow S) (hRS : R ⊆ S) :
    IsWellSpacedRow R :=
  ⟨fun _ hx ↦ hS.one_le (hRS hx), fun _ hx _ hy ↦ hS.ne_two_mul (hRS hx) (hRS hy),
    hS.threeAPFree.mono hRS⟩

@[simp, grind .]
theorem isWellSpacedRow_empty : IsWellSpacedRow (∅ : Set ℕ) :=
  ⟨fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, threeAPFree_empty⟩

@[simp, grind =]
theorem isWellSpacedRow_singleton {a : ℕ} : IsWellSpacedRow ({a} : Set ℕ) ↔ 1 ≤ a := by
  refine ⟨fun h ↦ h.one_le rfl, fun ha ↦ ⟨?_, ?_, threeAPFree_singleton a⟩⟩
  · rintro _ rfl; exact ha
  · rintro _ rfl _ rfl; omega

/-- A well-spaced row cannot simultaneously contain both `1` and `2`. -/
theorem IsWellSpacedRow.not_mem_one_and_two {R : Set ℕ} (hR : IsWellSpacedRow R) :
    ¬ (1 ∈ R ∧ 2 ∈ R) := fun ⟨h1, h2⟩ ↦ hR.ne_two_mul h2 h1 rfl

/-- A subset `S ⊆ ℕ` is a **non-averaging set** if `0 ∈ S` and no element of `S` is the average
of two distinct elements of `S` (`ThreeAPFree S`). -/
def IsNonAveragingSet (S : Set ℕ) : Prop := 0 ∈ S ∧ ThreeAPFree S

theorem isNonAveragingSet_def (S : Set ℕ) : IsNonAveragingSet S = (0 ∈ S ∧ ThreeAPFree S) := by
  rw [IsNonAveragingSet]

@[grind =]
theorem isNonAveragingSet_iff {S : Set ℕ} : IsNonAveragingSet S ↔ 0 ∈ S ∧ ThreeAPFree S := Iff.rfl

@[simp, grind .]
theorem isNonAveragingSet_singleton_zero : IsNonAveragingSet ({0} : Set ℕ) :=
  ⟨rfl, threeAPFree_singleton 0⟩

/-- For any set `R ⊆ ℕ` not containing `0`, `R` is a well-spaced row if and only if `insert 0 R`
is a non-averaging set. -/
theorem isWellSpacedRow_iff_isNonAveragingSet_insert_zero {R : Set ℕ} (h0 : 0 ∉ R) :
    IsWellSpacedRow R ↔ IsNonAveragingSet (insert 0 R) := by
  rw [isWellSpacedRow_iff, isNonAveragingSet_iff, threeAPFree_insert]
  refine ⟨fun ⟨hpos, h2, h3⟩ ↦ ⟨Set.mem_insert 0 R, h3, ?_, ?_⟩,
    fun ⟨_, h3, ha, _⟩ ↦ ⟨?_, ?_, h3⟩⟩
  · intro b hb c hc hbc; exact (h2 c hc b hb (by omega)).elim
  · intro b hb _ _ hbc; have hb1 := hpos b hb; omega
  · intro x hx; have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx); omega
  · intro x hx y hy hxy; exact h0 (ha hy hx (by omega) ▸ hy)

/-- Removing `0` from any non-averaging set yields a well-spaced row. -/
theorem IsNonAveragingSet.sdiff_zero_isWellSpacedRow {S : Set ℕ} (hS : IsNonAveragingSet S) :
    IsWellSpacedRow (S \ {0}) := by
  rw [isWellSpacedRow_iff_isNonAveragingSet_insert_zero (by simp), Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem hS.1]
  exact hS

/-- A finite set `R : Finset ℕ` is a **well-spaced row** (`IsWellSpacedFinset R`) if its coercion
`(R : Set ℕ)` is a well-spaced row. -/
def IsWellSpacedFinset (R : Finset ℕ) : Prop := IsWellSpacedRow (R : Set ℕ)

theorem isWellSpacedFinset_def (R : Finset ℕ) :
    IsWellSpacedFinset R = IsWellSpacedRow (R : Set ℕ) := by
  rw [IsWellSpacedFinset]

@[simp, norm_cast, grind =]
theorem coe_isWellSpacedRow_iff {R : Finset ℕ} :
    IsWellSpacedRow (R : Set ℕ) ↔ IsWellSpacedFinset R := Iff.rfl

@[grind =]
theorem isWellSpacedFinset_iff {R : Finset ℕ} :
    IsWellSpacedFinset R ↔
      (∀ x ∈ R, 1 ≤ x) ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ 2 * y) ∧ ThreeAPFree (R : Set ℕ) := Iff.rfl

/-- Whether a finite set of natural numbers is a well-spaced row is decidable. -/
instance instDecidablePredIsWellSpacedFinset : DecidablePred IsWellSpacedFinset :=
  fun R ↦ decidable_of_iff
    ((∀ x ∈ R, 1 ≤ x) ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ 2 * y) ∧ ThreeAPFree (R : Set ℕ))
    isWellSpacedFinset_iff.symm

/-- Every element of a finite well-spaced row is at least `1`. -/
theorem IsWellSpacedFinset.one_le {R : Finset ℕ} (hR : IsWellSpacedFinset R) {x : ℕ}
    (hx : x ∈ R) : 1 ≤ x := IsWellSpacedRow.one_le hR hx

/-- Zero never belongs to a finite well-spaced row. -/
theorem IsWellSpacedFinset.zero_notMem {R : Finset ℕ} (hR : IsWellSpacedFinset R) : 0 ∉ R :=
  IsWellSpacedRow.zero_notMem hR

/-- No element of a finite well-spaced row is twice another element. -/
theorem IsWellSpacedFinset.ne_two_mul {R : Finset ℕ} (hR : IsWellSpacedFinset R) {x : ℕ}
    (hx : x ∈ R) {y : ℕ} (hy : y ∈ R) : x ≠ 2 * y := IsWellSpacedRow.ne_two_mul hR hx hy

/-- Every finite well-spaced row is 3-AP-free. -/
theorem IsWellSpacedFinset.threeAPFree {R : Finset ℕ} (hR : IsWellSpacedFinset R) :
    ThreeAPFree (R : Set ℕ) := IsWellSpacedRow.threeAPFree hR

/-- Subsets of finite well-spaced rows are well-spaced rows. -/
theorem IsWellSpacedFinset.mono {R S : Finset ℕ} (hS : IsWellSpacedFinset S) (hRS : R ⊆ S) :
    IsWellSpacedFinset R := IsWellSpacedRow.mono hS (Finset.coe_subset.mpr hRS)

@[simp, grind .]
theorem isWellSpacedFinset_empty : IsWellSpacedFinset (∅ : Finset ℕ) := by
  simp [isWellSpacedFinset_def]

@[simp, grind =]
theorem isWellSpacedFinset_singleton {a : ℕ} : IsWellSpacedFinset ({a} : Finset ℕ) ↔ 1 ≤ a := by
  simp [isWellSpacedFinset_def]

/-- A finite well-spaced row cannot simultaneously contain both `1` and `2`. -/
theorem IsWellSpacedFinset.not_mem_one_and_two {R : Finset ℕ} (hR : IsWellSpacedFinset R) :
    ¬ (1 ∈ R ∧ 2 ∈ R) := IsWellSpacedRow.not_mem_one_and_two hR

/-- Both `{1, 3, 4, 9}` and `{1, 3, 7, 8}` are 4-element well-spaced rows (`8 < 9`). -/
theorem isWellSpacedFinset_four_greedy_and_minimal_witness :
    IsWellSpacedFinset {1, 3, 4, 9} ∧ ({1, 3, 4, 9} : Finset ℕ).card = 4 ∧
      IsWellSpacedFinset {1, 3, 7, 8} ∧ ({1, 3, 7, 8} : Finset ℕ).card = 4 ∧
      (∀ x ∈ ({1, 3, 7, 8} : Finset ℕ), x ≤ 8) ∧ 8 < 9 := by decide

/-! ### 2. Szekeres / Odlyzko–Stanley sequence and the greedy well-spaced row -/

/-- The Szekeres / Odlyzko–Stanley sequence (OEIS A005836), defined canonically as
`StanleySequence.binaryToTernary`: interprets the binary expansion of `n` as a base-`3` numeral,
satisfying `odlyzkoStanley 0 = 0` and
`odlyzkoStanley n = 3 * odlyzkoStanley (n / 2) + n % 2`. -/
abbrev odlyzkoStanley : ℕ → ℕ := StanleySequence.binaryToTernary

theorem odlyzkoStanley_zero : odlyzkoStanley 0 = 0 := StanleySequence.binaryToTernary_zero

theorem odlyzkoStanley_one : odlyzkoStanley 1 = 1 := StanleySequence.binaryToTernary_one

/-- Evaluating `odlyzkoStanley` at `1 - 1` yields `0`, corresponding to the `0` element of the
associated non-averaging set rather than the first positive element of a well-spaced row. -/
theorem odlyzkoStanley_one_sub_one : odlyzkoStanley (1 - 1) = 0 := by simp

theorem odlyzkoStanley_two_mul (n : ℕ) : odlyzkoStanley (2 * n) = 3 * odlyzkoStanley n :=
  StanleySequence.binaryToTernary_two_mul n

theorem odlyzkoStanley_two_mul_add_one (n : ℕ) :
    odlyzkoStanley (2 * n + 1) = 3 * odlyzkoStanley n + 1 := by
  rw [odlyzkoStanley, StanleySequence.binaryToTernary_two_mul_add_one, Nat.add_comm]

theorem odlyzkoStanley_def (n : ℕ) :
    odlyzkoStanley n = 3 * odlyzkoStanley (n / 2) + n % 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by omega
    rw [h2, odlyzkoStanley_two_mul]
    simp
  · rw [odlyzkoStanley_two_mul_add_one]
    have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    rw [h1, h2]

/-- The Szekeres / Odlyzko–Stanley sequence is strictly increasing. -/
theorem strictMono_odlyzkoStanley : StrictMono odlyzkoStanley :=
  StanleySequence.strictMono_binaryToTernary

/-- `odlyzkoStanley` is injective. -/
theorem odlyzkoStanley_injective : Function.Injective odlyzkoStanley :=
  strictMono_odlyzkoStanley.injective

/-- `odlyzkoStanley` is monotone. -/
theorem odlyzkoStanley_mono : Monotone odlyzkoStanley := strictMono_odlyzkoStanley.monotone

theorem odlyzkoStanley_eq_zero_iff {n : ℕ} : odlyzkoStanley n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ odlyzkoStanley_injective (h.trans odlyzkoStanley_zero.symm), ?_⟩
  rintro rfl; exact odlyzkoStanley_zero

/-- For every `k ≥ 1`, `1 ≤ odlyzkoStanley k`. -/
theorem one_le_odlyzkoStanley {k : ℕ} (hk : 1 ≤ k) : 1 ≤ odlyzkoStanley k :=
  odlyzkoStanley_one ▸ odlyzkoStanley_mono hk

/-- Evaluating `odlyzkoStanley` on powers of `2` yields the corresponding powers of `3`. -/
theorem odlyzkoStanley_two_pow (k : ℕ) : odlyzkoStanley (2 ^ k) = 3 ^ k :=
  StanleySequence.binaryToTernary_two_pow k

/-- `odlyzkoStanley 2 = 3`. -/
theorem odlyzkoStanley_two : odlyzkoStanley 2 = 3 := by simpa using odlyzkoStanley_two_pow 1

/-- `odlyzkoStanley 3 = 4`. -/
theorem odlyzkoStanley_three : odlyzkoStanley 3 = 4 := by
  simpa using odlyzkoStanley_two_mul_add_one 1

/-- `odlyzkoStanley 4 = 9`. -/
theorem odlyzkoStanley_four : odlyzkoStanley 4 = 9 := by simpa using odlyzkoStanley_two_pow 2

/-- `odlyzkoStanley 5 = 10`. -/
theorem odlyzkoStanley_five : odlyzkoStanley 5 = 10 := by
  simpa [odlyzkoStanley_two] using odlyzkoStanley_two_mul_add_one 2

/-- `odlyzkoStanley 6 = 12`. -/
theorem odlyzkoStanley_six : odlyzkoStanley 6 = 12 := by
  simpa [odlyzkoStanley_three] using odlyzkoStanley_two_mul 3

/-- `odlyzkoStanley 7 = 13`. -/
theorem odlyzkoStanley_seven : odlyzkoStanley 7 = 13 := by
  simpa [odlyzkoStanley_three] using odlyzkoStanley_two_mul_add_one 3

/-- Converting `13 = 1101₂` from binary to base `3` gives `1101₃ = 37`. -/
theorem odlyzkoStanley_thirteen : odlyzkoStanley 13 = 37 := by
  simpa [odlyzkoStanley_six] using odlyzkoStanley_two_mul_add_one 6

/-- The full range of `odlyzkoStanley` is 3-AP-free. -/
theorem threeAPFree_range_odlyzkoStanley : ThreeAPFree (Set.range odlyzkoStanley) :=
  StanleySequence.threeAPFree_range_binaryToTernary

/-- The full range of `odlyzkoStanley` is a non-averaging set. -/
theorem isNonAveragingSet_range_odlyzkoStanley :
    IsNonAveragingSet (Set.range odlyzkoStanley) :=
  ⟨⟨0, odlyzkoStanley_zero⟩, threeAPFree_range_odlyzkoStanley⟩

/-- The image of positive integers under `odlyzkoStanley` is an infinite well-spaced row. -/
theorem isWellSpacedRow_image_odlyzkoStanley_Ici_one :
    IsWellSpacedRow (odlyzkoStanley '' {k : ℕ | 1 ≤ k}) := by
  have h0 : 0 ∉ odlyzkoStanley '' {k : ℕ | 1 ≤ k} := by
    rintro ⟨k, hk, hk0⟩
    rw [odlyzkoStanley_eq_zero_iff] at hk0
    subst hk0; exact Nat.not_succ_le_zero 0 hk
  rw [isWellSpacedRow_iff_isNonAveragingSet_insert_zero h0]
  have heq : insert 0 (odlyzkoStanley '' {k : ℕ | 1 ≤ k}) = Set.range odlyzkoStanley := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨k, _, rfl⟩)
      · exact ⟨0, odlyzkoStanley_zero⟩
      · exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      obtain rfl | hk := eq_or_ne k 0
      · exact Or.inl odlyzkoStanley_zero
      · exact Or.inr ⟨k, by omega, rfl⟩
  rw [heq]
  exact isNonAveragingSet_range_odlyzkoStanley

private def osLeftIdx : ℕ → ℕ
  | 0 => 0
  | w + 1 => 2 * osLeftIdx ((w + 1) / 3) + if (w + 1) % 3 = 1 then 1 else 0

private def osMidIdx : ℕ → ℕ
  | 0 => 0
  | w + 1 => 2 * osMidIdx ((w + 1) / 3) + if (w + 1) % 3 = 0 then 0 else 1

private lemma osLeftIdx_zero : osLeftIdx 0 = 0 := by rw [osLeftIdx]
private lemma osMidIdx_zero : osMidIdx 0 = 0 := by rw [osMidIdx]

private lemma osLeftIdx_def (w : ℕ) :
    osLeftIdx w = 2 * osLeftIdx (w / 3) + if w % 3 = 1 then 1 else 0 := by
  cases w with
  | zero => simp [osLeftIdx_zero]
  | succ w => rw [osLeftIdx]

private lemma osMidIdx_def (w : ℕ) :
    osMidIdx w = 2 * osMidIdx (w / 3) + if w % 3 = 0 then 0 else 1 := by
  cases w with
  | zero => simp [osMidIdx_zero]
  | succ w => rw [osMidIdx]

private lemma odlyzkoStanley_osLeftIdx (w : ℕ) :
    odlyzkoStanley (osLeftIdx w) =
      3 * odlyzkoStanley (osLeftIdx (w / 3)) + if w % 3 = 1 then 1 else 0 := by
  rw [osLeftIdx_def]; split_ifs
  · exact odlyzkoStanley_two_mul_add_one _
  · simpa using odlyzkoStanley_two_mul _

private lemma odlyzkoStanley_osMidIdx (w : ℕ) :
    odlyzkoStanley (osMidIdx w) =
      3 * odlyzkoStanley (osMidIdx (w / 3)) + if w % 3 = 0 then 0 else 1 := by
  rw [osMidIdx_def]; split_ifs
  · simpa using odlyzkoStanley_two_mul _
  · exact odlyzkoStanley_two_mul_add_one _

private lemma osLeftIdx_le_osMidIdx (w : ℕ) : osLeftIdx w ≤ osMidIdx w := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    obtain rfl | hw := Nat.eq_zero_or_pos w
    · simp [osLeftIdx_zero, osMidIdx_zero]
    · rw [osLeftIdx_def, osMidIdx_def]
      have hq := ih (w / 3) (by omega)
      split_ifs <;> omega

private lemma odlyzkoStanley_osMidIdx_le (w : ℕ) : odlyzkoStanley (osMidIdx w) ≤ w := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    obtain rfl | hw := Nat.eq_zero_or_pos w
    · simp [osMidIdx_zero]
    · rw [odlyzkoStanley_osMidIdx]
      have hq := ih (w / 3) (by omega)
      split_ifs <;> omega

private lemma odlyzkoStanley_osLeftIdx_add_eq (w : ℕ) :
    odlyzkoStanley (osLeftIdx w) + w = 2 * odlyzkoStanley (osMidIdx w) := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    obtain rfl | hw := Nat.eq_zero_or_pos w
    · simp [osLeftIdx_zero, osMidIdx_zero]
    · rw [odlyzkoStanley_osLeftIdx, odlyzkoStanley_osMidIdx]
      have hq := ih (w / 3) (by omega)
      split_ifs <;> omega

/-- **Digitwise obstruction outside `range odlyzkoStanley`**: for every `w` whose ternary
expansion contains a `2` (i.e., `w ∉ Set.range odlyzkoStanley`), there exist `i < j` with
`odlyzkoStanley j < w` and `odlyzkoStanley i + w = 2 * odlyzkoStanley j`. -/
theorem exists_lt_odlyzkoStanley_add_eq_two_mul {w : ℕ}
    (hw : w ∉ Set.range odlyzkoStanley) :
    ∃ i j : ℕ, i < j ∧ odlyzkoStanley j < w ∧
      odlyzkoStanley i + w = 2 * odlyzkoStanley j := by
  refine ⟨osLeftIdx w, osMidIdx w, ?_, ?_, odlyzkoStanley_osLeftIdx_add_eq w⟩
  · have hle := osLeftIdx_le_osMidIdx w
    have hadd := odlyzkoStanley_osLeftIdx_add_eq w
    have hne : osLeftIdx w ≠ osMidIdx w := fun heq ↦ hw ⟨osMidIdx w, by rw [heq] at hadd; omega⟩
    omega
  · have hle := odlyzkoStanley_osMidIdx_le w
    have hne : odlyzkoStanley (osMidIdx w) ≠ w := fun heq ↦ hw ⟨osMidIdx w, heq⟩
    omega

/-- Any finite well-spaced row `S` can be extended by a larger positive integer preserving the
well-spaced row property. -/
theorem exists_insert_isWellSpacedFinset {S : Finset ℕ} (hS : IsWellSpacedFinset S) :
    ∃ x : ℕ, 1 ≤ x ∧ x ∉ S ∧ IsWellSpacedFinset (insert x S) := by
  let M := S.sup id
  refine ⟨2 * M + 1, by omega, fun hx ↦ ?_, ?_⟩
  · have hxM : 2 * M + 1 ≤ M := Finset.le_sup (f := id) hx; omega
  · rw [isWellSpacedFinset_iff, Finset.coe_insert,
      threeAPFree_insert_of_lt (fun y hy ↦ by
        have hyM : y ≤ M := Finset.le_sup (f := id) hy; omega)]
    refine ⟨?_, ?_, hS.threeAPFree, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · omega
      · exact hS.one_le hxS
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
      · omega
      · have hyM : y ≤ M := Finset.le_sup (f := id) hyS; omega
      · have hxM : x ≤ M := Finset.le_sup (f := id) hxS; omega
      · exact hS.ne_two_mul hxS hyS
    · intro b hb c hc hbc
      have hbM : b ≤ M := Finset.le_sup (f := id) hb
      have hc1 : 1 ≤ c := hS.one_le hc
      omega

/-- The `n`-element greedy well-spaced row constructed step-by-step by repeatedly inserting the
least positive integer not yet in the set that preserves `IsWellSpacedFinset`. -/
def greedyWellSpacedFinset : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    let S := greedyWellSpacedFinset n
    if hS : IsWellSpacedFinset S then
      insert (Nat.find (exists_insert_isWellSpacedFinset hS)) S
    else
      ∅

theorem greedyWellSpacedFinset_def (n : ℕ) :
    greedyWellSpacedFinset n =
      match n with
      | 0 => ∅
      | m + 1 =>
        if hS : IsWellSpacedFinset (greedyWellSpacedFinset m) then
          insert (Nat.find (exists_insert_isWellSpacedFinset hS)) (greedyWellSpacedFinset m)
        else ∅ := by
  cases n <;> rfl

@[simp, grind =]
theorem greedyWellSpacedFinset_zero : greedyWellSpacedFinset 0 = ∅ := by
  rw [greedyWellSpacedFinset]

/-- Every `greedyWellSpacedFinset n` is a finite well-spaced row. -/
theorem greedyWellSpacedFinset_isWellSpacedFinset :
    ∀ n : ℕ, IsWellSpacedFinset (greedyWellSpacedFinset n)
  | 0 => isWellSpacedFinset_empty
  | n + 1 => by
    have hS := greedyWellSpacedFinset_isWellSpacedFinset n
    simp only [greedyWellSpacedFinset, hS, ↓reduceDIte]
    exact (Nat.find_spec (exists_insert_isWellSpacedFinset hS)).2.2

/-- Step equation for `greedyWellSpacedFinset`: stage `n + 1` inserts the least valid positive
integer via `Nat.find`. -/
theorem greedyWellSpacedFinset_succ (n : ℕ) :
    greedyWellSpacedFinset (n + 1) =
      insert (Nat.find
        (exists_insert_isWellSpacedFinset (greedyWellSpacedFinset_isWellSpacedFinset n)))
        (greedyWellSpacedFinset n) := by
  simp only [greedyWellSpacedFinset, greedyWellSpacedFinset_isWellSpacedFinset n, ↓reduceDIte]

/-- For every `S ⊆ {k | 1 ≤ k}`, `S.image odlyzkoStanley` is a finite well-spaced row. -/
theorem isWellSpacedFinset_image_odlyzkoStanley {S : Finset ℕ} (hS : ∀ k ∈ S, 1 ≤ k) :
    IsWellSpacedFinset (S.image odlyzkoStanley) := by
  rw [← coe_isWellSpacedRow_iff, Finset.coe_image]
  exact isWellSpacedRow_image_odlyzkoStanley_Ici_one.mono (Set.image_mono fun k hk ↦ hS k hk)

/-- **Equivalence of the greedy well-spaced row algorithm and binary-to-ternary conversion**:
for every `n : ℕ`, `greedyWellSpacedFinset n` equals the image of `{1, ..., n}` under
`odlyzkoStanley`. -/
theorem greedyWellSpacedFinset_eq_image (n : ℕ) :
    greedyWellSpacedFinset n = (Finset.Icc 1 n).image odlyzkoStanley := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [greedyWellSpacedFinset_succ, hIcc, Finset.image_insert]
    rw [show Nat.find
          (exists_insert_isWellSpacedFinset (greedyWellSpacedFinset_isWellSpacedFinset n)) =
          odlyzkoStanley (n + 1) from ?_, ih]
    rw [Nat.find_eq_iff]
    refine ⟨⟨one_le_odlyzkoStanley (by omega), ?_, ?_⟩, ?_⟩
    · rw [ih, Finset.mem_image]
      rintro ⟨k, hk, hk_eq⟩
      have hkn : k = n + 1 := odlyzkoStanley_injective hk_eq
      rw [Finset.mem_Icc] at hk; omega
    · rw [ih, ← Finset.image_insert, ← hIcc]
      exact isWellSpacedFinset_image_odlyzkoStanley (fun k hk ↦ (Finset.mem_Icc.mp hk).1)
    · intro w hw ⟨hw1, hw_notMem, hw_wsr⟩
      rw [ih] at hw_notMem hw_wsr
      by_cases hw_range : w ∈ Set.range odlyzkoStanley
      · rcases hw_range with ⟨k, rfl⟩
        have hk0 : k ≠ 0 := by
          rintro rfl; rw [odlyzkoStanley_zero] at hw1; exact Nat.not_succ_le_zero 0 hw1
        have hlt : k < n + 1 := strictMono_odlyzkoStanley.lt_iff_lt.mp hw
        exact hw_notMem (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
      · obtain ⟨i, j, hij, hjw, hadd⟩ := exists_lt_odlyzkoStanley_add_eq_two_mul hw_range
        have hjn : j < n + 1 := strictMono_odlyzkoStanley.lt_iff_lt.mp (lt_trans hjw hw)
        have hj_mem : odlyzkoStanley j ∈ insert w ((Finset.Icc 1 n).image odlyzkoStanley) :=
          Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
        have hw_mem : w ∈ insert w ((Finset.Icc 1 n).image odlyzkoStanley) :=
          Finset.mem_insert_self _ _
        obtain rfl | hi_pos := Nat.eq_zero_or_pos i
        · rw [odlyzkoStanley_zero, zero_add] at hadd
          exact hw_wsr.ne_two_mul hw_mem hj_mem hadd
        · have hi_mem : odlyzkoStanley i ∈ insert w ((Finset.Icc 1 n).image odlyzkoStanley) :=
            Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
          exact hij.ne (odlyzkoStanley_injective
            (hw_wsr.threeAPFree hi_mem hj_mem hw_mem (by omega)))

/-- The `n`-th greedy well-spaced row has exact cardinality `n`. -/
@[simp, grind =]
theorem card_greedyWellSpacedFinset (n : ℕ) : (greedyWellSpacedFinset n).card = n := by
  rw [greedyWellSpacedFinset_eq_image, Finset.card_image_of_injective _ odlyzkoStanley_injective,
    Nat.card_Icc]
  omega

/-- The 4-element greedy well-spaced row is `{1, 3, 4, 9}`. -/
theorem greedyWellSpacedFinset_four : greedyWellSpacedFinset 4 = {1, 3, 4, 9} := by
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [greedyWellSpacedFinset_eq_image, hIcc]
  simp [odlyzkoStanley_two, odlyzkoStanley_three, odlyzkoStanley_four]

/-! ### 3. Greedy well-spaced row maximum `OS(n)` -/

/-- `OS(n)`: the largest element in the greedy well-spaced row of cardinality `n` (`0` for
`n = 0`). -/
def greedyWellSpacedMax (n : ℕ) : ℕ := (greedyWellSpacedFinset n).sup id

theorem greedyWellSpacedMax_def (n : ℕ) :
    greedyWellSpacedMax n = (greedyWellSpacedFinset n).sup id := by
  rw [greedyWellSpacedMax]

/-- `greedyWellSpacedMax n` coincides with `odlyzkoStanley n` for all `n : ℕ`. -/
@[simp, grind =]
theorem greedyWellSpacedMax_eq_odlyzkoStanley (n : ℕ) :
    greedyWellSpacedMax n = odlyzkoStanley n := by
  rw [greedyWellSpacedMax_def, greedyWellSpacedFinset_eq_image]
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  · refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact odlyzkoStanley_mono (Finset.mem_Icc.mp hk).2
    · exact Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, rfl⟩)

/-- Every element of `greedyWellSpacedFinset n` is bounded by `greedyWellSpacedMax n`. -/
theorem le_greedyWellSpacedMax_of_mem {n x : ℕ} (hx : x ∈ greedyWellSpacedFinset n) :
    x ≤ greedyWellSpacedMax n := by
  rw [greedyWellSpacedMax_def]
  exact Finset.le_sup (f := id) hx

/-- For every `n : ℕ`, `greedyWellSpacedMax n ≤ 3 ^ Nat.clog 2 n`. -/
theorem greedyWellSpacedMax_le_three_pow_clog (n : ℕ) :
    greedyWellSpacedMax n ≤ 3 ^ Nat.clog 2 n := by
  rw [greedyWellSpacedMax_eq_odlyzkoStanley, ← odlyzkoStanley_two_pow]
  exact odlyzkoStanley_mono (Nat.le_pow_clog (by decide) n)

end Papers.arxiv_2107_11706
