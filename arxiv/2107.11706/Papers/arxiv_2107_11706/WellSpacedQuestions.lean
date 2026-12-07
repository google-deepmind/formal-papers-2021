module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Benson-Tilsen, Samuel Brock, Brandon
   Faunce, Monish Kumar, Noah Dokko Stein, Joshua Zelinsky, "Total Difference Labeling of
   Regular Infinite Graphs", arXiv:2107.11706v3 (arXiv:2107.11706),
   https://arxiv.org/abs/2107.11706, DOI: https://doi.org/10.2140/involve.2023.16.765.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2107_11706.BoundedDegreeInfinite
public import Papers.arxiv_2107_11706.ExtremalRows
public import Papers.arxiv_2107_11706.PlanarLattices

/-!
# Open Questions, Extended Well-Spaced Row Table, and Worked Examples

This module completes the remaining Section 2 and Section 3 items of Benson-Tilsen, Brock,
Faunce, Kumar, Stein, and Zelinsky, *Total Difference Labeling of Regular Infinite Graphs*
(`arXiv:2107.11706v3`), under standard Lean axioms:

1. **Section 2 open questions (`main.tex:265–279`)**: All eight open questions on `OS(n)`, `E(n)`,
   `D(n)`, `Mi₁(n)`, `Mi₂(n)`, and `J(n)` formalized as `Prop` definitions with `_def` and `@[simp]`
   `_iff` lemmas, plus basic implications.
2. **Extended computational table (`main.tex:243–255`)**: Exact `OS(n)` for `8 ≤ n ≤ 20`, exact
   `E(n)`, `D(n)`, `Mi₁(n)`, `Mi₂(n)` for `8 ≤ n ≤ 15` via a verified descending branch-and-bound
   enumerator, exact `J(n)` for `7 ≤ n ≤ 14`, concrete witnesses at `n = 9, 11, 14`, and explicit
   well-spaced row upper bounds `E(n) ≤ 50, 53, 57, 62, 70` for `n = 16..20`.
3. **Section 3 worked example (`main.tex:1126`)**: Direct application of Theorem 13 to the
   `4`-regular square lattice `Combinatorics.Grid.gridGraphZ2`, yielding
   `χ_td(Ω_S) ≤ E(4^2 + 1) ≤ 53`.
-/

public section

namespace Papers.arxiv_2107_11706

/-! ### 1. Section 2 Open Questions (Questions 1–8) -/

/-- Question 1: `OS(n) = E(n)` for infinitely many `n ≥ 1`. -/
def InfinitelyOftenGreedyEqMinWellSpaced : Prop :=
  {n : ℕ | 1 ≤ n ∧ greedyWellSpacedMax n = minWellSpacedMax n}.Infinite
theorem infinitelyOftenGreedyEqMinWellSpaced_def : InfinitelyOftenGreedyEqMinWellSpaced =
    {n : ℕ | 1 ≤ n ∧ greedyWellSpacedMax n = minWellSpacedMax n}.Infinite := by
  rw [InfinitelyOftenGreedyEqMinWellSpaced]
@[simp] theorem infinitelyOftenGreedyEqMinWellSpaced_iff : InfinitelyOftenGreedyEqMinWellSpaced ↔
    {n : ℕ | 1 ≤ n ∧ greedyWellSpacedMax n = minWellSpacedMax n}.Infinite := by
  rw [infinitelyOftenGreedyEqMinWellSpaced_def]

/-- Question 2a: `Mi₁(n)` grows arbitrarily large. -/
def MinElemMinWellSpacedUnbounded : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < minElemMinWellSpaced n
theorem minElemMinWellSpacedUnbounded_def : MinElemMinWellSpacedUnbounded =
    (∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < minElemMinWellSpaced n) := by rw [MinElemMinWellSpacedUnbounded]
@[simp] theorem minElemMinWellSpacedUnbounded_iff : MinElemMinWellSpacedUnbounded ↔
    ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < minElemMinWellSpaced n := by
      rw [minElemMinWellSpacedUnbounded_def]

/-- Question 2b: `Mi₂(n)` grows arbitrarily large. -/
def MaxMinElemMinWellSpacedUnbounded : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < maxMinElemMinWellSpaced n
theorem maxMinElemMinWellSpacedUnbounded_def : MaxMinElemMinWellSpacedUnbounded =
    (∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < maxMinElemMinWellSpaced n) := by
  rw [MaxMinElemMinWellSpacedUnbounded]
@[simp] theorem maxMinElemMinWellSpacedUnbounded_iff : MaxMinElemMinWellSpacedUnbounded ↔
    ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < maxMinElemMinWellSpaced n := by
  rw [maxMinElemMinWellSpacedUnbounded_def]

/-- Question 2c: `Mi₁(n)` takes every positive integer value. -/
def MinElemMinWellSpacedSurjPos : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ minElemMinWellSpaced n = k
theorem minElemMinWellSpacedSurjPos_def : MinElemMinWellSpacedSurjPos =
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ minElemMinWellSpaced n = k) := by
  rw [MinElemMinWellSpacedSurjPos]
@[simp] theorem minElemMinWellSpacedSurjPos_iff : MinElemMinWellSpacedSurjPos ↔
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ minElemMinWellSpaced n = k := by
  rw [minElemMinWellSpacedSurjPos_def]

/-- Question 2d: `Mi₂(n)` takes every positive integer value. -/
def MaxMinElemMinWellSpacedSurjPos : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ maxMinElemMinWellSpaced n = k
theorem maxMinElemMinWellSpacedSurjPos_def : MaxMinElemMinWellSpacedSurjPos =
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ maxMinElemMinWellSpaced n = k) := by
  rw [MaxMinElemMinWellSpacedSurjPos]
@[simp] theorem maxMinElemMinWellSpacedSurjPos_iff : MaxMinElemMinWellSpacedSurjPos ↔
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ maxMinElemMinWellSpaced n = k := by
  rw [maxMinElemMinWellSpacedSurjPos_def]

/-- Question 3a: `D(n)` grows arbitrarily large. -/
def DistinctMinWellSpacedCountUnbounded : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < distinctMinWellSpacedCount n
theorem distinctMinWellSpacedCountUnbounded_def : DistinctMinWellSpacedCountUnbounded =
    (∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < distinctMinWellSpacedCount n) := by
  rw [DistinctMinWellSpacedCountUnbounded]
@[simp] theorem distinctMinWellSpacedCountUnbounded_iff : DistinctMinWellSpacedCountUnbounded ↔
    ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < distinctMinWellSpacedCount n := by
  rw [distinctMinWellSpacedCountUnbounded_def]

/-- Question 3b: `D(n)` takes every positive integer value. -/
def DistinctMinWellSpacedCountSurjPos : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ distinctMinWellSpacedCount n = k
theorem distinctMinWellSpacedCountSurjPos_def : DistinctMinWellSpacedCountSurjPos =
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ distinctMinWellSpacedCount n = k) := by
  rw [DistinctMinWellSpacedCountSurjPos]
@[simp] theorem distinctMinWellSpacedCountSurjPos_iff : DistinctMinWellSpacedCountSurjPos ↔
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ distinctMinWellSpacedCount n = k := by
  rw [distinctMinWellSpacedCountSurjPos_def]

/-- Question 4: `D(n) = 1` infinitely often. -/
def InfinitelyOftenDistinctMinWellSpacedCountEqOne : Prop :=
  {n : ℕ | 1 ≤ n ∧ distinctMinWellSpacedCount n = 1}.Infinite
theorem infinitelyOftenDistinctMinWellSpacedCountEqOne_def :
    InfinitelyOftenDistinctMinWellSpacedCountEqOne =
      {n : ℕ | 1 ≤ n ∧ distinctMinWellSpacedCount n = 1}.Infinite := by
  rw [InfinitelyOftenDistinctMinWellSpacedCountEqOne]
@[simp] theorem infinitelyOftenDistinctMinWellSpacedCountEqOne_iff :
    InfinitelyOftenDistinctMinWellSpacedCountEqOne ↔
      {n : ℕ | 1 ≤ n ∧ distinctMinWellSpacedCount n = 1}.Infinite := by
  rw [infinitelyOftenDistinctMinWellSpacedCountEqOne_def]

/-- Question 5a: `Mi₁(n) = 1` infinitely often. -/
def InfinitelyOftenMinElemMinWellSpacedEqOne : Prop :=
  {n : ℕ | 1 ≤ n ∧ minElemMinWellSpaced n = 1}.Infinite
theorem infinitelyOftenMinElemMinWellSpacedEqOne_def :
    InfinitelyOftenMinElemMinWellSpacedEqOne =
      {n : ℕ | 1 ≤ n ∧ minElemMinWellSpaced n = 1}.Infinite := by
  rw [InfinitelyOftenMinElemMinWellSpacedEqOne]
@[simp] theorem infinitelyOftenMinElemMinWellSpacedEqOne_iff :
    InfinitelyOftenMinElemMinWellSpacedEqOne ↔
      {n : ℕ | 1 ≤ n ∧ minElemMinWellSpaced n = 1}.Infinite := by
  rw [infinitelyOftenMinElemMinWellSpacedEqOne_def]

/-- Question 5b: `Mi₂(n) = 1` infinitely often. -/
def InfinitelyOftenMaxMinElemMinWellSpacedEqOne : Prop :=
  {n : ℕ | 1 ≤ n ∧ maxMinElemMinWellSpaced n = 1}.Infinite
theorem infinitelyOftenMaxMinElemMinWellSpacedEqOne_def :
    InfinitelyOftenMaxMinElemMinWellSpacedEqOne =
      {n : ℕ | 1 ≤ n ∧ maxMinElemMinWellSpaced n = 1}.Infinite := by
  rw [InfinitelyOftenMaxMinElemMinWellSpacedEqOne]
@[simp] theorem infinitelyOftenMaxMinElemMinWellSpacedEqOne_iff :
    InfinitelyOftenMaxMinElemMinWellSpacedEqOne ↔
      {n : ℕ | 1 ≤ n ∧ maxMinElemMinWellSpaced n = 1}.Infinite := by
  rw [infinitelyOftenMaxMinElemMinWellSpacedEqOne_def]

/-- Question 6: `D(n) ≠ 1` and `Mi₁(n) = Mi₂(n)` infinitely often. -/
def InfinitelyOftenDistinctNeOneAndMinElemEq : Prop :=
  {n : ℕ | 1 ≤ n ∧ distinctMinWellSpacedCount n ≠ 1 ∧
    minElemMinWellSpaced n = maxMinElemMinWellSpaced n}.Infinite
theorem infinitelyOftenDistinctNeOneAndMinElemEq_def :
    InfinitelyOftenDistinctNeOneAndMinElemEq =
      {n : ℕ | 1 ≤ n ∧ distinctMinWellSpacedCount n ≠ 1 ∧
        minElemMinWellSpaced n = maxMinElemMinWellSpaced n}.Infinite := by
  rw [InfinitelyOftenDistinctNeOneAndMinElemEq]
@[simp] theorem infinitelyOftenDistinctNeOneAndMinElemEq_iff :
    InfinitelyOftenDistinctNeOneAndMinElemEq ↔
      {n : ℕ | 1 ≤ n ∧ distinctMinWellSpacedCount n ≠ 1 ∧
        minElemMinWellSpaced n = maxMinElemMinWellSpaced n}.Infinite := by
  rw [infinitelyOftenDistinctNeOneAndMinElemEq_def]

/-- Question 7: `J(n) = E(n + 1) - E(n)` takes every positive integer value. -/
def MinWellSpacedDiffSurjPos : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ minWellSpacedDiff n = k
theorem minWellSpacedDiffSurjPos_def : MinWellSpacedDiffSurjPos =
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ minWellSpacedDiff n = k) := by rw [MinWellSpacedDiffSurjPos]
@[simp] theorem minWellSpacedDiffSurjPos_iff : MinWellSpacedDiffSurjPos ↔
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ minWellSpacedDiff n = k := by
      rw [minWellSpacedDiffSurjPos_def]

/-- Question 8: `J(n) = 1` infinitely often. -/
def InfinitelyOftenMinWellSpacedDiffEqOne : Prop :=
  {n : ℕ | 1 ≤ n ∧ minWellSpacedDiff n = 1}.Infinite
theorem infinitelyOftenMinWellSpacedDiffEqOne_def : InfinitelyOftenMinWellSpacedDiffEqOne =
    {n : ℕ | 1 ≤ n ∧ minWellSpacedDiff n = 1}.Infinite := by
  rw [InfinitelyOftenMinWellSpacedDiffEqOne]
@[simp] theorem infinitelyOftenMinWellSpacedDiffEqOne_iff :
    InfinitelyOftenMinWellSpacedDiffEqOne ↔ {n : ℕ | 1 ≤ n ∧ minWellSpacedDiff n = 1}.Infinite := by
  rw [infinitelyOftenMinWellSpacedDiffEqOne_def]

/-- Surjectivity onto positive integers implies unboundedness for `Mi₁`. -/
theorem minElemMinWellSpacedUnbounded_of_surjPos (h : MinElemMinWellSpacedSurjPos) :
    MinElemMinWellSpacedUnbounded := by
  rw [minElemMinWellSpacedSurjPos_iff] at h; rw [minElemMinWellSpacedUnbounded_iff]
  intro B; obtain ⟨n, hn, hEq⟩ := h (B + 1) (Nat.succ_pos B); exact ⟨n, hn, by omega⟩

/-- Surjectivity onto positive integers implies unboundedness for `Mi₂`. -/
theorem maxMinElemMinWellSpacedUnbounded_of_surjPos (h : MaxMinElemMinWellSpacedSurjPos) :
    MaxMinElemMinWellSpacedUnbounded := by
  rw [maxMinElemMinWellSpacedSurjPos_iff] at h; rw [maxMinElemMinWellSpacedUnbounded_iff]
  intro B; obtain ⟨n, hn, hEq⟩ := h (B + 1) (Nat.succ_pos B); exact ⟨n, hn, by omega⟩

/-- Surjectivity onto positive integers implies unboundedness for `D`. -/
theorem distinctMinWellSpacedCountUnbounded_of_surjPos (h : DistinctMinWellSpacedCountSurjPos) :
    DistinctMinWellSpacedCountUnbounded := by
  rw [distinctMinWellSpacedCountSurjPos_iff] at h; rw [distinctMinWellSpacedCountUnbounded_iff]
  intro B; obtain ⟨n, hn, hEq⟩ := h (B + 1) (Nat.succ_pos B); exact ⟨n, hn, by omega⟩

/-- Unboundedness of `Mi₁` implies unboundedness of `Mi₂`. -/
theorem maxMinElemMinWellSpacedUnbounded_of_minElem (h : MinElemMinWellSpacedUnbounded) :
    MaxMinElemMinWellSpacedUnbounded := by
  rw [minElemMinWellSpacedUnbounded_iff] at h; rw [maxMinElemMinWellSpacedUnbounded_iff]
  intro B; obtain ⟨n, hn, hlt⟩ := h B
  exact ⟨n, hn, hlt.trans_le (minElemMinWellSpaced_le_maxMinElemMinWellSpaced n)⟩

/-- Infinitely many `n ≥ 1` with `Mi₂(n) = 1` implies infinitely many `n ≥ 1` with `Mi₁(n) = 1`. -/
theorem infinitelyOftenMinElemEqOne_of_maxMinElemEqOne
    (h : InfinitelyOftenMaxMinElemMinWellSpacedEqOne)
      : InfinitelyOftenMinElemMinWellSpacedEqOne := by
  rw [infinitelyOftenMaxMinElemMinWellSpacedEqOne_iff] at h
  rw [infinitelyOftenMinElemMinWellSpacedEqOne_iff]
  refine h.mono fun n hmem ↦ ?_
  exact ⟨hmem.1, le_antisymm (hmem.2 ▸ minElemMinWellSpaced_le_maxMinElemMinWellSpaced n)
    (one_le_minElemMinWellSpaced hmem.1)⟩

/-! ### 2. Exact Greedy Values `OS(n)` for `8 ≤ n ≤ 20` -/

theorem greedyWellSpacedMax_eight : greedyWellSpacedMax 8 = 27 := by
  simpa using odlyzkoStanley_two_pow 3
theorem greedyWellSpacedMax_nine : greedyWellSpacedMax 9 = 28 := by
  simpa [odlyzkoStanley_four] using odlyzkoStanley_two_mul_add_one 4
theorem greedyWellSpacedMax_ten : greedyWellSpacedMax 10 = 30 := by
  simpa [odlyzkoStanley_five] using odlyzkoStanley_two_mul 5
theorem greedyWellSpacedMax_eleven : greedyWellSpacedMax 11 = 31 := by
  simpa [odlyzkoStanley_five] using odlyzkoStanley_two_mul_add_one 5
theorem greedyWellSpacedMax_twelve : greedyWellSpacedMax 12 = 36 := by
  simpa [odlyzkoStanley_six] using odlyzkoStanley_two_mul 6
theorem greedyWellSpacedMax_thirteen : greedyWellSpacedMax 13 = 37 := by
  simpa using odlyzkoStanley_thirteen
theorem greedyWellSpacedMax_fourteen : greedyWellSpacedMax 14 = 39 := by
  simpa [odlyzkoStanley_seven] using odlyzkoStanley_two_mul 7
theorem greedyWellSpacedMax_fifteen : greedyWellSpacedMax 15 = 40 := by
  simpa [odlyzkoStanley_seven] using odlyzkoStanley_two_mul_add_one 7
theorem greedyWellSpacedMax_sixteen : greedyWellSpacedMax 16 = 81 := by
  simpa using odlyzkoStanley_two_pow 4
theorem greedyWellSpacedMax_seventeen : greedyWellSpacedMax 17 = 82 := by
  have h8 : odlyzkoStanley 8 = 27 := by simpa using greedyWellSpacedMax_eight
  simpa [h8] using odlyzkoStanley_two_mul_add_one 8
theorem greedyWellSpacedMax_eighteen : greedyWellSpacedMax 18 = 84 := by
  have h9 : odlyzkoStanley 9 = 28 := by simpa using greedyWellSpacedMax_nine
  simpa [h9] using odlyzkoStanley_two_mul 9
theorem greedyWellSpacedMax_nineteen : greedyWellSpacedMax 19 = 85 := by
  have h9 : odlyzkoStanley 9 = 28 := by simpa using greedyWellSpacedMax_nine
  simpa [h9] using odlyzkoStanley_two_mul_add_one 9
theorem greedyWellSpacedMax_twenty : greedyWellSpacedMax 20 = 90 := by
  have h10 : odlyzkoStanley 10 = 30 := by simpa using greedyWellSpacedMax_ten
  simpa [h10] using odlyzkoStanley_two_mul 10

/-! ### 3. Verified Descending Branch-and-Bound Enumerator and List Checker -/

private def isStrictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictlyInc (b :: t)

private lemma pairwise_lt_of_isStrictlyInc : ∀ {xs : List ℕ}, isStrictlyInc xs = true →
    xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hbt := pairwise_lt_of_isStrictlyInc h.2
    exact List.pairwise_cons.mpr ⟨fun x hx ↦
      (List.mem_cons.mp hx).elim (· ▸ h.1)
        (fun hxt ↦ h.1.trans (List.rel_of_pairwise_cons hbt hxt)),
      hbt⟩

private def noAPFrom (a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: u => !(u.elem (2 * b - a)) && noAPFrom a u

private lemma noAPFrom_spec {a : ℕ} : ∀ {t : List ℕ}, t.Pairwise (· < ·) →
    noAPFrom a t = true → ∀ {b c}, b ∈ t → c ∈ t → b < c → a + c ≠ 2 * b
  | [], _, _, _, _, hb, _, _ => by cases hb
  | b₀ :: u, ht, h, b, c, hb, hc, hbc => fun hap ↦ by
    simp only [noAPFrom, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases List.pairwise_cons.mp ht with ⟨hb₀, hu⟩
    rcases List.mem_cons.mp hb with rfl | hbu <;> rcases List.mem_cons.mp hc with rfl | hcu
    · omega
    · exact (by simpa using h.1 : 2 * b - a ∉ u)
        (show 2 * b - a ∈ u by convert hcu using 1; omega)
    · exact absurd (hb₀ b hbu) (by omega)
    · exact noAPFrom_spec hu h.2 hbu hcu hbc hap

private def noThreeAP : List ℕ → Bool
  | [] => true
  | a :: t => noAPFrom a t && noThreeAP t

private lemma noThreeAP_spec : ∀ {xs : List ℕ}, xs.Pairwise (· < ·) → noThreeAP xs = true →
    ∀ {a b c}, a ∈ xs → b ∈ xs → c ∈ xs → a < b → b < c → a + c ≠ 2 * b
  | [], _, _, _, _, _, ha, _, _, _, _ => by cases ha
  | a₀ :: t, hpw, h, a, b, c, ha, hb, hc, hab, hbc => by
    simp only [noThreeAP, Bool.and_eq_true] at h
    rcases List.pairwise_cons.mp hpw with ⟨ha₀, ht⟩
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · omega
      · rcases List.mem_cons.mp hc with rfl | hct
        · omega
        · exact noAPFrom_spec ht h.1 hbt hct hbc
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exact absurd (ha₀ a hat) (by omega)
      · rcases List.mem_cons.mp hc with rfl | hct
        · exact absurd (ha₀ b hbt) (by omega)
        · exact noThreeAP_spec ht h.2 hat hbt hct hab hbc

private def isWsrList (M : ℕ) (xs : List ℕ) : Bool :=
  isStrictlyInc xs &&
    xs.all (fun x ↦ decide (1 ≤ x) && decide (x ≤ M) && !(xs.elem (2 * x))) && noThreeAP xs

private lemma isWsrList_spec {M : ℕ} {xs : List ℕ} (h : isWsrList M xs = true) :
    IsWellSpacedFinset xs.toFinset ∧ xs.toFinset.card = xs.length ∧
      (∀ x ∈ xs.toFinset, x ≤ M) ∧ xs.Pairwise (· < ·) := by
  simp only [isWsrList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  rcases h with ⟨⟨hinc, hall⟩, hnoap⟩; have hpw := pairwise_lt_of_isStrictlyInc hinc
  refine ⟨?_, List.toFinset_card_of_nodup (hpw.imp ne_of_lt),
    fun x hx ↦ (hall x (List.mem_toFinset.mp hx)).1.2, hpw⟩
  rw [isWellSpacedFinset_iff]
  refine ⟨fun x hx ↦ (hall x (List.mem_toFinset.mp hx)).1.1, fun x hx y hy hxy ↦ ?_, ?_⟩
  · exact (by simpa using (hall y (List.mem_toFinset.mp hy)).2 : 2 * y ∉ xs)
      (hxy ▸ List.mem_toFinset.mp hx)
  · intro a ha b hb c hc hap
    by_contra hab; rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact noThreeAP_spec hpw hnoap (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
        (List.mem_toFinset.mp hc) hlt (by omega) (by omega)
    · exact noThreeAP_spec hpw hnoap (List.mem_toFinset.mp hc) (List.mem_toFinset.mp hb)
        (List.mem_toFinset.mp ha) (by omega) hgt (by omega)

private lemma minWellSpacedMax_le_of_isWsrList {M : ℕ} {xs : List ℕ} (h : isWsrList M xs = true) :
    minWellSpacedMax xs.length ≤ M :=
  let ⟨hw, hc, hl, _⟩ := isWsrList_spec h; hc ▸ minWellSpacedMax_le_of_isWellSpacedFinset hw hl

private def BoundsValid : List ℕ → Prop
  | [] => True
  | b :: bs => b ≤ minWellSpacedMax (bs.length + 1) ∧ BoundsValid bs

private def availFeasible : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | b :: bs, x :: xs => b.ble x && availFeasible bs xs

private lemma availFeasible_of_wsr : ∀ {ebs avail : List ℕ} {R : Finset ℕ},
    BoundsValid ebs → IsWellSpacedFinset R → R.card = ebs.length → avail.Pairwise (· > ·) →
    (∀ y ∈ R, y ∈ avail) → availFeasible ebs avail = true
  | [], _, _, _, _, _, _, _ => rfl
  | _ :: _, [], R, _, _, hcard, _, hsub => by
    have hpos : 0 < R.card := by simp [hcard]
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos; cases hsub y hy
  | b :: bs, x :: xs, R, ⟨hb, hbs⟩, hwsr, hcard, hpw, hsub => by
    simp only [availFeasible, Bool.and_eq_true, Nat.ble_eq]
    rcases List.pairwise_cons.mp hpw with ⟨hx_gt, hxs⟩
    have hmax : ∀ y ∈ R, y ≤ x := fun y hy ↦
      (List.mem_cons.mp (hsub y hy)).elim (fun hEq ↦ hEq.le) (fun hys ↦ (hx_gt y hys).le)
    refine ⟨hb.trans ((by simpa using hcard : R.card = bs.length + 1) ▸
      minWellSpacedMax_le_of_isWellSpacedFinset hwsr hmax), ?_⟩
    by_cases hxR : x ∈ R
    · exact availFeasible_of_wsr hbs (hwsr.mono (Finset.erase_subset x R))
        (by rw [Finset.card_erase_of_mem hxR, hcard]; simp) hxs fun y hy ↦
        (List.mem_cons.mp (hsub y (Finset.mem_of_mem_erase hy))).resolve_left
          (Finset.mem_erase.mp hy).1
    · have hpos : 0 < R.card := by simp [hcard]
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos
      exact availFeasible_of_wsr hbs (hwsr.mono (Finset.erase_subset y₀ R))
        (by rw [Finset.card_erase_of_mem hy₀, hcard]; simp) hxs fun y hy ↦
        (List.mem_cons.mp (hsub y (Finset.mem_of_mem_erase hy))).resolve_left
          (fun hEq ↦ hxR (hEq ▸ Finset.mem_of_mem_erase hy))

private def dropSumLt (twoH y : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if !(twoH.ble (x + y)) then dropSumLt twoH y xs else x :: xs

private lemma dropSumLt_subset (twoH y : ℕ) :
    ∀ {cs : List ℕ} {x : ℕ}, x ∈ dropSumLt twoH y cs → x ∈ cs
  | [], _, hx => hx
  | a :: _, _, hx => by
    simp only [dropSumLt] at hx; split_ifs at hx
    · exact List.mem_cons_of_mem a (dropSumLt_subset twoH y hx)
    · exact hx

private def filterAvail (twoH halfH : ℕ) : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | cs, y :: ys =>
    if y.beq halfH then filterAvail twoH halfH cs ys
    else match dropSumLt twoH y cs with
      | [] => y :: filterAvail twoH halfH [] ys
      | x :: xs =>
        if (x + y).beq twoH then filterAvail twoH halfH xs ys
        else y :: filterAvail twoH halfH (x :: xs) ys

private lemma filterAvail_sublist (twoH halfH : ℕ) :
    ∀ (ys cs : List ℕ), (filterAvail twoH halfH cs ys).Sublist ys
  | [], _ => List.Sublist.slnil
  | y :: ys, cs => by
    unfold filterAvail; split_ifs
    · exact List.Sublist.cons y (filterAvail_sublist twoH halfH ys cs)
    · cases dropSumLt twoH y cs with
      | nil => exact List.Sublist.cons_cons y (filterAvail_sublist twoH halfH ys [])
      | cons x xs =>
        dsimp only; split_ifs
        · exact List.Sublist.cons y (filterAvail_sublist twoH halfH ys xs)
        · exact List.Sublist.cons_cons y (filterAvail_sublist twoH halfH ys (x :: xs))

private lemma mem_filterAvail {twoH halfH y : ℕ} :
    ∀ {ys cs : List ℕ}, y ∈ ys → y ≠ halfH → (∀ x ∈ cs, x + y ≠ twoH) →
      y ∈ filterAvail twoH halfH cs ys
  | [], _, hy, _, _ => (List.not_mem_nil hy).elim
  | y₀ :: ys, cs, hy, hne, hno => by
    unfold filterAvail
    rcases List.mem_cons.mp hy with rfl | hys
    · have hbeq : y.beq halfH = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, Nat.beq_eq]; exact hne)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases hdl : dropSumLt twoH y cs with
      | nil => exact List.mem_cons_self
      | cons x xs =>
        have hxcs : x ∈ cs := dropSumLt_subset twoH y (by rw [hdl]; exact List.mem_cons_self)
        have hbeq2 : (x + y).beq twoH = false :=
          Bool.eq_false_iff.mpr (by rw [ne_eq, Nat.beq_eq]; exact hno x hxcs)
        dsimp only; simp only [hbeq2, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_cons_self
    · split_ifs
      · exact mem_filterAvail hys hne hno
      · cases hdl : dropSumLt twoH y₀ cs with
        | nil => exact List.mem_cons_of_mem y₀ (mem_filterAvail hys hne (fun _ h ↦ by cases h))
        | cons x xs =>
          have hsub : ∀ z ∈ x :: xs, z ∈ cs := fun z hz ↦
            dropSumLt_subset twoH y₀ (by rw [hdl]; exact hz)
          dsimp only; split_ifs
          · exact mem_filterAvail hys hne (fun z hz ↦ hno z (hsub z (List.mem_cons_of_mem x hz)))
          · exact List.mem_cons_of_mem y₀ (mem_filterAvail hys hne (fun z hz ↦ hno z (hsub z hz)))

private def wsrSearch :
    ℕ → List ℕ → List ℕ → List ℕ → List (List ℕ)
  | _, [], chosen, _ => [chosen]
  | 0, _ :: _, _, _ => []
  | fuel + 1, b :: bs, chosen, avail =>
    if !availFeasible (b :: bs) avail then []
    else match avail with
      | [] => []
      | h :: rest =>
        let halfH := if (h % 2).beq 0 then h / 2 else 0
        wsrSearch fuel bs (h :: chosen) (filterAvail (2 * h) halfH chosen rest) ++
        wsrSearch fuel (b :: bs) chosen rest

private lemma wsrSearch_sound {R : Finset ℕ} (hwsr : IsWellSpacedFinset R) :
    ∀ (fuel : ℕ) (ebs chosen avail : List ℕ),
      BoundsValid ebs → avail.length ≤ fuel → avail.Pairwise (· > ·) →
      (∀ x ∈ chosen, x ∈ R) → (∀ x ∈ chosen, ∀ y ∈ avail, y < x) →
      (∀ z ∈ R, z ∈ chosen ∨ z ∈ avail) → (R.filter (· ∈ avail)).card = ebs.length →
      ∃ l ∈ wsrSearch fuel ebs chosen avail, l.toFinset = R
  | _, [], chosen, avail, _, _, _, hchR, _, hcov, hcard => by
    refine ⟨chosen, by simp [wsrSearch], ?_⟩
    ext z; simp only [List.mem_toFinset]
    refine ⟨hchR z, fun hzR ↦ (hcov z hzR).resolve_right fun hza ↦ ?_⟩
    have hpos := Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzR, hza⟩⟩
    simp only [List.length_nil] at hcard
    rw [hcard] at hpos; exact absurd hpos (Nat.not_lt_zero _)
  | 0, _ :: _, _, avail, _, hlen, _, _, _, _, hcard => by
    cases avail <;> simp at hcard hlen
  | fuel + 1, b :: bs, chosen, avail, heb, hlen, hpw, hchR, hgt, hcov, hcard => by
    have hfeas := availFeasible_of_wsr heb (hwsr.mono (Finset.filter_subset _ _)) hcard hpw
      (fun y hy ↦ (Finset.mem_filter.mp hy).2)
    unfold wsrSearch; simp only [hfeas, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases avail with
    | nil => simp at hcard
    | cons h rest =>
      rcases List.pairwise_cons.mp hpw with ⟨hh_gt, hrest_pw⟩
      by_cases hhR : h ∈ R
      · set halfH := if (h % 2).beq 0 then h / 2 else 0
        set rest1 := filterAvail (2 * h) halfH chosen rest
        have hsub1 := filterAvail_sublist (2 * h) halfH rest chosen
        have hkeep : ∀ y ∈ R, y ∈ rest → y ∈ rest1 := fun y hyR hyr ↦
          mem_filterAvail hyr
            (fun hEq ↦ by
              dsimp only [halfH] at hEq; split_ifs at hEq with hev
              · exact hwsr.ne_two_mul hhR hyR (by rw [Nat.beq_eq] at hev; omega)
              · exact absurd hEq (by have := hwsr.one_le hyR; omega))
            (fun x hxcs hadd ↦ by
              have := hgt x hxcs h List.mem_cons_self
              have := hwsr.threeAPFree hyR hhR (hchR x hxcs) (by omega); omega)
        have hfilt : R.filter (· ∈ rest1) = (R.filter (· ∈ h :: rest)).erase h := by
          ext y; simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons]
          exact ⟨fun ⟨hyR, hy1⟩ ↦ ⟨(hh_gt y (hsub1.subset hy1)).ne, hyR, Or.inr (hsub1.subset hy1)⟩,
            fun ⟨hne, hyR, hyhr⟩ ↦ ⟨hyR, hkeep y hyR (hyhr.resolve_left hne)⟩⟩
        obtain ⟨l, hl, hEq⟩ := wsrSearch_sound hwsr fuel bs (h :: chosen) rest1 heb.2
          (hsub1.length_le.trans (by simpa using hlen)) (hrest_pw.sublist hsub1)
          (fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hhR) (hchR x))
          (fun x hx y hy ↦ (List.mem_cons.mp hx).elim
            (fun hEq ↦ hEq ▸ hh_gt y (hsub1.subset hy))
            (fun hxc ↦ hgt x hxc y (List.mem_cons_of_mem h (hsub1.subset hy))))
          (fun z hzR ↦ (hcov z hzR).elim (fun hzc ↦ Or.inl (List.mem_cons_of_mem h hzc))
            fun hza ↦ (List.mem_cons.mp hza).elim (fun hEq ↦ Or.inl (hEq ▸ List.mem_cons_self))
              (fun hzr ↦ Or.inr (hkeep z hzR hzr)))
          (by rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hhR, List.mem_cons_self⟩),
                  hcard]; simp)
        exact ⟨l, List.mem_append_left _ hl, hEq⟩
      · have hcard' : (R.filter (· ∈ rest)).card = (b :: bs).length := by
          rw [← hcard]; congr 1; ext y; simp only [Finset.mem_filter, List.mem_cons]
          exact ⟨fun ⟨hy, hyr⟩ ↦ ⟨hy, Or.inr hyr⟩,
            fun ⟨hy, hyhr⟩ ↦ ⟨hy, hyhr.resolve_left (fun hEq ↦ hhR (hEq ▸ hy))⟩⟩
        obtain ⟨l, hl, hEq⟩ := wsrSearch_sound hwsr fuel (b :: bs) chosen rest heb
          (by simpa using hlen) hrest_pw hchR
          (fun x hx y hy ↦ hgt x hx y (List.mem_cons_of_mem h hy))
          (fun z hzR ↦ (hcov z hzR).imp id fun hza ↦
            (List.mem_cons.mp hza).elim (fun hEq ↦ absurd (hEq ▸ hzR) hhR) id) hcard'
        exact ⟨l, List.mem_append_right _ hl, hEq⟩

private def descRange : ℕ → List ℕ
  | 0 => []
  | k + 1 => (k + 1) :: descRange k

private lemma mem_descRange (k x : ℕ) : x ∈ descRange k ↔ 1 ≤ x ∧ x ≤ k := by
  induction k with
  | zero => simp [descRange]; omega
  | succ k ih => simp only [descRange, List.mem_cons, ih]; omega

private lemma pairwise_descRange (k : ℕ) : (descRange k).Pairwise (· > ·) := by
  induction k with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    exact List.pairwise_cons.mpr ⟨fun y hy ↦ by have := (mem_descRange k y).mp hy; omega, ih⟩

private lemma length_descRange (k : ℕ) : (descRange k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [descRange, ih]

private def availTop (M : ℕ) : List ℕ :=
  if (M % 2).beq 0 then (descRange (M - 1)).filter (fun x ↦ !(x.beq (M / 2))) else descRange (M - 1)

private def checkEnum (ebs : List ℕ) (n M d mi1 mi2 : ℕ) : Bool :=
  let ls := wsrSearch (M - 1) ebs [M] (availTop M)
  !ls.isEmpty && (ls.length == d) && decide ls.Nodup &&
  ls.all (fun xs ↦ (xs.length == n) && isWsrList M xs &&
    decide (mi1 ≤ xs.headD 0) && decide (xs.headD 0 ≤ mi2)) &&
  ls.any (fun xs ↦ xs.headD 0 == mi1) && ls.any (fun xs ↦ xs.headD 0 == mi2)

private lemma le_minWellSpacedMax_of_search (ebs : List ℕ) {n M : ℕ}
    (hlen : ebs.length = n) (heb : BoundsValid ebs)
    (hlb : (wsrSearch (M - 1) ebs [] (descRange (M - 1))).isEmpty = true) :
    M ≤ minWellSpacedMax n := by
  rw [List.isEmpty_iff] at hlb
  by_contra hlt
  obtain ⟨R, hwsr, hcard, hmax⟩ :=
    minWellSpacedMax_le_iff.mp (show minWellSpacedMax n ≤ M - 1 by omega)
  obtain ⟨l, hl, _⟩ := wsrSearch_sound hwsr (M - 1) ebs [] (descRange (M - 1)) heb
    (length_descRange (M - 1)).le (pairwise_descRange (M - 1))
    (fun _ hx ↦ by cases hx) (fun _ hx ↦ by cases hx)
    (fun z hz ↦ Or.inr ((mem_descRange _ _).mpr ⟨hwsr.one_le hz, hmax z hz⟩))
    (by rw [Finset.filter_true_of_mem fun z hz ↦
          (mem_descRange _ _).mpr ⟨hwsr.one_le hz, hmax z hz⟩, hcard, hlen])
  rw [hlb] at hl; cases hl

private lemma tableRow_of_enum {ebs : List ℕ} {n M d mi1 mi2 : ℕ}
    (hn : 1 ≤ n) (hM1 : 1 ≤ M) (helen : ebs.length = n - 1) (heb : BoundsValid ebs)
    (hge : M ≤ minWellSpacedMax n) (h : checkEnum ebs n M d mi1 mi2 = true) :
    minWellSpacedMax n = M ∧ distinctMinWellSpacedCount n = d ∧
      minElemMinWellSpaced n = mi1 ∧ maxMinElemMinWellSpaced n = mi2 := by
  simp only [checkEnum, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  set ls := wsrSearch (M - 1) ebs [M] (availTop M)
  rcases h with ⟨⟨⟨⟨⟨hne, hlen⟩, hnodup⟩, hall⟩, ⟨l1, hl1, hl1_eq⟩⟩, ⟨l2, hl2, hl2_eq⟩⟩
  have hE : minWellSpacedMax n = M := le_antisymm
    (by have := minWellSpacedMax_le_of_isWsrList (hall l1 hl1).1.1.2
        rwa [(hall l1 hl1).1.1.1] at this) hge
  have hrows : minWellSpacedRows n = (ls.map List.toFinset).toFinset := by
    ext R; simp only [mem_minWellSpacedRows, hE, List.mem_toFinset, List.mem_map]
    refine ⟨fun ⟨hwsr, hcard, hmax⟩ ↦ ?_, fun ⟨l, hl, hEq⟩ ↦ hEq ▸ ?_⟩
    · have hM_mem : M ∈ R := hE ▸ minWellSpacedMax_mem_of_mem_minWellSpacedRows hn
        (mem_minWellSpacedRows.mpr ⟨hwsr, hcard, hE.symm ▸ hmax⟩)
      have hsubM : (availTop M).Sublist (descRange (M - 1)) := by
        unfold availTop; split_ifs <;> [exact List.filter_sublist; exact List.Sublist.refl _]
      have hmemM : ∀ z ∈ R, z ≠ M → z ∈ availTop M := fun z hz hneM ↦ by
        have hdr := (mem_descRange (M - 1) z).mpr ⟨hwsr.one_le hz, by have := hmax z hz; omega⟩
        unfold availTop; split_ifs with hev
        · refine List.mem_filter.mpr ⟨hdr, ?_⟩
          rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq]
          intro hEq; exact hwsr.ne_two_mul hM_mem hz (by rw [Nat.beq_eq] at hev; omega)
        · exact hdr
      have hfilt : R.filter (· ∈ availTop M) = R.erase M := by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hz, hza⟩ ↦ ⟨by have := (mem_descRange _ _).mp (hsubM.subset hza); omega, hz⟩,
          fun ⟨hneM, hz⟩ ↦ ⟨hz, hmemM z hz hneM⟩⟩
      exact wsrSearch_sound hwsr (M - 1) ebs [M] (availTop M) heb
        (hsubM.length_le.trans (length_descRange (M - 1)).le)
        ((pairwise_descRange (M - 1)).sublist hsubM)
        (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hM_mem)
        (fun x hx y hy ↦ by
          rw [List.mem_singleton.mp hx]; have := (mem_descRange _ _).mp (hsubM.subset hy); omega)
        (fun z hz ↦ if hEq : z = M then Or.inl (List.mem_singleton.mpr hEq)
                    else Or.inr (hmemM z hz hEq))
        (by rw [hfilt, Finset.card_erase_of_mem hM_mem, hcard, helen])
    · obtain ⟨hw, hc, hx, _⟩ := isWsrList_spec (hall l hl).1.1.2
      exact ⟨hw, hc.trans (hall l hl).1.1.1, hx⟩
  have hD : distinctMinWellSpacedCount n = d := by
    rw [distinctMinWellSpacedCount_def, hrows, List.toFinset_card_of_nodup, List.length_map, hlen]
    refine hnodup.map_on fun a ha b hb hEq ↦
      List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd h1 (lt_asymm h2))
        (isWsrList_spec (hall a ha).1.1.2).2.2.2 (isWsrList_spec (hall b hb).1.1.2).2.2.2
        ((List.perm_ext_iff_of_nodup ((isWsrList_spec (hall a ha).1.1.2).2.2.2.imp ne_of_lt)
          ((isWsrList_spec (hall b hb).1.1.2).2.2.2.imp ne_of_lt)).mpr fun x ↦ by
            simpa [List.mem_toFinset] using Finset.ext_iff.mp hEq x)
  have hmin : ∀ l ∈ ls, ∃ hne : l.toFinset.Nonempty, l.toFinset.min' hne = l.headD 0 :=
    fun l hl ↦ by
    obtain ⟨_, _, _, hpw⟩ := isWsrList_spec (hall l hl).1.1.2; have hln := (hall l hl).1.1.1
    cases l with
    | nil => simp at hln; omega
    | cons a t =>
      refine ⟨⟨a, by simp⟩, le_antisymm (Finset.min'_le _ a (by simp))
        (Finset.le_min' _ _ _ fun x hx ↦ ?_)⟩
      exact (List.mem_cons.mp (List.mem_toFinset.mp hx)).elim (· ▸ le_rfl)
        (fun hxt ↦ (List.rel_of_pairwise_cons hpw hxt).le)
  have hMi1 : minElemMinWellSpaced n = mi1 := by
    obtain ⟨hne1, hmin1⟩ := hmin l1 hl1
    have hl1_mem : l1.toFinset ∈ minWellSpacedRows n := by
      rw [hrows, List.mem_toFinset, List.mem_map]; exact ⟨l1, hl1, rfl⟩
    have hneU : ((minWellSpacedRows n).biUnion id).Nonempty :=
      ⟨_, Finset.mem_biUnion.mpr ⟨l1.toFinset, hl1_mem, Finset.min'_mem _ hne1⟩⟩
    rw [minElemMinWellSpaced_def]; simp only [hneU, ↓reduceDIte]
    refine le_antisymm (hl1_eq ▸ hmin1 ▸ Finset.min'_le _ _
        (Finset.mem_biUnion.mpr ⟨l1.toFinset, hl1_mem, Finset.min'_mem _ hne1⟩))
      (Finset.le_min' _ _ _ fun x hx ↦ ?_)
    rcases Finset.mem_biUnion.mp hx with ⟨R, hR, hxR⟩
    rw [hrows, List.mem_toFinset, List.mem_map] at hR; rcases hR with ⟨l, hl, rfl⟩
    obtain ⟨_, hl_min⟩ := hmin l hl
    exact (hall l hl).1.2.trans (hl_min ▸ Finset.min'_le _ x hxR)
  have hMi2 : maxMinElemMinWellSpaced n = mi2 := by
    obtain ⟨hne2, hmin2⟩ := hmin l2 hl2; rw [maxMinElemMinWellSpaced_def]
    refine le_antisymm (Finset.sup_le fun R hR ↦ ?_) ?_
    · rw [hrows, List.mem_toFinset, List.mem_map] at hR; rcases hR with ⟨l, hl, rfl⟩
      obtain ⟨hne, hl_min⟩ := hmin l hl; simp only [hne, ↓reduceDIte, hl_min]; exact (hall l hl).2
    · rw [← hl2_eq, ← hmin2]
      have hl2_mem : l2.toFinset ∈ minWellSpacedRows n := by
        rw [hrows, List.mem_toFinset, List.mem_map]; exact ⟨l2, hl2, rfl⟩
      simpa [hne2] using Finset.le_sup
        (f := fun S : Finset ℕ ↦ if hS : S.Nonempty then S.min' hS else 0) hl2_mem
  exact ⟨hE, hD, hMi1, hMi2⟩

/-! ### 4. Exact Table Values (`8 ≤ n ≤ 15`), `J(n)` (`7 ≤ n ≤ 14`), and Upper Bounds -/

private lemma bv7 : BoundsValid [13, 12, 10, 8, 4, 3, 1] := by simp [BoundsValid]

private lemma row8 : minWellSpacedMax 8 = 19 ∧ distinctMinWellSpacedCount 8 = 2 ∧
    minElemMinWellSpaced 8 = 1 ∧ maxMinElemMinWellSpaced 8 = 2 :=
  tableRow_of_enum (by decide) (by decide) rfl bv7
    (le_minWellSpacedMax_of_search (0 :: [13, 12, 10, 8, 4, 3, 1]) rfl
      ⟨Nat.zero_le _, bv7⟩ (by decide)) (by decide)
@[simp, grind =] theorem minWellSpacedMax_eight : minWellSpacedMax 8 = 19 := row8.1
@[simp, grind =] theorem distinctMinWellSpacedCount_eight :
    distinctMinWellSpacedCount 8 = 2 := row8.2.1
@[simp, grind =] theorem minElemMinWellSpaced_eight : minElemMinWellSpaced 8 = 1 := row8.2.2.1
@[simp, grind =] theorem maxMinElemMinWellSpaced_eight : maxMinElemMinWellSpaced 8 = 2 := row8.2.2.2

private lemma bv8 : BoundsValid [19, 13, 12, 10, 8, 4, 3, 1] := ⟨by simp, bv7⟩

private lemma row9 : minWellSpacedMax 9 = 23 ∧ distinctMinWellSpacedCount 9 = 2 ∧
    minElemMinWellSpaced 9 = 1 ∧ maxMinElemMinWellSpaced 9 = 1 :=
  tableRow_of_enum (by decide) (by decide) rfl bv8
    (le_minWellSpacedMax_of_search (0 :: [19, 13, 12, 10, 8, 4, 3, 1]) rfl
      ⟨Nat.zero_le _, bv8⟩ (by decide)) (by decide)
@[simp, grind =] theorem minWellSpacedMax_nine : minWellSpacedMax 9 = 23 := row9.1
@[simp, grind =] theorem distinctMinWellSpacedCount_nine :
    distinctMinWellSpacedCount 9 = 2 := row9.2.1
@[simp, grind =] theorem minElemMinWellSpaced_nine : minElemMinWellSpaced 9 = 1 := row9.2.2.1
@[simp, grind =] theorem maxMinElemMinWellSpaced_nine : maxMinElemMinWellSpaced 9 = 1 := row9.2.2.2

private lemma bv9 : BoundsValid [23, 19, 13, 12, 10, 8, 4, 3, 1] := ⟨by simp, bv8⟩

private lemma row10 : minWellSpacedMax 10 = 25 ∧ distinctMinWellSpacedCount 10 = 2 ∧
    minElemMinWellSpaced 10 = 1 ∧ maxMinElemMinWellSpaced 10 = 2 :=
  tableRow_of_enum (by decide) (by decide) rfl bv9
    (le_minWellSpacedMax_of_search (0 :: [23, 19, 13, 12, 10, 8, 4, 3, 1]) rfl
      ⟨Nat.zero_le _, bv9⟩ (by decide)) (by decide)
@[simp, grind =] theorem minWellSpacedMax_ten : minWellSpacedMax 10 = 25 := row10.1
@[simp, grind =] theorem distinctMinWellSpacedCount_ten :
    distinctMinWellSpacedCount 10 = 2 := row10.2.1
@[simp, grind =] theorem minElemMinWellSpaced_ten : minElemMinWellSpaced 10 = 1 := row10.2.2.1
@[simp, grind =] theorem maxMinElemMinWellSpaced_ten : maxMinElemMinWellSpaced 10 = 2 := row10.2.2.2

private lemma bv10 : BoundsValid [25, 23, 19, 13, 12, 10, 8, 4, 3, 1] := ⟨by simp, bv9⟩

private lemma row11 : minWellSpacedMax 11 = 29 ∧ distinctMinWellSpacedCount 11 = 1 ∧
    minElemMinWellSpaced 11 = 2 ∧ maxMinElemMinWellSpaced 11 = 2 :=
  tableRow_of_enum (by decide) (by decide) rfl bv10
    (le_minWellSpacedMax_of_search (0 :: [25, 23, 19, 13, 12, 10, 8, 4, 3, 1]) rfl
      ⟨Nat.zero_le _, bv10⟩ (by decide)) (by decide)
@[simp, grind =] theorem minWellSpacedMax_eleven : minWellSpacedMax 11 = 29 := row11.1
@[simp, grind =] theorem distinctMinWellSpacedCount_eleven :
    distinctMinWellSpacedCount 11 = 1 := row11.2.1
@[simp, grind =] theorem minElemMinWellSpaced_eleven : minElemMinWellSpaced 11 = 2 := row11.2.2.1
@[simp, grind =] theorem maxMinElemMinWellSpaced_eleven :
    maxMinElemMinWellSpaced 11 = 2 := row11.2.2.2

private lemma bv11 : BoundsValid [29, 25, 23, 19, 13, 12, 10, 8, 4, 3, 1] := ⟨by simp, bv10⟩

private lemma row12 : minWellSpacedMax 12 = 31 ∧ distinctMinWellSpacedCount 12 = 2 ∧
    minElemMinWellSpaced 12 = 1 ∧ maxMinElemMinWellSpaced 12 = 1 :=
  tableRow_of_enum (by decide) (by decide) rfl bv11
    (le_minWellSpacedMax_of_search (0 :: [29, 25, 23, 19, 13, 12, 10, 8, 4, 3, 1]) rfl
      ⟨Nat.zero_le _, bv11⟩ rfl) rfl
@[simp, grind =] theorem minWellSpacedMax_twelve : minWellSpacedMax 12 = 31 := row12.1
@[simp, grind =] theorem distinctMinWellSpacedCount_twelve :
    distinctMinWellSpacedCount 12 = 2 := row12.2.1
@[simp, grind =] theorem minElemMinWellSpaced_twelve : minElemMinWellSpaced 12 = 1 := row12.2.2.1
@[simp, grind =] theorem maxMinElemMinWellSpaced_twelve :
    maxMinElemMinWellSpaced 12 = 1 := row12.2.2.2

private lemma bv12 : BoundsValid [31, 29, 25, 23, 19, 13, 12, 10, 8, 4, 3, 1] := ⟨by simp, bv11⟩

private lemma row13 : minWellSpacedMax 13 = 35 ∧ distinctMinWellSpacedCount 13 = 2 ∧
    minElemMinWellSpaced 13 = 1 ∧ maxMinElemMinWellSpaced 13 = 1 :=
  tableRow_of_enum (by decide) (by decide) rfl bv12
    (le_minWellSpacedMax_of_search (0 :: [31, 29, 25, 23, 19, 13, 12, 10, 8, 4, 3, 1]) rfl
      ⟨Nat.zero_le _, bv12⟩ rfl) rfl
@[simp, grind =] theorem minWellSpacedMax_thirteen : minWellSpacedMax 13 = 35 := row13.1
@[simp, grind =] theorem distinctMinWellSpacedCount_thirteen :
    distinctMinWellSpacedCount 13 = 2 := row13.2.1
@[simp, grind =] theorem minElemMinWellSpaced_thirteen : minElemMinWellSpaced 13 = 1 := row13.2.2.1
@[simp, grind =] theorem maxMinElemMinWellSpaced_thirteen :
    maxMinElemMinWellSpaced 13 = 1 := row13.2.2.2

private lemma bv13 : BoundsValid [35, 31, 29, 25, 23, 19, 13, 12, 10, 8, 4, 3, 1] := ⟨by simp, bv12⟩

private lemma lb14 : 39 ≤ minWellSpacedMax 14 :=
  le_minWellSpacedMax_of_search (0 :: [35, 31, 29, 25, 23, 19, 13, 12, 10, 8, 4, 3, 1]) rfl
    ⟨Nat.zero_le _, bv13⟩ rfl

private lemma row14 : minWellSpacedMax 14 = 39 ∧ distinctMinWellSpacedCount 14 = 20 ∧
    minElemMinWellSpaced 14 = 1 ∧ maxMinElemMinWellSpaced 14 = 2 :=
  tableRow_of_enum (by decide) (by decide) rfl bv13 lb14 rfl
@[simp, grind =] theorem minWellSpacedMax_fourteen : minWellSpacedMax 14 = 39 := row14.1
@[simp, grind =] theorem distinctMinWellSpacedCount_fourteen :
    distinctMinWellSpacedCount 14 = 20 := row14.2.1
@[simp, grind =] theorem minElemMinWellSpaced_fourteen :
    minElemMinWellSpaced 14 = 1 := row14.2.2.1
@[simp, grind =] theorem maxMinElemMinWellSpaced_fourteen :
    maxMinElemMinWellSpaced 14 = 2 := row14.2.2.2

private lemma bv14 : BoundsValid [39, 35, 31, 29, 25, 23, 19, 13, 12, 10, 8, 4, 3, 1] :=
  ⟨by simp, bv13⟩

private lemma row15 : minWellSpacedMax 15 = 40 ∧ distinctMinWellSpacedCount 15 = 1 ∧
    minElemMinWellSpaced 15 = 1 ∧ maxMinElemMinWellSpaced 15 = 1 :=
  tableRow_of_enum (by decide) (by decide) rfl bv14
    (Nat.succ_le_of_lt (by simpa using minWellSpacedMax_lt_succ 14)) rfl
@[simp, grind =] theorem minWellSpacedMax_fifteen : minWellSpacedMax 15 = 40 := row15.1
@[simp, grind =] theorem distinctMinWellSpacedCount_fifteen :
    distinctMinWellSpacedCount 15 = 1 := row15.2.1
@[simp, grind =] theorem minElemMinWellSpaced_fifteen : minElemMinWellSpaced 15 = 1 := row15.2.2.1
@[simp, grind =] theorem maxMinElemMinWellSpaced_fifteen :
    maxMinElemMinWellSpaced 15 = 1 := row15.2.2.2

/-- Concrete witness for Question 6 at `n = 9`: `D(9) = 2 ≠ 1` and `Mi₁(9) = Mi₂(9) = 1`. -/
theorem witness_distinctNeOne_and_minElemEq_nine :
    distinctMinWellSpacedCount 9 ≠ 1 ∧ minElemMinWellSpaced 9 = maxMinElemMinWellSpaced 9 := by
  simp

/-- Concrete witness for Question 2 at `n = 11`: `Mi₁(11) = 2 > 1`. -/
theorem witness_one_lt_minElemMinWellSpaced_eleven : 1 < minElemMinWellSpaced 11 := by simp

/-- Concrete witness for Question 8 at `n = 14`: `J(14) = 1` (and `D(14) = 20`). -/
theorem witness_minWellSpacedDiff_fourteen :
    minWellSpacedDiff 14 = 1 ∧ distinctMinWellSpacedCount 14 = 20 := by
  simp [minWellSpacedDiff_apply]

theorem minWellSpacedDiff_seven : minWellSpacedDiff 7 = 6 := by simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_eight : minWellSpacedDiff 8 = 4 := by simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_nine : minWellSpacedDiff 9 = 2 := by simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_ten : minWellSpacedDiff 10 = 4 := by simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_eleven : minWellSpacedDiff 11 = 2 := by simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_twelve : minWellSpacedDiff 12 = 4 := by simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_thirteen : minWellSpacedDiff 13 = 4 := by simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_fourteen : minWellSpacedDiff 14 = 1 := by simp [minWellSpacedDiff_apply]

/-- Explicit 16-element well-spaced row witness showing `E(16) ≤ 50`. -/
theorem minWellSpacedMax_sixteen_le : minWellSpacedMax 16 ≤ 50 :=
  minWellSpacedMax_le_of_isWsrList (M := 50)
    (xs := [1, 4, 5, 11, 13, 14, 16, 20, 34, 37, 38, 41, 46, 47, 49, 50]) (by decide)

/-- Explicit 17-element well-spaced row witness showing `E(17) ≤ 53`. -/
theorem minWellSpacedMax_seventeen_le : minWellSpacedMax 17 ≤ 53 :=
  minWellSpacedMax_le_of_isWsrList (M := 53)
    (xs := [2, 3, 5, 11, 12, 15, 16, 23, 33, 37, 39, 40, 42, 48, 49, 52, 53]) (by decide)

/-- Explicit 18-element well-spaced row witness showing `E(18) ≤ 57`. -/
theorem minWellSpacedMax_eighteen_le : minWellSpacedMax 18 ≤ 57 :=
  minWellSpacedMax_le_of_isWsrList (M := 57)
    (xs := [4, 6, 7, 9, 15, 16, 19, 20, 27, 37, 41, 43, 44, 46, 52, 53, 56, 57]) (by decide)

/-- Explicit 19-element well-spaced row witness showing `E(19) ≤ 62`. -/
theorem minWellSpacedMax_nineteen_le : minWellSpacedMax 19 ≤ 62 :=
  minWellSpacedMax_le_of_isWsrList (M := 62)
    (xs := [2, 7, 8, 10, 15, 19, 21, 24, 25, 37, 39, 44, 45, 47, 52, 56, 58, 61, 62]) (by decide)

/-- Explicit 20-element well-spaced row witness showing `E(20) ≤ 70`. -/
theorem minWellSpacedMax_twenty_le : minWellSpacedMax 20 ≤ 70 :=
  minWellSpacedMax_le_of_isWsrList (M := 70)
    (xs := [2, 3, 7, 8, 17, 18, 22, 23, 25, 30, 40, 45, 49, 51, 54, 61, 64, 66, 69, 70]) (by decide)

/-! ### 5. Section 3 Worked Example: Square Lattice via Theorem 13 -/

/-- Direct application of Theorem 13 (`totalDiffChromaticNumber_le_minWellSpacedMax_sq_add_one`)
to the `4`-regular square lattice `Combinatorics.Grid.gridGraphZ2`: `χ_td(Ω_S) ≤ E(4^2 + 1)`. -/
theorem totalDiffChromaticNumber_gridGraphZ2_le_minWellSpacedMax_seventeen :
    totalDiffChromaticNumber Combinatorics.Grid.gridGraphZ2 ≤
      (minWellSpacedMax (4 ^ 2 + 1) : ℕ∞) := by
  have hΔ : emaxDegree Combinatorics.Grid.gridGraphZ2 = (4 : ℕ∞) :=
    emaxDegree_eq_of_isRegularOfDegree Combinatorics.Grid.isRegularOfDegree_gridGraphZ2
  have hlt : emaxDegree Combinatorics.Grid.gridGraphZ2 < ⊤ := hΔ ▸ ENat.natCast_lt_top 4
  simpa [hΔ] using totalDiffChromaticNumber_le_minWellSpacedMax_sq_add_one hlt

/-- Combining Theorem 13 with `E(17) ≤ 53` yields the worked example `χ_td(Ω_S) ≤ 53`. -/
theorem totalDiffChromaticNumber_gridGraphZ2_le_fiftyThree_via_thm13 :
    totalDiffChromaticNumber Combinatorics.Grid.gridGraphZ2 ≤ 53 :=
  totalDiffChromaticNumber_gridGraphZ2_le_minWellSpacedMax_seventeen.trans
    (Nat.cast_le.mpr (by simpa using minWellSpacedMax_seventeen_le))

end Papers.arxiv_2107_11706
