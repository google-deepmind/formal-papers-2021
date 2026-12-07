module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra Bhat, "A Game of Primes",
   arXiv:2111.01374 (v5), https://arxiv.org/abs/2111.01374. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01374.Dynamics
public import PaperLib.NumberTheory.Prime.PrimeTuples.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Concrete Examples, Conjectures 5.1–5.2, and Musical Encoding in the Game of Primes

This module formalizes Sections 2, 5, and 6 of Raghavendra N. Bhat's
"A Game of Primes" (`arXiv:2111.01374v5`):

- **Section 2 (`3 × 3` NGOPM Example)**: exact prime neighbor counts, Days `0–5` configurations,
  eventual period-`2` cycle (`state 5 = state 3`, `cyclePreperiod = 3`, `cyclePeriod = 2`,
  `activeCycleLength = 2`), and immortality of all four corner cells.
- **Section 5 (Prime-Mask Invariance & Conjecture 5.1)**: trajectory invariance under
  prime-preserving grid substitutions (`state_eq_of_prime_iff`, `state_eq_of_dim_eq_of_prime_iff`),
  equivalence of the `5 × 5` grids starting at `51, 261, 1281, 14541, 75981` with explicit Days
  `0–3`, the canonical formulation `Conjecture5_1`, and two conditional proofs from
  `PrimeTuples.PrimeKTuplesConjecture` (fixed `gap = 1` for admissible prime masks, and full
  `Conjecture5_1` for arbitrary GOPM grids via Chinese Remainder Theorem composite forcing).
- **Section 5 (Conjecture 5.2 & Non-Monotonicity)**: exact active cycle lengths and cycle periods
  for `ngopm n` (`n ∈ {1, 2, 3, 4, 5, 7}`) and proofs that neither `activeCycleLength` nor
  `cyclePeriod` is `Monotone` or `Antitone` in `n`.
- **Section 6 (A Musical Game of Primes)**: excited-cell count `GopmGrid.excitedCount`, the seven
  solfège notes `MusicalNote` (`Do, Re, Mi, Fa, So, La, Ti`) via modulo-`7` residue `ofMod7` and
  fundamental frequencies `240, 270, 288, 320, 360, 405, 432` Hz, the `17 ↦ Fa` and `28 ↦ Do`
  examples, and the `Fa, Ti, La, Re, La` trajectory of `ngopm 3` settling into the `Re–La`
  period-`2` cycle for `t ≥ 3`.

All declarations use only standard Lean axioms.

## Source correspondence

- `main.tex`:
  - Section 2 (`A GOPM Example`, lines 69–152).
  - Section 5 (`Conjectures`, lines 270–450, Conjectures 5.1 and 5.2).
  - Section 6 (`A Musical Game of Primes`, lines 452–465).

## Formalization Notes

None.
-/

public section

open PaperLib

namespace Papers.arxiv_2111_01374

/-! ### Section 2: `3 × 3` NGOPM Evolution and Corner Immortality -/

/-- Exact prime neighbor count for every cell of the `3 × 3` NGOPM grid (Section 2, lines 70–72):
the cells `(0,0)=1, (0,1)=2, (0,2)=3, (1,0)=6, (1,1)=5, (1,2)=4, (2,0)=7, (2,1)=8, (2,2)=9` have
`2, 2, 2, 3, 3, 3, 1, 2, 1` prime neighbors respectively. -/
theorem ngopm_three_primeNeighborCount (c : Fin 3 × Fin 3) :
    (ngopm 3).primeNeighborCount c =
      match c with
      | (0, 0) => 2
      | (0, 1) => 2
      | (0, 2) => 2
      | (1, 0) => 3
      | (1, 1) => 3
      | (1, 2) => 3
      | (2, 0) => 1
      | (2, 1) => 2
      | (2, 2) => 1 := by
  rw [← maskPrimeNeighborCount_eq_primeNeighborCount (ngopm 3) c]
  fin_cases c <;> decide

/-- In `ngopm 3`, the only cells with at least three prime neighbors are the middle row
`(1,0) = 6`, `(1,1) = 5`, and `(1,2) = 4` (Section 2, line 72). -/
theorem ngopm_three_three_le_primeNeighborCount_iff (c : Fin 3 × Fin 3) :
    3 ≤ (ngopm 3).primeNeighborCount c ↔ c = (1, 0) ∨ c = (1, 1) ∨ c = (1, 2) := by
  rw [ngopm_three_primeNeighborCount]
  fin_cases c <;> decide

/-- Day `1` state of `ngopm 3`: only `{6, 5, 4}` (`(1,0), (1,1), (1,2)`) are excited
(Section 2, lines 86–98). -/
def ngopmThreeDay1 : GridState 3
  | (1, 0) | (1, 1) | (1, 2) => true
  | _ => false

/-- Day `2` state of `ngopm 3`: `{1, 2, 3, 6, 4, 8}` are excited while `{5, 7, 9}` are dormant
(Section 2, lines 99–111). -/
def ngopmThreeDay2 : GridState 3
  | (0, 0) | (0, 1) | (0, 2) | (1, 0) | (1, 2) | (2, 1) => true
  | _ => false

/-- Day `3` state of `ngopm 3`: the four corners `{1, 3, 7, 9}` and center `{5}` are excited
(Section 2, lines 112–124). -/
def ngopmThreeDay3 : GridState 3
  | (0, 0) | (0, 2) | (1, 1) | (2, 0) | (2, 2) => true
  | _ => false

/-- Day `4` state of `ngopm 3`: all eight boundary cells `{1, 2, 3, 6, 4, 7, 8, 9}` are excited
and center `{5}` is dormant (Section 2, lines 126–138). -/
def ngopmThreeDay4 : GridState 3
  | (1, 1) => false
  | _ => true

/-- Day `0` of `ngopm 3` has all cells dormant (Section 2, lines 73–85). -/
theorem ngopm_three_state_zero : (ngopm 3).state 0 = initialState 3 :=
  (ngopm 3).state_zero

/-- Day `1` of `ngopm 3` equals `ngopmThreeDay1` (Section 2, lines 86–98). -/
theorem ngopm_three_state_one : (ngopm 3).state 1 = ngopmThreeDay1 := by
  rw [← maskToGridState_gridStateMask]
  funext c
  fin_cases c <;> decide

/-- Day `2` of `ngopm 3` equals `ngopmThreeDay2` (Section 2, lines 99–111). -/
theorem ngopm_three_state_two : (ngopm 3).state 2 = ngopmThreeDay2 := by
  rw [← maskToGridState_gridStateMask]
  funext c
  fin_cases c <;> decide

/-- Day `3` of `ngopm 3` equals `ngopmThreeDay3` (Section 2, lines 112–124). -/
theorem ngopm_three_state_three : (ngopm 3).state 3 = ngopmThreeDay3 := by
  rw [← maskToGridState_gridStateMask]
  funext c
  fin_cases c <;> decide

/-- Day `4` of `ngopm 3` equals `ngopmThreeDay4` (Section 2, lines 126–138). -/
theorem ngopm_three_state_four : (ngopm 3).state 4 = ngopmThreeDay4 := by
  rw [← maskToGridState_gridStateMask]
  funext c
  fin_cases c <;> decide

/-- Day `5` of `ngopm 3` equals `ngopmThreeDay3` (Section 2, lines 140–152). -/
theorem ngopm_three_state_five : (ngopm 3).state 5 = ngopmThreeDay3 := by
  rw [← maskToGridState_gridStateMask]
  funext c
  fin_cases c <;> decide

/-- In `ngopm 3`, Day `5` coincides with Day `3` (Section 2, line 151). -/
theorem ngopm_three_state_five_eq_three : (ngopm 3).state 5 = (ngopm 3).state 3 :=
  ngopm_three_state_five.trans ngopm_three_state_three.symm

/-- The minimal cycle period of `ngopm 3` is `2` (Section 2, line 151; Section 5, line 418). -/
theorem ngopm_three_cyclePeriod : (ngopm 3).cyclePeriod = 2 := by
  refine (ngopm 3).cyclePeriod_eq_of_first_repeat (t₀ := 3) (t₁ := 5) (by decide)
    ngopm_three_state_five_eq_three.symm fun k hk1 hk2 heq ↦ ?_
  have hk : k = 1 := by omega
  subst hk
  have hc := congrFun heq (⟨1, by decide⟩, ⟨1, by decide⟩)
  rw [ngopm_three_state_four, ngopm_three_state_three] at hc
  cases hc

/-- The active cycle length of `ngopm 3` is `2` (Section 5, line 418). -/
theorem ngopm_three_activeCycleLength : (ngopm 3).activeCycleLength = 2 := by
  have hne : (ngopm 3).state 1 ≠ initialState 3 := by
    intro h
    have hc := congrFun h (⟨1, by decide⟩, ⟨1, by decide⟩)
    rw [ngopm_three_state_one] at hc
    cases hc.trans (initialState_apply 3 _)
  rw [(ngopm 3).activeCycleLength_eq_cyclePeriod_of_ne hne, ngopm_three_cyclePeriod]

/-- The cycle preperiod of `ngopm 3` is `3`: Days `3` and `4` repeat indefinitely starting at
Day `3`, and no earlier day is periodic of period `2` (Section 2, line 151; Section 6, line 456). -/
theorem ngopm_three_cyclePreperiod : (ngopm 3).cyclePreperiod = 3 := by
  classical
  rw [GopmGrid.cyclePreperiod_def, Nat.find_eq_iff]
  refine ⟨?_, fun m hm hper ↦ ?_⟩
  · rw [ngopm_three_cyclePeriod]
    exact GopmGrid.IsEventuallyPeriodicFrom.of_state_eq (by decide) ngopm_three_state_five_eq_three
  · rw [GopmGrid.isEventuallyPeriodicFrom_iff, ngopm_three_cyclePeriod] at hper
    have hstep := hper.2 m (le_refl m)
    have hm3 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm3 with rfl | rfl | rfl
    · have hc := congrFun hstep (⟨0, by decide⟩, ⟨0, by decide⟩)
      rw [zero_add, ngopm_three_state_two, ngopm_three_state_zero] at hc
      cases hc.trans (initialState_apply 3 _)
    · have hc := congrFun hstep (⟨0, by decide⟩, ⟨0, by decide⟩)
      rw [ngopm_three_state_three, ngopm_three_state_one] at hc
      cases hc
    · have hc := congrFun hstep (⟨2, by decide⟩, ⟨0, by decide⟩)
      rw [ngopm_three_state_four, ngopm_three_state_two] at hc
      cases hc

/-- Every corner cell of `ngopm 3` is immortal (Section 2, line 123; Section 4, Theorem 4.3). -/
theorem ngopm_three_corner_immortal {c : Fin 3 × Fin 3} (hc : IsCornerCell 3 c) :
    (ngopm 3).IsImmortal c := by
  refine theorem_4_3_corner_immortal (ngopm 3) hc ?_
  rw [ngopm_three_primeNeighborCount]
  fin_cases c <;> simp_all

/-! ### Section 5: Prime-Mask Invariance and `5 × 5` Equivalences -/

/-- Reindexes a cell coordinate `(r, c)` across an equality of grid dimensions `m = n`. -/
def castGridCell {m n : ℕ} (h : m = n) (c : Fin m × Fin m) : Fin n × Fin n :=
  (⟨c.1.val, h ▸ c.1.isLt⟩, ⟨c.2.val, h ▸ c.2.isLt⟩)

private lemma mem_mooreNeighbors_castGridCell_iff {m n : ℕ} (h : m = n)
    (c q : Fin m × Fin m) :
    castGridCell h q ∈ mooreNeighbors n (castGridCell h c) ↔ q ∈ mooreNeighbors m c := by
  simp only [mem_mooreNeighbors_iff, castGridCell]
  simp only [ne_eq, Prod.ext_iff, Fin.ext_iff]

/-- **Prime-Mask Trajectory Invariance (General Dimensions)**: if two GOPM grids `G₁` and `G₂` have
equal dimension `hdim : G₁.dim = G₂.dim` and prime entries at the exact same grid positions, then
they evolve identically on every day `t` (Section 5, lines 273–277). -/
theorem state_eq_of_prime_iff {G₁ G₂ : GopmGrid} (hdim : G₁.dim = G₂.dim)
    (hp : ∀ c : Fin G₁.dim × Fin G₁.dim,
      (G₁.val c).Prime ↔ (G₂.val (castGridCell hdim c)).Prime)
    (t : ℕ) (c : Fin G₁.dim × Fin G₁.dim) :
    G₁.state t c = G₂.state t (castGridCell hdim c) := by
  induction t generalizing c with
  | zero =>
    rw [G₁.state_zero, G₂.state_zero, initialState_apply, initialState_apply]
  | succ t ih =>
    have henab : G₁.enablerCount (G₁.state t) c =
        G₂.enablerCount (G₂.state t) (castGridCell hdim c) := by
      rw [G₁.enablerCount_def, G₂.enablerCount_def]
      refine Finset.card_bij (fun q _ ↦ castGridCell hdim q) ?_ ?_ ?_
      · intro q hq
        rw [G₁.mem_enablerNeighbors_iff] at hq
        rw [G₂.mem_enablerNeighbors_iff, mem_mooreNeighbors_castGridCell_iff, ← hp q, ← ih q]
        exact hq
      · intro q₁ _ q₂ _ hq
        simp only [castGridCell, Prod.ext_iff, Fin.ext_iff] at hq
        exact Prod.ext (Fin.ext hq.1) (Fin.ext hq.2)
      · intro q' hq'
        let q : Fin G₁.dim × Fin G₁.dim :=
          (⟨q'.1.val, Nat.lt_of_lt_of_eq q'.1.isLt hdim.symm⟩,
           ⟨q'.2.val, Nat.lt_of_lt_of_eq q'.2.isLt hdim.symm⟩)
        have hcast : castGridCell hdim q = q' := by
          simp [castGridCell, q]
        refine ⟨q, ?_, hcast⟩
        rw [G₂.mem_enablerNeighbors_iff, ← hcast, mem_mooreNeighbors_castGridCell_iff,
          ← hp q, ← ih q] at hq'
        exact (G₁.mem_enablerNeighbors_iff (G₁.state t) c q).mpr hq'
    rw [G₁.state_succ, G₂.state_succ, G₁.step_apply, G₂.step_apply, ih c, henab]

/-- **Prime-Mask Trajectory & Cycle Invariance**: two GOPM grids of the same dimension `n` whose
entries are prime at the exact same cells share identical states on every day `t`, identical
`cyclePeriod`, and identical `activeCycleLength` (Section 5, lines 273–277). -/
theorem state_eq_of_dim_eq_of_prime_iff {n s₁ g₁ s₂ g₂ : ℕ}
    (hp : ∀ c : Fin n × Fin n,
      (({ dim := n, start := s₁, gap := g₁ } : GopmGrid).val c).Prime ↔
        (({ dim := n, start := s₂, gap := g₂ } : GopmGrid).val c).Prime) :
    (∀ t, ({ dim := n, start := s₁, gap := g₁ } : GopmGrid).state t =
        ({ dim := n, start := s₂, gap := g₂ } : GopmGrid).state t) ∧
      ({ dim := n, start := s₁, gap := g₁ } : GopmGrid).cyclePeriod =
        ({ dim := n, start := s₂, gap := g₂ } : GopmGrid).cyclePeriod ∧
      ({ dim := n, start := s₁, gap := g₁ } : GopmGrid).activeCycleLength =
        ({ dim := n, start := s₂, gap := g₂ } : GopmGrid).activeCycleLength := by
  let G₁ : GopmGrid := { dim := n, start := s₁, gap := g₁ }
  let G₂ : GopmGrid := { dim := n, start := s₂, gap := g₂ }
  have hstate : ∀ t, G₁.state t = G₂.state t := fun t ↦ by
    funext c
    have hcast : castGridCell (rfl : G₁.dim = G₂.dim) c = c := by cases c; rfl
    rw [← hcast]
    refine @state_eq_of_prime_iff G₁ G₂ rfl (fun q ↦ ?_) t c
    have hcastq : castGridCell (rfl : G₁.dim = G₂.dim) q = q := by cases q; rfl
    rw [hcastq]
    exact hp q
  have hper : G₁.cyclePeriod = G₂.cyclePeriod := by
    have htail_iff : ∀ p, G₁.HasPeriodicTail p ↔ G₂.HasPeriodicTail p := fun p ↦ by
      simp only [GopmGrid.hasPeriodicTail_iff, hstate]
    rw [GopmGrid.cyclePeriod_def, GopmGrid.cyclePeriod_def]
    congr 1
    funext p
    exact propext (htail_iff p)
  have hact : G₁.activeCycleLength = G₂.activeCycleLength := by
    rw [G₁.activeCycleLength_def, G₂.activeCycleLength_def, hstate 1, hper]
  exact ⟨hstate, hper, hact⟩

/-- A `5 × 5` GOPM grid starting at `s` with gap `1` (Section 5, lines 274–277). -/
@[expose] def fiveByFiveGrid (s : ℕ) : GopmGrid where
  dim := 5
  start := s
  gap := 1

private def fivePrimeOffsets : List ℕ := [2, 8, 10, 16, 20, 22]

private lemma fiveByFiveGrid_val_eq (s : ℕ) (c : Fin 5 × Fin 5) :
    (fiveByFiveGrid s).val c = s + snakeIndex 5 c := by
  rw [GopmGrid.val_def (fiveByFiveGrid s) c]
  simp [fiveByFiveGrid]

private lemma five_start_prime_offset_iff :
    ∀ s ∈ ([51, 261, 1281, 14541, 75981] : List ℕ), ∀ j < 25,
      (s + j).Prime ↔ j ∈ fivePrimeOffsets := by
  intro s hs j hj
  obtain ⟨jf, hj_eq⟩ : ∃ jf : Fin 25, j = jf.val := ⟨⟨j, hj⟩, rfl⟩
  rw [hj_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  fin_cases jf <;> rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    simp only [fivePrimeOffsets, List.mem_cons, List.not_mem_nil, or_false] <;> norm_num

/-- For every starting value `s ∈ {51, 261, 1281, 14541, 75981}`, the `5 × 5` grid
`fiveByFiveGrid s` has prime entries at cell `c` if and only if
`snakeIndex 5 c ∈ {2, 8, 10, 16, 20, 22}` (Section 5, lines 274–275). -/
theorem fiveByFiveGrid_prime_iff_snakeIndex {s : ℕ}
    (hs : s ∈ ([51, 261, 1281, 14541, 75981] : List ℕ)) (c : Fin 5 × Fin 5) :
    ((fiveByFiveGrid s).val c).Prime ↔ snakeIndex 5 c ∈ ([2, 8, 10, 16, 20, 22] : List ℕ) := by
  rw [fiveByFiveGrid_val_eq]
  exact five_start_prime_offset_iff s hs (snakeIndex 5 c) (snakeIndex_lt c)

/-- All five `5 × 5` grids starting at `51, 261, 1281, 14541, 75981` have identical states on
every day `t`, identical `cyclePeriod`, and identical `activeCycleLength`
(Section 5, lines 274–277). -/
theorem fiveByFiveGrid_equiv_fiftyOne {s : ℕ}
    (hs : s ∈ ([51, 261, 1281, 14541, 75981] : List ℕ)) :
    (∀ t, (fiveByFiveGrid s).state t = (fiveByFiveGrid 51).state t) ∧
      (fiveByFiveGrid s).cyclePeriod = (fiveByFiveGrid 51).cyclePeriod ∧
      (fiveByFiveGrid s).activeCycleLength = (fiveByFiveGrid 51).activeCycleLength := by
  refine state_eq_of_dim_eq_of_prime_iff fun c ↦ ?_
  have h1 := fiveByFiveGrid_prime_iff_snakeIndex hs c
  have h2 := fiveByFiveGrid_prime_iff_snakeIndex
    (by decide : (51 : ℕ) ∈ [51, 261, 1281, 14541, 75981]) c
  exact h1.trans h2.symm

/-- Day `1` state of `fiveByFiveGrid 51`: only cell `(3, 1)` (value `69`, or `279` in the `261`
grid) is excited (Section 5, lines 294–309 and 359–374). -/
def fiveGridDay1 : GridState 5
  | (3, 1) => true
  | _ => false

/-- Day `2` state of `fiveByFiveGrid 51`: cells `(2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (4, 1)`
are excited (Section 5, lines 310–325 and 375–390). -/
def fiveGridDay2 : GridState 5
  | (2, 1) | (2, 2) | (3, 0) | (3, 1) | (3, 2) | (4, 1) => true
  | _ => false

/-- Day `3` state of `fiveByFiveGrid 51`: cells
`(1, 0), (1, 1), (1, 2), (2, 0), (2, 3), (3, 3), (4, 0), (4, 2), (4, 3)` are excited
(Section 5, lines 326–342 and 391–407). -/
def fiveGridDay3 : GridState 5
  | (1, 0) | (1, 1) | (1, 2) | (2, 0) | (2, 3) | (3, 3) | (4, 0) | (4, 2) | (4, 3) => true
  | _ => false

/-- Explicit Days `0, 1, 2, 3` of `fiveByFiveGrid 51` match the tables in Section 5
(lines 278–342). -/
theorem fiveByFiveGrid_fiftyOne_days_zero_to_three :
    (fiveByFiveGrid 51).state 0 = initialState 5 ∧
      (fiveByFiveGrid 51).state 1 = fiveGridDay1 ∧
      (fiveByFiveGrid 51).state 2 = fiveGridDay2 ∧
      (fiveByFiveGrid 51).state 3 = fiveGridDay3 := by
  refine ⟨(fiveByFiveGrid 51).state_zero, ?_, ?_, ?_⟩ <;>
  · rw [← maskToGridState_gridStateMask]
    funext c
    fin_cases c <;> decide

/-- Explicit Days `0, 1, 2, 3` of `fiveByFiveGrid 261` coincide with those of `fiveByFiveGrid 51`
(Section 5, lines 343–407). -/
theorem fiveByFiveGrid_twoSixtyOne_days_zero_to_three :
    (fiveByFiveGrid 261).state 0 = initialState 5 ∧
      (fiveByFiveGrid 261).state 1 = fiveGridDay1 ∧
      (fiveByFiveGrid 261).state 2 = fiveGridDay2 ∧
      (fiveByFiveGrid 261).state 3 = fiveGridDay3 := by
  have heq := (fiveByFiveGrid_equiv_fiftyOne
    (by decide : (261 : ℕ) ∈ [51, 261, 1281, 14541, 75981])).1
  rw [heq 0, heq 1, heq 2, heq 3]
  exact fiveByFiveGrid_fiftyOne_days_zero_to_three

/-! ### Section 5: Conjecture 5.1 and Conditional Proofs from Prime $k$-Tuples -/

/-- **Conjecture 5.1** (Section 5, line 271): for every GOPM grid `G` exhibiting a non-trivial
excited-state pattern (`G.state 1 ≠ initialState G.dim`), there exist infinitely many starting
numbers `s : ℕ` (with some positive step `gap > 0`) whose `G.dim × G.dim` GOPM grid reproduces
the exact state evolution `G.state t` on every day `t`. -/
@[expose] def Conjecture5_1 : Prop :=
  ∀ G : GopmGrid, G.state 1 ≠ initialState G.dim →
    {s : ℕ | ∃ gap : ℕ, 0 < gap ∧
      ∀ t, ({ dim := G.dim, start := s, gap := gap } : GopmGrid).state t = G.state t}.Infinite

lemma conjecture5_1_def :
    Conjecture5_1 =
      (∀ G : GopmGrid, G.state 1 ≠ initialState G.dim →
        {s : ℕ | ∃ gap : ℕ, 0 < gap ∧
          ∀ t, ({ dim := G.dim, start := s, gap := gap } : GopmGrid).state t =
            G.state t}.Infinite) :=
  rfl

@[simp]
theorem conjecture5_1_iff :
    Conjecture5_1 ↔
      ∀ G : GopmGrid, G.state 1 ≠ initialState G.dim →
        {s : ℕ | ∃ gap : ℕ, 0 < gap ∧
          ∀ t, ({ dim := G.dim, start := s, gap := gap } : GopmGrid).state t =
            G.state t}.Infinite :=
  Iff.rfl

private lemma exists_distinct_primes_gt (B : ℕ) :
    ∀ k : ℕ, ∃ Q : List ℕ, Q.length = k ∧ Q.Nodup ∧ ∀ p ∈ Q, p.Prime ∧ B < p
  | 0 => ⟨[], rfl, List.nodup_nil, by simp⟩
  | k + 1 => by
    obtain ⟨Q', hlen, hnodup, hprop⟩ := exists_distinct_primes_gt B k
    let M : ℕ := max B (Q'.foldr max 0) + 1
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes M
    have hp_gt_B : B < p := by
      have : B < M := by omega
      exact lt_of_lt_of_le this hp_ge
    have hp_not_mem : p ∉ Q' := by
      intro hmem
      have hle_fold : ∀ L : List ℕ, ∀ x ∈ L, x ≤ L.foldr max 0 := by
        intro L
        induction L with
        | nil => intro x hx; cases hx
        | cons y L' ih =>
          intro x hx
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_max_left _ _
          · exact (ih x hx').trans (le_max_right _ _)
      have hle := hle_fold Q' p hmem
      omega
    refine ⟨p :: Q', by simp [hlen], List.nodup_cons.mpr ⟨hp_not_mem, hnodup⟩, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hp_prime, hp_gt_B⟩
    · exact hprop q hq'

private lemma not_prime_of_dvd_of_lt {p n : ℕ} (hp : p.Prime) (hdvd : p ∣ n) (hlt : p < n) :
    ¬ n.Prime := by
  intro hn
  rcases hn.eq_one_or_self_of_dvd p hdvd with h1 | hself
  · exact hp.ne_one h1
  · omega

private lemma prime_not_dvd_finset_prod {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ p) : ¬ p ∣ ∏ q ∈ S, q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact hp.not_dvd_one
  | insert a S' ha ih =>
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · obtain ⟨ha_prime, ha_ne⟩ := hS a (Finset.mem_insert_self a S')
      rcases ha_prime.eq_one_or_self_of_dvd p h1 with hone | heq
      · exact hp.ne_one hone
      · exact ha_ne heq.symm
    · exact ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)) h2

private lemma prime_not_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ p) → ¬ p ∣ L.prod
  | [], _ => by
    simp only [List.prod_nil]
    exact hp.not_dvd_one
  | a :: L', hL => by
    simp only [List.prod_cons]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · obtain ⟨ha_prime, ha_ne⟩ := hL a (List.mem_cons_self ..)
      rcases ha_prime.eq_one_or_self_of_dvd p h1 with hone | heq
      · exact hp.ne_one hone
      · exact ha_ne heq.symm
    · exact prime_not_dvd_list_prod hp L' (fun q hq ↦ hL q (List.mem_cons_of_mem a hq)) h2

private lemma exists_infinite_starts_of_prime_offsets
    (hPKT : PrimeTuples.PrimeKTuplesConjecture)
    {n gap : ℕ} (hgap : 0 < gap) {P : Finset ℕ} (hP_sub : P ⊆ Finset.range (n * n))
    (hP_adm : ∀ p : ℕ, p.Prime →
      ∃ r : ZMod p, ∀ j ∈ P, (r + (gap : ZMod p) * (j : ZMod p)) ≠ 0) :
    {s : ℕ | ∀ c : Fin n × Fin n,
      (({ dim := n, start := s, gap := gap } : GopmGrid).val c).Prime ↔
        snakeIndex n c ∈ P}.Infinite := by
  let N : ℕ := n * n
  let C : Finset ℕ := (Finset.range N) \ P
  let L : List ℕ := C.toList
  have hL_nodup : L.Nodup := Finset.nodup_toList C
  have hL_mem : ∀ j, j ∈ L ↔ j ∈ C := fun _ ↦ Finset.mem_toList
  let kC : ℕ := L.length
  obtain ⟨Q, hQ_len, hQ_nodup, hQ_prop⟩ := exists_distinct_primes_gt (max N gap) kC
  let q_fn : Fin kC → ℕ := fun idx ↦ Q[idx.val]'(by omega)
  let j_fn : Fin kC → ℕ := fun idx ↦ L[idx.val]
  have hq_prime : ∀ idx : Fin kC, (q_fn idx).Prime := fun idx ↦
    (hQ_prop (q_fn idx) (List.getElem_mem _)).1
  have hq_gt_N : ∀ idx : Fin kC, N < q_fn idx := fun idx ↦
    lt_of_le_of_lt (le_max_left N gap) (hQ_prop (q_fn idx) (List.getElem_mem _)).2
  have hq_gt_gap : ∀ idx : Fin kC, gap < q_fn idx := fun idx ↦
    lt_of_le_of_lt (le_max_right N gap) (hQ_prop (q_fn idx) (List.getElem_mem _)).2
  have hq_inj : Function.Injective q_fn := by
    intro i₁ i₂ h
    have heq := (List.Nodup.getElem_inj_iff hQ_nodup).mp h
    exact Fin.ext heq
  have hj_mem_C : ∀ idx : Fin kC, j_fn idx ∈ C := fun idx ↦
    (hL_mem (j_fn idx)).mp (List.getElem_mem _)
  let res : Fin kC → ℕ := fun idx ↦
    ((-(gap : ZMod (q_fn idx)) * (j_fn idx : ZMod (q_fn idx)))).val
  have hcop : (List.finRange kC).Pairwise (Function.onFun Nat.Coprime q_fn) := by
    rw [List.pairwise_iff_getElem]
    intro i₁ i₂ hi₁ hi₂ hlt
    simp only [List.getElem_finRange, Function.onFun]
    have hne_fin : (⟨i₁, by simpa using hi₁⟩ : Fin kC) ≠ ⟨i₂, by simpa using hi₂⟩ :=
      fun h ↦ by simp at h; omega
    exact (Nat.coprime_primes (hq_prime _) (hq_prime _)).mpr (fun h ↦ hne_fin (hq_inj h))
  let crt := Nat.chineseRemainderOfList res q_fn (List.finRange kC) hcop
  let s₀ : ℕ := crt.val
  let D : ℕ := ((List.finRange kC).map q_fn).prod
  have hD_pos : 0 < D := by
    apply List.prod_pos
    intro x hx
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨idx, rfl⟩ := hx
    exact (hq_prime idx).pos
  have hq_dvd_D : ∀ idx : Fin kC, q_fn idx ∣ D := fun idx ↦ by
    apply List.dvd_prod
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨idx, rfl⟩
  have hq_dvd_s₀ : ∀ idx : Fin kC, q_fn idx ∣ s₀ + gap * j_fn idx := by
    intro idx
    have hmod : s₀ ≡ res idx [MOD q_fn idx] := crt.property idx (List.mem_finRange idx)
    have : Fact (q_fn idx).Prime := ⟨hq_prime idx⟩
    rw [← ZMod.natCast_eq_zero_iff]
    have hcast : (s₀ : ZMod (q_fn idx)) = (res idx : ZMod (q_fn idx)) :=
      (ZMod.natCast_eq_natCast_iff s₀ (res idx) (q_fn idx)).mpr hmod
    simp only [Nat.cast_add, Nat.cast_mul, hcast, res, ZMod.natCast_zmod_val]
    ring
  let kP : ℕ := P.card
  let eP : Fin kP ≃ P := P.equivFin.symm
  let a : Fin kP → ℕ := fun _ ↦ D
  let b : Fin kP → ℤ := fun i ↦ ((s₀ + D + gap * (eP i).val : ℕ) : ℤ)
  have hadm : PrimeTuples.IsAdmissibleLinearTuple a b := by
    refine ⟨fun _ ↦ hD_pos, fun i₁ i₂ hij ↦ ?_, ?_⟩
    · simp only [Prod.mk.injEq, a, b, Nat.cast_inj] at hij
      have hmul : gap * (eP i₁).val = gap * (eP i₂).val := by omega
      have hval : (eP i₁).val = (eP i₂).val := Nat.eq_of_mul_eq_mul_left hgap hmul
      exact eP.injective (Subtype.ext hval)
    · rw [PrimeTuples.hasNoFixedPrimeDivisor_linearTuplePoly_iff_zmod]
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      by_cases hp_eq : ∃ idx : Fin kC, q_fn idx = p
      · obtain ⟨idx, hidx_p⟩ := hp_eq
        refine ⟨0, fun i ↦ ?_⟩
        have hD_zero : (D : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff D p).mpr (hidx_p ▸ hq_dvd_D idx)
        have hs₀_zero : ((s₀ + gap * j_fn idx : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr (hidx_p ▸ hq_dvd_s₀ idx)
        have hgap_ne : (gap : ZMod p) ≠ 0 := by
          intro h0
          rw [ZMod.natCast_eq_zero_iff] at h0
          exact Nat.not_lt_of_ge (Nat.le_of_dvd hgap h0) (hidx_p ▸ hq_gt_gap idx)
        have hj_ne : ((eP i).val : ZMod p) ≠ (j_fn idx : ZMod p) := by
          intro heq
          rw [ZMod.natCast_eq_natCast_iff'] at heq
          have hj1 : (eP i).val < p :=
            lt_trans (Finset.mem_range.mp (hP_sub (eP i).2)) (hidx_p ▸ hq_gt_N idx)
          have hj2 : j_fn idx < p :=
            lt_trans (Finset.mem_range.mp (Finset.mem_sdiff.mp (hj_mem_C idx)).1)
              (hidx_p ▸ hq_gt_N idx)
          rw [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at heq
          exact (Finset.mem_sdiff.mp (hj_mem_C idx)).2 (heq ▸ (eP i).2)
        have hdiff_ne :
            ((eP i).val : ZMod p) - (j_fn idx : ZMod p) ≠ 0 :=
          sub_ne_zero.mpr hj_ne
        have hprod_ne :
            (gap : ZMod p) * (((eP i).val : ZMod p) - (j_fn idx : ZMod p)) ≠ 0 :=
          mul_ne_zero hgap_ne hdiff_ne
        have hrew : (a i : ZMod p) * 0 + (b i : ZMod p) =
            ((s₀ + gap * j_fn idx : ℕ) : ZMod p) + (D : ZMod p) +
              (gap : ZMod p) * (((eP i).val : ZMod p) - (j_fn idx : ZMod p)) := by
          simp only [b, Int.cast_natCast]
          push_cast
          ring
        rw [hrew, hs₀_zero, hD_zero, zero_add, zero_add]
        exact hprod_ne
      · push Not at hp_eq
        have hD_not_dvd : ¬ p ∣ D := by
          refine prime_not_dvd_list_prod hp _ fun q hq ↦ ?_
          simp only [List.mem_map, List.mem_finRange, true_and] at hq
          obtain ⟨idx, rfl⟩ := hq
          exact ⟨hq_prime idx, hp_eq idx⟩
        have hD_ne : (D : ZMod p) ≠ 0 := by
          rwa [ne_eq, ZMod.natCast_eq_zero_iff]
        obtain ⟨r₀, hr₀⟩ := hP_adm p hp
        refine ⟨(D : ZMod p)⁻¹ * (r₀ - ((s₀ + D : ℕ) : ZMod p)), fun i ↦ ?_⟩
        have hinv : (D : ZMod p) * (D : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hD_ne
        have hrew : (a i : ZMod p) * ((D : ZMod p)⁻¹ * (r₀ - ((s₀ + D : ℕ) : ZMod p))) +
            (b i : ZMod p) = r₀ + (gap : ZMod p) * ((eP i).val : ZMod p) := by
          simp only [a, b, Int.cast_natCast]
          push_cast
          rw [← mul_assoc, hinv, one_mul]
          ring
        rw [hrew]
        exact hr₀ (eP i).val (eP i).2
  have hM_inf := PrimeTuples.PrimeKTuplesConjecture.infinite_of_isAdmissibleLinearTuple hPKT hadm
  let f : ℕ → ℕ := fun m ↦ s₀ + D * (m + 1)
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ h
    have hmul : D * (m₁ + 1) = D * (m₂ + 1) := by dsimp [f] at h; omega
    have hsucc := Nat.eq_of_mul_eq_mul_left hD_pos hmul
    omega
  refine (hM_inf.image (hf_inj.injOn)).mono ?_
  rintro s ⟨m, ⟨hm1, hm_prime⟩, rfl⟩ c
  have hlt_N : snakeIndex n c < N := snakeIndex_lt c
  constructor
  · intro hval
    by_contra hnotP
    have hmemC : snakeIndex n c ∈ C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt_N, hnotP⟩
    have hmemL : snakeIndex n c ∈ L := (hL_mem _).mpr hmemC
    obtain ⟨idx, hidx_lt, hidx⟩ := List.getElem_of_mem hmemL
    let idx' : Fin kC := ⟨idx, hidx_lt⟩
    have hj_eq : j_fn idx' = snakeIndex n c := hidx
    have hdvd_val : q_fn idx' ∣ ({ dim := n, start := f m, gap := gap } : GopmGrid).val c := by
      rw [GopmGrid.val_def, ← hj_eq]
      dsimp [f]
      have hrew : s₀ + D * (m + 1) + gap * j_fn idx' =
          (s₀ + gap * j_fn idx') + D * (m + 1) := by ring
      rw [hrew]
      exact dvd_add (hq_dvd_s₀ idx') (dvd_mul_of_dvd_left (hq_dvd_D idx') _)
    have hlt_val : q_fn idx' < ({ dim := n, start := f m, gap := gap } : GopmGrid).val c := by
      rw [GopmGrid.val_def]
      dsimp [f]
      have hle_D : q_fn idx' ≤ D := Nat.le_of_dvd hD_pos (hq_dvd_D idx')
      have h2D : 2 * D ≤ D * (m + 1) := by
        rw [Nat.mul_comm 2 D]
        exact Nat.mul_le_mul_left D (by omega)
      omega
    exact not_prime_of_dvd_of_lt (hq_prime idx') hdvd_val hlt_val hval
  · intro hmemP
    let i : Fin kP := eP.symm ⟨snakeIndex n c, hmemP⟩
    have hi_val : (eP i).val = snakeIndex n c := by simp [i]
    have hp_int := ((PrimeTuples.pos_and_prime_iff_pos_and_natAbs_prime _).mp (hm_prime i)).2
    have hcast_eq : (((a i : ℤ) * (m : ℤ) + b i).natAbs) =
        ({ dim := n, start := f m, gap := gap } : GopmGrid).val c := by
      have heqZ : (a i : ℤ) * (m : ℤ) + b i =
          ((({ dim := n, start := f m, gap := gap } : GopmGrid).val c : ℕ) : ℤ) := by
        rw [GopmGrid.val_def, ← hi_val]
        dsimp [a, b, f]
        ring
      rw [heqZ, Int.natAbs_natCast]
    rwa [hcast_eq] at hp_int

/-- **Conditional Reproduction with Fixed `gap = 1` (`PrimeKTuplesConjecture`)**: for any grid
dimension `n` and any prime-offset mask `P ⊆ Finset.range (n * n)` whose shifts `{X + j | j ∈ P}`
have no fixed prime divisor, `PrimeKTuplesConjecture` implies infinitely many starting numbers
`s : ℕ` for which `{ dim := n, start := s, gap := 1 }` has prime entries precisely at
`snakeIndex n c ∈ P` (Section 5, lines 273–275). -/
theorem PrimeKTuplesConjecture.infinite_unit_gap_starts_of_admissible_mask
    (hPKT : PrimeTuples.PrimeKTuplesConjecture) {n : ℕ} {P : Finset ℕ}
    (hP_sub : P ⊆ Finset.range (n * n))
    (hP_adm : ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ j ∈ P, (r + (j : ZMod p)) ≠ 0) :
    {s : ℕ | ∀ c : Fin n × Fin n,
      (({ dim := n, start := s, gap := 1 } : GopmGrid).val c).Prime ↔
        snakeIndex n c ∈ P}.Infinite := by
  refine exists_infinite_starts_of_prime_offsets hPKT Nat.zero_lt_one hP_sub fun p hp ↦ ?_
  obtain ⟨r, hr⟩ := hP_adm p hp
  refine ⟨r, fun j hj ↦ ?_⟩
  simpa using hr j hj

/-- **Conditional Reproduction of Unit-Gap Grids Beyond `dim ^ 2` (`PrimeKTuplesConjecture`)**:
for any GOPM grid `G` with `G.gap = 1` and `G.dim * G.dim < G.start` (such as the `5 × 5` grid
starting at `51` on `51..75`), `PrimeKTuplesConjecture` implies infinitely many starting numbers
`s : ℕ` whose unit-gap grid `{ dim := G.dim, start := s, gap := 1 }` reproduces `G.state t` on
every day `t` (Section 5, lines 274–275). -/
theorem PrimeKTuplesConjecture.infinite_unit_gap_reproduction_of_sq_lt_start
    (hPKT : PrimeTuples.PrimeKTuplesConjecture) (G : GopmGrid)
    (hgap : G.gap = 1) (hstart : G.dim * G.dim < G.start) :
    {s : ℕ | ∀ t, ({ dim := G.dim, start := s, gap := 1 } : GopmGrid).state t =
      G.state t}.Infinite := by
  let P : Finset ℕ := (Finset.univ.filter fun c : Fin G.dim × Fin G.dim ↦ (G.val c).Prime).image
    (snakeIndex G.dim)
  have hP_sub : P ⊆ Finset.range (G.dim * G.dim) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨c, _, rfl⟩
    exact Finset.mem_range.mpr (snakeIndex_lt c)
  have hP_iff : ∀ c : Fin G.dim × Fin G.dim, (G.val c).Prime ↔ snakeIndex G.dim c ∈ P := by
    intro c
    constructor
    · intro hp
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hp⟩, rfl⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨c', hc', hidx⟩
      have hcc : c' = c := snakeIndex_injective G.dim hidx
      subst hcc
      exact (Finset.mem_filter.mp hc').2
  have hP_adm : ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ j ∈ P, (r + (j : ZMod p)) ≠ 0 := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp_le : p ≤ G.dim * G.dim
    · refine ⟨(G.start : ZMod p), fun j hj ↦ ?_⟩
      rcases Finset.mem_image.mp hj with ⟨c, hc, rfl⟩
      have hc_prime : (G.val c).Prime := (Finset.mem_filter.mp hc).2
      rw [G.val_def, hgap, one_mul] at hc_prime
      have hgt_p : p < G.start + snakeIndex G.dim c := by omega
      intro h0
      have hcast : ((G.start + snakeIndex G.dim c : ℕ) : ZMod p) = 0 := by
        simpa [Nat.cast_add] using h0
      rw [ZMod.natCast_eq_zero_iff] at hcast
      exact not_prime_of_dvd_of_lt hp hcast hgt_p hc_prime
    · have hcard_lt : P.card < Fintype.card (ZMod p) := by
        rw [ZMod.card]
        have hle : P.card ≤ (Finset.range (G.dim * G.dim)).card := Finset.card_le_card hP_sub
        rw [Finset.card_range] at hle
        omega
      let Bad : Finset (ZMod p) := P.image (fun j : ℕ ↦ -(j : ZMod p))
      have hBad_card : Bad.card < (Finset.univ : Finset (ZMod p)).card :=
        lt_of_le_of_lt Finset.card_image_le (by simpa using hcard_lt)
      have hne_univ : Bad ≠ Finset.univ := fun h ↦ by simp [h] at hBad_card
      obtain ⟨r, hr⟩ := Finset.not_subset.mp
        (fun hsub ↦ hne_univ (Finset.eq_univ_iff_forall.mpr (fun x ↦ hsub (Finset.mem_univ x))))
      rcases hr with ⟨_, hr_not⟩
      refine ⟨r, fun j hj h0 ↦ hr_not ?_⟩
      refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
      exact (eq_neg_of_add_eq_zero_left h0).symm
  refine ((PrimeKTuplesConjecture.infinite_unit_gap_starts_of_admissible_mask
    hPKT hP_sub hP_adm).mono ?_)
  rintro s hs t
  refine (state_eq_of_dim_eq_of_prime_iff fun c ↦ ?_).1 t
  rw [hs c, ← hP_iff c]

/-- **Conditional Reproduction of `51..75` (`PrimeKTuplesConjecture`)**: under
`PrimeTuples.PrimeKTuplesConjecture`, there exist infinitely many starting numbers `s : ℕ` whose
`5 × 5` unit-gap grid `{ dim := 5, start := s, gap := 1 }` reproduces the exact trajectory of
`fiveByFiveGrid 51` on every day `t` (Section 5, line 275). -/
theorem PrimeKTuplesConjecture.infinite_fiveByFive_fiftyOne_starts
    (hPKT : PrimeTuples.PrimeKTuplesConjecture) :
    {s : ℕ | ∀ t, (fiveByFiveGrid s).state t = (fiveByFiveGrid 51).state t}.Infinite :=
  PrimeKTuplesConjecture.infinite_unit_gap_reproduction_of_sq_lt_start
    hPKT (fiveByFiveGrid 51) rfl (by decide)

/-- **Conditional Proof of Conjecture 5.1 (`PrimeKTuplesConjecture`)**: assuming
`PrimeTuples.PrimeKTuplesConjecture`, for **every** GOPM grid `G` (including grids such as
`ngopm n` containing small primes `2` and `3`), choosing `gap = ∏_{p ≤ G.dim^2, p prime} p` and
forcing non-prime cells to be composite via the Chinese Remainder Theorem yields infinitely many
starting numbers `s : ℕ` reproducing `G.state t` on every day `t`. -/
theorem PrimeKTuplesConjecture.forall_grid_infinite_reproduction
    (hPKT : PrimeTuples.PrimeKTuplesConjecture) (G : GopmGrid) :
    {s : ℕ | ∃ gap : ℕ, 0 < gap ∧
      ∀ t, ({ dim := G.dim, start := s, gap := gap } : GopmGrid).state t = G.state t}.Infinite := by
  let N : ℕ := G.dim * G.dim
  let P : Finset ℕ := (Finset.univ.filter fun c : Fin G.dim × Fin G.dim ↦ (G.val c).Prime).image
    (snakeIndex G.dim)
  have hP_sub : P ⊆ Finset.range N := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨c, _, rfl⟩
    exact Finset.mem_range.mpr (snakeIndex_lt c)
  have hP_iff : ∀ c : Fin G.dim × Fin G.dim, (G.val c).Prime ↔ snakeIndex G.dim c ∈ P := by
    intro c
    constructor
    · intro hp
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hp⟩, rfl⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨c', hc', hidx⟩
      have hcc : c' = c := snakeIndex_injective G.dim hidx
      subst hcc
      exact (Finset.mem_filter.mp hc').2
  let S_small : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  let gap : ℕ := ∏ p ∈ S_small, p
  have hgap_pos : 0 < gap :=
    Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos
  have hP_adm : ∀ p : ℕ, p.Prime →
      ∃ r : ZMod p, ∀ j ∈ P, (r + (gap : ZMod p) * (j : ZMod p)) ≠ 0 := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp_le : p ≤ N
    · have hp_mem : p ∈ S_small :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_le⟩, hp⟩
      have hp_dvd_gap : p ∣ gap := Finset.dvd_prod_of_mem _ hp_mem
      have hgap_zero : (gap : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff gap p).mpr hp_dvd_gap
      refine ⟨1, fun j _ ↦ ?_⟩
      rw [hgap_zero, zero_mul, add_zero]
      exact one_ne_zero
    · have hcard_lt : P.card < Fintype.card (ZMod p) := by
        rw [ZMod.card]
        have hle : P.card ≤ (Finset.range N).card := Finset.card_le_card hP_sub
        rw [Finset.card_range] at hle
        omega
      let Bad : Finset (ZMod p) := P.image (fun j : ℕ ↦ -((gap : ZMod p) * (j : ZMod p)))
      have hBad_card : Bad.card < (Finset.univ : Finset (ZMod p)).card :=
        lt_of_le_of_lt Finset.card_image_le (by simpa using hcard_lt)
      have hne_univ : Bad ≠ Finset.univ := fun h ↦ by simp [h] at hBad_card
      obtain ⟨r, hr⟩ := Finset.not_subset.mp
        (fun hsub ↦ hne_univ (Finset.eq_univ_iff_forall.mpr (fun x ↦ hsub (Finset.mem_univ x))))
      rcases hr with ⟨_, hr_not⟩
      refine ⟨r, fun j hj h0 ↦ hr_not ?_⟩
      refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
      exact (eq_neg_of_add_eq_zero_left h0).symm
  refine (exists_infinite_starts_of_prime_offsets hPKT hgap_pos hP_sub hP_adm).mono ?_
  rintro s hs
  refine ⟨gap, hgap_pos, fun t ↦ ?_⟩
  refine (state_eq_of_dim_eq_of_prime_iff fun c ↦ ?_).1 t
  rw [hs c, ← hP_iff c]

/-- **Conditional Conjecture 5.1**: `PrimeTuples.PrimeKTuplesConjecture` implies `Conjecture5_1`
(Section 5, lines 271–275). -/
theorem PrimeKTuplesConjecture.conjecture5_1
    (hPKT : PrimeTuples.PrimeKTuplesConjecture) : Conjecture5_1 :=
  fun G _ ↦ PrimeKTuplesConjecture.forall_grid_infinite_reproduction hPKT G

/-! ### Section 5: Conjecture 5.2, Cycle Lengths, and Non-Monotonicity -/

private def iterStepMask (n pmask : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | k + 1, s => iterStepMask n pmask k (gridStepMask n pmask s)

private lemma iterStepMask_eq_iterate (n pmask : ℕ) :
    ∀ k s : ℕ, iterStepMask n pmask k s = (gridStepMask n pmask)^[k] s
  | 0, _ => rfl
  | k + 1, s => by
    rw [iterStepMask, iterStepMask_eq_iterate n pmask k, Function.iterate_succ_apply]

private def checkCycleTail (n pmask p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, cur, s₀ => cur == s₀
  | rem + 1, cur, s₀ =>
    (rem + 1 == p || cur != s₀) &&
      checkCycleTail n pmask p rem (gridStepMask n pmask cur) s₀

private def checkCycleFrom (n pmask t₀ p : ℕ) : Bool :=
  let s₀ := iterStepMask n pmask t₀ 0
  checkCycleTail n pmask p p s₀ s₀

private lemma checkCycleTail_spec (G : GopmGrid) (t₀ p : ℕ) :
    ∀ rem : ℕ, rem ≤ p →
      checkCycleTail G.dim (primeMask G) p rem
        (gridStateMask G (t₀ + (p - rem))) (gridStateMask G t₀) = true →
      gridStateMask G (t₀ + p) = gridStateMask G t₀ ∧
        ∀ k, 1 ≤ k → k < p → p - rem ≤ k → gridStateMask G (t₀ + k) ≠ gridStateMask G t₀
  | 0, _, h => by
    simp only [checkCycleTail, beq_iff_eq, Nat.sub_zero] at h
    refine ⟨h, fun k _ hkp hge ↦ by omega⟩
  | rem + 1, hle, h => by
    simp only [checkCycleTail, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at h
    have hnext_idx : (t₀ + (p - (rem + 1))) + 1 = t₀ + (p - rem) := by omega
    have hstep_eq : gridStepMask G.dim (primeMask G) (gridStateMask G (t₀ + (p - (rem + 1)))) =
        gridStateMask G (t₀ + (p - rem)) := by
      rw [← hnext_idx, gridStateMask_succ]
    rw [hstep_eq] at h
    obtain ⟨hend, hrest⟩ := checkCycleTail_spec G t₀ p rem (by omega) h.2
    refine ⟨hend, fun k hk1 hkp hge ↦ ?_⟩
    by_cases hkeq : k = p - (rem + 1)
    · subst hkeq
      have hne_rem : rem + 1 ≠ p := by omega
      rcases h.1 with heq_p | hne_s₀
      · exact False.elim (hne_rem heq_p)
      · exact hne_s₀
    · exact hrest k hk1 hkp (by omega)

private lemma cyclePeriod_eq_of_checkCycleFrom (G : GopmGrid) {t₀ p : ℕ}
    (hp : 0 < p) (hcheck : checkCycleFrom G.dim (primeMask G) t₀ p = true) :
    G.cyclePeriod = p := by
  unfold checkCycleFrom at hcheck
  rw [iterStepMask_eq_iterate] at hcheck
  change checkCycleTail G.dim (primeMask G) p p (gridStateMask G t₀) (gridStateMask G t₀) = true
    at hcheck
  have hcheck' : checkCycleTail G.dim (primeMask G) p p
      (gridStateMask G (t₀ + (p - p))) (gridStateMask G t₀) = true := by
    simpa using hcheck
  obtain ⟨hend, hmid⟩ := checkCycleTail_spec G t₀ p p (le_refl p) hcheck'
  have heq : G.state t₀ = G.state (t₀ + p) :=
    (state_eq_iff_gridStateMask_eq G t₀ (t₀ + p)).mpr hend.symm
  have hper := G.cyclePeriod_eq_of_first_repeat (t₀ := t₀) (t₁ := t₀ + p) (by omega) heq
    fun k hk1 hkp hkeq ↦ by
      have hk_lt : k < p := by omega
      exact hmid k hk1 hk_lt (by omega) ((state_eq_iff_gridStateMask_eq G _ _).mp hkeq)
  omega

private lemma primeMask_ngopm_four : primeMask (ngopm 4) = 33958 := by decide

private lemma primeMask_ngopm_five : primeMask (ngopm 5) = 4527382 := by decide

private lemma primeMask_ngopm_seven : primeMask (ngopm 7) = 75936431408470 := by decide

/-- `ngopm 1` never starts and has `cyclePeriod = 1`, `activeCycleLength = 0`
(Section 5, line 414). -/
theorem ngopm_one_cycle : (ngopm 1).cyclePeriod = 1 ∧ (ngopm 1).activeCycleLength = 0 := by
  have h1 : (ngopm 1).state 1 = initialState 1 := by
    funext c
    rw [GopmGrid.state_one_apply, initialState_apply 1 c,
      ← maskPrimeNeighborCount_eq_primeNeighborCount (ngopm 1) c]
    fin_cases c
    decide
  exact ⟨cyclePeriod_eq_one_of_state_one_eq (ngopm 1) h1,
    ((ngopm 1).activeCycleLength_eq_zero_iff).mpr h1⟩

/-- `ngopm 2` never starts and has `cyclePeriod = 1`, `activeCycleLength = 0`
(Section 5, line 416). -/
theorem ngopm_two_cycle : (ngopm 2).cyclePeriod = 1 ∧ (ngopm 2).activeCycleLength = 0 := by
  have h1 : (ngopm 2).state 1 = initialState 2 := by
    funext c
    rw [GopmGrid.state_one_apply, initialState_apply 2 c,
      ← maskPrimeNeighborCount_eq_primeNeighborCount (ngopm 2) c]
    fin_cases c <;> decide
  exact ⟨cyclePeriod_eq_one_of_state_one_eq (ngopm 2) h1,
    ((ngopm 2).activeCycleLength_eq_zero_iff).mpr h1⟩

/-- `ngopm 4` has `cyclePeriod = 4` and `activeCycleLength = 4` (Section 5, line 420). -/
theorem ngopm_four_cycle : (ngopm 4).cyclePeriod = 4 ∧ (ngopm 4).activeCycleLength = 4 := by
  have hper : (ngopm 4).cyclePeriod = 4 := by
    refine cyclePeriod_eq_of_checkCycleFrom (ngopm 4) (t₀ := 9) (p := 4) (by decide) ?_
    rw [ngopm_dim, primeMask_ngopm_four]
    have h0 : gridStepMask 4 33958 0 = 3172 := by decide
    have h1 : gridStepMask 4 33958 3172 = 17034 := by decide
    have h2 : gridStepMask 4 33958 17034 = 28414 := by decide
    have h3 : gridStepMask 4 33958 28414 = 41241 := by decide
    have h4 : gridStepMask 4 33958 41241 = 61423 := by decide
    have h5 : gridStepMask 4 33958 61423 = 37145 := by decide
    have h6 : gridStepMask 4 33958 37145 = 49135 := by decide
    have h7 : gridStepMask 4 33958 49135 = 53273 := by decide
    have h8 : gridStepMask 4 33958 53273 = 61439 := by decide
    have h9 : gridStepMask 4 33958 61439 = 36873 := by decide
    have h10 : gridStepMask 4 33958 36873 = 36607 := by decide
    have h11 : gridStepMask 4 33958 36607 = 49417 := by decide
    have h12 : gridStepMask 4 33958 49417 = 61439 := by decide
    simp only [checkCycleFrom, iterStepMask, checkCycleTail,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    decide
  have hne : (ngopm 4).state 1 ≠ initialState 4 := by
    intro h
    have hm := (state_eq_iff_gridStateMask_eq (ngopm 4) 1 0).mp (h.trans (ngopm 4).state_zero.symm)
    rw [gridStateMask_def, gridStateMask_def, ngopm_dim, primeMask_ngopm_four] at hm
    revert hm
    decide
  exact ⟨hper, by rw [(ngopm 4).activeCycleLength_eq_cyclePeriod_of_ne hne, hper]⟩

/-- `ngopm 5` has `cyclePeriod = 12` and `activeCycleLength = 12` (Section 5, line 422). -/
theorem ngopm_five_cycle : (ngopm 5).cyclePeriod = 12 ∧ (ngopm 5).activeCycleLength = 12 := by
  have hper : (ngopm 5).cyclePeriod = 12 := by
    refine cyclePeriod_eq_of_checkCycleFrom (ngopm 5) (t₀ := 5) (p := 12) (by decide) ?_
    rw [ngopm_dim, primeMask_ngopm_five]
    decide
  have hne : (ngopm 5).state 1 ≠ initialState 5 := by
    intro h
    have hm := (state_eq_iff_gridStateMask_eq (ngopm 5) 1 0).mp (h.trans (ngopm 5).state_zero.symm)
    rw [gridStateMask_def, gridStateMask_def, ngopm_dim, primeMask_ngopm_five] at hm
    revert hm
    decide
  exact ⟨hper, by rw [(ngopm 5).activeCycleLength_eq_cyclePeriod_of_ne hne, hper]⟩

/-- `ngopm 7` has `cyclePeriod = 8` and `activeCycleLength = 8` (Section 5, line 426). -/
theorem ngopm_seven_cycle : (ngopm 7).cyclePeriod = 8 ∧ (ngopm 7).activeCycleLength = 8 := by
  have hper : (ngopm 7).cyclePeriod = 8 := by
    refine cyclePeriod_eq_of_checkCycleFrom (ngopm 7) (t₀ := 19) (p := 8) (by decide) ?_
    rw [ngopm_dim, primeMask_ngopm_seven]
    have h0 : gridStepMask 7 75936431408470 0 = 103637196556 := by decide
    have h1 : gridStepMask 7 75936431408470 103637196556 = 8939214045234 := by decide
    have h2 : gridStepMask 7 75936431408470 8939214045234 = 27470441643966 := by decide
    have h3 : gridStepMask 7 75936431408470 27470441643966 = 251805511811265 := by decide
    have h4 : gridStepMask 7 75936431408470 251805511811265 = 255083205877519 := by decide
    have h5 : gridStepMask 7 75936431408470 255083205877519 = 312264794071217 := by decide
    have h6 : gridStepMask 7 75936431408470 312264794071217 = 454072329764671 := by decide
    have h7 : gridStepMask 7 75936431408470 454072329764671 = 394733332791489 := by decide
    have h8 : gridStepMask 7 75936431408470 394733332791489 = 535458662555535 := by decide
    have h9 : gridStepMask 7 75936431408470 535458662555535 = 313364314087473 := by decide
    have h10 : gridStepMask 7 75936431408470 313364314087473 = 455171841458111 := by decide
    have h11 : gridStepMask 7 75936431408470 455171841458111 = 393633821098049 := by decide
    have h12 : gridStepMask 7 75936431408470 393633821098049 = 536558174085007 := by decide
    have h13 : gridStepMask 7 75936431408470 536558174085007 = 312264802558129 := by decide
    have h14 : gridStepMask 7 75936431408470 312264802558129 = 454072321326911 := by decide
    have h15 : gridStepMask 7 75936431408470 454072321326911 = 394733343326401 := by decide
    have h16 : gridStepMask 7 75936431408470 394733343326401 = 535458672942863 := by decide
    have h17 : gridStepMask 7 75936431408470 535458672942863 = 313364305797297 := by decide
    have h18 : gridStepMask 7 75936431408470 313364305797297 = 455171841408831 := by decide
    have h19 : gridStepMask 7 75936431408470 455171841408831 = 393633823244481 := by decide
    have h20 : gridStepMask 7 75936431408470 393633823244481 = 536558184636175 := by decide
    have h21 : gridStepMask 7 75936431408470 536558184636175 = 312264794103985 := by decide
    have h22 : gridStepMask 7 75936431408470 312264794103985 = 454072329781055 := by decide
    have h23 : gridStepMask 7 75936431408470 454072329781055 = 394733334872257 := by decide
    have h24 : gridStepMask 7 75936431408470 394733334872257 = 535458673008399 := by decide
    have h25 : gridStepMask 7 75936431408470 535458673008399 = 313364305731761 := by decide
    have h26 : gridStepMask 7 75936431408470 313364305731761 = 455171841408831 := by decide
    simp only [checkCycleFrom, iterStepMask, checkCycleTail,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26]
    decide
  have hne : (ngopm 7).state 1 ≠ initialState 7 := by
    intro h
    have hm := (state_eq_iff_gridStateMask_eq (ngopm 7) 1 0).mp (h.trans (ngopm 7).state_zero.symm)
    rw [gridStateMask_def, gridStateMask_def, ngopm_dim, primeMask_ngopm_seven] at hm
    revert hm
    decide
  exact ⟨hper, by rw [(ngopm 7).activeCycleLength_eq_cyclePeriod_of_ne hne, hper]⟩

/-- **Non-Monotonicity of NGOPM Active Cycle Lengths** (Section 5, Conjecture 5.2, line 444):
`n ↦ (ngopm n).activeCycleLength` is not monotone increasing (`12 > 8` for `5 ≤ 7`). -/
theorem not_monotone_ngopm_activeCycleLength :
    ¬ Monotone (fun n ↦ (ngopm n).activeCycleLength) := by
  intro hmono
  have hle := hmono (by decide : 5 ≤ 7)
  dsimp only at hle
  rw [ngopm_five_cycle.2, ngopm_seven_cycle.2] at hle
  omega

/-- **Non-Antitonicity of NGOPM Active Cycle Lengths** (Section 5, Conjecture 5.2, line 444):
`n ↦ (ngopm n).activeCycleLength` is not monotone decreasing (`2 < 4` for `3 ≤ 4`). -/
theorem not_antitone_ngopm_activeCycleLength :
    ¬ Antitone (fun n ↦ (ngopm n).activeCycleLength) := by
  intro hanti
  have hle := hanti (by decide : 3 ≤ 4)
  dsimp only at hle
  rw [ngopm_three_activeCycleLength, ngopm_four_cycle.2] at hle
  omega

/-- **Non-Monotonicity of NGOPM Cycle Periods** (Section 5, Conjecture 5.2, line 444):
`n ↦ (ngopm n).cyclePeriod` is not monotone increasing (`12 > 8` for `5 ≤ 7`). -/
theorem not_monotone_ngopm_cyclePeriod :
    ¬ Monotone (fun n ↦ (ngopm n).cyclePeriod) := by
  intro hmono
  have hle := hmono (by decide : 5 ≤ 7)
  dsimp only at hle
  rw [ngopm_five_cycle.1, ngopm_seven_cycle.1] at hle
  omega

/-- **Non-Antitonicity of NGOPM Cycle Periods** (Section 5, Conjecture 5.2, line 444):
`n ↦ (ngopm n).cyclePeriod` is not monotone decreasing (`2 < 4` for `3 ≤ 4`). -/
theorem not_antitone_ngopm_cyclePeriod :
    ¬ Antitone (fun n ↦ (ngopm n).cyclePeriod) := by
  intro hanti
  have hle := hanti (by decide : 3 ≤ 4)
  dsimp only at hle
  rw [ngopm_three_cyclePeriod, ngopm_four_cycle.1] at hle
  omega

/-! ### Section 6: A Musical Game of Primes -/

/-- Number of excited cells in `G.state t` (Section 6, line 454). -/
def GopmGrid.excitedCount (G : GopmGrid) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun c ↦ G.state t c = true).card

lemma GopmGrid.excitedCount_def (G : GopmGrid) (t : ℕ) :
    G.excitedCount t = (Finset.univ.filter fun c ↦ G.state t c = true).card := by
  unfold GopmGrid.excitedCount; rfl

@[simp]
theorem GopmGrid.excitedCount_zero (G : GopmGrid) : G.excitedCount 0 = 0 := by
  rw [G.excitedCount_def]
  simp

theorem GopmGrid.excitedCount_le_sq (G : GopmGrid) (t : ℕ) :
    G.excitedCount t ≤ G.dim * G.dim := by
  rw [G.excitedCount_def]
  calc
    (Finset.univ.filter fun c ↦ G.state t c = true).card
        ≤ (Finset.univ : Finset (Fin G.dim × Fin G.dim)).card := Finset.card_filter_le _ _
    _ = G.dim * G.dim := by simp

theorem GopmGrid.excitedCount_eq_of_state_eq {G : GopmGrid} {t₁ t₂ : ℕ}
    (h : G.state t₁ = G.state t₂) : G.excitedCount t₁ = G.excitedCount t₂ := by
  rw [G.excitedCount_def, G.excitedCount_def, h]

/-- The seven solfège musical notes assigned to modulo-`7` excited-cell residues
(Section 6, line 455). -/
inductive MusicalNote : Type
  | Do
  | Re
  | Mi
  | Fa
  | So
  | La
  | Ti
  deriving DecidableEq, Repr

/-- Maps a natural number `r` (specifically `G.excitedCount t`) to one of the seven solfège
notes according to `r % 7 ∈ {0, 1, 2, 3, 4, 5, 6}` (Section 6, lines 454–455). -/
def MusicalNote.ofMod7 (r : ℕ) : MusicalNote :=
  match r % 7 with
  | 0 => .Do
  | 1 => .Re
  | 2 => .Mi
  | 3 => .Fa
  | 4 => .So
  | 5 => .La
  | _ => .Ti

lemma MusicalNote.ofMod7_def (r : ℕ) :
    MusicalNote.ofMod7 r =
      match r % 7 with
      | 0 => .Do
      | 1 => .Re
      | 2 => .Mi
      | 3 => .Fa
      | 4 => .So
      | 5 => .La
      | _ => .Ti := by
  unfold MusicalNote.ofMod7; rfl

@[simp]
theorem MusicalNote.ofMod7_mod_seven (r : ℕ) :
    MusicalNote.ofMod7 (r % 7) = MusicalNote.ofMod7 r := by
  rw [MusicalNote.ofMod7_def, MusicalNote.ofMod7_def, Nat.mod_mod]

@[simp] theorem MusicalNote.ofMod7_zero : MusicalNote.ofMod7 0 = .Do := by
  rw [MusicalNote.ofMod7_def]; rfl
@[simp] theorem MusicalNote.ofMod7_one : MusicalNote.ofMod7 1 = .Re := by
  rw [MusicalNote.ofMod7_def]; rfl
@[simp] theorem MusicalNote.ofMod7_two : MusicalNote.ofMod7 2 = .Mi := by
  rw [MusicalNote.ofMod7_def]; rfl
@[simp] theorem MusicalNote.ofMod7_three : MusicalNote.ofMod7 3 = .Fa := by
  rw [MusicalNote.ofMod7_def]; rfl
@[simp] theorem MusicalNote.ofMod7_four : MusicalNote.ofMod7 4 = .So := by
  rw [MusicalNote.ofMod7_def]; rfl
@[simp] theorem MusicalNote.ofMod7_five : MusicalNote.ofMod7 5 = .La := by
  rw [MusicalNote.ofMod7_def]; rfl
@[simp] theorem MusicalNote.ofMod7_six : MusicalNote.ofMod7 6 = .Ti := by
  rw [MusicalNote.ofMod7_def]; rfl

/-- Fundamental frequency in Hertz assigned to each of the seven solfège notes:
`240, 270, 288, 320, 360, 405, 432` Hz for `Do, Re, Mi, Fa, So, La, Ti`
(Section 6, line 455). -/
def MusicalNote.freq : MusicalNote → ℕ
  | .Do => 240
  | .Re => 270
  | .Mi => 288
  | .Fa => 320
  | .So => 360
  | .La => 405
  | .Ti => 432

lemma MusicalNote.freq_def (m : MusicalNote) :
    m.freq =
      match m with
      | .Do => 240
      | .Re => 270
      | .Mi => 288
      | .Fa => 320
      | .So => 360
      | .La => 405
      | .Ti => 432 := by
  cases m <;> rfl

@[simp] theorem MusicalNote.freq_do : MusicalNote.Do.freq = 240 := by rw [MusicalNote.freq_def]
@[simp] theorem MusicalNote.freq_re : MusicalNote.Re.freq = 270 := by rw [MusicalNote.freq_def]
@[simp] theorem MusicalNote.freq_mi : MusicalNote.Mi.freq = 288 := by rw [MusicalNote.freq_def]
@[simp] theorem MusicalNote.freq_fa : MusicalNote.Fa.freq = 320 := by rw [MusicalNote.freq_def]
@[simp] theorem MusicalNote.freq_so : MusicalNote.So.freq = 360 := by rw [MusicalNote.freq_def]
@[simp] theorem MusicalNote.freq_la : MusicalNote.La.freq = 405 := by rw [MusicalNote.freq_def]
@[simp] theorem MusicalNote.freq_ti : MusicalNote.Ti.freq = 432 := by rw [MusicalNote.freq_def]

/-- Musical note produced by the GOPM grid `G` on day `t` (Section 6, lines 454–456). -/
def GopmGrid.musicalNote (G : GopmGrid) (t : ℕ) : MusicalNote :=
  MusicalNote.ofMod7 (G.excitedCount t)

lemma GopmGrid.musicalNote_def (G : GopmGrid) (t : ℕ) :
    G.musicalNote t = MusicalNote.ofMod7 (G.excitedCount t) := by
  unfold GopmGrid.musicalNote; rfl

/-- Fundamental frequency in Hertz produced by the GOPM grid `G` on day `t`
(Section 6, lines 455–456). -/
def GopmGrid.musicalFreq (G : GopmGrid) (t : ℕ) : ℕ :=
  (G.musicalNote t).freq

lemma GopmGrid.musicalFreq_def (G : GopmGrid) (t : ℕ) :
    G.musicalFreq t = (G.musicalNote t).freq := by
  unfold GopmGrid.musicalFreq; rfl

/-- Illustrative residue examples from Section 6 (line 454): `17 % 7 = 3` (`Fa`, `320` Hz) and
`28 % 7 = 0` (`Do`, `240` Hz). -/
theorem musicalNote_ofMod7_examples :
    17 % 7 = 3 ∧ MusicalNote.ofMod7 17 = .Fa ∧ (MusicalNote.ofMod7 17).freq = 320 ∧
      28 % 7 = 0 ∧ MusicalNote.ofMod7 28 = .Do ∧ (MusicalNote.ofMod7 28).freq = 240 := by
  decide

/-- Excited-cell counts for `ngopm 3` on Days `0` through `5`: `0, 3, 6, 5, 8, 5`
(Section 6, lines 458–462). -/
theorem ngopm_three_excitedCount_days_zero_to_five :
    (ngopm 3).excitedCount 0 = 0 ∧
      (ngopm 3).excitedCount 1 = 3 ∧
      (ngopm 3).excitedCount 2 = 6 ∧
      (ngopm 3).excitedCount 3 = 5 ∧
      (ngopm 3).excitedCount 4 = 8 ∧
      (ngopm 3).excitedCount 5 = 5 := by
  rw [GopmGrid.excitedCount_zero, GopmGrid.excitedCount_def, GopmGrid.excitedCount_def,
    GopmGrid.excitedCount_def, GopmGrid.excitedCount_def, GopmGrid.excitedCount_def]
  rw [ngopm_three_state_one, ngopm_three_state_two, ngopm_three_state_three,
    ngopm_three_state_four, ngopm_three_state_five]
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- Musical notes and frequencies of `ngopm 3` on Days `1` through `5`:
`Fa` (`320` Hz), `Ti` (`432` Hz), `La` (`405` Hz), `Re` (`270` Hz), `La` (`405` Hz)
(Section 6, lines 458–462). -/
theorem ngopm_three_musical_days_one_to_five :
    ((ngopm 3).musicalNote 1 = .Fa ∧ (ngopm 3).musicalFreq 1 = 320) ∧
      ((ngopm 3).musicalNote 2 = .Ti ∧ (ngopm 3).musicalFreq 2 = 432) ∧
      ((ngopm 3).musicalNote 3 = .La ∧ (ngopm 3).musicalFreq 3 = 405) ∧
      ((ngopm 3).musicalNote 4 = .Re ∧ (ngopm 3).musicalFreq 4 = 270) ∧
      ((ngopm 3).musicalNote 5 = .La ∧ (ngopm 3).musicalFreq 5 = 405) := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := ngopm_three_excitedCount_days_zero_to_five
  simp only [GopmGrid.musicalFreq_def, GopmGrid.musicalNote_def, h1, h2, h3, h4, h5]
  decide

/-- From Day `3` onward, the musical note of `ngopm 3` repeats with period `2`
(Section 6, line 464). -/
theorem ngopm_three_musicalNote_add_two {t : ℕ} (ht : 3 ≤ t) :
    (ngopm 3).musicalNote (t + 2) = (ngopm 3).musicalNote t := by
  have hevp : (ngopm 3).IsEventuallyPeriodicFrom 3 2 :=
    GopmGrid.IsEventuallyPeriodicFrom.of_state_eq (by decide) ngopm_three_state_five_eq_three
  rw [GopmGrid.isEventuallyPeriodicFrom_iff] at hevp
  rw [GopmGrid.musicalNote_def, GopmGrid.musicalNote_def,
    GopmGrid.excitedCount_eq_of_state_eq (hevp.2 t ht)]

/-- **Eventual `Re–La` Cycle of `ngopm 3`** (Section 6, line 464): for every day `t ≥ 3`,
`(ngopm 3).musicalNote t` alternates indefinitely between `La` (`405` Hz) on odd days and `Re`
(`270` Hz) on even days. -/
theorem ngopm_three_musicalNote_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    (ngopm 3).musicalNote t = (if Odd t then .La else .Re) ∧
      (ngopm 3).musicalFreq t = (if Odd t then 405 else 270) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hstate : ∀ k : ℕ,
      (ngopm 3).musicalNote (3 + k) = if Odd (3 + k) then .La else .Re := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k'
      · simp [ngopm_three_musical_days_one_to_five.2.2.1.1, show Odd (3 + 0) by decide]
      · simp [ngopm_three_musical_days_one_to_five.2.2.2.1.1, show ¬ Odd (3 + (0 + 1)) by decide]
      · have hadd : 3 + (k' + 2) = (3 + k') + 2 := by omega
        rw [hadd, ngopm_three_musicalNote_add_two (by omega), ih k' (by omega)]
        have hodd : Odd ((3 + k') + 2) ↔ Odd (3 + k') := by
          simp only [Nat.odd_iff]
          omega
        by_cases h : Odd (3 + k')
        · have h2 : Odd ((3 + k') + 2) := hodd.mpr h
          simp [h, h2]
        · have h2 : ¬ Odd ((3 + k') + 2) := fun hh ↦ h (hodd.mp hh)
          simp [h, h2]
  have hnote := hstate d
  refine ⟨hnote, ?_⟩
  rw [GopmGrid.musicalFreq_def, hnote]
  split_ifs <;> rfl

end Papers.arxiv_2111_01374
