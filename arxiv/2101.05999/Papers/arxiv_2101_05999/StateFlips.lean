module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minori Okamura, Keiichi Sakai, "Span of the
   Jones polynomials of certain v-adequate virtual links", arXiv:2101.05999,
   https://arxiv.org/abs/2101.05999, DOI: https://doi.org/10.1142/S0218216521500012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.PDCode.Adequate

/-!
# Crossing-State Flips and Multi-Crossing Loop Bounds

Formalization of single-crossing and multi-crossing smoothing state flips on `TauCeti.PDCode` for
Okamura–Sakai (`arXiv:2101.05999v2`), Sections 3 and 4.1, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.05999».flipCrossingState`: flips the smoothing state at one crossing.
* `Papers.«arxiv-2101.05999».allAFlipState`, `Papers.«arxiv-2101.05999».allBFlipState`: the
  states $s_A(S)$ and $s_B(S)$ flipping a finite set $S$ of crossings from all-`A` or all-`B`.
* `Papers.«arxiv-2101.05999».stateLoopCount_le_flipCrossingState_add_one`,
  `Papers.«arxiv-2101.05999».stateLoopCount_flipCrossingState_le_add_one`: single-flip circle
  change by at most `1` (`\eqref{MurasugiSpan_claim_sA(k-1)sA(k)}`).
* `Papers.«arxiv-2101.05999».stateLoopCount_allAFlipState_le`,
  `Papers.«arxiv-2101.05999».stateLoopCount_allBFlipState_le`: multi-flip circle bounds
  (`\eqref{sharpD(sA(j)<sharpD(sA)+j}`, `\eqref{sharpD(sB(j)<sharpD(sB)+j}`).
* `Papers.«arxiv-2101.05999».stateLoopCount_allAFlipState_le_add_sub_one`,
  `Papers.«arxiv-2101.05999».stateLoopCount_allBFlipState_le_add_sub_one`: sharpened circle bounds
  when one flipped crossing does not increase the circle count (`\eqref{Atom_claimApropersAsB}`).
-/

public section

namespace Papers.arxiv_2101_05999

open Equiv Equiv.Perm Finset TauCeti TauCeti.PDCode

section StateFlips

variable {n m : ℕ}

/-- The smoothing state obtained from `s` by flipping the splice choice at crossing `c` and
retaining `s` at every other crossing. -/
def flipCrossingState (s : Fin n → Bool) (c : Fin n) : Fin n → Bool :=
  Function.update s c (!s c)

/-- Definitional equality for `flipCrossingState`. -/
theorem flipCrossingState_def (s : Fin n → Bool) (c : Fin n) :
    flipCrossingState s c = Function.update s c (!s c) :=
  (rfl)

/-- Pointwise evaluation of `flipCrossingState`. -/
theorem flipCrossingState_apply (s : Fin n → Bool) (c j : Fin n) :
    flipCrossingState s c j = if j = c then !s c else s j := by
  rw [flipCrossingState_def, Function.update_apply]

/-- Flipping the state `s` at crossing `c` negates its value at `c`. -/
@[simp, grind =]
theorem flipCrossingState_same (s : Fin n → Bool) (c : Fin n) :
    flipCrossingState s c c = !s c := by
  simp [flipCrossingState_def]

/-- Flipping the state `s` at crossing `c` leaves every other crossing `j ≠ c` unchanged. -/
@[grind =]
theorem flipCrossingState_of_ne (s : Fin n → Bool) {c j : Fin n} (h : j ≠ c) :
    flipCrossingState s c j = s j := by
  simp [flipCrossingState_def, h]

/-- Flipping the same crossing twice restores the original state. -/
@[simp]
theorem flipCrossingState_flipCrossingState (s : Fin n → Bool) (c : Fin n) :
    flipCrossingState (flipCrossingState s c) c = s := by
  funext j
  by_cases hj : j = c
  · subst hj
    simp
  · rw [flipCrossingState_of_ne _ hj, flipCrossingState_of_ne _ hj]

/-- Single-crossing flips at any two crossings commute. -/
theorem flipCrossingState_comm (s : Fin n → Bool) (c d : Fin n) :
    flipCrossingState (flipCrossingState s c) d =
      flipCrossingState (flipCrossingState s d) c := by
  funext j
  by_cases hjc : j = c
  · subst hjc
    by_cases hcd : j = d
    · subst hcd
      rfl
    · rw [flipCrossingState_of_ne _ hcd, flipCrossingState_same, flipCrossingState_same,
        flipCrossingState_of_ne _ hcd]
  · by_cases hjd : j = d
    · subst hjd
      rw [flipCrossingState_same, flipCrossingState_of_ne _ hjc, flipCrossingState_of_ne _ hjc,
        flipCrossingState_same]
    · rw [flipCrossingState_of_ne _ hjd, flipCrossingState_of_ne _ hjc,
        flipCrossingState_of_ne _ hjc, flipCrossingState_of_ne _ hjd]

/-- Flipping a crossing produces a distinct smoothing state. -/
theorem flipCrossingState_ne_self (s : Fin n → Bool) (c : Fin n) :
    flipCrossingState s c ≠ s := by
  intro h
  have hc := congrFun h c
  rw [flipCrossingState_same] at hc
  cases s c <;> simp at hc

/-- Single-crossing flip commutes with bitwise negation of states. -/
@[simp]
theorem flipCrossingState_not (s : Fin n → Bool) (c : Fin n) :
    flipCrossingState (fun i ↦ !s i) c = fun i ↦ !flipCrossingState s c i := by
  funext j
  by_cases hj : j = c
  · subst hj
    simp
  · simp [flipCrossingState_of_ne _ hj]

/-- Precomposing a flipped state with a crossing bijection flips at the preimage crossing. -/
theorem flipCrossingState_comp_equiv (s : Fin m → Bool) (c : Fin m) (cross : Fin n ≃ Fin m) :
    flipCrossingState s c ∘ cross = flipCrossingState (s ∘ cross) (cross.symm c) := by
  funext i
  change flipCrossingState s c (cross i) = flipCrossingState (s ∘ cross) (cross.symm c) i
  by_cases hi : i = cross.symm c
  · subst hi
    simp
  · have hci : cross i ≠ c := fun h ↦ hi (cross.eq_symm_apply.mpr h)
    rw [flipCrossingState_of_ne _ hci, flipCrossingState_of_ne _ hi]
    rfl

/-- Balance of smoothed circle counts before and after flipping crossing `c`. -/
theorem stateLoopCount_add_card_circlesAt_flipCrossingState (D : PDCode n) (s : Fin n → Bool)
    (c : Fin n) :
    D.stateLoopCount s + #(D.circlesAt (flipCrossingState s c) c) =
      D.stateLoopCount (flipCrossingState s c) + #(D.circlesAt s c) :=
  D.stateLoopCount_add_card_circlesAt fun _ hj ↦ (flipCrossingState_of_ne s hj).symm

/-- Flipping a single crossing decreases the smoothed circle count by at most `1`. -/
theorem stateLoopCount_le_flipCrossingState_add_one (D : PDCode n) (s : Fin n → Bool)
    (c : Fin n) :
    D.stateLoopCount s ≤ D.stateLoopCount (flipCrossingState s c) + 1 :=
  D.stateLoopCount_le_stateLoopCount_add_one fun _ hj ↦ flipCrossingState_of_ne s hj

/-- Flipping a single crossing increases the smoothed circle count by at most `1`. -/
theorem stateLoopCount_flipCrossingState_le_add_one (D : PDCode n) (s : Fin n → Bool)
    (c : Fin n) :
    D.stateLoopCount (flipCrossingState s c) ≤ D.stateLoopCount s + 1 :=
  D.stateLoopCount_le_stateLoopCount_add_one fun _ hj ↦ (flipCrossingState_of_ne s hj).symm

/-- At most three smoothed circles pass through `c` across `s` and `flipCrossingState s c`
combined. -/
theorem card_circlesAt_add_card_circlesAt_flipCrossingState_le_three (D : PDCode n)
    (s : Fin n → Bool) (c : Fin n) :
    #(D.circlesAt s c) + #(D.circlesAt (flipCrossingState s c) c) ≤ 3 :=
  D.card_circlesAt_add_card_circlesAt_le_three
    (fun _ hj ↦ (flipCrossingState_of_ne s hj).symm)
    (by rw [flipCrossingState_same]; cases s c <;> decide)

/-- If two smoothed circles of `s` pass through `c`, flipping `c` merges them into a single
circle through `c`. -/
theorem card_circlesAt_flipCrossingState_eq_one_of_eq_two {D : PDCode n} {s : Fin n → Bool}
    {c : Fin n} (hs : #(D.circlesAt s c) = 2) :
    #(D.circlesAt (flipCrossingState s c) c) = 1 :=
  D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
    (fun _ hj ↦ (flipCrossingState_of_ne s hj).symm)
    (by rw [flipCrossingState_same]; cases s c <;> decide) hs

/-- The state $s_A(S)$ obtained from the all-`A` state by switching the crossings in `S` to `B`
(`false`) and keeping all crossings outside `S` at `A` (`true`). -/
def allAFlipState (S : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ decide (i ∉ S)

/-- Definitional equality for `allAFlipState`. -/
theorem allAFlipState_def (S : Finset (Fin n)) :
    allAFlipState S = fun i ↦ decide (i ∉ S) :=
  (rfl)

/-- Pointwise evaluation of `allAFlipState`. -/
theorem allAFlipState_apply (S : Finset (Fin n)) (i : Fin n) :
    allAFlipState S i = decide (i ∉ S) :=
  (rfl)

/-- The state $s_B(S)$ obtained from the all-`B` state by switching the crossings in `S` to `A`
(`true`) and keeping all crossings outside `S` at `B` (`false`). -/
def allBFlipState (S : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ decide (i ∈ S)

/-- Definitional equality for `allBFlipState`. -/
theorem allBFlipState_def (S : Finset (Fin n)) :
    allBFlipState S = fun i ↦ decide (i ∈ S) :=
  (rfl)

/-- Pointwise evaluation of `allBFlipState`. -/
theorem allBFlipState_apply (S : Finset (Fin n)) (i : Fin n) :
    allBFlipState S i = decide (i ∈ S) :=
  (rfl)

/-- Crossings in `S` receive the `B`-smoothing (`false`) under `allAFlipState S`. -/
@[simp]
theorem allAFlipState_of_mem {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    allAFlipState S i = false := by
  simp [allAFlipState_apply, hi]

/-- Crossings outside `S` receive the `A`-smoothing (`true`) under `allAFlipState S`. -/
@[simp]
theorem allAFlipState_of_notMem {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    allAFlipState S i = true := by
  simp [allAFlipState_apply, hi]

/-- Crossings in `S` receive the `A`-smoothing (`true`) under `allBFlipState S`. -/
@[simp]
theorem allBFlipState_of_mem {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    allBFlipState S i = true := by
  simp [allBFlipState_apply, hi]

/-- Crossings outside `S` receive the `B`-smoothing (`false`) under `allBFlipState S`. -/
@[simp]
theorem allBFlipState_of_notMem {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    allBFlipState S i = false := by
  simp [allBFlipState_apply, hi]

/-- `allAFlipState S` selects `false` at `i` if and only if `i ∈ S`. -/
theorem allAFlipState_eq_false_iff {S : Finset (Fin n)} {i : Fin n} :
    allAFlipState S i = false ↔ i ∈ S := by
  simp [allAFlipState_apply]

/-- `allAFlipState S` selects `true` at `i` if and only if `i ∉ S`. -/
theorem allAFlipState_eq_true_iff {S : Finset (Fin n)} {i : Fin n} :
    allAFlipState S i = true ↔ i ∉ S := by
  simp [allAFlipState_apply]

/-- `allBFlipState S` selects `true` at `i` if and only if `i ∈ S`. -/
theorem allBFlipState_eq_true_iff {S : Finset (Fin n)} {i : Fin n} :
    allBFlipState S i = true ↔ i ∈ S := by
  simp [allBFlipState_apply]

/-- `allBFlipState S` selects `false` at `i` if and only if `i ∉ S`. -/
theorem allBFlipState_eq_false_iff {S : Finset (Fin n)} {i : Fin n} :
    allBFlipState S i = false ↔ i ∉ S := by
  simp [allBFlipState_apply]

/-- Flipping no crossings from the all-`A` state yields the all-`A` state. -/
@[simp]
theorem allAFlipState_empty : allAFlipState (∅ : Finset (Fin n)) = fun _ ↦ true := by
  funext i
  simp

/-- Flipping no crossings from the all-`B` state yields the all-`B` state. -/
@[simp]
theorem allBFlipState_empty : allBFlipState (∅ : Finset (Fin n)) = fun _ ↦ false := by
  funext i
  simp

/-- Flipping all crossings from the all-`A` state yields the all-`B` state. -/
@[simp]
theorem allAFlipState_univ : allAFlipState (univ : Finset (Fin n)) = fun _ ↦ false := by
  funext i
  simp

/-- Flipping all crossings from the all-`B` state yields the all-`A` state. -/
@[simp]
theorem allBFlipState_univ : allBFlipState (univ : Finset (Fin n)) = fun _ ↦ true := by
  funext i
  simp

/-- Flipping a singleton `{c}` from the all-`A` state is `flipCrossingState (fun _ ↦ true) c`. -/
@[simp]
theorem allAFlipState_singleton (c : Fin n) :
    allAFlipState {c} = flipCrossingState (fun _ ↦ true) c := by
  funext i
  by_cases hi : i = c
  · subst hi
    simp
  · rw [allAFlipState_of_notMem (by simp [hi]), flipCrossingState_of_ne _ hi]

/-- Flipping a singleton `{c}` from the all-`B` state is `flipCrossingState (fun _ ↦ false) c`. -/
@[simp]
theorem allBFlipState_singleton (c : Fin n) :
    allBFlipState {c} = flipCrossingState (fun _ ↦ false) c := by
  funext i
  by_cases hi : i = c
  · subst hi
    simp
  · rw [allBFlipState_of_notMem (by simp [hi]), flipCrossingState_of_ne _ hi]

/-- Adjoining a new crossing `c ∉ S` to `allAFlipState S` flips the crossing `c`. -/
@[simp]
theorem allAFlipState_insert_of_notMem {S : Finset (Fin n)} {c : Fin n} (hc : c ∉ S) :
    allAFlipState (insert c S) = flipCrossingState (allAFlipState S) c := by
  funext i
  by_cases hi : i = c
  · subst hi
    simp [hc]
  · rw [flipCrossingState_of_ne _ hi, allAFlipState_apply, allAFlipState_apply]
    simp [hi]

/-- Adjoining a new crossing `c ∉ S` to `allBFlipState S` flips the crossing `c`. -/
@[simp]
theorem allBFlipState_insert_of_notMem {S : Finset (Fin n)} {c : Fin n} (hc : c ∉ S) :
    allBFlipState (insert c S) = flipCrossingState (allBFlipState S) c := by
  funext i
  by_cases hi : i = c
  · subst hi
    simp [hc]
  · rw [flipCrossingState_of_ne _ hi, allBFlipState_apply, allBFlipState_apply]
    simp [hi]

/-- Erasing a crossing `c ∈ S` from `allAFlipState S` flips the crossing `c`. -/
theorem allAFlipState_erase_of_mem {S : Finset (Fin n)} {c : Fin n} (hc : c ∈ S) :
    allAFlipState (S.erase c) = flipCrossingState (allAFlipState S) c := by
  have hnot : c ∉ S.erase c := notMem_erase c S
  have hins := allAFlipState_insert_of_notMem hnot
  rw [insert_erase hc] at hins
  rw [hins, flipCrossingState_flipCrossingState]

/-- Erasing a crossing `c ∈ S` from `allBFlipState S` flips the crossing `c`. -/
theorem allBFlipState_erase_of_mem {S : Finset (Fin n)} {c : Fin n} (hc : c ∈ S) :
    allBFlipState (S.erase c) = flipCrossingState (allBFlipState S) c := by
  have hnot : c ∉ S.erase c := notMem_erase c S
  have hins := allBFlipState_insert_of_notMem hnot
  rw [insert_erase hc] at hins
  rw [hins, flipCrossingState_flipCrossingState]

/-- Negating `allAFlipState S` at `i` gives `allBFlipState S i`. -/
@[simp]
theorem not_allAFlipState_apply (S : Finset (Fin n)) (i : Fin n) :
    (!allAFlipState S i) = allBFlipState S i := by
  simp [allAFlipState_apply, allBFlipState_apply]

/-- Negating `allBFlipState S` at `i` gives `allAFlipState S i`. -/
@[simp]
theorem not_allBFlipState_apply (S : Finset (Fin n)) (i : Fin n) :
    (!allBFlipState S i) = allAFlipState S i := by
  simp [allAFlipState_apply, allBFlipState_apply]

/-- Bitwise negation carries `allAFlipState S` to `allBFlipState S`. -/
theorem not_allAFlipState (S : Finset (Fin n)) :
    (fun i ↦ !allAFlipState S i) = allBFlipState S := by
  funext i
  simp

/-- Bitwise negation carries `allBFlipState S` to `allAFlipState S`. -/
theorem not_allBFlipState (S : Finset (Fin n)) :
    (fun i ↦ !allBFlipState S i) = allAFlipState S := by
  funext i
  simp

/-- Complementing the flipped crossing set exchanges `allAFlipState` and `allBFlipState`. -/
@[simp]
theorem allAFlipState_compl (S : Finset (Fin n)) :
    allAFlipState Sᶜ = allBFlipState S := by
  funext i
  simp [allAFlipState_apply, allBFlipState_apply]

/-- Complementing the flipped crossing set exchanges `allBFlipState` and `allAFlipState`. -/
@[simp]
theorem allBFlipState_compl (S : Finset (Fin n)) :
    allBFlipState Sᶜ = allAFlipState S := by
  funext i
  simp [allAFlipState_apply, allBFlipState_apply]

/-- The set of `B`-smoothed crossings of `allAFlipState S` is `S`. -/
@[simp]
theorem filter_allAFlipState_eq_false (S : Finset (Fin n)) :
    ({i | allAFlipState S i = false} : Finset (Fin n)) = S := by
  ext i
  simp [allAFlipState_eq_false_iff]

/-- The set of `A`-smoothed crossings of `allAFlipState S` is `Sᶜ`. -/
@[simp]
theorem filter_allAFlipState_eq_true (S : Finset (Fin n)) :
    ({i | allAFlipState S i = true} : Finset (Fin n)) = Sᶜ := by
  ext i
  simp [allAFlipState_eq_true_iff]

/-- The set of `A`-smoothed crossings of `allBFlipState S` is `S`. -/
@[simp]
theorem filter_allBFlipState_eq_true (S : Finset (Fin n)) :
    ({i | allBFlipState S i = true} : Finset (Fin n)) = S := by
  ext i
  simp [allBFlipState_eq_true_iff]

/-- The set of `B`-smoothed crossings of `allBFlipState S` is `Sᶜ`. -/
@[simp]
theorem filter_allBFlipState_eq_false (S : Finset (Fin n)) :
    ({i | allBFlipState S i = false} : Finset (Fin n)) = Sᶜ := by
  ext i
  simp [allBFlipState_eq_false_iff]

/-- The number of `B`-smoothed crossings in `allAFlipState S` equals `#S`. -/
theorem card_filter_allAFlipState_eq_false (S : Finset (Fin n)) :
    #{i | allAFlipState S i = false} = #S := by
  rw [filter_allAFlipState_eq_false]

/-- The number of `A`-smoothed crossings in `allAFlipState S` equals `n - #S`. -/
theorem card_filter_allAFlipState_eq_true (S : Finset (Fin n)) :
    #{i | allAFlipState S i = true} = n - #S := by
  rw [filter_allAFlipState_eq_true, card_compl, Fintype.card_fin]

/-- The number of `A`-smoothed crossings in `allBFlipState S` equals `#S`. -/
theorem card_filter_allBFlipState_eq_true (S : Finset (Fin n)) :
    #{i | allBFlipState S i = true} = #S := by
  rw [filter_allBFlipState_eq_true]

/-- The number of `B`-smoothed crossings in `allBFlipState S` equals `n - #S`. -/
theorem card_filter_allBFlipState_eq_false (S : Finset (Fin n)) :
    #{i | allBFlipState S i = false} = n - #S := by
  rw [filter_allBFlipState_eq_false, card_compl, Fintype.card_fin]

/-- Every state `s` is `allAFlipState` applied to its set of `B`-smoothed crossings. -/
@[simp]
theorem allAFlipState_filter_eq_false (s : Fin n → Bool) :
    allAFlipState {i | s i = false} = s := by
  funext i
  cases hs : s i <;> simp [hs]

/-- Every state `s` is `allBFlipState` applied to its set of `A`-smoothed crossings. -/
@[simp]
theorem allBFlipState_filter_eq_true (s : Fin n → Bool) :
    allBFlipState {i | s i = true} = s := by
  funext i
  cases hs : s i <;> simp [hs]

/-- Flipping a set `S` of crossings from the all-`A` state increases the circle count by at
most `#S`. -/
theorem stateLoopCount_allAFlipState_le (D : PDCode n) (S : Finset (Fin n)) :
    D.stateLoopCount (allAFlipState S) ≤ D.allALoopCount + #S := by
  have hle := D.stateLoopCount_le_add_card_filter_ne (fun _ ↦ true) (allAFlipState S)
  have hfilt : ({i | true ≠ allAFlipState S i} : Finset (Fin n)) = S := by
    ext i
    simp [allAFlipState_apply]
  rwa [hfilt, ← allALoopCount_def] at hle

/-- Flipping a set `S` of crossings from the all-`B` state increases the circle count by at
most `#S`. -/
theorem stateLoopCount_allBFlipState_le (D : PDCode n) (S : Finset (Fin n)) :
    D.stateLoopCount (allBFlipState S) ≤ D.allBLoopCount + #S := by
  have hle := stateLoopCount_allAFlipState_le D.mirror S
  rwa [stateLoopCount_mirror, not_allAFlipState, allALoopCount_mirror] at hle

/-- If some crossing `c ∈ S` does not increase the circle count when flipped from the all-`A`
state, then `allAFlipState S` has at most `D.allALoopCount + (#S - 1)` circles. -/
theorem stateLoopCount_allAFlipState_le_add_sub_one {D : PDCode n} {S : Finset (Fin n)}
    {c : Fin n} (hc : c ∈ S)
    (hle : D.stateLoopCount (flipCrossingState (fun _ ↦ true) c) ≤ D.allALoopCount) :
    D.stateLoopCount (allAFlipState S) ≤ D.allALoopCount + (#S - 1) := by
  have hstep := D.stateLoopCount_le_add_card_filter_ne
    (allAFlipState {c}) (allAFlipState S)
  have hfilt : ({i | allAFlipState {c} i ≠ allAFlipState S i} : Finset (Fin n)) = S.erase c := by
    ext i
    by_cases hi : i = c
    · subst hi
      simp [hc]
    · simp [allAFlipState_apply, hi]
  have hcard : #(S.erase c) = #S - 1 := card_erase_of_mem hc
  rw [hfilt, allAFlipState_singleton, hcard] at hstep
  omega

/-- If some crossing `c ∈ S` does not increase the circle count when flipped from the all-`B`
state, then `allBFlipState S` has at most `D.allBLoopCount + (#S - 1)` circles. -/
theorem stateLoopCount_allBFlipState_le_add_sub_one {D : PDCode n} {S : Finset (Fin n)}
    {c : Fin n} (hc : c ∈ S)
    (hle : D.stateLoopCount (flipCrossingState (fun _ ↦ false) c) ≤ D.allBLoopCount) :
    D.stateLoopCount (allBFlipState S) ≤ D.allBLoopCount + (#S - 1) := by
  have hle' : D.mirror.stateLoopCount (flipCrossingState (fun _ ↦ true) c) ≤
      D.mirror.allALoopCount := by
    rw [stateLoopCount_mirror, ← flipCrossingState_not, allALoopCount_mirror]
    exact hle
  have h := stateLoopCount_allAFlipState_le_add_sub_one hc hle'
  rwa [stateLoopCount_mirror, not_allAFlipState, allALoopCount_mirror] at h

end StateFlips

end Papers.arxiv_2101_05999
