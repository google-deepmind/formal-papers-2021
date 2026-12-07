module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril and Sergey Kirgizov,
   "Lattice paths with a first return decomposition constrained by the maximal height of a
   pattern", arXiv:2110.02831 (v1), https://arxiv.org/abs/2110.02831. Original paper copyright
   (c) 2021 Jean-Luc Baril and Sergey Kirgizov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2110_02831.ExplicitExamples

/-!
# Boundary-Height DP States and First-Return Transition Correctness

Defines `PathFamily`, `DPState`, the state extraction map `stateOfPath`, and the concatenation and
arch-lift transitions (`dpConcat`, `dpLiftArch`), proving exact agreement with
`SkewMotzkinPath.patternHeight`, pattern-occurrence presence, and `π.length - 1` boundary prefix
and suffix windows across concatenations, flat steps, and `up`-`down`/`up`-`left` arches.

## Source correspondence (`arXiv:2110.02831v2`)

- Sections 3.1–3.2 (first-return decomposition state tracking for Tables 1–4): `PathFamily`,
  `DPState`, `stateOfPath`, `dpConcat`, `dpLiftArch`, `stateOfPath_concat`, `stateOfPath_arch`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_02831

open Combinatorics

/-! ### Path families and size grading -/

/-- The four quarter-plane lattice path families enumerated in Section 3. -/
inductive PathFamily : Type
  | dyck
  | motzkin
  | skewDyck
  | skewMotzkin
  deriving Repr

/-- Decidable equality for `PathFamily`, exposed for kernel table verification. -/
instance instDecidableEqPathFamily : DecidableEq PathFamily := fun a b ↦
  match a, b with
  | .dyck, .dyck | .motzkin, .motzkin | .skewDyck, .skewDyck | .skewMotzkin, .skewMotzkin =>
    isTrue rfl
  | .dyck, .motzkin | .dyck, .skewDyck | .dyck, .skewMotzkin
  | .motzkin, .dyck | .motzkin, .skewDyck | .motzkin, .skewMotzkin
  | .skewDyck, .dyck | .skewDyck, .motzkin | .skewDyck, .skewMotzkin
  | .skewMotzkin, .dyck | .skewMotzkin, .motzkin | .skewMotzkin, .skewDyck =>
    isFalse (fun h ↦ by cases h)

/-- Path membership predicate for each `PathFamily`. -/
@[expose] def PathFamily.pred : PathFamily → SkewMotzkinPath → Prop
  | .dyck => SkewMotzkinPath.IsDyck
  | .motzkin => SkewMotzkinPath.IsMotzkin
  | .skewDyck => SkewMotzkinPath.IsSkewDyck
  | .skewMotzkin => fun _ ↦ True

/-- Grading size function (`semilength` for Dyck/skew Dyck; `length` for Motzkin/skew Motzkin). -/
@[expose] def PathFamily.size : PathFamily → SkewMotzkinPath → ℕ
  | .dyck => SkewMotzkinPath.semilength
  | .motzkin => SkewMotzkinPath.length
  | .skewDyck => SkewMotzkinPath.semilength
  | .skewMotzkin => SkewMotzkinPath.length

@[simp] theorem pathFamily_pred_dyck (P : SkewMotzkinPath) :
    PathFamily.dyck.pred P ↔ P.IsDyck := Iff.rfl
@[simp] theorem pathFamily_pred_motzkin (P : SkewMotzkinPath) :
    PathFamily.motzkin.pred P ↔ P.IsMotzkin := Iff.rfl
@[simp] theorem pathFamily_pred_skewDyck (P : SkewMotzkinPath) :
    PathFamily.skewDyck.pred P ↔ P.IsSkewDyck := Iff.rfl
@[simp] theorem pathFamily_pred_skewMotzkin (P : SkewMotzkinPath) :
    PathFamily.skewMotzkin.pred P ↔ True := Iff.rfl

@[simp] theorem pathFamily_size_dyck (P : SkewMotzkinPath) :
    PathFamily.dyck.size P = P.semilength := rfl
@[simp] theorem pathFamily_size_motzkin (P : SkewMotzkinPath) :
    PathFamily.motzkin.size P = P.length := rfl
@[simp] theorem pathFamily_size_skewDyck (P : SkewMotzkinPath) :
    PathFamily.skewDyck.size P = P.semilength := rfl
@[simp] theorem pathFamily_size_skewMotzkin (P : SkewMotzkinPath) :
    PathFamily.skewMotzkin.size P = P.length := rfl

/-- The empty path `0` belongs to every `PathFamily`. -/
theorem pathFamily_pred_zero (fam : PathFamily) : fam.pred 0 := by
  cases fam <;> simp [PathFamily.pred, SkewMotzkinPath.isDyck_zero, SkewMotzkinPath.isMotzkin_zero,
    SkewMotzkinPath.isSkewDyck_zero]

/-- The empty path `0` has size `0` in every `PathFamily`. -/
theorem pathFamily_size_zero (fam : PathFamily) : fam.size 0 = 0 := by
  cases fam <;> simp [PathFamily.size]

/-- Within any `PathFamily`, `fam.size P = 0` holds if and only if `P = 0`. -/
theorem pathFamily_size_eq_zero_iff (fam : PathFamily) {P : SkewMotzkinPath}
    (hP : fam.pred P) : fam.size P = 0 ↔ P = 0 := by
  cases fam with
  | dyck =>
    simp only [PathFamily.size]
    exact ⟨fun hs ↦ (SkewMotzkinPath.length_eq_zero_iff P).mp
      (by rw [← hP.isSkewDyck.two_mul_semilength_eq_length, hs]), fun h ↦ by simp [h]⟩
  | motzkin =>
    exact ⟨(SkewMotzkinPath.length_eq_zero_iff P).mp, fun h ↦ by simp [PathFamily.size, h]⟩
  | skewDyck =>
    simp only [PathFamily.size]
    exact ⟨fun hs ↦ (SkewMotzkinPath.length_eq_zero_iff P).mp
      (by rw [← hP.two_mul_semilength_eq_length, hs]), fun h ↦ by simp [h]⟩
  | skewMotzkin =>
    exact ⟨(SkewMotzkinPath.length_eq_zero_iff P).mp, fun h ↦ by simp [PathFamily.size, h]⟩

/-- Finiteness of size-`n` constrained paths in `fam`. -/
theorem pathFamily_finite (fam : PathFamily) (π : List SkewMotzkinStep) (n : ℕ) :
    {P : SkewMotzkinPath |
      fam.pred P ∧ IsPatternHeightConstrained π P ∧ fam.size P = n}.Finite := by
  cases fam with
  | dyck => exact ((SkewMotzkinPath.finite_isSkewDyck_and_semilength_eq n).subset
      fun P hP ↦ ⟨hP.1.isSkewDyck, hP.2.2⟩)
  | motzkin => exact ((SkewMotzkinPath.finite_length_eq n).subset fun _ hP ↦ hP.2.2)
  | skewDyck => exact ((SkewMotzkinPath.finite_isSkewDyck_and_semilength_eq n).subset
      fun P hP ↦ ⟨hP.1, hP.2.2⟩)
  | skewMotzkin => exact ((SkewMotzkinPath.finite_length_eq n).subset fun _ hP ↦ hP.2.2)

private lemma card_pathFamily_eq_sub (fam : PathFamily) {T : SkewMotzkinPath → Prop}
    (hiff : ∀ P, fam.pred P ↔ T P) {π : List SkewMotzkinStep} {n : ℕ}
    (hfin : {P : {Q // T Q ∧ IsPatternHeightConstrained π Q} | fam.size P.1 = n}.Finite) :
    (pathFamily_finite fam π n).toFinset.card = hfin.toFinset.card :=
  Finset.card_bij (fun P hP ↦ ⟨P, (hiff P).mp ((Set.Finite.mem_toFinset _).mp hP).1,
      ((Set.Finite.mem_toFinset _).mp hP).2.1⟩)
    (fun P hP ↦ by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP ⊢; exact hP.2.2)
    (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
    (fun P hP ↦ by
      have hmem : P.1 ∈ (pathFamily_finite fam π n).toFinset := by
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP ⊢
        exact ⟨(hiff P.1).mpr P.2.1, P.2.2, hP⟩
      exact ⟨P.1, hmem, Subtype.ext rfl⟩)

/-- Cardinality agreement between `pathFamily_finite .dyck` and `finite_dyckConstrainedPath`. -/
theorem card_pathFamily_eq_dyck {π : List SkewMotzkinStep} {n : ℕ} :
    (pathFamily_finite .dyck π n).toFinset.card = (finite_dyckConstrainedPath π n).toFinset.card :=
  card_pathFamily_eq_sub .dyck (fun _ ↦ Iff.rfl) (finite_dyckConstrainedPath π n)

/-- Cardinality agreement between `pathFamily_finite .motzkin` and
`finite_motzkinConstrainedPath`. -/
theorem card_pathFamily_eq_motzkin {π : List SkewMotzkinStep} {n : ℕ} :
    (pathFamily_finite .motzkin π n).toFinset.card =
      (finite_motzkinConstrainedPath π n).toFinset.card :=
  card_pathFamily_eq_sub .motzkin (fun _ ↦ Iff.rfl) (finite_motzkinConstrainedPath π n)

/-- Cardinality agreement between `pathFamily_finite .skewDyck` and
`finite_skewDyckConstrainedPath`. -/
theorem card_pathFamily_eq_skewDyck {π : List SkewMotzkinStep} {n : ℕ} :
    (pathFamily_finite .skewDyck π n).toFinset.card =
      (finite_skewDyckConstrainedPath π n).toFinset.card :=
  card_pathFamily_eq_sub .skewDyck (fun _ ↦ Iff.rfl) (finite_skewDyckConstrainedPath π n)

/-- Cardinality agreement between `pathFamily_finite .skewMotzkin` and
`finite_skewMotzkinConstrainedPath`. -/
theorem card_pathFamily_eq_skewMotzkin {π : List SkewMotzkinStep} {n : ℕ} :
    (pathFamily_finite .skewMotzkin π n).toFinset.card =
      (finite_skewMotzkinConstrainedPath π n).toFinset.card :=
  Finset.card_bij (fun P hP ↦ ⟨P, (Set.Finite.mem_toFinset _).mp hP |>.2.1⟩)
    (fun P hP ↦ by simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP ⊢; exact hP.2.2)
    (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
    (fun P hP ↦ by
      have hmem : P.1 ∈ (pathFamily_finite .skewMotzkin π n).toFinset := by
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP ⊢
        exact ⟨trivial, P.2, hP⟩
      exact ⟨P.1, hmem, Subtype.ext rfl⟩)

/-! ### Computable word-level occurrence height and `DPState` transitions -/

/-- Computable occurrence-height value from starting ordinate `y₀ : ℤ`. -/
@[expose] def wordOccHeightAt (y₀ : ℤ) (π w : List SkewMotzkinStep) (i : ℕ) : ℕ :=
  (max 0 (SkewMotzkinStep.maxOrdinate
    (SkewMotzkinStep.endPoint (0, y₀) (w.take i)).2 ((w.drop i).take π.length))).natAbs

/-- Computable check whether `π` occurs as a contiguous factor of `w`. -/
@[expose] def wordHasPattern (π w : List SkewMotzkinStep) : Bool :=
  (List.range (w.length + 1)).any fun i ↦
    decide (i + π.length ≤ w.length) && decide ((w.drop i).take π.length = π)

/-- Computable maximal occurrence height of `π` in `w` starting at ordinate `y₀`. -/
@[expose] def wordMaxOccHeight (y₀ : ℤ) (π w : List SkewMotzkinStep) : ℕ :=
  (List.range (w.length + 1)).foldl (fun acc i ↦
    if i + π.length ≤ w.length ∧ (w.drop i).take π.length = π then
      max acc (wordOccHeightAt y₀ π w i)
    else acc) 0

/-- `wordHasPattern π w = true` if and only if `π` is an infix of `w`. -/
theorem wordHasPattern_eq_true_iff (π w : List SkewMotzkinStep) :
    wordHasPattern π w = true ↔ π <:+: w := by
  rw [← nonempty_occIndices_iff, wordHasPattern, List.any_eq_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, mem_occIndices.mpr hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, by have := (mem_occIndices.mp hi).1; omega, mem_occIndices.mp hi⟩⟩

private lemma foldl_max_if (L : List ℕ) (p : ℕ → Prop) [DecidablePred p]
    (f : ℕ → ℕ) (init : ℕ) :
    L.foldl (fun acc i ↦ if p i then max acc (f i) else acc) init =
      max init ((L.filter p).toFinset.sup f) := by
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    by_cases ha : p a
    · simp [ha, ih, Finset.sup_insert, max_assoc]
    · simp [ha, ih]

private lemma wordMaxOccHeight_eq_sup (y₀ : ℤ) (π w : List SkewMotzkinStep) :
    wordMaxOccHeight y₀ π w = (occIndices π w).sup (wordOccHeightAt y₀ π w) := by
  rw [wordMaxOccHeight, foldl_max_if, Nat.zero_max]; congr 1; ext i
  simp [mem_occIndices]; omega

/-- At `y₀ = 0`, `wordMaxOccHeight 0 π P.toList` equals `P.patternHeight π`. -/
theorem wordMaxOccHeight_zero_eq (π : List SkewMotzkinStep) (P : SkewMotzkinPath) :
    wordMaxOccHeight 0 π P.toList = P.patternHeight π := by
  rw [wordMaxOccHeight_eq_sup, SkewMotzkinPath.patternHeight_def]; rfl

private lemma endPoint_snd_eq_of_snd_eq {p : ℤ × ℤ} {y₀ : ℤ} (hy : p.2 = y₀)
    (l : List SkewMotzkinStep) :
    (SkewMotzkinStep.endPoint p l).2 = (SkewMotzkinStep.endPoint (0, y₀) l).2 := by
  have hp : (0, y₀) + (p.1, 0) = p := Prod.ext (zero_add p.1) (hy ▸ add_zero y₀)
  have h := SkewMotzkinStep.endPoint_add (0, y₀) (p.1, 0) l
  rw [hp] at h; rw [h]; dsimp; omega

private lemma wordOccHeightAt_zero_path (P : SkewMotzkinPath) (π : List SkewMotzkinStep)
    (i : ℕ) : wordOccHeightAt 0 π P.toList i = P.occHeight π i :=
  Nat.cast_injective (R := ℤ) <| by
    have hcoe := P.coe_occHeight π i
    have hnn : 0 ≤ SkewMotzkinStep.maxOrdinate
        (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)).2
        ((P.toList.drop i).take π.length) := by
      rw [← hcoe]; exact Int.natCast_nonneg _
    rw [wordOccHeightAt, max_eq_right hnn, Int.natAbs_of_nonneg hnn, ← hcoe]

private lemma wordOccHeightAt_subslice {P : SkewMotzkinPath} {u w v : List SkewMotzkinStep}
    (hcat : P.toList = u ++ w ++ v) {y₀ : ℤ}
    (hy : (SkewMotzkinStep.endPoint (0, 0) u).2 = y₀) (π : List SkewMotzkinStep) {j : ℕ}
    (hj : j + π.length ≤ w.length) :
    wordOccHeightAt y₀ π w j = P.occHeight π (u.length + j) :=
  Nat.cast_injective (R := ℤ) <| by
    have htake : P.toList.take (u.length + j) = u ++ w.take j := by
      rw [hcat, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left, List.take_append_of_le_length (by omega)]
    have hdrop : (P.toList.drop (u.length + j)).take π.length = (w.drop j).take π.length := by
      rw [hcat, List.append_assoc, List.drop_append, List.drop_of_length_le (by omega),
        List.nil_append, Nat.add_sub_cancel_left, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega)]
    have hcoe := P.coe_occHeight π (u.length + j)
    rw [htake, hdrop, SkewMotzkinStep.endPoint_append, endPoint_snd_eq_of_snd_eq hy] at hcoe
    have hnn : 0 ≤ SkewMotzkinStep.maxOrdinate
        (SkewMotzkinStep.endPoint (0, y₀) (w.take j)).2 ((w.drop j).take π.length) := by
      rw [← hcoe]; exact Int.natCast_nonneg _
    rw [wordOccHeightAt, max_eq_right hnn, Int.natAbs_of_nonneg hnn, ← hcoe]

private lemma wordMaxOccHeight_subslice_le {P : SkewMotzkinPath} {u w v : List SkewMotzkinStep}
    (hcat : P.toList = u ++ w ++ v) {y₀ : ℤ}
    (hy : (SkewMotzkinStep.endPoint (0, 0) u).2 = y₀) (π : List SkewMotzkinStep) :
    wordMaxOccHeight y₀ π w ≤ P.patternHeight π := by
  rw [wordMaxOccHeight_eq_sup, SkewMotzkinPath.patternHeight_def]
  refine Finset.sup_le fun j hj ↦ ?_
  rcases mem_occIndices.mp hj with ⟨hjlen, hjtake⟩
  have hmem : u.length + j ∈ occIndices π P.toList := mem_occIndices.mpr ⟨by rw [hcat]; simp; omega,
    by rw [hcat, List.append_assoc, List.drop_append, List.drop_of_length_le (by omega),
        List.nil_append, Nat.add_sub_cancel_left, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega), hjtake]⟩
  rw [wordOccHeightAt_subslice hcat hy π hjlen]
  exact Finset.le_sup hmem

private lemma wordMaxOccHeight_lift_step {Q A : SkewMotzkinPath} {π : List SkewMotzkinStep}
    {j : ℕ} (hj : j ∈ occIndices π A.toList) {s : SkewMotzkinStep}
    (hq : Q.toList = .up :: A.toList ++ [s]) :
    Q.occHeight π (j + 1) = A.occHeight π j + 1 :=
  Nat.cast_injective (R := ℤ) <| by
    rcases mem_occIndices.mp hj with ⟨hjlen, _⟩
    have htake : Q.toList.take (j + 1) = .up :: A.toList.take j := by
      rw [hq]; change (.up :: (A.toList ++ [s])).take (j + 1) = _
      rw [List.take_succ_cons, List.take_append_of_le_length (by omega)]
    have hdrop : (Q.toList.drop (j + 1)).take π.length = (A.toList.drop j).take π.length := by
      rw [hq]; change ((.up :: (A.toList ++ [s])).drop (j + 1)).take π.length = _
      rw [List.drop_succ_cons, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega)]
    have hend : (SkewMotzkinStep.endPoint (0, 0) (.up :: A.toList.take j)).2 =
        (SkewMotzkinStep.endPoint (0, 0) (A.toList.take j)).2 + 1 := by
      rw [SkewMotzkinStep.endPoint_cons, zero_add, zero_add, SkewMotzkinStep.dx_up,
        SkewMotzkinStep.dy_up, endPoint_snd_eq_of_snd_eq (y₀ := 1) rfl]
      have hadd := SkewMotzkinStep.endPoint_add (0, 0) (0, 1) (A.toList.take j)
      rw [show ((0 : ℤ), (0 : ℤ)) + (0, 1) = (0, 1) from rfl] at hadd; rw [hadd]; dsimp
    have hQ := Q.coe_occHeight π (j + 1)
    have hA := A.coe_occHeight π j
    rw [htake, hdrop, hend, SkewMotzkinStep.maxOrdinate_add] at hQ
    rw [hQ, Nat.cast_add, hA, Nat.cast_one]

/-- Boundary DP state tracking exact pattern height `h`, occurrence bit `hasPi`, and `π.length - 1`
prefix/suffix step windows. -/
structure DPState : Type where
  /-- Pattern height $h_\pi(P)$ of the path. -/
  h : ℕ
  /-- Boolean indicator recording whether `π` occurs as a contiguous infix of `P.toList`. -/
  hasPi : Bool
  /-- First `k` steps of `P.toList` (for `k = π.length - 1`). -/
  pref : List SkewMotzkinStep
  /-- Last `k` steps of `P.toList` (for `k = π.length - 1`). -/
  suff : List SkewMotzkinStep
  deriving Repr

/-- Decidable equality for `DPState`, exposed for kernel table verification. -/
instance instDecidableEqDPState : DecidableEq DPState := fun a b ↦
  match a, b with
  | ⟨h₁, p₁, pr₁, su₁⟩, ⟨h₂, p₂, pr₂, su₂⟩ =>
    if hh : h₁ = h₂ then
      if hp : p₁ = p₂ then
        if hpr : pr₁ = pr₂ then
          if hsu : su₁ = su₂ then isTrue (by subst hh hp hpr hsu; rfl)
          else isFalse (fun h ↦ hsu (by cases h; rfl))
        else isFalse (fun h ↦ hpr (by cases h; rfl))
      else isFalse (fun h ↦ hp (by cases h; rfl))
    else isFalse (fun h ↦ hh (by cases h; rfl))

/-- Extract `DPState` of a `SkewMotzkinPath` relative to pattern `π`. -/
def stateOfPath (k : ℕ) (π : List SkewMotzkinStep) (P : SkewMotzkinPath) : DPState :=
  { h := P.patternHeight π
    hasPi := decide (π <:+: P.toList)
    pref := P.toList.take k
    suff := P.toList.drop (P.toList.length - k) }

/-- The height field of `stateOfPath k π P` equals `P.patternHeight π`. -/
@[simp] theorem stateOfPath_h (k : ℕ) (π : List SkewMotzkinStep) (P : SkewMotzkinPath) :
    (stateOfPath k π P).h = P.patternHeight π := by unfold stateOfPath; rfl

/-- Empty-path DP state. -/
@[expose] def emptyState : DPState :=
  { h := 0, hasPi := false, pref := [], suff := [] }

/-- Unit flat-step DP state for `F = flatCons 0`. -/
@[expose] def flatZeroState (π : List SkewMotzkinStep) : DPState :=
  { h := 0
    hasPi := decide (π = [.flat])
    pref := ([.flat] : List SkewMotzkinStep).take (π.length - 1)
    suff := ([.flat] : List SkewMotzkinStep).drop (1 - (π.length - 1)) }

/-- Concatenation transition on `DPState` for `A ++ B`. -/
@[expose] def dpConcat (k : ℕ) (π : List SkewMotzkinStep) (a b : DPState) : DPState :=
  let boundary := a.suff ++ b.pref
  let y₀ : ℤ := -(SkewMotzkinStep.endPoint (0, 0) a.suff).2
  { h := max (max a.h b.h) (wordMaxOccHeight y₀ π boundary)
    hasPi := a.hasPi || b.hasPi || wordHasPattern π boundary
    pref := (a.pref ++ b.pref).take k
    suff := (a.suff ++ b.suff).drop ((a.suff ++ b.suff).length - k) }

/-- Arch-lift transition on `DPState` for `U α s` (`s ∈ {.down, .left}`). -/
@[expose] def dpLiftArch (k : ℕ) (π : List SkewMotzkinStep) (s : SkewMotzkinStep)
    (a : DPState) : DPState :=
  if a.pref.length < k then
    let w := .up :: a.pref ++ [s]
    { h := wordMaxOccHeight 0 π w
      hasPi := wordHasPattern π w
      pref := w.take k
      suff := w.drop (w.length - k) }
  else
    let pW := .up :: a.pref
    let sW := a.suff ++ [s]
    let y₁ : ℤ := 1 - (SkewMotzkinStep.endPoint (0, 0) a.suff).2
    { h := max (max (if a.hasPi then a.h + 1 else 0) (wordMaxOccHeight 0 π pW))
        (wordMaxOccHeight y₁ π sW)
      hasPi := a.hasPi || wordHasPattern π pW || wordHasPattern π sW
      pref := pW.take k
      suff := sW.drop (sW.length - k) }

/-- `stateOfPath` of the empty path `0` equals `emptyState`. -/
theorem stateOfPath_zero {π : List SkewMotzkinStep} (hπ : 1 ≤ π.length) :
    stateOfPath (π.length - 1) π 0 = emptyState := by
  have hno : ¬ π <:+: ([] : List SkewMotzkinStep) := fun ⟨u, v, heq⟩ ↦ by
    have := congrArg List.length heq; simp only [List.length_append, List.length_nil] at this; omega
  simp [stateOfPath, emptyState, SkewMotzkinPath.patternHeight_zero, hno]

/-- `stateOfPath` of the unit flat step `flatCons 0` equals `flatZeroState π`. -/
theorem stateOfPath_flatCons_zero {π : List SkewMotzkinStep} (hπ : 1 ≤ π.length) :
    stateOfPath (π.length - 1) π (SkewMotzkinPath.flatCons 0) = flatZeroState π := by
  have hiff : π <:+: ([.flat] : List SkewMotzkinStep) ↔ π = [.flat] := ⟨fun ⟨u, v, heq⟩ ↦ by
    have hl := congrArg List.length heq; simp only [List.length_append, List.length_cons,
      List.length_nil] at hl
    have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
    have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst hu hv; simp [← heq], fun h ↦ ⟨[], [], by simp [h]⟩⟩
  simp [stateOfPath, flatZeroState, SkewMotzkinPath.patternHeight_flatCons_zero, hiff]

private lemma take_append_drop_suffix {α : Type*} (k : ℕ) (a b : List α) :
    (a.drop (a.length - k) ++ b.drop (b.length - k)).drop
      ((a.drop (a.length - k) ++ b.drop (b.length - k)).length - k) =
      (a ++ b).drop ((a ++ b).length - k) := by
  rw [List.drop_append, List.drop_append, List.length_append, List.length_append,
    List.length_drop, List.length_drop, List.drop_drop, List.drop_drop]
  by_cases hb : k ≤ b.length
  · congr 1
    · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
    · congr 1; omega
  · congr 1 <;> congr 1 <;> omega

private lemma take_append_prefix {α : Type*} (k : ℕ) (a b : List α) :
    (a.take k ++ b.take k).take k = (a ++ b).take k := by
  by_cases ha : k ≤ a.length
  · rw [List.take_append_of_le_length (by simp; omega), List.take_take, min_self,
      List.take_append_of_le_length ha]
  · have h1 : a.take k = a := List.take_of_length_le (by omega)
    rw [List.take_append, List.take_append, h1, h1, List.take_take, min_eq_left (by omega)]

/-- Exact concatenation transition law for `stateOfPath` along `P = A ++ B`. -/
theorem stateOfPath_concat {π : List SkewMotzkinStep} (hπ : 1 ≤ π.length)
    {P A B : SkewMotzkinPath} (hcat : P.toList = A.toList ++ B.toList) :
    stateOfPath (π.length - 1) π P =
      dpConcat (π.length - 1) π (stateOfPath (π.length - 1) π A)
        (stateOfPath (π.length - 1) π B) := by
  set k := π.length - 1
  set u := A.toList.take (A.toList.length - k)
  set sA := A.toList.drop (A.toList.length - k)
  set pB := B.toList.take k
  set v := B.toList.drop k
  have hA : A.toList = u ++ sA := (List.take_append_drop _ _).symm
  have hB : B.toList = pB ++ v := (List.take_append_drop _ _).symm
  have hP' : P.toList = u ++ (sA ++ pB) ++ v := by
    simp only [hcat, hA, hB, List.append_assoc]
  have hy : (SkewMotzkinStep.endPoint (0, 0) u).2 = -(SkewMotzkinStep.endPoint (0, 0) sA).2 := by
    have h0 := A.endPoint_snd
    conv_lhs at h0 => rw [hA, SkewMotzkinStep.endPoint_append]
    have hadd := SkewMotzkinStep.endPoint_add (0, 0) (SkewMotzkinStep.endPoint (0, 0) u) sA
    have hz : ((0 : ℤ), (0 : ℤ)) + SkewMotzkinStep.endPoint (0, 0) u =
        SkewMotzkinStep.endPoint (0, 0) u := zero_add _
    rw [hz] at hadd; rw [hadd] at h0; dsimp at h0; omega
  have hcA := (concat_patternHeight_aux hcat π).1
  have hcB := (concat_patternHeight_aux hcat π).2.1
  have hsub := wordMaxOccHeight_subslice_le hP' hy π
  have hcov : ∀ i ∈ occIndices π P.toList, P.occHeight π i ≤ max (max (A.patternHeight π)
      (B.patternHeight π)) (wordMaxOccHeight (-(SkewMotzkinStep.endPoint (0, 0) sA).2) π
        (sA ++ pB)) := fun i hi ↦ by
    have hilen := (mem_occIndices.mp hi).1
    by_cases h1 : i + π.length ≤ A.toList.length
    · have hiA : i ∈ occIndices π A.toList := mem_occIndices.mpr ⟨h1, by
        have := (mem_occIndices.mp hi).2
        rw [hcat, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp; omega)] at this; exact this⟩
      have heq := (wordOccHeightAt_zero_path A π i).symm.trans
        (wordOccHeightAt_subslice (P := P) (u := []) (w := A.toList) (v := B.toList)
          (by simpa using hcat) rfl π h1)
      rw [List.length_nil, Nat.zero_add] at heq
      rw [← heq]
      exact (SkewMotzkinPath.occHeight_le_patternHeight hiA).trans
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · by_cases h2 : A.toList.length ≤ i
      · have hjB : i - A.toList.length ∈ occIndices π B.toList := mem_occIndices.mpr
          ⟨by rw [hcat, List.length_append] at hilen; omega, by
            have := (mem_occIndices.mp hi).2
            rw [hcat, List.drop_append, List.drop_of_length_le h2, List.nil_append] at this
            exact this⟩
        have heq := (wordOccHeightAt_zero_path B π (i - A.toList.length)).symm.trans
          (wordOccHeightAt_subslice (P := P) (u := A.toList) (w := B.toList) (v := [])
            (by simpa using hcat) A.endPoint_snd π (mem_occIndices.mp hjB).1)
        rw [Nat.add_sub_cancel' h2] at heq
        rw [← heq]
        exact (SkewMotzkinPath.occHeight_le_patternHeight hjB).trans
          (le_trans (le_max_right _ _) (le_max_left _ _))
      · have hu_le : u.length ≤ i := by simp only [u, List.length_take]; omega
        have hp_le : i + π.length ≤ u.length + (sA.length + pB.length) := by
          simp only [u, sA, pB, List.length_take, List.length_drop]
          rw [hcat, List.length_append] at hilen; omega
        have hj : i - u.length ∈ occIndices π (sA ++ pB) := mem_occIndices.mpr
          ⟨by rw [List.length_append]; omega, by
            have hdrop : P.toList.drop i = ((sA ++ pB).drop (i - u.length)) ++ v := by
              rw [hP', List.append_assoc, List.drop_append, List.drop_of_length_le hu_le,
                List.nil_append, List.drop_append_of_le_length (by rw [List.length_append]; omega)]
            have := (mem_occIndices.mp hi).2
            rw [hdrop, List.take_append_of_le_length (by simp; omega)] at this; exact this⟩
        have heq := wordOccHeightAt_subslice hP' hy π (mem_occIndices.mp hj).1
        rw [Nat.add_sub_cancel' hu_le] at heq
        rw [← heq, wordMaxOccHeight_eq_sup]
        exact (Finset.le_sup hj).trans (le_max_right _ _)
  have hh : P.patternHeight π = max (max (A.patternHeight π) (B.patternHeight π))
      (wordMaxOccHeight (-(SkewMotzkinStep.endPoint (0, 0) sA).2) π (sA ++ pB)) :=
    le_antisymm (SkewMotzkinPath.patternHeight_def _ _ ▸ Finset.sup_le hcov)
      (max_le (max_le hcA hcB) hsub)
  have hpi : decide (π <:+: P.toList) =
      (decide (π <:+: A.toList) || decide (π <:+: B.toList) ||
        wordHasPattern π (sA ++ pB)) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, wordHasPattern_eq_true_iff]
    constructor
    · intro hinf
      rcases nonempty_occIndices_iff.mpr hinf with ⟨i, hi⟩
      have hilen := (mem_occIndices.mp hi).1
      by_cases h1 : i + π.length ≤ A.toList.length
      · exact Or.inl (Or.inl (nonempty_occIndices_iff.mp ⟨i, mem_occIndices.mpr ⟨h1, by
          have := (mem_occIndices.mp hi).2
          rw [hcat, List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)] at this; exact this⟩⟩))
      · by_cases h2 : A.toList.length ≤ i
        · exact Or.inl (Or.inr (nonempty_occIndices_iff.mp ⟨i - A.toList.length, mem_occIndices.mpr
            ⟨by rw [hcat, List.length_append] at hilen; omega, by
              have := (mem_occIndices.mp hi).2
              rw [hcat, List.drop_append, List.drop_of_length_le h2, List.nil_append] at this
              exact this⟩⟩))
        · have hu_le : u.length ≤ i := by simp only [u, List.length_take]; omega
          have hp_le : i + π.length ≤ u.length + (sA.length + pB.length) := by
            simp only [u, sA, pB, List.length_take, List.length_drop]
            rw [hcat, List.length_append] at hilen; omega
          refine Or.inr (nonempty_occIndices_iff.mp ⟨i - u.length, mem_occIndices.mpr
            ⟨by rw [List.length_append]; omega, ?_⟩⟩)
          have hdrop : P.toList.drop i = ((sA ++ pB).drop (i - u.length)) ++ v := by
            rw [hP', List.append_assoc, List.drop_append, List.drop_of_length_le hu_le,
              List.nil_append, List.drop_append_of_le_length (by rw [List.length_append]; omega)]
          have h := (mem_occIndices.mp hi).2
          rwa [hdrop, List.take_append_of_le_length (by simp; omega)] at h
    · rintro ((⟨a, b, heq⟩ | ⟨a, b, heq⟩) | ⟨a, b, heq⟩)
      · exact ⟨a, b ++ B.toList, by simp [hcat, ← heq]⟩
      · exact ⟨A.toList ++ a, b, by simp [hcat, ← heq]⟩
      · exact ⟨u ++ a, b ++ v, by rw [hP']; simp [← heq]⟩
  rw [stateOfPath, dpConcat, hh, hpi]
  simp only [stateOfPath, sA, pB, hcat, take_append_prefix, take_append_drop_suffix]

/-- Exact arch-lift transition law for `stateOfPath` along `Q = U A s`. -/
theorem stateOfPath_arch {π : List SkewMotzkinStep} (hπ : 1 ≤ π.length)
    (s : SkewMotzkinStep) {Q A : SkewMotzkinPath} (hq : Q.toList = .up :: A.toList ++ [s]) :
    stateOfPath (π.length - 1) π Q =
      dpLiftArch (π.length - 1) π s (stateOfPath (π.length - 1) π A) := by
  set k := π.length - 1
  simp only [stateOfPath, dpLiftArch, List.length_take]
  by_cases hlt : min k A.toList.length < k
  · have htake : A.toList.take k = A.toList := List.take_of_length_le (by omega)
    have hpi : decide (π <:+: Q.toList) = wordHasPattern π Q.toList :=
      Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (wordHasPattern_eq_true_iff π Q.toList).symm)
    simp only [hlt, ↓reduceIte, htake, ← hq, wordMaxOccHeight_zero_eq, hpi]
  · have hkA : k ≤ A.toList.length := by omega
    simp only [hlt, ↓reduceIte]
    set pW := .up :: A.toList.take k
    set sA := A.toList.drop (A.toList.length - k)
    set sW := sA ++ [s]
    set u := A.toList.take (A.toList.length - k)
    have hA : A.toList = u ++ sA := (List.take_append_drop _ _).symm
    have hQ1 : Q.toList = pW ++ (A.toList.drop k ++ [s]) := by
      rw [hq]; conv_lhs => rw [← List.take_append_drop k A.toList]
      simp only [pW, List.cons_append, List.append_assoc]
    have hQ2 : Q.toList = (.up :: u) ++ sW ++ [] := by
      rw [hq]; simp [hA, sW]
    have hy0 : (SkewMotzkinStep.endPoint (0, 0) ([] : List SkewMotzkinStep)).2 = 0 := rfl
    have hy1 : (SkewMotzkinStep.endPoint (0, 0) (.up :: u)).2 =
        1 - (SkewMotzkinStep.endPoint (0, 0) sA).2 := by
      have h0 := A.endPoint_snd
      conv_lhs at h0 => rw [hA, SkewMotzkinStep.endPoint_append]
      have hadd1 := SkewMotzkinStep.endPoint_add (0, 0) (SkewMotzkinStep.endPoint (0, 0) u) sA
      have hz1 : ((0 : ℤ), (0 : ℤ)) + SkewMotzkinStep.endPoint (0, 0) u =
          SkewMotzkinStep.endPoint (0, 0) u := zero_add _
      rw [hz1] at hadd1; rw [hadd1] at h0; dsimp at h0
      rw [SkewMotzkinStep.endPoint_cons, zero_add, zero_add, SkewMotzkinStep.dx_up,
        SkewMotzkinStep.dy_up, endPoint_snd_eq_of_snd_eq (y₀ := 1) rfl]
      have hadd2 := SkewMotzkinStep.endPoint_add (0, 0) (0, 1) u
      rw [show ((0 : ℤ), (0 : ℤ)) + (0, 1) = (0, 1) from rfl] at hadd2; rw [hadd2]; dsimp; omega
    have hp_le : wordMaxOccHeight 0 π pW ≤ Q.patternHeight π :=
      wordMaxOccHeight_subslice_le (by simpa using hQ1) hy0 π
    have hs_le : wordMaxOccHeight (1 - (SkewMotzkinStep.endPoint (0, 0) sA).2) π sW ≤
        Q.patternHeight π :=
      wordMaxOccHeight_subslice_le hQ2 hy1 π
    have hA_le : (if decide (π <:+: A.toList) then A.patternHeight π + 1 else 0) ≤
        Q.patternHeight π := by
      split_ifs with hinf
      · have hpi := of_decide_eq_true hinf
        rcases SkewMotzkinPath.exists_mem_occIndices_eq_patternHeight hpi with ⟨j, hj, hjval⟩
        have hlenj := (mem_occIndices.mp hj).1
        have hj1 : j + 1 ∈ occIndices π Q.toList := mem_occIndices.mpr ⟨by rw [hq]; simp; omega, by
          rw [hq]; change (((.up :: (A.toList ++ [s])).drop (j + 1)).take π.length) = π
          rw [List.drop_succ_cons, List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)]
          exact (mem_occIndices.mp hj).2⟩
        have hlift := wordMaxOccHeight_lift_step hj hq
        rw [← hjval, ← hlift]; exact SkewMotzkinPath.occHeight_le_patternHeight hj1
      · exact Nat.zero_le _
    have hcov : ∀ i ∈ occIndices π Q.toList, Q.occHeight π i ≤
        max (max (if decide (π <:+: A.toList) then A.patternHeight π + 1 else 0)
          (wordMaxOccHeight 0 π pW))
          (wordMaxOccHeight (1 - (SkewMotzkinStep.endPoint (0, 0) sA).2) π sW) := fun i hi ↦ by
      have hilen := (mem_occIndices.mp hi).1
      rw [hq, List.length_append, List.length_cons, List.length_singleton] at hilen
      by_cases hi0 : i = 0
      · subst hi0
        have hp0 : 0 ∈ occIndices π pW := mem_occIndices.mpr ⟨by simp [pW]; omega, by
          have h := (mem_occIndices.mp hi).2
          rw [hQ1, List.drop_zero, List.take_append_of_le_length (by simp [pW]; omega)] at h
          rw [List.drop_zero]; exact h⟩
        have heq := wordOccHeightAt_subslice (P := Q) (u := []) (v := A.toList.drop k ++ [s])
          (by simpa using hQ1) hy0 π (mem_occIndices.mp hp0).1
        rw [List.length_nil, Nat.zero_add] at heq
        rw [← heq, wordMaxOccHeight_eq_sup]
        exact (Finset.le_sup hp0).trans (le_trans (le_max_right _ _) (le_max_left _ _))
      · by_cases hiA : i + π.length ≤ A.toList.length + 1
        · have hj : i - 1 ∈ occIndices π A.toList := mem_occIndices.mpr ⟨by omega, by
            have h := (mem_occIndices.mp hi).2
            rw [hq] at h
            change (((.up :: (A.toList ++ [s])).drop i).take π.length) = π at h
            rw [show i = (i - 1) + 1 by omega, List.drop_succ_cons,
              List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp; omega)] at h
            exact h⟩
          have hinfA : decide (π <:+: A.toList) = true :=
            decide_eq_true (nonempty_occIndices_iff.mp ⟨i - 1, hj⟩)
          have hlift := wordMaxOccHeight_lift_step hj hq
          rw [Nat.sub_add_cancel (by omega)] at hlift
          rw [hlift]
          have hle := Nat.succ_le_succ (SkewMotzkinPath.occHeight_le_patternHeight hj)
          simp only [hinfA, ↓reduceIte]
          exact hle.trans (le_trans (le_max_left _ _) (le_max_left _ _))
        · have hu_le : (.up :: u).length ≤ i := by
            simp only [u, List.length_cons, List.length_take]; omega
          have hj : i - (.up :: u).length ∈ occIndices π sW := mem_occIndices.mpr ⟨by
            simp only [u, sW, sA, List.length_cons, List.length_take, List.length_append,
              List.length_drop]; omega, by
            have h := (mem_occIndices.mp hi).2
            rw [hQ2, List.append_nil, List.drop_append, List.drop_of_length_le hu_le,
              List.nil_append] at h
            exact h⟩
          have heq := wordOccHeightAt_subslice hQ2 hy1 π (mem_occIndices.mp hj).1
          rw [Nat.add_sub_cancel' hu_le] at heq
          rw [← heq]
          exact (Finset.le_sup hj).trans (by rw [← wordMaxOccHeight_eq_sup]; exact le_max_right _ _)
    have hh : Q.patternHeight π = max (max (if decide (π <:+: A.toList) then A.patternHeight π + 1
        else 0) (wordMaxOccHeight 0 π pW))
        (wordMaxOccHeight (1 - (SkewMotzkinStep.endPoint (0, 0) sA).2) π sW) :=
      le_antisymm (SkewMotzkinPath.patternHeight_def _ _ ▸ Finset.sup_le hcov)
        (max_le (max_le hA_le hp_le) hs_le)
    have hpi : decide (π <:+: Q.toList) =
        (decide (π <:+: A.toList) || wordHasPattern π pW || wordHasPattern π sW) := by
      rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq,
        wordHasPattern_eq_true_iff]
      constructor
      · intro hinf; rcases nonempty_occIndices_iff.mpr hinf with ⟨i, hi⟩
        have hilen := (mem_occIndices.mp hi).1
        rw [hq, List.length_append, List.length_cons, List.length_singleton] at hilen
        by_cases hi0 : i = 0
        · subst hi0; refine Or.inl (Or.inr (nonempty_occIndices_iff.mp ⟨0, mem_occIndices.mpr
            ⟨by simp [pW]; omega, by
              have h := (mem_occIndices.mp hi).2
              rw [hQ1, List.drop_zero, List.take_append_of_le_length (by simp [pW]; omega)] at h
              rw [List.drop_zero]; exact h⟩⟩))
        · by_cases hiA : i + π.length ≤ A.toList.length + 1
          · refine Or.inl (Or.inl (nonempty_occIndices_iff.mp ⟨i - 1, mem_occIndices.mpr
              ⟨by omega, by
                have h := (mem_occIndices.mp hi).2
                rw [hq] at h
                change (((.up :: (A.toList ++ [s])).drop i).take π.length) = π at h
                rw [show i = (i - 1) + 1 by omega, List.drop_succ_cons,
                  List.drop_append_of_le_length (by omega),
                  List.take_append_of_le_length (by simp; omega)] at h
                exact h⟩⟩))
          · have hu_le : (.up :: u).length ≤ i := by
              simp only [u, List.length_cons, List.length_take]; omega
            refine Or.inr (nonempty_occIndices_iff.mp ⟨i - (.up :: u).length, mem_occIndices.mpr
              ⟨by simp only [u, sW, sA, List.length_cons, List.length_take, List.length_append,
                  List.length_drop]; omega, by
                have h := (mem_occIndices.mp hi).2
                rw [hQ2, List.append_nil, List.drop_append, List.drop_of_length_le hu_le,
                  List.nil_append] at h
                exact h⟩⟩)
      · rintro ((⟨a, b, heq⟩ | ⟨a, b, heq⟩) | ⟨a, b, heq⟩)
        · exact ⟨.up :: a, b ++ [s], by rw [hq]; simp [← heq]⟩
        · exact ⟨a, b ++ (A.toList.drop k ++ [s]), by rw [hQ1]; simp [← heq]⟩
        · exact ⟨(.up :: u) ++ a, b, by rw [hQ2]; simp [← heq]⟩
    have hpref : Q.toList.take k = pW.take k := by
      rw [hQ1, List.take_append_of_le_length (by simp [pW]; omega)]
    have hsuff : Q.toList.drop (Q.toList.length - k) = sW.drop (sW.length - k) := by
      have hlen : (.up :: u).length + sW.length - k = (.up :: u).length + (sW.length - k) := by
        simp only [sW, sA, List.length_append, List.length_drop, List.length_singleton]; omega
      rw [hQ2, List.append_nil, List.length_append, hlen, List.drop_append,
        List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
    rw [hh, hpi, hpref, hsuff]
    simp only [pW, sW, sA]
    rfl

end Papers.arxiv_2110_02831
