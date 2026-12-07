module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.DPTableData1
public import Papers.arxiv_2104_10005.DPTableData2
public import Papers.arxiv_2104_10005.DPTableData3
public import Papers.arxiv_2104_10005.DPTableData4
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic

/-!
# Dynamic-Programming Table Evaluation and Post-Fixed-Point Checker

This module defines the unpacked dynamic-programming certificate table `dpNat`, its signed
extension `evalT`, the continuous lower bound `dpBound`, the fast linear-cursor kernel checker
`checkRowsRange`, its soundness theorem `checkRowsRange_sound`, and the one-dimensional
concavity lemma `sub_div_sqrt_le_of_endpoints` under standard Lean axioms.

## Source correspondence

- `editedarxivjune.tex`:
  - Section 3.4 (dynamic-programming lower bound `D(α, β)`):
    `dpNat`, `evalT`, `dpBound`, `checkRowsRange`, `checkRowsRange_sound`,
    `sub_div_sqrt_le_of_endpoints`.
-/

public section

namespace Papers.arxiv_2104_10005

/-! ### Packed Table Lookup and Unpacking -/

/-- Extract the `k`-th 16-bit little-endian entry from a list of 16-entry packed words. -/
@[expose] def getPacked (words : List Nat) (k : Nat) : Nat :=
  ((words.getD (k / 16) 0) / (65536 ^ (k % 16))) % 65536

/-- Packed 16-bit certificate row for `ia ∈ [40, 199]`, and `[]` outside this range. -/
@[expose] def rowPacked (ia : Nat) : List Nat :=
  if Nat.ble ia 39 then []
  else if Nat.ble ia 79 then
    ([rowPacked40, rowPacked41, rowPacked42, rowPacked43, rowPacked44, rowPacked45, rowPacked46,
      rowPacked47, rowPacked48, rowPacked49, rowPacked50, rowPacked51, rowPacked52, rowPacked53,
      rowPacked54, rowPacked55, rowPacked56, rowPacked57, rowPacked58, rowPacked59, rowPacked60,
      rowPacked61, rowPacked62, rowPacked63, rowPacked64, rowPacked65, rowPacked66, rowPacked67,
      rowPacked68, rowPacked69, rowPacked70, rowPacked71, rowPacked72, rowPacked73, rowPacked74,
      rowPacked75, rowPacked76, rowPacked77, rowPacked78, rowPacked79]).getD (ia - 40) []
  else if Nat.ble ia 119 then
    ([rowPacked80, rowPacked81, rowPacked82, rowPacked83, rowPacked84, rowPacked85, rowPacked86,
      rowPacked87, rowPacked88, rowPacked89, rowPacked90, rowPacked91, rowPacked92, rowPacked93,
      rowPacked94, rowPacked95, rowPacked96, rowPacked97, rowPacked98, rowPacked99, rowPacked100,
      rowPacked101, rowPacked102, rowPacked103, rowPacked104, rowPacked105, rowPacked106,
      rowPacked107, rowPacked108, rowPacked109, rowPacked110, rowPacked111, rowPacked112,
      rowPacked113, rowPacked114, rowPacked115, rowPacked116, rowPacked117, rowPacked118,
      rowPacked119]).getD (ia - 80) []
  else if Nat.ble ia 159 then
    ([rowPacked120, rowPacked121, rowPacked122, rowPacked123, rowPacked124, rowPacked125,
      rowPacked126, rowPacked127, rowPacked128, rowPacked129, rowPacked130, rowPacked131,
      rowPacked132, rowPacked133, rowPacked134, rowPacked135, rowPacked136, rowPacked137,
      rowPacked138, rowPacked139, rowPacked140, rowPacked141, rowPacked142, rowPacked143,
      rowPacked144, rowPacked145, rowPacked146, rowPacked147, rowPacked148, rowPacked149,
      rowPacked150, rowPacked151, rowPacked152, rowPacked153, rowPacked154, rowPacked155,
      rowPacked156, rowPacked157, rowPacked158, rowPacked159]).getD (ia - 120) []
  else if Nat.ble ia 199 then
    ([rowPacked160, rowPacked161, rowPacked162, rowPacked163, rowPacked164, rowPacked165,
      rowPacked166, rowPacked167, rowPacked168, rowPacked169, rowPacked170, rowPacked171,
      rowPacked172, rowPacked173, rowPacked174, rowPacked175, rowPacked176, rowPacked177,
      rowPacked178, rowPacked179, rowPacked180, rowPacked181, rowPacked182, rowPacked183,
      rowPacked184, rowPacked185, rowPacked186, rowPacked187, rowPacked188, rowPacked189,
      rowPacked190, rowPacked191, rowPacked192, rowPacked193, rowPacked194, rowPacked195,
      rowPacked196, rowPacked197, rowPacked198, rowPacked199]).getD (ia - 160) []
  else []

/-- Scaled integer DP table entry `dpNat ia k` (scaled by `65536`). -/
@[expose] def dpNat (ia k : Nat) : Nat :=
  if 40 ≤ ia ∧ ia ≤ 199 ∧ k < 445 then getPacked (rowPacked ia) k
  else if ia = 200 ∧ k ≤ 199 then getPacked rowPacked199 k
  else 0

/-- Signed-threshold table lookup `evalT ia k`, returning `32768` (`= 1 / 2 * 65536`) for
negative `k` and `dpNat ia k.toNat` otherwise. -/
@[expose] def evalT (ia : Nat) (k : Int) : Nat :=
  if k < 0 then 32768 else dpNat ia k.toNat

@[simp] theorem evalT_of_neg {ia : Nat} {k : Int} (hk : k < 0) :
    evalT ia k = 32768 := by simp [evalT, hk]

@[simp] theorem evalT_of_nonneg {ia : Nat} {k : Int} (hk : 0 ≤ k) :
    evalT ia k = dpNat ia k.toNat := by simp [evalT, not_lt.mpr hk]

theorem evalT_natCast (ia k : Nat) :
    evalT ia (k : Int) = dpNat ia k := by simp [evalT]

private theorem rowPacked_199 : rowPacked 199 = rowPacked199 := rfl

theorem dpNat_eq_zero_of_ge_445 {ia k : Nat} (hk : 445 ≤ k) : dpNat ia k = 0 := by
  unfold dpNat; split_ifs <;> omega

theorem dpNat_eq_zero_of_gt_200 {ia k : Nat} (hia : 200 < ia) : dpNat ia k = 0 := by
  unfold dpNat; split_ifs <;> omega

/-- `dpNat 200 k = 0` whenever `200 ≤ k`. -/
theorem dpNat_200_eq_zero {k : Nat} (hk : 200 ≤ k) : dpNat 200 k = 0 := by
  unfold dpNat; split_ifs <;> omega

theorem dpNat_200_eq_199 {k : Nat} (hk : k ≤ 199) : dpNat 200 k = dpNat 199 k := by
  have h1 : dpNat 200 k = getPacked rowPacked199 k := by unfold dpNat; split_ifs <;> omega
  have h2 : dpNat 199 k = getPacked (rowPacked 199) k := by unfold dpNat; split_ifs <;> omega
  rw [h1, h2, rowPacked_199]

theorem dpNat_200_le_199 (k : Nat) : dpNat 200 k ≤ dpNat 199 k := by
  by_cases hk : k ≤ 199
  · rw [dpNat_200_eq_199 hk]
  · have : dpNat 200 k = 0 := by unfold dpNat; split_ifs <;> omega
    omega

/-- Unpack `n` 16-bit little-endian entries from a single packed word `w`. -/
@[expose] def unpackWordN (w : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => (w % 65536) :: unpackWordN (w / 65536) n

/-- Unpack all 16-bit little-endian entries from a list of 16-entry packed words. -/
@[expose] def unpackWords : List Nat → List Nat
  | [] => []
  | w :: ws => unpackWordN w 16 ++ unpackWords ws

/-- Unpacked row of `dpNat ia` values (`445` entries for `40 ≤ ia ≤ 199`, `200` for `ia = 200`). -/
@[expose] def dpRowList (ia : Nat) : List Nat :=
  if Nat.ble ia 39 then []
  else if Nat.ble ia 199 then (unpackWords (rowPacked ia)).take 445
  else if Nat.beq ia 200 then (unpackWords rowPacked199).take 200
  else []

private theorem unpackWordN_length (w n : Nat) : (unpackWordN w n).length = n := by
  induction n generalizing w with | zero => rfl | succ n ih => simp [unpackWordN, ih]

private theorem getD_unpackWordN (w n j : Nat) (hj : j < n) :
    (unpackWordN w n).getD j 0 = (w / (65536 ^ j)) % 65536 := by
  induction n generalizing w j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [unpackWordN]
    | succ j =>
      simp only [unpackWordN, List.getD_cons_succ]
      rw [ih (w / 65536) j (by omega), Nat.div_div_eq_div_mul, Nat.mul_comm 65536, ← Nat.pow_succ]

private theorem getD_append_eq (l₁ l₂ : List Nat) (k : Nat) :
    (l₁ ++ l₂).getD k 0 = if k < l₁.length then l₁.getD k 0 else l₂.getD (k - l₁.length) 0 := by
  induction l₁ generalizing k with
  | nil => simp
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.cons_append, List.getD_cons_succ, List.length_cons,
        Nat.add_lt_add_iff_right, Nat.succ_sub_succ_eq_sub]; exact ih k

private theorem getD_unpackWords (words : List Nat) (k : Nat) :
    (unpackWords words).getD k 0 = getPacked words k := by
  induction words generalizing k with
  | nil => simp [unpackWords, getPacked]
  | cons w ws ih =>
    simp only [unpackWords, getD_append_eq, unpackWordN_length]
    split_ifs with hk
    · rw [getD_unpackWordN w 16 k hk]; simp [getPacked, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    · rw [ih (k - 16)]
      have hdiv : (k - 16) / 16 + 1 = k / 16 := by omega
      have hmod : (k - 16) % 16 = k % 16 := by omega
      simp only [getPacked, hmod, ← hdiv, List.getD_cons_succ]

private theorem getD_take_eq (l : List Nat) (n k : Nat) :
    (l.take n).getD k 0 = if k < n then l.getD k 0 else 0 := by
  induction n generalizing l k with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      cases k with
      | zero => simp
      | succ k => simp only [List.take_succ_cons, List.getD_cons_succ, Nat.add_lt_add_iff_right]
                  exact ih as k

/-- Lookup in `dpRowList ia` agrees with `dpNat ia` at every index `k`. -/
theorem getD_dpRowList (ia k : Nat) : (dpRowList ia).getD k 0 = dpNat ia k := by
  unfold dpRowList dpNat
  by_cases h1 : ia ≤ 39
  · simp [Nat.ble_eq.mpr h1, show ¬ (40 ≤ ia ∧ ia ≤ 199 ∧ k < 445) by omega,
      show ¬ (ia = 200 ∧ k ≤ 199) by omega]
  · have hb1 : Nat.ble ia 39 = false :=
    Bool.eq_false_iff.mpr (fun h ↦ by rw [Nat.ble_eq] at h; omega)
    by_cases h2 : ia ≤ 199
    · simp only [hb1, Nat.ble_eq.mpr h2, Bool.false_eq_true, ↓reduceIte,
        getD_take_eq, getD_unpackWords]
      by_cases hk : k < 445
      · simp [hk, show 40 ≤ ia ∧ ia ≤ 199 ∧ k < 445 by omega]
      · simp [hk, show ¬ (ia = 200 ∧ k ≤ 199) by omega]
    · have hb2 : Nat.ble ia 199 = false :=
      Bool.eq_false_iff.mpr (fun h ↦ by rw [Nat.ble_eq] at h; omega)
      by_cases h3 : ia = 200
      · subst h3
        rw [show (if Nat.ble 200 39 then [] else if Nat.ble 200 199 then
            (unpackWords (rowPacked 200)).take 445 else if Nat.beq 200 200 then
            (unpackWords rowPacked199).take 200 else []) =
            (unpackWords rowPacked199).take 200 from rfl, getD_take_eq, getD_unpackWords]
        by_cases hk : k ≤ 199
        · simp [show k < 200 by omega, hk]
        · simp [show ¬ k < 200 by omega, hk]
      · have hb3 : Nat.beq ia 200 = false :=
        Bool.eq_false_iff.mpr (fun h ↦ by rw [Nat.beq_eq] at h; omega)
        simp [hb1, hb2, hb3, h2, h3]

/-! ### Fast Linear-Cursor Kernel Checker and Soundness -/

/-- Tail-recursive list drop for fast kernel reduction. -/
@[expose] def dropFast : Nat → List Nat → List Nat
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => dropFast n l

private theorem getD_dropFast (n : Nat) (l : List Nat) (j : Nat) :
    (dropFast n l).getD j 0 = l.getD (n + j) 0 := by
  induction n generalizing l with
  | zero => simp [dropFast]
  | succ n ih =>
    cases l with | nil => simp [dropFast] | cons a as =>
      simp only [dropFast, Nat.succ_add, List.getD_cons_succ]; exact ih as

private theorem headD_eq_getD_zero (l : List Nat) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl

/-- Advance `q` by at most `fuel` steps until `rhs ≤ q * q * rad`. -/
@[expose] def advQ : Nat → Nat → Nat → Nat → Nat
  | 0, q, _, _ => q
  | fuel + 1, q, rhs, rad =>
    if Nat.ble rhs (q * q * rad) then q else advQ fuel (q + 1) rhs rad

private theorem advQ_ge (fuel q rhs rad : Nat) : q ≤ advQ fuel q rhs rad := by
  induction fuel generalizing q with
  | zero => simp [advQ]
  | succ fuel ih =>
    simp only [advQ]; split_ifs
    · exact Nat.le_refl q
    · exact Nat.le_trans (Nat.le_succ q) (ih (q + 1))

private theorem advQ_le (fuel q rhs rad : Nat) : advQ fuel q rhs rad ≤ q + fuel := by
  induction fuel generalizing q with
  | zero => simp [advQ]
  | succ fuel ih =>
    simp only [advQ]
    split_ifs
    · omega
    · have := ih (q + 1); omega

private theorem advQ_spec_of_lt (fuel q rhs rad : Nat)
    (hlt : advQ fuel q rhs rad < q + fuel) :
    rhs ≤ advQ fuel q rhs rad * advQ fuel q rhs rad * rad := by
  induction fuel generalizing q with
  | zero => simp only [advQ, Nat.add_zero] at hlt; omega
  | succ fuel ih =>
    simp only [advQ] at hlt ⊢
    cases h : Nat.ble rhs (q * q * rad) with
    | true => simp only [↓reduceIte]; exact Nat.le_of_ble_eq_true h
    | false => simp only [h, Bool.false_eq_true, ↓reduceIte] at hlt ⊢; exact ih (q + 1) (by omega)

private theorem advQ_step {q rhs rad : Nat} (hq : q ≤ 445) :
    let q' := advQ (445 - q) q rhs rad
    q ≤ q' ∧ q' ≤ 445 ∧ (q' < 445 → rhs ≤ q' * q' * rad) :=
  ⟨advQ_ge _ _ _ _, by have := advQ_le (445 - q) q rhs rad; omega,
    fun h => advQ_spec_of_lt _ _ _ _ (by omega)⟩

private theorem dropFast_step {ia' q q' : Nat} {t : List Nat}
    (ht : ∀ j, t.getD j 0 = dpNat ia' (q + j)) (hle : q ≤ q') :
    (∀ j, (dropFast (q' - q) t).getD j 0 = dpNat ia' (q' + j)) ∧
    (dropFast (q' - q) t).headD 0 = dpNat ia' q' :=
  ⟨fun j => by rw [getD_dropFast, ht]; congr 1; omega,
   by rw [headD_eq_getD_zero, getD_dropFast, ht]; congr 1; omega⟩

/-- Smallest nonnegative integer `q` satisfying `40000 * num^2 ≤ q^2 * rad` (when `0 < rad`). -/
@[expose] def ceilDivSqrt (num rad : Nat) : Nat :=
  advQ (200 * num) 0 (40000 * num * num) rad

/-- Soundness of `ceilDivSqrt`: `40000 * num^2 ≤ (ceilDivSqrt num rad)^2 * rad` whenever
`0 < rad`. -/
theorem ceilDivSqrt_spec {num rad : Nat} (hrad : 0 < rad) :
    40000 * num * num ≤ ceilDivSqrt num rad * ceilDivSqrt num rad * rad := by
  unfold ceilDivSqrt
  by_cases hlt : advQ (200 * num) 0 (40000 * num * num) rad < 0 + 200 * num
  · exact advQ_spec_of_lt _ _ _ _ hlt
  · have hle := advQ_le (200 * num) 0 (40000 * num * num) rad
    rw [show advQ (200 * num) 0 (40000 * num * num) rad = 200 * num by omega]; nlinarith

/-- Check that a list of natural numbers is non-increasing. -/
@[expose] def checkAntitone : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble b a && checkAntitone (b :: rest)

private theorem checkAntitone_sound {l : List Nat} (h : checkAntitone l = true) (k : Nat) :
    l.getD (k + 1) 0 ≤ l.getD k 0 := by
  induction l generalizing k with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => cases k <;> simp
    | cons b rest' =>
      simp only [checkAntitone, Bool.and_eq_true, Nat.ble_eq] at h
      cases k with | zero => exact h.1 | succ k => exact ih h.2 k

/-- Soundness of `checkAntitone` applied to `dpRowList ia`. -/
theorem checkAntitone_dpRowList_sound {ia : Nat}
    (h : checkAntitone (dpRowList ia) = true) (k : Nat) :
    dpNat ia (k + 1) ≤ dpNat ia k := by
  rw [← getD_dpRowList ia (k + 1), ← getD_dpRowList ia k]; exact checkAntitone_sound h k

/-- Check pointwise `l₁ ≤ l₂` (with zero-padding on the right). -/
@[expose] def checkLeList : List Nat → List Nat → Bool
  | [], _ => true
  | a :: as, [] => Nat.beq a 0 && checkLeList as []
  | a :: as, b :: bs => Nat.ble a b && checkLeList as bs

private theorem checkLeList_sound {l₁ l₂ : List Nat} (h : checkLeList l₁ l₂ = true) (k : Nat) :
    l₁.getD k 0 ≤ l₂.getD k 0 := by
  induction l₁ generalizing l₂ k with
  | nil => simp
  | cons a as ih =>
    cases l₂ with
    | nil =>
      simp only [checkLeList, Bool.and_eq_true, Nat.beq_eq] at h
      cases k with | zero => simp [h.1] | succ k => exact ih h.2 k
    | cons b bs =>
      simp only [checkLeList, Bool.and_eq_true, Nat.ble_eq] at h
      cases k with | zero => exact h.1 | succ k => exact ih h.2 k

/-- Linear-cursor DP post-fixed-point check across all `k = 0..444` of row `ia`. -/
@[expose] def checkRowDP (ia rad radPrev k : Nat)
    (cur : List Nat) (qP : Nat) (tailP : List Nat)
    (qM1 qM2 qM : Nat) (tailM : List Nat) : Bool :=
  match cur with
  | [] => Nat.beq k 445
  | v :: rest =>
    let qP' := advQ (445 - qP) qP (40000 * (k + ia) * (k + ia)) rad
    let tailP' := dropFast (qP' - qP) tailP
    let valP := tailP'.headD 0
    if Nat.ble k (ia - 1) then
      Nat.ble (2 * v) (32768 + valP) &&
        checkRowDP ia rad radPrev (k + 1) rest qP' tailP' qM1 qM2 qM tailM
    else
      let qM1' := advQ (445 - qM1) qM1 (40000 * (k - (ia - 1)) * (k - (ia - 1))) radPrev
      let qM2' := advQ (445 - qM2) qM2 (40000 * (k - ia) * (k - ia)) rad
      let qM' := if Nat.ble qM1' qM2' then qM2' else qM1'
      let tailM' := dropFast (qM' - qM) tailM
      let valM := tailM'.headD 0
      Nat.ble (2 * v) (valM + valP) &&
        checkRowDP ia rad radPrev (k + 1) rest qP' tailP' qM1' qM2' qM' tailM'

/-- Check column antitonicity, row dominance, and the DP post-fixed-point inequality for row
`ia`. -/
@[expose] def checkRow (ia : Nat) : Bool :=
  let rad := 40000 - ia * ia
  let radPrev := 40000 - (ia - 1) * (ia - 1)
  let ia' := advQ 160 40 (40000 * ia * ia) rad
  let rCur := dpRowList ia
  let rPrev := dpRowList (ia - 1)
  let rNext := dpRowList ia'
  checkAntitone rCur && checkLeList rCur rPrev &&
    checkRowDP ia rad radPrev 0 rCur 0 rNext 0 0 0 rNext

/-- Check `count` consecutive rows starting at `ia`. -/
@[expose] def checkRowsCount : Nat → Nat → Bool
  | _, 0 => true
  | ia, count + 1 => checkRow ia && checkRowsCount (ia + 1) count

/-- Check all rows `ia ∈ [lo, hi]` inclusive. -/
@[expose] def checkRowsRange (lo hi : Nat) : Bool :=
  if Nat.ble lo hi then checkRowsCount lo (hi - lo + 1) else true

private theorem lift_q_cap {ia' q num rad : Nat} (hq : q ≤ 445) (hrad : 1 ≤ rad)
    (hspec : q < 445 → 40000 * num * num ≤ q * q * rad) :
    ∃ q' : Nat, 40000 * num * num ≤ q' * q' * rad ∧ dpNat ia' q' = dpNat ia' q := by
  by_cases hlt : q < 445
  · exact ⟨q, hspec hlt, rfl⟩
  · refine ⟨max 445 (200 * num), ?_,
      by rw [dpNat_eq_zero_of_ge_445 (le_max_left _ _), dpNat_eq_zero_of_ge_445 (by omega)]⟩
    have := Nat.mul_le_mul (le_max_right 445 (200 * num)) (le_max_right 445 (200 * num))
    nlinarith

private theorem lift_qm_cap {ia' qM1 qM2 qM n1 n2 radPrev rad : Nat}
    (hqM : qM = max qM1 qM2) (hq1 : qM1 ≤ 445) (hq2 : qM2 ≤ 445)
    (hn : n2 ≤ n1) (hradPrev : 1 ≤ radPrev) (hrad : 1 ≤ rad)
    (hs1 : qM1 < 445 → 40000 * n1 * n1 ≤ qM1 * qM1 * radPrev)
    (hs2 : qM2 < 445 → 40000 * n2 * n2 ≤ qM2 * qM2 * rad) :
    ∃ q' : Nat, 40000 * n1 * n1 ≤ q' * q' * radPrev ∧
      40000 * n2 * n2 ≤ q' * q' * rad ∧ dpNat ia' q' = dpNat ia' qM := by
  by_cases hlt : qM < 445
  · exact ⟨qM, le_trans (hs1 (by omega)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
      (by omega))), le_trans (hs2 (by omega)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
      (by omega))), rfl⟩
  · refine ⟨max 445 (200 * n1), ?_, ?_,
      by rw [dpNat_eq_zero_of_ge_445 (le_max_left _ _), dpNat_eq_zero_of_ge_445 (by omega)]⟩
    · have := Nat.mul_le_mul (le_max_right 445 (200 * n1)) (le_max_right 445 (200 * n1)); nlinarith
    · have hge : 200 * n2 ≤ max 445 (200 * n1) := le_trans (by omega) (le_max_right _ _)
      have := Nat.mul_le_mul hge hge; nlinarith

private theorem ble_max_eq (a b : Nat) : (if Nat.ble a b then b else a) = max a b := by
  cases h : Nat.ble a b with
  | true => have := Nat.le_of_ble_eq_true h; simp only [↓reduceIte]; omega
  | false =>
    have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem checkRowDP_sound {ia ia' rad radPrev : Nat}
    (hrad : 1 ≤ rad) (hradPrev : 1 ≤ radPrev)
    {k : Nat} {cur : List Nat} {qP : Nat} {tailP : List Nat}
    {qM1 qM2 qM : Nat} {tailM : List Nat}
    (hcur : ∀ j, cur.getD j 0 = dpNat ia (k + j))
    (hqP : qP ≤ 445) (htP : ∀ j, tailP.getD j 0 = dpNat ia' (qP + j))
    (hqM1 : qM1 ≤ 445) (hqM2 : qM2 ≤ 445) (hqM : qM = max qM1 qM2)
    (htM : ∀ j, tailM.getD j 0 = dpNat ia' (qM + j))
    (hchk : checkRowDP ia rad radPrev k cur qP tailP qM1 qM2 qM tailM = true) :
    ∀ m, k ≤ m → m < 445 →
      ∃ km : Int, ∃ kp : Nat,
        40000 * (m + ia) * (m + ia) ≤ kp * kp * rad ∧
        (if m ≤ ia - 1 then km = -1
         else 0 ≤ km ∧
           40000 * (m - (ia - 1)) * (m - (ia - 1)) ≤ km.toNat * km.toNat * radPrev ∧
           40000 * (m - ia) * (m - ia) ≤ km.toNat * km.toNat * rad) ∧
        2 * dpNat ia m ≤ evalT ia' km + evalT ia' kp := by
  induction cur generalizing k qP tailP qM1 qM2 qM tailM with
  | nil => simp only [checkRowDP, Nat.beq_eq] at hchk; intro m hm1 hm2; omega
  | cons v rest ih =>
    simp only [checkRowDP] at hchk
    obtain ⟨hqP_ge, hqP_le, hqP_spec⟩ := advQ_step (rhs := 40000 * (k + ia) * (k + ia))
      (rad := rad) hqP
    obtain ⟨htP', hvalP⟩ := dropFast_step htP hqP_ge
    have hv : v = dpNat ia k := by simpa using hcur 0
    have hrest : ∀ j, rest.getD j 0 = dpNat ia (k + 1 + j) := fun j => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hcur (j + 1)
    cases hble : Nat.ble k (ia - 1) with
    | true =>
      have hk_le : k ≤ ia - 1 := Nat.le_of_ble_eq_true hble
      simp only [hble, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hchk
      intro m hm1 hm2
      by_cases hmk : m = k
      · subst hmk
        obtain ⟨kp, hkp_sq, hkp_eq⟩ := lift_q_cap (ia' := ia') hqP_le hrad hqP_spec
        refine ⟨-1, kp, hkp_sq, by simp [hk_le], ?_⟩
        rw [evalT_of_neg (by omega), evalT_natCast, hkp_eq, ← hvalP, ← hv]; exact hchk.1
      · exact ih hrest hqP_le htP' hqM1 hqM2 hqM htM hchk.2 m (by omega) hm2
    | false =>
      have hk_le : ¬ k ≤ ia - 1 := fun h => by rw [Nat.ble_eq.mpr h] at hble; cases hble
      simp only [hble, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hchk
      set qM1' := advQ (445 - qM1) qM1 (40000 * (k - (ia - 1)) * (k - (ia - 1))) radPrev
      set qM2' := advQ (445 - qM2) qM2 (40000 * (k - ia) * (k - ia)) rad
      obtain ⟨hqM1_ge, hqM1_le, hqM1_spec⟩ :=
        advQ_step (rhs := 40000 * (k - (ia - 1)) * (k - (ia - 1))) (rad := radPrev) hqM1
      obtain ⟨hqM2_ge, hqM2_le, hqM2_spec⟩ :=
        advQ_step (rhs := 40000 * (k - ia) * (k - ia)) (rad := rad) hqM2
      obtain ⟨htM', hvalM⟩ := dropFast_step htM (q' := max qM1' qM2') (by omega)
      intro m hm1 hm2
      by_cases hmk : m = k
      · subst hmk
        obtain ⟨kp, hkp_sq, hkp_eq⟩ := lift_q_cap (ia' := ia') hqP_le hrad hqP_spec
        obtain ⟨kmNat, hkm1, hkm2, hkm_eq⟩ :=
          lift_qm_cap (ia' := ia') rfl hqM1_le hqM2_le (by omega) hradPrev hrad hqM1_spec hqM2_spec
        refine ⟨(kmNat : Int), kp, hkp_sq, ?_, ?_⟩
        · simp only [hk_le, ↓reduceIte, Int.natCast_nonneg, Int.toNat_natCast, true_and]
          exact ⟨hkm1, hkm2⟩
        · rw [evalT_natCast, evalT_natCast, hkm_eq, hkp_eq, ← hvalM, ← hvalP, ← hv]
          exact hchk.1
      · exact ih hrest hqP_le htP' hqM1_le hqM2_le rfl htM' hchk.2 m (by omega) hm2

private theorem checkRowsCount_sound {lo count : Nat}
    (hchk : checkRowsCount lo count = true) {ia : Nat}
    (h1 : lo ≤ ia) (h2 : ia < lo + count) : checkRow ia = true := by
  induction count generalizing lo with
  | zero => omega
  | succ count ih =>
    simp only [checkRowsCount, Bool.and_eq_true] at hchk
    by_cases heq : ia = lo
    · subst heq; exact hchk.1
    · exact ih hchk.2 (by omega) (by omega)

/-- Soundness of `checkRowsRange lo hi = true` for `hi ≤ 199`: every row `ia ∈ [lo, hi]` and
column `k < 445` satisfies row dominance, column antitonicity, and the certified DP
post-fixed-point step with exact integer-square inequalities. -/
theorem checkRowsRange_sound {lo hi : Nat} (hhi : hi ≤ 199)
    (hchk : checkRowsRange lo hi = true) :
    ∀ ia k, lo ≤ ia → ia ≤ hi → k < 445 →
      dpNat ia k ≤ dpNat (ia - 1) k ∧
      (k + 1 < 445 → dpNat ia (k + 1) ≤ dpNat ia k) ∧
      ∃ ia' : Nat, ∃ km : Int, ∃ kp : Nat,
        40 ≤ ia' ∧ ia' ≤ 200 ∧
        (ia' = 200 ∨ 40000 * ia * ia ≤ ia' * ia' * (40000 - ia * ia)) ∧
        40000 * (k + ia) * (k + ia) ≤ kp * kp * (40000 - ia * ia) ∧
        (if k ≤ ia - 1 then km = -1
         else 0 ≤ km ∧
           40000 * (k - (ia - 1)) * (k - (ia - 1)) ≤
             km.toNat * km.toNat * (40000 - (ia - 1) * (ia - 1)) ∧
           40000 * (k - ia) * (k - ia) ≤ km.toNat * km.toNat * (40000 - ia * ia)) ∧
        2 * dpNat ia k ≤ evalT ia' km + evalT ia' kp := by
  intro ia k h1 h2 hk
  simp only [checkRowsRange, Nat.ble_eq.mpr (by omega : lo ≤ hi), ↓reduceIte] at hchk
  have hrow := checkRowsCount_sound hchk h1 (by omega)
  simp only [checkRow, Bool.and_eq_true] at hrow
  rcases hrow with ⟨⟨hAnti, hLe⟩, hDP⟩
  refine ⟨by rw [← getD_dpRowList ia k, ← getD_dpRowList (ia - 1) k]; exact checkLeList_sound hLe k,
    fun _ => checkAntitone_dpRowList_sound hAnti k, ?_⟩
  set rad := 40000 - ia * ia
  set radPrev := 40000 - (ia - 1) * (ia - 1)
  set ia' := advQ 160 40 (40000 * ia * ia) rad
  have hrad : 1 ≤ rad := by
    have := Nat.mul_le_mul (by omega : ia ≤ 199) (by omega : ia ≤ 199); omega
  have hradPrev : 1 ≤ radPrev := by
    have := Nat.mul_le_mul (by omega : ia - 1 ≤ 198) (by omega : ia - 1 ≤ 198); omega
  have hia'_le : ia' ≤ 200 := by have := advQ_le 160 40 (40000 * ia * ia) rad; omega
  have hia'_spec : ia' = 200 ∨ 40000 * ia * ia ≤ ia' * ia' * rad :=
    if hlt : ia' < 200 then Or.inr (advQ_spec_of_lt 160 40 (40000 * ia * ia) rad (by omega))
    else Or.inl (by omega)
  obtain ⟨km, kp, hkp, hkm, hstep⟩ := checkRowDP_sound hrad hradPrev
    (fun j => by simpa using getD_dpRowList ia j) (by omega)
    (fun j => by simpa using getD_dpRowList ia' j) (by omega) (by omega) rfl
    (fun j => by simpa using getD_dpRowList ia' j) hDP k (Nat.zero_le k) hk
  exact ⟨ia', km, kp, advQ_ge _ _ _ _, hia'_le, hia'_spec, hkp, hkm, hstep⟩

/-! ### Continuous Lower Bound `dpBound` and Monotonicity -/

/-- Continuous dynamic-programming lower bound `D(α, β)` evaluated from `dpNat` by rounding
`200 * α` (clamped below at `40`) and `200 * β` upward to grid indices. -/
noncomputable def dpBound (α β : ℝ) : ℝ :=
  if β < 0 then 1 / 2
  else
    let ia : Nat := max 40 (Nat.ceil (200 * α))
    let k : Nat := Nat.ceil (200 * β)
    if ia ≤ 200 ∧ k < 445 then (dpNat ia k : ℝ) / 65536 else 0

theorem dpBound_def (α β : ℝ) :
    dpBound α β =
      if β < 0 then 1 / 2
      else
        let ia : Nat := max 40 (Nat.ceil (200 * α))
        let k : Nat := Nat.ceil (200 * β)
        if ia ≤ 200 ∧ k < 445 then (dpNat ia k : ℝ) / 65536 else 0 := by
  unfold dpBound; rfl

@[simp] theorem dpBound_of_neg {α β : ℝ} (hβ : β < 0) : dpBound α β = 1 / 2 := by
  simp [dpBound_def, hβ]

theorem dpBound_of_nonneg {α β : ℝ} (hβ : 0 ≤ β) :
    dpBound α β = (dpNat (max 40 (Nat.ceil (200 * α))) (Nat.ceil (200 * β)) : ℝ) / 65536 := by
  simp only [dpBound_def, not_lt.mpr hβ, ↓reduceIte]
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with hia | hk
    · rw [dpNat_eq_zero_of_gt_200 (ia := max 40 (Nat.ceil (200 * α))) (by omega)]; simp
    · rw [dpNat_eq_zero_of_ge_445 (k := Nat.ceil (200 * β)) (by omega)]; simp

/-- Predicate asserting that `dpNat` is non-increasing in the row index `ia ∈ [41, 199]`. -/
@[expose] def TableRowAntitone : Prop :=
  ∀ ia k, 41 ≤ ia → ia ≤ 199 → k < 445 → dpNat ia k ≤ dpNat (ia - 1) k

/-- Predicate asserting that `dpNat` is non-increasing in the column index `k` on rows
`ia ∈ [40, 199]`. -/
@[expose] def TableColAntitone : Prop :=
  ∀ ia k, 40 ≤ ia → ia ≤ 199 → k + 1 < 445 → dpNat ia (k + 1) ≤ dpNat ia k

private theorem dpNat_40_0_le : dpNat 40 0 ≤ 32768 := by decide +kernel

/-- Row antitonicity of `dpNat` for all `40 ≤ ia₁ ≤ ia₂` and all `k`. -/
theorem dpNat_antitone_row (hRow : TableRowAntitone) {ia₁ ia₂ k : Nat}
    (h40 : 40 ≤ ia₁) (hle : ia₁ ≤ ia₂) : dpNat ia₂ k ≤ dpNat ia₁ k := by
  by_cases h200 : 200 < ia₂
  · rw [dpNat_eq_zero_of_gt_200 h200]; exact Nat.zero_le _
  · by_cases hk : 445 ≤ k
    · rw [dpNat_eq_zero_of_ge_445 hk]; exact Nat.zero_le _
    · have hstep : ∀ d, ia₁ + d ≤ 199 → dpNat (ia₁ + d) k ≤ dpNat ia₁ k := fun d => by
        induction d with
        | zero => intro _; exact Nat.le_refl _
        | succ d ih =>
          intro hb
          have h1 := hRow (ia₁ + d + 1) k (by omega) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at h1
          exact le_trans (by rwa [← Nat.add_assoc]) (ih (by omega))
      by_cases hia2 : ia₂ = 200
      · subst hia2
        by_cases hia1 : ia₁ = 200
        · subst hia1; exact Nat.le_refl _
        · have h2 := hstep (199 - ia₁) (by omega)
          rw [show ia₁ + (199 - ia₁) = 199 by omega] at h2
          exact le_trans (dpNat_200_le_199 k) h2
      · have h2 := hstep (ia₂ - ia₁) (by omega)
        rwa [show ia₁ + (ia₂ - ia₁) = ia₂ by omega] at h2

/-- Column antitonicity of `dpNat` for all `ia` and all `k₁ ≤ k₂`. -/
theorem dpNat_antitone_col (hCol : TableColAntitone) {ia k₁ k₂ : Nat}
    (hle : k₁ ≤ k₂) : dpNat ia k₂ ≤ dpNat ia k₁ := by
  by_cases hlo : ia < 40
  · have : dpNat ia k₂ = 0 := by unfold dpNat; split_ifs <;> omega
    omega
  · by_cases hhi : 200 < ia
    · rw [dpNat_eq_zero_of_gt_200 hhi]; exact Nat.zero_le _
    · have hstep : ∀ r, 40 ≤ r → r ≤ 199 → ∀ d, k₁ + d < 445 →
          dpNat r (k₁ + d) ≤ dpNat r k₁ := fun r hr1 hr2 d => by
        induction d with
        | zero => intro _; exact Nat.le_refl _
        | succ d ih =>
          intro hk
          exact le_trans (by rw [← Nat.add_assoc]; exact hCol r (k₁ + d) hr1 hr2 hk)
            (ih (by omega))
      by_cases h200 : ia = 200
      · subst h200
        by_cases hk2 : k₂ ≤ 199
        · rw [dpNat_200_eq_199 hk2, dpNat_200_eq_199 (by omega)]
          have h3 := hstep 199 (by omega) (by omega) (k₂ - k₁) (by omega)
          rwa [show k₁ + (k₂ - k₁) = k₂ by omega] at h3
        · have : dpNat 200 k₂ = 0 := by unfold dpNat; split_ifs <;> omega
          omega
      · by_cases hk2 : 445 ≤ k₂
        · rw [dpNat_eq_zero_of_ge_445 hk2]; exact Nat.zero_le _
        · have h3 := hstep ia (by omega) (by omega) (k₂ - k₁) (by omega)
          rwa [show k₁ + (k₂ - k₁) = k₂ by omega] at h3

/-- Every entry of `dpNat` is at most `32768` (`= 1 / 2 * 65536`) under table antitonicity. -/
theorem dpNat_le_32768 (hRow : TableRowAntitone) (hCol : TableColAntitone) (ia k : Nat) :
    dpNat ia k ≤ 32768 := by
  by_cases h40 : 40 ≤ ia
  · exact le_trans (dpNat_antitone_row hRow (by omega) h40)
      (le_trans (dpNat_antitone_col hCol (Nat.zero_le k)) dpNat_40_0_le)
  · have : dpNat ia k = 0 := by unfold dpNat; split_ifs <;> omega
    omega

/-- `dpBound` is antitone in its first argument `α`. -/
theorem dpBound_antitone_left (hRow : TableRowAntitone) {α₁ α₂ β : ℝ} (hα : α₁ ≤ α₂) :
    dpBound α₂ β ≤ dpBound α₁ β := by
  by_cases hβ : β < 0
  · simp [hβ]
  · rw [dpBound_of_nonneg (not_lt.mp hβ), dpBound_of_nonneg (not_lt.mp hβ)]
    have hle := max_le_max_left 40 (Nat.ceil_mono (show 200 * α₁ ≤ 200 * α₂ by linarith))
    have hnat := dpNat_antitone_row hRow (k := Nat.ceil (200 * β)) (le_max_left _ _) hle
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hnat) (by positivity)

/-- `dpBound` is antitone in its second argument `β`. -/
theorem dpBound_antitone_right (hRow : TableRowAntitone) (hCol : TableColAntitone)
    {α β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) : dpBound α β₂ ≤ dpBound α β₁ := by
  by_cases h2 : β₂ < 0
  · simp [lt_of_le_of_lt hβ h2, h2]
  · have h2' : 0 ≤ β₂ := not_lt.mp h2
    by_cases h1 : β₁ < 0
    · rw [dpBound_of_neg h1, dpBound_of_nonneg h2']
      have hle : (dpNat (max 40 (Nat.ceil (200 * α))) (Nat.ceil (200 * β₂)) : ℝ) ≤ 32768 := by
        exact_mod_cast dpNat_le_32768 hRow hCol _ _
      linarith
    · rw [dpBound_of_nonneg (not_lt.mp h1), dpBound_of_nonneg h2']
      have hnat := dpNat_antitone_col hCol (ia := max 40 (Nat.ceil (200 * α)))
        (Nat.ceil_mono (show 200 * β₁ ≤ 200 * β₂ by linarith))
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hnat) (by positivity)

/-- Joint antitonicity of `dpBound` in both arguments `(α, β)`. -/
theorem dpBound_le_of_table_antitone (hRow : TableRowAntitone) (hCol : TableColAntitone)
    {α₁ α₂ β₁ β₂ : ℝ} (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    dpBound α₂ β₂ ≤ dpBound α₁ β₁ :=
  le_trans (dpBound_antitone_left hRow hα) (dpBound_antitone_right hRow hCol hβ)

/-- Lower bound `dpBound α β` by `(dpNat ia k : ℝ) / 65536` whenever `200 * α ≤ ia` (with
`40 ≤ ia`) and `200 * β ≤ k`. -/
theorem dpBound_ge_of_ceil (hRow : TableRowAntitone) (hCol : TableColAntitone)
    {α β : ℝ} {ia k : Nat} (h40 : 40 ≤ ia)
    (hα : 200 * α ≤ (ia : ℝ)) (hβ : 200 * β ≤ (k : ℝ)) :
    (dpNat ia k : ℝ) / 65536 ≤ dpBound α β := by
  by_cases hneg : β < 0
  · rw [dpBound_of_neg hneg]
    have hle : (dpNat ia k : ℝ) ≤ 32768 := by exact_mod_cast dpNat_le_32768 hRow hCol ia k
    linarith
  · rw [dpBound_of_nonneg (not_lt.mp hneg)]
    have hnat := le_trans (dpNat_antitone_row hRow (le_max_left _ _)
      (max_le h40 (Nat.ceil_le.mpr hα))) (dpNat_antitone_col hCol (Nat.ceil_le.mpr hβ))
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hnat) (by positivity)

/-! ### One-Dimensional Concavity Inequality -/

private theorem sqrt_one_sub_sq_concave {u v lam mu : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hsum : lam + mu = 1) :
    lam * Real.sqrt (1 - u ^ 2) + mu * Real.sqrt (1 - v ^ 2) ≤
      Real.sqrt (1 - (lam * u + mu * v) ^ 2) := by
  have hu2 : 0 ≤ 1 - u ^ 2 := by nlinarith
  have hv2 : 0 ≤ 1 - v ^ 2 := by nlinarith
  have huv : 0 ≤ 1 - u * v := by nlinarith
  have hprod : Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) ≤ 1 - u * v := by
    have hsq : (Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2)) ^ 2 ≤ (1 - u * v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hu2, Real.sq_sqrt hv2]; nlinarith [sq_nonneg (u - v)]
    nlinarith [sq_nonneg (Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) - (1 - u * v)),
      Real.sqrt_nonneg (1 - u ^ 2), Real.sqrt_nonneg (1 - v ^ 2)]
  have hsq : (lam * Real.sqrt (1 - u ^ 2) + mu * Real.sqrt (1 - v ^ 2)) ^ 2 ≤
      1 - (lam * u + mu * v) ^ 2 := by
    have hlhs : (lam * Real.sqrt (1 - u ^ 2) + mu * Real.sqrt (1 - v ^ 2)) ^ 2 =
        lam ^ 2 * (1 - u ^ 2) + mu ^ 2 * (1 - v ^ 2) +
          2 * lam * mu * (Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2)) := by
      have h1 := Real.sq_sqrt hu2; have h2 := Real.sq_sqrt hv2; ring_nf; rw [h1, h2]; ring
    have hrhs : 1 - (lam * u + mu * v) ^ 2 =
        lam ^ 2 * (1 - u ^ 2) + mu ^ 2 * (1 - v ^ 2) + 2 * lam * mu * (1 - u * v) := by
      calc 1 - (lam * u + mu * v) ^ 2 = (lam + mu) ^ 2 - (lam * u + mu * v) ^ 2 := by
            rw [hsum, one_pow]
        _ = lam ^ 2 * (1 - u ^ 2) + mu ^ 2 * (1 - v ^ 2) + 2 * lam * mu * (1 - u * v) := by ring
    rw [hlhs, hrhs]; nlinarith [mul_nonneg hlam hmu]
  rw [← Real.sqrt_sq (by positivity :
    0 ≤ lam * Real.sqrt (1 - u ^ 2) + mu * Real.sqrt (1 - v ^ 2))]
  exact Real.sqrt_le_sqrt hsq

/-- Concavity endpoint bound: if `(x - a_lo) / √(1 - a_lo^2) ≤ t` and
`(x - a_hi) / √(1 - a_hi^2) ≤ t` with `0 ≤ a_lo ≤ w ≤ a_hi < 1` and `0 ≤ t`, then
`(x - w) / √(1 - w^2) ≤ t`. -/
theorem sub_div_sqrt_le_of_endpoints {a_lo w a_hi t x : ℝ}
    (h0 : 0 ≤ a_lo) (h1 : a_lo ≤ w) (h2 : w ≤ a_hi) (h3 : a_hi < 1) (ht : 0 ≤ t)
    (hlo : (x - a_lo) / Real.sqrt (1 - a_lo ^ 2) ≤ t)
    (hhi : (x - a_hi) / Real.sqrt (1 - a_hi ^ 2) ≤ t) :
    (x - w) / Real.sqrt (1 - w ^ 2) ≤ t := by
  by_cases heq : a_lo = a_hi
  · rw [show w = a_lo by linarith]; exact hlo
  · have hdenom : 0 < a_hi - a_lo := by have := lt_of_le_of_ne (le_trans h1 h2) heq; linarith
    have hlo' : x - a_lo ≤ t * Real.sqrt (1 - a_lo ^ 2) :=
      (div_le_iff₀ (Real.sqrt_pos.mpr (by nlinarith))).mp hlo
    have hhi' : x - a_hi ≤ t * Real.sqrt (1 - a_hi ^ 2) :=
      (div_le_iff₀ (Real.sqrt_pos.mpr (by nlinarith))).mp hhi
    set lam := (a_hi - w) / (a_hi - a_lo)
    set mu := (w - a_lo) / (a_hi - a_lo)
    have hlam : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hdenom)
    have hmu : 0 ≤ mu := div_nonneg (by linarith) (le_of_lt hdenom)
    have hsum : lam + mu = 1 := by simp only [lam, mu]; field_simp; ring
    have hw_eq : lam * a_lo + mu * a_hi = w := by simp only [lam, mu]; field_simp; ring
    have hconc : lam * Real.sqrt (1 - a_lo ^ 2) + mu * Real.sqrt (1 - a_hi ^ 2) ≤
        Real.sqrt (1 - w ^ 2) := by
      rw [← hw_eq]
      exact sqrt_one_sub_sq_concave h0 (by linarith) (by linarith) (le_of_lt h3) hlam hmu hsum
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (by nlinarith))).mpr <| by
      calc x - w = (lam + mu) * x - (lam * a_lo + mu * a_hi) := by rw [hsum, hw_eq, one_mul]
        _ = lam * (x - a_lo) + mu * (x - a_hi) := by ring
        _ ≤ lam * (t * Real.sqrt (1 - a_lo ^ 2)) + mu * (t * Real.sqrt (1 - a_hi ^ 2)) := by
            nlinarith
        _ = t * (lam * Real.sqrt (1 - a_lo ^ 2) + mu * Real.sqrt (1 - a_hi ^ 2)) := by ring
        _ ≤ t * Real.sqrt (1 - w ^ 2) := mul_le_mul_of_nonneg_left hconc ht

end Papers.arxiv_2104_10005
