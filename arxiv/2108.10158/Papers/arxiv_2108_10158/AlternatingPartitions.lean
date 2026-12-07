module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Nonlinear Fourier transform
   and probability distributions", arXiv:2108.10158 (v1), https://arxiv.org/abs/2108.10158.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10158.Basic
public import Papers.arxiv_2108_10158.DiscreteTransforms
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered Alternating Partitions with Distinct Parts

This module formalizes the combinatorics of ordered alternating partitions with distinct parts
from Section 3 of Pavle Saksida's *Nonlinear Fourier transform and probability distributions*
(`arXiv:2108.10158`).

## Main declarations

* `Papers.arxiv_2108_10158.AQ`: count `AQ_N(l, d)` of strictly decreasing `d`-tuples in
  `{0, ..., N - 1}` with alternating sum `l` (`Eq. (3)`).
* `Papers.arxiv_2108_10158.discreteF_const_eq_sum_AQ`, `AQ_eq_inv_dft_discreteF_const`:
  Proposition 3 (`Eq. (14)` and `Eq. (15)`) expressing `\mathcal{F}_N[u_c]`
  in terms of `AQ_N(l, d)` and recovering `AQ_N(l, d)` via `d`-th derivative and inverse DFT.
* `Papers.arxiv_2108_10158.AQHat`: auxiliary count `\widehat{AQ}_N(l, d)` of strictly
  decreasing `d`-tuples in `{1, ..., N}` with alternating sum `l` (`Eq. (17)` setup).
* `Papers.arxiv_2108_10158.AQHat_succ`: Pascal-type recurrence
  `\widehat{AQ}_N(l, d) = \widehat{AQ}_{N-1}(l, d) + \widehat{AQ}_{N-1}(N - l, d - 1)`.
* `Papers.arxiv_2108_10158.AQHat_eq_choose`: explicit binomial product formula
  `Eq. (17)` for `\widehat{AQ}_N(l, d)`.
* `Papers.arxiv_2108_10158.AQ_eq_AQHat_even`, `AQ_eq_AQHat_odd`: parity shift relations
  connecting `AQ_N(l, d)` and `\widehat{AQ}_N(l, d)`.
* `Papers.arxiv_2108_10158.AQ_eq_choose`: Proposition 4 (`Eq. (16)`).
* `Papers.arxiv_2108_10158.generatingPoly_eq_even_add_odd`: Corollary 1 splitting the generating
  polynomial of `\mathcal{F}_N[u_c](n)` into even and odd powers of `u / N`.

## Source correspondence

* Section 3 (`Eq. (14)`, `Eq. (15)`, Proposition 3, `Eq. (16)`, Proposition 4, `Eq. (17)`,
  Corollary 1).
-/

public section

namespace Papers.arxiv_2108_10158

open Complex Matrix

/-! ### Alternating sums of strictly decreasing sequences -/

/-- For any strictly decreasing list `xs`, `0 ≤ altSum xs` and `altSum xs ≤ a` whenever every
element of `xs` is at most `a`. -/
theorem altSum_nonneg_and_le_of_pairwise :
    ∀ {xs : List ℕ}, xs.Pairwise (· > ·) →
      0 ≤ altSum xs ∧ ∀ a : ℕ, (∀ y ∈ xs, y ≤ a) → altSum xs ≤ (a : ℤ)
  | [], _ => ⟨le_rfl, fun a _ ↦ Int.natCast_nonneg a⟩
  | x :: xs, h => by
    have hx := List.pairwise_cons.mp h
    obtain ⟨h0, hle⟩ := altSum_nonneg_and_le_of_pairwise hx.2
    have hle_x : altSum xs ≤ (x : ℤ) :=
      hle x (fun y hy ↦ Nat.le_of_lt (hx.1 y hy))
    refine ⟨?_, ?_⟩
    · simp only [altSum_cons]
      omega
    · intro a ha
      have hxa : x ≤ a := ha x List.mem_cons_self
      simp only [altSum_cons]
      omega

/-- The alternating sum of any strictly decreasing list of natural numbers is nonnegative. -/
theorem altSum_nonneg {xs : List ℕ} (h : xs.Pairwise (· > ·)) : 0 ≤ altSum xs :=
  (altSum_nonneg_and_le_of_pairwise h).1

/-- If `xs` is strictly decreasing and bounded above by `a`, then `altSum xs ≤ a`. -/
theorem altSum_le_of_forall_le {xs : List ℕ} (h : xs.Pairwise (· > ·)) {a : ℕ}
    (ha : ∀ y ∈ xs, y ≤ a) : altSum xs ≤ (a : ℤ) :=
  (altSum_nonneg_and_le_of_pairwise h).2 a ha

/-- If `xs` is nonempty, strictly decreasing, and all entries are `< N`, then `altSum xs < N`. -/
theorem altSum_lt_of_forall_lt {xs : List ℕ} (h : xs.Pairwise (· > ·)) (hne : xs ≠ []) {N : ℕ}
    (hN : ∀ y ∈ xs, y < N) : altSum xs < (N : ℤ) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    have hx := List.pairwise_cons.mp h
    have hle : altSum (x :: xs) ≤ (x : ℤ) :=
      altSum_le_of_forall_le h (fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · exact Nat.le_of_lt (hx.1 y hy'))
    have hxN : x < N := hN x List.mem_cons_self
    omega

/-- If `0 < N`, `xs` is strictly decreasing, and all entries are `< N`, then `altSum xs < N`. -/
theorem altSum_lt_of_forall_lt_of_pos {xs : List ℕ} (h : xs.Pairwise (· > ·)) {N : ℕ}
    (hN0 : 0 < N) (hN : ∀ y ∈ xs, y < N) : altSum xs < (N : ℤ) := by
  cases xs with
  | nil => simp; omega
  | cons x xs => exact altSum_lt_of_forall_lt h (List.cons_ne_nil _ _) hN

/-- A nonempty strictly decreasing list of positive natural numbers has strictly positive
alternating sum. -/
theorem altSum_pos_of_pos {xs : List ℕ} (h : xs.Pairwise (· > ·)) (hne : xs ≠ [])
    (hpos : ∀ y ∈ xs, 1 ≤ y) : 0 < altSum xs := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    cases xs with
    | nil =>
      have hx1 : 1 ≤ x := hpos x List.mem_cons_self
      simp only [altSum_cons, altSum_nil]
      omega
    | cons y ys =>
      have hx := List.pairwise_cons.mp h
      have hxy : y < x := hx.1 y List.mem_cons_self
      have hy := List.pairwise_cons.mp hx.2
      have hle_y : altSum (y :: ys) ≤ (y : ℤ) :=
        altSum_le_of_forall_le hx.2 (fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact le_rfl
          · exact Nat.le_of_lt (hy.1 z hz'))
      simp only [altSum_cons] at hle_y ⊢
      omega

/-- Shifting every entry of a list by `+ 1` leaves `altSum` unchanged for even-length lists and
adds `1` for odd-length lists. -/
theorem altSum_map_add_one (xs : List ℕ) :
    altSum (xs.map (· + 1)) = altSum xs + if Even xs.length then 0 else 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, altSum_cons, ih, List.length_cons, Nat.even_add_one]
    split_ifs <;> push_cast <;> omega

/-- Shifting every entry of an even-length list by `+ 1` preserves `altSum`. -/
theorem altSum_map_add_one_of_even {xs : List ℕ} (h : Even xs.length) :
    altSum (xs.map (· + 1)) = altSum xs := by
  rw [altSum_map_add_one]
  split_ifs
  omega

/-- Shifting every entry of an odd-length list by `+ 1` increases `altSum` by `1`. -/
theorem altSum_map_add_one_of_odd {xs : List ℕ} (h : Odd xs.length) :
    altSum (xs.map (· + 1)) = altSum xs + 1 := by
  rw [altSum_map_add_one, ite_eq_right_iff.mpr]
  intro heven
  exact absurd heven (Nat.not_even_iff_odd.mpr h)

/-! ### Alternating partition counts `AQ` and `AQHat` -/

/-- Number `AQ_N(l, d)` of strictly decreasing `d`-tuples in `{0, ..., N - 1}` with alternating
sum `l` (`Eq. (3)`). -/
@[expose] def AQ (N l d : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin N)).powersetCard d).filter
    fun S ↦ altSum ((S.sort (· ≥ ·)).map Fin.val) = (l : ℤ)).card

/-- Number `\widehat{AQ}_N(l, d)` of strictly decreasing `d`-tuples in `{1, ..., N}` with
alternating sum `l` (`Eq. (17)` setup). -/
@[expose] def AQHat (N l d : ℕ) : ℕ :=
  (((Finset.Icc 1 N).powersetCard d).filter
    fun S ↦ altSum (S.sort (· ≥ ·)) = (l : ℤ)).card

/-- For `d = 0`, `AQHat N l 0` is `1` if `l = 0` and `0` otherwise. -/
theorem AQHat_zero_card (N l : ℕ) : AQHat N l 0 = if l = 0 then 1 else 0 := by
  unfold AQHat
  rw [Finset.powersetCard_zero, Finset.filter_singleton]
  simp only [Finset.sort_empty, altSum_nil]
  split_ifs with h1 h2 <;> simp at h1 ⊢ <;> omega

/-- For `d ≥ 1`, there are no strictly decreasing `d`-tuples in `{1, ..., N}` with alternating
sum `0`. -/
theorem AQHat_zero_left {N d : ℕ} (hd : 1 ≤ d) : AQHat N 0 d = 0 := by
  unfold AQHat
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS
  rw [Finset.mem_powersetCard] at hS
  have hlen : (S.sort (· ≥ ·)).length = d := by rw [Finset.length_sort, hS.2]
  have hne : S.sort (· ≥ ·) ≠ [] := by
    intro hemp
    rw [hemp, List.length_nil] at hlen
    omega
  have hpos : ∀ y ∈ S.sort (· ≥ ·), 1 ≤ y := by
    intro y hy
    rw [Finset.mem_sort] at hy
    exact (Finset.mem_Icc.mp (hS.1 hy)).1
  have hgt : 0 < altSum (S.sort (· ≥ ·)) :=
    altSum_pos_of_pos (Finset.sortedGT_sort S).pairwise hne hpos
  simp only [Nat.cast_zero]
  omega

/-- If `N < d`, then `AQHat N l d = 0`. -/
theorem AQHat_eq_zero_of_lt_d {N l d : ℕ} (hd : N < d) : AQHat N l d = 0 := by
  unfold AQHat
  have hcard : (Finset.Icc 1 N).card < d := by
    rw [Nat.card_Icc]
    omega
  rw [Finset.powersetCard_eq_empty.mpr hcard, Finset.filter_empty, Finset.card_empty]

/-- If `N < l`, then `AQHat N l d = 0`. -/
theorem AQHat_eq_zero_of_lt_l {N l d : ℕ} (hl : N < l) : AQHat N l d = 0 := by
  unfold AQHat
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS
  rw [Finset.mem_powersetCard] at hS
  have hle : altSum (S.sort (· ≥ ·)) ≤ (N : ℤ) :=
    altSum_le_of_forall_le (Finset.sortedGT_sort S).pairwise (fun y hy ↦ by
      rw [Finset.mem_sort] at hy
      exact (Finset.mem_Icc.mp (hS.1 hy)).2)
  omega

/-! ### Pascal-type recurrence and explicit formula for `AQHat` -/

private lemma subset_Icc_iff_subset_Icc_pred {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ} :
    S ⊆ Finset.Icc 1 N ∧ N ∉ S ↔ S ⊆ Finset.Icc 1 (N - 1) := by
  constructor
  · rintro ⟨hS, hNS⟩ x hx
    have hx' := Finset.mem_Icc.mp (hS hx)
    have hxne : x ≠ N := fun h ↦ hNS (h ▸ hx)
    exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩
  · intro hS
    refine ⟨fun x hx ↦ ?_, fun hNS ↦ ?_⟩
    · have hx' := Finset.mem_Icc.mp (hS hx)
      exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩
    · have hN' := Finset.mem_Icc.mp (hS hNS)
      omega

/-- Pascal-type recurrence for `\widehat{AQ}_N(l, d)` (line 701): splitting subsets of
`{1, ..., N}` according to whether `N` is the largest part or is omitted. -/
theorem AQHat_succ {N l d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hl : l ≤ N) :
    AQHat N l d = AQHat (N - 1) l d + AQHat (N - 1) (N - l) (d - 1) := by
  let ℱ := ((Finset.Icc 1 N).powersetCard d).filter
    fun S ↦ altSum (S.sort (· ≥ ·)) = (l : ℤ)
  have hsplit : ℱ.card =
      (ℱ.filter fun S ↦ N ∉ S).card + (ℱ.filter fun S ↦ N ∈ S).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun S ↦ N ∈ S), add_comm]
  have hnot : (ℱ.filter fun S ↦ N ∉ S).card = AQHat (N - 1) l d := by
    unfold AQHat
    congr 1
    ext S
    simp only [ℱ, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨hS, hcard⟩, halt⟩, hNS⟩
      exact ⟨⟨(subset_Icc_iff_subset_Icc_pred hN).mp ⟨hS, hNS⟩, hcard⟩, halt⟩
    · rintro ⟨⟨hS, hcard⟩, halt⟩
      have h' := (subset_Icc_iff_subset_Icc_pred hN).mpr hS
      exact ⟨⟨⟨h'.1, hcard⟩, halt⟩, h'.2⟩
  have hmem : (ℱ.filter fun S ↦ N ∈ S).card = AQHat (N - 1) (N - l) (d - 1) := by
    unfold AQHat
    symm
    refine Finset.card_bij (fun T _ ↦ insert N T) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
      rcases hT with ⟨⟨hTsub, hTcard⟩, hTalt⟩
      have hNT : N ∉ T := fun h ↦ by
        have := Finset.mem_Icc.mp (hTsub h)
        omega
      have hge : ∀ b ∈ T, N ≥ b := fun b hb ↦ by
        have := Finset.mem_Icc.mp (hTsub hb)
        omega
      simp only [ℱ, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Finset.mem_insert_self N T⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
        · exact ((subset_Icc_iff_subset_Icc_pred hN).mpr hTsub).1 hxT
      · rw [Finset.card_insert_of_notMem hNT, hTcard]
        omega
      · rw [Finset.sort_insert (· ≥ ·) hge hNT, altSum_cons, hTalt]
        omega
    · intro T₁ _ T₂ _ hins
      have hNT₁ : N ∉ T₁ := by
        intro h
        have hT₁ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ‹T₁ ∈ _›).1
        have := Finset.mem_Icc.mp (hT₁.1 h)
        omega
      have hNT₂ : N ∉ T₂ := by
        intro h
        have hT₂ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ‹T₂ ∈ _›).1
        have := Finset.mem_Icc.mp (hT₂.1 h)
        omega
      calc T₁ = (insert N T₁).erase N := (Finset.erase_insert hNT₁).symm
        _ = (insert N T₂).erase N := by rw [hins]
        _ = T₂ := Finset.erase_insert hNT₂
    · intro S hS
      simp only [ℱ, Finset.mem_filter, Finset.mem_powersetCard] at hS
      rcases hS with ⟨⟨⟨hSsub, hScard⟩, hSalt⟩, hNS⟩
      refine ⟨S.erase N, ?_, Finset.insert_erase hNS⟩
      have hNT : N ∉ S.erase N := Finset.notMem_erase N S
      have hTsub : S.erase N ⊆ Finset.Icc 1 (N - 1) :=
        (subset_Icc_iff_subset_Icc_pred hN).mp
          ⟨(Finset.erase_subset N S).trans hSsub, hNT⟩
      have hge : ∀ b ∈ S.erase N, N ≥ b := fun b hb ↦ by
        have := Finset.mem_Icc.mp (hTsub hb)
        omega
      have hsort : S.sort (· ≥ ·) = N :: (S.erase N).sort (· ≥ ·) := by
        conv_lhs => rw [← Finset.insert_erase hNS]
        exact Finset.sort_insert (· ≥ ·) hge hNT
      rw [hsort, altSum_cons] at hSalt
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨hTsub, ?_⟩, ?_⟩
      · rw [Finset.card_erase_of_mem hNS, hScard]
      · omega
  change ℱ.card = _
  rw [hsplit, hnot, hmem]

/-- Explicit binomial formula (`Eq. (17)`, `main.tex:693`) for `\widehat{AQ}_N(l, d)`:
for `1 ≤ d ≤ N` and `l ≤ N`,
`\widehat{AQ}_N(l, d) = \binom{l - 1}{\lfloor (d - 1)/2 \rfloor} \binom{N - l}{\lfloor d/2 \rfloor}`
with the convention `\binom{-1}{b} = 0` when `l = 0`. -/
theorem AQHat_eq_choose :
    ∀ {N l d : ℕ}, 1 ≤ d → d ≤ N → l ≤ N →
      AQHat N l d =
        (if l = 0 then 0 else Nat.choose (l - 1) ((d - 1) / 2)) * Nat.choose (N - l) (d / 2)
  | 0, _, _, hd1, hdN, _ => by omega
  | N + 1, l, d, hd1, hdN, hl => by
    by_cases hl0 : l = 0
    · subst hl0
      rw [AQHat_zero_left hd1]
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0)]
      by_cases hlN : l = N + 1
      · subst hlN
        rw [AQHat_succ (by omega) hd1 le_rfl, Nat.add_sub_cancel,
          AQHat_eq_zero_of_lt_l (Nat.lt_succ_self N), zero_add, Nat.sub_self]
        rcases eq_or_lt_of_le hd1 with rfl | hd2
        · simp [AQHat_zero_card]
        · have hd1' : 1 ≤ d - 1 := by omega
          have hd2' : 0 < d / 2 := by omega
          rw [AQHat_zero_left hd1', Nat.choose_eq_zero_of_lt hd2', mul_zero]
      · have hlN' : l ≤ N := by omega
        rw [AQHat_succ (by omega) hd1 hl, Nat.add_sub_cancel]
        have hterm1 : AQHat N l d =
            Nat.choose (l - 1) ((d - 1) / 2) * Nat.choose (N - l) (d / 2) := by
          rcases eq_or_lt_of_le hdN with rfl | hdN'
          · rw [AQHat_eq_zero_of_lt_d (Nat.lt_succ_self N)]
            have hor : l - 1 < (N + 1 - 1) / 2 ∨ N - l < (N + 1) / 2 := by omega
            rcases hor with h1 | h2
            · rw [Nat.choose_eq_zero_of_lt h1, zero_mul]
            · rw [Nat.choose_eq_zero_of_lt h2, mul_zero]
          · have ih1 := AQHat_eq_choose (N := N) (l := l) (d := d) hd1 (by omega) hlN'
            rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0)] at ih1
        rcases eq_or_lt_of_le hd1 with rfl | hd2
        · have hne0 : N + 1 - l ≠ 0 := by omega
          rw [hterm1, Nat.sub_self, AQHat_zero_card,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), add_zero]
          simp
        · have hd1' : 1 ≤ d - 1 := by omega
          have hdN' : d - 1 ≤ N := by omega
          have hl' : N + 1 - l ≤ N := by omega
          have hl'ne : N + 1 - l ≠ 0 := by omega
          have ih2 := AQHat_eq_choose (N := N) (l := N + 1 - l) (d := d - 1) hd1' hdN' hl'
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl'ne)] at ih2
          have hsub1 : (N + 1 - l) - 1 = N - l := by omega
          have hsub2 : N - (N + 1 - l) = l - 1 := by omega
          have hdiv : (d - 1 - 1) / 2 = (d - 2) / 2 := by omega
          rw [hsub1, hsub2, hdiv] at ih2
          rw [hterm1, ih2]
          have hstep : d / 2 = (d - 2) / 2 + 1 := by omega
          have hnl : N + 1 - l = (N - l) + 1 := by omega
          rw [hstep, hnl, Nat.choose_succ_succ (N - l) ((d - 2) / 2)]
          ring

/-! ### Parity shift relations and Proposition `AQ-formula` -/

private def shiftFinEmb (N : ℕ) : Fin N ↪ ℕ where
  toFun i := i.val + 1
  inj' i j h := by
    dsimp only at h
    exact Fin.ext (by omega)

@[simp]
private theorem shiftFinEmb_apply (N : ℕ) (i : Fin N) : shiftFinEmb N i = i.val + 1 :=
  rfl

private theorem sort_map_shiftFinEmb (N : ℕ) (S : Finset (Fin N)) :
    (S.map (shiftFinEmb N)).sort (· ≥ ·) = ((S.sort (· ≥ ·)).map Fin.val).map (· + 1) := by
  have h1 : ((S.sort (· ≥ ·)).map (shiftFinEmb N)) = (S.map (shiftFinEmb N)).sort (· ≥ ·) :=
    Finset.map_sort (shiftFinEmb N) S (· ≥ ·) (· ≥ ·) fun _ _ _ _ ↦ by
      simp [shiftFinEmb_apply]
  rw [← h1]
  simp [shiftFinEmb_apply]

/-- For even `d`, `AQ_N(l, d) = \widehat{AQ}_N(l, d)` (line 717). -/
theorem AQ_eq_AQHat_even {N l d : ℕ} (hd : Even d) : AQ N l d = AQHat N l d := by
  unfold AQ AQHat
  refine Finset.card_bij (fun S _ ↦ S.map (shiftFinEmb N)) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    rcases hS with ⟨⟨_, hScard⟩, hSalt⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨by simp, Nat.succ_le_of_lt i.isLt⟩
    · rw [Finset.card_map, hScard]
    · rw [sort_map_shiftFinEmb, altSum_map_add_one_of_even, hSalt]
      simpa [Finset.length_sort, hScard] using hd
  · intro S₁ _ S₂ _ hmap
    exact Finset.map_injective (shiftFinEmb N) hmap
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rcases hT with ⟨⟨hTsub, hTcard⟩, hTalt⟩
    let S : Finset (Fin N) := Finset.univ.filter fun i ↦ i.val + 1 ∈ T
    have hmap : S.map (shiftFinEmb N) = T := by
      ext x
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        shiftFinEmb_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hxT
        have hx := Finset.mem_Icc.mp (hTsub hxT)
        exact ⟨⟨x - 1, by omega⟩, by simpa [Nat.sub_add_cancel hx.1] using hxT,
          Nat.sub_add_cancel hx.1⟩
    have hScard : S.card = d := by
      rw [← Finset.card_map (shiftFinEmb N), hmap, hTcard]
    refine ⟨S, ?_, hmap⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ S, hScard⟩, ?_⟩
    have h1 := congrArg (fun U : Finset ℕ ↦ altSum (U.sort (· ≥ ·))) hmap
    rw [sort_map_shiftFinEmb, altSum_map_add_one_of_even] at h1
    · exact h1.trans hTalt
    · simpa [Finset.length_sort, hScard] using hd

/-- For odd `d`, `AQ_N(l, d) = \widehat{AQ}_N(l + 1, d)` (line 717). -/
theorem AQ_eq_AQHat_odd {N l d : ℕ} (hd : Odd d) : AQ N l d = AQHat N (l + 1) d := by
  unfold AQ AQHat
  refine Finset.card_bij (fun S _ ↦ S.map (shiftFinEmb N)) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    rcases hS with ⟨⟨_, hScard⟩, hSalt⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨by simp, Nat.succ_le_of_lt i.isLt⟩
    · rw [Finset.card_map, hScard]
    · rw [sort_map_shiftFinEmb, altSum_map_add_one_of_odd, hSalt, Nat.cast_add, Nat.cast_one]
      simpa [Finset.length_sort, hScard] using hd
  · intro S₁ _ S₂ _ hmap
    exact Finset.map_injective (shiftFinEmb N) hmap
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rcases hT with ⟨⟨hTsub, hTcard⟩, hTalt⟩
    let S : Finset (Fin N) := Finset.univ.filter fun i ↦ i.val + 1 ∈ T
    have hmap : S.map (shiftFinEmb N) = T := by
      ext x
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        shiftFinEmb_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hxT
        have hx := Finset.mem_Icc.mp (hTsub hxT)
        exact ⟨⟨x - 1, by omega⟩, by simpa [Nat.sub_add_cancel hx.1] using hxT,
          Nat.sub_add_cancel hx.1⟩
    have hScard : S.card = d := by
      rw [← Finset.card_map (shiftFinEmb N), hmap, hTcard]
    refine ⟨S, ?_, hmap⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ S, hScard⟩, ?_⟩
    have h1 := congrArg (fun U : Finset ℕ ↦ altSum (U.sort (· ≥ ·))) hmap
    rw [sort_map_shiftFinEmb, altSum_map_add_one_of_odd] at h1
    · omega
    · simpa [Finset.length_sort, hScard] using hd

/-- Proposition 4 (`Eq. (16)`, `main.tex:667–682`), even `d` case: for `1 ≤ d ≤ N`
and `l < N`,
`AQ_N(l, d) = \binom{l - 1}{\lfloor (d - 1)/2 \rfloor} \binom{N - l}{\lfloor d/2 \rfloor}`
(with `\binom{-1}{b} = 0` when `l = 0`). -/
theorem AQ_eq_choose_even {N l d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) (hl : l < N) (heven : Even d) :
    AQ N l d =
      (if l = 0 then 0 else Nat.choose (l - 1) ((d - 1) / 2)) * Nat.choose (N - l) (d / 2) := by
  rw [AQ_eq_AQHat_even heven, AQHat_eq_choose hd1 hdN (Nat.le_of_lt hl)]

/-- Proposition 4 (`Eq. (16)`, `main.tex:667–682`), odd `d` case: for `1 ≤ d ≤ N`
and `l < N`,
`AQ_N(l, d) = \binom{l}{\lfloor (d - 1)/2 \rfloor} \binom{N - l - 1}{\lfloor d/2 \rfloor}`. -/
theorem AQ_eq_choose_odd {N l d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) (hl : l < N) (hodd : Odd d) :
    AQ N l d = Nat.choose l ((d - 1) / 2) * Nat.choose (N - l - 1) (d / 2) := by
  rw [AQ_eq_AQHat_odd hodd, AQHat_eq_choose hd1 hdN hl,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero l))]
  have hsub1 : (l + 1) - 1 = l := Nat.add_sub_cancel l 1
  have hsub2 : N - (l + 1) = N - l - 1 := by omega
  rw [hsub1, hsub2]

/-- Proposition 4 (`Eq. (16)`, `main.tex:667–682`) in combined piecewise form. -/
theorem AQ_eq_choose {N l d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) (hl : l < N) :
    AQ N l d =
      if Even d then
        (if l = 0 then 0 else Nat.choose (l - 1) ((d - 1) / 2)) * Nat.choose (N - l) (d / 2)
      else
        Nat.choose l ((d - 1) / 2) * Nat.choose (N - l - 1) (d / 2) := by
  by_cases heven : Even d
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heven h), AQ_eq_choose_even hd1 hdN hl heven]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heven),
      AQ_eq_choose_odd hd1 hdN hl (Nat.not_even_iff_odd.mp heven)]

/-! ### Corollary 1: Even/odd expansion of the generating polynomial -/

private theorem sum_Icc_even_eq_sum_Icc_half {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ d ∈ (Finset.Icc 1 N).filter Even, f d =
      ∑ k ∈ Finset.Icc 1 (N / 2), f (2 * k) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ 2 * k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, even_two_mul k⟩
  · intro k₁ _ k₂ _ h
    omega
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd1, hdN⟩, ⟨k, rfl⟩⟩
    exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

private theorem sum_Icc_odd_eq_sum_range_half {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ Even d), f d =
      ∑ k ∈ Finset.range ((N + 1) / 2), f (2 * k + 1) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ 2 * k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, Nat.not_even_two_mul_add_one k⟩
  · intro k₁ _ k₂ _ h
    omega
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd1, hdN⟩, hodd⟩
    rcases Nat.not_even_iff_odd.mp hodd with ⟨k, rfl⟩
    exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  · intro _ _
    rfl

/-- Corollary 1 (lines 728–740): splitting the generating polynomial expansion of
`\mathcal{F}_N[u_c](n)` into even powers `d = 2k` (`1 ≤ k ≤ \lfloor N/2 \rfloor`) and odd powers
`d = 2k + 1` (`0 ≤ k < \lfloor (N + 1)/2 \rfloor`, i.e., `2k + 1 ≤ N`), substituting the
explicit binomial formulas for `AQ_N(l, d)` and the periodicity `J^{2k} = (-1)^k I`,
`J^{2k+1} = (-1)^k J`. -/
theorem generatingPoly_eq_even_add_odd (N : ℕ) (u n : ℝ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ d ∈ Finset.Icc 1 N, ((u : ℂ) / (N : ℂ)) ^ d •
        ∑ l : Fin N, (AQ N l d : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d) =
    (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (∑ k ∈ Finset.Icc 1 (N / 2),
        ((-1 : ℂ) ^ k * ((u : ℂ) / (N : ℂ)) ^ (2 * k)) •
          ∑ l : Fin N,
            (((if (l : ℕ) = 0 then 0 else Nat.choose ((l : ℕ) - 1) (k - 1)) *
              Nat.choose (N - (l : ℕ)) k : ℕ) : ℂ) •
              E_delta N (-2 * (l : ℝ)) (n : ℝ)) +
      (∑ k ∈ Finset.range ((N + 1) / 2),
        ((-1 : ℂ) ^ k * ((u : ℂ) / (N : ℂ)) ^ (2 * k + 1)) •
          ∑ l : Fin N,
            ((Nat.choose (l : ℕ) k * Nat.choose (N - (l : ℕ) - 1) k : ℕ) : ℂ) •
              (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J)) := by
  let f : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun d ↦
    ((u : ℂ) / (N : ℂ)) ^ d •
      ∑ l : Fin N, (AQ N l d : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d)
  have hsplit : ∑ d ∈ Finset.Icc 1 N, f d =
      (∑ d ∈ (Finset.Icc 1 N).filter Even, f d) +
      (∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ Even d), f d) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Even f).symm
  have heven : ∑ d ∈ (Finset.Icc 1 N).filter Even, f d =
      ∑ k ∈ Finset.Icc 1 (N / 2),
        ((-1 : ℂ) ^ k * ((u : ℂ) / (N : ℂ)) ^ (2 * k)) •
          ∑ l : Fin N,
            (((if (l : ℕ) = 0 then 0 else Nat.choose ((l : ℕ) - 1) (k - 1)) *
              Nat.choose (N - (l : ℕ)) k : ℕ) : ℂ) •
              E_delta N (-2 * (l : ℝ)) (n : ℝ) := by
    rw [sum_Icc_even_eq_sum_Icc_half]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    dsimp only [f]
    have hd1 : 1 ≤ 2 * k := by omega
    have hdN : 2 * k ≤ N := by omega
    have hsub : (2 * k - 1) / 2 = k - 1 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    calc ((u : ℂ) / (N : ℂ)) ^ (2 * k) •
          ∑ l : Fin N, (AQ N l (2 * k) : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ (2 * k))
        = ((u : ℂ) / (N : ℂ)) ^ (2 * k) •
            ∑ l : Fin N, ((-1 : ℂ) ^ k) •
              ((((if (l : ℕ) = 0 then 0 else Nat.choose ((l : ℕ) - 1) (k - 1)) *
                Nat.choose (N - (l : ℕ)) k : ℕ) : ℂ) • E_delta N (-2 * (l : ℝ)) (n : ℝ)) := by
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [AQ_eq_choose_even hd1 hdN l.isLt (even_two_mul k), hsub, hdiv, J_pow_two_mul,
            mul_smul_comm, mul_one, smul_comm]
      _ = ((-1 : ℂ) ^ k * ((u : ℂ) / (N : ℂ)) ^ (2 * k)) •
            ∑ l : Fin N,
              (((if (l : ℕ) = 0 then 0 else Nat.choose ((l : ℕ) - 1) (k - 1)) *
                Nat.choose (N - (l : ℕ)) k : ℕ) : ℂ) •
                E_delta N (-2 * (l : ℝ)) (n : ℝ) := by
          rw [← Finset.smul_sum, smul_smul, mul_comm]
  have hodd : ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ Even d), f d =
      ∑ k ∈ Finset.range ((N + 1) / 2),
        ((-1 : ℂ) ^ k * ((u : ℂ) / (N : ℂ)) ^ (2 * k + 1)) •
          ∑ l : Fin N,
            ((Nat.choose (l : ℕ) k * Nat.choose (N - (l : ℕ) - 1) k : ℕ) : ℂ) •
              (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J) := by
    rw [sum_Icc_odd_eq_sum_range_half]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    dsimp only [f]
    have hd1 : 1 ≤ 2 * k + 1 := by omega
    have hdN : 2 * k + 1 ≤ N := by omega
    have hsub : ((2 * k + 1) - 1) / 2 = k := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    calc ((u : ℂ) / (N : ℂ)) ^ (2 * k + 1) •
          ∑ l : Fin N,
            (AQ N l (2 * k + 1) : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ (2 * k + 1))
        = ((u : ℂ) / (N : ℂ)) ^ (2 * k + 1) •
            ∑ l : Fin N, ((-1 : ℂ) ^ k) •
              (((Nat.choose (l : ℕ) k * Nat.choose (N - (l : ℕ) - 1) k : ℕ) : ℂ) •
                (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J)) := by
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [AQ_eq_choose_odd hd1 hdN l.isLt ⟨k, rfl⟩, hsub, hdiv, J_pow_two_mul_add_one,
            mul_smul_comm, smul_comm]
      _ = ((-1 : ℂ) ^ k * ((u : ℂ) / (N : ℂ)) ^ (2 * k + 1)) •
            ∑ l : Fin N,
              ((Nat.choose (l : ℕ) k * Nat.choose (N - (l : ℕ) - 1) k : ℕ) : ℂ) •
                (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J) := by
          rw [← Finset.smul_sum, smul_smul, mul_comm]
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ d ∈ Finset.Icc 1 N, f d = _
  rw [hsplit, heven, hodd, add_assoc]

/-! ### Proposition 3 (`Eq. (14)` and `Eq. (15)`) -/

/-- Proposition 3 (first formula `Eq. (14)`, `main.tex:639–643`): power series expansion of
`\mathcal{F}_N[u_c](n)` in terms of `AQ_N(l, d)`. -/
theorem discreteF_const_eq_sum_AQ (N : ℕ) (u : ℝ) (n : Fin N) :
    discreteF N (fun _ ↦ u) n =
      1 + ∑ d ∈ Finset.Icc 1 N, ((u : ℂ) / (N : ℂ)) ^ d •
        ∑ l : Fin N, (AQ N l d : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d) :=
  discreteF_const N u n

private lemma iteratedDeriv_ofRealCLM_comp :
    ∀ (d : ℕ) {f : ℝ → ℝ} (_hf : ContDiff ℝ d f) (x : ℝ),
      iteratedDeriv d (fun u : ℝ ↦ (f u : ℂ)) x = Complex.ofReal (iteratedDeriv d f x)
  | 0, _, _, _ => by simp
  | d + 1, f, hf, x => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hcd1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 d)
    have hderiv : deriv (fun u : ℝ ↦ (f u : ℂ)) = fun u : ℝ ↦ Complex.ofReal (deriv f u) := by
      ext u
      have hd : HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (Complex.ofRealCLM (deriv f u)) u :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
          ((hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      exact hd.deriv
    rw [hderiv, iteratedDeriv_ofRealCLM_comp d (contDiff_succ_iff_deriv.mp hf).2.2 x]

private lemma iteratedDeriv_mul_const_complex :
    ∀ (d : ℕ) {g : ℝ → ℂ} (_hg : ContDiff ℝ d g) (c : ℂ) (x : ℝ),
      iteratedDeriv d (fun u : ℝ ↦ g u * c) x = iteratedDeriv d g x * c
  | 0, _, _, _, _ => by simp
  | d + 1, g, hg, c, x => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hcd1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.le_add_left 1 d)
    have hderiv : deriv (fun u : ℝ ↦ g u * c) = fun u : ℝ ↦ deriv g u * c := by
      ext u
      exact (((hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt).mul_const c).deriv
    rw [hderiv, iteratedDeriv_mul_const_complex d (contDiff_succ_iff_deriv.mp hg).2.2 c x]

private lemma iteratedDeriv_ofReal_pow_zero (d m : ℕ) :
    iteratedDeriv d (fun u : ℝ ↦ (u : ℂ) ^ m) 0 =
      if m = d then (d.factorial : ℂ) else 0 := by
  have heq : (fun u : ℝ ↦ (u : ℂ) ^ m) = fun u : ℝ ↦ (((id u) ^ m : ℝ) : ℂ) := by
    ext u; simp
  rw [heq, iteratedDeriv_ofRealCLM_comp d (contDiff_id.pow m) 0]
  by_cases hmd : m = d
  · subst hmd
    simp [Nat.descFactorial_self]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmd)]
    simp only [Complex.ofReal_eq_zero]
    simp
    omega

/-- Proposition 3 (second formula `Eq. (15)`, `main.tex:646–650`): recovering `AQ_N(l_0, d)` from
the `d`-th derivative at `u = 0` of the inverse discrete Fourier transform of
`\mathcal{F}_N[u_c](n) J^{-d}`, scaled by `N^{d - 1} / d!`. -/
theorem AQ_eq_inv_dft_discreteF_const {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) (l₀ : Fin N) :
    ((N : ℂ) ^ (d - 1) / (d.factorial : ℂ)) *
      iteratedDeriv d (fun u : ℝ ↦
        ((∑ n : Fin N, E_delta N (2 * (l₀ : ℝ)) (n : ℝ) *
          discreteF N (fun _ ↦ u) n * J_inv_pow d)) 0 0) 0 =
      (AQ N l₀ d : ℂ) := by
  have hN : 0 < N := l₀.pos
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdfact : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hexpand : ∀ u : ℝ,
      ((∑ n : Fin N, E_delta N (2 * (l₀ : ℝ)) (n : ℝ) *
        discreteF N (fun _ ↦ u) n * J_inv_pow d)) 0 0 =
      ((∑ n : Fin N, E_delta N (2 * (l₀ : ℝ)) (n : ℝ)) * J_inv_pow d) 0 0 +
        ∑ d' ∈ Finset.Icc 1 N, (u : ℂ) ^ d' *
          (((1 : ℂ) / (N : ℂ)) ^ d' *
            ((∑ n : Fin N, E_delta N (2 * (l₀ : ℝ)) (n : ℝ) *
              (∑ l : Fin N, (AQ N l d' : ℂ) •
                (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d'))) * J_inv_pow d) 0 0) := by
    intro u
    have h1 : (∑ n : Fin N, E_delta N (2 * (l₀ : ℝ)) (n : ℝ) *
          discreteF N (fun _ ↦ u) n * J_inv_pow d) =
        (∑ n : Fin N, E_delta N (2 * (l₀ : ℝ)) (n : ℝ)) * J_inv_pow d +
        ∑ d' ∈ Finset.Icc 1 N, ∑ n : Fin N,
          (E_delta N (2 * (l₀ : ℝ)) (n : ℝ) *
            (((u : ℂ) / (N : ℂ)) ^ d' •
              ∑ l : Fin N, (AQ N l d' : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d'))) *
          J_inv_pow d := by
      simp_rw [discreteF_const_eq_sum_AQ, mul_add, add_mul, mul_one,
        Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [h1, Matrix.add_apply, Matrix.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [Matrix.sum_apply]
    have hterm : ∀ n : Fin N,
        ((E_delta N (2 * (l₀ : ℝ)) (n : ℝ) *
          (((u : ℂ) / (N : ℂ)) ^ d' •
            ∑ l : Fin N, (AQ N l d' : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d'))) *
          J_inv_pow d) 0 0 =
        ((u : ℂ) / (N : ℂ)) ^ d' *
          ((E_delta N (2 * (l₀ : ℝ)) (n : ℝ) *
            (∑ l : Fin N, (AQ N l d' : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d'))) *
            J_inv_pow d) 0 0 := by
      intro n
      rw [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← Matrix.sum_apply, ← Finset.sum_mul, div_pow, div_eq_mul_inv]
    ring
  simp_rw [hexpand]
  have hcd_const : ContDiff ℝ d (fun _ : ℝ ↦
      ((∑ n : Fin N, E_delta N (2 * (l₀ : ℝ)) (n : ℝ)) * J_inv_pow d) 0 0) := contDiff_const
  have hcd_sum : ContDiff ℝ d (fun u : ℝ ↦
      ∑ d' ∈ Finset.Icc 1 N, (u : ℂ) ^ d' *
        (((1 : ℂ) / (N : ℂ)) ^ d' *
          ((∑ n : Fin N, E_delta N (2 * (l₀ : ℝ)) (n : ℝ) *
            (∑ l : Fin N, (AQ N l d' : ℂ) •
              (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d'))) * J_inv_pow d) 0 0)) := by
    refine ContDiff.sum fun d' _ ↦ ?_
    have hp : ContDiff ℝ d (fun u : ℝ ↦ (u : ℂ) ^ d') :=
      (Complex.ofRealCLM.contDiff.of_le le_top).pow d'
    exact hp.mul contDiff_const
  have hd0 : d ≠ 0 := by omega
  rw [iteratedDeriv_fun_add hcd_const.contDiffAt hcd_sum.contDiffAt,
    iteratedDeriv_const, ite_eq_right_iff.mpr (fun h ↦ absurd h hd0), zero_add,
    iteratedDeriv_fun_sum]
  · have hterm_deriv : ∀ d' ∈ Finset.Icc 1 N,
        iteratedDeriv d (fun u : ℝ ↦ (u : ℂ) ^ d' *
          (((1 : ℂ) / (N : ℂ)) ^ d' *
            ((∑ n : Fin N, E_delta N (2 * (l₀ : ℝ)) (n : ℝ) *
              (∑ l : Fin N, (AQ N l d' : ℂ) •
                (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d'))) * J_inv_pow d) 0 0)) 0 =
        if d' = d then
          (d.factorial : ℂ) * (((1 : ℂ) / (N : ℂ)) ^ d *
            ((∑ n : Fin N, E_delta N (2 * (l₀ : ℝ)) (n : ℝ) *
              (∑ l : Fin N, (AQ N l d : ℂ) •
                (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d))) * J_inv_pow d) 0 0)
        else 0 := by
      intro d' _
      have hp : ContDiff ℝ d (fun u : ℝ ↦ (u : ℂ) ^ d') :=
        (Complex.ofRealCLM.contDiff.of_le le_top).pow d'
      rw [iteratedDeriv_mul_const_complex d hp, iteratedDeriv_ofReal_pow_zero]
      split_ifs with hdd
      · subst hdd; rfl
      · simp
    rw [Finset.sum_congr rfl hterm_deriv, Finset.sum_ite_eq' (Finset.Icc 1 N) d,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hd1, hdN⟩) h)]
    have horth_sum :
        (∑ n : Fin N, E_delta N (2 * (l₀ : ℝ)) (n : ℝ) *
          (∑ l : Fin N, (AQ N l d : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d))) *
          J_inv_pow d =
        ((AQ N l₀ d : ℂ) * (N : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hswap : ∀ n : Fin N,
          E_delta N (2 * (l₀ : ℝ)) (n : ℝ) *
            (∑ l : Fin N, (AQ N l d : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d)) =
          ∑ l : Fin N, (AQ N l d : ℂ) •
            ((E_delta N (2 * (l₀ : ℝ)) (n : ℝ) * E_delta N (-2 * (l : ℝ)) (n : ℝ)) * J ^ d) := by
        intro n
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [mul_smul_comm, mul_assoc]
      simp_rw [hswap]
      rw [Finset.sum_comm, Finset.sum_mul]
      have hinner : ∀ l : Fin N,
          (∑ n : Fin N, (AQ N l d : ℂ) •
            ((E_delta N (2 * (l₀ : ℝ)) (n : ℝ) * E_delta N (-2 * (l : ℝ)) (n : ℝ)) * J ^ d)) *
            J_inv_pow d =
          if l₀ = l then ((AQ N l₀ d : ℂ) * (N : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := by
        intro l
        rw [← Finset.smul_sum, ← Finset.sum_mul, sum_E_delta_mul_E_delta_neg hN l₀ l]
        split_ifs with hl
        · subst hl
          rw [smul_mul_assoc, smul_mul_assoc, one_mul, smul_mul_assoc,
            J_pow_mul_J_inv_pow, smul_smul]
        · simp
      rw [Finset.sum_congr rfl (fun l _ ↦ hinner l),
        Finset.sum_ite_eq (Finset.univ : Finset (Fin N)) l₀]
      simp
    rw [horth_sum, Matrix.smul_apply, one_eq_mat2, mat2_zero_zero, smul_eq_mul, mul_one]
    have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd1
    calc ((N : ℂ) ^ (d - 1) / (d.factorial : ℂ)) *
          ((d.factorial : ℂ) * (((1 : ℂ) / (N : ℂ)) ^ d * ((AQ N l₀ d : ℂ) * (N : ℂ))))
        = (((d.factorial : ℂ) / (d.factorial : ℂ)) *
            (((N : ℂ) ^ (d - 1) * (N : ℂ)) * ((1 : ℂ) / (N : ℂ)) ^ d)) * (AQ N l₀ d : ℂ) := by
          ring
      _ = (1 * ((N : ℂ) ^ d * ((1 : ℂ) / (N : ℂ)) ^ d)) * (AQ N l₀ d : ℂ) := by
          rw [div_self hdfact, ← pow_succ, hd_sub]
      _ = (AQ N l₀ d : ℂ) := by
          rw [← mul_pow, mul_one_div_cancel hN0, one_pow, mul_one, one_mul]
  · intro d' _
    exact (((Complex.ofRealCLM.contDiff.of_le le_top).pow d').mul contDiff_const).contDiffAt

end Papers.arxiv_2108_10158
