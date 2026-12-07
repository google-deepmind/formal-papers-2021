module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tooru Akagi, Yuki Kuhara, Takuya Mieno,
   Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda, "Combinatorics of minimal
   absent words for a sliding window", arXiv:2105.08496v3, https://arxiv.org/abs/2105.08496v3, DOI:
   https://doi.org/10.1016/j.tcs.2022.06.002. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08496.ExtensionTightness
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Left-Character Deletion and Single-Step Sliding Window Bounds for MAWs

This module formalizes Section 3.2 of Akagi et al., *Combinatorics of minimal absent words for a
sliding window* (`arXiv:2105.08496`), under standard Lean axioms:

1. **Left-character deletion (Corollary 2)**: upper bound
   `σ_{i,j} + d + 1` and matching tightness constructions over alphabets of size at least `3` via
   word reversal.
2. **Single-step sliding window bounds (Theorem 2)**: concrete
   `4 * d + 2` (and `6 * d`) upper bounds, `O(d)` asymptotic upper bounds, matching `≥ d` (`Ω(d)`)
   lower bounds, and `Θ(d)` characterization for a single unit shift of a length-`d` window.

## Main declarations

* `Papers.arxiv_2105_08496.card_symmDiff_cons_le`,
  `Papers.arxiv_2105_08496.card_symmDiff_subword_pred_left_le`,
  `Papers.arxiv_2105_08496.exists_tight_reduction_of_two_le`,
  `Papers.arxiv_2105_08496.tight_reduction_of_three_le_card`,
  `Papers.arxiv_2105_08496.tight_reduction_subword_of_three_le_card`,
  `Papers.arxiv_2105_08496.tight_reduction_subword_of_two_le`,
  `Papers.arxiv_2105_08496.tight_reduction_subword_length_one`: left-deletion bound and
  tightness.
* `Papers.arxiv_2105_08496.card_symmDiff_slide_window_le`,
  `Papers.arxiv_2105_08496.card_symmDiff_slide_window_le_six_mul`,
  `Papers.arxiv_2105_08496.card_symmDiff_slide_subword_le`: concrete linear upper bounds on a
  single window slide.
* `Papers.arxiv_2105_08496.isBigO_card_symmDiff_slide_window`,
  `Papers.arxiv_2105_08496.isBigO_card_symmDiff_slide_subword`,
  `Papers.arxiv_2105_08496.exists_slide_window_lower_bound`,
  `Papers.arxiv_2105_08496.exists_slide_subword_lower_bound`,
  `Papers.arxiv_2105_08496.exists_isBigO_slide_window_lower_bound`,
  `Papers.arxiv_2105_08496.exists_isTheta_slide_window`,
  `Papers.arxiv_2105_08496.exists_isBigO_slide_subword_lower_bound`,
  `Papers.arxiv_2105_08496.exists_isTheta_slide_subword`,
  `Papers.arxiv_2105_08496.isBigO_card_symmDiff_slide_fin_window`,
  `Papers.arxiv_2105_08496.exists_isTheta_slide_fin_window`: `O(d)` upper, `Ω(d)` lower, and
  `Θ(d)` bounds for one slide step over fixed and growing alphabets.

## Source correspondence

Corresponds to `maw.tex` (§3.2):
* Corollary 2 (`maw.tex:280–287`):
  `card_symmDiff_cons_le`, `card_symmDiff_subword_pred_left_le`,
  `exists_tight_reduction_of_two_le`, `tight_reduction_of_three_le_card`,
  `tight_reduction_subword_of_three_le_card`, `tight_reduction_subword_of_two_le`,
  `tight_reduction_subword_length_one`.
* Theorem 2 (`maw.tex:298–307`):
  `card_symmDiff_slide_window_le`, `card_symmDiff_slide_window_le_six_mul`,
  `card_symmDiff_slide_subword_le`, `isBigO_card_symmDiff_slide_window`,
  `isBigO_card_symmDiff_slide_subword`, `exists_slide_window_lower_bound`,
  `exists_slide_subword_lower_bound`, `exists_isBigO_slide_window_lower_bound`,
  `exists_isTheta_slide_window`, `exists_isBigO_slide_subword_lower_bound`,
  `exists_isTheta_slide_subword`, `isBigO_card_symmDiff_slide_fin_window`,
  `exists_isTheta_slide_fin_window`.
-/

public section

namespace Papers.arxiv_2105_08496

open scoped symmDiff

section ReductionAndSlideBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Left-character deletion bounds and tightness -/

/-- Symmetric left-extension/deletion bound: for any nonempty word `S` and letter `a`,
`#(S.minimalAbsentWords ∆ (a :: S).minimalAbsentWords) ≤ S.toFinset.card + S.length + 1`. -/
theorem card_symmDiff_cons_le (a : α) (S : List α) (hS : 1 ≤ S.length) :
    (S.minimalAbsentWords ∆ (a :: S).minimalAbsentWords).card ≤
      S.toFinset.card + S.length + 1 := by
  rw [← List.card_symmDiff_minimalAbsentWords_reverse, List.reverse_cons]
  simpa [List.toFinset_reverse] using card_symmDiff_append_le S.reverse a (by simpa using hS)

/-- Slice version for left deletion: for `1 < i ≤ j ≤ T.length`, the MAW symmetric difference
between `T[i..j]` and `T[i-1..j]` is at most `windowAlphaCard T i j + (j - i + 1) + 1`. -/
theorem card_symmDiff_subword_pred_left_le (T : List α) {i j : ℕ}
    (hi : 1 < i) (hij : i ≤ j) (hj : j ≤ T.length) :
    ((subword T i j).minimalAbsentWords ∆ (subword T (i - 1) j).minimalAbsentWords).card ≤
      windowAlphaCard T i j + (j - i + 1) + 1 := by
  rw [subword_pred_left hi hij hj, windowAlphaCard_def]
  have hlen : (subword T i j).length = j - i + 1 := length_subword (by omega) hij hj
  rw [← hlen]
  exact card_symmDiff_cons_le T[i - 2] (subword T i j) (by omega)

/-- Parameterized tightness of the left-deletion bound for `2 ≤ σ' ≤ d` and
`σ' + 1 ≤ Fintype.card α`. -/
theorem exists_tight_reduction_of_two_le (σ' d : ℕ) (hσ' : 2 ≤ σ') (hσ'd : σ' ≤ d)
    (hα : σ' + 1 ≤ Fintype.card α) :
    ∃ (Z : List α) (a : α),
      Z.length = d ∧ Z.toFinset.card = σ' ∧
      (Z.minimalAbsentWords ∆ (a :: Z).minimalAbsentWords).card = σ' + d + 1 := by
  obtain ⟨Z, a, hlen, hcard, hsymm⟩ := exists_tight_extension_of_two_le σ' d hσ' hσ'd hα
  refine ⟨Z.reverse, a, by simpa using hlen, by simpa [List.toFinset_reverse] using hcard, ?_⟩
  rw [← List.card_symmDiff_minimalAbsentWords_reverse, List.reverse_reverse, List.reverse_cons,
    List.reverse_reverse]
  exact hsymm

/-- Tightness of the left-deletion bound `σ_{i,j} + d + 1` for every `1 ≤ d` over alphabets of
size at least `3`. -/
theorem tight_reduction_of_three_le_card (hα : 3 ≤ Fintype.card α) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (Z : List α) (a : α),
      Z.length = d ∧ Z.toFinset.card + 1 ≤ Fintype.card α ∧
      (Z.minimalAbsentWords ∆ (a :: Z).minimalAbsentWords).card = Z.toFinset.card + d + 1 := by
  obtain ⟨Z, a, hlen, hcard, hsymm⟩ := tight_extension_of_three_le_card hα hd
  refine ⟨Z.reverse, a, by simpa using hlen, by simpa [List.toFinset_reverse] using hcard, ?_⟩
  rw [← List.card_symmDiff_minimalAbsentWords_reverse, List.reverse_reverse, List.reverse_cons,
    List.reverse_reverse]
  simpa [List.toFinset_reverse] using hsymm

/-- Slice version of left-deletion tightness for every length `1 ≤ d` over alphabets of size at
least `3`. -/
theorem tight_reduction_subword_of_three_le_card (hα : 3 ≤ Fintype.card α) {d : ℕ} (hd : 1 ≤ d) :
    ∃ T : List α, d + 1 ≤ T.length ∧ windowAlphaCard T 2 (d + 1) + 1 ≤ Fintype.card α ∧
      ((subword T 2 (d + 1)).minimalAbsentWords ∆
        (subword T 1 (d + 1)).minimalAbsentWords).card =
        windowAlphaCard T 2 (d + 1) + d + 1 := by
  obtain ⟨Z, a, hlen, hcard, hsymm⟩ := tight_reduction_of_three_le_card hα hd
  have hsub2 : subword (a :: Z) 2 (d + 1) = Z := by
    rw [subword_of_le (a :: Z) (by omega) (by omega), window_def]
    have hd_sub : d + 1 - 2 + 1 = Z.length := by omega
    rw [hd_sub]
    simp
  have hsub1 : subword (a :: Z) 1 (d + 1) = a :: Z := by
    rw [subword_of_le (a :: Z) (le_refl 1) (by omega), window_def, List.drop_zero,
      List.take_of_length_le (by simp [hlen])]
  refine ⟨a :: Z, by simp [hlen], ?_, ?_⟩
  · rwa [windowAlphaCard_def, hsub2]
  · rwa [windowAlphaCard_def, hsub2, hsub1]

/-! ### `Θ(d)` bounds for a single unit slide -/

/-- A single unit slide of a length-`d` window (`1 ≤ d`, `i + d < T.length`) changes at most
`4 * d + 2` minimal absent words. -/
theorem card_symmDiff_slide_window_le (T : List α) {i d : ℕ}
    (hd : 1 ≤ d) (hid : i + d < T.length) :
    ((window T i d).minimalAbsentWords ∆ (window T (i + 1) d).minimalAbsentWords).card ≤
      4 * d + 2 := by
  have htri := card_symmDiff_minimalAbsentWords_triangle (window T i d)
    (window T i (d + 1)) (window T (i + 1) d)
  have hright : ((window T i d).minimalAbsentWords ∆
      (window T i (d + 1)).minimalAbsentWords).card ≤ 2 * d + 1 := by
    rw [window_succ_right hid]
    have hlen : (window T i d).length = d := length_window_of_le hid.le
    have hle := card_symmDiff_append_le (window T i d) T[i + d] (by omega)
    have hcard : (window T i d).toFinset.card ≤ d := (List.toFinset_card_le _).trans_eq hlen
    omega
  have hleft : ((window T i (d + 1)).minimalAbsentWords ∆
      (window T (i + 1) d).minimalAbsentWords).card ≤ 2 * d + 1 := by
    rw [symmDiff_comm, window_succ_left (by omega)]
    have hlen : (window T (i + 1) d).length = d := length_window_of_le (by omega)
    have hle := card_symmDiff_cons_le T[i] (window T (i + 1) d) (by omega)
    have hcard : (window T (i + 1) d).toFinset.card ≤ d := (List.toFinset_card_le _).trans_eq hlen
    omega
  omega

/-- Weakened linear bound `≤ 6 * d` for a single unit slide when `1 ≤ d`. -/
theorem card_symmDiff_slide_window_le_six_mul (T : List α) {i d : ℕ}
    (hd : 1 ≤ d) (hid : i + d < T.length) :
    ((window T i d).minimalAbsentWords ∆ (window T (i + 1) d).minimalAbsentWords).card ≤
      6 * d :=
  (card_symmDiff_slide_window_le T hd hid).trans (by omega)

/-- Slice version: for `1 ≤ d`, `1 ≤ i`, and `i + d ≤ T.length`, sliding `T[i..i+d-1]` to
`T[i+1..i+d]` changes at most `4 * d + 2` minimal absent words. -/
theorem card_symmDiff_slide_subword_le (T : List α) {i d : ℕ}
    (hd : 1 ≤ d) (hi : 1 ≤ i) (hid : i + d ≤ T.length) :
    ((subword T i (i + d - 1)).minimalAbsentWords ∆
      (subword T (i + 1) (i + d)).minimalAbsentWords).card ≤ 4 * d + 2 := by
  rw [subword_of_le T hi (by omega), subword_of_le T (by omega) (by omega)]
  have h1 : (i + d - 1) - i + 1 = d := by omega
  have h2 : (i + d) - (i + 1) + 1 = d := by omega
  have h3 : i + 1 - 1 = i := by omega
  have hi1 : i - 1 + 1 = i := by omega
  rw [h1, h2, h3, ← hi1]
  exact card_symmDiff_slide_window_le T hd (by omega)

/-- Asymptotic `O(d)` upper bound for any valid family of sliding windows `(T d, i d)`. -/
theorem isBigO_card_symmDiff_slide_window (T : ℕ → List α) (i : ℕ → ℕ)
    (h : ∀ᶠ d in Filter.atTop, 1 ≤ d ∧ i d + d < (T d).length) :
    (fun d : ℕ ↦
      (((window (T d) (i d) d).minimalAbsentWords ∆
        (window (T d) (i d + 1) d).minimalAbsentWords).card : ℝ)) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 6 ?_
  filter_upwards [h] with d hd
  have hleR : (((window (T d) (i d) d).minimalAbsentWords ∆
      (window (T d) (i d + 1) d).minimalAbsentWords).card : ℝ) ≤ 6 * (d : ℝ) := by
    exact_mod_cast card_symmDiff_slide_window_le_six_mul (T d) hd.1 hd.2
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hleR

/-- Slice version of the asymptotic `O(d)` upper bound for any valid family `(T d, i d)`. -/
theorem isBigO_card_symmDiff_slide_subword (T : ℕ → List α) (i : ℕ → ℕ)
    (h : ∀ᶠ d in Filter.atTop, 1 ≤ d ∧ 1 ≤ i d ∧ i d + d ≤ (T d).length) :
    (fun d : ℕ ↦
      (((subword (T d) (i d) (i d + d - 1)).minimalAbsentWords ∆
        (subword (T d) (i d + 1) (i d + d)).minimalAbsentWords).card : ℝ)) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 6 ?_
  filter_upwards [h] with d hd
  have hleR : (((subword (T d) (i d) (i d + d - 1)).minimalAbsentWords ∆
      (subword (T d) (i d + 1) (i d + d)).minimalAbsentWords).card : ℝ) ≤ 6 * (d : ℝ) := by
    exact_mod_cast (card_symmDiff_slide_subword_le (T d) hd.1 hd.2.1 hd.2.2).trans (by omega)
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hleR

private theorem slide_lower_bound_three_le {a b : α} (hab : a ≠ b) {d : ℕ} (hd : 3 ≤ d) :
    let T' : List α := [a, a] ++ List.replicate (d - 2) b ++ [a]
    d + 1 ≤ T'.length ∧ 0 + d < T'.length ∧
      d ≤ ((window T' 0 d).minimalAbsentWords ∆ (window T' 1 d).minimalAbsentWords).card := by
  let T' : List α := [a, a] ++ List.replicate (d - 2) b ++ [a]
  have hT'_len : T'.length = d + 1 := by simp [T']; omega
  let W₁ := [a, a] ++ List.replicate (d - 2) b
  let W₂ := [a] ++ List.replicate (d - 2) b ++ [a]
  have hW1 : window T' 0 d = W₁ := by
    rw [window_def, List.drop_zero]
    simpa [T', W₁, List.append_assoc] using
      List.take_left' (l₁ := W₁) (l₂ := [a]) (by simp [W₁]; omega)
  have hW2 : window T' 1 d = W₂ := by
    rw [window_def]
    have hdrop : T'.drop 1 = W₂ := by simp [T', W₂]
    rw [hdrop, List.take_of_length_le (by simp [W₂]; omega)]
  have hW₁_get : ∀ m : ℕ, 2 ≤ m → m < d → W₁[m]? = some b := by
    intro m hm1 hm2
    have hcons : W₁ = a :: a :: List.replicate (d - 2) b := rfl
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [hcons, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_replicate,
      ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
  have hW₂_get : ∀ m : ℕ, 1 ≤ m → m + 1 < d → W₂[m]? = some b := by
    intro m hm1 hm2
    have hcons : W₂ = a :: (List.replicate (d - 2) b ++ [a]) := rfl
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hcons, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
  have hnot_ba_W₁ : ¬ [b, a] <:+: W₁ := by
    rintro ⟨l, r, hlr⟩
    have hlen : l.length + 2 + r.length = d := by
      have := congrArg List.length hlr; simp [W₁] at this; omega
    rcases lt_or_ge l.length 2 with hl2 | hl2
    · have h0 := congrArg (fun L : List α ↦ L[l.length]?) hlr
      rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.cons_append, List.getElem?_cons_zero] at h0
      rcases (by omega : l.length = 0 ∨ l.length = 1) with hl | hl
      · simp only [hl, W₁, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h0
        exact hab h0.symm
      · simp only [hl, W₁, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at h0
        exact hab h0.symm
    · have h1 := congrArg (fun L : List α ↦ L[l.length + 1]?) hlr
      have hle1 : l.length ≤ l.length + 1 := by omega
      have hsub1 : l.length + 1 - l.length = 1 := by omega
      rw [List.append_assoc, List.getElem?_append_right hle1, hsub1,
        hW₁_get (l.length + 1) (by omega) (by omega)] at h1
      simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h1
      exact hab h1
  have hnot_aa_W₂ : ¬ [a, a] <:+: W₂ := by
    rintro ⟨l, r, hlr⟩
    have hlen : l.length + 2 + r.length = d := by
      have := congrArg List.length hlr; simp [W₂] at this; omega
    by_cases hl0 : l.length = 0
    · have h1 := congrArg (fun L : List α ↦ L[l.length + 1]?) hlr
      have hle1 : l.length ≤ l.length + 1 := by omega
      have hsub1 : l.length + 1 - l.length = 1 := by omega
      rw [List.append_assoc, List.getElem?_append_right hle1, hsub1, hl0, zero_add,
        hW₂_get 1 (by omega) (by omega)] at h1
      simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h1
      exact hab h1
    · have h0 := congrArg (fun L : List α ↦ L[l.length]?) hlr
      rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
        hW₂_get l.length (by omega) (by omega)] at h0
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h0
      exact hab h0
  have hnot_aaa_W₁ : ¬ [a, a, a] <:+: W₁ := by
    rintro ⟨l, r, hlr⟩
    have hlen : l.length + 3 + r.length = d := by
      have := congrArg List.length hlr; simp [W₁] at this; omega
    have h2 := congrArg (fun L : List α ↦ L[l.length + 2]?) hlr
    have hle2 : l.length ≤ l.length + 2 := by omega
    have hsub2 : l.length + 2 - l.length = 2 := by omega
    rw [List.append_assoc, List.getElem?_append_right hle2, hsub2,
      hW₁_get (l.length + 2) (by omega) (by omega)] at h2
    simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h2
    exact hab h2
  have hmem_aaa : [a, a, a] ∈ W₁.minimalAbsentWords ∆ W₂.minimalAbsentWords := by
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
    exact Or.inl ⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨hnot_aaa_W₁,
      ⟨[], List.replicate (d - 2) b, by simp [W₁]⟩,
      ⟨[], List.replicate (d - 2) b, by simp [W₁]⟩⟩,
      fun h ↦ hnot_aa_W₂ (List.isMinimalAbsentWord_iff_drop_dropLast.mp h).2.1⟩
  have hmem_ba : [b, a] ∈ W₁.minimalAbsentWords ∆ W₂.minimalAbsentWords := by
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
    refine Or.inl ⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨hnot_ba_W₁,
      (List.singleton_infix_iff a W₁).mpr (by simp [W₁]),
      (List.singleton_infix_iff b W₁).mpr
        (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))⟩,
      fun h ↦ h.not_infix ?_⟩
    have hrep : List.replicate (d - 2) b = List.replicate (d - 3) b ++ [b] := by
      have h1 : d - 2 = (d - 3) + 1 := by omega
      conv_lhs => rw [h1, List.replicate_add, List.replicate_one]
    refine ⟨[a] ++ List.replicate (d - 3) b, [], ?_⟩
    simp [W₂, hrep, List.append_assoc]
  let u : ℕ → List α := fun k ↦ [a] ++ List.replicate k b ++ [a]
  have hmem_uk : ∀ k ∈ Finset.range (d - 2),
      u k ∈ W₁.minimalAbsentWords ∆ W₂.minimalAbsentWords := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
    refine Or.inr ⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨l, r, hlr⟩
      have hlen : l.length + k + 2 + r.length = d := by
        have := congrArg List.length hlr; simp [u, W₂] at this; omega
      by_cases hl0 : l.length = 0
      · have hl_nil : l = [] := List.eq_nil_of_length_eq_zero hl0
        have hq := congrArg (fun L : List α ↦ L[k + 1]?) hlr
        rw [hl_nil, List.nil_append, List.getElem?_append_left (by simp [u]),
          hW₂_get (k + 1) (by omega) (by omega)] at hq
        simp only [u, List.cons_append, List.nil_append, List.getElem?_cons_succ,
          List.getElem?_append_right (by simp : (List.replicate k b).length ≤ k),
          List.length_replicate, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hq
        exact hab hq
      · have hq := congrArg (fun L : List α ↦ L[l.length]?) hlr
        rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
          hW₂_get l.length (by omega) (by omega)] at hq
        simp only [u, List.cons_append, List.nil_append, List.getElem?_cons_zero,
          Option.some.injEq] at hq
        exact hab hq
    · have hrep : List.replicate (d - 2) b =
          List.replicate (d - 2 - k) b ++ List.replicate k b := by
        rw [← List.replicate_add]; congr 1; omega
      have hd1 : (u k).drop 1 = List.replicate k b ++ [a] := by simp [u]
      rw [hd1]
      refine ⟨[a] ++ List.replicate (d - 2 - k) b, [], ?_⟩
      dsimp only [W₂]
      rw [hrep]
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
    · have hdl : (u k).dropLast = [a] ++ List.replicate k b := by
        change (([a] ++ List.replicate k b) ++ [a]).dropLast = [a] ++ List.replicate k b
        exact List.dropLast_concat
      have hrep : List.replicate (d - 2) b =
          List.replicate k b ++ List.replicate (d - 2 - k) b := by
        rw [← List.replicate_add]; congr 1; omega
      rw [hdl]
      refine ⟨[], List.replicate (d - 2 - k) b ++ [a], ?_⟩
      dsimp only [W₂]
      rw [hrep]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · intro hmaw
      by_cases hk0 : k = 0
      · exact hmaw.not_infix ⟨[], List.replicate (d - 2) b, by simp [u, hk0, W₁]⟩
      · have hdrop := (List.isMinimalAbsentWord_iff_drop_dropLast.mp hmaw).2.1
        have hdrop_eq : (u k).drop 1 = List.replicate k b ++ [a] := by simp [u]
        rw [hdrop_eq] at hdrop
        have hba : [b, a] <:+: List.replicate k b ++ [a] := by
          have hk1 : k = (k - 1) + 1 := by omega
          refine ⟨List.replicate (k - 1) b, [], ?_⟩
          conv_rhs => rw [hk1, List.replicate_add, List.replicate_one]
          simp [List.append_assoc]
        exact hnot_ba_W₁ (hba.trans hdrop)
  let S_img := (Finset.range (d - 2)).image u
  let S_all := insert [a, a, a] (insert [b, a] S_img)
  have hS_sub : S_all ⊆ W₁.minimalAbsentWords ∆ W₂.minimalAbsentWords := by
    intro w hw
    simp only [S_all, S_img, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hw
    rcases hw with rfl | rfl | ⟨k, hk, rfl⟩
    · exact hmem_aaa
    · exact hmem_ba
    · exact hmem_uk k (Finset.mem_range.mpr hk)
  have hba_not : [b, a] ∉ S_img := by
    intro hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    have h0 := congrArg (fun l : List α ↦ l[0]?) hk
    simp only [u, List.cons_append, List.nil_append, List.getElem?_cons_zero,
      Option.some.injEq] at h0
    exact hab h0
  have haaa_not : [a, a, a] ∉ insert [b, a] S_img := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h1
    · have := congrArg List.length h1; simp at this
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
      have hlen : (u k).length = 3 := by simpa using congrArg List.length hk
      obtain rfl : k = 1 := by simp [u] at hlen; omega
      have h1 := congrArg (fun l : List α ↦ l[1]?) hk
      simp only [u, List.replicate_one, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
      exact hab h1.symm
  have hcard_img : S_img.card = d - 2 := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by
      simpa [u] using congrArg List.length h), Finset.card_range]
  have hcard_all : S_all.card = d := by
    simp only [S_all]
    rw [Finset.card_insert_of_notMem haaa_not, Finset.card_insert_of_notMem hba_not, hcard_img]
    omega
  refine ⟨by rw [hT'_len], by rw [hT'_len]; omega, ?_⟩
  rw [hW1, hW2]
  exact hcard_all ▸ Finset.card_le_card hS_sub

/-- Matching `Ω(d)` lower bound over any alphabet of size at least `2`: for every `d ≥ 1`, there
exists a word `T'` of length at least `d + 1` and a slide offset `j` whose single-step MAW
symmetric difference has size at least `d`. -/
theorem exists_slide_window_lower_bound (hα : 2 ≤ Fintype.card α) (d : ℕ) (hd : 1 ≤ d) :
    ∃ T' : List α, d + 1 ≤ T'.length ∧ ∃ j : ℕ, j + d < T'.length ∧
      d ≤ ((window T' j d).minimalAbsentWords ∆ (window T' (j + 1) d).minimalAbsentWords).card := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨[a, b], by simp, 0, by simp, ?_⟩
    have hW1 : window [a, b] 0 1 = [a] := by simp [window_def]
    have hW2 : window [a, b] 1 1 = [b] := by simp [window_def]
    rw [hW1, hW2, symmDiff_comm]
    exact Finset.card_pos.mpr ⟨[a], Finset.mem_symmDiff.mpr (Or.inl
      ⟨List.mem_minimalAbsentWords.mpr (List.isMinimalAbsentWord_singleton_iff.mpr (by simp [hab])),
        fun h ↦ (List.isMinimalAbsentWord_singleton_iff.mp
          (List.mem_minimalAbsentWords.mp h)) (by simp)⟩)⟩
  · by_cases hd2 : d = 2
    · subst hd2
      refine ⟨[a, b, a], by simp, 0, by simp, ?_⟩
      have hW1 : window [a, b, a] 0 2 = [a, b] := by simp [window_def]
      have hW2 : window [a, b, a] 1 2 = [b, a] := by simp [window_def]
      rw [hW1, hW2]
      have hab_mem : [a, b] ∈ ([a, b] : List α).minimalAbsentWords ∆
          ([b, a] : List α).minimalAbsentWords := by
        rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
        refine Or.inr ⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨?_,
          ⟨[], [a], rfl⟩, ⟨[b], [], rfl⟩⟩, fun h ↦ h.not_infix ⟨[], [], rfl⟩⟩
        rintro ⟨l, r, hlr⟩
        have hlen := congrArg List.length hlr
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hl0 := List.eq_nil_of_length_eq_zero (by omega : l.length = 0)
        have hr0 := List.eq_nil_of_length_eq_zero (by omega : r.length = 0)
        subst hl0; subst hr0
        simp only [List.nil_append, List.append_nil, List.cons.injEq] at hlr
        exact hab hlr.1
      have hba_mem : [b, a] ∈ ([a, b] : List α).minimalAbsentWords ∆
          ([b, a] : List α).minimalAbsentWords := by
        rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
        refine Or.inl ⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨?_,
          ⟨[], [b], rfl⟩, ⟨[a], [], rfl⟩⟩, fun h ↦ h.not_infix ⟨[], [], rfl⟩⟩
        rintro ⟨l, r, hlr⟩
        have hlen := congrArg List.length hlr
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hl0 := List.eq_nil_of_length_eq_zero (by omega : l.length = 0)
        have hr0 := List.eq_nil_of_length_eq_zero (by omega : r.length = 0)
        subst hl0; subst hr0
        simp only [List.nil_append, List.append_nil, List.cons.injEq] at hlr
        exact hab hlr.1.symm
      have hsub : {[a, b], [b, a]} ⊆
          ([a, b] : List α).minimalAbsentWords ∆ ([b, a] : List α).minimalAbsentWords := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hcard2 : ({[a, b], [b, a]} : Finset (List α)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
      exact hcard2 ▸ Finset.card_le_card hsub
    · have hres := slide_lower_bound_three_le hab (by omega : 3 ≤ d)
      exact ⟨[a, a] ++ List.replicate (d - 2) b ++ [a], hres.1, 0, hres.2.1, hres.2.2⟩

/-- Slice version of the `Ω(d)` single-slide lower bound over alphabets of size at least `2`. -/
theorem exists_slide_subword_lower_bound (hα : 2 ≤ Fintype.card α) (d : ℕ) (hd : 1 ≤ d) :
    ∃ T' : List α, d + 1 ≤ T'.length ∧ ∃ j : ℕ, 1 ≤ j ∧ j + d ≤ T'.length ∧
      d ≤ ((subword T' j (j + d - 1)).minimalAbsentWords ∆
        (subword T' (j + 1) (j + d)).minimalAbsentWords).card := by
  obtain ⟨T', hlen, j, hj, hcard⟩ := exists_slide_window_lower_bound hα d hd
  refine ⟨T', hlen, j + 1, by omega, by omega, ?_⟩
  rw [subword_of_le T' (by omega) (by omega), subword_of_le T' (by omega) (by omega)]
  have h1 : (j + 1 + d - 1) - (j + 1) + 1 = d := by omega
  have h2 : (j + 1 + d) - (j + 1 + 1) + 1 = d := by omega
  have h3 : j + 1 - 1 = j := by omega
  have h4 : j + 1 + 1 - 1 = j + 1 := by omega
  rw [h1, h2, h3, h4]
  exact hcard

/-- Asymptotic `Ω(d)` lower bound for unit window slides over alphabets of size at least `2`. -/
theorem exists_isBigO_slide_window_lower_bound (hα : 2 ≤ Fintype.card α) :
    ∃ (T' : ℕ → List α) (j : ℕ → ℕ),
      (∀ d : ℕ, 1 ≤ d → d + 1 ≤ (T' d).length ∧ j d + d < (T' d).length) ∧
      (fun d : ℕ ↦ (d : ℝ)) =O[Filter.atTop]
        (fun d : ℕ ↦
          (((window (T' d) (j d) d).minimalAbsentWords ∆
            (window (T' d) (j d + 1) d).minimalAbsentWords).card : ℝ)) := by
  classical
  have hpick : ∀ d : ℕ, ∃ p : List α × ℕ,
      (1 ≤ d → d + 1 ≤ p.1.length ∧ p.2 + d < p.1.length ∧
        d ≤ ((window p.1 p.2 d).minimalAbsentWords ∆
          (window p.1 (p.2 + 1) d).minimalAbsentWords).card) := by
    intro d
    by_cases hd : 1 ≤ d
    · obtain ⟨T', hlen, j, hj, hcard⟩ := exists_slide_window_lower_bound hα d hd
      exact ⟨(T', j), fun _ ↦ ⟨hlen, hj, hcard⟩⟩
    · exact ⟨([], 0), fun h ↦ (hd h).elim⟩
  let T' : ℕ → List α := fun d ↦ (Classical.choose (hpick d)).1
  let j : ℕ → ℕ := fun d ↦ (Classical.choose (hpick d)).2
  refine ⟨T', j, fun d hd ↦
    ⟨(Classical.choose_spec (hpick d) hd).1, (Classical.choose_spec (hpick d) hd).2.1⟩, ?_⟩
  refine Asymptotics.IsBigO.of_bound 1 ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun d hd ↦ ?_⟩
  have hleR : (d : ℝ) ≤ (((window (T' d) (j d) d).minimalAbsentWords ∆
      (window (T' d) (j d + 1) d).minimalAbsentWords).card : ℝ) := by
    exact_mod_cast (Classical.choose_spec (hpick d) hd).2.2
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hleR

/-- Combined `Θ(d)` asymptotic characterization for the worst-case unit-slide change over any
alphabet of size at least `2`. -/
theorem exists_isTheta_slide_window (hα : 2 ≤ Fintype.card α) :
    ∃ (T' : ℕ → List α) (j : ℕ → ℕ),
      (∀ d : ℕ, 1 ≤ d → d + 1 ≤ (T' d).length ∧ j d + d < (T' d).length) ∧
      (fun d : ℕ ↦
        (((window (T' d) (j d) d).minimalAbsentWords ∆
          (window (T' d) (j d + 1) d).minimalAbsentWords).card : ℝ)) =Θ[Filter.atTop]
        (fun d : ℕ ↦ (d : ℝ)) := by
  obtain ⟨T', j, hvalid, hlb⟩ := exists_isBigO_slide_window_lower_bound hα
  have hub := isBigO_card_symmDiff_slide_window T' j
    (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ⟨hd, (hvalid d hd).2⟩⟩)
  exact ⟨T', j, hvalid, hub.antisymm hlb⟩

/-- Full-alphabet slice witness for left-deletion tightness when `2 ≤ σ' ≤ d` and
`σ' + 1 ≤ Fintype.card α`. -/
theorem tight_reduction_subword_of_two_le (σ' d : ℕ) (hσ' : 2 ≤ σ') (hσ'd : σ' ≤ d)
    (hα : σ' + 1 ≤ Fintype.card α) :
    ∃ T : List α, d + 1 ≤ T.length ∧ T.toFinset.card = Fintype.card α ∧
      windowAlphaCard T 2 (d + 1) = σ' ∧
      ((subword T 2 (d + 1)).minimalAbsentWords ∆
        (subword T 1 (d + 1)).minimalAbsentWords).card = σ' + d + 1 := by
  obtain ⟨Z, a, hlen, hcard, hsymm⟩ := exists_tight_reduction_of_two_le σ' d hσ' hσ'd hα
  let T : List α := (a :: Z) ++ Finset.univ.toList
  have hsub2 : subword T 2 (d + 1) = Z := by
    rw [subword_of_le T (by omega) (by omega), window_def]
    have hd_sub : d + 1 - 2 + 1 = Z.length := by omega
    have hdrop : T.drop (2 - 1) = Z ++ Finset.univ.toList := by simp [T]
    rw [hd_sub, hdrop, List.take_left' rfl]
  have hsub1 : subword T 1 (d + 1) = a :: Z := by
    rw [subword_of_le T (le_refl 1) (by omega), window_def, List.drop_zero]
    have hd_sub : d + 1 - 1 + 1 = (a :: Z).length := by simp [hlen]
    rw [hd_sub, List.take_left' rfl]
  have hT_finset : T.toFinset = Finset.univ := by
    ext x
    simp [T]
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · simp only [T, List.length_cons, List.length_append, hlen]
    omega
  · rw [hT_finset, Finset.card_univ]
  · rw [windowAlphaCard_def, hsub2, hcard]
  · rw [hsub2, hsub1, hsymm]

/-- Full-alphabet slice witness for left-deletion tightness of length `1` (`σ' = 1`, `d = 1`)
whenever `2 ≤ Fintype.card α`. -/
theorem tight_reduction_subword_length_one (hα : 2 ≤ Fintype.card α) :
    ∃ T : List α, 2 ≤ T.length ∧ T.toFinset.card = Fintype.card α ∧
      windowAlphaCard T 2 2 = 1 ∧
      ((subword T 2 2).minimalAbsentWords ∆ (subword T 1 2).minimalAbsentWords).card = 3 := by
  obtain ⟨Z, a, hlen, hcard, hsymm⟩ := exists_tight_extension_length_one hα
  let T : List α := (a :: Z.reverse) ++ Finset.univ.toList
  have hsub2 : subword T 2 2 = Z.reverse := by
    rw [subword_of_le T (by omega) (le_refl 2), window_def]
    have hd_sub : 2 - 2 + 1 = Z.reverse.length := by simp [hlen]
    have hdrop : T.drop (2 - 1) = Z.reverse ++ Finset.univ.toList := by simp [T]
    rw [hd_sub, hdrop, List.take_left' rfl]
  have hsub1 : subword T 1 2 = a :: Z.reverse := by
    rw [subword_of_le T (le_refl 1) (by omega), window_def, List.drop_zero]
    have hd_sub : 2 - 1 + 1 = (a :: Z.reverse).length := by simp [hlen]
    rw [hd_sub, List.take_left' rfl]
  have hT_finset : T.toFinset = Finset.univ := by
    ext x
    simp [T]
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · simp only [T, List.length_cons, List.length_append, List.length_reverse, hlen]
    omega
  · rw [hT_finset, Finset.card_univ]
  · rw [windowAlphaCard_def, hsub2]
    simpa [List.toFinset_reverse] using hcard
  · rw [hsub2, hsub1, ← List.card_symmDiff_minimalAbsentWords_reverse, List.reverse_reverse,
      List.reverse_cons, List.reverse_reverse, hsymm]

/-- Slice version of the asymptotic `Ω(d)` lower bound for unit window slides over alphabets of
size at least `2`. -/
theorem exists_isBigO_slide_subword_lower_bound (hα : 2 ≤ Fintype.card α) :
    ∃ (T' : ℕ → List α) (j : ℕ → ℕ),
      (∀ d : ℕ, 1 ≤ d → d + 1 ≤ (T' d).length ∧ 1 ≤ j d ∧ j d + d ≤ (T' d).length) ∧
      (fun d : ℕ ↦ (d : ℝ)) =O[Filter.atTop]
        (fun d : ℕ ↦
          (((subword (T' d) (j d) (j d + d - 1)).minimalAbsentWords ∆
            (subword (T' d) (j d + 1) (j d + d)).minimalAbsentWords).card : ℝ)) := by
  classical
  have hpick : ∀ d : ℕ, ∃ p : List α × ℕ,
      (1 ≤ d → d + 1 ≤ p.1.length ∧ 1 ≤ p.2 ∧ p.2 + d ≤ p.1.length ∧
        d ≤ ((subword p.1 p.2 (p.2 + d - 1)).minimalAbsentWords ∆
          (subword p.1 (p.2 + 1) (p.2 + d)).minimalAbsentWords).card) := by
    intro d
    by_cases hd : 1 ≤ d
    · obtain ⟨T', hlen, j, hj1, hj2, hcard⟩ := exists_slide_subword_lower_bound hα d hd
      exact ⟨(T', j), fun _ ↦ ⟨hlen, hj1, hj2, hcard⟩⟩
    · exact ⟨([], 0), fun h ↦ (hd h).elim⟩
  let T' : ℕ → List α := fun d ↦ (Classical.choose (hpick d)).1
  let j : ℕ → ℕ := fun d ↦ (Classical.choose (hpick d)).2
  refine ⟨T', j, fun d hd ↦
    ⟨(Classical.choose_spec (hpick d) hd).1, (Classical.choose_spec (hpick d) hd).2.1,
      (Classical.choose_spec (hpick d) hd).2.2.1⟩, ?_⟩
  refine Asymptotics.IsBigO.of_bound 1 ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun d hd ↦ ?_⟩
  have hleR : (d : ℝ) ≤ (((subword (T' d) (j d) (j d + d - 1)).minimalAbsentWords ∆
      (subword (T' d) (j d + 1) (j d + d)).minimalAbsentWords).card : ℝ) := by
    exact_mod_cast (Classical.choose_spec (hpick d) hd).2.2.2
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hleR

/-- Slice version of the combined `Θ(d)` asymptotic characterization for the worst-case
unit-slide change over any alphabet of size at least `2`. -/
theorem exists_isTheta_slide_subword (hα : 2 ≤ Fintype.card α) :
    ∃ (T' : ℕ → List α) (j : ℕ → ℕ),
      (∀ d : ℕ, 1 ≤ d → d + 1 ≤ (T' d).length ∧ 1 ≤ j d ∧ j d + d ≤ (T' d).length) ∧
      (fun d : ℕ ↦
        (((subword (T' d) (j d) (j d + d - 1)).minimalAbsentWords ∆
          (subword (T' d) (j d + 1) (j d + d)).minimalAbsentWords).card : ℝ)) =Θ[Filter.atTop]
        (fun d : ℕ ↦ (d : ℝ)) := by
  obtain ⟨T', j, hvalid, hlb⟩ := exists_isBigO_slide_subword_lower_bound hα
  have hub := isBigO_card_symmDiff_slide_subword T' j
    (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ⟨hd, (hvalid d hd).2⟩⟩)
  exact ⟨T', j, hvalid, hub.antisymm hlb⟩

/-- Asymptotic `O(d)` upper bound for any valid family of sliding windows over a growing alphabet
`Fin (σ d)`. -/
theorem isBigO_card_symmDiff_slide_fin_window (σ : ℕ → ℕ)
    (T : ∀ d : ℕ, List (Fin (σ d))) (i : ℕ → ℕ)
    (h : ∀ᶠ d in Filter.atTop, 1 ≤ d ∧ i d + d < (T d).length) :
    (fun d : ℕ ↦
      (((window (T d) (i d) d).minimalAbsentWords ∆
        (window (T d) (i d + 1) d).minimalAbsentWords).card : ℝ)) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 6 ?_
  filter_upwards [h] with d hd
  have hleR : (((window (T d) (i d) d).minimalAbsentWords ∆
      (window (T d) (i d + 1) d).minimalAbsentWords).card : ℝ) ≤ 6 * (d : ℝ) := by
    exact_mod_cast card_symmDiff_slide_window_le_six_mul (T d) hd.1 hd.2
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hleR

/-- Combined `Θ(d)` asymptotic characterization for the worst-case unit-slide change over a
growing alphabet `Fin (σ d)` with `σ d ≥ 2` eventually. -/
theorem exists_isTheta_slide_fin_window (σ : ℕ → ℕ)
    (hσ : ∀ᶠ d in Filter.atTop, 2 ≤ σ d) :
    ∃ (T' : ∀ d : ℕ, List (Fin (σ d))) (j : ℕ → ℕ),
      (∀ d : ℕ, 1 ≤ d → 2 ≤ σ d → d + 1 ≤ (T' d).length ∧ j d + d < (T' d).length) ∧
      (fun d : ℕ ↦
        (((window (T' d) (j d) d).minimalAbsentWords ∆
          (window (T' d) (j d + 1) d).minimalAbsentWords).card : ℝ)) =Θ[Filter.atTop]
        (fun d : ℕ ↦ (d : ℝ)) := by
  classical
  have hpick : ∀ d : ℕ, ∃ p : List (Fin (σ d)) × ℕ,
      (1 ≤ d ∧ 2 ≤ σ d → d + 1 ≤ p.1.length ∧ p.2 + d < p.1.length ∧
        d ≤ ((window p.1 p.2 d).minimalAbsentWords ∆
          (window p.1 (p.2 + 1) d).minimalAbsentWords).card) := by
    intro d
    by_cases hdσ : 1 ≤ d ∧ 2 ≤ σ d
    · obtain ⟨T', hlen, j, hj, hcard⟩ :=
        exists_slide_window_lower_bound (α := Fin (σ d)) (by simp [hdσ.2]) d hdσ.1
      exact ⟨(T', j), fun _ ↦ ⟨hlen, hj, hcard⟩⟩
    · exact ⟨([], 0), fun h ↦ (hdσ h).elim⟩
  let T' : ∀ d : ℕ, List (Fin (σ d)) := fun d ↦ (Classical.choose (hpick d)).1
  let j : ℕ → ℕ := fun d ↦ (Classical.choose (hpick d)).2
  have hvalid : ∀ d : ℕ, 1 ≤ d → 2 ≤ σ d → d + 1 ≤ (T' d).length ∧ j d + d < (T' d).length :=
    fun d hd hσd ↦
      ⟨(Classical.choose_spec (hpick d) ⟨hd, hσd⟩).1,
        (Classical.choose_spec (hpick d) ⟨hd, hσd⟩).2.1⟩
  have hub := isBigO_card_symmDiff_slide_fin_window σ T' j
    (by
      filter_upwards [Filter.eventually_ge_atTop 1, hσ] with d hd1 hdσ
      exact ⟨hd1, (hvalid d hd1 hdσ).2⟩)
  have hlb : (fun d : ℕ ↦ (d : ℝ)) =O[Filter.atTop]
      (fun d : ℕ ↦
        (((window (T' d) (j d) d).minimalAbsentWords ∆
          (window (T' d) (j d + 1) d).minimalAbsentWords).card : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hσ] with d hd1 hdσ
    have hleR : (d : ℝ) ≤ (((window (T' d) (j d) d).minimalAbsentWords ∆
        (window (T' d) (j d + 1) d).minimalAbsentWords).card : ℝ) := by
      exact_mod_cast (Classical.choose_spec (hpick d) ⟨hd1, hdσ⟩).2.2
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hleR
  exact ⟨T', j, hvalid, hub.antisymm hlb⟩

end ReductionAndSlideBounds

end Papers.arxiv_2105_08496
