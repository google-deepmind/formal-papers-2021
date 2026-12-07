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

public import Papers.arxiv_2105_08496.LrsSlideBounds

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight Alphabet-Size and Minimum-Parameter Total Slide Bounds for MAWs

This module completes Section 3.3 (and Section 1.2) of Akagi et al., *Combinatorics of minimal
absent words for a sliding window* (`arXiv:2105.08496`), under standard Lean axioms:

1. **Tightness of `O(σ n)` (Lemma 8)**: binary alternating-word lower bound
   `2 * (n - d) ≤ 𝒮(T', d)`, phase-aligned block-word lower bound `σ * (n - d) ≤ 4 * 𝒮(T', d)` for
   `3 ≤ σ ≤ d < n`, unified non-unary bound `exists_totalSlideChanges_ge_of_card_le`, and `Θ(σ n)`
   characterizations when `n - d ∈ Ω(n)` (both fixed `α` and variable `Fin (σ k)`).
2. **Main total slide bound (Theorem 3, Equation (5))**: universal
   upper bound `𝒮(T, d) ≤ 8 * min d σ * n`, `O(min{d, σ} n)` asymptotic upper bounds, matching
   lower bound `min d σ * (n - d) ≤ 4 * 𝒮(T', d)`, and `Θ(min{d, σ} n)` tightness when
   `n - d ∈ Ω(n)` (both fixed `α` and variable `Fin (σ k)`).

## Main declarations

* `Papers.arxiv_2105_08496.totalSlideChanges_eq_zero_of_card_le_one`: over alphabets of size at
  most `1`, `totalSlideChanges T d = 0`.
* `Papers.arxiv_2105_08496.exists_totalSlideChanges_ge_two_mul_sub`,
  `exists_totalSlideChanges_ge_of_three_le_card`, `exists_totalSlideChanges_ge_of_card_le`,
  `exists_isTheta_totalSlideChanges_card_mul_length`, and
  `exists_isTheta_totalSlideChanges_sigma_mul_length`: tightness of `O(σ n)`.
* `Papers.arxiv_2105_08496.totalSlideChanges_le_eight_mul_min_mul_length`,
  `isBigO_totalSlideChanges_min_mul_length`, `isBigO_totalSlideChanges_min_sigma_mul_length`,
  `exists_totalSlideChanges_ge_min`, `exists_isTheta_totalSlideChanges_min_mul_length`, and
  `exists_isTheta_totalSlideChanges_min_sigma_mul_length`: main `O(min{d, σ} n)` / `Θ(min{d, σ} n)`
  total slide bounds.
* `Papers.arxiv_2105_08496.totalSlideChanges_le_eight_mul_toFinset_card_mul_length`,
  `totalSlideChanges_le_eight_mul_min_toFinset_card_mul_length`, and
  `totalSlideChanges_eq_zero_of_toFinset_card_le_one`: effective-alphabet (`T.toFinset.card`)
  total slide upper bounds and unary-string vanishing.
* `Papers.arxiv_2105_08496.exists_isTheta_totalSlideChanges_min_sigma_witness`: concrete
  joint-hypothesis non-vacuity witness for `exists_isTheta_totalSlideChanges_min_sigma_mul_length`.

## Source correspondence

Corresponds to `maw.tex` (§3.3, Lemma 8 lines 327–410 and Theorem 3 lines 443–452) and
`introduction.tex` (§1.2, Equation (5)). Non-unary
alphabets (`2 ≤ σ`) are stated explicitly in the lower-bound theorems since
`totalSlideChanges T d = 0` when `σ ≤ 1`.
-/

public section

namespace Papers.arxiv_2105_08496

open scoped symmDiff

section BinaryAlternatingLowerBound

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private def altWord (x y : α) (m : ℕ) : List α :=
  List.ofFn fun j : Fin m ↦ if j.1 % 2 = 0 then x else y

omit [Fintype α] [DecidableEq α] in
private theorem altWord_ne {x y : α} (hxy : x ≠ y) {d : ℕ} (hd : 1 ≤ d) :
    altWord x y d ≠ altWord y x d := fun heq ↦ by
  have h0 := congrArg (fun L : List α ↦ L[0]?) heq
  rw [List.getElem?_eq_getElem (by simp [altWord]; omega),
    List.getElem?_eq_getElem (by simp [altWord]; omega)] at h0
  simp only [altWord, List.getElem_ofFn, Nat.zero_mod, ↓reduceIte, Option.some.injEq] at h0
  exact hxy h0

omit [Fintype α] [DecidableEq α] in
private theorem altWord_drop_one (x y : α) (d : ℕ) :
    (altWord x y d).drop 1 = (altWord y x d).dropLast := by
  apply List.ext_getElem (by simp [altWord])
  intro idx _ _
  simp only [altWord, List.getElem_drop, List.getElem_dropLast, List.getElem_ofFn]
  by_cases hmod : idx % 2 = 0 <;>
    [simp [hmod, show (1 + idx) % 2 ≠ 0 by omega]; simp [hmod, show (1 + idx) % 2 = 0 by omega]]

omit [Fintype α] [DecidableEq α] in
private theorem altWord_isMinimalAbsentWord {x y : α} (hxy : x ≠ y) {d : ℕ} (hd : 1 ≤ d) :
    (altWord x y d).IsMinimalAbsentWord (altWord y x d) := by
  rw [List.isMinimalAbsentWord_iff_drop_dropLast]
  refine ⟨fun ⟨l, r, hlr⟩ ↦ ?_, ?_, ?_⟩
  · have hlen := congrArg List.length hlr
    simp only [altWord, List.length_append, List.length_ofFn] at hlen
    obtain ⟨rfl, rfl⟩ : l = [] ∧ r = [] :=
      ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    exact altWord_ne hxy hd (by simpa using hlr)
  · rw [altWord_drop_one]; exact (List.dropLast_prefix _).isInfix
  · rw [← altWord_drop_one]; exact (List.drop_suffix _ _).isInfix

private theorem card_symmDiff_altWord_ge_two {a b : α} (hab : a ≠ b) {d : ℕ} (hd : 1 ≤ d) :
    2 ≤ ((altWord a b d).minimalAbsentWords ∆ (altWord b a d).minimalAbsentWords).card := by
  let A := altWord a b d
  let B := altWord b a d
  have hA : A ∈ A.minimalAbsentWords ∆ B.minimalAbsentWords :=
    Finset.mem_symmDiff.mpr (Or.inr ⟨List.mem_minimalAbsentWords.mpr
      (altWord_isMinimalAbsentWord hab hd),
      fun h ↦ (List.mem_minimalAbsentWords.mp h).not_infix ⟨[], [], by simp⟩⟩)
  have hB : B ∈ A.minimalAbsentWords ∆ B.minimalAbsentWords :=
    Finset.mem_symmDiff.mpr (Or.inl ⟨List.mem_minimalAbsentWords.mpr
      (altWord_isMinimalAbsentWord hab.symm hd),
      fun h ↦ (List.mem_minimalAbsentWords.mp h).not_infix ⟨[], [], by simp⟩⟩)
  have hsub : ({A, B} : Finset (List α)) ⊆ A.minimalAbsentWords ∆ B.minimalAbsentWords := by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hA
    · exact (Finset.mem_singleton.mp hw) ▸ hB
  have hc : ({A, B} : Finset (List α)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [A, B, altWord_ne hab hd]), Finset.card_singleton]
  exact hc ▸ Finset.card_le_card hsub

/-- Binary alternating-word lower bound (`σ = 2` case of Lemma 8): over any
alphabet with `2 ≤ Fintype.card α`, for all `1 ≤ d < n` there exists `T' : List α` of length `n`
such that `2 * (n - d) ≤ totalSlideChanges T' d`. -/
theorem exists_totalSlideChanges_ge_two_mul_sub (hα : 2 ≤ Fintype.card α)
    {d n : ℕ} (hd : 1 ≤ d) (hdn : d < n) :
    ∃ T' : List α, T'.length = n ∧ 2 * (n - d) ≤ totalSlideChanges T' d := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
  let T' : List α := altWord a b n
  have hT'_len : T'.length = n := by simp [T', altWord]
  have hwin : ∀ j : ℕ, j + d ≤ n →
      window T' j d = if j % 2 = 0 then altWord a b d else altWord b a d := fun j hjd ↦ by
    apply List.ext_getElem (by
      split_ifs <;> simp [length_window_of_le (by omega : j + d ≤ T'.length), altWord])
    intro idx _ _
    split_ifs with hj <;>
      simp only [window_def, List.getElem_take, List.getElem_drop, T', altWord, List.getElem_ofFn]
    · by_cases hi : idx % 2 = 0 <;>
        [simp [hi, show (j + idx) % 2 = 0 by omega]; simp [hi, show (j + idx) % 2 ≠ 0 by omega]]
    · by_cases hi : idx % 2 = 0 <;>
        [simp [hi, show (j + idx) % 2 ≠ 0 by omega]; simp [hi, show (j + idx) % 2 = 0 by omega]]
  have hslide : ∀ i ∈ Finset.range (n - d),
      2 ≤ ((window T' i d).minimalAbsentWords ∆
        (window T' (i + 1) d).minimalAbsentWords).card := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    rw [hwin i (by omega), hwin (i + 1) (by omega)]
    by_cases hmod : i % 2 = 0
    · simp only [hmod, show (i + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      exact card_symmDiff_altWord_ge_two hab hd
    · simp only [hmod, show (i + 1) % 2 = 0 by omega, ↓reduceIte]
      rw [symmDiff_comm]; exact card_symmDiff_altWord_ge_two hab hd
  refine ⟨T', hT'_len, ?_⟩
  rw [totalSlideChanges_def, hT'_len, mul_comm]
  simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using Finset.sum_le_sum hslide

end BinaryAlternatingLowerBound

section BlockWordLowerBound

private theorem getElem_of_eq_append_cons {β : Type*} {l r W : List β} {x : β} {idx : ℕ}
    (h : l ++ (x :: r) = W) (hidx : idx = l.length) (hlt : idx < W.length) :
    W[idx]'hlt = x := by
  subst hidx; subst h; simp [List.getElem_append_right (le_refl _)]

private theorem getElem_congr_idx {β : Type*} (L : List β) {i j : ℕ} (h : i = j)
    (hi : i < L.length) (hj : j < L.length) : L[i]'hi = L[j]'hj := by
  subst h; rfl

private theorem infix_of_slice_getElem {β : Type*} {L u : List β} (off : ℕ)
    (hlen : off + u.length ≤ L.length)
    (hget : ∀ t (ht : t < u.length), L[off + t]'(by omega) = u[t]) : u <:+: L := by
  suffices (L.drop off).take u.length = u from
    this ▸ (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  exact List.ext_getElem (by simp; omega) fun t _ ht ↦ by simp [hget t (by simpa using ht)]

private def canonicalBlockExt (q k r d : ℕ) : List (Fin (q + 2)) :=
  List.ofFn fun p : Fin (d + 1) ↦
    if r ≤ p.1 ∧ (p.1 - r) % k = 0 then ⟨min ((p.1 - r) / k) q, by omega⟩ else ⟨q + 1, by omega⟩

private theorem getElem_canonicalBlockExt_eq_iff {q k r d : ℕ} (hk : 2 ≤ k)
    (hd : d = q * k + r) {p : ℕ} (hp : p < d + 1) {s : ℕ} (hs : s ≤ q) :
    (canonicalBlockExt q k r d)[p]'(by simp [canonicalBlockExt]; omega) = ⟨s, by omega⟩ ↔
      p = r + s * k := by
  simp only [canonicalBlockExt, List.getElem_ofFn]
  by_cases hc : r ≤ p ∧ (p - r) % k = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim, Fin.mk.injEq,
      Nat.min_eq_left (Nat.div_le_of_le_mul (by rw [mul_comm]; omega))]
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have hmul := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hc.2)
      have hrp := hc.1; rw [hv] at hmul; omega
    · rintro rfl
      rw [show r + s * k - r = k * s by rw [Nat.add_sub_cancel_left, mul_comm],
        Nat.mul_div_right s (by omega)]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hc h).elim, Fin.mk.injEq]
    refine ⟨by omega, fun h ↦ ?_⟩
    subst h
    exact (hc ⟨by omega, by rw [Nat.add_sub_cancel_left, mul_comm, Nat.mul_mod_right]⟩).elim

private theorem getElem_canonicalBlockExt_pad {q k r d : ℕ} {p : ℕ} (hp : p < d + 1)
    (hnot : ¬ (r ≤ p ∧ (p - r) % k = 0)) :
    (canonicalBlockExt q k r d)[p]'(by simp [canonicalBlockExt]; omega) = ⟨q + 1, by omega⟩ := by
  simp only [canonicalBlockExt, List.getElem_ofFn]
  exact ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim

private theorem card_symmDiff_canonicalBlockExt_ge {q k r d : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k)
    (hr : r < k) (hd : d = q * k + r) (hkd : k < d) :
    let X₀ := canonicalBlockExt q k r d
    q * k ≤ ((X₀.take d).minimalAbsentWords ∆ (X₀.drop 1).minimalAbsentWords).card := by
  let X₀ := canonicalBlockExt q k r d
  have hX₀_len : X₀.length = d + 1 := by simp [X₀, canonicalBlockExt]
  let W := X₀.take d
  let W' := X₀.drop 1
  have hW_len : W.length = d := by simp [W, hX₀_len]
  have hW'_len : W'.length = d := by simp [W', hX₀_len]
  let a_pad : Fin (q + 2) := ⟨q + 1, by omega⟩
  let β : Fin (q + 2) := ⟨q, by omega⟩
  have hβ_X₀ : ∀ p : ℕ, (hp : p < d + 1) → (X₀[p]'(by omega) = β ↔ p = d) := fun p hp ↦ by
    change (canonicalBlockExt q k r d)[p]'(by simp [canonicalBlockExt]; omega) = ⟨q, by omega⟩ ↔ _
    rw [getElem_canonicalBlockExt_eq_iff hk hd hp (le_refl q)]; omega
  have hβ_not_W : β ∉ W := fun hmem ↦ by
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    have := (hβ_X₀ idx (by omega)).mp (by simpa [W] using heq); omega
  have hβ_W'_iff : ∀ idx : ℕ, (hidx : idx < d) → (W'[idx]'(by omega) = β ↔ idx = d - 1) := by
    intro idx hidx
    rw [show W'[idx]'(by omega) = X₀[idx + 1]'(by omega) by simp [W'],
      hβ_X₀ (idx + 1) (by omega)]; omega
  have hβ_mem_W' : β ∈ W' :=
    ((hβ_W'_iff (d - 1) (by omega)).mpr rfl) ▸ List.getElem_mem (by omega : d - 1 < W'.length)
  have hβ_single : [β] ∈ W.minimalAbsentWords ∆ W'.minimalAbsentWords := by
    rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords,
      List.isMinimalAbsentWord_singleton_iff, List.isMinimalAbsentWord_singleton_iff]
    exact Or.inl ⟨hβ_not_W, fun h ↦ h hβ_mem_W'⟩
  let wFam : ℕ × ℕ → List (Fin (q + 2)) := fun p ↦
    ⟨min p.1 q, by omega⟩ :: (List.replicate p.2 a_pad ++ [β])
  have hwFam_inj : ∀ p₁ p₂ : ℕ × ℕ, p₁.1 < q → p₂.1 < q → wFam p₁ = wFam p₂ → p₁ = p₂ := by
    intro p₁ p₂ h1 h2 heq
    have hf := congrArg Fin.val (List.cons.inj heq).1
    have hl := congrArg List.length heq
    simp only [wFam, Nat.min_eq_left h1.le, Nat.min_eq_left h2.le, List.length_cons,
      List.length_append, List.length_replicate, List.length_nil] at hf hl
    exact Prod.ext hf (by omega)
  have hwFam_mem : ∀ s ℓ : ℕ, s < q → ℓ < k → (s, ℓ) ≠ (q - 1, k - 1) → 1 ≤ r + s * k →
      1 ≤ d - ℓ → wFam (s, ℓ) ∈ W.minimalAbsentWords ∆ W'.minimalAbsentWords := by
    intro s ℓ hs hℓ hne hpos_s hpos_d
    let cs : Fin (q + 2) := ⟨s, by omega⟩
    rw [show wFam (s, ℓ) = cs :: (List.replicate ℓ a_pad ++ [β]) by
      simp [wFam, cs, Nat.min_eq_left hs.le], Finset.mem_symmDiff, List.mem_minimalAbsentWords,
      List.mem_minimalAbsentWords]
    refine Or.inr ⟨List.isMinimalAbsentWord_cons_append_iff.mpr ⟨?_, ?_, ?_⟩, fun hmaw ↦
      hβ_not_W (hmaw.mem_of_mem_of_two_le (by simp) (by simp))⟩
    · rintro ⟨l, r', hlr⟩
      have hlen : l.length + ℓ + 2 + r'.length = d := by
        have := congrArg List.length hlr; simp [hW'_len] at this; omega
      have hβ_at : W'[l.length + ℓ + 1]'(by omega) = β :=
        getElem_of_eq_append_cons (l := l ++ (cs :: List.replicate ℓ a_pad)) (r := r')
          (by simpa [List.append_assoc] using hlr) (by simp; omega) (by omega)
      have hlast_pos : l.length + ℓ + 1 = d - 1 := (hβ_W'_iff _ (by omega)).mp hβ_at
      have hW'_cs : W'[l.length]'(by omega) = cs :=
        getElem_of_eq_append_cons (by simpa [List.append_assoc] using hlr) rfl (by omega)
      have hp_eq := (getElem_canonicalBlockExt_eq_iff hk hd (p := l.length + 1)
        (by omega) hs.le).mp (by simpa [W'] using hW'_cs)
      have hlin : s * k + (ℓ + 1) = q * k := by omega
      have hs_eq : s + 1 = q := by
        by_contra hs_ne
        have : s * k + 2 * k ≤ q * k := by
          simpa [Nat.add_mul] using Nat.mul_le_mul_right k (by omega : s + 2 ≤ q)
        omega
      rw [← hs_eq, Nat.succ_mul] at hlin
      exact hne (Prod.ext (by omega) (by omega))
    · refine infix_of_slice_getElem (d - 1 - ℓ) (by simp [hW'_len]; omega) fun t ht ↦ ?_
      simp only [W', List.getElem_drop]
      by_cases ht_eq : t = ℓ
      · subst ht_eq
        simp [show 1 + (d - 1 - t + t) = d by omega, (hβ_X₀ d (by omega)).mpr rfl]
      · have ht_lt : t < ℓ := by simp at ht; omega
        rw [List.getElem_append_left (by simp [ht_lt]), List.getElem_replicate]
        refine getElem_canonicalBlockExt_pad (by omega) fun ⟨_, hmod⟩ ↦ ?_
        have hqk_split : k * (q - 1) + k = q * k := by
          rw [mul_comm k, ← Nat.add_one_mul, Nat.sub_add_cancel hq]
        rw [show 1 + (d - 1 - ℓ + t) - r = k * (q - 1) + (k - ℓ + t) by omega,
          Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · have hsk_le : r + s * k + ℓ < d := by
        have : s * k + k ≤ q * k := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right k (by omega : s + 1 ≤ q)
        omega
      refine infix_of_slice_getElem (r + s * k - 1) (by simp [hW'_len]; omega) fun t ht ↦ ?_
      simp only [W', List.getElem_drop]
      rcases t with _ | t'
      · simp only [show 1 + (r + s * k - 1 + 0) = r + s * k by omega, List.getElem_cons_zero]
        exact (getElem_canonicalBlockExt_eq_iff hk hd (by omega) hs.le).mpr rfl
      · have ht'_lt : t' < ℓ := by simp at ht; omega
        simp only [show 1 + (r + s * k - 1 + (t' + 1)) = r + s * k + (t' + 1) by omega,
          List.getElem_cons_succ, List.getElem_replicate]
        refine getElem_canonicalBlockExt_pad (by omega) fun ⟨_, hmod⟩ ↦ ?_
        have hsub : r + s * k + (t' + 1) - r = k * s + (t' + 1) := by
          rw [show r + s * k + (t' + 1) = r + (k * s + (t' + 1)) by ring, Nat.add_sub_cancel_left]
        rw [hsub, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  by_cases hr0 : 0 < r
  · have hββ : [β, β] ∈ W.minimalAbsentWords ∆ W'.minimalAbsentWords := by
      rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
      refine Or.inr ⟨List.isMinimalAbsentWord_iff_drop_dropLast.mpr ⟨fun ⟨l, r', hlr⟩ ↦ ?_,
        (List.singleton_infix_iff β W').mpr hβ_mem_W',
        (List.singleton_infix_iff β W').mpr hβ_mem_W'⟩,
        fun hmaw ↦ hβ_not_W (hmaw.mem_of_mem_of_two_le (by simp) (by simp))⟩
      have hlen : l.length + 2 + r'.length = d := by
        have := congrArg List.length hlr; simp [hW'_len] at this; omega
      have h0 := getElem_of_eq_append_cons (by simpa [List.append_assoc] using hlr) rfl (by omega)
      have := (hβ_W'_iff l.length (by omega)).mp h0; omega
    let S_fam := ((Finset.range q ×ˢ Finset.range k).erase (q - 1, k - 1)).image wFam
    let S_all := insert [β] (insert [β, β] S_fam)
    have hsub : S_all ⊆ W.minimalAbsentWords ∆ W'.minimalAbsentWords := fun w hw ↦ by
      simp only [S_all, S_fam, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | rfl | ⟨⟨s, ℓ⟩, hp, rfl⟩
      · exact hβ_single
      · exact hββ
      · obtain ⟨hne, hsℓ⟩ := Finset.mem_erase.mp hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hsℓ
        have hdℓ : 1 ≤ d - ℓ := by
          by_cases hq1 : q = 1
          · subst hq1; simp only [one_mul] at hd
            have : ℓ ≠ k - 1 := fun h ↦ hne (Prod.ext (by omega) h); omega
          · have : 2 * k ≤ q * k := Nat.mul_le_mul_right k (by omega); omega
        exact hwFam_mem s ℓ hsℓ.1 hsℓ.2 hne (by omega) hdℓ
    have hββ_not : [β, β] ∉ S_fam := fun h ↦ by
      obtain ⟨⟨s, _⟩, hp, heq⟩ := Finset.mem_image.mp h
      have hs := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_erase.mp hp).2).1
      have h0 := congrArg Fin.val (List.cons.inj heq).1
      simp only [β, Nat.min_eq_left hs.le] at h0; omega
    have hβ_not_ins : [β] ∉ insert [β, β] S_fam := fun h ↦ by
      rcases Finset.mem_insert.mp h with h1 | h1
      · simp at h1
      · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1
        have := congrArg List.length h1; simp [wFam] at this
    have hc_fam : S_fam.card = q * k - 1 := by
      rw [Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h ↦ hwFam_inj p₁ p₂
        (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_erase.mp hp₁).2).1)
        (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_erase.mp hp₂).2).1) h,
        Finset.card_erase_of_mem (Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩),
        Finset.card_product, Finset.card_range, Finset.card_range]
    refine (?_ : q * k ≤ S_all.card).trans (Finset.card_le_card hsub)
    simp only [S_all]
    rw [Finset.card_insert_of_notMem hβ_not_ins, Finset.card_insert_of_notMem hββ_not, hc_fam]
    have : 1 ≤ q * k := Nat.mul_pos hq (by omega); omega
  · have hr_zero : r = 0 := by omega
    have hq2 : 2 ≤ q := by
      by_contra hlt2; have hq1 : q = 1 := by omega
      subst hq1; simp [hr_zero] at hd; omega
    let b₀ : Fin (q + 2) := ⟨0, by omega⟩
    let b₁ : Fin (q + 2) := ⟨1, by omega⟩
    have hb₀_X₀ : ∀ p : ℕ, (hp : p < d + 1) → (X₀[p]'(by omega) = b₀ ↔ p = 0) := fun p hp ↦ by
      change (canonicalBlockExt q k r d)[p]'(by simp [canonicalBlockExt]; omega) =
        ⟨0, by omega⟩ ↔ _
      rw [getElem_canonicalBlockExt_eq_iff hk hd hp (Nat.zero_le q)]; omega
    have hb₀_mem_W : b₀ ∈ W :=
      (show W[0]'(by omega) = b₀ by simpa [W] using (hb₀_X₀ 0 (by omega)).mpr rfl) ▸
        List.getElem_mem (by omega : 0 < W.length)
    have hb₀_not_W' : b₀ ∉ W' := fun hmem ↦ by
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      have := (hb₀_X₀ (idx + 1) (by omega)).mp (by simpa [W'] using heq); omega
    have hb₀_single : [b₀] ∈ W.minimalAbsentWords ∆ W'.minimalAbsentWords := by
      rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords,
        List.isMinimalAbsentWord_singleton_iff, List.isMinimalAbsentWord_singleton_iff]
      exact Or.inr ⟨hb₀_not_W', fun h ↦ h hb₀_mem_W⟩
    let uFam : ℕ → List (Fin (q + 2)) := fun ℓ ↦ b₀ :: (List.replicate ℓ a_pad ++ [b₁])
    have huFam_mem : ∀ ℓ ∈ Finset.range (k - 1),
        uFam ℓ ∈ W.minimalAbsentWords ∆ W'.minimalAbsentWords := fun ℓ hℓ ↦ by
      rw [Finset.mem_range] at hℓ
      have h2k_le : 2 * k ≤ d := by
        rw [hd, hr_zero, Nat.add_zero]; exact Nat.mul_le_mul_right k hq2
      rw [Finset.mem_symmDiff, List.mem_minimalAbsentWords, List.mem_minimalAbsentWords]
      refine Or.inl ⟨List.isMinimalAbsentWord_cons_append_iff.mpr ⟨?_, ?_, ?_⟩, fun hmaw ↦
        hb₀_not_W' (hmaw.mem_of_mem_of_two_le (by simp [uFam]) (by simp [uFam]))⟩
      · rintro ⟨l, r', hlr⟩
        have hlen : l.length + ℓ + 2 + r'.length = d := by
          have := congrArg List.length hlr; simp [hW_len] at this; omega
        have hW0 : W[l.length]'(by omega) = b₀ :=
          getElem_of_eq_append_cons (by simpa [List.append_assoc] using hlr) rfl (by omega)
        have hll_nil : l = [] := List.eq_nil_of_length_eq_zero
          ((hb₀_X₀ l.length (by omega)).mp (by simpa [W] using hW0))
        subst hll_nil
        have hW_b₁ : W[ℓ + 1]'(by omega) = b₁ :=
          getElem_of_eq_append_cons (l := b₀ :: List.replicate ℓ a_pad) (r := r')
            (by simpa [List.append_assoc] using hlr) (by simp) (by omega)
        have hX_b₁ : (canonicalBlockExt q k r d)[ℓ + 1]'(by simp [canonicalBlockExt]; omega) =
            ⟨1, by omega⟩ := by simpa [W, X₀, b₁] using hW_b₁
        have hp1 := (getElem_canonicalBlockExt_eq_iff hk hd (by omega)
          (by omega : 1 ≤ q)).mp hX_b₁
        omega
      · refine infix_of_slice_getElem (k - ℓ) (by simp [hW_len]; omega) fun t ht ↦ ?_
        simp only [W, List.getElem_take]
        by_cases ht_eq : t = ℓ
        · subst ht_eq
          simp only [List.getElem_append_right (by simp : (List.replicate t a_pad).length ≤ t),
            List.length_replicate, Nat.sub_self, List.getElem_cons_zero,
            show k - t + t = r + 1 * k by omega]
          exact (getElem_canonicalBlockExt_eq_iff hk hd (by omega) (by omega : 1 ≤ q)).mpr rfl
        · have ht_lt : t < ℓ := by simp at ht; omega
          rw [List.getElem_append_left (by simp [ht_lt]), List.getElem_replicate]
          refine getElem_canonicalBlockExt_pad (by omega) fun ⟨_, hmod⟩ ↦ ?_
          rw [show k - ℓ + t - r = k - ℓ + t by omega, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · refine infix_of_slice_getElem 0 (by simp [hW_len]; omega) fun t ht ↦ ?_
        simp only [W, List.getElem_take, Nat.zero_add]
        rcases t with _ | t'
        · simp only [List.getElem_cons_zero]; exact (hb₀_X₀ 0 (by omega)).mpr rfl
        · have ht'_lt : t' < ℓ := by simp at ht; omega
          simp only [List.getElem_cons_succ, List.getElem_replicate]
          refine getElem_canonicalBlockExt_pad (by omega) fun ⟨_, hmod⟩ ↦ ?_
          rw [show t' + 1 - r = t' + 1 by omega, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    let S_w := ((Finset.Ico 1 q ×ˢ Finset.range k).erase (q - 1, k - 1)).image wFam
    let S_u := (Finset.range (k - 1)).image uFam
    let S_1 : Finset (List (Fin (q + 2))) := {[β], [b₀]}
    have hdisj_uw : Disjoint S_u S_w := Finset.disjoint_left.mpr fun w hwu hww ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hwu
      obtain ⟨⟨s, _⟩, hp, heq⟩ := Finset.mem_image.mp hww
      have hs := Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_erase.mp hp).2).1
      have h0 := congrArg Fin.val (List.cons.inj heq).1
      simp only [b₀, Nat.min_eq_left hs.2.le] at h0; omega
    have hdisj_1 : Disjoint S_1 (S_u ∪ S_w) := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      simp only [S_1, Finset.mem_insert, Finset.mem_singleton] at hw1
      simp only [S_u, S_w, Finset.mem_union, Finset.mem_image] at hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        { have := congrArg List.length h; simp [uFam, wFam] at this }
    have hsub : S_1 ∪ (S_u ∪ S_w) ⊆ W.minimalAbsentWords ∆ W'.minimalAbsentWords := fun w hw ↦ by
      simp only [S_1, S_u, S_w, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image] at hw
      rcases hw with (rfl | rfl) | (⟨ℓ, hℓ, rfl⟩ | ⟨⟨s, ℓ⟩, hp, rfl⟩)
      · exact hβ_single
      · exact hb₀_single
      · exact huFam_mem ℓ hℓ
      · obtain ⟨hne, hsℓ⟩ := Finset.mem_erase.mp hp
        rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hsℓ
        have hpos_s : 1 ≤ r + s * k := by
          have : 1 * k ≤ s * k := Nat.mul_le_mul_right k hsℓ.1.1; omega
        have hpos_d : 1 ≤ d - ℓ := by
          have : 2 * k ≤ q * k := Nat.mul_le_mul_right k hq2; omega
        exact hwFam_mem s ℓ hsℓ.1.2 hsℓ.2 hne hpos_s hpos_d
    have hc_1 : S_1.card = 2 := by
      have hne : ([β] : List (Fin (q + 2))) ≠ [b₀] := fun h ↦ by
        have hv := congrArg Fin.val (List.cons.inj h).1; simp only [β, b₀] at hv; omega
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    have hc_u : S_u.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun x y h ↦ by
        simpa [uFam] using congrArg List.length h), Finset.card_range]
    have hc_w : S_w.card = (q - 1) * k - 1 := by
      rw [Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h ↦ hwFam_inj p₁ p₂
        (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_erase.mp hp₁).2).1).2
        (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_erase.mp hp₂).2).1).2 h,
        Finset.card_erase_of_mem (Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_range.mpr (by omega)⟩),
        Finset.card_product, Nat.card_Ico, Finset.card_range]
    refine (?_ : q * k ≤ (S_1 ∪ (S_u ∪ S_w)).card).trans (Finset.card_le_card hsub)
    rw [Finset.card_union_of_disjoint hdisj_1, Finset.card_union_of_disjoint hdisj_uw,
      hc_1, hc_u, hc_w]
    have hqk_pos : 1 ≤ (q - 1) * k := Nat.mul_pos (by omega) (by omega)
    have hqk_eq : (q - 1) * k + k = q * k := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hq]
    omega

private theorem exists_totalSlideChanges_fin_ge_of_three_le {σ d n : ℕ}
    (hσ : 3 ≤ σ) (hσd : σ ≤ d) (hdn : d < n) :
    ∃ T₀ : List (Fin σ), T₀.length = n ∧ σ * (n - d) ≤ 4 * totalSlideChanges T₀ d := by
  let k' := d / (σ - 1)
  let k := k' + 1
  have hk'_pos : 1 ≤ k' := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hk2 : 2 ≤ k := by omega
  have hkd_lt : d < k * (σ - 1) := by
    have hdiv := Nat.div_add_mod d (σ - 1)
    change (σ - 1) * k' + d % (σ - 1) = d at hdiv
    have hmod := Nat.mod_lt d (by omega : 0 < σ - 1)
    have hmul : k * (σ - 1) = (σ - 1) * k' + (σ - 1) := by dsimp [k]; ring
    omega
  have hk_lt_d : k < d := by
    have := (Nat.mul_le_mul_right k' (by omega : 2 ≤ σ - 1)).trans (Nat.mul_div_le d (σ - 1))
    omega
  let q := d / k
  let r := d % k
  have hr_lt : r < k := Nat.mod_lt d (by omega)
  have hd_eq : d = q * k + r := by have h := Nat.div_add_mod d k; dsimp only [q, r]; linarith
  have hq_ge : (σ - 1) / 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr <|
    calc ((σ - 1) / 2) * k ≤ ((σ - 1) / 2) * (2 * k') := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * ((σ - 1) / 2)) * k' := by ring
      _ ≤ (σ - 1) * k' := Nat.mul_le_mul_right k' (Nat.mul_div_le (σ - 1) 2)
      _ ≤ d := Nat.mul_div_le d (σ - 1)
  have hq_pos : 1 ≤ q := by omega
  have hq_lt_σ : q < σ - 1 := Nat.div_lt_of_lt_mul (by linarith)
  let sh := (k - r) % k
  have hrsh_div : k ∣ r + sh := by
    dsimp only [sh]
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [Nat.mod_eq_of_lt (by omega : k - r < k)]; exact ⟨1, by omega⟩
  let T₀ : List (Fin σ) := List.ofFn fun t : Fin n ↦
    if (t.1 + sh) % k = 0 then ⟨((t.1 + sh) / k) % (σ - 1),
      (Nat.mod_lt _ (by omega)).trans (by omega)⟩
    else ⟨σ - 1, by omega⟩
  have hT₀_len : T₀.length = n := by simp [T₀]
  let X₀ := canonicalBlockExt q k r d
  have hgood_slide : ∀ m : ℕ, m * k < n - d →
      q * k ≤ ((window T₀ (m * k) d).minimalAbsentWords ∆
        (window T₀ (m * k + 1) d).minimalAbsentWords).card := fun m hm ↦ by
    obtain ⟨u, hu⟩ := hrsh_div
    let m₀ := m + u
    let emb : Fin (q + 2) → Fin σ := fun x ↦
      if x.1 ≤ q then ⟨(m₀ + x.1) % (σ - 1), (Nat.mod_lt _ (by omega)).trans (by omega)⟩
      else ⟨σ - 1, by omega⟩
    have hemb_inj : Function.Injective emb := fun x y hxy ↦ by
      by_cases hx : x.1 ≤ q <;> by_cases hy : y.1 ≤ q
      · simp only [emb, hx, hy, ↓reduceIte, Fin.mk.injEq] at hxy
        have hmod : m₀ + x.1 ≡ m₀ + y.1 [MOD σ - 1] := hxy
        exact Fin.ext ((Nat.ModEq.add_left_cancel' m₀ hmod).eq_of_lt_of_lt (by omega) (by omega))
      · simp only [emb, hx, hy, ↓reduceIte, Fin.mk.injEq] at hxy
        have := Nat.mod_lt (m₀ + x.1) (by omega : 0 < σ - 1); omega
      · simp only [emb, hx, hy, ↓reduceIte, Fin.mk.injEq] at hxy
        have := Nat.mod_lt (m₀ + y.1) (by omega : 0 < σ - 1); omega
      · exact Fin.ext (by omega)
    have hemb_pad : emb ⟨q + 1, by omega⟩ = ⟨σ - 1, by omega⟩ :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by change ¬ (q + 1 ≤ q); omega)
    have hmatch : ∀ p : ℕ, (hp : p < d + 1) →
        T₀[m * k + p]'(by simp [T₀]; omega) =
          emb (X₀[p]'(by simp [X₀, canonicalBlockExt]; omega)) := fun p hp ↦ by
      by_cases hrp : r ≤ p
      · have hkm : k * m + r + sh = k * m₀ := by dsimp [m₀]; rw [Nat.mul_add, ← hu]; ring
        have hsum : m * k + p + sh = k * m₀ + (p - r) := by rw [mul_comm m k]; omega
        have hmod_eq : (m * k + p + sh) % k = (p - r) % k := by
          rw [hsum, Nat.mul_add_mod_self_left]
        by_cases hpmod : (p - r) % k = 0
        · set s := (p - r) / k
          have hs : s ≤ q := Nat.div_le_of_le_mul (by rw [mul_comm]; omega)
          have hp_eq : p = r + s * k := by
            have hmul := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hpmod)
            change s * k = p - r at hmul; omega
          rw [(getElem_canonicalBlockExt_eq_iff hk2 hd_eq hp hs).mpr hp_eq,
            show emb ⟨s, by omega⟩ =
              ⟨(m₀ + s) % (σ - 1), (Nat.mod_lt _ (by omega)).trans (by omega)⟩ from
              ite_eq_left_iff.mpr fun h ↦ (h hs).elim]
          simp only [T₀, List.getElem_ofFn, hmod_eq, hpmod, ↓reduceIte]
          congr 1; rw [hsum, Nat.mul_add_div (by omega : 0 < k)]
        · rw [getElem_canonicalBlockExt_pad hp (fun h ↦ hpmod h.2), hemb_pad]
          simp only [T₀, List.getElem_ofFn, hmod_eq, hpmod, ↓reduceIte]
      · have hsum : m * k + p + sh = k * m + (p + k - r) := by
          rw [show sh = k - r from Nat.mod_eq_of_lt (by omega), mul_comm m k]; omega
        have hmod_ne : (m * k + p + sh) % k ≠ 0 := by
          rw [hsum, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
        rw [getElem_canonicalBlockExt_pad hp (fun h ↦ hrp h.1), hemb_pad]
        simp only [T₀, List.getElem_ofFn, hmod_ne, ↓reduceIte]
    have hW : window T₀ (m * k) d = (X₀.take d).map emb := by
      have hle : m * k + d ≤ T₀.length := by omega
      apply List.ext_getElem (by simp [length_window_of_le hle, X₀, canonicalBlockExt])
      intro idx h1 _
      have hlt : idx < d + 1 := by simp [length_window_of_le hle] at h1; omega
      simp only [window_def, List.getElem_take, List.getElem_drop, List.getElem_map]
      exact hmatch idx hlt
    have hW' : window T₀ (m * k + 1) d = (X₀.drop 1).map emb := by
      have hle' : (m * k + 1) + d ≤ T₀.length := by omega
      apply List.ext_getElem (by simp [length_window_of_le hle', X₀, canonicalBlockExt])
      intro idx h1 _
      have hidx_lt : 1 + idx < d + 1 := by simp [length_window_of_le hle'] at h1; omega
      simp only [window_def, List.getElem_take, List.getElem_drop, List.getElem_map]
      exact (getElem_congr_idx T₀ (by omega) _ (by simp [T₀]; omega)).trans (hmatch _ hidx_lt)
    rw [hW, hW', List.card_symmDiff_minimalAbsentWords_map_of_injective hemb_inj]
    exact card_symmDiff_canonicalBlockExt_ge hq_pos hk2 hr_lt hd_eq hk_lt_d
  let M := (n - d + k') / k
  have hM_sub : (Finset.range M).image (· * k) ⊆ Finset.range (n - d) := fun i hi ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hm ⊢
    have hmul := (Nat.le_div_iff_mul_le (by omega)).mp (by omega : m + 1 ≤ M)
    rw [Nat.succ_mul] at hmul; omega
  have hsum_ge : M * (q * k) ≤ totalSlideChanges T₀ d := by
    rw [totalSlideChanges_def, hT₀_len]
    refine (?_ : M * (q * k) ≤ ∑ i ∈ (Finset.range M).image (· * k),
        ((window T₀ i d).minimalAbsentWords ∆
          (window T₀ (i + 1) d).minimalAbsentWords).card).trans
      (Finset.sum_le_sum_of_subset hM_sub)
    rw [Finset.sum_image fun x _ y _ h ↦ Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) h]
    have hle_m : ∀ m ∈ Finset.range M, q * k ≤
        ((window T₀ (m * k) d).minimalAbsentWords ∆
          (window T₀ (m * k + 1) d).minimalAbsentWords).card := fun m hm ↦
      hgood_slide m (Finset.mem_range.mp (hM_sub (Finset.mem_image_of_mem _ hm)))
    simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using Finset.sum_le_sum hle_m
  have hMk_ge : n - d ≤ M * k := by
    have hdiv := Nat.div_add_mod (n - d + k') k
    have hmod := Nat.mod_lt (n - d + k') (by omega : 0 < k)
    dsimp only [M] at *; rw [mul_comm]; omega
  refine ⟨T₀, hT₀_len, ?_⟩
  calc σ * (n - d) ≤ (4 * ((σ - 1) / 2)) * (M * k) := Nat.mul_le_mul (by omega) hMk_ge
    _ ≤ (4 * q) * (M * k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hq_ge)
    _ = 4 * (M * (q * k)) := by ring
    _ ≤ 4 * totalSlideChanges T₀ d := Nat.mul_le_mul_left 4 hsum_ge

/-- Phase-aligned block-word lower bound (`σ ≥ 3` case of Lemma 8): when
`3 ≤ Fintype.card α ≤ d < n`, there exists `T' : List α` of length `n` such that
`Fintype.card α * (n - d) ≤ 4 * totalSlideChanges T' d`. -/
theorem exists_totalSlideChanges_ge_of_three_le_card {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 3 ≤ Fintype.card α) {d n : ℕ} (hσd : Fintype.card α ≤ d) (hdn : d < n) :
    ∃ T' : List α, T'.length = n ∧ Fintype.card α * (n - d) ≤ 4 * totalSlideChanges T' d := by
  obtain ⟨T₀, hlen₀, hlb₀⟩ := exists_totalSlideChanges_fin_ge_of_three_le hα hσd hdn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simp : Fintype.card (Fin (Fintype.card α)) ≤ Fintype.card α)
  refine ⟨T₀.map f, by simpa using hlen₀, ?_⟩
  rwa [totalSlideChanges_map_of_injective f.injective]

end BlockWordLowerBound

section MainTotalSlideBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Unified matching lower bound for Lemma 8: for any non-unary finite
alphabet (`2 ≤ Fintype.card α`) and `Fintype.card α ≤ d < n`, there exists `T' : List α` of length
`n` satisfying `Fintype.card α * (n - d) ≤ 4 * totalSlideChanges T' d`. -/
theorem exists_totalSlideChanges_ge_of_card_le (hα : 2 ≤ Fintype.card α)
    {d n : ℕ} (hσd : Fintype.card α ≤ d) (hdn : d < n) :
    ∃ T' : List α, T'.length = n ∧ Fintype.card α * (n - d) ≤ 4 * totalSlideChanges T' d := by
  by_cases hα3 : 3 ≤ Fintype.card α
  · exact exists_totalSlideChanges_ge_of_three_le_card hα3 hσd hdn
  · obtain ⟨T', hlen, hlb⟩ := exists_totalSlideChanges_ge_two_mul_sub hα (by omega) hdn
    exact ⟨T', hlen, by rw [show Fintype.card α = 2 by omega]; omega⟩

omit [Fintype α] [DecidableEq α] in
private theorem exists_isTheta_mul_length_of_witness {β : ℕ → Type*} [∀ k, Fintype (β k)]
    [∀ k, DecidableEq (β k)] {P : ℕ → Prop} {μ d n : ℕ → ℕ}
    (hP : ∀ᶠ k in Filter.atTop, P k)
    (hn : (fun k : ℕ ↦ (n k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ ((n k - d k : ℕ) : ℝ)))
    (hub : ∀ k (L : List (β k)), P k → L.length = n k →
      totalSlideChanges L (d k) ≤ 8 * (μ k * n k))
    (hwit : ∀ k, P k → ∃ L : List (β k),
      L.length = n k ∧ μ k * (n k - d k) ≤ 4 * totalSlideChanges L (d k)) :
    ∃ T' : ∀ k, List (β k), (∀ k, P k → (T' k).length = n k) ∧
      (fun k : ℕ ↦ (totalSlideChanges (T' k) (d k) : ℝ)) =Θ[Filter.atTop]
        (fun k : ℕ ↦ ((μ k * n k : ℕ) : ℝ)) := by
  classical
  have hpick : ∀ k, ∃ L : List (β k), P k →
      L.length = n k ∧ μ k * (n k - d k) ≤ 4 * totalSlideChanges L (d k) := fun k ↦
    if hk : P k then let ⟨L, h1, h2⟩ := hwit k hk; ⟨L, fun _ ↦ ⟨h1, h2⟩⟩
    else ⟨[], fun h ↦ (hk h).elim⟩
  let T' : ∀ k, List (β k) := fun k ↦ Classical.choose (hpick k)
  have hspec := fun k ↦ Classical.choose_spec (hpick k)
  refine ⟨T', fun k hk ↦ (hspec k hk).1, (Asymptotics.IsBigO.of_bound 8 ?_).antisymm ?_⟩
  · filter_upwards [hP] with k hk
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hub k (T' k) hk (hspec k hk).1
  · obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hn
    let c' : ℝ := max c 0
    have hc'_nonneg : 0 ≤ c' := le_max_right c 0
    refine Asymptotics.IsBigO.of_bound (4 * c') ?_
    filter_upwards [hP, hc] with k hk hck
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hck ⊢
    have hn_le : (n k : ℝ) ≤ c' * ((n k - d k : ℕ) : ℝ) :=
      hck.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (Nat.cast_nonneg _))
    have hμn : ((μ k * n k : ℕ) : ℝ) ≤ c' * ((μ k * (n k - d k) : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, mul_assoc, mul_left_comm] using
        mul_le_mul_of_nonneg_left hn_le (Nat.cast_nonneg (μ k))
    have h4S : ((μ k * (n k - d k) : ℕ) : ℝ) ≤ 4 * (totalSlideChanges (T' k) (d k) : ℝ) := by
      exact_mod_cast (hspec k hk).2
    nlinarith

/-- Tight `Θ(σ n)` characterization (Lemma 8) over a fixed alphabet `α`
(`2 ≤ Fintype.card α`) when `Fintype.card α ≤ d k < n k` eventually and `n k - d k ∈ Ω(n k)`. -/
theorem exists_isTheta_totalSlideChanges_card_mul_length (hα : 2 ≤ Fintype.card α)
    {d n : ℕ → ℕ} (hd : ∀ᶠ k in Filter.atTop, Fintype.card α ≤ d k ∧ d k < n k)
    (hn : (fun k : ℕ ↦ (n k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ ((n k - d k : ℕ) : ℝ))) :
    ∃ T' : ℕ → List α,
      (∀ k : ℕ, Fintype.card α ≤ d k → d k < n k → (T' k).length = n k) ∧
      (fun k : ℕ ↦ (totalSlideChanges (T' k) (d k) : ℝ)) =Θ[Filter.atTop]
        (fun k : ℕ ↦ ((Fintype.card α * n k : ℕ) : ℝ)) := by
  obtain ⟨T', hlen, hΘ⟩ := exists_isTheta_mul_length_of_witness (β := fun _ ↦ α)
    (μ := fun _ ↦ Fintype.card α) hd hn
    (fun k L _ hL ↦ by
      rw [← hL, ← mul_assoc]; exact totalSlideChanges_le_eight_mul_card_mul_length L (d k))
    (fun k hk ↦ exists_totalSlideChanges_ge_of_card_le hα hk.1 hk.2)
  exact ⟨T', fun k h1 h2 ↦ hlen k ⟨h1, h2⟩, hΘ⟩

/-- Uniform variable-alphabet `Θ(σ n)` characterization (Lemma 8) when
`2 ≤ σ k ≤ d k < n k` eventually and `n k - d k ∈ Ω(n k)`. -/
theorem exists_isTheta_totalSlideChanges_sigma_mul_length {σ d n : ℕ → ℕ}
    (h : ∀ᶠ k in Filter.atTop, 2 ≤ σ k ∧ σ k ≤ d k ∧ d k < n k)
    (hn : (fun k : ℕ ↦ (n k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ ((n k - d k : ℕ) : ℝ))) :
    ∃ T' : ∀ k : ℕ, List (Fin (σ k)),
      (∀ k : ℕ, 2 ≤ σ k → σ k ≤ d k → d k < n k → (T' k).length = n k) ∧
      (fun k : ℕ ↦ (totalSlideChanges (T' k) (d k) : ℝ)) =Θ[Filter.atTop]
        (fun k : ℕ ↦ ((σ k * n k : ℕ) : ℝ)) := by
  obtain ⟨T', hlen, hΘ⟩ := exists_isTheta_mul_length_of_witness (β := fun k ↦ Fin (σ k))
    (μ := σ) h hn
    (fun k L _ hL ↦ by
      simpa [hL, mul_assoc, Fintype.card_fin] using
        totalSlideChanges_le_eight_mul_card_mul_length L (d k))
    (fun k hk ↦ by
      simpa [Fintype.card_fin] using exists_totalSlideChanges_ge_of_card_le
        (α := Fin (σ k)) (by simpa using hk.1) (by simpa using hk.2.1) hk.2.2)
  exact ⟨T', fun k h1 h2 h3 ↦ hlen k ⟨h1, h2, h3⟩, hΘ⟩

/-- Main concrete upper bound (Theorem 3, Equation (5)): for every
string `T : List α` and window length `d : ℕ`,
`totalSlideChanges T d ≤ 8 * min d (Fintype.card α) * T.length`. -/
theorem totalSlideChanges_le_eight_mul_min_mul_length (T : List α) (d : ℕ) :
    totalSlideChanges T d ≤ 8 * min d (Fintype.card α) * T.length := by
  rcases le_total d (Fintype.card α) with h | h
  · rw [min_eq_left h]
    exact (totalSlideChanges_le_six_mul_sub T d).trans
      (Nat.mul_le_mul (by omega) (Nat.sub_le _ _))
  · rw [min_eq_right h]; exact totalSlideChanges_le_eight_mul_card_mul_length T d

/-- Asymptotic `O(min{d, σ} n)` upper bound (Theorem 3) over a fixed finite
alphabet `α`. -/
theorem isBigO_totalSlideChanges_min_mul_length (T : ℕ → List α) (d : ℕ → ℕ) :
    (fun k : ℕ ↦ (totalSlideChanges (T k) (d k) : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ ((min (d k) (Fintype.card α) * (T k).length : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 8 (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : totalSlideChanges (T k) (d k) ≤ 8 * (min (d k) (Fintype.card α) * (T k).length) := by
    simpa [mul_assoc] using totalSlideChanges_le_eight_mul_min_mul_length (T k) (d k)
  exact_mod_cast hle

/-- Uniform variable-alphabet `O(min{d, σ} n)` upper bound (Theorem 3) for any
family `T k : List (Fin (σ k))`. -/
theorem isBigO_totalSlideChanges_min_sigma_mul_length (σ : ℕ → ℕ)
    (T : ∀ k : ℕ, List (Fin (σ k))) (d : ℕ → ℕ) :
    (fun k : ℕ ↦ (totalSlideChanges (T k) (d k) : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ ((min (d k) (σ k) * (T k).length : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 8 (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : totalSlideChanges (T k) (d k) ≤ 8 * (min (d k) (σ k) * (T k).length) := by
    simpa [mul_assoc, Fintype.card_fin] using
      totalSlideChanges_le_eight_mul_min_mul_length (T k) (d k)
  exact_mod_cast hle

/-- Matching concrete lower bound (Theorem 3): for any non-unary alphabet
(`2 ≤ Fintype.card α`) and `1 ≤ d < n`, there exists `T' : List α` of length `n` with
`min d (Fintype.card α) * (n - d) ≤ 4 * totalSlideChanges T' d`. -/
theorem exists_totalSlideChanges_ge_min (hα : 2 ≤ Fintype.card α)
    {d n : ℕ} (hd : 1 ≤ d) (hdn : d < n) :
    ∃ T' : List α, T'.length = n ∧
      min d (Fintype.card α) * (n - d) ≤ 4 * totalSlideChanges T' d := by
  by_cases hle : Fintype.card α ≤ d
  · rw [min_eq_right hle]; exact exists_totalSlideChanges_ge_of_card_le hα hle hdn
  · rw [min_eq_left (by omega : d ≤ Fintype.card α)]
    obtain ⟨T', hlen, hlb⟩ := exists_totalSlideChanges_ge_of_lt_card (α := α) hd hdn (by omega)
    have hd_le : d * (n - d) ≤ (4 * d - 2) * (n - d) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨T', hlen, by omega⟩

/-- Tight `Θ(min{d, σ} n)` characterization (Theorem 3) over a fixed non-unary
alphabet `α` when `1 ≤ d k < n k` eventually and `n k - d k ∈ Ω(n k)`. -/
theorem exists_isTheta_totalSlideChanges_min_mul_length (hα : 2 ≤ Fintype.card α)
    {d n : ℕ → ℕ} (hd : ∀ᶠ k in Filter.atTop, 1 ≤ d k ∧ d k < n k)
    (hn : (fun k : ℕ ↦ (n k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ ((n k - d k : ℕ) : ℝ))) :
    ∃ T' : ℕ → List α,
      (∀ k : ℕ, 1 ≤ d k → d k < n k → (T' k).length = n k) ∧
      (fun k : ℕ ↦ (totalSlideChanges (T' k) (d k) : ℝ)) =Θ[Filter.atTop]
        (fun k : ℕ ↦ ((min (d k) (Fintype.card α) * n k : ℕ) : ℝ)) := by
  obtain ⟨T', hlen, hΘ⟩ := exists_isTheta_mul_length_of_witness (β := fun _ ↦ α)
    (μ := fun k ↦ min (d k) (Fintype.card α)) hd hn
    (fun k L _ hL ↦ by
      rw [← hL, ← mul_assoc]; exact totalSlideChanges_le_eight_mul_min_mul_length L (d k))
    (fun k hk ↦ exists_totalSlideChanges_ge_min hα hk.1 hk.2)
  exact ⟨T', fun k h1 h2 ↦ hlen k ⟨h1, h2⟩, hΘ⟩

/-- Uniform variable-alphabet `Θ(min{d, σ} n)` tightness (Theorem 3) when
`2 ≤ σ k` and `1 ≤ d k < n k` eventually and `n k - d k ∈ Ω(n k)`. -/
theorem exists_isTheta_totalSlideChanges_min_sigma_mul_length {σ d n : ℕ → ℕ}
    (h : ∀ᶠ k in Filter.atTop, 2 ≤ σ k ∧ 1 ≤ d k ∧ d k < n k)
    (hn : (fun k : ℕ ↦ (n k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ ((n k - d k : ℕ) : ℝ))) :
    ∃ T' : ∀ k : ℕ, List (Fin (σ k)),
      (∀ k : ℕ, 2 ≤ σ k → 1 ≤ d k → d k < n k → (T' k).length = n k) ∧
      (fun k : ℕ ↦ (totalSlideChanges (T' k) (d k) : ℝ)) =Θ[Filter.atTop]
        (fun k : ℕ ↦ ((min (d k) (σ k) * n k : ℕ) : ℝ)) := by
  obtain ⟨T', hlen, hΘ⟩ := exists_isTheta_mul_length_of_witness (β := fun k ↦ Fin (σ k))
    (μ := fun k ↦ min (d k) (σ k)) h hn
    (fun k L _ hL ↦ by
      simpa [hL, mul_assoc, Fintype.card_fin] using
        totalSlideChanges_le_eight_mul_min_mul_length L (d k))
    (fun k hk ↦ by
      simpa [Fintype.card_fin] using exists_totalSlideChanges_ge_min
        (α := Fin (σ k)) (by simpa using hk.1) hk.2.1 hk.2.2)
  exact ⟨T', fun k h1 h2 h3 ↦ hlen k ⟨h1, h2, h3⟩, hΘ⟩

/-- Over an empty or unary alphabet (`Fintype.card α ≤ 1`), sliding a window of fixed length `d`
never changes any minimal absent word: `totalSlideChanges T d = 0`. -/
theorem totalSlideChanges_eq_zero_of_card_le_one (hα : Fintype.card α ≤ 1) (T : List α) (d : ℕ) :
    totalSlideChanges T d = 0 := by
  have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hα
  rw [totalSlideChanges_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hwin : window T i d = window T (i + 1) d :=
    List.ext_getElem (by rw [length_window_of_le (by omega), length_window_of_le (by omega)])
      fun _ _ _ ↦ hsub.elim _ _
  simp [hwin]

private theorem totalSlideChanges_subtype_eq (T : List α) (d : ℕ) :
    let T₀ : List {x : α // x ∈ T} := T.pmap (fun x hx ↦ ⟨x, hx⟩) (fun _ h ↦ h)
    totalSlideChanges T d = totalSlideChanges T₀ d ∧
      T₀.length = T.length ∧
      Fintype.card {x : α // x ∈ T} = T.toFinset.card := by
  intro T₀
  have hmap : T₀.map Subtype.val = T := by
    simp [T₀, List.map_pmap]
  have hlen : T₀.length = T.length := by
    simpa using congrArg List.length hmap
  have hcard : Fintype.card {x : α // x ∈ T} = T.toFinset.card := by
    rw [← Fintype.card_coe T.toFinset]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm)
  refine ⟨?_, hlen, hcard⟩
  conv_lhs => rw [← hmap]
  exact totalSlideChanges_map_of_injective Subtype.val_injective T₀ d

/-- Effective-alphabet `O(σ n)` upper bound (`conclusions.tex`, line 22): for every string
`T : List α` and window length `d : ℕ`,
`totalSlideChanges T d ≤ 8 * T.toFinset.card * T.length`. -/
theorem totalSlideChanges_le_eight_mul_toFinset_card_mul_length (T : List α) (d : ℕ) :
    totalSlideChanges T d ≤ 8 * T.toFinset.card * T.length := by
  obtain ⟨hslide, hlen, hcard⟩ := totalSlideChanges_subtype_eq T d
  rw [hslide, ← hcard, ← hlen]
  exact totalSlideChanges_le_eight_mul_card_mul_length _ d

/-- Effective-alphabet main upper bound (Theorem 3, `conclusions.tex` line 22):
for every string `T : List α` and window length `d : ℕ`,
`totalSlideChanges T d ≤ 8 * min d T.toFinset.card * T.length`. -/
theorem totalSlideChanges_le_eight_mul_min_toFinset_card_mul_length (T : List α) (d : ℕ) :
    totalSlideChanges T d ≤ 8 * min d T.toFinset.card * T.length := by
  obtain ⟨hslide, hlen, hcard⟩ := totalSlideChanges_subtype_eq T d
  rw [hslide, ← hcard, ← hlen]
  exact totalSlideChanges_le_eight_mul_min_mul_length _ d

/-- Unary-string vanishing theorem: any string `T : List α` containing at most one distinct
character (`T.toFinset.card ≤ 1`) has `totalSlideChanges T d = 0` for every window length `d`. -/
theorem totalSlideChanges_eq_zero_of_toFinset_card_le_one (T : List α) (d : ℕ)
    (hT : T.toFinset.card ≤ 1) : totalSlideChanges T d = 0 := by
  obtain ⟨hslide, _, hcard⟩ := totalSlideChanges_subtype_eq T d
  rw [hslide]
  exact totalSlideChanges_eq_zero_of_card_le_one (hcard ▸ hT) _ d

omit [Fintype α] [DecidableEq α] in
/-- Concrete joint-hypothesis non-vacuity witness for
`exists_isTheta_totalSlideChanges_min_sigma_mul_length` instantiated with
`σ k = k + 2`, `d k = k + 1`, and `n k = 2 * (k + 1)`. -/
theorem exists_isTheta_totalSlideChanges_min_sigma_witness :
    let σ : ℕ → ℕ := fun k ↦ k + 2
    let d : ℕ → ℕ := fun k ↦ k + 1
    let n : ℕ → ℕ := fun k ↦ 2 * (k + 1)
    ∃ T' : ∀ k : ℕ, List (Fin (σ k)),
      (∀ k : ℕ, (T' k).length = n k) ∧
      (fun k : ℕ ↦ (totalSlideChanges (T' k) (d k) : ℝ)) =Θ[Filter.atTop]
        (fun k : ℕ ↦ ((min (d k) (σ k) * n k : ℕ) : ℝ)) := by
  intro σ d n
  have h : ∀ᶠ k in Filter.atTop, 2 ≤ σ k ∧ 1 ≤ d k ∧ d k < n k :=
    Filter.Eventually.of_forall fun k ↦ by dsimp only [σ, d, n]; exact ⟨by omega, by omega,
      by omega⟩
  have hn : (fun k : ℕ ↦ (n k : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ ((n k - d k : ℕ) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hsub : n k - d k = k + 1 := by dsimp only [n, d]; omega
    rw [hsub]
    dsimp only [n]
    push_cast
    linarith
  obtain ⟨T', hlen, hΘ⟩ := exists_isTheta_totalSlideChanges_min_sigma_mul_length h hn
  exact ⟨T', fun k ↦ hlen k (by dsimp only [σ]; omega) (by dsimp only [d]; omega)
    (by dsimp only [d, n]; omega), hΘ⟩

end MainTotalSlideBounds

end Papers.arxiv_2105_08496
