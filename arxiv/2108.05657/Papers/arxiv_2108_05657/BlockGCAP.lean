module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Zhengchun Zhou, Avik Ranjan
   Adhikary, Yanghe Feng, Pingzhi Fan, "New Constructions of Golay Complementary Pair/Array with
   Large Zero Correlation Zone", arXiv:2108.05657 (v2), https://arxiv.org/abs/2108.05657.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05657.HorizGCAP

/-!
# Two-Dimensional `(4s₁) × (4s₂)` GCAPs with ZCZ `(s₁ + 1) × (s₂ + 1)` (Theorem 3)

This module proves Theorem 3 (`GCAP_Gu_Zhi_Avik_zhou.tex:624-626`) of Gu, Zhou, Adhikary, Feng,
and Fan (`arXiv:2108.05657v2`), establishing that the `(4 * s₁) × (4 * s₂)` block array pair
`(P, Q)` built via Construction 3 (``) from a Golay complementary
array pair `(A, B)` of size `s₁ × s₂` (`s₁, s₂ ≥ 1`) and any Golay array mate `(C, D)` of
`(A, B)` is a Golay complementary array pair with rectangular two-dimensional periodic zero
correlation zone `(s₁ + 1) × (s₂ + 1)`.

## Main declarations

* `Papers.arxiv_2108_05657.isGolayComplementaryArrayPair_arrayBlockZCZ`,
  `Papers.arxiv_2108_05657.isGolayComplementaryArrayPair_arrayBlockZCZ_reverseConj`:
  proves `(arrayBlockZCZLeft A B, arrayBlockZCZRight C D)` is a GCAP of size
  `(4 * s₁) × (4 * s₂)`.
* `Papers.arxiv_2108_05657.periodicCrossCorr2D_arrayBlockZCZLeft_of_zcz`:
  exact periodic correlation identity
  `R_{P₁, P₂}(τ₁, τ₂) = 8 * (C_{A₁, A₂}(τ₁, τ₂) + C_{B₁, B₂}(τ₁, τ₂))` throughout the
  rectangular zone `|τ₁| < s₁ + 1` and `|τ₂| < s₂ + 1`.
* `Papers.arxiv_2108_05657.isGolayComplementaryArrayPairRectZCZ_arrayBlockZCZ`,
  `Papers.arxiv_2108_05657.isGolayComplementaryArrayPairRectZCZ_arrayBlockZCZ_reverseConj`,
  `Papers.arxiv_2108_05657.isGolayComplementaryArrayPairZCZ_arrayBlockZCZ_of_eq`:
  Theorem 3 (`GCAP_Gu_Zhi_Avik_zhou.tex:624-626`), proving `(P, Q)` is a GCAP of size
  `(4 * s₁) × (4 * s₂)` with rectangular periodic ZCZ `(s₁ + 1) × (s₂ + 1)` (and square
  ZCZ `s + 1` when `s₁ = s₂ = s`).

## Source correspondence

* `GCAP_Gu_Zhi_Avik_zhou.tex` (`arXiv:2108.05657v2`):
  - Section 4, `` and Theorem 3 (lines 600–629):
    `isGolayComplementaryArrayPair_arrayBlockZCZ`,
    `isGolayComplementaryArrayPairRectZCZ_arrayBlockZCZ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_05657

open scoped BigOperators
open PaperLib
open PaperLib.InformationTheory.GolayComplementary

/-! ### Private `4 × 4` Block-Sign and Block-Cyclic-Shift Helpers -/

section BlockHelpers

private def blockSign (u v : Fin 4) : ℂ :=
  match u, v with
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => -1
  | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨0, _⟩ => -1
  | ⟨3, _⟩, ⟨1, _⟩ => -1
  | ⟨3, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => -1

private def blockChoice {s₁ s₂ : ℕ} (A B : Matrix (Fin s₁) (Fin s₂) ℂ) (v : Fin 4) :
    Matrix (Fin s₁) (Fin s₂) ℂ :=
  match v with
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B
  | ⟨2, _⟩ => A
  | ⟨3, _⟩ => B

private lemma arrayBlockZCZLeft_block_eq {s₁ s₂ : ℕ} (A B : Matrix (Fin s₁) (Fin s₂) ℂ)
    (u : Fin 4) (r : Fin s₁) (v : Fin 4) (c : Fin s₂) :
    arrayBlockZCZLeft A B
      ⟨u.1 * s₁ + r.1, by
        have hu : u.1 < 4 := u.2
        have hr : r.1 < s₁ := r.2
        nlinarith⟩
      ⟨v.1 * s₂ + c.1, by
        have hv : v.1 < 4 := v.2
        have hc : c.1 < s₂ := c.2
        nlinarith⟩ =
      blockSign u v * blockChoice A B v r c := by
  rw [arrayBlockZCZLeft_block]
  fin_cases u <;> fin_cases v <;> simp [blockSign, blockChoice]

private def blockIdxEquiv (s : ℕ) : Fin 4 × Fin s ≃ Fin (4 * s) where
  toFun p := ⟨p.1.1 * s + p.2.1, by
    have hu : p.1.1 < 4 := p.1.2
    have hr : p.2.1 < s := p.2.2
    nlinarith⟩
  invFun i :=
    have hs : 0 < s := by have := i.2; omega
    ⟨⟨i.1 / s, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨i.1 % s, Nat.mod_lt i.1 hs⟩⟩
  left_inv p := by
    have hs : 0 < s := by have := p.2.2; omega
    ext
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt p.2.2, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv i := by
    ext
    dsimp only
    linarith [Nat.div_add_mod i.1 s]

private lemma cyclicShift_fin4_val (u : Fin 4) (δ : ℤ) :
    u.cyclicShift δ = ⟨(((u.1 : ℤ) + δ) % 4).toNat,
      (Int.toNat_lt (Int.emod_nonneg _ (by decide))).mpr (Int.emod_lt_of_pos _ (by decide))⟩ := by
  apply Fin.ext
  have h := congr_arg ZMod.val (Fin.natCast_cyclicShift u δ)
  rw [ZMod.val_natCast_of_lt (u.cyclicShift δ).2] at h
  rw [h, ← Int.cast_natCast, ← Int.cast_add]
  apply Nat.cast_inj (R := ℤ).mp
  rw [ZMod.val_intCast (n := 4)]
  exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))).symm

private lemma fin4_eq_cyclicShift_iff (a b : Fin 4) (δ : ℤ) :
    a = b.cyclicShift δ ↔ (4 : ℤ) ∣ ((a.1 : ℤ) - ((b.1 : ℤ) + δ)) := by
  rw [cyclicShift_fin4_val, Fin.ext_iff]
  dsimp only
  have ha0 : (0 : ℤ) ≤ a.1 := Nat.cast_nonneg _
  have ha3 : (a.1 : ℤ) ≤ 3 := by have := a.2; omega
  omega

private lemma cyclicShift_blockIdx_iff {s : ℕ} [NeZero s]
    (u u' : Fin 4) (r r' : Fin s) {τ : ℤ} (hlo : -(s : ℤ) ≤ τ) (hhi : τ ≤ (s : ℤ)) :
    let δu : ℤ := if 0 ≤ τ then 1 else -1
    let δr : ℤ := if 0 ≤ τ then τ - (s : ℤ) else τ + (s : ℤ)
    blockIdxEquiv s (u', r') = (blockIdxEquiv s (u, r)).cyclicShift τ ↔
      (u' = u ∧ (r' : ℤ) = (r : ℤ) + τ) ∨
        (u' = u.cyclicShift δu ∧ (r' : ℤ) = (r : ℤ) + δr) := by
  intro δu δr
  have hs : 0 < s := NeZero.pos s
  have hcast :
      blockIdxEquiv s (u', r') = (blockIdxEquiv s (u, r)).cyclicShift τ ↔
        ((blockIdxEquiv s (u', r') : ℕ) : ZMod (4 * s)) =
          (blockIdxEquiv s (u, r) : ZMod (4 * s)) + (τ : ZMod (4 * s)) := by
    rw [← Fin.natCast_cyclicShift]
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    apply Fin.ext
    rw [← ZMod.val_natCast_of_lt (blockIdxEquiv s (u', r')).2,
      ← ZMod.val_natCast_of_lt ((blockIdxEquiv s (u, r)).cyclicShift τ).2, h]
  rw [hcast]
  have hzmod : ((blockIdxEquiv s (u', r') : ℕ) : ZMod (4 * s)) =
      (blockIdxEquiv s (u, r) : ZMod (4 * s)) + (τ : ZMod (4 * s)) ↔
      ((4 * s : ℕ) : ℤ) ∣ (((blockIdxEquiv s (u', r')).1 : ℤ) -
        (((blockIdxEquiv s (u, r)).1 : ℤ) + τ)) := by
    rw [← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  rw [hzmod]
  clear hcast hzmod
  dsimp [blockIdxEquiv]
  have hu0 : (0 : ℤ) ≤ u.1 := Nat.cast_nonneg _
  have hu3 : (u.1 : ℤ) ≤ 3 := by have := u.2; omega
  have hu'0 : (0 : ℤ) ≤ u'.1 := Nat.cast_nonneg _
  have hu'3 : (u'.1 : ℤ) ≤ 3 := by have := u'.2; omega
  have hr0 : (0 : ℤ) ≤ r.1 := Nat.cast_nonneg _
  have hrs : (r.1 : ℤ) ≤ (s : ℤ) - 1 := by have := r.2; omega
  have hr'0 : (0 : ℤ) ≤ r'.1 := Nat.cast_nonneg _
  have hr's : (r'.1 : ℤ) ≤ (s : ℤ) - 1 := by have := r'.2; omega
  have hs1 : (1 : ℤ) ≤ s := by omega
  have hueq_iff : u' = u ↔ (u'.1 : ℤ) = (u.1 : ℤ) := by
    rw [Fin.ext_iff, ← Int.ofNat_inj]
  have hushift_iff : u' = u.cyclicShift δu ↔ (4 : ℤ) ∣ ((u'.1 : ℤ) - ((u.1 : ℤ) + δu)) :=
    fin4_eq_cyclicShift_iff u' u δu
  rw [hueq_iff, hushift_iff]
  by_cases hnonneg : 0 ≤ τ
  · have hδu : δu = 1 := ite_eq_left_of_eq_true _ _ (eq_true hnonneg)
    have hδr : δr = τ - (s : ℤ) := ite_eq_left_of_eq_true _ _ (eq_true hnonneg)
    rw [hδu, hδr]
    generalize (u.1 : ℤ) = x at hu0 hu3 ⊢
    generalize (u'.1 : ℤ) = x' at hu'0 hu'3 ⊢
    generalize (r.1 : ℤ) = y at hr0 hrs ⊢
    generalize (r'.1 : ℤ) = y' at hr'0 hr's ⊢
    generalize (s : ℤ) = S at hrs hr's hs1 hlo hhi ⊢
    refine ⟨fun hdvd ↦ ?_, fun hor ↦ ?_⟩
    · rcases hdvd with ⟨k, hk⟩
      have hk_lt : k < 1 := by nlinarith
      have hk_gt : -2 < k := by nlinarith
      have hk_cases : k = 0 ∨ k = -1 := by omega
      rcases hk_cases with rfl | rfl
      · have hdiff : (x' - x) * S + (y' - y - τ) = 0 := by linarith
        have hmod : x' - x = 0 ∨ x' - x = 1 := by
          have hlt : x' - x < 2 := by nlinarith
          have hgt : -1 < x' - x := by nlinarith
          omega
        rcases hmod with h0 | h1
        · left
          exact ⟨by omega, by nlinarith⟩
        · right
          exact ⟨⟨0, by omega⟩, by nlinarith⟩
      · have hdiff : (x' - x + 4) * S + (y' - y - τ) = 0 := by linarith
        have hm3 : x' - x = -3 := by
          have hlt : x' - x + 4 < 2 := by nlinarith
          omega
        right
        exact ⟨⟨-1, by omega⟩, by nlinarith⟩
    · rcases hor with ⟨hx_eq, hy_eq⟩ | ⟨⟨m, hm⟩, hy_eq⟩
      · refine ⟨0, ?_⟩
        nlinarith
      · refine ⟨m, ?_⟩
        nlinarith
  · have hδu : δu = -1 := ite_eq_right_of_eq_false _ _ (eq_false hnonneg)
    have hδr : δr = τ + (s : ℤ) := ite_eq_right_of_eq_false _ _ (eq_false hnonneg)
    rw [hδu, hδr]
    generalize (u.1 : ℤ) = x at hu0 hu3 ⊢
    generalize (u'.1 : ℤ) = x' at hu'0 hu'3 ⊢
    generalize (r.1 : ℤ) = y at hr0 hrs ⊢
    generalize (r'.1 : ℤ) = y' at hr'0 hr's ⊢
    generalize (s : ℤ) = S at hrs hr's hs1 hlo hhi ⊢
    refine ⟨fun hdvd ↦ ?_, fun hor ↦ ?_⟩
    · rcases hdvd with ⟨k, hk⟩
      have hk_lt : k < 2 := by nlinarith
      have hk_gt : -1 < k := by nlinarith
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · have hdiff : (x' - x) * S + (y' - y - τ) = 0 := by linarith
        have hmod : x' - x = 0 ∨ x' - x = -1 := by
          have hlt : x' - x < 1 := by nlinarith
          have hgt : -2 < x' - x := by nlinarith
          omega
        rcases hmod with h0 | hm1
        · left
          exact ⟨by omega, by nlinarith⟩
        · right
          exact ⟨⟨0, by omega⟩, by nlinarith⟩
      · have hdiff : (x' - x - 4) * S + (y' - y - τ) = 0 := by linarith
        have h3 : x' - x = 3 := by
          have hgt : -2 < x' - x - 4 := by nlinarith
          omega
        right
        exact ⟨⟨1, by omega⟩, by nlinarith⟩
    · rcases hor with ⟨hx_eq, hy_eq⟩ | ⟨⟨m, hm⟩, hy_eq⟩
      · refine ⟨0, ?_⟩
        nlinarith
      · refine ⟨m, ?_⟩
        nlinarith

private lemma cyclicShift_fin4_ne_self (u : Fin 4) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) :
    u.cyclicShift δ ≠ u := by
  fin_cases u <;> rcases hδ with rfl | rfl <;> simp [cyclicShift_fin4_val]

private lemma blockSign_ortho_even (α β : ℤ) (hα : α ∈ ({-1, 0, 1} : Finset ℤ))
    (hβ : β ∈ ({-1, 0, 1} : Finset ℤ)) (hne : (α, β) ≠ (0, 0)) :
    (∑ u : Fin 4,
      (blockSign u 0 * blockSign (u.cyclicShift α) ((0 : Fin 4).cyclicShift β) +
       blockSign u 2 * blockSign (u.cyclicShift α) ((2 : Fin 4).cyclicShift β))) = 0 := by
  fin_cases hα <;> fin_cases hβ <;>
    first
    | exact absurd rfl hne
    | (simp only [Fin.sum_univ_four, cyclicShift_fin4_val, blockSign]; norm_num)

private lemma blockSign_ortho_odd (α β : ℤ) (hα : α ∈ ({-1, 0, 1} : Finset ℤ))
    (hβ : β ∈ ({-1, 0, 1} : Finset ℤ)) (hne : (α, β) ≠ (0, 0)) :
    (∑ u : Fin 4,
      (blockSign u 1 * blockSign (u.cyclicShift α) ((1 : Fin 4).cyclicShift β) +
       blockSign u 3 * blockSign (u.cyclicShift α) ((3 : Fin 4).cyclicShift β))) = 0 := by
  fin_cases hα <;> fin_cases hβ <;>
    first
    | exact absurd rfl hne
    | (simp only [Fin.sum_univ_four, cyclicShift_fin4_val, blockSign]; norm_num)

private lemma blockSign_diag_even :
    (∑ u : Fin 4, (blockSign u 0 * blockSign u 0 + blockSign u 2 * blockSign u 2)) = 8 := by
  rw [Fin.sum_univ_four]
  simp [blockSign]
  norm_num

private lemma blockSign_diag_odd :
    (∑ u : Fin 4, (blockSign u 1 * blockSign u 1 + blockSign u 3 * blockSign u 3)) = 8 := by
  rw [Fin.sum_univ_four]
  simp [blockSign]
  norm_num

private lemma blockChoice_shift_even {s₁ s₂ : ℕ} (M N : Matrix (Fin s₁) (Fin s₂) ℂ)
    {β : ℤ} (hβ : β ∈ ({-1, 0, 1} : Finset ℤ)) :
    blockChoice M N ((2 : Fin 4).cyclicShift β) = blockChoice M N ((0 : Fin 4).cyclicShift β) := by
  fin_cases hβ <;> simp [cyclicShift_fin4_val, blockChoice]

private lemma blockChoice_shift_odd {s₁ s₂ : ℕ} (M N : Matrix (Fin s₁) (Fin s₂) ℂ)
    {β : ℤ} (hβ : β ∈ ({-1, 0, 1} : Finset ℤ)) :
    blockChoice M N ((3 : Fin 4).cyclicShift β) = blockChoice M N ((1 : Fin 4).cyclicShift β) := by
  fin_cases hβ <;> simp [cyclicShift_fin4_val, blockChoice]

private lemma blockSign_blockChoice_sum_eq_zero {s₁ s₂ : ℕ}
    (A₁ B₁ A₂ B₂ : Matrix (Fin s₁) (Fin s₂) ℂ) (t₁ t₂ : ℤ)
    {α β : ℤ} (hα : α ∈ ({-1, 0, 1} : Finset ℤ))
    (hβ : β ∈ ({-1, 0, 1} : Finset ℤ)) (hne : (α, β) ≠ (0, 0)) :
    (∑ u : Fin 4, ∑ v : Fin 4,
      blockSign u v * blockSign (u.cyclicShift α) (v.cyclicShift β) *
        Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ v)
          (blockChoice A₂ B₂ (v.cyclicShift β)) t₁ t₂) = 0 := by
  simp only [Fin.sum_univ_four, Finset.sum_add_distrib]
  have heven :
      (∑ u : Fin 4,
        (blockSign u 0 * blockSign (u.cyclicShift α) ((0 : Fin 4).cyclicShift β) *
          Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ 0)
            (blockChoice A₂ B₂ ((0 : Fin 4).cyclicShift β)) t₁ t₂ +
         blockSign u 2 * blockSign (u.cyclicShift α) ((2 : Fin 4).cyclicShift β) *
          Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ 2)
            (blockChoice A₂ B₂ ((2 : Fin 4).cyclicShift β)) t₁ t₂)) = 0 := by
    simp_rw [blockChoice_shift_even A₂ B₂ hβ]
    have h02 : blockChoice A₁ B₁ 2 = blockChoice A₁ B₁ 0 := rfl
    simp_rw [h02, ← add_mul, ← Finset.sum_mul, blockSign_ortho_even α β hα hβ hne, zero_mul]
  have hodd :
      (∑ u : Fin 4,
        (blockSign u 1 * blockSign (u.cyclicShift α) ((1 : Fin 4).cyclicShift β) *
          Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ 1)
            (blockChoice A₂ B₂ ((1 : Fin 4).cyclicShift β)) t₁ t₂ +
         blockSign u 3 * blockSign (u.cyclicShift α) ((3 : Fin 4).cyclicShift β) *
          Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ 3)
            (blockChoice A₂ B₂ ((3 : Fin 4).cyclicShift β)) t₁ t₂)) = 0 := by
    simp_rw [blockChoice_shift_odd A₂ B₂ hβ]
    have h13 : blockChoice A₁ B₁ 3 = blockChoice A₁ B₁ 1 := rfl
    simp_rw [h13, ← add_mul, ← Finset.sum_mul, blockSign_ortho_odd α β hα hβ hne, zero_mul]
  simp only [Fin.sum_univ_four] at heven hodd
  linear_combination heven + hodd

private lemma blockSign_blockChoice_diag {s₁ s₂ : ℕ}
    (A₁ B₁ A₂ B₂ : Matrix (Fin s₁) (Fin s₂) ℂ) (t₁ t₂ : ℤ) :
    (∑ u : Fin 4, ∑ v : Fin 4,
      blockSign u v * blockSign u v *
        Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ v) (blockChoice A₂ B₂ v) t₁ t₂) =
      8 * (Matrix.aperiodicCrossCorr2D A₁ A₂ t₁ t₂ +
        Matrix.aperiodicCrossCorr2D B₁ B₂ t₁ t₂) := by
  simp only [Fin.sum_univ_four, Finset.sum_add_distrib]
  have heven :
      (∑ u : Fin 4,
        (blockSign u 0 * blockSign u 0 *
          Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ 0) (blockChoice A₂ B₂ 0) t₁ t₂ +
         blockSign u 2 * blockSign u 2 *
          Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ 2) (blockChoice A₂ B₂ 2) t₁ t₂)) =
        8 * Matrix.aperiodicCrossCorr2D A₁ A₂ t₁ t₂ := by
    have h0 : blockChoice A₁ B₁ 0 = A₁ := rfl
    have h2 : blockChoice A₁ B₁ 2 = A₁ := rfl
    have h0' : blockChoice A₂ B₂ 0 = A₂ := rfl
    have h2' : blockChoice A₂ B₂ 2 = A₂ := rfl
    simp_rw [h0, h2, h0', h2', ← add_mul, ← Finset.sum_mul, blockSign_diag_even]
  have hodd :
      (∑ u : Fin 4,
        (blockSign u 1 * blockSign u 1 *
          Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ 1) (blockChoice A₂ B₂ 1) t₁ t₂ +
         blockSign u 3 * blockSign u 3 *
          Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ 3) (blockChoice A₂ B₂ 3) t₁ t₂)) =
        8 * Matrix.aperiodicCrossCorr2D B₁ B₂ t₁ t₂ := by
    have h1 : blockChoice A₁ B₁ 1 = B₁ := rfl
    have h3 : blockChoice A₁ B₁ 3 = B₁ := rfl
    have h1' : blockChoice A₂ B₂ 1 = B₂ := rfl
    have h3' : blockChoice A₂ B₂ 3 = B₂ := rfl
    simp_rw [h1, h3, h1', h3', ← add_mul, ← Finset.sum_mul, blockSign_diag_odd]
  simp only [Fin.sum_univ_four] at heven hodd
  linear_combination heven + hodd

private lemma isGolayArrayMate_arrayHorizZCZ_colPair {s₁ s₂ : ℕ}
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D) :
    IsGolayArrayMate
      (arrayHorizZCZLeft A B 1 1 1 (-1))
      (arrayHorizZCZLeft A B 1 1 (-1) 1)
      (arrayHorizZCZLeft C D 1 1 1 (-1))
      (arrayHorizZCZLeft C D 1 1 (-1) 1) := by
  have h1 : IsBinarySign 1 := isBinarySign_one
  have hm1 : IsBinarySign (-1) := isBinarySign_neg_one
  have hMate' := isGolayArrayMate_iff.mp hMate
  have hAB' := isGolayComplementaryArrayPair_iff.mp hMate'.1
  have hCD' := isGolayComplementaryArrayPair_iff.mp hMate'.2.1
  rw [isGolayArrayMate_iff]
  refine ⟨?_, ?_, fun τ₁ τ₂ ↦ ?_⟩
  · rw [isGolayComplementaryArrayPair_iff]
    refine ⟨isUnimodularArray_arrayHorizZCZLeft hAB'.1 hAB'.2.1 h1 h1 h1 hm1,
      isUnimodularArray_arrayHorizZCZLeft hAB'.1 hAB'.2.1 h1 h1 hm1 h1,
      fun τ₁ τ₂ hne ↦ ?_⟩
    rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply,
      aperiodicCrossCorr2D_arrayHorizZCZLeft A B A B 1 1 1 (-1) h1 h1 h1 hm1,
      aperiodicCrossCorr2D_arrayHorizZCZLeft A B A B 1 1 (-1) 1 h1 h1 hm1 h1]
    have hz := hAB'.2.2 τ₁ τ₂ hne
    rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply] at hz
    linear_combination 4 * hz
  · rw [isGolayComplementaryArrayPair_iff]
    refine ⟨isUnimodularArray_arrayHorizZCZLeft hCD'.1 hCD'.2.1 h1 h1 h1 hm1,
      isUnimodularArray_arrayHorizZCZLeft hCD'.1 hCD'.2.1 h1 h1 hm1 h1,
      fun τ₁ τ₂ hne ↦ ?_⟩
    rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply,
      aperiodicCrossCorr2D_arrayHorizZCZLeft C D C D 1 1 1 (-1) h1 h1 h1 hm1,
      aperiodicCrossCorr2D_arrayHorizZCZLeft C D C D 1 1 (-1) 1 h1 h1 hm1 h1]
    have hz := hCD'.2.2 τ₁ τ₂ hne
    rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply] at hz
    linear_combination 4 * hz
  · rw [aperiodicCrossCorr2D_arrayHorizZCZLeft A B C D 1 1 1 (-1) h1 h1 h1 hm1,
      aperiodicCrossCorr2D_arrayHorizZCZLeft A B C D 1 1 (-1) 1 h1 h1 hm1 h1]
    have hc := hMate'.2.2 τ₁ τ₂
    linear_combination 4 * hc

end BlockHelpers

/-! ### Construction 3 and Theorem 3 -/

section TheoremThree

/-- **Construction 3 GCAP property**: If `(A, B)` is a Golay complementary array pair of size
`s₁ × s₂` and `(C, D)` is a Golay array mate of `(A, B)`, then the `(4 * s₁) × (4 * s₂)` block
array pair `(P, Q)` from Construction 3 (``) is a Golay
complementary array pair. -/
theorem isGolayComplementaryArrayPair_arrayBlockZCZ {s₁ s₂ : ℕ}
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D) :
    IsGolayComplementaryArrayPair (arrayBlockZCZLeft A B) (arrayBlockZCZRight C D) := by
  have h1 : IsBinarySign 1 := isBinarySign_one
  have hm1 : IsBinarySign (-1) := isBinarySign_neg_one
  have hblock := (isGolayArrayMate_arrayHorizZCZ_colPair hMate).transpose
  have hhoriz := isGolayComplementaryArrayPair_arrayHorizZCZ hblock h1 h1 h1 hm1 (by norm_num)
  simp only [arrayHorizZCZRight_def] at hhoriz
  rw [arrayBlockZCZLeft_eq_transpose, arrayBlockZCZRight_def, arrayBlockZCZLeft_eq_transpose]
  exact hhoriz.transpose

/-- Canonical-mate specialization of `isGolayComplementaryArrayPair_arrayBlockZCZ` using
`(C, D) = (overleftarrow{B^*}, -overleftarrow{A^*})`. -/
theorem isGolayComplementaryArrayPair_arrayBlockZCZ_reverseConj {s₁ s₂ : ℕ}
    {A B : Matrix (Fin s₁) (Fin s₂) ℂ} (hAB : IsGolayComplementaryArrayPair A B) :
    IsGolayComplementaryArrayPair
      (arrayBlockZCZLeft A B)
      (arrayBlockZCZRight (arrayReverseConj B) (-arrayReverseConj A)) :=
  isGolayComplementaryArrayPair_arrayBlockZCZ (isGolayArrayMate_reverseConj hAB)

/-- Exact periodic cross-correlation identity
`R_{P₁, P₂}(τ₁, τ₂) = 8 * (C_{A₁, A₂}(τ₁, τ₂) + C_{B₁, B₂}(τ₁, τ₂))` for Construction 3
block arrays throughout the rectangular zone `|τ₁| < s₁ + 1` and `|τ₂| < s₂ + 1`. -/
theorem periodicCrossCorr2D_arrayBlockZCZLeft_of_zcz {s₁ s₂ : ℕ} [NeZero s₁] [NeZero s₂]
    (A₁ B₁ A₂ B₂ : Matrix (Fin s₁) (Fin s₂) ℂ)
    {τ₁ τ₂ : ℤ} (hτ₁ : |τ₁| < (s₁ : ℤ) + 1) (hτ₂ : |τ₂| < (s₂ : ℤ) + 1) :
    Matrix.periodicCrossCorr2D (arrayBlockZCZLeft A₁ B₁) (arrayBlockZCZLeft A₂ B₂) τ₁ τ₂ =
      8 * (Matrix.aperiodicCrossCorr2D A₁ A₂ τ₁ τ₂ +
        Matrix.aperiodicCrossCorr2D B₁ B₂ τ₁ τ₂) := by
  have h₁bounds : -(s₁ : ℤ) ≤ τ₁ ∧ τ₁ ≤ (s₁ : ℤ) := by
    have := abs_lt.mp hτ₁
    omega
  have h₂bounds : -(s₂ : ℤ) ≤ τ₂ ∧ τ₂ ≤ (s₂ : ℤ) := by
    have := abs_lt.mp hτ₂
    omega
  set δu : ℤ := if 0 ≤ τ₁ then 1 else -1
  set δv : ℤ := if 0 ≤ τ₂ then 1 else -1
  set δ₁ : ℤ := if 0 ≤ τ₁ then τ₁ - (s₁ : ℤ) else τ₁ + (s₁ : ℤ)
  set δ₂ : ℤ := if 0 ≤ τ₂ then τ₂ - (s₂ : ℤ) else τ₂ + (s₂ : ℤ)
  have hδu_mem : δu ∈ ({-1, 0, 1} : Finset ℤ) := by
    dsimp [δu]
    split_ifs <;> simp
  have hδv_mem : δv ∈ ({-1, 0, 1} : Finset ℤ) := by
    dsimp [δv]
    split_ifs <;> simp
  have hδu_ne : δu ≠ 0 := by
    dsimp [δu]
    split_ifs <;> decide
  have hδv_ne : δv ≠ 0 := by
    dsimp [δv]
    split_ifs <;> decide
  have hblock_term : ∀ (α β : ℤ) (t₁ t₂ : ℤ),
      (∑ u : Fin 4, ∑ v : Fin 4,
        blockSign u v * blockSign (u.cyclicShift α) (v.cyclicShift β) *
          Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ v)
            (blockChoice A₂ B₂ (v.cyclicShift β)) t₁ t₂) =
      ∑ u : Fin 4, ∑ r : Fin s₁, ∑ v : Fin 4, ∑ c : Fin s₂,
        ∑ u' : Fin 4, ∑ r' : Fin s₁, ∑ v' : Fin 4, ∑ c' : Fin s₂,
          if (u' = u.cyclicShift α ∧ (r' : ℤ) = (r : ℤ) + t₁) ∧
              (v' = v.cyclicShift β ∧ (c' : ℤ) = (c : ℤ) + t₂) then
            blockSign u v * blockChoice A₁ B₁ v r c *
              star (blockSign u' v' * blockChoice A₂ B₂ v' r' c')
          else 0 := by
    intro α β t₁ t₂
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.aperiodicCrossCorr2D_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single (u.cyclicShift α)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [Finset.sum_eq_single (v.cyclicShift β)]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        have hsign_star : star (blockSign (u.cyclicShift α) (v.cyclicShift β)) =
            blockSign (u.cyclicShift α) (v.cyclicShift β) := by
          generalize u.cyclicShift α = a
          generalize v.cyclicShift β = b
          fin_cases a <;> fin_cases b <;> simp [blockSign]
        by_cases hc : (r' : ℤ) = (r : ℤ) + t₁ ∧ (c' : ℤ) = (c : ℤ) + t₂
        · simp only [hc, and_self, ↓reduceIte, star_mul']
          rw [hsign_star]
          ring
        · simp [hc]
      · intro v' _ hne
        refine Finset.sum_eq_zero fun c' _ ↦ ?_
        simp [hne]
      · intro hv
        exact absurd (Finset.mem_univ _) hv
    · intro u' _ hne
      refine Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun v' _ ↦
        Finset.sum_eq_zero fun c' _ ↦ ?_
      simp [hne]
    · intro hu
      exact absurd (Finset.mem_univ _) hu
  have hsum4 :
      Matrix.periodicCrossCorr2D (arrayBlockZCZLeft A₁ B₁) (arrayBlockZCZLeft A₂ B₂) τ₁ τ₂ =
        (∑ u : Fin 4, ∑ v : Fin 4,
          blockSign u v * blockSign (u.cyclicShift 0) (v.cyclicShift 0) *
            Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ v)
              (blockChoice A₂ B₂ (v.cyclicShift 0)) τ₁ τ₂) +
        (∑ u : Fin 4, ∑ v : Fin 4,
          blockSign u v * blockSign (u.cyclicShift δu) (v.cyclicShift 0) *
            Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ v)
              (blockChoice A₂ B₂ (v.cyclicShift 0)) δ₁ τ₂) +
        (∑ u : Fin 4, ∑ v : Fin 4,
          blockSign u v * blockSign (u.cyclicShift 0) (v.cyclicShift δv) *
            Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ v)
              (blockChoice A₂ B₂ (v.cyclicShift δv)) τ₁ δ₂) +
        (∑ u : Fin 4, ∑ v : Fin 4,
          blockSign u v * blockSign (u.cyclicShift δu) (v.cyclicShift δv) *
            Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ v)
              (blockChoice A₂ B₂ (v.cyclicShift δv)) δ₁ δ₂) := by
    rw [hblock_term 0 0 τ₁ τ₂, hblock_term δu 0 δ₁ τ₂,
      hblock_term 0 δv τ₁ δ₂, hblock_term δu δv δ₁ δ₂]
    rw [Matrix.periodicCrossCorr2D_apply]
    refine (Fintype.sum_equiv (blockIdxEquiv s₁).symm _
      (fun p ↦ ∑ j : Fin (4 * s₂),
        arrayBlockZCZLeft A₁ B₁ (blockIdxEquiv s₁ p) j *
          star (arrayBlockZCZLeft A₂ B₂ ((blockIdxEquiv s₁ p).cyclicShift τ₁)
            (j.cyclicShift τ₂)))
      fun i ↦ by simp).trans ?_
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine (Fintype.sum_equiv (blockIdxEquiv s₂).symm _
      (fun q ↦ arrayBlockZCZLeft A₁ B₁ (blockIdxEquiv s₁ (u, r)) (blockIdxEquiv s₂ q) *
        star (arrayBlockZCZLeft A₂ B₂ ((blockIdxEquiv s₁ (u, r)).cyclicShift τ₁)
          ((blockIdxEquiv s₂ q).cyclicShift τ₂)))
      fun j ↦ by simp).trans ?_
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ·   let i₀ := blockIdxEquiv s₁ (u, r)
        let j₀ := blockIdxEquiv s₂ (v, c)
        have hsingle :
            arrayBlockZCZLeft A₁ B₁ i₀ j₀ *
              star (arrayBlockZCZLeft A₂ B₂ (i₀.cyclicShift τ₁) (j₀.cyclicShift τ₂)) =
            ∑ u' : Fin 4, ∑ r' : Fin s₁, ∑ v' : Fin 4, ∑ c' : Fin s₂,
              if blockIdxEquiv s₁ (u', r') = i₀.cyclicShift τ₁ ∧
                  blockIdxEquiv s₂ (v', c') = j₀.cyclicShift τ₂ then
                blockSign u v * blockChoice A₁ B₁ v r c *
                  star (blockSign u' v' * blockChoice A₂ B₂ v' r' c')
              else 0 := by
          let p₁ := (blockIdxEquiv s₁).symm (i₀.cyclicShift τ₁)
          let p₂ := (blockIdxEquiv s₂).symm (j₀.cyclicShift τ₂)
          rw [Finset.sum_eq_single p₁.1]
          · rw [Finset.sum_eq_single p₁.2]
            · rw [Finset.sum_eq_single p₂.1]
              · rw [Finset.sum_eq_single p₂.2]
                · have hp₁ : blockIdxEquiv s₁ (p₁.1, p₁.2) = i₀.cyclicShift τ₁ :=
                    (blockIdxEquiv s₁).apply_symm_apply _
                  have hp₂ : blockIdxEquiv s₂ (p₂.1, p₂.2) = j₀.cyclicShift τ₂ :=
                    (blockIdxEquiv s₂).apply_symm_apply _
                  rw [ite_eq_left ⟨hp₁, hp₂⟩, ← hp₁, ← hp₂]
                  exact congrArg₂ (· * star ·)
                    (arrayBlockZCZLeft_block_eq A₁ B₁ u r v c)
                    (arrayBlockZCZLeft_block_eq A₂ B₂ p₁.1 p₁.2 p₂.1 p₂.2)
                · intro c' _ hne
                  have hnot : ¬ (blockIdxEquiv s₁ (p₁.1, p₁.2) = i₀.cyclicShift τ₁ ∧
                      blockIdxEquiv s₂ (p₂.1, c') = j₀.cyclicShift τ₂) := by
                    rintro ⟨_, h2⟩
                    have hinj := (blockIdxEquiv s₂).injective
                      (h2.trans ((blockIdxEquiv s₂).apply_symm_apply _).symm)
                    exact hne (congrArg Prod.snd hinj)
                  rw [ite_eq_right hnot]
                · intro hc'
                  exact absurd (Finset.mem_univ _) hc'
              · intro v' _ hne
                refine Finset.sum_eq_zero fun c' _ ↦ ?_
                have hnot : ¬ (blockIdxEquiv s₁ (p₁.1, p₁.2) = i₀.cyclicShift τ₁ ∧
                    blockIdxEquiv s₂ (v', c') = j₀.cyclicShift τ₂) := by
                  rintro ⟨_, h2⟩
                  have hinj := (blockIdxEquiv s₂).injective
                    (h2.trans ((blockIdxEquiv s₂).apply_symm_apply _).symm)
                  exact hne (congrArg Prod.fst hinj)
                rw [ite_eq_right hnot]
              · intro hv'
                exact absurd (Finset.mem_univ _) hv'
            · intro r' _ hne
              refine Finset.sum_eq_zero fun v' _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
              have hnot : ¬ (blockIdxEquiv s₁ (p₁.1, r') = i₀.cyclicShift τ₁ ∧
                  blockIdxEquiv s₂ (v', c') = j₀.cyclicShift τ₂) := by
                rintro ⟨h1, _⟩
                have hinj := (blockIdxEquiv s₁).injective
                  (h1.trans ((blockIdxEquiv s₁).apply_symm_apply _).symm)
                exact hne (congrArg Prod.snd hinj)
              rw [ite_eq_right hnot]
            · intro hr'
              exact absurd (Finset.mem_univ _) hr'
          · intro u' _ hne
            refine Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun v' _ ↦
              Finset.sum_eq_zero fun c' _ ↦ ?_
            have hnot : ¬ (blockIdxEquiv s₁ (u', r') = i₀.cyclicShift τ₁ ∧
                blockIdxEquiv s₂ (v', c') = j₀.cyclicShift τ₂) := by
              rintro ⟨h1, _⟩
              have hinj := (blockIdxEquiv s₁).injective
                (h1.trans ((blockIdxEquiv s₁).apply_symm_apply _).symm)
              exact hne (congrArg Prod.fst hinj)
            rw [ite_eq_right hnot]
          · intro hu'
            exact absurd (Finset.mem_univ _) hu'
        rw [hsingle, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v' _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        have hsh₁ := cyclicShift_blockIdx_iff u u' r r' h₁bounds.1 h₁bounds.2
        have hsh₂ := cyclicShift_blockIdx_iff v v' c c' h₂bounds.1 h₂bounds.2
        have hdisj_u : u.cyclicShift δu ≠ u := by
          apply cyclicShift_fin4_ne_self
          dsimp [δu]
          split_ifs <;> simp
        have hdisj_v : v.cyclicShift δv ≠ v := by
          apply cyclicShift_fin4_ne_self
          dsimp [δv]
          split_ifs <;> simp
        have h0u : u.cyclicShift 0 = u := Fin.cyclicShift_zero u
        have h0v : v.cyclicShift 0 = v := Fin.cyclicShift_zero v
        simp only [h0u, h0v]
        have hite_pos : ∀ {P : Prop} [Decidable P], P → ∀ (x : ℂ), (if P then x else 0) = x :=
          fun h _ ↦ ite_eq_left_of_eq_true _ _ (eq_true h)
        have hite_neg : ∀ {P : Prop} [Decidable P], ¬P → ∀ (x : ℂ), (if P then x else 0) = 0 :=
          fun h _ ↦ ite_eq_right_of_eq_false _ _ (eq_false h)
        by_cases hP₁ : u' = u ∧ (r' : ℤ) = (r : ℤ) + τ₁
        · have hP₂ : ¬ (u' = u.cyclicShift δu ∧ (r' : ℤ) = (r : ℤ) + δ₁) := fun h ↦
            hdisj_u (h.1.symm.trans hP₁.1)
          have hS₁ : blockIdxEquiv s₁ (u', r') = i₀.cyclicShift τ₁ := hsh₁.mpr (Or.inl hP₁)
          by_cases hQ₁ : v' = v ∧ (c' : ℤ) = (c : ℤ) + τ₂
          · have hQ₂ : ¬ (v' = v.cyclicShift δv ∧ (c' : ℤ) = (c : ℤ) + δ₂) := fun h ↦
              hdisj_v (h.1.symm.trans hQ₁.1)
            have hS₂ : blockIdxEquiv s₂ (v', c') = j₀.cyclicShift τ₂ := hsh₂.mpr (Or.inl hQ₁)
            rw [hite_pos ⟨hS₁, hS₂⟩, hite_pos ⟨hP₁, hQ₁⟩, hite_neg (fun h ↦ hP₂ h.1),
              hite_neg (fun h ↦ hQ₂ h.2), hite_neg (fun h ↦ hP₂ h.1)]
            ring
          · by_cases hQ₂ : v' = v.cyclicShift δv ∧ (c' : ℤ) = (c : ℤ) + δ₂
            · have hS₂ : blockIdxEquiv s₂ (v', c') = j₀.cyclicShift τ₂ := hsh₂.mpr (Or.inr hQ₂)
              rw [hite_pos ⟨hS₁, hS₂⟩, hite_neg (fun h ↦ hQ₁ h.2), hite_neg (fun h ↦ hP₂ h.1),
                hite_pos ⟨hP₁, hQ₂⟩, hite_neg (fun h ↦ hP₂ h.1)]
              ring
            · have hS₂ : ¬ (blockIdxEquiv s₂ (v', c') = j₀.cyclicShift τ₂) := fun h ↦
                (hsh₂.mp h).elim hQ₁ hQ₂
              rw [hite_neg (fun h ↦ hS₂ h.2), hite_neg (fun h ↦ hQ₁ h.2),
                hite_neg (fun h ↦ hP₂ h.1), hite_neg (fun h ↦ hQ₂ h.2),
                hite_neg (fun h ↦ hP₂ h.1)]
              ring
        · by_cases hP₂ : u' = u.cyclicShift δu ∧ (r' : ℤ) = (r : ℤ) + δ₁
          · have hS₁ : blockIdxEquiv s₁ (u', r') = i₀.cyclicShift τ₁ := hsh₁.mpr (Or.inr hP₂)
            by_cases hQ₁ : v' = v ∧ (c' : ℤ) = (c : ℤ) + τ₂
            · have hQ₂ : ¬ (v' = v.cyclicShift δv ∧ (c' : ℤ) = (c : ℤ) + δ₂) := fun h ↦
                hdisj_v (h.1.symm.trans hQ₁.1)
              have hS₂ : blockIdxEquiv s₂ (v', c') = j₀.cyclicShift τ₂ := hsh₂.mpr (Or.inl hQ₁)
              rw [hite_pos ⟨hS₁, hS₂⟩, hite_neg (fun h ↦ hP₁ h.1), hite_pos ⟨hP₂, hQ₁⟩,
                hite_neg (fun h ↦ hP₁ h.1), hite_neg (fun h ↦ hQ₂ h.2)]
              ring
            · by_cases hQ₂ : v' = v.cyclicShift δv ∧ (c' : ℤ) = (c : ℤ) + δ₂
              · have hS₂ : blockIdxEquiv s₂ (v', c') = j₀.cyclicShift τ₂ := hsh₂.mpr (Or.inr hQ₂)
                rw [hite_pos ⟨hS₁, hS₂⟩, hite_neg (fun h ↦ hP₁ h.1), hite_neg (fun h ↦ hQ₁ h.2),
                  hite_neg (fun h ↦ hP₁ h.1), hite_pos ⟨hP₂, hQ₂⟩]
                ring
              · have hS₂ : ¬ (blockIdxEquiv s₂ (v', c') = j₀.cyclicShift τ₂) := fun h ↦
                  (hsh₂.mp h).elim hQ₁ hQ₂
                rw [hite_neg (fun h ↦ hS₂ h.2), hite_neg (fun h ↦ hP₁ h.1),
                  hite_neg (fun h ↦ hQ₁ h.2), hite_neg (fun h ↦ hP₁ h.1),
                  hite_neg (fun h ↦ hQ₂ h.2)]
                ring
          · have hS₁ : ¬ (blockIdxEquiv s₁ (u', r') = i₀.cyclicShift τ₁) := fun h ↦
              (hsh₁.mp h).elim hP₁ hP₂
            rw [hite_neg (fun h ↦ hS₁ h.1), hite_neg (fun h ↦ hP₁ h.1), hite_neg (fun h ↦ hP₂ h.1),
              hite_neg (fun h ↦ hP₁ h.1), hite_neg (fun h ↦ hP₂ h.1)]
            ring
  have h0_mem : (0 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ) := by simp
  have hz1 :
      (∑ u : Fin 4, ∑ v : Fin 4,
        blockSign u v * blockSign (u.cyclicShift δu) (v.cyclicShift 0) *
          Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ v)
            (blockChoice A₂ B₂ (v.cyclicShift 0)) δ₁ τ₂) = 0 :=
    blockSign_blockChoice_sum_eq_zero A₁ B₁ A₂ B₂ δ₁ τ₂ hδu_mem h0_mem
      (fun h ↦ hδu_ne (congrArg Prod.fst h))
  have hz2 :
      (∑ u : Fin 4, ∑ v : Fin 4,
        blockSign u v * blockSign (u.cyclicShift 0) (v.cyclicShift δv) *
          Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ v)
            (blockChoice A₂ B₂ (v.cyclicShift δv)) τ₁ δ₂) = 0 :=
    blockSign_blockChoice_sum_eq_zero A₁ B₁ A₂ B₂ τ₁ δ₂ h0_mem hδv_mem
      (fun h ↦ hδv_ne (congrArg Prod.snd h))
  have hz3 :
      (∑ u : Fin 4, ∑ v : Fin 4,
        blockSign u v * blockSign (u.cyclicShift δu) (v.cyclicShift δv) *
          Matrix.aperiodicCrossCorr2D (blockChoice A₁ B₁ v)
            (blockChoice A₂ B₂ (v.cyclicShift δv)) δ₁ δ₂) = 0 :=
    blockSign_blockChoice_sum_eq_zero A₁ B₁ A₂ B₂ δ₁ δ₂ hδu_mem hδv_mem
      (fun h ↦ hδu_ne (congrArg Prod.fst h))
  rw [hsum4, hz1, hz2, hz3, add_zero, add_zero, add_zero]
  simp only [Fin.cyclicShift_zero]
  exact blockSign_blockChoice_diag A₁ B₁ A₂ B₂ τ₁ τ₂

/-- **Theorem 3** (`GCAP_Gu_Zhi_Avik_zhou.tex:624-626`): Let `(A, B)` be a Golay complementary
array pair of size `s₁ × s₂` (`s₁, s₂ ≥ 1`) and `(C, D)` be a Golay array mate of `(A, B)`.
Then the `(4 * s₁) × (4 * s₂)` array pair `(P, Q)` generated by Construction 3
(``) is a GCAP of size `(4 * s₁) × (4 * s₂)` with rectangular
periodic zero correlation zone `(s₁ + 1) × (s₂ + 1)`. -/
theorem isGolayComplementaryArrayPairRectZCZ_arrayBlockZCZ {s₁ s₂ : ℕ} [NeZero s₁] [NeZero s₂]
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D) :
    IsGolayComplementaryArrayPairRectZCZ (s₁ + 1) (s₂ + 1)
      (arrayBlockZCZLeft A B) (arrayBlockZCZRight C D) := by
  have hMate' := isGolayArrayMate_iff.mp hMate
  have hAB' := isGolayComplementaryArrayPair_iff.mp hMate'.1
  have hCD' := isGolayComplementaryArrayPair_iff.mp hMate'.2.1
  rw [isGolayComplementaryArrayPairRectZCZ_iff]
  refine ⟨isGolayComplementaryArrayPair_arrayBlockZCZ hMate,
    fun τ₁ τ₂ hτ₁ hτ₂ hne ↦ ?_, fun τ₁ τ₂ hτ₁ hτ₂ ↦ ?_⟩
  · push_cast at hτ₁ hτ₂
    rw [arrayBlockZCZRight_def, Matrix.periodicAutoCorr2D_apply, Matrix.periodicAutoCorr2D_apply,
      periodicCrossCorr2D_arrayBlockZCZLeft_of_zcz A B A B hτ₁ hτ₂,
      periodicCrossCorr2D_arrayBlockZCZLeft_of_zcz C D C D hτ₁ hτ₂]
    have hAB := hAB'.2.2 τ₁ τ₂ hne
    have hCD := hCD'.2.2 τ₁ τ₂ hne
    rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply] at hAB hCD
    refine ⟨?_, ?_⟩
    · linear_combination 8 * hAB
    · linear_combination 8 * hCD
  · push_cast at hτ₁ hτ₂
    rw [arrayBlockZCZRight_def,
      periodicCrossCorr2D_arrayBlockZCZLeft_of_zcz A B C D hτ₁ hτ₂]
    have hm := hMate'.2.2 τ₁ τ₂
    linear_combination 8 * hm

/-- Canonical-mate specialization of Theorem 3 (`GCAP_Gu_Zhi_Avik_zhou.tex:624-626`) using
`(C, D) = (overleftarrow{B^*}, -overleftarrow{A^*})`. -/
theorem isGolayComplementaryArrayPairRectZCZ_arrayBlockZCZ_reverseConj
    {s₁ s₂ : ℕ} [NeZero s₁] [NeZero s₂]
    {A B : Matrix (Fin s₁) (Fin s₂) ℂ} (hAB : IsGolayComplementaryArrayPair A B) :
    IsGolayComplementaryArrayPairRectZCZ (s₁ + 1) (s₂ + 1)
      (arrayBlockZCZLeft A B)
      (arrayBlockZCZRight (arrayReverseConj B) (-arrayReverseConj A)) :=
  isGolayComplementaryArrayPairRectZCZ_arrayBlockZCZ (isGolayArrayMate_reverseConj hAB)

/-- Square-zone (`s₁ = s₂ = s`) specialization of Theorem 3 yielding a `(4s × 4s, s + 1)`-GCAP. -/
theorem isGolayComplementaryArrayPairZCZ_arrayBlockZCZ_of_eq {s : ℕ} [NeZero s]
    {A B C D : Matrix (Fin s) (Fin s) ℂ} (hMate : IsGolayArrayMate A B C D) :
    IsGolayComplementaryArrayPairZCZ (s + 1)
      (arrayBlockZCZLeft A B) (arrayBlockZCZRight C D) := by
  rw [isGolayComplementaryArrayPairZCZ_def]
  exact isGolayComplementaryArrayPairRectZCZ_arrayBlockZCZ hMate

end TheoremThree

end Papers.arxiv_2108_05657
