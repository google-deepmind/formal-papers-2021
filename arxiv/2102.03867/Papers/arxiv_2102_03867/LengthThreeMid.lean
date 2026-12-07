module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey B. Remmel and
   Sittipong Thamrongpairoj, "Positional Marked Patterns in Permutations",
   arXiv:2102.03867 (v4), https://arxiv.org/abs/2102.03867 (DOI: 10.46298/dmtcs.7171).
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_03867.LengthThreeFirst

import Mathlib.Tactic.Ring

/-!
# Equivalence of `1\underline{2}3` and `1\underline{3}2`, and Two-Class Classification of `S_3^*`

Formalization of Section 3.3 (`\label{threetwo}`) and the Section 3 two-class classification of
`S_3^*` from Jeffrey B. Remmel and Sittipong Thamrongpairoj, *Positional Marked Patterns in
Permutations*, `arXiv:2102.03867v4` (`pmp.tex`, lines 299–309 and
780–1055).

## Main declarations

- **Refined generating polynomials**: `MarkedPattern.genPoly123At2ByOnePos`,
  `MarkedPattern.genPoly132At3ByOnePos`, `MarkedPattern.pmpGenPoly_pmp123At2`,
  `MarkedPattern.pmpGenPoly_pmp132At3`.
- **Lemmas 20–21 and Theorem 2 (`\label{threetwo}`)**:
  `MarkedPattern.genPoly123At2ByOnePos_rec` (Lemma 20, `\label{firstcase}`),
  `MarkedPattern.genPoly132At3ByOnePos_rec` (Lemma 21),
  `MarkedPattern.genPoly123At2ByOnePos_eq_genPoly132At3ByOnePos`,
  `MarkedPattern.isPmpWilfEquivalent_pmp123At2_pmp132At3`,
  `MarkedPattern.isPmpWilfEquivalent_pmp123At2_pmp132At2`.
- **Constructive bijection `θ` (Figures 5–6, `\label{bij2-1}`, `\label{bij2-2}`)**:
  `thetaMidEquiv`, `symm_zero_thetaMidEquiv`, `pmpCount_pmp132At3_thetaMidEquiv`, and concrete
  examples `thetaMidEquiv_fin3_132`, `thetaMidEquiv_fin4_2143`, `thetaMidEquiv_fin5_31542`.
- **Exact two-class classification of `S_3^*`**:
  `MarkedPattern.exists_isPmpWilfEquivalent_len3`,
  `MarkedPattern.not_isPmpWilfEquivalent_pmp123At1_pmp123At2`.

## Source correspondence

Corresponds to Section 3 (`pmp.tex` lines 299–309) and Section 3.3 (`pmp.tex` lines 780–1055),
including Lemma 20 (`\label{firstcase}`, `pmp.tex` line 802), Lemma 21 (`pmp.tex` line 840),
Theorem 2 (`\label{threetwo}`), and the recursive bijection `θ` (`pmp.tex` lines 886–1040,
Figures 5–6).

## Formalization notes

- **Section 3.3 worked example for `θ` (`pmp.tex` lines 1022–1039)**: After showing
  `θ(2143) = 2134` on line 1016, the third diagram and paragraph swap the preimage `2143` and
  image `2134` and conclude `θ(31245) = 31542`, whereas under the recursive definition of `θ`
  (lines 886–980, Figures 5–6 `\label{bij2-1}`, `\label{bij2-2}`) `θ(31245) = 31524 ≠ 31542`
  (`thetaMidEquiv_fin5_31245`) and `θ(31542) = 31245` (`thetaMidEquiv_fin5_31542`).
-/

public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

/-! ### 1. Zero-Insertion and Value-2 Deletion Lemmas for `1\underline{2}3` and `13\underline{2}` -/

section MidThreeMatchLemmas

private lemma insertZero_symm_one {n : ℕ} (w : Perm (Fin (n + 1))) (j : Fin (n + 2)) :
    (insertZero w j).symm 1 = j.succAbove (w.symm 0) :=
  insertZero_symm_succ w j 0

private lemma hasPmpMatch_pmp123At2_insertZero_self {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) :
    ¬ HasPmpMatch (insertZero w j) MarkedPattern.pmp123At2 j := by
  rw [hasPmpMatch_pmp123At2_iff]
  rintro ⟨i, _, _, _, hi, _⟩
  rw [insertZero_apply_self] at hi; exact Fin.not_lt_zero _ hi

private lemma hasPmpMatch_pmp132At3_insertZero_self {n : ℕ} (w : Perm (Fin n)) (j : Fin (n + 1)) :
    ¬ HasPmpMatch (insertZero w j) MarkedPattern.pmp132At3 j := by
  rw [hasPmpMatch_pmp132At3_iff]
  rintro ⟨i, _, _, _, hi, _⟩
  rw [insertZero_apply_self] at hi; exact Fin.not_lt_zero _ hi

private lemma hasPmpMatch_pmp123At2_insertZero_of_symm_zero_lt {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (h0 : (w.symm 0).val < j.val) (i : Fin (n + 1)) :
    HasPmpMatch (insertZero w j) MarkedPattern.pmp123At2 (j.succAbove i) ↔
      HasPmpMatch w MarkedPattern.pmp123At2 i := by
  rw [hasPmpMatch_pmp123At2_iff, hasPmpMatch_pmp123At2_iff]
  constructor
  · rintro ⟨a, k, hai, hik, hva, hvk⟩
    have hkj : k ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hvk; exact Fin.not_lt_zero _ (lt_trans hva hvk)
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
    have hik' : i < k' := Fin.succAbove_lt_succAbove_iff.mp hik
    simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hvk
    by_cases haj : a = j
    · subst a
      have hi_ge : j.val ≤ i.val := by
        have hj_lt_i : j < j.succAbove i := hai
        by_contra hlt
        have hcast : i.castSucc < j := Fin.lt_def.mpr (by simp; omega)
        rw [Fin.succAbove_of_castSucc_lt j i hcast] at hj_lt_i
        exact lt_asymm hcast hj_lt_i
      have h0i : w.symm 0 < i := Fin.lt_def.mpr (lt_of_lt_of_le h0 hi_ge)
      have hv0 : w (w.symm 0) < w i := by
        rw [Equiv.apply_symm_apply]
        exact Fin.pos_iff_ne_zero.mpr fun hwi ↦
          h0i.ne' (w.injective (hwi.trans (w.apply_symm_apply 0).symm))
      exact ⟨w.symm 0, k', h0i, hik', hv0, hvk⟩
    · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq haj
      simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hva
      exact ⟨a', k', Fin.succAbove_lt_succAbove_iff.mp hai, hik', hva, hvk⟩
  · rintro ⟨a', k', ha'i, hik', hva', hvk'⟩
    refine ⟨j.succAbove a', j.succAbove k', Fin.succAbove_lt_succAbove_iff.mpr ha'i,
      Fin.succAbove_lt_succAbove_iff.mpr hik', ?_, ?_⟩
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hva'
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hvk'

private lemma hasPmpMatch_pmp132At3_insertZero_of_symm_zero_lt {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (h0 : (w.symm 0).val < j.val) (i : Fin (n + 1)) :
    HasPmpMatch (insertZero w j) MarkedPattern.pmp132At3 (j.succAbove i) ↔
      HasPmpMatch w MarkedPattern.pmp132At3 i := by
  rw [hasPmpMatch_pmp132At3_iff, hasPmpMatch_pmp132At3_iff]
  constructor
  · rintro ⟨a, b, hab, hbi, hva, hvb⟩
    have hbj : b ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hvb; exact Fin.not_lt_zero _ (lt_trans hva hvb)
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbj
    have hbi' : b' < i := Fin.succAbove_lt_succAbove_iff.mp hbi
    simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hvb
    by_cases haj : a = j
    · subst a
      have hb_ge : j.val ≤ b'.val := by
        have hj_lt_b : j < j.succAbove b' := hab
        by_contra hlt
        have hcast : b'.castSucc < j := Fin.lt_def.mpr (by simp; omega)
        rw [Fin.succAbove_of_castSucc_lt j b' hcast] at hj_lt_b
        exact lt_asymm hcast hj_lt_b
      have h0b : w.symm 0 < b' := Fin.lt_def.mpr (lt_of_lt_of_le h0 hb_ge)
      have hv0 : w (w.symm 0) < w i := by
        rw [Equiv.apply_symm_apply]
        exact Fin.pos_iff_ne_zero.mpr fun hwi ↦
          (h0b.trans hbi').ne' (w.injective (hwi.trans (w.apply_symm_apply 0).symm))
      exact ⟨w.symm 0, b', h0b, hbi', hv0, hvb⟩
    · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq haj
      simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hva
      exact ⟨a', b', Fin.succAbove_lt_succAbove_iff.mp hab, hbi', hva, hvb⟩
  · rintro ⟨a', b', ha'b, hbi', hva', hvb'⟩
    refine ⟨j.succAbove a', j.succAbove b', Fin.succAbove_lt_succAbove_iff.mpr ha'b,
      Fin.succAbove_lt_succAbove_iff.mpr hbi', ?_, ?_⟩
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hva'
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hvb'

private lemma pmpCount_pmp123At2_insertZero_of_symm_zero_lt {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (h0 : (w.symm 0).val < j.val) :
    pmpCount (insertZero w j) MarkedPattern.pmp123At2 =
      pmpCount w MarkedPattern.pmp123At2 := by
  rw [pmpCount_def, pmpCount_def]
  refine (Finset.card_bij (fun i _ ↦ j.succAbove i) ?_
    (fun _ _ _ _ h ↦ j.succAbove_right_injective h) ?_).symm
  · intro i hi; rw [mem_pmpMatchSet_iff] at hi ⊢
    exact (hasPmpMatch_pmp123At2_insertZero_of_symm_zero_lt w j h0 i).mpr hi
  · intro x hx; rw [mem_pmpMatchSet_iff] at hx
    have hxj : x ≠ j := fun h ↦ hasPmpMatch_pmp123At2_insertZero_self w j (h ▸ hx)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
    exact ⟨i, (mem_pmpMatchSet_iff _ _ _).mpr
      ((hasPmpMatch_pmp123At2_insertZero_of_symm_zero_lt w j h0 i).mp hx), rfl⟩

private lemma pmpCount_pmp132At3_insertZero_of_symm_zero_lt {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (h0 : (w.symm 0).val < j.val) :
    pmpCount (insertZero w j) MarkedPattern.pmp132At3 =
      pmpCount w MarkedPattern.pmp132At3 := by
  rw [pmpCount_def, pmpCount_def]
  refine (Finset.card_bij (fun i _ ↦ j.succAbove i) ?_
    (fun _ _ _ _ h ↦ j.succAbove_right_injective h) ?_).symm
  · intro i hi; rw [mem_pmpMatchSet_iff] at hi ⊢
    exact (hasPmpMatch_pmp132At3_insertZero_of_symm_zero_lt w j h0 i).mpr hi
  · intro x hx; rw [mem_pmpMatchSet_iff] at hx
    have hxj : x ≠ j := fun h ↦ hasPmpMatch_pmp132At3_insertZero_self w j (h ▸ hx)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
    exact ⟨i, (mem_pmpMatchSet_iff _ _ _).mpr
      ((hasPmpMatch_pmp132At3_insertZero_of_symm_zero_lt w j h0 i).mp hx), rfl⟩

private lemma swap01_lt_right_iff {n : ℕ} (a b : Fin (n + 2)) (hb : 2 ≤ b.val) :
    Equiv.swap (0 : Fin (n + 2)) 1 a < Equiv.swap (0 : Fin (n + 2)) 1 b ↔ a < b := by
  have hb0 : b ≠ 0 := fun h ↦ by subst h; simp at hb
  have hb1 : b ≠ 1 := fun h ↦ by subst h; simp at hb
  rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]
  by_cases ha0 : a = 0
  · subst ha0; rw [Equiv.swap_apply_left]
    exact iff_of_true (Fin.lt_def.mpr (by change 1 < b.val; omega))
      (Fin.lt_def.mpr (by change 0 < b.val; omega))
  · by_cases ha1 : a = 1
    · subst ha1; rw [Equiv.swap_apply_right]
      exact iff_of_true (Fin.lt_def.mpr (by change 0 < b.val; omega))
        (Fin.lt_def.mpr (by change 1 < b.val; omega))
    · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]

private lemma swap01_lt_left_iff {n : ℕ} (a b : Fin (n + 2)) (ha : 2 ≤ a.val) :
    Equiv.swap (0 : Fin (n + 2)) 1 a < Equiv.swap (0 : Fin (n + 2)) 1 b ↔ a < b := by
  have ha0 : a ≠ 0 := fun h ↦ by subst h; simp at ha
  have ha1 : a ≠ 1 := fun h ↦ by subst h; simp at ha
  rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
  by_cases hb0 : b = 0
  · subst hb0; rw [Equiv.swap_apply_left]
    exact iff_of_false (not_lt_of_ge (Fin.le_def.mpr (by change 1 ≤ a.val; omega)))
      (not_lt_of_ge (Fin.le_def.mpr (by change 0 ≤ a.val; omega)))
  · by_cases hb1 : b = 1
    · subst hb1; rw [Equiv.swap_apply_right]
      exact iff_of_false (not_lt_of_ge (Fin.le_def.mpr (by change 0 ≤ a.val; omega)))
        (not_lt_of_ge (Fin.le_def.mpr (by change 1 ≤ a.val; omega)))
    · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]

private lemma two_le_of_ne_zero_one' {n : ℕ} {a : Fin (n + 2)} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    2 ≤ a.val := by
  have hv0 : a.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have hv1 : a.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
  omega

private lemma pmpCount_deleteOne_eq_gen {n : ℕ} (τ : MarkedPattern)
    (hswap : ∀ (σ : Perm (Fin (n + 2))), σ.symm 0 < σ.symm 1 →
      ∀ x ≠ σ.symm 1, HasPmpMatch (Equiv.swap (0 : Fin (n + 2)) 1 * σ) τ x ↔
        HasPmpMatch σ τ x)
    (hins : ∀ (w : Perm (Fin (n + 1))) (j : Fin (n + 2)),
      (w.symm 0).val < j.val → pmpCount (insertZero w j) τ = pmpCount w τ)
    (hself : ∀ (w : Perm (Fin (n + 1))) (j : Fin (n + 2)),
      ¬ HasPmpMatch (insertZero w j) τ j)
    (σ : Perm (Fin (n + 2))) (h01 : σ.symm 0 < σ.symm 1) :
    pmpCount σ τ = pmpCount (deleteZero (Equiv.swap (0 : Fin (n + 2)) 1 * σ)) τ +
      if HasPmpMatch σ τ (σ.symm 1) then 1 else 0 := by
  let sw : Perm (Fin (n + 2)) := Equiv.swap 0 1
  let σ' := sw * σ
  have hσ'_0 : σ'.symm 0 = σ.symm 1 := by apply σ'.injective; simp [σ', sw]
  have hσ'_1 : σ'.symm 1 = σ.symm 0 := by apply σ'.injective; simp [σ', sw]
  have hw0_eq : (σ'.symm 0).succAbove ((deleteZero σ').symm 0) = σ.symm 0 := by
    rw [succAbove_symm_zero_deleteZero_succ, hσ'_1]
  have hw0_lt : ((deleteZero σ').symm 0).val < (σ'.symm 0).val := by
    have h1 : (σ'.symm 0).succAbove ((deleteZero σ').symm 0) < σ'.symm 0 := by
      rw [hw0_eq, hσ'_0]; exact h01
    by_contra hge
    have hle : σ'.symm 0 ≤ ((deleteZero σ').symm 0).castSucc := Fin.le_def.mpr (by simp; omega)
    have hsucc : σ'.symm 0 ≤ (σ'.symm 0).succAbove ((deleteZero σ').symm 0) := by
      rw [Fin.succAbove_of_le_castSucc _ _ hle]; exact Fin.le_def.mpr (by simp; omega)
    exact not_lt_of_ge hsucc h1
  have hdel : pmpCount σ' τ = pmpCount (deleteZero σ') τ := by
    conv_lhs => rw [← insertZero_deleteZero σ']
    exact hins (deleteZero σ') (σ'.symm 0) hw0_lt
  rw [← hdel, pmpCount_def, pmpCount_def]
  have hnot : ¬ HasPmpMatch σ' τ (σ.symm 1) := by
    rw [← hσ'_0]; intro h; rw [← insertZero_deleteZero σ'] at h
    exact hself (deleteZero σ') (σ'.symm 0) h
  have herase : pmpMatchSet σ τ \ {σ.symm 1} = pmpMatchSet σ' τ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_pmpMatchSet_iff]
    exact ⟨fun ⟨hx, hne⟩ ↦ (hswap σ h01 x hne).mpr hx, fun hx ↦
      let hne : x ≠ σ.symm 1 := fun h ↦ hnot (h ▸ hx); ⟨(hswap σ h01 x hne).mp hx, hne⟩⟩
  split_ifs with hm
  · have hm' : σ.symm 1 ∈ pmpMatchSet σ τ := (mem_pmpMatchSet_iff _ _ _).mpr hm
    rw [← Finset.card_erase_add_one hm', ← Finset.sdiff_singleton_eq_erase, herase]
  · have hm' : σ.symm 1 ∉ pmpMatchSet σ τ := by rw [mem_pmpMatchSet_iff]; exact hm
    rw [← Finset.erase_eq_self.mpr hm', ← Finset.sdiff_singleton_eq_erase, herase, add_zero]

private lemma pmpCount_pmp123At2_deleteOne_eq {n : ℕ} (σ : Perm (Fin (n + 2)))
    (h01 : σ.symm 0 < σ.symm 1) :
    pmpCount σ MarkedPattern.pmp123At2 =
      pmpCount (deleteZero (Equiv.swap (0 : Fin (n + 2)) 1 * σ)) MarkedPattern.pmp123At2 +
        if HasPmpMatch σ MarkedPattern.pmp123At2 (σ.symm 1) then 1 else 0 := by
  refine pmpCount_deleteOne_eq_gen MarkedPattern.pmp123At2 (fun σ h01 x hx ↦ ?_)
    pmpCount_pmp123At2_insertZero_of_symm_zero_lt hasPmpMatch_pmp123At2_insertZero_self σ h01
  rw [hasPmpMatch_pmp123At2_iff, hasPmpMatch_pmp123At2_iff]
  by_cases hx0 : x = σ.symm 0
  · subst hx0; constructor
    · rintro ⟨a, _, ha0, _, ha, _⟩
      simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at ha
      have ha' : (Equiv.swap (0 : Fin (n + 2)) 1 (σ a)).val < 1 := ha
      have h0' : Equiv.swap (0 : Fin (n + 2)) 1 (σ a) = 0 := Fin.ext (Nat.lt_one_iff.mp ha')
      have hsa : σ a = 1 := (Equiv.swap (0 : Fin (n + 2)) 1).injective (by simp [h0'])
      exact absurd (((Equiv.eq_symm_apply σ).mpr hsa) ▸ ha0) h01.asymm
    · rintro ⟨a, _, _, _, ha, _⟩; rw [Equiv.apply_symm_apply] at ha
      exact absurd ha (Fin.not_lt_zero _)
  · have hxs0 : σ x ≠ 0 := fun h ↦ hx0 (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
    have hxs1 : σ x ≠ 1 := fun h ↦ hx (σ.injective (h.trans (σ.apply_symm_apply 1).symm))
    have hge2 : 2 ≤ (σ x).val := two_le_of_ne_zero_one' hxs0 hxs1
    refine exists₂_congr fun a k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    simp only [Equiv.Perm.mul_apply, swap01_lt_right_iff (σ a) (σ x) hge2,
      swap01_lt_left_iff (σ x) (σ k) hge2]

private lemma pmpCount_pmp132At3_deleteOne_eq {n : ℕ} (σ : Perm (Fin (n + 2)))
    (h01 : σ.symm 0 < σ.symm 1) :
    pmpCount σ MarkedPattern.pmp132At3 =
      pmpCount (deleteZero (Equiv.swap (0 : Fin (n + 2)) 1 * σ)) MarkedPattern.pmp132At3 +
        if HasPmpMatch σ MarkedPattern.pmp132At3 (σ.symm 1) then 1 else 0 := by
  refine pmpCount_deleteOne_eq_gen MarkedPattern.pmp132At3 (fun σ h01 x hx ↦ ?_)
    pmpCount_pmp132At3_insertZero_of_symm_zero_lt hasPmpMatch_pmp132At3_insertZero_self σ h01
  rw [hasPmpMatch_pmp132At3_iff, hasPmpMatch_pmp132At3_iff]
  by_cases hx0 : x = σ.symm 0
  · subst hx0; constructor
    · rintro ⟨a, b, hab, hbx, ha, _⟩
      simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at ha
      have ha' : (Equiv.swap (0 : Fin (n + 2)) 1 (σ a)).val < 1 := ha
      have h0' : Equiv.swap (0 : Fin (n + 2)) 1 (σ a) = 0 := Fin.ext (Nat.lt_one_iff.mp ha')
      have hsa : σ a = 1 := (Equiv.swap (0 : Fin (n + 2)) 1).injective (by simp [h0'])
      have hba := (Equiv.eq_symm_apply σ).mpr hsa
      exact absurd (hab.trans hbx) (by rw [hba]; exact h01.asymm)
    · rintro ⟨a, _, _, _, ha, _⟩; rw [Equiv.apply_symm_apply] at ha
      exact absurd ha (Fin.not_lt_zero _)
  · have hxs0 : σ x ≠ 0 := fun h ↦ hx0 (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
    have hxs1 : σ x ≠ 1 := fun h ↦ hx (σ.injective (h.trans (σ.apply_symm_apply 1).symm))
    have hge2 : 2 ≤ (σ x).val := two_le_of_ne_zero_one' hxs0 hxs1
    refine exists₂_congr fun a b ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    simp only [Equiv.Perm.mul_apply, swap01_lt_right_iff (σ a) (σ x) hge2,
      swap01_lt_left_iff (σ x) (σ b) hge2]

private lemma hasPmpMatch_pmp123At2_at_symm_one_iff {n : ℕ} (σ : Perm (Fin (n + 2)))
    (h01 : σ.symm 0 < σ.symm 1) :
    HasPmpMatch σ MarkedPattern.pmp123At2 (σ.symm 1) ↔ σ.symm 1 ≠ Fin.last (n + 1) := by
  rw [hasPmpMatch_pmp123At2_iff]
  constructor
  · rintro ⟨_, k, _, h1k, _⟩ hlast
    rw [hlast] at h1k; exact not_lt_of_ge (Fin.le_last k) h1k
  · intro hne
    have hlt : σ.symm 1 < Fin.last (n + 1) := lt_of_le_of_ne (Fin.le_last _) hne
    refine ⟨σ.symm 0, Fin.last (n + 1), h01, hlt, ?_, ?_⟩
    · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact Fin.zero_lt_one
    · rw [Equiv.apply_symm_apply]
      have h0' : σ (Fin.last (n + 1)) ≠ 0 := fun h ↦
        (h01.trans hlt).ne (σ.injective (h.trans (σ.apply_symm_apply 0).symm)).symm
      have h1' : σ (Fin.last (n + 1)) ≠ 1 := fun h ↦
        hlt.ne (σ.injective (h.trans (σ.apply_symm_apply 1).symm)).symm
      exact Fin.lt_def.mpr (two_le_of_ne_zero_one' h0' h1')

private lemma hasPmpMatch_pmp132At3_at_symm_one_iff {n : ℕ} (σ : Perm (Fin (n + 2)))
    (h01 : σ.symm 0 < σ.symm 1) :
    HasPmpMatch σ MarkedPattern.pmp132At3 (σ.symm 1) ↔
      (σ.symm 0).val + 1 < (σ.symm 1).val := by
  rw [hasPmpMatch_pmp132At3_iff]
  constructor
  · rintro ⟨i, j, hij, hj1, hvi, hvj⟩
    by_contra hle
    have hj_le : j.val ≤ (σ.symm 0).val := by
      have : j.val < (σ.symm 1).val := hj1; omega
    rcases eq_or_lt_of_le hj_le with hj0 | hj0
    · have hj_eq : j = σ.symm 0 := Fin.ext hj0
      simp only [hj_eq, Equiv.apply_symm_apply] at hvj
      exact Fin.not_lt_zero _ hvj
    · rw [Equiv.apply_symm_apply] at hvi
      have hvi0 : (σ i).val = 0 := by have : (σ i).val < 1 := hvi; omega
      have hi_eq : i = σ.symm 0 := σ.injective ((Fin.ext hvi0).trans (σ.apply_symm_apply 0).symm)
      have hij' : i.val < j.val := hij
      rw [hi_eq] at hij'; omega
  · intro hgap
    let j : Fin (n + 2) := ⟨(σ.symm 0).val + 1, by have := (σ.symm 1).isLt; omega⟩
    refine ⟨σ.symm 0, j, Fin.lt_def.mpr (by dsimp [j]; omega),
      Fin.lt_def.mpr (by dsimp [j]; exact hgap), ?_, ?_⟩
    · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact Fin.zero_lt_one
    · rw [Equiv.apply_symm_apply]
      have h0' : σ j ≠ 0 := fun h ↦ by
        have := congrArg Fin.val (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
        dsimp [j] at this; omega
      have h1' : σ j ≠ 1 := fun h ↦ by
        have := congrArg Fin.val (σ.injective (h.trans (σ.apply_symm_apply 1).symm))
        dsimp [j] at this; omega
      exact Fin.lt_def.mpr (two_le_of_ne_zero_one' h0' h1')

end MidThreeMatchLemmas

/-! ### 2. Refined Generating Polynomials, Recurrences, and Theorem 2 (`\label{threetwo}`) -/

namespace MarkedPattern

section SectionThreeThree

/-- Refined generating polynomial `P_{n, 1\underline{2}3, k}(x)` over `σ ∈ S_n` with `σ_k = 1`.
-/
noncomputable def genPoly123At2ByOnePos (n k : ℕ) : Polynomial ℕ :=
  ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter
      (fun σ ↦ ∃ h : 0 < n, (σ.symm ⟨0, h⟩).val + 1 = k),
    Polynomial.X ^ (pmpCount σ pmp123At2)

theorem genPoly123At2ByOnePos_def (n k : ℕ) :
    genPoly123At2ByOnePos n k =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter
          (fun σ ↦ ∃ h : 0 < n, (σ.symm ⟨0, h⟩).val + 1 = k),
        Polynomial.X ^ (pmpCount σ pmp123At2) := by rfl

theorem genPoly123At2ByOnePos_succ (n k : ℕ) :
    genPoly123At2ByOnePos (n + 1) k =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin (n + 1)))).filter
          (fun σ ↦ (σ.symm 0).val + 1 = k),
        Polynomial.X ^ (pmpCount σ pmp123At2) := by
  rw [genPoly123At2ByOnePos_def]
  exact Finset.sum_congr (by ext; simp [Nat.succ_pos n]) fun _ _ ↦ rfl

/-- Refined generating polynomial `P_{n, 13\underline{2}, k}(x)` over `σ ∈ S_n` with `σ_k = 1`.
-/
noncomputable def genPoly132At3ByOnePos (n k : ℕ) : Polynomial ℕ :=
  ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter
      (fun σ ↦ ∃ h : 0 < n, (σ.symm ⟨0, h⟩).val + 1 = k),
    Polynomial.X ^ (pmpCount σ pmp132At3)

theorem genPoly132At3ByOnePos_def (n k : ℕ) :
    genPoly132At3ByOnePos n k =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter
          (fun σ ↦ ∃ h : 0 < n, (σ.symm ⟨0, h⟩).val + 1 = k),
        Polynomial.X ^ (pmpCount σ pmp132At3) := by rfl

theorem genPoly132At3ByOnePos_succ (n k : ℕ) :
    genPoly132At3ByOnePos (n + 1) k =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin (n + 1)))).filter
          (fun σ ↦ (σ.symm 0).val + 1 = k),
        Polynomial.X ^ (pmpCount σ pmp132At3) := by
  rw [genPoly132At3ByOnePos_def]
  exact Finset.sum_congr (by ext; simp [Nat.succ_pos n]) fun _ _ ↦ rfl

private lemma genPoly123At2ByOnePos_eq_zero_of_lt {n k : ℕ} (hnk : n < k) :
    genPoly123At2ByOnePos n k = 0 := by
  rw [genPoly123At2ByOnePos_def]
  have hem : (Finset.univ : Finset (Perm (Fin n))).filter
      (fun σ ↦ ∃ h : 0 < n, (σ.symm ⟨0, h⟩).val + 1 = k) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro σ hσ; simp only [Finset.mem_filter] at hσ
    rcases hσ.2 with ⟨h, hk⟩; have := (σ.symm ⟨0, h⟩).isLt; omega
  rw [hem, Finset.sum_empty]

private lemma genPoly132At3ByOnePos_eq_zero_of_lt {n k : ℕ} (hnk : n < k) :
    genPoly132At3ByOnePos n k = 0 := by
  rw [genPoly132At3ByOnePos_def]
  have hem : (Finset.univ : Finset (Perm (Fin n))).filter
      (fun σ ↦ ∃ h : 0 < n, (σ.symm ⟨0, h⟩).val + 1 = k) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro σ hσ; simp only [Finset.mem_filter] at hσ
    rcases hσ.2 with ⟨h, hk⟩; have := (σ.symm ⟨0, h⟩).isLt; omega
  rw [hem, Finset.sum_empty]

/-- Decomposition `P_{n, 1\underline{2}3}(x) = ∑_{k=1}^n P_{n, 1\underline{2}3, k}(x)` for
`1 ≤ n`. -/
theorem pmpGenPoly_pmp123At2 (n : ℕ) (hn : 1 ≤ n) :
    pmp123At2.pmpGenPoly n = ∑ k ∈ Finset.Icc 1 n, genPoly123At2ByOnePos n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpart : (Finset.univ : Finset (Perm (Fin (m + 1)))) =
      (Finset.Icc 1 (m + 1)).biUnion
        (fun k ↦ Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦ (σ.symm 0).val + 1 = k)) := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      true_and, true_iff]
    exact ⟨(σ.symm 0).val + 1, ⟨Nat.succ_pos _, (σ.symm 0).isLt⟩, rfl⟩
  have hdisj : (Finset.Icc 1 (m + 1) : Set ℕ).PairwiseDisjoint
      (fun k ↦ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun σ ↦ (σ.symm 0).val + 1 = k)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint
      ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun σ ↦ (σ.symm 0).val + 1 = k₁))
      ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun σ ↦ (σ.symm 0).val + 1 = k₂))
    rw [Finset.disjoint_left]; intro σ h1 h2; simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [pmpGenPoly_def, hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ (genPoly123At2ByOnePos_succ m k).symm

/-- Decomposition `P_{n, 13\underline{2}}(x) = ∑_{k=1}^n P_{n, 13\underline{2}, k}(x)` for
`1 ≤ n`. -/
theorem pmpGenPoly_pmp132At3 (n : ℕ) (hn : 1 ≤ n) :
    pmp132At3.pmpGenPoly n = ∑ k ∈ Finset.Icc 1 n, genPoly132At3ByOnePos n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpart : (Finset.univ : Finset (Perm (Fin (m + 1)))) =
      (Finset.Icc 1 (m + 1)).biUnion
        (fun k ↦ Finset.univ.filter (fun σ : Perm (Fin (m + 1)) ↦ (σ.symm 0).val + 1 = k)) := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      true_and, true_iff]
    exact ⟨(σ.symm 0).val + 1, ⟨Nat.succ_pos _, (σ.symm 0).isLt⟩, rfl⟩
  have hdisj : (Finset.Icc 1 (m + 1) : Set ℕ).PairwiseDisjoint
      (fun k ↦ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun σ ↦ (σ.symm 0).val + 1 = k)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint
      ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun σ ↦ (σ.symm 0).val + 1 = k₁))
      ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun σ ↦ (σ.symm 0).val + 1 = k₂))
    rw [Finset.disjoint_left]; intro σ h1 h2; simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [pmpGenPoly_def, hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ (genPoly132At3ByOnePos_succ m k).symm

/-- For `2 ≤ n` and `1 ≤ k ≤ n`,
`P_{n, 1\underline{2}3, k}(x) = (∑_{ℓ=1}^{k-1} P_{n-1, 1\underline{2}3, ℓ}(x)) +`
`(x (n - k - 1) + 1) P_{n-1, 1\underline{2}3, k}(x)`. -/
theorem genPoly123At2ByOnePos_rec (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    genPoly123At2ByOnePos n k =
      (∑ ℓ ∈ Finset.Icc 1 (k - 1), genPoly123At2ByOnePos (n - 1) ℓ) +
        (Polynomial.X * ((n - k - 1 : ℕ) : Polynomial ℕ) + 1) *
          genPoly123At2ByOnePos (n - 1) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := rfl
  rw [hsub, genPoly123At2ByOnePos_succ]
  let S := (Finset.univ : Finset (Perm (Fin (m + 2)))).filter (fun σ ↦ (σ.symm 0).val + 1 = k)
  let S₁ := S.filter (fun σ ↦ (σ.symm 1).val + 1 ≤ k - 1)
  let S₂ := S.filter (fun σ ↦ k + 1 ≤ (σ.symm 1).val + 1 ∧ (σ.symm 1).val + 1 ≤ m + 1)
  let S₃ := S.filter (fun σ ↦ (σ.symm 1).val + 1 = m + 2)
  have hpart : S = S₁ ∪ S₂ ∪ S₃ := by
    ext σ; simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter]
    constructor
    · intro hS
      have hk0 : (σ.symm 0).val + 1 = k := (Finset.mem_filter.mp hS).2
      have hne : (σ.symm 1).val + 1 ≠ k := fun h ↦
        Fin.zero_ne_one (σ.symm.injective (Fin.ext (by omega))).symm
      have hlt := (σ.symm 1).isLt
      by_cases h1 : (σ.symm 1).val + 1 ≤ k - 1
      · exact Or.inl (Or.inl ⟨hS, h1⟩)
      · by_cases h3 : (σ.symm 1).val + 1 = m + 2
        · exact Or.inr ⟨hS, h3⟩
        · exact Or.inl (Or.inr ⟨hS, by omega, by omega⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun σ h12 h3 ↦ by
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  change ∑ σ ∈ S, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp123At2) = _
  rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]
  have hsum1 : ∑ σ ∈ S₁, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp123At2) =
      ∑ ℓ ∈ Finset.Icc 1 (k - 1), genPoly123At2ByOnePos (m + 1) ℓ := by
    let T₁ := (Finset.Icc 1 (k - 1)).biUnion (fun ℓ ↦
      (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ (w.symm 0).val + 1 = ℓ))
    have hT1_sum : ∑ w ∈ T₁, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp123At2) =
        ∑ ℓ ∈ Finset.Icc 1 (k - 1), genPoly123At2ByOnePos (m + 1) ℓ := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun ℓ _ ↦ (genPoly123At2ByOnePos_succ m ℓ).symm
      · intro ℓ₁ _ ℓ₂ _ hne
        change Disjoint ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter _)
          ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter _)
        rw [Finset.disjoint_left]; intro w hw1 hw2; simp only [Finset.mem_filter] at hw1 hw2
        exact hne (hw1.2.symm.trans hw2.2)
    rw [← hT1_sum]
    let j0 : Fin (m + 2) := ⟨k - 1, by omega⟩
    refine (Finset.sum_bij (fun w _ ↦ insertZero w j0) ?_ ?_ ?_ ?_).symm
    · intro w hw
      simp only [T₁, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw
      rcases hw with ⟨ℓ, ⟨_, hℓ2⟩, hw_ℓ⟩
      have h01 : (w.symm 0).castSucc < j0 := Fin.lt_def.mpr (by dsimp [j0]; omega)
      have hsymm1 : (insertZero w j0).symm 1 = (w.symm 0).castSucc := by
        change (insertZero w j0).symm (0 : Fin (m + 1)).succ = (w.symm 0).castSucc
        rw [insertZero_symm_succ]; exact Fin.succAbove_of_castSucc_lt _ _ h01
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [insertZero_symm_zero]; dsimp [j0]; omega, ?_⟩
      have hv : ((insertZero w j0).symm 1).val = (w.symm 0).val := by rw [hsymm1]; rfl
      omega
    · intro w₁ _ w₂ _ h
      have := congrArg deleteZero h; simpa only [deleteZero_insertZero] using this
    · intro σ hσ
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hsymm0 : σ.symm 0 = j0 := Fin.ext (by dsimp [j0]; omega)
      refine ⟨deleteZero σ, ?_, ?_⟩
      · have hw_ℓ : ((deleteZero σ).symm 0).val + 1 ≤ k - 1 := by
          have h1 := succAbove_symm_zero_deleteZero_succ σ
          have hlt' : ((deleteZero σ).symm 0).castSucc < σ.symm 0 := by
            by_contra hge
            have hle : σ.symm 0 ≤ ((deleteZero σ).symm 0).castSucc := not_lt.mp hge
            have hge1 : σ.symm 0 ≤ (σ.symm 0).succAbove ((deleteZero σ).symm 0) := by
              rw [Fin.succAbove_of_le_castSucc _ _ hle]
              exact Fin.le_def.mpr (by
                change (σ.symm 0).val ≤ ((deleteZero σ).symm 0).val + 1
                have : (σ.symm 0).val ≤ ((deleteZero σ).symm 0).val := hle; omega)
            rw [h1] at hge1; have : (σ.symm 0).val ≤ (σ.symm 1).val := hge1; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at h1
          have := congrArg Fin.val h1
          change ((deleteZero σ).symm 0).val = (σ.symm 1).val at this; omega
        simp only [T₁, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨((deleteZero σ).symm 0).val + 1, ⟨Nat.succ_pos _, hw_ℓ⟩, rfl⟩
      · conv_rhs => rw [← insertZero_deleteZero σ, hsymm0]
    · intro w hw
      simp only [T₁, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw
      rcases hw with ⟨ℓ, ⟨_, hℓ2⟩, hw_ℓ⟩
      rw [pmpCount_pmp123At2_insertZero_of_symm_zero_lt w j0 (by dsimp [j0]; omega)]
  have hsum2 : ∑ σ ∈ S₂, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp123At2) =
      Polynomial.X * ((m + 2 - k - 1 : ℕ) : Polynomial ℕ) * genPoly123At2ByOnePos (m + 1) k := by
    by_cases hkm : k ≤ m
    · rw [genPoly123At2ByOnePos_succ]
      let W₂ := (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ (w.symm 0).val + 1 = k)
      let J₂ := Finset.Icc (k + 1) (m + 1)
      have hcard : J₂.card = m + 2 - k - 1 := by dsimp [J₂]; rw [Nat.card_Icc]; omega
      have hprod : ∑ p ∈ J₂ ×ˢ W₂,
          (Polynomial.X : Polynomial ℕ) ^ (pmpCount p.2 pmp123At2 + 1) =
          Polynomial.X * ((m + 2 - k - 1 : ℕ) : Polynomial ℕ) *
            ∑ w ∈ W₂, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp123At2) := by
        rw [Finset.sum_product]
        simp_rw [Finset.sum_const, hcard, nsmul_eq_mul, pow_succ, ← Finset.sum_mul]
        ring
      rw [← hprod]
      refine (Finset.sum_bij (fun p hp ↦
          Equiv.swap (0 : Fin (m + 2)) 1 * insertZero p.2 ⟨p.1 - 1, by
            simp only [Finset.mem_product, J₂, Finset.mem_Icc] at hp; omega⟩) ?_ ?_ ?_ ?_).symm
      · rintro ⟨ℓ, w⟩ hp
        simp only [Finset.mem_product, J₂, W₂, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        let j : Fin (m + 2) := ⟨ℓ - 1, by omega⟩
        let σ := Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j
        have hσ1 : σ.symm 1 = j := by apply σ.injective; simp [σ]
        have hσ0 : σ.symm 0 = (w.symm 0).castSucc := by
          have hs0 : σ.symm 0 = (insertZero w j).symm 1 := by apply σ.injective; simp [σ]
          rw [hs0, insertZero_symm_one]
          exact Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [j]; omega))
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by rw [hσ0]; simp; omega, ?_⟩
        rw [hσ1]; dsimp [j]; omega
      · rintro ⟨ℓ₁, w₁⟩ hp₁ ⟨ℓ₂, w₂⟩ hp₂ h
        simp only [Finset.mem_product, J₂, Finset.mem_Icc] at hp₁ hp₂
        have h_ins := mul_left_cancel h
        have h0 := congrArg (fun p ↦ p.symm 0) h_ins
        simp only [insertZero_symm_zero] at h0
        have hℓ_eq : ℓ₁ = ℓ₂ := by have := congrArg Fin.val h0; dsimp at this; omega
        subst hℓ_eq
        have hw_eq : w₁ = w₂ := by
          have := congrArg deleteZero h_ins; simpa only [deleteZero_insertZero] using this
        subst hw_eq; rfl
      · intro σ hσ
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have h01 : σ.symm 0 < σ.symm 1 := Fin.lt_def.mpr (by omega)
        let w := deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ)
        have hσ'_0 : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 = σ.symm 1 := by
          apply (Equiv.swap (0 : Fin (m + 2)) 1 * σ).injective; simp
        have hσ'_1 : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 1 = σ.symm 0 := by
          apply (Equiv.swap (0 : Fin (m + 2)) 1 * σ).injective; simp
        have hw0 : (w.symm 0).val + 1 = k := by
          have hw_eq := succAbove_symm_zero_deleteZero_succ (Equiv.swap (0 : Fin (m + 2)) 1 * σ)
          rw [hσ'_1] at hw_eq
          have hlt' : (w.symm 0).castSucc < (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 := by
            by_contra hge
            have hle := not_lt.mp hge
            have h1 : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 ≤
                ((Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0).succAbove (w.symm 0) := by
              rw [Fin.succAbove_of_le_castSucc _ _ hle]
              exact Fin.le_def.mpr (by
                change ((Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0).val ≤ (w.symm 0).val + 1
                have : ((Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0).val ≤ (w.symm 0).val := hle
                omega)
            rw [hw_eq, hσ'_0] at h1; exact not_lt_of_ge h1 h01
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hw_eq
          have hval := congrArg Fin.val hw_eq
          change (w.symm 0).val = (σ.symm 0).val at hval; omega
        refine ⟨((σ.symm 1).val + 1, w), ?_, ?_⟩
        · simp only [Finset.mem_product, J₂, W₂, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨hσ.2, hw0⟩
        · have hins : insertZero w ⟨(σ.symm 1).val + 1 - 1, by omega⟩ =
              Equiv.swap (0 : Fin (m + 2)) 1 * σ := by
            have heq : (⟨(σ.symm 1).val + 1 - 1, by omega⟩ : Fin (m + 2)) = σ.symm 1 :=
              Fin.ext (by simp)
            rw [heq, ← hσ'_0, insertZero_deleteZero]
          rw [hins, ← mul_assoc, Equiv.swap_mul_self, one_mul]
      · rintro ⟨ℓ, w⟩ hp
        simp only [Finset.mem_product, J₂, W₂, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        let j : Fin (m + 2) := ⟨ℓ - 1, by omega⟩
        let σ := Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j
        have hσ1 : σ.symm 1 = j := by apply σ.injective; simp [σ]
        have hσ0 : σ.symm 0 = (w.symm 0).castSucc := by
          have hs0 : σ.symm 0 = (insertZero w j).symm 1 := by apply σ.injective; simp [σ]
          rw [hs0, insertZero_symm_one]
          exact Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [j]; omega))
        have h01 : σ.symm 0 < σ.symm 1 := Fin.lt_def.mpr (by rw [hσ0, hσ1]; dsimp [j]; omega)
        have hne : σ.symm 1 ≠ Fin.last (m + 1) := fun h ↦ by
          have := congrArg Fin.val h; rw [hσ1] at this; dsimp [j] at this; omega
        have hmatch := (hasPmpMatch_pmp123At2_at_symm_one_iff σ h01).mpr hne
        have hdel := pmpCount_pmp123At2_deleteOne_eq σ h01
        simp only [hmatch, ite_true] at hdel
        have hσ_del : deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ) = w := by
          have hsw : Equiv.swap (0 : Fin (m + 2)) 1 * σ = insertZero w j := by
            simp only [σ, ← mul_assoc, Equiv.swap_mul_self, one_mul]
          rw [hsw, deleteZero_insertZero]
        rw [hdel, hσ_del]
    · have hS2_empty : S₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ; simp only [S₂, S, Finset.mem_filter] at hσ; omega
      have hzero : m + 2 - k - 1 = 0 := by omega
      rw [hS2_empty, Finset.sum_empty, hzero, Nat.cast_zero, mul_zero, zero_mul]
  have hsum3 : ∑ σ ∈ S₃, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp123At2) =
      genPoly123At2ByOnePos (m + 1) k := by
    by_cases hkm : k ≤ m + 1
    · rw [genPoly123At2ByOnePos_succ]
      refine (Finset.sum_bij (fun w _ ↦
          Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w (Fin.last (m + 1))) ?_ ?_ ?_ ?_).symm
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        let σ := Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w (Fin.last (m + 1))
        have hσ1 : σ.symm 1 = Fin.last (m + 1) := by apply σ.injective; simp [σ]
        have hσ0 : σ.symm 0 = (w.symm 0).castSucc := by
          have hs0 : σ.symm 0 = (insertZero w (Fin.last (m + 1))).symm 1 := by
            apply σ.injective; simp [σ]
          rw [hs0, insertZero_symm_one]; simp
        simp only [S₃, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [hσ0]; simp; omega, by rw [hσ1]; simp⟩
      · intro w₁ _ w₂ _ h
        have := congrArg deleteZero (mul_left_cancel h)
        simpa only [deleteZero_insertZero] using this
      · intro σ hσ
        simp only [S₃, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hσ'_0 : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 = Fin.last (m + 1) := by
          apply (Equiv.swap (0 : Fin (m + 2)) 1 * σ).injective
          have h1 : Fin.last (m + 1) = σ.symm 1 := Fin.ext (by simp; omega)
          simp [h1]
        have hσ'_1 : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 1 = σ.symm 0 := by
          apply (Equiv.swap (0 : Fin (m + 2)) 1 * σ).injective; simp
        let w := deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ)
        have hw_eq := succAbove_symm_zero_deleteZero_succ (Equiv.swap (0 : Fin (m + 2)) 1 * σ)
        rw [hσ'_0, hσ'_1, Fin.succAbove_last] at hw_eq
        refine ⟨w, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hval := congrArg Fin.val hw_eq
          change (w.symm 0).val = (σ.symm 0).val at hval; omega
        · have hins : insertZero w (Fin.last (m + 1)) =
              Equiv.swap (0 : Fin (m + 2)) 1 * σ := by
            rw [← hσ'_0, insertZero_deleteZero]
          rw [hins, ← mul_assoc, Equiv.swap_mul_self, one_mul]
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        let σ := Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w (Fin.last (m + 1))
        have hσ1 : σ.symm 1 = Fin.last (m + 1) := by apply σ.injective; simp [σ]
        have hσ0 : σ.symm 0 = (w.symm 0).castSucc := by
          have hs0 : σ.symm 0 = (insertZero w (Fin.last (m + 1))).symm 1 := by
            apply σ.injective; simp [σ]
          rw [hs0, insertZero_symm_one]; simp
        have h01 : σ.symm 0 < σ.symm 1 := by rw [hσ0, hσ1]; exact Fin.castSucc_lt_last _
        have hnot : ¬ HasPmpMatch σ MarkedPattern.pmp123At2 (σ.symm 1) := by
          rw [hasPmpMatch_pmp123At2_at_symm_one_iff σ h01]; push Not; exact hσ1
        have hdel := pmpCount_pmp123At2_deleteOne_eq σ h01
        simp only [hnot, ite_false, add_zero] at hdel
        have hσ_del : deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ) = w := by
          have hsw : Equiv.swap (0 : Fin (m + 2)) 1 * σ = insertZero w (Fin.last (m + 1)) := by
            simp only [σ, ← mul_assoc, Equiv.swap_mul_self, one_mul]
          rw [hsw, deleteZero_insertZero]
        rw [hdel, hσ_del]
    · have hS3_empty : S₃ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ; simp only [S₃, S, Finset.mem_filter] at hσ
        have hne : (σ.symm 0).val ≠ (σ.symm 1).val :=
          fun h ↦ Fin.zero_ne_one (σ.symm.injective (Fin.ext h))
        have := (σ.symm 0).isLt; omega
      rw [hS3_empty, Finset.sum_empty, genPoly123At2ByOnePos_eq_zero_of_lt (by omega)]
  rw [hsum1, hsum2, hsum3]
  ring

/-- For `2 ≤ n` and `1 ≤ k ≤ n`,
`P_{n, 13\underline{2}, k}(x) = (∑_{ℓ=1}^{k-1} P_{n-1, 13\underline{2}, ℓ}(x)) +`
`(x (n - k - 1) + 1) P_{n-1, 13\underline{2}, k}(x)`. -/
theorem genPoly132At3ByOnePos_rec (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    genPoly132At3ByOnePos n k =
      (∑ ℓ ∈ Finset.Icc 1 (k - 1), genPoly132At3ByOnePos (n - 1) ℓ) +
        (Polynomial.X * ((n - k - 1 : ℕ) : Polynomial ℕ) + 1) *
          genPoly132At3ByOnePos (n - 1) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := rfl
  rw [hsub, genPoly132At3ByOnePos_succ]
  let S := (Finset.univ : Finset (Perm (Fin (m + 2)))).filter (fun σ ↦ (σ.symm 0).val + 1 = k)
  let S₁ := S.filter (fun σ ↦ (σ.symm 1).val + 1 ≤ k - 1)
  let S₂ := S.filter (fun σ ↦ k + 2 ≤ (σ.symm 1).val + 1)
  let S₃ := S.filter (fun σ ↦ (σ.symm 1).val + 1 = k + 1)
  have hpart : S = S₁ ∪ S₂ ∪ S₃ := by
    ext σ; simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter]
    constructor
    · intro hS
      have hk0 : (σ.symm 0).val + 1 = k := (Finset.mem_filter.mp hS).2
      have hne : (σ.symm 1).val + 1 ≠ k := fun h ↦
        Fin.zero_ne_one (σ.symm.injective (Fin.ext (by omega))).symm
      by_cases h1 : (σ.symm 1).val + 1 ≤ k - 1
      · exact Or.inl (Or.inl ⟨hS, h1⟩)
      · by_cases h3 : (σ.symm 1).val + 1 = k + 1
        · exact Or.inr ⟨hS, h3⟩
        · exact Or.inl (Or.inr ⟨hS, by omega⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun σ h12 h3 ↦ by
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  change ∑ σ ∈ S, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp132At3) = _
  rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]
  have hsum1 : ∑ σ ∈ S₁, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp132At3) =
      ∑ ℓ ∈ Finset.Icc 1 (k - 1), genPoly132At3ByOnePos (m + 1) ℓ := by
    let T₁ := (Finset.Icc 1 (k - 1)).biUnion (fun ℓ ↦
      (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ (w.symm 0).val + 1 = ℓ))
    have hT1_sum : ∑ w ∈ T₁, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp132At3) =
        ∑ ℓ ∈ Finset.Icc 1 (k - 1), genPoly132At3ByOnePos (m + 1) ℓ := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun ℓ _ ↦ (genPoly132At3ByOnePos_succ m ℓ).symm
      · intro ℓ₁ _ ℓ₂ _ hne
        change Disjoint ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter _)
          ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter _)
        rw [Finset.disjoint_left]; intro w hw1 hw2; simp only [Finset.mem_filter] at hw1 hw2
        exact hne (hw1.2.symm.trans hw2.2)
    rw [← hT1_sum]
    let j0 : Fin (m + 2) := ⟨k - 1, by omega⟩
    refine (Finset.sum_bij (fun w _ ↦ insertZero w j0) ?_ ?_ ?_ ?_).symm
    · intro w hw
      simp only [T₁, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw
      rcases hw with ⟨ℓ, ⟨_, hℓ2⟩, hw_ℓ⟩
      have h01 : (w.symm 0).castSucc < j0 := Fin.lt_def.mpr (by dsimp [j0]; omega)
      have hsymm1 : (insertZero w j0).symm 1 = (w.symm 0).castSucc := by
        change (insertZero w j0).symm (0 : Fin (m + 1)).succ = (w.symm 0).castSucc
        rw [insertZero_symm_succ]; exact Fin.succAbove_of_castSucc_lt _ _ h01
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [insertZero_symm_zero]; dsimp [j0]; omega, ?_⟩
      have hv : ((insertZero w j0).symm 1).val = (w.symm 0).val := by rw [hsymm1]; rfl
      omega
    · intro w₁ _ w₂ _ h
      have := congrArg deleteZero h; simpa only [deleteZero_insertZero] using this
    · intro σ hσ
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hsymm0 : σ.symm 0 = j0 := Fin.ext (by dsimp [j0]; omega)
      refine ⟨deleteZero σ, ?_, ?_⟩
      · have hw_ℓ : ((deleteZero σ).symm 0).val + 1 ≤ k - 1 := by
          have h1 := succAbove_symm_zero_deleteZero_succ σ
          have hlt' : ((deleteZero σ).symm 0).castSucc < σ.symm 0 := by
            by_contra hge
            have hle := not_lt.mp hge
            have hge1 : σ.symm 0 ≤ (σ.symm 0).succAbove ((deleteZero σ).symm 0) := by
              rw [Fin.succAbove_of_le_castSucc _ _ hle]
              exact Fin.le_def.mpr (by
                change (σ.symm 0).val ≤ ((deleteZero σ).symm 0).val + 1
                have : (σ.symm 0).val ≤ ((deleteZero σ).symm 0).val := hle; omega)
            rw [h1] at hge1; have : (σ.symm 0).val ≤ (σ.symm 1).val := hge1; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at h1
          have := congrArg Fin.val h1
          change ((deleteZero σ).symm 0).val = (σ.symm 1).val at this; omega
        simp only [T₁, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨((deleteZero σ).symm 0).val + 1, ⟨Nat.succ_pos _, hw_ℓ⟩, rfl⟩
      · conv_rhs => rw [← insertZero_deleteZero σ, hsymm0]
    · intro w hw
      simp only [T₁, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw
      rcases hw with ⟨ℓ, ⟨_, hℓ2⟩, hw_ℓ⟩
      rw [pmpCount_pmp132At3_insertZero_of_symm_zero_lt w j0 (by dsimp [j0]; omega)]
  have hsum2 : ∑ σ ∈ S₂, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp132At3) =
      Polynomial.X * ((m + 2 - k - 1 : ℕ) : Polynomial ℕ) * genPoly132At3ByOnePos (m + 1) k := by
    by_cases hkm : k ≤ m
    · rw [genPoly132At3ByOnePos_succ]
      let W₂ := (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ (w.symm 0).val + 1 = k)
      let J₂ := Finset.Icc (k + 2) (m + 2)
      have hcard : J₂.card = m + 2 - k - 1 := by dsimp [J₂]; rw [Nat.card_Icc]; omega
      have hprod : ∑ p ∈ J₂ ×ˢ W₂,
          (Polynomial.X : Polynomial ℕ) ^ (pmpCount p.2 pmp132At3 + 1) =
          Polynomial.X * ((m + 2 - k - 1 : ℕ) : Polynomial ℕ) *
            ∑ w ∈ W₂, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp132At3) := by
        rw [Finset.sum_product]
        simp_rw [Finset.sum_const, hcard, nsmul_eq_mul, pow_succ, ← Finset.sum_mul]
        ring
      rw [← hprod]
      refine (Finset.sum_bij (fun p hp ↦
          Equiv.swap (0 : Fin (m + 2)) 1 * insertZero p.2 ⟨p.1 - 1, by
            simp only [Finset.mem_product, J₂, Finset.mem_Icc] at hp; omega⟩) ?_ ?_ ?_ ?_).symm
      · rintro ⟨ℓ, w⟩ hp
        simp only [Finset.mem_product, J₂, W₂, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        let j : Fin (m + 2) := ⟨ℓ - 1, by omega⟩
        let σ := Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j
        have hσ1 : σ.symm 1 = j := by apply σ.injective; simp [σ]
        have hσ0 : σ.symm 0 = (w.symm 0).castSucc := by
          have hs0 : σ.symm 0 = (insertZero w j).symm 1 := by apply σ.injective; simp [σ]
          rw [hs0, insertZero_symm_one]
          exact Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [j]; omega))
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by rw [hσ0]; simp; omega, ?_⟩
        rw [hσ1]; dsimp [j]; omega
      · rintro ⟨ℓ₁, w₁⟩ hp₁ ⟨ℓ₂, w₂⟩ hp₂ h
        simp only [Finset.mem_product, J₂, Finset.mem_Icc] at hp₁ hp₂
        have h_ins := mul_left_cancel h
        have h0 := congrArg (fun p ↦ p.symm 0) h_ins
        simp only [insertZero_symm_zero] at h0
        have hℓ_eq : ℓ₁ = ℓ₂ := by have := congrArg Fin.val h0; dsimp at this; omega
        subst hℓ_eq
        have hw_eq : w₁ = w₂ := by
          have := congrArg deleteZero h_ins; simpa only [deleteZero_insertZero] using this
        subst hw_eq; rfl
      · intro σ hσ
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have h01 : σ.symm 0 < σ.symm 1 := Fin.lt_def.mpr (by omega)
        let w := deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ)
        have hσ'_0 : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 = σ.symm 1 := by
          apply (Equiv.swap (0 : Fin (m + 2)) 1 * σ).injective; simp
        have hσ'_1 : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 1 = σ.symm 0 := by
          apply (Equiv.swap (0 : Fin (m + 2)) 1 * σ).injective; simp
        have hw0 : (w.symm 0).val + 1 = k := by
          have hw_eq := succAbove_symm_zero_deleteZero_succ (Equiv.swap (0 : Fin (m + 2)) 1 * σ)
          rw [hσ'_1] at hw_eq
          have hlt' : (w.symm 0).castSucc < (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 := by
            by_contra hge
            have hle := not_lt.mp hge
            have h1 : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 ≤
                ((Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0).succAbove (w.symm 0) := by
              rw [Fin.succAbove_of_le_castSucc _ _ hle]
              exact Fin.le_def.mpr (by
                change ((Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0).val ≤ (w.symm 0).val + 1
                have : ((Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0).val ≤ (w.symm 0).val := hle
                omega)
            rw [hw_eq, hσ'_0] at h1; exact not_lt_of_ge h1 h01
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hw_eq
          have hval := congrArg Fin.val hw_eq
          change (w.symm 0).val = (σ.symm 0).val at hval; omega
        refine ⟨((σ.symm 1).val + 1, w), ?_, ?_⟩
        · simp only [Finset.mem_product, J₂, W₂, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨⟨hσ.2, (σ.symm 1).isLt⟩, hw0⟩
        · have hins : insertZero w ⟨(σ.symm 1).val + 1 - 1, by omega⟩ =
              Equiv.swap (0 : Fin (m + 2)) 1 * σ := by
            have heq : (⟨(σ.symm 1).val + 1 - 1, by omega⟩ : Fin (m + 2)) = σ.symm 1 :=
              Fin.ext (by simp)
            rw [heq, ← hσ'_0, insertZero_deleteZero]
          rw [hins, ← mul_assoc, Equiv.swap_mul_self, one_mul]
      · rintro ⟨ℓ, w⟩ hp
        simp only [Finset.mem_product, J₂, W₂, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        let j : Fin (m + 2) := ⟨ℓ - 1, by omega⟩
        let σ := Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j
        have hσ1 : σ.symm 1 = j := by apply σ.injective; simp [σ]
        have hσ0 : σ.symm 0 = (w.symm 0).castSucc := by
          have hs0 : σ.symm 0 = (insertZero w j).symm 1 := by apply σ.injective; simp [σ]
          rw [hs0, insertZero_symm_one]
          exact Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [j]; omega))
        have h01 : σ.symm 0 < σ.symm 1 := Fin.lt_def.mpr (by rw [hσ0, hσ1]; dsimp [j]; omega)
        have hgap : (σ.symm 0).val + 1 < (σ.symm 1).val := by
          rw [hσ0, hσ1]; dsimp [j]; omega
        have hmatch := (hasPmpMatch_pmp132At3_at_symm_one_iff σ h01).mpr hgap
        have hdel := pmpCount_pmp132At3_deleteOne_eq σ h01
        simp only [hmatch, ite_true] at hdel
        have hσ_del : deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ) = w := by
          have hsw : Equiv.swap (0 : Fin (m + 2)) 1 * σ = insertZero w j := by
            simp only [σ, ← mul_assoc, Equiv.swap_mul_self, one_mul]
          rw [hsw, deleteZero_insertZero]
        rw [hdel, hσ_del]
    · have hS2_empty : S₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ; simp only [S₂, S, Finset.mem_filter] at hσ
        have := (σ.symm 1).isLt; omega
      have hzero : m + 2 - k - 1 = 0 := by omega
      rw [hS2_empty, Finset.sum_empty, hzero, Nat.cast_zero, mul_zero, zero_mul]
  have hsum3 : ∑ σ ∈ S₃, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp132At3) =
      genPoly132At3ByOnePos (m + 1) k := by
    by_cases hkm : k ≤ m + 1
    · rw [genPoly132At3ByOnePos_succ]
      let j0 : Fin (m + 2) := ⟨k, by omega⟩
      refine (Finset.sum_bij (fun w _ ↦
          Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j0) ?_ ?_ ?_ ?_).symm
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        let σ := Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j0
        have hσ1 : σ.symm 1 = j0 := by apply σ.injective; simp [σ]
        have hσ0 : σ.symm 0 = (w.symm 0).castSucc := by
          have hs0 : σ.symm 0 = (insertZero w j0).symm 1 := by apply σ.injective; simp [σ]
          rw [hs0, insertZero_symm_one]
          exact Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [j0]; omega))
        simp only [S₃, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [hσ0]; simp; omega, by rw [hσ1]⟩
      · intro w₁ _ w₂ _ h
        have := congrArg deleteZero (mul_left_cancel h)
        simpa only [deleteZero_insertZero] using this
      · intro σ hσ
        simp only [S₃, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hσ'_0 : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 = j0 := by
          apply (Equiv.swap (0 : Fin (m + 2)) 1 * σ).injective
          have h1 : j0 = σ.symm 1 := Fin.ext (by dsimp [j0]; omega)
          simp [h1]
        have hσ'_1 : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 1 = σ.symm 0 := by
          apply (Equiv.swap (0 : Fin (m + 2)) 1 * σ).injective; simp
        let w := deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ)
        have hw_eq := succAbove_symm_zero_deleteZero_succ (Equiv.swap (0 : Fin (m + 2)) 1 * σ)
        rw [hσ'_0, hσ'_1] at hw_eq
        have hlt' : (w.symm 0).castSucc < j0 := by
          by_contra hge
          have hle := not_lt.mp hge
          have h1 : j0 ≤ j0.succAbove (w.symm 0) := by
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            exact Fin.le_def.mpr (by
              change j0.val ≤ (w.symm 0).val + 1; have : j0.val ≤ (w.symm 0).val := hle; omega)
          rw [hw_eq] at h1; have : j0.val ≤ (σ.symm 0).val := h1; dsimp [j0] at this; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hw_eq
        refine ⟨w, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hval := congrArg Fin.val hw_eq
          change (w.symm 0).val = (σ.symm 0).val at hval; omega
        · have hins : insertZero w j0 = Equiv.swap (0 : Fin (m + 2)) 1 * σ := by
            rw [← hσ'_0, insertZero_deleteZero]
          rw [hins, ← mul_assoc, Equiv.swap_mul_self, one_mul]
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        let σ := Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j0
        have hσ1 : σ.symm 1 = j0 := by apply σ.injective; simp [σ]
        have hσ0 : σ.symm 0 = (w.symm 0).castSucc := by
          have hs0 : σ.symm 0 = (insertZero w j0).symm 1 := by apply σ.injective; simp [σ]
          rw [hs0, insertZero_symm_one]
          exact Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [j0]; omega))
        have h01 : σ.symm 0 < σ.symm 1 := Fin.lt_def.mpr (by rw [hσ0, hσ1]; dsimp [j0]; omega)
        have hnot : ¬ HasPmpMatch σ MarkedPattern.pmp132At3 (σ.symm 1) := by
          rw [hasPmpMatch_pmp132At3_at_symm_one_iff σ h01, hσ0, hσ1]; dsimp [j0]; omega
        have hdel := pmpCount_pmp132At3_deleteOne_eq σ h01
        simp only [hnot, ite_false, add_zero] at hdel
        have hσ_del : deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ) = w := by
          have hsw : Equiv.swap (0 : Fin (m + 2)) 1 * σ = insertZero w j0 := by
            simp only [σ, ← mul_assoc, Equiv.swap_mul_self, one_mul]
          rw [hsw, deleteZero_insertZero]
        rw [hdel, hσ_del]
    · have hS3_empty : S₃ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ; simp only [S₃, S, Finset.mem_filter] at hσ
        have := (σ.symm 1).isLt; omega
      rw [hS3_empty, Finset.sum_empty, genPoly132At3ByOnePos_eq_zero_of_lt (by omega)]
  rw [hsum1, hsum2, hsum3]
  ring

/-- Equality of refined generating polynomials `P_{n, 1\underline{2}3, k}(x)` and
`P_{n, 13\underline{2}, k}(x)` for all `1 ≤ k ≤ n`. -/
theorem genPoly123At2ByOnePos_eq_genPoly132At3ByOnePos (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    genPoly123At2ByOnePos n k = genPoly132At3ByOnePos n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases n with _ | _ | m
    · omega
    · have hk1 : k = 1 := by omega
      subst hk1
      have hc1 : ∀ σ : Perm (Fin 1), pmpCount σ pmp123At2 = 0 := fun σ ↦
        pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ by
          rw [hasPmpMatch_pmp123At2_iff]; rintro ⟨i, _, hi, _⟩; omega
      have hc2 : ∀ σ : Perm (Fin 1), pmpCount σ pmp132At3 = 0 := fun σ ↦
        pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ by
          rw [hasPmpMatch_pmp132At3_iff]; rintro ⟨i, _, _, h2, _⟩; omega
      rw [genPoly123At2ByOnePos_succ, genPoly132At3ByOnePos_succ]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [hc1 σ, hc2 σ]
    · rw [genPoly123At2ByOnePos_rec (m + 2) k (by omega) hk hkn,
        genPoly132At3ByOnePos_rec (m + 2) k (by omega) hk hkn]
      have hsub : m + 2 - 1 = m + 1 := rfl
      rw [hsub]
      have h1 : ∑ ℓ ∈ Finset.Icc 1 (k - 1), genPoly123At2ByOnePos (m + 1) ℓ =
          ∑ ℓ ∈ Finset.Icc 1 (k - 1), genPoly132At3ByOnePos (m + 1) ℓ := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Finset.mem_Icc] at hℓ
        exact ih (m + 1) (Nat.lt_succ_self _) ℓ hℓ.1 (by omega)
      have h2 : genPoly123At2ByOnePos (m + 1) k = genPoly132At3ByOnePos (m + 1) k := by
        by_cases hkm : k ≤ m + 1
        · exact ih (m + 1) (Nat.lt_succ_self _) k hk hkm
        · have heq : k = m + 2 := by omega
          subst heq
          rw [genPoly123At2ByOnePos_eq_zero_of_lt (Nat.lt_succ_self _),
            genPoly132At3ByOnePos_eq_zero_of_lt (Nat.lt_succ_self _)]
      rw [h1, h2]

/-- `1\underline{2}3` and `13\underline{2}` are `pmp`-Wilf equivalent. -/
theorem isPmpWilfEquivalent_pmp123At2_pmp132At3 :
    pmp123At2.IsPmpWilfEquivalent pmp132At3 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pmpGenPoly_def]
  · rw [pmpGenPoly_pmp123At2 n hn, pmpGenPoly_pmp132At3 n hn]
    exact Finset.sum_congr rfl fun k hk ↦
      genPoly123At2ByOnePos_eq_genPoly132At3ByOnePos n k (Finset.mem_Icc.mp hk).1
        (Finset.mem_Icc.mp hk).2

/-- The marked patterns `1\underline{2}3` and `1\underline{3}2` are `pmp`-Wilf equivalent
(`1\underline{2}3 \equiv_{pmp} 1\underline{3}2`). -/
theorem isPmpWilfEquivalent_pmp123At2_pmp132At2 :
    pmp123At2.IsPmpWilfEquivalent pmp132At2 :=
  isPmpWilfEquivalent_pmp123At2_pmp132At3.trans isPmpWilfEquivalent_pmp132At2_pmp132At3.symm

end SectionThreeThree

end MarkedPattern

/-! ### 3. Constructive Recursive Bijection `θ` (Figures 5–6, `\label{bij2-1}`, `\label{bij2-2}`) -/

section BijectionThreeThree

/-- Forward recursive map `θ : Perm (Fin n) → Perm (Fin n)` between `1\underline{2}3` and
`13\underline{2}`, preserving the position of `1`. -/
def thetaMidFun : ∀ n : ℕ, Perm (Fin n) → Perm (Fin n)
  | 0, σ => σ
  | 1, σ => σ
  | n + 2, u =>
      if _h01 : u.symm 1 < u.symm 0 then
        insertZero (thetaMidFun (n + 1) (deleteZero u)) (u.symm 0)
      else
        let j := u.symm 1
        let k := (u.symm 0).val
        let j' : Fin (n + 2) :=
          if _hj : j.val < n + 1 then ⟨j.val + 1, by omega⟩
          else ⟨k + 1, by have := j.isLt; have : k < j.val :=
            Nat.lt_of_le_of_ne (not_lt.mp _h01) (Fin.val_ne_of_ne fun h ↦
              Fin.zero_ne_one (u.symm.injective h)); omega⟩
        Equiv.swap (0 : Fin (n + 2)) 1 *
          insertZero (thetaMidFun (n + 1) (deleteZero (Equiv.swap (0 : Fin (n + 2)) 1 * u))) j'

/-- Inverse recursive map `θ⁻¹ : Perm (Fin n) → Perm (Fin n)` of `thetaMidFun`. -/
def thetaMidInvFun : ∀ n : ℕ, Perm (Fin n) → Perm (Fin n)
  | 0, σ => σ
  | 1, σ => σ
  | n + 2, v =>
      if _h01 : v.symm 1 < v.symm 0 then
        insertZero (thetaMidInvFun (n + 1) (deleteZero v)) (v.symm 0)
      else
        let j' := v.symm 1
        let k := (v.symm 0).val
        let j : Fin (n + 2) :=
          if _hj : j'.val = k + 1 then Fin.last (n + 1)
          else ⟨j'.val - 1, by omega⟩
        Equiv.swap (0 : Fin (n + 2)) 1 *
          insertZero (thetaMidInvFun (n + 1) (deleteZero (Equiv.swap (0 : Fin (n + 2)) 1 * v))) j

private theorem thetaMidFun_props : ∀ (n : ℕ) (σ : Perm (Fin n)),
    (∀ h : 0 < n, (thetaMidFun n σ).symm ⟨0, h⟩ = σ.symm ⟨0, h⟩) ∧
      pmpCount (thetaMidFun n σ) MarkedPattern.pmp132At3 =
        pmpCount σ MarkedPattern.pmp123At2 ∧
      thetaMidInvFun n (thetaMidFun n σ) = σ
  | 0, _ => ⟨fun h ↦ absurd h (Nat.lt_irrefl 0), rfl, rfl⟩
  | 1, σ => ⟨fun _ ↦ Subsingleton.elim _ _, by
      have h1 : pmpCount σ MarkedPattern.pmp132At3 = 0 :=
        MarkedPattern.pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ by
          rw [hasPmpMatch_pmp132At3_iff]; rintro ⟨i, _, _, h1, _⟩; omega
      have h2 : pmpCount σ MarkedPattern.pmp123At2 = 0 :=
        MarkedPattern.pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ by
          rw [hasPmpMatch_pmp123At2_iff]; rintro ⟨i, _, hi, _⟩; omega
      simp only [thetaMidFun, h1, h2], rfl⟩
  | n + 2, u => by
    by_cases h01 : u.symm 1 < u.symm 0
    · let w := deleteZero u
      let j := u.symm 0
      let v' := thetaMidFun (n + 1) w
      have ih := thetaMidFun_props (n + 1) w
      have hv'_0 : v'.symm 0 = w.symm 0 := ih.1 (Nat.succ_pos n)
      have hw0_lt : (w.symm 0).val < j.val := by
        have h1 := succAbove_symm_zero_deleteZero_succ u
        have hlt' : (w.symm 0).castSucc < j := by
          by_contra hge; have hle := not_lt.mp hge
          have hge1 : j ≤ j.succAbove (w.symm 0) := by
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            exact Fin.le_def.mpr (by change j.val ≤ (w.symm 0).val + 1
                                     have : j.val ≤ (w.symm 0).val := hle; omega)
          rw [h1] at hge1; exact not_lt_of_ge hge1 h01
        exact hlt'
      let v := insertZero v' j
      have htm : thetaMidFun (n + 2) u = v := by
        dsimp only [thetaMidFun]; simp only [h01, ↓reduceDIte]; rfl
      have hv0 : v.symm 0 = j := insertZero_symm_zero v' j
      have hv1 : v.symm 1 = (w.symm 0).castSucc := by
        change v.symm (0 : Fin (n + 1)).succ = _
        rw [insertZero_symm_succ, hv'_0]
        exact Fin.succAbove_of_castSucc_lt _ _ hw0_lt
      have hv01 : v.symm 1 < v.symm 0 := by rw [hv0, hv1]; exact hw0_lt
      have hpc_u : pmpCount u MarkedPattern.pmp123At2 = pmpCount w MarkedPattern.pmp123At2 := by
        conv_lhs => rw [← insertZero_deleteZero u]
        exact pmpCount_pmp123At2_insertZero_of_symm_zero_lt w j hw0_lt
      have hpc_v : pmpCount v MarkedPattern.pmp132At3 = pmpCount v' MarkedPattern.pmp132At3 :=
        pmpCount_pmp132At3_insertZero_of_symm_zero_lt v' j (hv'_0 ▸ hw0_lt)
      have hinv : thetaMidInvFun (n + 2) v = u := by
        have hti : thetaMidInvFun (n + 2) v = insertZero (thetaMidInvFun (n + 1) (deleteZero v))
            (v.symm 0) := by
          dsimp only [thetaMidInvFun]; simp only [hv01, ↓reduceDIte]
        rw [hti]
        simp only [v, deleteZero_insertZero, insertZero_symm_zero]
        dsimp only [v', w, j]
        rw [ih.2.2]
        exact insertZero_deleteZero u
      rw [htm]
      exact ⟨fun _ ↦ hv0, by rw [hpc_v, hpc_u, ih.2.1], hinv⟩
    · have hlt01 : u.symm 0 < u.symm 1 :=
        lt_of_le_of_ne (not_lt.mp h01) fun h ↦ Fin.zero_ne_one (u.symm.injective h)
      let j := u.symm 1
      let k := (u.symm 0).val
      let sw : Perm (Fin (n + 2)) := Equiv.swap 0 1
      let w := deleteZero (sw * u)
      let v' := thetaMidFun (n + 1) w
      have ih := thetaMidFun_props (n + 1) w
      have hv'_0 : v'.symm 0 = w.symm 0 := ih.1 (Nat.succ_pos n)
      have hu'_0 : (sw * u).symm 0 = j := by apply (sw * u).injective; simp [sw, j]
      have hu'_1 : (sw * u).symm 1 = u.symm 0 := by apply (sw * u).injective; simp [sw]
      have hw0_eq : (w.symm 0).val = k := by
        have hw_eq := succAbove_symm_zero_deleteZero_succ (sw * u)
        rw [hu'_0, hu'_1] at hw_eq
        have hlt' : (w.symm 0).castSucc < j := by
          by_contra hge; have hle := not_lt.mp hge
          have h1 : j ≤ j.succAbove (w.symm 0) := by
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            exact Fin.le_def.mpr (by change j.val ≤ (w.symm 0).val + 1
                                     have : j.val ≤ (w.symm 0).val := hle; omega)
          rw [hw_eq] at h1; exact not_lt_of_ge h1 hlt01
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hw_eq
        exact congrArg Fin.val hw_eq
      let j' : Fin (n + 2) := if _hj : j.val < n + 1 then ⟨j.val + 1, by omega⟩
        else ⟨k + 1, by have : k < j.val := hlt01; have := j.isLt; omega⟩
      have hk_lt_j' : (v'.symm 0).castSucc < j' := by
        rw [hv'_0]; refine Fin.lt_def.mpr ?_; change (w.symm 0).val < j'.val
        rw [hw0_eq]; dsimp [j']; split_ifs <;> simp only <;> have : k < j.val := hlt01 <;> omega
      let v := sw * insertZero v' j'
      have htm : thetaMidFun (n + 2) u = v := by
        dsimp only [thetaMidFun]; simp only [h01, ↓reduceDIte]; rfl
      have hv0 : v.symm 0 = u.symm 0 := by
        have hs0 : v.symm 0 = (insertZero v' j').symm 1 := by apply v.injective; simp [v, sw]
        rw [hs0, insertZero_symm_one, Fin.succAbove_of_castSucc_lt _ _ hk_lt_j', hv'_0]
        exact Fin.ext hw0_eq
      have hv1 : v.symm 1 = j' := by apply v.injective; simp [v, sw]
      have hv_lt01 : v.symm 0 < v.symm 1 := by
        rw [hv0, hv1]; refine Fin.lt_def.mpr ?_; change k < j'.val
        dsimp [j']; split_ifs <;> simp only <;> have : k < j.val := hlt01 <;> omega
      have hnot01_v : ¬ v.symm 1 < v.symm 0 := hv_lt01.asymm
      have hdel_u := pmpCount_pmp123At2_deleteOne_eq u hlt01
      have hdel_v := pmpCount_pmp132At3_deleteOne_eq v hv_lt01
      have hdv : deleteZero (sw * v) = v' := by
        have hsw : sw * v = insertZero v' j' := by
          simp only [v, sw, ← mul_assoc, Equiv.swap_mul_self, one_mul]
        rw [hsw, deleteZero_insertZero]
      have hpc : pmpCount v MarkedPattern.pmp132At3 = pmpCount u MarkedPattern.pmp123At2 := by
        have hdel_u' : pmpCount u MarkedPattern.pmp123At2 =
            pmpCount w MarkedPattern.pmp123At2 +
              if HasPmpMatch u MarkedPattern.pmp123At2 (u.symm 1) then 1 else 0 := hdel_u
        have hdel_v' : pmpCount v MarkedPattern.pmp132At3 =
            pmpCount (deleteZero (sw * v)) MarkedPattern.pmp132At3 +
              if HasPmpMatch v MarkedPattern.pmp132At3 (v.symm 1) then 1 else 0 := hdel_v
        have hiff : HasPmpMatch v MarkedPattern.pmp132At3 (v.symm 1) ↔
            HasPmpMatch u MarkedPattern.pmp123At2 (u.symm 1) := by
          rw [hasPmpMatch_pmp132At3_at_symm_one_iff v hv_lt01,
            hasPmpMatch_pmp123At2_at_symm_one_iff u hlt01, hv0, hv1]
          by_cases hj : j.val < n + 1
          · have hj'_eq : j'.val = j.val + 1 := by dsimp [j']; simp [hj]
            have hne : u.symm 1 ≠ Fin.last (n + 1) := fun h ↦ by
              have := congrArg Fin.val h; change j.val = n + 1 at this; omega
            have hgap : (u.symm 0).val + 1 < j'.val := by
              rw [hj'_eq]; have : k < j.val := hlt01; omega
            exact ⟨fun _ ↦ hne, fun _ ↦ hgap⟩
          · have hj_last : u.symm 1 = Fin.last (n + 1) := Fin.ext (by change j.val = n + 1; omega)
            have hj'_eq : j'.val = k + 1 := by dsimp [j']; simp [hj]
            exact ⟨fun hg ↦ by rw [hj'_eq] at hg; dsimp [k] at hg; omega,
              fun hn ↦ absurd hj_last hn⟩
        rw [hdel_v', hdv, hdel_u', ih.2.1]
        simp only [hiff]
      have hinv : thetaMidInvFun (n + 2) v = u := by
        have hti : thetaMidInvFun (n + 2) v =
            sw * insertZero (thetaMidInvFun (n + 1) (deleteZero (sw * v)))
              (if _h : (v.symm 1).val = (v.symm 0).val + 1 then Fin.last (n + 1)
               else ⟨(v.symm 1).val - 1, by omega⟩) := by
          dsimp only [thetaMidInvFun]; simp only [hnot01_v, ↓reduceDIte]; rfl
        have hj'_res : (if _h : (v.symm 1).val = (v.symm 0).val + 1 then Fin.last (n + 1)
            else ⟨(v.symm 1).val - 1, by omega⟩) = j := by
          by_cases hj : j.val < n + 1
          · have hv1_val : (v.symm 1).val = j.val + 1 := by rw [hv1]; dsimp [j']; simp [hj]
            have hne : ¬ (v.symm 1).val = (v.symm 0).val + 1 := by
              rw [hv1_val, hv0]; have : k < j.val := hlt01; omega
            split_ifs
            ext; dsimp; rw [hv1_val]; omega
          · have hv1_val : (v.symm 1).val = (v.symm 0).val + 1 := by
              rw [hv1, hv0]; dsimp [j']; simp [hj, k]
            split_ifs
            ext; simp only [Fin.val_last]; have := j.isLt; omega
        rw [hti, hdv, ih.2.2, hj'_res]
        have hins : insertZero w j = sw * u := by rw [← hu'_0, insertZero_deleteZero]
        rw [hins]; simp only [sw, ← mul_assoc, Equiv.swap_mul_self, one_mul]
      rw [htm]
      exact ⟨fun _ ↦ hv0, hpc, hinv⟩

private theorem thetaMid_right_inv : ∀ (n : ℕ) (v : Perm (Fin n)),
    thetaMidFun n (thetaMidInvFun n v) = v
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, v => by
    by_cases h01 : v.symm 1 < v.symm 0
    · let w' := deleteZero v
      let w := thetaMidInvFun (n + 1) w'
      have ih := thetaMid_right_inv (n + 1) w'
      have hw_0 : w.symm 0 = w'.symm 0 := by
        have h := (thetaMidFun_props (n + 1) w).1 (Nat.succ_pos n)
        rw [ih] at h; exact h.symm
      let j := v.symm 0
      have hw0_lt : (w.symm 0).val < j.val := by
        rw [hw_0]
        have h1 := succAbove_symm_zero_deleteZero_succ v
        by_contra hge; have hle := not_lt.mp hge
        have hge1 : j ≤ j.succAbove (w'.symm 0) := by
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
          exact Fin.le_def.mpr (by change j.val ≤ (w'.symm 0).val + 1
                                   have : j.val ≤ (w'.symm 0).val := hle; omega)
        rw [h1] at hge1; exact not_lt_of_ge hge1 h01
      let u := insertZero w j
      have hu01 : u.symm 1 < u.symm 0 := by
        have hu1 : u.symm 1 = (w.symm 0).castSucc := by
          change u.symm (0 : Fin (n + 1)).succ = _; rw [insertZero_symm_succ]
          exact Fin.succAbove_of_castSucc_lt _ _ hw0_lt
        rw [insertZero_symm_zero, hu1]; exact hw0_lt
      have hti : thetaMidInvFun (n + 2) v = u := by
        dsimp only [thetaMidInvFun]; simp only [h01, ↓reduceDIte]; rfl
      have htm : thetaMidFun (n + 2) u = insertZero (thetaMidFun (n + 1) (deleteZero u))
          (u.symm 0) := by
        dsimp only [thetaMidFun]; simp only [hu01, ↓reduceDIte]
      rw [hti, htm]
      simp only [u, deleteZero_insertZero, insertZero_symm_zero]
      dsimp only [w, j]
      rw [ih]
      exact insertZero_deleteZero v
    · have hlt01 : v.symm 0 < v.symm 1 :=
        lt_of_le_of_ne (not_lt.mp h01) fun h ↦ Fin.zero_ne_one (v.symm.injective h)
      let sw : Perm (Fin (n + 2)) := Equiv.swap 0 1
      let w' := deleteZero (sw * v)
      let w := thetaMidInvFun (n + 1) w'
      have ih := thetaMid_right_inv (n + 1) w'
      have hw_0 : w.symm 0 = w'.symm 0 := by
        have h := (thetaMidFun_props (n + 1) w).1 (Nat.succ_pos n)
        rw [ih] at h; exact h.symm
      let j' := v.symm 1
      let k := (v.symm 0).val
      have hv'_0 : (sw * v).symm 0 = j' := by apply (sw * v).injective; simp [sw, j']
      have hv'_1 : (sw * v).symm 1 = v.symm 0 := by apply (sw * v).injective; simp [sw]
      have hw'0_eq : (w'.symm 0).val = k := by
        have hw_eq := succAbove_symm_zero_deleteZero_succ (sw * v)
        rw [hv'_0, hv'_1] at hw_eq
        have hlt' : (w'.symm 0).castSucc < j' := by
          by_contra hge; have hle := not_lt.mp hge
          have h1 : j' ≤ j'.succAbove (w'.symm 0) := by
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            exact Fin.le_def.mpr (by change j'.val ≤ (w'.symm 0).val + 1
                                     have : j'.val ≤ (w'.symm 0).val := hle; omega)
          rw [hw_eq] at h1; exact not_lt_of_ge h1 hlt01
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hw_eq
        exact congrArg Fin.val hw_eq
      let j : Fin (n + 2) := if _hj : j'.val = k + 1 then Fin.last (n + 1)
        else ⟨j'.val - 1, by omega⟩
      have hk_lt_j : (w.symm 0).castSucc < j := by
        rw [hw_0]; refine Fin.lt_def.mpr ?_; change (w'.symm 0).val < j.val
        rw [hw'0_eq]; dsimp [j]
        split_ifs <;> simp only [Fin.val_last] <;> have : k < j'.val := hlt01 <;>
          have := j'.isLt <;> omega
      let u := sw * insertZero w j
      have hti : thetaMidInvFun (n + 2) v = u := by
        dsimp only [thetaMidInvFun]; simp only [h01, ↓reduceDIte]; rfl
      have hu0 : u.symm 0 = v.symm 0 := by
        have hs0 : u.symm 0 = (insertZero w j).symm 1 := by apply u.injective; simp [u, sw]
        rw [hs0, insertZero_symm_one, Fin.succAbove_of_castSucc_lt _ _ hk_lt_j, hw_0]
        exact Fin.ext hw'0_eq
      have hu1 : u.symm 1 = j := by apply u.injective; simp [u, sw]
      have hu_lt01 : u.symm 0 < u.symm 1 := by
        rw [hu0, hu1]; refine Fin.lt_def.mpr ?_; change k < j.val
        dsimp [j]
        split_ifs <;> simp only [Fin.val_last] <;> have : k < j'.val := hlt01 <;>
          have := j'.isLt <;> omega
      have hnot01_u : ¬ u.symm 1 < u.symm 0 := hu_lt01.asymm
      have hdu : deleteZero (sw * u) = w := by
        have hsw : sw * u = insertZero w j := by
          simp only [u, sw, ← mul_assoc, Equiv.swap_mul_self, one_mul]
        rw [hsw, deleteZero_insertZero]
      have htm : thetaMidFun (n + 2) u =
          sw * insertZero (thetaMidFun (n + 1) (deleteZero (sw * u)))
            (if _hj : (u.symm 1).val < n + 1 then ⟨(u.symm 1).val + 1, by omega⟩
             else ⟨(u.symm 0).val + 1, by
               have := (u.symm 1).isLt; have : (u.symm 0).val < (u.symm 1).val := hu_lt01
               omega⟩) := by
        dsimp only [thetaMidFun]; simp only [hnot01_u, ↓reduceDIte]; rfl
      have hj_res : (if _hj : (u.symm 1).val < n + 1 then ⟨(u.symm 1).val + 1, by omega⟩
          else ⟨(u.symm 0).val + 1, by
            have := (u.symm 1).isLt; have : (u.symm 0).val < (u.symm 1).val := hu_lt01
            omega⟩) = j' := by
        by_cases hj' : j'.val = k + 1
        · have hu1_val : (u.symm 1).val = n + 1 := by rw [hu1]; dsimp [j]; simp [hj']
          split_ifs with h1
          · exfalso; omega
          · ext; dsimp; rw [hu0]; change k + 1 = j'.val; exact hj'.symm
        · have hu1_val : (u.symm 1).val = j'.val - 1 := by rw [hu1]; dsimp [j]; simp [hj']
          have hlt_n : (u.symm 1).val < n + 1 := by
            rw [hu1_val]; have := j'.isLt; have : k < j'.val := hlt01; omega
          split_ifs
          ext; dsimp; rw [hu1_val]; have : k < j'.val := hlt01; omega
      rw [hti, htm, hdu, ih, hj_res]
      have hins : insertZero w' j' = sw * v := by rw [← hv'_0, insertZero_deleteZero]
      rw [hins]; simp only [sw, ← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- Explicit recursive bijection `θ : Perm (Fin n) ≃ Perm (Fin n)` preserving the position of `1`
and sending `pmp_{1\underline{2}3}` to `pmp_{13\underline{2}}`. -/
def thetaMidEquiv (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) where
  toFun := thetaMidFun n
  invFun := thetaMidInvFun n
  left_inv σ := (thetaMidFun_props n σ).2.2
  right_inv v := thetaMid_right_inv n v

@[simp] theorem thetaMidEquiv_apply (n : ℕ) (σ : Perm (Fin n)) :
    thetaMidEquiv n σ = thetaMidFun n σ := by rfl

@[simp] theorem thetaMidEquiv_symm_apply (n : ℕ) (v : Perm (Fin n)) :
    (thetaMidEquiv n).symm v = thetaMidInvFun n v := by rfl

/-- `thetaMidEquiv` preserves the position of `1` (`0` in 0-indexed coordinates). -/
theorem symm_zero_thetaMidEquiv {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) :
    (thetaMidEquiv n σ).symm ⟨0, hn⟩ = σ.symm ⟨0, hn⟩ :=
  (thetaMidFun_props n σ).1 hn

/-- `thetaMidEquiv` sends `pmp_{1\underline{2}3}` to `pmp_{13\underline{2}}`. -/
theorem pmpCount_pmp132At3_thetaMidEquiv (n : ℕ) (σ : Perm (Fin n)) :
    pmpCount (thetaMidEquiv n σ) MarkedPattern.pmp132At3 =
      pmpCount σ MarkedPattern.pmp123At2 :=
  (thetaMidFun_props n σ).2.1

/-- Concrete evaluation on `S_3`: `θ(132) = 123`. -/
theorem thetaMidEquiv_fin3_132 :
    thetaMidEquiv 3
        (PatternPerm.ofList [1, 3, 2] (by decide) (by decide) (by decide)).perm = 1 := by
  ext x; fin_cases x <;> decide

/-- Concrete evaluation on `S_4`: `θ(2143) = 2134`. -/
theorem thetaMidEquiv_fin4_2143 :
    thetaMidEquiv 4
        (PatternPerm.ofList [2, 1, 4, 3] (by decide) (by decide) (by decide)).perm =
      (PatternPerm.ofList [2, 1, 3, 4] (by decide) (by decide) (by decide)).perm := by
  ext x; fin_cases x <;> decide

/-- Concrete evaluation on `S_5`: `θ(31542) = 31245`. -/
theorem thetaMidEquiv_fin5_31542 :
    thetaMidEquiv 5
        (PatternPerm.ofList [3, 1, 5, 4, 2] (by decide) (by decide) (by decide)).perm =
      (PatternPerm.ofList [3, 1, 2, 4, 5] (by decide) (by decide) (by decide)).perm := by
  ext x; fin_cases x <;> decide

/-- Evaluation of `θ` on `31245 ∈ S_5`: `θ(31245) = 31524`, so `θ(31245) ≠ 31542`. -/
theorem thetaMidEquiv_fin5_31245 :
    thetaMidEquiv 5
        (PatternPerm.ofList [3, 1, 2, 4, 5] (by decide) (by decide) (by decide)).perm =
      (PatternPerm.ofList [3, 1, 5, 2, 4] (by decide) (by decide) (by decide)).perm ∧
    thetaMidEquiv 5
        (PatternPerm.ofList [3, 1, 2, 4, 5] (by decide) (by decide) (by decide)).perm ≠
      (PatternPerm.ofList [3, 1, 5, 4, 2] (by decide) (by decide) (by decide)).perm := by
  refine ⟨by ext x; fin_cases x <;> decide, fun h ↦ ?_⟩
  have h3 := congrArg (fun p : Perm (Fin 5) ↦ p 3) h
  revert h3; decide

end BijectionThreeThree

/-! ### 4. Two-Class Classification of `S_3^*` (Section 3) -/

namespace MarkedPattern

section ClassificationLenThree

/-- Every positional marked pattern in `S_3^*` (`ofSize 3`) is `pmp`-Wilf equivalent either to
`\underline{1}23` or to `1\underline{2}3`. -/
theorem exists_isPmpWilfEquivalent_len3 {τ : MarkedPattern} (hτ : τ ∈ ofSize 3) :
    τ.IsPmpWilfEquivalent pmp123At1 ∨ τ.IsPmpWilfEquivalent pmp123At2 := by
  rcases mem_orbit_len3_rep hτ with h | h | h | h
  · exact Or.inl (isPmpWilfEquivalent_of_mem_orbit h).symm
  · exact Or.inr (isPmpWilfEquivalent_of_mem_orbit h).symm
  · exact Or.inl ((isPmpWilfEquivalent_of_mem_orbit h).symm.trans
      isPmpWilfEquivalent_pmp123At1_pmp132At1.symm)
  · exact Or.inr ((isPmpWilfEquivalent_of_mem_orbit h).symm.trans
      isPmpWilfEquivalent_pmp123At2_pmp132At2.symm)

private def fastCount123At1_fin5 (σ : Perm (Fin 5)) : ℕ :=
  (Finset.univ.filter (fun i : Fin 5 ↦
    Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦
      i < p.1 ∧ p.1 < p.2 ∧ σ i < σ p.1 ∧ σ p.1 < σ p.2) ≠ ∅)).card

private def fastCount123At2_fin5 (σ : Perm (Fin 5)) : ℕ :=
  (Finset.univ.filter (fun i : Fin 5 ↦
    Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦
      p.1 < i ∧ i < p.2 ∧ σ p.1 < σ i ∧ σ i < σ p.2) ≠ ∅)).card

private lemma pmpCount_pmp123At1_fin5_eq_fast (σ : Perm (Fin 5)) :
    pmpCount σ pmp123At1 = fastCount123At1_fin5 σ := by
  rw [pmpCount_def, pmpMatchSet_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasPmpMatch_pmp123At1_iff,
    ne_eq, Finset.eq_empty_iff_forall_notMem, not_forall, not_not, Prod.exists]

private lemma pmpCount_pmp123At2_fin5_eq_fast (σ : Perm (Fin 5)) :
    pmpCount σ pmp123At2 = fastCount123At2_fin5 σ := by
  rw [pmpCount_def, pmpMatchSet_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasPmpMatch_pmp123At2_iff,
    ne_eq, Finset.eq_empty_iff_forall_notMem, not_forall, not_not, Prod.exists]

/-- `\underline{1}23` and `1\underline{2}3` are not `pmp`-Wilf equivalent: at `n = 5`,
`[x^1] P_{5, \underline{1}23}(x) = 47` while `[x^1] P_{5, 1\underline{2}3}(x) = 46`, so `S_3^*`
has exactly two `pmp`-Wilf equivalence classes. -/
theorem not_isPmpWilfEquivalent_pmp123At1_pmp123At2 :
    ¬ pmp123At1.IsPmpWilfEquivalent pmp123At2 := by
  intro h
  have hfib := (isPmpWilfEquivalent_iff_card_filter pmp123At1 pmp123At2).mp h 5 1
  simp_rw [pmpCount_pmp123At1_fin5_eq_fast, pmpCount_pmp123At2_fin5_eq_fast] at hfib
  have h47 : (Finset.univ.filter (fun σ : Perm (Fin 5) ↦ fastCount123At1_fin5 σ = 1)).card =
      47 := by decide
  have h46 : (Finset.univ.filter (fun σ : Perm (Fin 5) ↦ fastCount123At2_fin5 σ = 1)).card =
      46 := by decide
  rw [h47, h46] at hfib; omega

end ClassificationLenThree

end MarkedPattern

end Papers.arxiv_2102_03867
