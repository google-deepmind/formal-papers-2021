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

public import Papers.arxiv_2102_03867.LengthFourBase

import Mathlib.Tactic.Ring

/-!
# Equivalence of `\underline{1}23` and `\underline{1}32` in `S_3^*`

Formalization of Section 3.1 (`\label{threeone}`) of Jeffrey B. Remmel and Sittipong
Thamrongpairoj, *Positional Marked Patterns in Permutations*, `arXiv:2102.03867v4`
(`pmp.tex`, lines 376–571), proving
`\underline{1}23 \equiv_{pmp} \underline{1}32` via matching recurrences on the last-ascent /
last-descent refined generating polynomials (Lemmas 8–9) and via the explicit recursive bijection
`θ` (Figure 4, `\label{bijection1}`).

## Main declarations

- **Refined generating polynomials**: `MarkedPattern.genPoly123At1ByAscent`,
  `MarkedPattern.genPoly132At1ByDescent`, `MarkedPattern.pmpGenPoly_pmp123At1`,
  `MarkedPattern.pmpGenPoly_pmp132At1`.
- **Lemmas 8–9 and Theorem 1 (`\label{threeone}`)**:
  `MarkedPattern.genPoly123At1ByAscent_rec`, `MarkedPattern.genPoly132At1ByDescent_rec`,
  `MarkedPattern.genPoly123At1ByAscent_eq_byDescent`,
  `MarkedPattern.isPmpWilfEquivalent_pmp123At1_pmp132At1`.
- **Constructive bijection `θ` (Figure 4, `\label{bijection1}`)**: `thetaFirstEquiv`,
  `lastDescentPos_thetaFirstEquiv`, `pmpCount_pmp132At1_thetaFirstEquiv`, and concrete examples
  `thetaFirstEquiv_fin2_one`, `thetaFirstEquiv_fin3_231`, `thetaFirstEquiv_fin4_1342`.

## Source correspondence

Corresponds to Section 3.1 (`pmp.tex` lines 378–571), including Theorem 1 (`\label{threeone}`),
Lemma 8 (`pmp.tex` line 392), Lemma 9 (`pmp.tex` line 425), and the recursive bijection `θ`
(`pmp.tex` lines 459–558, Figure 4 `\label{bijection1}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

/-! ### 1. Zero-Insertion Match Lemmas for `\underline{1}23` and `\underline{1}32` -/

section ZeroInsertionThree

private lemma hasPmpMatch_pmp123At1_insertZero_succAbove {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (i : Fin (n + 1)) :
    HasPmpMatch (insertZero w j) MarkedPattern.pmp123At1 (j.succAbove i) ↔
      HasPmpMatch w MarkedPattern.pmp123At1 i := by
  rw [hasPmpMatch_pmp123At1_iff, hasPmpMatch_pmp123At1_iff]
  constructor
  · rintro ⟨b, c, hib, hbc, hvb, hvc⟩
    have hbj : b ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hvb; exact Fin.not_lt_zero _ hvb
    have hcj : c ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hvc
      exact Fin.not_lt_zero _ (lt_trans hvb hvc)
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbj
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hcj
    simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hvb hvc
    exact ⟨b', c', Fin.succAbove_lt_succAbove_iff.mp hib,
      Fin.succAbove_lt_succAbove_iff.mp hbc, hvb, hvc⟩
  · rintro ⟨b', c', hib', hbc', hvb', hvc'⟩
    refine ⟨j.succAbove b', j.succAbove c', Fin.succAbove_lt_succAbove_iff.mpr hib',
      Fin.succAbove_lt_succAbove_iff.mpr hbc', ?_, ?_⟩
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hvb'
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hvc'

private lemma hasPmpMatch_pmp132At1_insertZero_succAbove {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (i : Fin (n + 1)) :
    HasPmpMatch (insertZero w j) MarkedPattern.pmp132At1 (j.succAbove i) ↔
      HasPmpMatch w MarkedPattern.pmp132At1 i := by
  rw [hasPmpMatch_pmp132At1_iff, hasPmpMatch_pmp132At1_iff]
  constructor
  · rintro ⟨b, c, hib, hbc, hvc, hcb⟩
    have hcj : c ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hvc; exact Fin.not_lt_zero _ hvc
    have hbj : b ≠ j := fun h ↦ by
      rw [h, insertZero_apply_self] at hcb
      exact Fin.not_lt_zero _ (lt_trans hvc hcb)
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbj
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hcj
    simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff] at hvc hcb
    exact ⟨b', c', Fin.succAbove_lt_succAbove_iff.mp hib,
      Fin.succAbove_lt_succAbove_iff.mp hbc, hvc, hcb⟩
  · rintro ⟨b', c', hib', hbc', hvc', hcb'⟩
    refine ⟨j.succAbove b', j.succAbove c', Fin.succAbove_lt_succAbove_iff.mpr hib',
      Fin.succAbove_lt_succAbove_iff.mpr hbc', ?_, ?_⟩
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hvc'
    · simp only [insertZero_apply_succAbove, Fin.succ_lt_succ_iff]; exact hcb'

private lemma pmpCount_pmp123At1_insertZero_eq {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) :
    pmpCount (insertZero w j) MarkedPattern.pmp123At1 =
      pmpCount w MarkedPattern.pmp123At1 +
        if HasPmpMatch (insertZero w j) MarkedPattern.pmp123At1 j then 1 else 0 := by
  let σ := insertZero w j
  have himg : (pmpMatchSet w MarkedPattern.pmp123At1).image j.succAbove =
      pmpMatchSet σ MarkedPattern.pmp123At1 \ {j} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton, mem_pmpMatchSet_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hasPmpMatch_pmp123At1_insertZero_succAbove w j i).mpr hi, j.succAbove_ne i⟩
    · rintro ⟨hx, hxj⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
      exact ⟨i, (hasPmpMatch_pmp123At1_insertZero_succAbove w j i).mp hx, rfl⟩
  have hcard : ((pmpMatchSet σ MarkedPattern.pmp123At1) \ {j}).card =
      pmpCount w MarkedPattern.pmp123At1 := by
    rw [← himg, Finset.card_image_of_injective _ j.succAbove_right_injective, pmpCount_def]
  rw [pmpCount_def]
  split_ifs with hm
  · have hm' : j ∈ pmpMatchSet σ MarkedPattern.pmp123At1 := (mem_pmpMatchSet_iff _ _ _).mpr hm
    rw [← Finset.card_erase_add_one hm', ← Finset.sdiff_singleton_eq_erase, hcard]
  · have hm' : j ∉ pmpMatchSet σ MarkedPattern.pmp123At1 := by
      rw [mem_pmpMatchSet_iff]; exact hm
    rw [← Finset.erase_eq_self.mpr hm', ← Finset.sdiff_singleton_eq_erase, hcard, add_zero]

private lemma pmpCount_pmp132At1_insertZero_eq {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) :
    pmpCount (insertZero w j) MarkedPattern.pmp132At1 =
      pmpCount w MarkedPattern.pmp132At1 +
        if HasPmpMatch (insertZero w j) MarkedPattern.pmp132At1 j then 1 else 0 := by
  let σ := insertZero w j
  have himg : (pmpMatchSet w MarkedPattern.pmp132At1).image j.succAbove =
      pmpMatchSet σ MarkedPattern.pmp132At1 \ {j} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton, mem_pmpMatchSet_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hasPmpMatch_pmp132At1_insertZero_succAbove w j i).mpr hi, j.succAbove_ne i⟩
    · rintro ⟨hx, hxj⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
      exact ⟨i, (hasPmpMatch_pmp132At1_insertZero_succAbove w j i).mp hx, rfl⟩
  have hcard : ((pmpMatchSet σ MarkedPattern.pmp132At1) \ {j}).card =
      pmpCount w MarkedPattern.pmp132At1 := by
    rw [← himg, Finset.card_image_of_injective _ j.succAbove_right_injective, pmpCount_def]
  rw [pmpCount_def]
  split_ifs with hm
  · have hm' : j ∈ pmpMatchSet σ MarkedPattern.pmp132At1 := (mem_pmpMatchSet_iff _ _ _).mpr hm
    rw [← Finset.card_erase_add_one hm', ← Finset.sdiff_singleton_eq_erase, hcard]
  · have hm' : j ∉ pmpMatchSet σ MarkedPattern.pmp132At1 := by
      rw [mem_pmpMatchSet_iff]; exact hm
    rw [← Finset.erase_eq_self.mpr hm', ← Finset.sdiff_singleton_eq_erase, hcard, add_zero]

private lemma insertZero_lastAscentPos_of_lt_last {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (hj : j.val < n + 1)
    (htail : ∀ a b : Fin (n + 1), j.val ≤ a.val → a < b → w b < w a) :
    lastAscentPos (insertZero w j) = j.val + 1 := by
  rw [lastAscentPos_eq_iff (Nat.succ_pos j.val)]
  refine ⟨by omega, ?_, ?_⟩
  · have hj0 : (⟨j.val + 1 - 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext (by simp)
    have hj1 : (⟨j.val + 1, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨j.val, hj⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp))]; simp
    rw [hj0, hj1, insertZero_apply_self, insertZero_apply_succAbove]
    exact Fin.succ_pos _
  · intro m hm1 hm2
    have hjm : j < ⟨m, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
    have hjm1 : j < ⟨m + 1, hm2⟩ := Fin.lt_def.mpr (by dsimp; omega)
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hjm.ne'
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hjm1.ne'
    have hab : a < b := Fin.succAbove_lt_succAbove_iff.mp
      (by rw [ha, hb]; exact Fin.lt_def.mpr (by simp))
    have ha_ge : j.val ≤ a.val := by
      have ha_lt : j < j.succAbove a := ha ▸ hjm
      by_contra hlt
      have hcast : a.castSucc < j := Fin.lt_def.mpr (by dsimp; omega)
      rw [Fin.succAbove_of_castSucc_lt j a hcast] at ha_lt
      exact lt_asymm hcast ha_lt
    rw [← ha, ← hb, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
    exact htail a b ha_ge hab

private lemma insertZero_lastAscentPos_of_lt_pos {n k : ℕ} (hk : 1 ≤ k) (w : Perm (Fin (n + 1)))
    (hw : lastAscentPos w = k) (j : Fin (n + 2)) (hj : j.val < k) :
    lastAscentPos (insertZero w j) = k + 1 := by
  obtain ⟨hk', hlt, hdesc⟩ := (lastAscentPos_eq_iff hk w).mp hw
  rw [lastAscentPos_eq_iff (by omega : 1 ≤ k + 1)]
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : (⟨k + 1 - 1, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k - 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    have h2 : (⟨k + 1, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k, hk'⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
    exact hlt
  · intro m hm1 hm2
    have h1 : (⟨m + 1, hm2⟩ : Fin (n + 2)) = j.succAbove ⟨m, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    have h2 : (⟨m, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨m - 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
    have ha : (⟨m - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    have hdd := hdesc (m - 1) (by omega) (by omega)
    rwa [ha] at hdd

private lemma insertZero_lastAscentPos_last {n k : ℕ} (w : Perm (Fin (n + 1)))
    (hw : lastAscentPos w = k) :
    lastAscentPos (insertZero w (Fin.last (n + 1))) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hrev := (lastAscentPos_eq_zero_iff_eq_revPerm w).mp hw
    subst hrev
    rw [lastAscentPos_eq_zero_iff_eq_revPerm]
    ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp
    · have ha : a.castSucc = (Fin.last (n + 1)).succAbove a := by simp
      rw [ha, insertZero_apply_succAbove]; simp; omega
  · obtain ⟨hk', hlt, hdesc⟩ := (lastAscentPos_eq_iff hk w).mp hw
    rw [lastAscentPos_eq_iff hk]
    refine ⟨by omega, ?_, ?_⟩
    · have h1 : (⟨k - 1, by omega⟩ : Fin (n + 2)) =
          (Fin.last (n + 1)).succAbove ⟨k - 1, by omega⟩ := by simp
      have h2 : (⟨k, by omega⟩ : Fin (n + 2)) =
          (Fin.last (n + 1)).succAbove ⟨k, hk'⟩ := by simp
      rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
      exact hlt
    · intro m hm1 hm2
      by_cases hmn : m + 1 = n + 1
      · have h2 : (⟨m, by omega⟩ : Fin (n + 2)) =
            (Fin.last (n + 1)).succAbove ⟨m, by omega⟩ := by simp
        have h1 : (⟨m + 1, hm2⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext (by dsimp; omega)
        rw [h1, h2, insertZero_apply_self, insertZero_apply_succAbove]
        exact Fin.succ_pos _
      · have hm1_lt : m + 1 < n + 1 := by omega
        have h1 : (⟨m + 1, hm2⟩ : Fin (n + 2)) =
            (Fin.last (n + 1)).succAbove ⟨m + 1, hm1_lt⟩ := by simp
        have h2 : (⟨m, by omega⟩ : Fin (n + 2)) =
            (Fin.last (n + 1)).succAbove ⟨m, by omega⟩ := by simp
        rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
        exact hdesc m hm1 hm1_lt

private lemma deleteZero_lastAscentPos_of_lt_pos {n k : ℕ} (hk : 1 ≤ k) (σ : Perm (Fin (n + 2)))
    (hσ : lastAscentPos σ = k) (hpos : (σ.symm 0).val + 1 ≤ k - 1) :
    lastAscentPos (deleteZero σ) = k - 1 := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨hk', hlt, hdesc⟩ := (lastAscentPos_eq_iff hk σ).mp hσ
  rw [lastAscentPos_eq_iff (by omega : 1 ≤ k - 1)]
  refine ⟨by omega, ?_, ?_⟩
  · rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero]
    have h1 : (σ.symm 0).succAbove ⟨k - 1 - 1, by omega⟩ = ⟨k - 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    have h2 : (σ.symm 0).succAbove ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    rw [h1, h2]; exact hlt
  · intro m hm1 hm2
    rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero]
    have h1 : (σ.symm 0).succAbove ⟨m + 1, hm2⟩ = ⟨m + 2, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    have h2 : (σ.symm 0).succAbove ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    rw [h1, h2]; exact hdesc (m + 1) (by omega) (by omega)

private lemma deleteZero_lastAscentPos_of_eq_pos {n k : ℕ} (hk : 1 ≤ k) (σ : Perm (Fin (n + 2)))
    (hσ : lastAscentPos σ = k) (hpos : (σ.symm 0).val + 1 = k) :
    lastAscentPos (deleteZero σ) ≤ k - 1 := by
  obtain ⟨_, _, hdesc⟩ := (lastAscentPos_eq_iff hk σ).mp hσ
  have hsymm : σ.symm 0 = ⟨k - 1, by have := (σ.symm 0).isLt; omega⟩ :=
    Fin.ext (by dsimp; omega)
  by_contra hgt
  have hk_le : k ≤ lastAscentPos (deleteZero σ) := by omega
  obtain ⟨r', hlt', _⟩ := (lastAscentPos_eq_iff (by omega : 1 ≤ lastAscentPos (deleteZero σ))
    (deleteZero σ)).mp rfl
  let t := lastAscentPos (deleteZero σ)
  have hlt_del : deleteZero σ ⟨t - 1, by omega⟩ < deleteZero σ ⟨t, r'⟩ := hlt'
  rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero, hsymm] at hlt_del
  have h1 : (⟨k - 1, by have := (σ.symm 0).isLt; omega⟩ : Fin (n + 2)).succAbove
      ⟨t - 1, by omega⟩ = ⟨t, by omega⟩ := by
    ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
  have h2 : (⟨k - 1, by have := (σ.symm 0).isLt; omega⟩ : Fin (n + 2)).succAbove
      ⟨t, r'⟩ = ⟨t + 1, by omega⟩ := by
    ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
  rw [h1, h2] at hlt_del
  exact lt_asymm hlt_del (hdesc t (by omega) (by omega))

private lemma deleteZero_lastAscentPos_of_last {n k : ℕ} (hk : 1 ≤ k) (σ : Perm (Fin (n + 2)))
    (hσ : lastAscentPos σ = k) (hlast : (σ.symm 0).val + 1 = n + 2) :
    lastAscentPos (deleteZero σ) = k := by
  obtain ⟨hk', hlt, hdesc⟩ := (lastAscentPos_eq_iff hk σ).mp hσ
  have hsymm : σ.symm 0 = Fin.last (n + 1) := Fin.ext (by simp; omega)
  have hkn : k ≤ n := by
    by_contra hgt
    have heq : k = n + 1 := by omega
    have h0 : σ ⟨k, hk'⟩ = 0 := by
      have : (⟨k, hk'⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext (by dsimp; omega)
      rw [this, ← hsymm, Equiv.apply_symm_apply]
    rw [h0] at hlt
    exact Fin.not_lt_zero _ hlt
  rw [lastAscentPos_eq_iff hk]
  refine ⟨by omega, ?_, ?_⟩
  · rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero, hsymm]
    simpa [Fin.succAbove_last] using hlt
  · intro m hm1 hm2
    rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero, hsymm]
    simpa [Fin.succAbove_last] using hdesc m hm1 (by omega)

private lemma hasPmpMatch_pmp123At1_at_symm_zero_of_lt {n k : ℕ} (hk : 1 ≤ k)
    (σ : Perm (Fin (n + 2))) (hσ : lastAscentPos σ = k) (hpos : (σ.symm 0).val + 1 ≤ k - 1) :
    HasPmpMatch σ MarkedPattern.pmp123At1 (σ.symm 0) := by
  obtain ⟨hk', hlt, _⟩ := (lastAscentPos_eq_iff hk σ).mp hσ
  rw [hasPmpMatch_pmp123At1_iff]
  refine ⟨⟨k - 1, by omega⟩, ⟨k, hk'⟩, Fin.lt_def.mpr (by dsimp; omega),
    Fin.lt_def.mpr (by dsimp; omega), ?_, hlt⟩
  rw [Equiv.apply_symm_apply]
  exact Fin.pos_iff_ne_zero.mpr fun h0 ↦ by
    have := congrArg Fin.val (σ.injective (h0.trans (σ.apply_symm_apply 0).symm))
    dsimp at this; omega

private lemma not_hasPmpMatch_pmp123At1_at_symm_zero_of_eq {n k : ℕ} (hk : 1 ≤ k)
    (σ : Perm (Fin (n + 2))) (hσ : lastAscentPos σ = k) (hpos : (σ.symm 0).val + 1 = k) :
    ¬ HasPmpMatch σ MarkedPattern.pmp123At1 (σ.symm 0) := by
  rw [hasPmpMatch_pmp123At1_iff]
  rintro ⟨b, c, h0b, hbc, _, hvbc⟩
  exact lt_asymm hvbc (gt_of_lastAscentPos_eq hk hσ (by change (σ.symm 0).val < b.val at h0b; omega)
    hbc)

private lemma insertZero_lastDescentPos_of_gt_eq {n : ℕ} (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (hj : 1 ≤ j.val)
    (htail : ∀ a b : Fin (n + 1), j.val ≤ a.val → a < b → w a < w b) :
    lastDescentPos (insertZero w j) = j.val := by
  rw [lastDescentPos_eq_iff hj]
  refine ⟨j.isLt, ?_, ?_⟩
  · have hj0 : (⟨j.val, j.isLt⟩ : Fin (n + 2)) = j := Fin.ext rfl
    have hj1 : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (n + 2)) =
        j.succAbove ⟨j.val - 1, by have := j.isLt; omega⟩ := by
      ext
      rw [Fin.succAbove_of_castSucc_lt _ _
        (Fin.lt_def.mpr (by dsimp; have := j.isLt; omega))]
      rfl
    rw [hj0, hj1, insertZero_apply_self, insertZero_apply_succAbove]
    exact Fin.succ_pos _
  · intro m hm1 hm2
    by_cases hmj : m = j.val
    · have hm0 : (⟨m, by omega⟩ : Fin (n + 2)) = j := Fin.ext (by dsimp; omega)
      rw [hm0, insertZero_apply_self]
      exact Fin.pos_iff_ne_zero.mpr fun hz ↦ by
        have heq := (insertZero w j).injective (hz.trans (insertZero_apply_self w j).symm)
        have := congrArg Fin.val heq; dsimp at this; omega
    · have hjm : j < ⟨m, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
      have hjm1 : j < ⟨m + 1, hm2⟩ := Fin.lt_def.mpr (by dsimp; omega)
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hjm.ne'
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hjm1.ne'
      have hab : a < b := Fin.succAbove_lt_succAbove_iff.mp
        (by rw [ha, hb]; exact Fin.lt_def.mpr (by simp))
      have ha_ge : j.val ≤ a.val := by
        have ha_lt : j < j.succAbove a := ha ▸ hjm
        by_contra hlt
        have hcast : a.castSucc < j := Fin.lt_def.mpr (by dsimp; omega)
        rw [Fin.succAbove_of_castSucc_lt j a hcast] at ha_lt
        exact lt_asymm hcast ha_lt
      rw [← ha, ← hb, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
      exact htail a b ha_ge hab

private lemma insertZero_lastDescentPos_of_lt_pos {n k : ℕ} (hk : 1 ≤ k) (w : Perm (Fin (n + 1)))
    (hw : lastDescentPos w = k) (j : Fin (n + 2)) (hj : j.val < k) :
    lastDescentPos (insertZero w j) = k + 1 := by
  obtain ⟨hk', hlt, hasc⟩ := (lastDescentPos_eq_iff hk w).mp hw
  rw [lastDescentPos_eq_iff (by omega : 1 ≤ k + 1)]
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : (⟨k + 1, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k, hk'⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    have h2 : (⟨k + 1 - 1, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k - 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
    exact hlt
  · intro m hm1 hm2
    have h1 : (⟨m, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨m - 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    have h2 : (⟨m + 1, hm2⟩ : Fin (n + 2)) = j.succAbove ⟨m, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
    have ha : (⟨m - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    have haa := hasc (m - 1) (by omega) (by omega)
    rwa [ha] at haa

private lemma insertZero_lastDescentPos_at_pos {n k : ℕ} (w : Perm (Fin (n + 1)))
    (hw : lastDescentPos w = k) :
    lastDescentPos (insertZero w ⟨k, by have := lastDescentPos_le w; omega⟩) = k := by
  let j : Fin (n + 2) := ⟨k, by have := lastDescentPos_le w; omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hid := (lastDescentPos_eq_zero_iff_eq_one w).mp hw
    subst hid
    rw [lastDescentPos_eq_zero_iff_eq_one]
    ext i; refine Fin.cases rfl (fun a ↦ ?_) i
    have ha : a.succ = j.succAbove a := by simp [j]
    rw [ha, insertZero_apply_succAbove]; rfl
  · obtain ⟨hk', hlt, hasc⟩ := (lastDescentPos_eq_iff hk w).mp hw
    rw [lastDescentPos_eq_iff hk]
    refine ⟨by omega, ?_, ?_⟩
    · have h1 : (⟨k, by omega⟩ : Fin (n + 2)) = j := rfl
      have h2 : (⟨k - 1, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k - 1, by omega⟩ := by
        ext
        rw [Fin.succAbove_of_castSucc_lt _ _
          (Fin.lt_def.mpr (by dsimp [j]; simp; omega))]
        rfl
      rw [h1, h2, insertZero_apply_self, insertZero_apply_succAbove]
      exact Fin.succ_pos _
    · intro m hm1 hm2
      by_cases hmk : m = k
      · subst hmk
        have h1 : (⟨m, by omega⟩ : Fin (n + 2)) = j := rfl
        rw [h1, insertZero_apply_self]
        exact Fin.pos_iff_ne_zero.mpr fun hz ↦ by
          have heq := (insertZero w j).injective (hz.trans (insertZero_apply_self w j).symm)
          have := congrArg Fin.val heq; dsimp [j] at this; omega
      · have hjm : j < ⟨m, by omega⟩ := Fin.lt_def.mpr (by dsimp [j]; omega)
        have hjm1 : j < ⟨m + 1, hm2⟩ := Fin.lt_def.mpr (by dsimp [j]; omega)
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hjm.ne'
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hjm1.ne'
        have hab : a < b := Fin.succAbove_lt_succAbove_iff.mp
          (by rw [ha, hb]; exact Fin.lt_def.mpr (by simp))
        have ha_ge : k ≤ a.val := by
          have ha_lt : j < j.succAbove a := ha ▸ hjm
          by_contra hlt'
          have hcast : a.castSucc < j := Fin.lt_def.mpr (by dsimp [j]; omega)
          rw [Fin.succAbove_of_castSucc_lt j a hcast] at ha_lt
          exact lt_asymm hcast ha_lt
        rw [← ha, ← hb, insertZero_apply_succAbove, insertZero_apply_succAbove,
          Fin.succ_lt_succ_iff]
        exact lt_of_lastDescentPos_eq hk hw ha_ge hab

private lemma deleteZero_lastDescentPos_of_lt_pos {n k : ℕ} (hk : 1 ≤ k) (σ : Perm (Fin (n + 2)))
    (hσ : lastDescentPos σ = k) (hpos : (σ.symm 0).val + 1 ≤ k - 1) :
    lastDescentPos (deleteZero σ) = k - 1 := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨hk', hlt, hasc⟩ := (lastDescentPos_eq_iff hk σ).mp hσ
  rw [lastDescentPos_eq_iff (by omega : 1 ≤ k - 1)]
  refine ⟨by omega, ?_, ?_⟩
  · rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero]
    have h1 : (σ.symm 0).succAbove ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    have h2 : (σ.symm 0).succAbove ⟨k - 1 - 1, by omega⟩ = ⟨k - 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    rw [h1, h2]; exact hlt
  · intro m hm1 hm2
    rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero]
    have h1 : (σ.symm 0).succAbove ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    have h2 : (σ.symm 0).succAbove ⟨m + 1, hm2⟩ = ⟨m + 2, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    rw [h1, h2]; exact hasc (m + 1) (by omega) (by omega)

private lemma deleteZero_lastDescentPos_of_succ_pos {n k : ℕ} (hk : 1 ≤ k) (σ : Perm (Fin (n + 2)))
    (hσ : lastDescentPos σ = k) (hpos : (σ.symm 0).val + 1 = k + 1) :
    lastDescentPos (deleteZero σ) ≤ k := by
  obtain ⟨_, _, hasc⟩ := (lastDescentPos_eq_iff hk σ).mp hσ
  have hsymm : σ.symm 0 = ⟨k, by have := (σ.symm 0).isLt; omega⟩ := Fin.ext (by dsimp; omega)
  by_contra hgt
  have hk_le : k + 1 ≤ lastDescentPos (deleteZero σ) := by omega
  obtain ⟨r', hlt', _⟩ := (lastDescentPos_eq_iff (by omega : 1 ≤ lastDescentPos (deleteZero σ))
    (deleteZero σ)).mp rfl
  let t := lastDescentPos (deleteZero σ)
  have hlt_del : deleteZero σ ⟨t, r'⟩ < deleteZero σ ⟨t - 1, by omega⟩ := hlt'
  rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero, hsymm] at hlt_del
  have h1 : (⟨k, by have := (σ.symm 0).isLt; omega⟩ : Fin (n + 2)).succAbove
      ⟨t - 1, by omega⟩ = ⟨t, by omega⟩ := by
    ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
  have h2 : (⟨k, by have := (σ.symm 0).isLt; omega⟩ : Fin (n + 2)).succAbove
      ⟨t, r'⟩ = ⟨t + 1, by omega⟩ := by
    ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
  rw [h1, h2] at hlt_del
  exact lt_asymm hlt_del (hasc t (by omega) (by omega))

private lemma hasPmpMatch_pmp132At1_at_symm_zero_of_lt {n k : ℕ} (hk : 1 ≤ k)
    (σ : Perm (Fin (n + 2))) (hσ : lastDescentPos σ = k) (hpos : (σ.symm 0).val + 1 ≤ k - 1) :
    HasPmpMatch σ MarkedPattern.pmp132At1 (σ.symm 0) := by
  obtain ⟨hk', hlt, _⟩ := (lastDescentPos_eq_iff hk σ).mp hσ
  rw [hasPmpMatch_pmp132At1_iff]
  refine ⟨⟨k - 1, by omega⟩, ⟨k, hk'⟩, Fin.lt_def.mpr (by dsimp; omega),
    Fin.lt_def.mpr (by dsimp; omega), ?_, hlt⟩
  rw [Equiv.apply_symm_apply]
  exact Fin.pos_iff_ne_zero.mpr fun h0 ↦ by
    have := congrArg Fin.val (σ.injective (h0.trans (σ.apply_symm_apply 0).symm))
    dsimp at this; omega

private lemma not_hasPmpMatch_pmp132At1_at_symm_zero_of_succ {n k : ℕ} (hk : 1 ≤ k)
    (σ : Perm (Fin (n + 2))) (hσ : lastDescentPos σ = k) (hpos : (σ.symm 0).val + 1 = k + 1) :
    ¬ HasPmpMatch σ MarkedPattern.pmp132At1 (σ.symm 0) := by
  rw [hasPmpMatch_pmp132At1_iff]
  rintro ⟨b, c, h0b, hbc, _, hcb⟩
  exact lt_asymm hcb (lt_of_lastDescentPos_eq hk hσ (by change (σ.symm 0).val < b.val at h0b; omega)
    hbc)

end ZeroInsertionThree

/-! ### 2. Refined Generating Polynomials, Recurrences, and Theorem 1 (`\label{threeone}`) -/

namespace MarkedPattern

section SectionThreeOne

/-- Refined generating polynomial `P_{n, \underline{1}23, k}(x)` summing
`x^{pmp_{\underline{1}23}(σ)}` over `σ ∈ S_n` with `lastAscentPos σ = k`. -/
noncomputable def genPoly123At1ByAscent (n k : ℕ) : Polynomial ℕ :=
  ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = k),
    Polynomial.X ^ (pmpCount σ pmp123At1)

theorem genPoly123At1ByAscent_def (n k : ℕ) :
    genPoly123At1ByAscent n k =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = k),
        Polynomial.X ^ (pmpCount σ pmp123At1) := by rfl

/-- Refined generating polynomial `P_{n, \underline{1}32, k}(x)` summing
`x^{pmp_{\underline{1}32}(σ)}` over `σ ∈ S_n` with `lastDescentPos σ = k`. -/
noncomputable def genPoly132At1ByDescent (n k : ℕ) : Polynomial ℕ :=
  ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = k),
    Polynomial.X ^ (pmpCount σ pmp132At1)

theorem genPoly132At1ByDescent_def (n k : ℕ) :
    genPoly132At1ByDescent n k =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = k),
        Polynomial.X ^ (pmpCount σ pmp132At1) := by rfl

private lemma genPoly123At1ByAscent_eq_zero_of_le {n k : ℕ} (hnk : n ≤ k) (hk : 1 ≤ k) :
    genPoly123At1ByAscent n k = 0 := by
  rw [genPoly123At1ByAscent_def]
  have hem : (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = k) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro σ hσ; simp only [Finset.mem_filter] at hσ
    have := lastAscentPos_le σ; omega
  rw [hem, Finset.sum_empty]

private lemma genPoly132At1ByDescent_eq_zero_of_le {n k : ℕ} (hnk : n ≤ k) (hk : 1 ≤ k) :
    genPoly132At1ByDescent n k = 0 := by
  rw [genPoly132At1ByDescent_def]
  have hem : (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = k) =
      ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro σ hσ; simp only [Finset.mem_filter] at hσ
    have := lastDescentPos_le σ; omega
  rw [hem, Finset.sum_empty]

/-- Decomposition `P_{n, \underline{1}23}(x) = 1 + ∑_{k=1}^{n-1} P_{n, \underline{1}23, k}(x)`. -/
theorem pmpGenPoly_pmp123At1 (n : ℕ) :
    pmp123At1.pmpGenPoly n = 1 + ∑ k ∈ Finset.Icc 1 (n - 1), genPoly123At1ByAscent n k := by
  have hpart : (Finset.univ : Finset (Perm (Fin n))) =
      (Finset.Icc 0 (n - 1)).biUnion
        (fun k ↦ Finset.univ.filter (fun σ : Perm (Fin n) ↦ lastAscentPos σ = k)) := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, true_and,
      true_iff]
    exact ⟨lastAscentPos σ, ⟨Nat.zero_le _, lastAscentPos_le σ⟩, rfl⟩
  have hdisj : (Finset.Icc 0 (n - 1) : Set ℕ).PairwiseDisjoint
      (fun k ↦ (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = k)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint ((Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = k₁))
      ((Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = k₂))
    rw [Finset.disjoint_left]
    intro σ h1 h2; simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [pmpGenPoly_def, hpart, Finset.sum_biUnion hdisj]
  have hIcc : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  congr 1
  have hrev_set : (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastAscentPos σ = 0) =
      {Fin.revPerm} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      lastAscentPos_eq_zero_iff_eq_revPerm]
  rw [hrev_set, Finset.sum_singleton]
  have hcnt : pmpCount (Fin.revPerm : Perm (Fin n)) pmp123At1 = 0 := by
    refine pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ ?_
    rw [hasPmpMatch_pmp123At1_iff]
    rintro ⟨j, _, hℓj, _, hlj, _⟩
    exact lt_asymm hlj (Fin.rev_lt_rev.mpr hℓj)
  rw [hcnt, pow_zero]

/-- Decomposition `P_{n, \underline{1}32}(x) = 1 + ∑_{k=1}^{n-1} P_{n, \underline{1}32, k}(x)`. -/
theorem pmpGenPoly_pmp132At1 (n : ℕ) :
    pmp132At1.pmpGenPoly n = 1 + ∑ k ∈ Finset.Icc 1 (n - 1), genPoly132At1ByDescent n k := by
  have hpart : (Finset.univ : Finset (Perm (Fin n))) =
      (Finset.Icc 0 (n - 1)).biUnion
        (fun k ↦ Finset.univ.filter (fun σ : Perm (Fin n) ↦ lastDescentPos σ = k)) := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, true_and,
      true_iff]
    exact ⟨lastDescentPos σ, ⟨Nat.zero_le _, lastDescentPos_le σ⟩, rfl⟩
  have hdisj : (Finset.Icc 0 (n - 1) : Set ℕ).PairwiseDisjoint
      (fun k ↦ (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = k)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint
      ((Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = k₁))
      ((Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = k₂))
    rw [Finset.disjoint_left]
    intro σ h1 h2; simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [pmpGenPoly_def, hpart, Finset.sum_biUnion hdisj]
  have hIcc : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  congr 1
  have hid_set : (Finset.univ : Finset (Perm (Fin n))).filter (fun σ ↦ lastDescentPos σ = 0) =
      {1} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      lastDescentPos_eq_zero_iff_eq_one]
  rw [hid_set, Finset.sum_singleton]
  have hcnt : pmpCount (1 : Perm (Fin n)) pmp132At1 = 0 := by
    refine pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ ?_
    rw [hasPmpMatch_pmp132At1_iff]
    rintro ⟨j, k, _, hjk, _, hkj⟩
    simp only [Equiv.Perm.one_apply] at hkj
    exact lt_asymm hjk hkj
  rw [hcnt, pow_zero]

/-- Recurrence for `\tau_1 = \underline{1}23`: for `1 ≤ k ≤ n - 1`,
`P_{n, \tau_1, k}(x) = (k - 1) x P_{n-1, \tau_1, k-1}(x) + 1 + ∑_{ℓ=1}^k P_{n-1, \tau_1, ℓ}(x)`. -/
theorem genPoly123At1ByAscent_rec (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    genPoly123At1ByAscent n k =
      ((k - 1 : ℕ) : Polynomial ℕ) * Polynomial.X * genPoly123At1ByAscent (n - 1) (k - 1) +
        1 + ∑ ℓ ∈ Finset.Icc 1 k, genPoly123At1ByAscent (n - 1) ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := rfl
  rw [hsub, genPoly123At1ByAscent_def]
  let S := (Finset.univ : Finset (Perm (Fin (m + 2)))).filter (fun σ ↦ lastAscentPos σ = k)
  let S₁ := S.filter (fun σ ↦ (σ.symm 0).val + 1 ≤ k - 1)
  let S₂ := S.filter (fun σ ↦ (σ.symm 0).val + 1 = k)
  let S₃ := S.filter (fun σ ↦ (σ.symm 0).val + 1 = m + 2)
  have hpart : S = S₁ ∪ S₂ ∪ S₃ := by
    ext σ; simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter]
    constructor
    · intro hS
      have hS' : lastAscentPos σ = k := (Finset.mem_filter.mp hS).2
      rcases pos_zero_mem_of_lastAscentPos_eq hk (by omega) hS' with hle | hlast
      · by_cases heq : (σ.symm 0).val + 1 = k
        · exact Or.inl (Or.inr ⟨hS, heq⟩)
        · exact Or.inl (Or.inl ⟨hS, by omega⟩)
      · exact Or.inr ⟨hS, hlast⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun σ h12 h3 ↦ by
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  change ∑ σ ∈ S, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp123At1) = _
  rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]
  have hsum1 : ∑ σ ∈ S₁, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp123At1) =
      ((k - 1 : ℕ) : Polynomial ℕ) * Polynomial.X * genPoly123At1ByAscent (m + 1) (k - 1) := by
    rw [genPoly123At1ByAscent_def]
    let W₁ := (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
      (fun w ↦ lastAscentPos w = k - 1)
    let J₁ := Finset.Icc 1 (k - 1)
    have hcard : J₁.card = k - 1 := by dsimp [J₁]; rw [Nat.card_Icc]; omega
    have hprod : ∑ p ∈ J₁ ×ˢ W₁,
        (Polynomial.X : Polynomial ℕ) ^ (pmpCount p.2 pmp123At1 + 1) =
        ((k - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
          ∑ w ∈ W₁, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp123At1) := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_const, hcard, nsmul_eq_mul, pow_succ, ← Finset.sum_mul]
      ring
    rw [← hprod]
    refine (Finset.sum_bij (fun p hp ↦ insertZero p.2 ⟨p.1 - 1, by
        simp only [Finset.mem_product, J₁, Finset.mem_Icc] at hp; omega⟩) ?_ ?_ ?_ ?_).symm
    · rintro ⟨t, w⟩ hp
      simp only [Finset.mem_product, J₁, W₁, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      rcases hp with ⟨⟨ht1, ht2⟩, hw⟩
      let j : Fin (m + 2) := ⟨t - 1, by omega⟩
      have hk2 : 2 ≤ k := by omega
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlast : lastAscentPos (insertZero w j) = k := by
        simpa [Nat.sub_add_cancel hk] using
          insertZero_lastAscentPos_of_lt_pos (by omega : 1 ≤ k - 1) w hw j (by dsimp [j]; omega)
      refine ⟨hlast, ?_⟩
      rw [insertZero_symm_zero]; dsimp [j]; omega
    · rintro ⟨t₁, w₁⟩ hp₁ ⟨t₂, w₂⟩ hp₂ h
      simp only [Finset.mem_product, J₁, Finset.mem_Icc] at hp₁ hp₂
      have h0 : (insertZero w₁ ⟨t₁ - 1, by omega⟩).symm 0 =
          (insertZero w₂ ⟨t₂ - 1, by omega⟩).symm 0 := congrArg (fun p ↦ p.symm 0) h
      simp only [insertZero_symm_zero] at h0
      have ht_eq : t₁ = t₂ := by have := congrArg Fin.val h0; dsimp at this; omega
      subst ht_eq
      have hw_eq : w₁ = w₂ := by
        have := congrArg deleteZero h; simpa only [deleteZero_insertZero] using this
      subst hw_eq; rfl
    · intro σ hσ
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases hσ with ⟨hσ_k, hσ_pos⟩
      refine ⟨((σ.symm 0).val + 1, deleteZero σ), ?_, ?_⟩
      · simp only [Finset.mem_product, J₁, W₁, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨⟨Nat.succ_pos _, hσ_pos⟩,
          deleteZero_lastAscentPos_of_lt_pos hk σ hσ_k hσ_pos⟩
      · have heq : (⟨(σ.symm 0).val + 1 - 1, by omega⟩ : Fin (m + 2)) = σ.symm 0 :=
          Fin.ext (by simp)
        rw [heq, insertZero_deleteZero]
    · rintro ⟨t, w⟩ hp
      simp only [Finset.mem_product, J₁, W₁, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      rcases hp with ⟨⟨ht1, ht2⟩, hw⟩
      let j : Fin (m + 2) := ⟨t - 1, by omega⟩
      have hk2 : 2 ≤ k := by omega
      have hlast : lastAscentPos (insertZero w j) = k := by
        simpa [Nat.sub_add_cancel hk] using
          insertZero_lastAscentPos_of_lt_pos (by omega : 1 ≤ k - 1) w hw j (by dsimp [j]; omega)
      have hpos : ((insertZero w j).symm 0).val + 1 ≤ k - 1 := by
        rw [insertZero_symm_zero]; dsimp [j]; omega
      have hmatch := hasPmpMatch_pmp123At1_at_symm_zero_of_lt hk (insertZero w j) hlast hpos
      rw [insertZero_symm_zero] at hmatch
      have hcnt := pmpCount_pmp123At1_insertZero_eq w j
      simp only [hmatch, ite_true] at hcnt
      rw [hcnt]
  have hsum2 : ∑ σ ∈ S₂, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp123At1) =
      1 + ∑ ℓ ∈ Finset.Icc 1 (k - 1), genPoly123At1ByAscent (m + 1) ℓ := by
    let j0 : Fin (m + 2) := ⟨k - 1, by omega⟩
    have hfilter_eq : S₂ =
        ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter
          (fun w ↦ lastAscentPos w ≤ k - 1)).image (fun w ↦ insertZero w j0) := by
      ext σ
      simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hσ_k, hpos⟩
        have hsymm : σ.symm 0 = j0 := Fin.ext (by dsimp [j0]; omega)
        refine ⟨deleteZero σ, deleteZero_lastAscentPos_of_eq_pos hk σ hσ_k hpos, ?_⟩
        conv_rhs => rw [← insertZero_deleteZero σ, hsymm]
      · rintro ⟨w, hw, rfl⟩
        have htail : ∀ a b : Fin (m + 1), j0.val ≤ a.val → a < b → w b < w a := fun a b ha hab ↦ by
          by_cases hw0 : lastAscentPos w = 0
          · have hrev := (lastAscentPos_eq_zero_iff_eq_revPerm w).mp hw0
            subst hrev; exact Fin.rev_lt_rev.mpr hab
          · exact gt_of_lastAscentPos_eq (Nat.pos_of_ne_zero hw0) rfl
              (by dsimp [j0] at ha; omega) hab
        have hj0_lt : j0.val < m + 1 := by dsimp [j0]; omega
        have hlast := insertZero_lastAscentPos_of_lt_last w j0 hj0_lt htail
        dsimp [j0] at hlast
        rw [Nat.sub_add_cancel hk] at hlast
        exact ⟨hlast, by rw [insertZero_symm_zero]; dsimp [j0]; omega⟩
    rw [hfilter_eq, Finset.sum_image]
    swap
    · intro w₁ _ w₂ _ h
      have := congrArg deleteZero h; simpa only [deleteZero_insertZero] using this
    have hsum_eq : ∑ w ∈ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
          (fun w ↦ lastAscentPos w ≤ k - 1),
        (Polynomial.X : Polynomial ℕ) ^ (pmpCount (insertZero w j0) pmp123At1) =
        ∑ w ∈ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
          (fun w ↦ lastAscentPos w ≤ k - 1),
        (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp123At1) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have htail : ∀ a b : Fin (m + 1), j0.val ≤ a.val → a < b → w b < w a := fun a b ha hab ↦ by
        by_cases hw0 : lastAscentPos w = 0
        · have hrev := (lastAscentPos_eq_zero_iff_eq_revPerm w).mp hw0
          subst hrev; exact Fin.rev_lt_rev.mpr hab
        · exact gt_of_lastAscentPos_eq (Nat.pos_of_ne_zero hw0) rfl
            (by dsimp [j0] at ha; omega) hab
      have hlast : lastAscentPos (insertZero w j0) = k := by
        simpa [j0, Nat.sub_add_cancel hk] using
          insertZero_lastAscentPos_of_lt_last w j0 (by dsimp [j0]; omega) htail
      have hnot := not_hasPmpMatch_pmp123At1_at_symm_zero_of_eq hk (insertZero w j0) hlast
        (by rw [insertZero_symm_zero]; dsimp [j0]; omega)
      rw [insertZero_symm_zero] at hnot
      have hcnt := pmpCount_pmp123At1_insertZero_eq w j0
      simp only [hnot, ite_false, add_zero] at hcnt
      rw [hcnt]
    rw [hsum_eq]
    have hpart2 : (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun w ↦ lastAscentPos w ≤ k - 1) =
        (Finset.Icc 0 (k - 1)).biUnion (fun ℓ ↦
          (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w = ℓ)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      exact ⟨fun h ↦ ⟨lastAscentPos w, ⟨Nat.zero_le _, h⟩, rfl⟩,
        fun ⟨_, ⟨_, h⟩, heq⟩ ↦ heq ▸ h⟩
    have hdisj2 : ((Finset.Icc 0 (k - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun ℓ ↦
        (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w = ℓ)) := by
      intro ℓ₁ _ ℓ₂ _ hne
      change Disjoint
        ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w = ℓ₁))
        ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w = ℓ₂))
      rw [Finset.disjoint_left]
      intro w h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [hpart2, Finset.sum_biUnion hdisj2]
    have hIcc : Finset.Icc 0 (k - 1) = insert 0 (Finset.Icc 1 (k - 1)) := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have h0_val :
        ∑ w ∈ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w = 0),
          (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp123At1) = 1 := by
      have hrev_set :
          (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w = 0) =
            {Fin.revPerm} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          lastAscentPos_eq_zero_iff_eq_revPerm]
      rw [hrev_set, Finset.sum_singleton]
      have hcnt : pmpCount (Fin.revPerm : Perm (Fin (m + 1))) pmp123At1 = 0 := by
        refine pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ ?_
        rw [hasPmpMatch_pmp123At1_iff]
        rintro ⟨b, _, hℓb, _, hvl, _⟩
        exact lt_asymm hvl (Fin.rev_lt_rev.mpr hℓb)
      rw [hcnt, pow_zero]
    rw [h0_val]; rfl
  have hsum3 : ∑ σ ∈ S₃, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp123At1) =
      genPoly123At1ByAscent (m + 1) k := by
    by_cases hkm : k ≤ m
    · rw [genPoly123At1ByAscent_def]
      refine (Finset.sum_bij (fun w _ ↦ insertZero w (Fin.last (m + 1))) ?_ ?_ ?_ ?_).symm
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [S₃, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨insertZero_lastAscentPos_last w hw, by simp⟩
      · intro w₁ _ w₂ _ h
        have := congrArg deleteZero h; simpa only [deleteZero_insertZero] using this
      · intro σ hσ
        simp only [S₃, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hsymm : σ.symm 0 = Fin.last (m + 1) := Fin.ext (by simp; omega)
        refine ⟨deleteZero σ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact deleteZero_lastAscentPos_of_last hk σ hσ.1 hσ.2
        · conv_rhs => rw [← insertZero_deleteZero σ, hsymm]
      · intro w _
        have hnot : ¬ HasPmpMatch (insertZero w (Fin.last (m + 1))) MarkedPattern.pmp123At1
            (Fin.last (m + 1)) := by
          rw [hasPmpMatch_pmp123At1_iff]
          rintro ⟨b, _, hlb, _⟩
          exact not_lt_of_ge (Fin.le_last b) hlb
        have hcnt := pmpCount_pmp123At1_insertZero_eq w (Fin.last (m + 1))
        simp only [hnot, ite_false, add_zero] at hcnt
        rw [hcnt]
    · have heq : k = m + 1 := by omega
      subst heq
      have hS3_empty : S₃ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ
        simp only [S₃, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        obtain ⟨_, hlt, _⟩ := (lastAscentPos_eq_iff hk σ).mp hσ.1
        have h0 : σ ⟨m + 1, by omega⟩ = 0 := by
          have : (⟨m + 1, by omega⟩ : Fin (m + 2)) = σ.symm 0 := Fin.ext (by dsimp; omega)
          rw [this, Equiv.apply_symm_apply]
        rw [h0] at hlt
        exact Fin.not_lt_zero _ hlt
      rw [hS3_empty, Finset.sum_empty, genPoly123At1ByAscent_eq_zero_of_le (le_refl _) hk]
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hk_not : k ∉ Finset.Icc 1 (k - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
  rw [hsum1, hsum2, hsum3, hIcc, Finset.sum_insert hk_not]
  ring

/-- Recurrence for `\tau_2 = \underline{1}32`: for `1 ≤ k ≤ n - 1`,
`P_{n, \tau_2, k}(x) = (k - 1) x P_{n-1, \tau_2, k-1}(x) + 1 + ∑_{ℓ=1}^k P_{n-1, \tau_2, ℓ}(x)`. -/
theorem genPoly132At1ByDescent_rec (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    genPoly132At1ByDescent n k =
      ((k - 1 : ℕ) : Polynomial ℕ) * Polynomial.X * genPoly132At1ByDescent (n - 1) (k - 1) +
        1 + ∑ ℓ ∈ Finset.Icc 1 k, genPoly132At1ByDescent (n - 1) ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := rfl
  rw [hsub, genPoly132At1ByDescent_def]
  let S := (Finset.univ : Finset (Perm (Fin (m + 2)))).filter (fun σ ↦ lastDescentPos σ = k)
  let S₁ := S.filter (fun σ ↦ (σ.symm 0).val + 1 ≤ k - 1)
  let S₂ := S.filter (fun σ ↦ (σ.symm 0).val + 1 = k + 1)
  have hpart : S = S₁ ∪ S₂ := by
    ext σ; simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
    constructor
    · intro hS
      have hS' : lastDescentPos σ = k := (Finset.mem_filter.mp hS).2
      rcases pos_zero_mem_of_lastDescentPos_eq hk (by omega) hS' with hle | heq
      · exact Or.inl ⟨hS, hle⟩
      · exact Or.inr ⟨hS, heq⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  change ∑ σ ∈ S, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp132At1) = _
  rw [hpart, Finset.sum_union hd12]
  have hsum1 : ∑ σ ∈ S₁, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp132At1) =
      ((k - 1 : ℕ) : Polynomial ℕ) * Polynomial.X * genPoly132At1ByDescent (m + 1) (k - 1) := by
    rw [genPoly132At1ByDescent_def]
    let W₁ := (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
      (fun w ↦ lastDescentPos w = k - 1)
    let J₁ := Finset.Icc 1 (k - 1)
    have hcard : J₁.card = k - 1 := by dsimp [J₁]; rw [Nat.card_Icc]; omega
    have hprod : ∑ p ∈ J₁ ×ˢ W₁,
        (Polynomial.X : Polynomial ℕ) ^ (pmpCount p.2 pmp132At1 + 1) =
        ((k - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
          ∑ w ∈ W₁, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp132At1) := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_const, hcard, nsmul_eq_mul, pow_succ, ← Finset.sum_mul]
      ring
    rw [← hprod]
    refine (Finset.sum_bij (fun p hp ↦ insertZero p.2 ⟨p.1 - 1, by
        simp only [Finset.mem_product, J₁, Finset.mem_Icc] at hp; omega⟩) ?_ ?_ ?_ ?_).symm
    · rintro ⟨t, w⟩ hp
      simp only [Finset.mem_product, J₁, W₁, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      rcases hp with ⟨⟨ht1, ht2⟩, hw⟩
      let j : Fin (m + 2) := ⟨t - 1, by omega⟩
      have hk2 : 2 ≤ k := by omega
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlast : lastDescentPos (insertZero w j) = k := by
        simpa [Nat.sub_add_cancel hk] using
          insertZero_lastDescentPos_of_lt_pos (by omega : 1 ≤ k - 1) w hw j (by dsimp [j]; omega)
      refine ⟨hlast, ?_⟩
      rw [insertZero_symm_zero]; dsimp [j]; omega
    · rintro ⟨t₁, w₁⟩ hp₁ ⟨t₂, w₂⟩ hp₂ h
      simp only [Finset.mem_product, J₁, Finset.mem_Icc] at hp₁ hp₂
      have h0 : (insertZero w₁ ⟨t₁ - 1, by omega⟩).symm 0 =
          (insertZero w₂ ⟨t₂ - 1, by omega⟩).symm 0 := congrArg (fun p ↦ p.symm 0) h
      simp only [insertZero_symm_zero] at h0
      have ht_eq : t₁ = t₂ := by have := congrArg Fin.val h0; dsimp at this; omega
      subst ht_eq
      have hw_eq : w₁ = w₂ := by
        have := congrArg deleteZero h; simpa only [deleteZero_insertZero] using this
      subst hw_eq; rfl
    · intro σ hσ
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases hσ with ⟨hσ_k, hσ_pos⟩
      refine ⟨((σ.symm 0).val + 1, deleteZero σ), ?_, ?_⟩
      · simp only [Finset.mem_product, J₁, W₁, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨⟨Nat.succ_pos _, hσ_pos⟩,
          deleteZero_lastDescentPos_of_lt_pos hk σ hσ_k hσ_pos⟩
      · have heq : (⟨(σ.symm 0).val + 1 - 1, by omega⟩ : Fin (m + 2)) = σ.symm 0 :=
          Fin.ext (by simp)
        rw [heq, insertZero_deleteZero]
    · rintro ⟨t, w⟩ hp
      simp only [Finset.mem_product, J₁, W₁, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      rcases hp with ⟨⟨ht1, ht2⟩, hw⟩
      let j : Fin (m + 2) := ⟨t - 1, by omega⟩
      have hk2 : 2 ≤ k := by omega
      have hlast : lastDescentPos (insertZero w j) = k := by
        simpa [Nat.sub_add_cancel hk] using
          insertZero_lastDescentPos_of_lt_pos (by omega : 1 ≤ k - 1) w hw j (by dsimp [j]; omega)
      have hpos : ((insertZero w j).symm 0).val + 1 ≤ k - 1 := by
        rw [insertZero_symm_zero]; dsimp [j]; omega
      have hmatch := hasPmpMatch_pmp132At1_at_symm_zero_of_lt hk (insertZero w j) hlast hpos
      rw [insertZero_symm_zero] at hmatch
      have hcnt := pmpCount_pmp132At1_insertZero_eq w j
      simp only [hmatch, ite_true] at hcnt
      rw [hcnt]
  have hsum2 : ∑ σ ∈ S₂, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp132At1) =
      1 + ∑ ℓ ∈ Finset.Icc 1 k, genPoly132At1ByDescent (m + 1) ℓ := by
    let j0 : Fin (m + 2) := ⟨k, by omega⟩
    have hfilter_eq : S₂ =
        ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter
          (fun w ↦ lastDescentPos w ≤ k)).image (fun w ↦ insertZero w j0) := by
      ext σ
      simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hσ_k, hpos⟩
        have hsymm : σ.symm 0 = j0 := Fin.ext (by dsimp [j0]; omega)
        refine ⟨deleteZero σ, deleteZero_lastDescentPos_of_succ_pos hk σ hσ_k hpos, ?_⟩
        conv_rhs => rw [← insertZero_deleteZero σ, hsymm]
      · rintro ⟨w, hw, rfl⟩
        have htail : ∀ a b : Fin (m + 1), j0.val ≤ a.val → a < b → w a < w b :=
          fun a b ha hab ↦ by
            by_cases hw0 : lastDescentPos w = 0
            · have hid := (lastDescentPos_eq_zero_iff_eq_one w).mp hw0
              subst hid; exact hab
            · exact lt_of_lastDescentPos_eq (Nat.pos_of_ne_zero hw0) rfl
                (by dsimp [j0] at ha; omega) hab
        exact ⟨insertZero_lastDescentPos_of_gt_eq w j0 hk htail,
          by rw [insertZero_symm_zero]⟩
    rw [hfilter_eq, Finset.sum_image]
    swap
    · intro w₁ _ w₂ _ h
      have := congrArg deleteZero h; simpa only [deleteZero_insertZero] using this
    have hsum_eq : ∑ w ∈ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
          (fun w ↦ lastDescentPos w ≤ k),
        (Polynomial.X : Polynomial ℕ) ^ (pmpCount (insertZero w j0) pmp132At1) =
        ∑ w ∈ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
          (fun w ↦ lastDescentPos w ≤ k),
        (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp132At1) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have htail : ∀ a b : Fin (m + 1), j0.val ≤ a.val → a < b → w a < w b :=
        fun a b ha hab ↦ by
          by_cases hw0 : lastDescentPos w = 0
          · have hid := (lastDescentPos_eq_zero_iff_eq_one w).mp hw0
            subst hid; exact hab
          · exact lt_of_lastDescentPos_eq (Nat.pos_of_ne_zero hw0) rfl
              (by dsimp [j0] at ha; omega) hab
      have hlast : lastDescentPos (insertZero w j0) = k :=
        insertZero_lastDescentPos_of_gt_eq w j0 hk htail
      have hnot := not_hasPmpMatch_pmp132At1_at_symm_zero_of_succ hk (insertZero w j0) hlast
        (by rw [insertZero_symm_zero])
      rw [insertZero_symm_zero] at hnot
      have hcnt := pmpCount_pmp132At1_insertZero_eq w j0
      simp only [hnot, ite_false, add_zero] at hcnt
      rw [hcnt]
    rw [hsum_eq]
    have hpart2 : (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun w ↦ lastDescentPos w ≤ k) =
        (Finset.Icc 0 k).biUnion (fun ℓ ↦
          (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w = ℓ)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      exact ⟨fun h ↦ ⟨lastDescentPos w, ⟨Nat.zero_le _, h⟩, rfl⟩,
        fun ⟨_, ⟨_, h⟩, heq⟩ ↦ heq ▸ h⟩
    have hdisj2 : ((Finset.Icc 0 k : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun ℓ ↦
        (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w = ℓ)) := by
      intro ℓ₁ _ ℓ₂ _ hne
      change Disjoint
        ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w = ℓ₁))
        ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w = ℓ₂))
      rw [Finset.disjoint_left]
      intro w h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [hpart2, Finset.sum_biUnion hdisj2]
    have hIcc : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have h0_val :
        ∑ w ∈ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w = 0),
          (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp132At1) = 1 := by
      have hid_set :
          (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w = 0) =
            {1} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          lastDescentPos_eq_zero_iff_eq_one]
      rw [hid_set, Finset.sum_singleton]
      have hcnt : pmpCount (1 : Perm (Fin (m + 1))) pmp132At1 = 0 := by
        refine pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ ?_
        rw [hasPmpMatch_pmp132At1_iff]
        rintro ⟨b, c, _, hbc, _, hcb⟩
        simp only [Equiv.Perm.one_apply] at hcb
        exact lt_asymm hbc hcb
      rw [hcnt, pow_zero]
    rw [h0_val]; rfl
  rw [hsum1, hsum2, add_assoc]

/-- Equality of refined generating polynomials `P_{n, \underline{1}23, k}(x)` and
`P_{n, \underline{1}32, k}(x)` for all `1 ≤ k ≤ n - 1`. -/
theorem genPoly123At1ByAscent_eq_byDescent (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    genPoly123At1ByAscent n k = genPoly132At1ByDescent n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases n with _ | _ | m
    · omega
    · omega
    · rw [genPoly123At1ByAscent_rec (m + 2) k hk hkn,
        genPoly132At1ByDescent_rec (m + 2) k hk hkn]
      have hsub : m + 2 - 1 = m + 1 := rfl
      rw [hsub]
      have h1 : ((k - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
          genPoly123At1ByAscent (m + 1) (k - 1) =
          ((k - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
            genPoly132At1ByDescent (m + 1) (k - 1) := by
        rcases eq_or_lt_of_le hk with rfl | hk2
        · simp
        · exact congrArg (((k - 1 : ℕ) : Polynomial ℕ) * Polynomial.X * ·)
            (ih (m + 1) (Nat.lt_succ_self _) (k - 1) (by omega) (by omega))
      have h2 : ∑ ℓ ∈ Finset.Icc 1 k, genPoly123At1ByAscent (m + 1) ℓ =
          ∑ ℓ ∈ Finset.Icc 1 k, genPoly132At1ByDescent (m + 1) ℓ := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Finset.mem_Icc] at hℓ
        by_cases hℓm : ℓ ≤ m
        · exact ih (m + 1) (Nat.lt_succ_self _) ℓ hℓ.1 (by omega)
        · have heq : ℓ = m + 1 := by omega
          subst heq
          rw [genPoly123At1ByAscent_eq_zero_of_le le_rfl hℓ.1,
            genPoly132At1ByDescent_eq_zero_of_le le_rfl hℓ.1]
      rw [h1, h2]

/-- The marked patterns `\underline{1}23` and `\underline{1}32` are `pmp`-Wilf equivalent
(`\underline{1}23 \equiv_{pmp} \underline{1}32`). -/
theorem isPmpWilfEquivalent_pmp123At1_pmp132At1 :
    pmp123At1.IsPmpWilfEquivalent pmp132At1 := by
  intro n
  rw [pmpGenPoly_pmp123At1 n, pmpGenPoly_pmp132At1 n]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun k hk ↦
    genPoly123At1ByAscent_eq_byDescent n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)

end SectionThreeOne

end MarkedPattern

/-! ### 3. Constructive Recursive Bijection `θ` (Figure 4, `\label{bijection1}`) -/

section BijectionThreeOne

/-- Forward recursive map `θ : Perm (Fin n) → Perm (Fin n)` transporting `lastAscentPos` to
`lastDescentPos` and `pmp_{\underline{1}23}` to `pmp_{\underline{1}32}`. -/
def thetaFirstFun : ∀ n : ℕ, Perm (Fin n) → Perm (Fin n)
  | 0, σ => σ
  | 1, σ => σ
  | n + 2, u =>
      let w := deleteZero u
      let k := lastAscentPos w
      let j := u.symm 0
      let j' : Fin (n + 2) :=
        if _hj1 : j.val < k then j
        else if _hj2 : j.val < n + 1 then ⟨j.val + 1, by omega⟩
        else ⟨k, by have := lastAscentPos_le w; omega⟩
      insertZero (thetaFirstFun (n + 1) w) j'

/-- Inverse recursive map `θ⁻¹ : Perm (Fin n) → Perm (Fin n)` of `thetaFirstFun`. -/
def thetaFirstInvFun : ∀ n : ℕ, Perm (Fin n) → Perm (Fin n)
  | 0, σ => σ
  | 1, σ => σ
  | n + 2, v =>
      let w' := deleteZero v
      let k := lastDescentPos w'
      let j' := v.symm 0
      let j : Fin (n + 2) :=
        if _hj1 : j'.val < k then j'
        else if _hj2 : j'.val = k then Fin.last (n + 1)
        else ⟨j'.val - 1, by omega⟩
      insertZero (thetaFirstInvFun (n + 1) w') j

private theorem thetaFirstFun_props : ∀ (n : ℕ) (σ : Perm (Fin n)),
    lastDescentPos (thetaFirstFun n σ) = lastAscentPos σ ∧
      pmpCount (thetaFirstFun n σ) MarkedPattern.pmp132At1 =
        pmpCount σ MarkedPattern.pmp123At1 ∧
      thetaFirstInvFun n (thetaFirstFun n σ) = σ
  | 0, σ => by
    dsimp only [thetaFirstFun, thetaFirstInvFun]
    refine ⟨?_, ?_, rfl⟩
    · have ha : lastAscentPos σ = 0 := by have := lastAscentPos_le σ; omega
      have hd : lastDescentPos σ = 0 := by have := lastDescentPos_le σ; omega
      rw [ha, hd]
    · have h1 :=
        MarkedPattern.pmpCount_eq_zero_of_forall_not σ MarkedPattern.pmp132At1 (Fin.elim0 ·)
      have h2 :=
        MarkedPattern.pmpCount_eq_zero_of_forall_not σ MarkedPattern.pmp123At1 (Fin.elim0 ·)
      rw [h1, h2]
  | 1, σ => by
    dsimp only [thetaFirstFun, thetaFirstInvFun]
    refine ⟨?_, ?_, rfl⟩
    · have ha : lastAscentPos σ = 0 := by have := lastAscentPos_le σ; omega
      have hd : lastDescentPos σ = 0 := by have := lastDescentPos_le σ; omega
      rw [ha, hd]
    · have h1 : pmpCount σ MarkedPattern.pmp132At1 = 0 :=
        MarkedPattern.pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ by
          rw [hasPmpMatch_pmp132At1_iff]; rintro ⟨b, _, h1, _⟩; omega
      have h2 : pmpCount σ MarkedPattern.pmp123At1 = 0 :=
        MarkedPattern.pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ by
          rw [hasPmpMatch_pmp123At1_iff]; rintro ⟨b, _, h1, _⟩; omega
      rw [h1, h2]
  | n + 2, u => by
    let w := deleteZero u
    let k := lastAscentPos w
    let j := u.symm 0
    have hk_le : k ≤ n := lastAscentPos_le w
    have ih := thetaFirstFun_props (n + 1) w
    let v' := thetaFirstFun (n + 1) w
    have hv'_k : lastDescentPos v' = k := ih.1
    have hu_eq : insertZero w j = u := insertZero_deleteZero u
    by_cases hj1 : j.val < k
    · have hk1 : 1 ≤ k := by omega
      have htf : thetaFirstFun (n + 2) u = insertZero v' j := by
        change insertZero v' (if _ : j.val < k then j else _) = insertZero v' j
        simp only [hj1, ↓reduceDIte]
      have hlast_u : lastAscentPos u = k + 1 := by
        rw [← hu_eq]; exact insertZero_lastAscentPos_of_lt_pos hk1 w rfl j hj1
      have hlast_v : lastDescentPos (insertZero v' j) = k + 1 :=
        insertZero_lastDescentPos_of_lt_pos hk1 v' hv'_k j hj1
      have hmu : HasPmpMatch (insertZero w j) MarkedPattern.pmp123At1 j := by
        have h := hasPmpMatch_pmp123At1_at_symm_zero_of_lt (by omega : 1 ≤ k + 1)
          (insertZero w j) (hu_eq ▸ hlast_u) (by rw [insertZero_symm_zero]; omega)
        rwa [insertZero_symm_zero] at h
      have hmv : HasPmpMatch (insertZero v' j) MarkedPattern.pmp132At1 j := by
        have h := hasPmpMatch_pmp132At1_at_symm_zero_of_lt (by omega : 1 ≤ k + 1)
          (insertZero v' j) hlast_v (by rw [insertZero_symm_zero]; omega)
        rwa [insertZero_symm_zero] at h
      have hpc_u : pmpCount u MarkedPattern.pmp123At1 =
          pmpCount w MarkedPattern.pmp123At1 + 1 := by
        rw [← hu_eq, pmpCount_pmp123At1_insertZero_eq]; simp [hmu]
      have hpc_v : pmpCount (insertZero v' j) MarkedPattern.pmp132At1 =
          pmpCount v' MarkedPattern.pmp132At1 + 1 := by
        rw [pmpCount_pmp132At1_insertZero_eq]; simp [hmv]
      have hinv : thetaFirstInvFun (n + 2) (insertZero v' j) = u := by
        dsimp only [thetaFirstInvFun]
        simp only [deleteZero_insertZero, insertZero_symm_zero, hv'_k, hj1, ↓reduceDIte]
        exact (congrArg (insertZero · j) ih.2.2).trans hu_eq
      rw [htf]
      exact ⟨hlast_v.trans hlast_u.symm, by rw [hpc_v, hpc_u, ih.2.1], hinv⟩
    · by_cases hj2 : j.val < n + 1
      · let j' : Fin (n + 2) := ⟨j.val + 1, by omega⟩
        have htf : thetaFirstFun (n + 2) u = insertZero v' j' := by
          change insertZero v' (if _ : j.val < k then j else if _ : j.val < n + 1 then
            ⟨j.val + 1, _⟩ else _) = insertZero v' j'
          simp only [hj1, hj2, ↓reduceDIte]; rfl
        have htail_w : ∀ a b : Fin (n + 1), j.val ≤ a.val → a < b → w b < w a :=
          fun a b ha hab ↦ by
            by_cases hw0 : lastAscentPos w = 0
            · have hrev := (lastAscentPos_eq_zero_iff_eq_revPerm w).mp hw0
              rw [hrev]; exact Fin.rev_lt_rev.mpr hab
            · exact gt_of_lastAscentPos_eq (Nat.pos_of_ne_zero hw0) rfl (by omega) hab
        have htail_v : ∀ a b : Fin (n + 1), j'.val ≤ a.val → a < b → v' a < v' b :=
          fun a b ha hab ↦ by
            by_cases hv0 : lastDescentPos v' = 0
            · have hid := (lastDescentPos_eq_zero_iff_eq_one v').mp hv0
              rw [hid]; exact hab
            · exact lt_of_lastDescentPos_eq (Nat.pos_of_ne_zero hv0) rfl
                (by dsimp [j'] at ha; omega) hab
        have hlast_u : lastAscentPos u = j.val + 1 := by
          rw [← hu_eq]; exact insertZero_lastAscentPos_of_lt_last w j hj2 htail_w
        have hlast_v : lastDescentPos (insertZero v' j') = j.val + 1 :=
          insertZero_lastDescentPos_of_gt_eq v' j' (by dsimp [j']; omega) htail_v
        have hmu : ¬ HasPmpMatch (insertZero w j) MarkedPattern.pmp123At1 j := by
          rw [hasPmpMatch_pmp123At1_iff]
          rintro ⟨b, c, hjb, hbc, _, hvbc⟩
          exact lt_asymm hvbc (gt_of_lastAscentPos_eq (Nat.succ_pos _) (hu_eq ▸ hlast_u)
            (by change j.val < b.val at hjb; omega) hbc)
        have hmv : ¬ HasPmpMatch (insertZero v' j') MarkedPattern.pmp132At1 j' := by
          have h := not_hasPmpMatch_pmp132At1_at_symm_zero_of_succ (Nat.succ_pos j.val)
            (insertZero v' j') (by simpa [j'] using hlast_v)
            (by rw [insertZero_symm_zero])
          rwa [insertZero_symm_zero] at h
        have hpc_u : pmpCount u MarkedPattern.pmp123At1 =
            pmpCount w MarkedPattern.pmp123At1 := by
          rw [← hu_eq, pmpCount_pmp123At1_insertZero_eq]; simp [hmu]
        have hpc_v : pmpCount (insertZero v' j') MarkedPattern.pmp132At1 =
            pmpCount v' MarkedPattern.pmp132At1 := by
          rw [pmpCount_pmp132At1_insertZero_eq]; simp [hmv]
        have hinv : thetaFirstInvFun (n + 2) (insertZero v' j') = u := by
          have hnot1 : ¬ j'.val < k := by dsimp [j']; omega
          have hnot2 : ¬ j'.val = k := by dsimp [j']; omega
          have hj_eq : (⟨j'.val - 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext (by simp [j'])
          dsimp only [thetaFirstInvFun]
          simp only [deleteZero_insertZero, insertZero_symm_zero, hv'_k, hnot1, hnot2, ↓reduceDIte,
            hj_eq]
          exact (congrArg (insertZero · j) ih.2.2).trans hu_eq
        rw [htf]
        exact ⟨hlast_v.trans hlast_u.symm, by rw [hpc_v, hpc_u, ih.2.1], hinv⟩
      · have hj_last : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
        let j' : Fin (n + 2) := ⟨k, by omega⟩
        have htf : thetaFirstFun (n + 2) u = insertZero v' j' := by
          change insertZero v' (if _ : j.val < k then j else if _ : j.val < n + 1 then _ else
            ⟨k, _⟩) = insertZero v' j'
          simp only [hj1, hj2, ↓reduceDIte]; rfl
        have hlast_u : lastAscentPos u = k := by
          rw [← hu_eq, hj_last]; exact insertZero_lastAscentPos_last w rfl
        have hlast_v : lastDescentPos (insertZero v' j') = k := by
          simpa only [j', hv'_k] using insertZero_lastDescentPos_at_pos v' hv'_k
        have hmu : ¬ HasPmpMatch (insertZero w j) MarkedPattern.pmp123At1 j := by
          rw [hj_last, hasPmpMatch_pmp123At1_iff]
          rintro ⟨b, _, hjb, _⟩; exact not_lt_of_ge (Fin.le_last b) hjb
        have hmv : ¬ HasPmpMatch (insertZero v' j') MarkedPattern.pmp132At1 j' := by
          rw [hasPmpMatch_pmp132At1_iff]
          rintro ⟨b, c, hjb, hbc, _, hcb⟩
          by_cases hk0 : k = 0
          · have hv1 : v' = 1 := (lastDescentPos_eq_zero_iff_eq_one v').mp (hv'_k.trans hk0)
            have hj0 : j' = 0 := Fin.ext hk0
            have hiv1 : insertZero v' j' = 1 := by
              rw [hj0, hv1]; ext i; refine Fin.cases rfl (fun a ↦ ?_) i
              have ha : a.succ = (0 : Fin (n + 2)).succAbove a := by simp
              rw [ha, insertZero_apply_succAbove]; rfl
            rw [hiv1] at hcb; simp only [Equiv.Perm.one_apply] at hcb
            exact lt_asymm hbc hcb
          · exact lt_asymm hcb (lt_of_lastDescentPos_eq (Nat.pos_of_ne_zero hk0) hlast_v
              (by change j'.val < b.val at hjb; dsimp [j'] at hjb; omega) hbc)
        have hpc_u : pmpCount u MarkedPattern.pmp123At1 =
            pmpCount w MarkedPattern.pmp123At1 := by
          rw [← hu_eq, pmpCount_pmp123At1_insertZero_eq]; simp [hmu]
        have hpc_v : pmpCount (insertZero v' j') MarkedPattern.pmp132At1 =
            pmpCount v' MarkedPattern.pmp132At1 := by
          rw [pmpCount_pmp132At1_insertZero_eq]; simp [hmv]
        have hinv : thetaFirstInvFun (n + 2) (insertZero v' j') = u := by
          have heq2 : j'.val = k := rfl
          dsimp only [thetaFirstInvFun]
          simp only [deleteZero_insertZero, insertZero_symm_zero, hv'_k, heq2, lt_irrefl,
            ↓reduceDIte, ← hj_last]
          exact (congrArg (insertZero · j) ih.2.2).trans hu_eq
        rw [htf]
        exact ⟨hlast_v.trans hlast_u.symm, by rw [hpc_v, hpc_u, ih.2.1], hinv⟩

private theorem thetaFirst_right_inv : ∀ (n : ℕ) (v : Perm (Fin n)),
    thetaFirstFun n (thetaFirstInvFun n v) = v
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, v => by
    let w' := deleteZero v
    let k := lastDescentPos w'
    let j' := v.symm 0
    have hk_le : k ≤ n := lastDescentPos_le w'
    have ih := thetaFirst_right_inv (n + 1) w'
    let w := thetaFirstInvFun (n + 1) w'
    have hw_eq : thetaFirstFun (n + 1) w = w' := ih
    have hw_k : lastAscentPos w = k := by
      have h := (thetaFirstFun_props (n + 1) w).1
      rw [hw_eq] at h; exact h.symm
    have hv_eq : insertZero w' j' = v := insertZero_deleteZero v
    by_cases hj1 : j'.val < k
    · have hti : thetaFirstInvFun (n + 2) v = insertZero w j' := by
        change insertZero w (if _ : j'.val < k then j' else _) = insertZero w j'
        simp only [hj1, ↓reduceDIte]
      rw [hti]; dsimp only [thetaFirstFun]
      simp only [deleteZero_insertZero, insertZero_symm_zero, hw_k, hj1, ↓reduceDIte]
      exact (congrArg (insertZero · j') hw_eq).trans hv_eq
    · by_cases hj2 : j'.val = k
      · have hti : thetaFirstInvFun (n + 2) v = insertZero w (Fin.last (n + 1)) := by
          change insertZero w (if _ : j'.val < k then j' else if _ : j'.val = k then
            Fin.last (n + 1) else _) = insertZero w (Fin.last (n + 1))
          simp only [hj2, lt_irrefl, ↓reduceDIte]
        have h1 : ¬ (Fin.last (n + 1)).val < k := by simp; omega
        have h2 : ¬ (Fin.last (n + 1)).val < n + 1 := by simp
        have hj'_eq : (⟨k, by omega⟩ : Fin (n + 2)) = j' := Fin.ext hj2.symm
        rw [hti]; dsimp only [thetaFirstFun]
        simp only [deleteZero_insertZero, insertZero_symm_zero, hw_k, h1, h2, ↓reduceDIte, hj'_eq]
        exact (congrArg (insertZero · j') hw_eq).trans hv_eq
      · let j : Fin (n + 2) := ⟨j'.val - 1, by omega⟩
        have hti : thetaFirstInvFun (n + 2) v = insertZero w j := by
          change insertZero w (if _ : j'.val < k then j' else if _ : j'.val = k then _ else
            ⟨j'.val - 1, _⟩) = insertZero w j
          simp only [hj1, hj2, ↓reduceDIte]; rfl
        have h1 : ¬ j.val < k := by dsimp [j]; omega
        have h2 : j.val < n + 1 := by dsimp [j]; omega
        have hj'_eq : (⟨j.val + 1, by omega⟩ : Fin (n + 2)) = j' := Fin.ext (by dsimp [j]; omega)
        rw [hti]; dsimp only [thetaFirstFun]
        simp only [deleteZero_insertZero, insertZero_symm_zero, hw_k, h1, h2, ↓reduceDIte, hj'_eq]
        exact (congrArg (insertZero · j') hw_eq).trans hv_eq

/-- Explicit recursive bijection `θ : Perm (Fin n) ≃ Perm (Fin n)` sending `lastAscentPos` to
`lastDescentPos` and `pmp_{\underline{1}23}` to `pmp_{\underline{1}32}`. -/
def thetaFirstEquiv (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) where
  toFun := thetaFirstFun n
  invFun := thetaFirstInvFun n
  left_inv σ := (thetaFirstFun_props n σ).2.2
  right_inv v := thetaFirst_right_inv n v

@[simp] theorem thetaFirstEquiv_apply (n : ℕ) (σ : Perm (Fin n)) :
    thetaFirstEquiv n σ = thetaFirstFun n σ := by rfl

@[simp] theorem thetaFirstEquiv_symm_apply (n : ℕ) (v : Perm (Fin n)) :
    (thetaFirstEquiv n).symm v = thetaFirstInvFun n v := by rfl

/-- `thetaFirstEquiv` maps `lastAscentPos σ` to `lastDescentPos (thetaFirstEquiv n σ)`. -/
theorem lastDescentPos_thetaFirstEquiv (n : ℕ) (σ : Perm (Fin n)) :
    lastDescentPos (thetaFirstEquiv n σ) = lastAscentPos σ :=
  (thetaFirstFun_props n σ).1

/-- `thetaFirstEquiv` preserves the `pmp` statistic from `\underline{1}23` to `\underline{1}32`:
`pmp_{\underline{1}32}(θ(σ)) = pmp_{\underline{1}23}(σ)`. -/
theorem pmpCount_pmp132At1_thetaFirstEquiv (n : ℕ) (σ : Perm (Fin n)) :
    pmpCount (thetaFirstEquiv n σ) MarkedPattern.pmp132At1 =
      pmpCount σ MarkedPattern.pmp123At1 :=
  (thetaFirstFun_props n σ).2.1

/-- Concrete evaluation on `S_2`: `θ(12) = 21`. -/
theorem thetaFirstEquiv_fin2_one : thetaFirstEquiv 2 1 = Fin.revPerm := by
  ext x; fin_cases x <;> decide

/-- Concrete evaluation on `S_3`: `θ(231) = 312`. -/
theorem thetaFirstEquiv_fin3_231 :
    thetaFirstEquiv 3
        (PatternPerm.ofList [2, 3, 1] (by decide) (by decide) (by decide)).perm =
      (PatternPerm.ofList [3, 1, 2] (by decide) (by decide) (by decide)).perm := by
  ext x; fin_cases x <;> decide

/-- Concrete evaluation on `S_4`: `θ(1342) = 1423`. -/
theorem thetaFirstEquiv_fin4_1342 :
    thetaFirstEquiv 4
        (PatternPerm.ofList [1, 3, 4, 2] (by decide) (by decide) (by decide)).perm =
      (PatternPerm.ofList [1, 4, 2, 3] (by decide) (by decide) (by decide)).perm := by
  ext x; fin_cases x <;> decide

end BijectionThreeOne

end Papers.arxiv_2102_03867
