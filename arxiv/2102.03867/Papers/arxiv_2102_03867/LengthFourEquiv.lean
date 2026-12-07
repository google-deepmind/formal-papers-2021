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
# Recurrences for `1\underline{2}34` (Lemma 23)

Formalization of Lemma 23 (`\label{recur_t1}`) of Section 4.2 of Jeffrey B. Remmel and
Sittipong Thamrongpairoj, *Positional Marked Patterns in Permutations*, `arXiv:2102.03867v4`
(`pmp.tex`), establishing the exact recurrences for the refined
generating polynomials `P_{n, 1\underline{2}34, s, t}(x)`.

## Main declarations

- `MarkedPattern.genPoly1234At2ByAscentMin_rec_last`: `P_{n, τ_1, s, n}(x)`.
- `MarkedPattern.genPoly1234At2ByAscentMin_rec_diag`: `P_{n, τ_1, s, s}(x)`.
- `MarkedPattern.genPoly1234At2ByAscentMin_rec_lt` and
  `MarkedPattern.genPoly1234At2ByAscentMin_rec_lt_literal`: interior recurrence for
  `P_{n, τ_1, s, t}(x)` (`1 ≤ t < s ≤ n - 1`).

## Source correspondence

Corresponds to Section 4.2 (`pmp.tex` lines 1254–1303), Lemma 23 (`\label{recur_t1}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

namespace MarkedPattern

/-! ### 1. Lemma 23: Recurrences for `1\underline{2}34` -/

section Lemma20

private lemma insertZero_lastAscentPos_of_last {n s : ℕ} (w : Perm (Fin (n + 1)))
    (hs : 1 ≤ s) (_hsn : s ≤ n) (hw : lastAscentPos w = s) :
    lastAscentPos (insertZero w (Fin.last (n + 1))) = s := by
  obtain ⟨hs', hlt, hdesc⟩ := (lastAscentPos_eq_iff hs w).mp hw
  rw [lastAscentPos_eq_iff hs]
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : (⟨s - 1, by omega⟩ : Fin (n + 2)) =
        (Fin.last (n + 1)).succAbove ⟨s - 1, by omega⟩ := by simp
    have h2 : (⟨s, by omega⟩ : Fin (n + 2)) =
        (Fin.last (n + 1)).succAbove ⟨s, hs'⟩ := by simp
    rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
    exact hlt
  · intro k hk1 hk2
    by_cases hkn : k + 1 = n + 1
    · have hk_eq : (⟨k, by omega⟩ : Fin (n + 2)) =
          (Fin.last (n + 1)).succAbove ⟨k, by omega⟩ := by simp
      have hk1_eq : (⟨k + 1, hk2⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext (by dsimp; omega)
      rw [hk1_eq, hk_eq, insertZero_apply_self, insertZero_apply_succAbove]
      exact Fin.succ_pos _
    · have hk1_lt : k + 1 < n + 1 := by omega
      have h1 : (⟨k + 1, hk2⟩ : Fin (n + 2)) =
          (Fin.last (n + 1)).succAbove ⟨k + 1, hk1_lt⟩ := by simp
      have h2 : (⟨k, by omega⟩ : Fin (n + 2)) =
          (Fin.last (n + 1)).succAbove ⟨k, by omega⟩ := by simp
      rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
      exact hdesc k hk1 hk1_lt

private lemma deleteZero_lastAscentPos_of_last {n s : ℕ} (σ : Perm (Fin (n + 2)))
    (hs : 1 ≤ s) (_hsn : s ≤ n) (hσ : lastAscentPos σ = s)
    (hlast : σ.symm 0 = Fin.last (n + 1)) :
    lastAscentPos (deleteZero σ) = s := by
  obtain ⟨hs', hlt, hdesc⟩ := (lastAscentPos_eq_iff hs σ).mp hσ
  rw [lastAscentPos_eq_iff hs]
  refine ⟨by omega, ?_, ?_⟩
  · rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero, hlast]
    simpa [Fin.succAbove_last] using hlt
  · intro k hk1 hk2
    rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero, hlast]
    simpa [Fin.succAbove_last] using hdesc k hk1 (by omega)

/-- Boundary recurrence at `t = n` for `1\underline{2}34`: for `1 ≤ s ≤ n - 1`,
`P_{n, τ_1, s, n}(x) = P_{n-1, τ_1, s}(x)` when `s < n - 1`, and `0` when `s = n - 1`. -/
theorem genPoly1234At2ByAscentMin_rec_last (n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n - 1) :
    genPoly1234At2ByAscentMin n s n =
      if s < n - 1 then genPoly1234At2ByAscent (n - 1) s else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  change genPoly1234At2ByAscentMin (m + 2) s (m + 2) =
    if s < m + 1 then genPoly1234At2ByAscent (m + 1) s else 0
  split_ifs with hslt
  · rw [genPoly1234At2ByAscentMin_succ, genPoly1234At2ByAscent_def]
    refine (Finset.sum_bij (fun w _ ↦ insertZero w (Fin.last (m + 1))) ?_
      (fun w₁ _ w₂ _ h ↦ ?_) ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨insertZero_lastAscentPos_of_last w hs (by omega) hw, by simp⟩
    · have := congrArg deleteZero h
      simpa only [deleteZero_insertZero] using this
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hsymm : σ.symm 0 = Fin.last (m + 1) := Fin.ext (by simp; omega)
      refine ⟨deleteZero σ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact deleteZero_lastAscentPos_of_last σ hs (by omega) hσ.1 hsymm
      · conv_rhs => rw [← insertZero_deleteZero σ, hsymm]
    · intro w _
      rw [pmpCount_pmp1234At2_insertZero_last]
  · have heq : s = m + 1 := by omega
    subst heq
    rw [genPoly1234At2ByAscentMin_succ]
    have hempty : ((Finset.univ : Finset (Perm (Fin (m + 2)))).filter
        (fun σ ↦ lastAscentPos σ = m + 1 ∧ (σ.symm 0).val + 1 = m + 2)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨_, hlt, _⟩ := (lastAscentPos_eq_iff hs σ).mp hσ.1
      have h0 : σ ⟨m + 1, by omega⟩ = 0 := by
        have : (⟨m + 1, by omega⟩ : Fin (m + 2)) = σ.symm 0 := Fin.ext (by dsimp; omega)
        rw [this, Equiv.apply_symm_apply]
      rw [h0] at hlt
      exact Fin.not_lt_zero _ hlt
    rw [hempty, Finset.sum_empty]

private lemma insertZero_lastAscentPos_of_eq {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n + 1)
    (w : Perm (Fin (n + 1))) (_hw : lastAscentPos w ≤ s - 1)
    (htail : ∀ k l : Fin (n + 1), s - 1 ≤ k.val → k < l → w l < w k) :
    lastAscentPos (insertZero w ⟨s - 1, by omega⟩) = s := by
  let j : Fin (n + 2) := ⟨s - 1, by omega⟩
  rw [lastAscentPos_eq_iff hs]
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : (⟨s - 1, by omega⟩ : Fin (n + 2)) = j := rfl
    rw [h1, insertZero_apply_self]
    exact Fin.pos_iff_ne_zero.mpr fun hz ↦ by
      have heq := (insertZero w j).injective (hz.trans (insertZero_apply_self w j).symm)
      have := congrArg Fin.val heq; dsimp [j] at this; omega
  · intro k hk1 hk2
    have hkj : j < ⟨k, by omega⟩ := Fin.lt_def.mpr (by dsimp [j]; omega)
    have hkl : j < ⟨k + 1, hk2⟩ := Fin.lt_def.mpr (by dsimp [j]; omega)
    have hk_ne : (⟨k, by omega⟩ : Fin (n + 2)) ≠ j := hkj.ne'
    have hkl_ne : (⟨k + 1, hk2⟩ : Fin (n + 2)) ≠ j := hkl.ne'
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hk_ne
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hkl_ne
    have hab : a < b := Fin.succAbove_lt_succAbove_iff.mp (by
      rw [ha, hb]; exact Fin.lt_def.mpr (by simp))
    have ha_ge : s - 1 ≤ a.val := by
      have ha_lt : j < j.succAbove a := ha ▸ hkj
      by_contra hlt
      have hcast : a.castSucc < j := Fin.lt_def.mpr (by dsimp [j]; omega)
      rw [Fin.succAbove_of_castSucc_lt j a hcast] at ha_lt
      exact lt_asymm hcast ha_lt
    rw [← ha, ← hb, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
    exact htail a b ha_ge hab

private lemma lastAscentPos_deleteZero_of_eq_diag {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n + 1)
    (σ : Perm (Fin (n + 2))) (hσ : lastAscentPos σ = s) (hpos : (σ.symm 0).val + 1 = s) :
    lastAscentPos (deleteZero σ) ≤ s - 1 := by
  obtain ⟨hs', _, hdesc⟩ := (lastAscentPos_eq_iff hs σ).mp hσ
  have hsymm : σ.symm 0 = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  by_contra hgt
  have hs1 : s ≤ lastAscentPos (deleteZero σ) := by omega
  obtain ⟨r', hlt', _⟩ := (lastAscentPos_eq_iff (by omega : 1 ≤ lastAscentPos (deleteZero σ))
    (deleteZero σ)).mp rfl
  let t := lastAscentPos (deleteZero σ)
  have ht_pos : 1 ≤ t := by omega
  have hlt_del : deleteZero σ ⟨t - 1, by omega⟩ < deleteZero σ ⟨t, r'⟩ := hlt'
  rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero, hsymm] at hlt_del
  have h1 : (⟨s - 1, by omega⟩ : Fin (n + 2)).succAbove ⟨t - 1, by omega⟩ = ⟨t, by omega⟩ := by
    ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
  have h2 : (⟨s - 1, by omega⟩ : Fin (n + 2)).succAbove ⟨t, r'⟩ = ⟨t + 1, by omega⟩ := by
    ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
  rw [h1, h2] at hlt_del
  exact lt_asymm hlt_del (hdesc t (by omega) (by omega))

/-- Diagonal recurrence at `t = s` for `1\underline{2}34`: for `1 ≤ s ≤ n - 1`,
`P_{n, τ_1, s, s}(x) = 1 + ∑_{j=1}^{s-1} P_{n-1, τ_1, j}(x)`. -/
theorem genPoly1234At2ByAscentMin_rec_diag (n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n - 1) :
    genPoly1234At2ByAscentMin n s s =
      1 + ∑ j ∈ Finset.Icc 1 (s - 1), genPoly1234At2ByAscent (n - 1) j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  change genPoly1234At2ByAscentMin (m + 2) s s =
    1 + ∑ j ∈ Finset.Icc 1 (s - 1), genPoly1234At2ByAscent (m + 1) j
  let j0 : Fin (m + 2) := ⟨s - 1, by omega⟩
  have hfilter_eq : (Finset.univ : Finset (Perm (Fin (m + 2)))).filter
      (fun σ ↦ lastAscentPos σ = s ∧ (σ.symm 0).val + 1 = s) =
      ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w ≤ s - 1)).image
        (fun w ↦ insertZero w j0) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hσ, hpos⟩
      have hsymm : σ.symm 0 = j0 := Fin.ext (by dsimp [j0]; omega)
      refine ⟨deleteZero σ, ?_, ?_⟩
      · exact lastAscentPos_deleteZero_of_eq_diag hs (by omega) σ hσ hpos
      · conv_rhs => rw [← insertZero_deleteZero σ, hsymm]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, by simp [j0]; omega⟩
      by_cases hw0 : lastAscentPos w = 0
      · have htail : ∀ k l : Fin (m + 1), s - 1 ≤ k.val → k < l → w l < w k := fun k l _ hkl ↦ by
          have hrev := (lastAscentPos_eq_zero_iff_eq_revPerm w).mp hw0
          subst hrev; exact Fin.rev_lt_rev.mpr hkl
        exact insertZero_lastAscentPos_of_eq hs (by omega) w hw htail
      · have hw_pos : 1 ≤ lastAscentPos w := Nat.pos_of_ne_zero hw0
        have htail : ∀ k l : Fin (m + 1), s - 1 ≤ k.val → k < l → w l < w k :=
          fun k l hk hkl ↦ gt_of_lastAscentPos_eq hw_pos rfl (by omega) hkl
        exact insertZero_lastAscentPos_of_eq hs (by omega) w hw htail
  rw [genPoly1234At2ByAscentMin_succ, hfilter_eq, Finset.sum_image]
  swap
  · intro w₁ _ w₂ _ h
    have := congrArg deleteZero h
    simpa only [deleteZero_insertZero] using this
  have hsum_eq : ∑ w ∈ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun w ↦ lastAscentPos w ≤ s - 1),
      (Polynomial.X : Polynomial ℕ) ^ (pmpCount (insertZero w j0) pmp1234At2) =
      ∑ w ∈ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun w ↦ lastAscentPos w ≤ s - 1),
      (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp1234At2) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have htail : ∀ k l : Fin (m + 2), j0 < k → k < l →
        insertZero w j0 l < insertZero w j0 k := fun k l hjk hkl ↦ by
      have hk_ne : k ≠ j0 := hjk.ne'
      have hl_ne : l ≠ j0 := (hjk.trans hkl).ne'
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk_ne
      obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl_ne
      have hk'l' : k' < l' := Fin.succAbove_lt_succAbove_iff.mp hkl
      have hk'_ge : s - 1 ≤ k'.val := by
        by_contra hlt
        have hcast : k'.castSucc < j0 := Fin.lt_def.mpr (by dsimp [j0]; omega)
        rw [Fin.succAbove_of_castSucc_lt j0 k' hcast] at hjk
        exact lt_asymm hcast hjk
      rw [insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
      by_cases hw0 : lastAscentPos w = 0
      · have hrev := (lastAscentPos_eq_zero_iff_eq_revPerm w).mp hw0
        subst hrev; exact Fin.rev_lt_rev.mpr hk'l'
      · exact gt_of_lastAscentPos_eq (Nat.pos_of_ne_zero hw0) rfl (by omega) hk'l'
    rw [pmpCount_pmp1234At2_insertZero_of_tail_anti w j0 htail]
  rw [hsum_eq]
  have hpart :
      (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w ≤ s - 1) =
        (Finset.Icc 0 (s - 1)).biUnion (fun j ↦
          (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w = j)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨lastAscentPos w, ⟨Nat.zero_le _, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, heq⟩ ↦ heq ▸ h⟩
  have hdisj : ((Finset.Icc 0 (s - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun j ↦
      (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w = j)) := by
    intro j₁ _ j₂ _ hne
    change Disjoint
      ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w = j₁))
      ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w = j₂))
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hIcc : Finset.Icc 0 (s - 1) = insert 0 (Finset.Icc 1 (s - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h0_not : 0 ∉ Finset.Icc 1 (s - 1) := by simp
  rw [hIcc, Finset.sum_insert h0_not]
  have h0_val :
      ∑ w ∈ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w = 0),
        (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp1234At2) = 1 := by
    have hrev_set :
        (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastAscentPos w = 0) =
          {Fin.revPerm} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        lastAscentPos_eq_zero_iff_eq_revPerm]
    rw [hrev_set, Finset.sum_singleton]
    have hcnt : pmpCount (Fin.revPerm : Perm (Fin (m + 1))) pmp1234At2 = 0 := by
      refine pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ ?_
      rw [hasPmpMatch_pmp1234At2_iff]
      rintro ⟨i, _, _, hiℓ, _, _, hvi, _⟩
      exact lt_asymm hvi (Fin.rev_lt_rev.mpr hiℓ)
    rw [hcnt, pow_zero]
  rw [h0_val]
  rfl

private lemma insertZero_lastAscentPos_of_lt {n s t : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n + 1)
    (ht : 1 ≤ t) (hts : t < s) (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (hj_val : j.val + 1 ≤ t) (hw_s : lastAscentPos w = s - 1) :
    lastAscentPos (insertZero w j) = s := by
  have hs2 : 2 ≤ s := by omega
  obtain ⟨hs', hlt, hdesc⟩ := (lastAscentPos_eq_iff (by omega : 1 ≤ s - 1) w).mp hw_s
  rw [lastAscentPos_eq_iff hs]
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : (⟨s - 1, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨s - 2, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    have h2 : (⟨s, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨s - 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
    have ha : (⟨s - 2, by omega⟩ : Fin (n + 1)) = ⟨s - 1 - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha]; exact hlt
  · intro k hk1 hk2
    have h1 : (⟨k + 1, hk2⟩ : Fin (n + 2)) = j.succAbove ⟨k, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    have h2 : (⟨k, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k - 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
    have ha : (⟨k - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
    have hdd := hdesc (k - 1) (by omega) (by omega)
    rwa [ha] at hdd

private lemma deleteZero_lastAscentPos_of_lt {n s t : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n + 1)
    (ht : 1 ≤ t) (hts : t < s) (σ : Perm (Fin (n + 2))) (hσ : lastAscentPos σ = s)
    (hpos : (σ.symm 0).val + 1 = t) (_h1 : (σ.symm 1).val + 1 ≤ t - 1) :
    lastAscentPos (deleteZero σ) = s - 1 := by
  have hs2 : 2 ≤ s := by omega
  obtain ⟨hs', hlt, hdesc⟩ := (lastAscentPos_eq_iff hs σ).mp hσ
  rw [lastAscentPos_eq_iff (by omega : 1 ≤ s - 1)]
  refine ⟨by omega, ?_, ?_⟩
  · rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero]
    have h1' : (σ.symm 0).succAbove ⟨s - 1 - 1, by omega⟩ = ⟨s - 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    have h2' : (σ.symm 0).succAbove ⟨s - 1, by omega⟩ = ⟨s, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    rw [h1', h2']; exact hlt
  · intro k hk1 hk2
    rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero]
    have h1' : (σ.symm 0).succAbove ⟨k + 1, hk2⟩ = ⟨k + 2, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    have h2' : (σ.symm 0).succAbove ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    rw [h1', h2']
    exact hdesc (k + 1) (by omega) (by omega)

private lemma pos_one_cases_of_lastAscentPos {n s t : ℕ} (hs : 1 ≤ s) (_hsn : s ≤ n + 1)
    (_ht : 1 ≤ t) (_hts : t < s) {σ : Perm (Fin (n + 2))} (hσ : lastAscentPos σ = s)
    (hpos : (σ.symm 0).val + 1 = t) :
    (σ.symm 1).val + 1 ≤ t - 1 ∨
      (t + 1 ≤ (σ.symm 1).val + 1 ∧ (σ.symm 1).val + 1 ≤ s - 1) ∨
      (σ.symm 1).val + 1 = s ∨
      (σ.symm 1).val + 1 = n + 2 := by
  have hne : (σ.symm 1).val + 1 ≠ t := fun h ↦ by
    have : σ.symm 1 = σ.symm 0 := Fin.ext (by omega)
    exact Fin.zero_ne_one (σ.symm.injective this).symm
  by_cases h1 : (σ.symm 1).val + 1 ≤ t - 1
  · exact Or.inl h1
  · by_cases h2 : (σ.symm 1).val + 1 ≤ s - 1
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · by_cases h3 : (σ.symm 1).val + 1 = s
      · exact Or.inr (Or.inr (Or.inl h3))
      · by_cases h4 : (σ.symm 1).val + 1 = n + 2
        · exact Or.inr (Or.inr (Or.inr h4))
        · exfalso
          have hlt : (σ.symm 1).val + 1 < n + 2 := by have := (σ.symm 1).isLt; omega
          obtain ⟨_, _, hdesc⟩ := (lastAscentPos_eq_iff hs σ).mp hσ
          have hanti := hdesc (σ.symm 1).val (by omega) hlt
          have h1v : σ ⟨(σ.symm 1).val, (σ.symm 1).isLt⟩ = 1 := σ.apply_symm_apply 1
          rw [h1v] at hanti
          have h0_ne : σ ⟨(σ.symm 1).val + 1, hlt⟩ ≠ 0 := fun h0 ↦ by
            have := congrArg Fin.val (σ.injective (h0.trans (σ.apply_symm_apply 0).symm))
            dsimp at this; omega
          have hval : (σ ⟨(σ.symm 1).val + 1, hlt⟩).val < 1 := hanti
          have hval0 : (σ ⟨(σ.symm 1).val + 1, hlt⟩).val = 0 := by omega
          exact h0_ne (Fin.ext hval0)

private lemma hasPmpMatch_pmp1234At2_at_symm_one_of_mid {n s t : ℕ} (hs : 1 ≤ s) (_hsn : s ≤ n + 1)
    (_ht : 1 ≤ t) {σ : Perm (Fin (n + 2))} (hσ : lastAscentPos σ = s)
    (hpos : (σ.symm 0).val + 1 = t)
    (hmid : t + 1 ≤ (σ.symm 1).val + 1 ∧ (σ.symm 1).val + 1 ≤ s - 1) :
    HasPmpMatch σ pmp1234At2 (σ.symm 1) := by
  obtain ⟨hs', hlt_asc, _⟩ := (lastAscentPos_eq_iff hs σ).mp hσ
  rw [hasPmpMatch_pmp1234At2_iff]
  refine ⟨σ.symm 0, ⟨s - 1, by omega⟩, ⟨s, hs'⟩, Fin.lt_def.mpr (by omega),
    Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega), ?_, ?_, hlt_asc⟩
  · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact Fin.zero_lt_one
  · rw [Equiv.apply_symm_apply]
    have h0_ne : σ ⟨s - 1, by omega⟩ ≠ 0 := fun h0 ↦ by
      have := congrArg Fin.val (σ.injective (h0.trans (σ.apply_symm_apply 0).symm))
      dsimp at this; omega
    have h1_ne : σ ⟨s - 1, by omega⟩ ≠ 1 := fun h1 ↦ by
      have := congrArg Fin.val (σ.injective (h1.trans (σ.apply_symm_apply 1).symm))
      dsimp at this; omega
    exact Fin.lt_def.mpr (by
      have hv0 : (σ ⟨s - 1, by omega⟩).val ≠ 0 := fun h ↦ h0_ne (Fin.ext h)
      have hv1 : (σ ⟨s - 1, by omega⟩).val ≠ 1 := fun h ↦ h1_ne (Fin.ext h)
      change 1 < (σ ⟨s - 1, by omega⟩).val; omega)

private lemma not_hasPmpMatch_pmp1234At2_at_symm_one_of_s_or_last {n s : ℕ} (hs : 1 ≤ s)
    (_hsn : s ≤ n + 1) {σ : Perm (Fin (n + 2))} (hσ : lastAscentPos σ = s)
    (hor : (σ.symm 1).val + 1 = s ∨ (σ.symm 1).val + 1 = n + 2) :
    ¬ HasPmpMatch σ pmp1234At2 (σ.symm 1) := by
  rw [hasPmpMatch_pmp1234At2_iff]
  rintro ⟨_, k, l, _, hℓk, hkl, _, _, hvl⟩
  rcases hor with hs_eq | hlast
  · have hge : s ≤ k.val := by omega
    exact lt_asymm hvl (gt_of_lastAscentPos_eq hs hσ hge hkl)
  · have := k.isLt; omega

private lemma deleteOne_lastAscentPos_and_pos {n s t : ℕ} (hs : 1 ≤ s) (_hsn : s ≤ n + 1)
    (ht : 1 ≤ t) (hts : t < s) {σ : Perm (Fin (n + 2))} (hσ : lastAscentPos σ = s)
    (hpos : (σ.symm 0).val + 1 = t) (h01 : σ.symm 0 < σ.symm 1) :
    let w := deleteZero (Equiv.swap (0 : Fin (n + 2)) 1 * σ)
    (w.symm 0).val + 1 = t ∧
    ((t + 1 ≤ (σ.symm 1).val + 1 ∧ (σ.symm 1).val + 1 ≤ s - 1) → lastAscentPos w = s - 1) ∧
    ((σ.symm 1).val + 1 = s → t ≤ lastAscentPos w ∧ lastAscentPos w ≤ s - 1) ∧
    ((σ.symm 1).val + 1 = n + 2 → s ≤ n ∧ lastAscentPos w = s) := by
  let sw : Perm (Fin (n + 2)) := Equiv.swap 0 1
  let σ' := sw * σ
  let w := deleteZero σ'
  have hσ'_0 : σ'.symm 0 = σ.symm 1 := by apply σ'.injective; simp [σ', sw]
  have hσ'_1 : σ'.symm 1 = σ.symm 0 := by apply σ'.injective; simp [σ', sw]
  have hw_eq : (σ'.symm 0).succAbove (w.symm 0) = σ.symm 0 := by
    rw [succAbove_symm_zero_deleteZero_succ, hσ'_1]
  have hw0 : (w.symm 0).val + 1 = t := by
    have hlt' : (w.symm 0).castSucc < σ'.symm 0 := by
      by_contra hge
      have hle : σ'.symm 0 ≤ (w.symm 0).castSucc := not_lt.mp hge
      have h1 : σ'.symm 0 ≤ (σ'.symm 0).succAbove (w.symm 0) := by
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        exact Fin.le_def.mpr (by change (σ'.symm 0).val ≤ (w.symm 0).val + 1
                                 have : (σ'.symm 0).val ≤ (w.symm 0).val := hle; omega)
      rw [hw_eq, hσ'_0] at h1
      exact not_lt_of_ge h1 h01
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hw_eq
    have hval := congrArg Fin.val hw_eq
    change (w.symm 0).val = (σ.symm 0).val at hval
    omega
  have hval_lt : ∀ a b : Fin (n + 1),
      (w a < w b ↔ σ ((σ.symm 1).succAbove a) < σ ((σ.symm 1).succAbove b)) := fun a b ↦ by
    rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero, hσ'_0]
    simp only [σ', Perm.mul_apply]
    have hne1 : ∀ z : Fin (n + 1), (σ.symm 1).succAbove z ≠ σ.symm 1 := Fin.succAbove_ne _
    have hcase : ∀ z : Fin (n + 1),
        2 ≤ (σ ((σ.symm 1).succAbove z)).val ∨ (σ.symm 1).succAbove z = σ.symm 0 := fun z ↦ by
      by_cases hz0 : (σ.symm 1).succAbove z = σ.symm 0
      · exact Or.inr hz0
      · have hs0 : σ ((σ.symm 1).succAbove z) ≠ 0 :=
          fun h ↦ hz0 (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
        have hs1 : σ ((σ.symm 1).succAbove z) ≠ 1 :=
          fun h ↦ hne1 z (σ.injective (h.trans (σ.apply_symm_apply 1).symm))
        have hv0 : (σ ((σ.symm 1).succAbove z)).val ≠ 0 := fun h ↦ hs0 (Fin.ext h)
        have hv1 : (σ ((σ.symm 1).succAbove z)).val ≠ 1 := fun h ↦ hs1 (Fin.ext h)
        exact Or.inl (by omega)
    have hsw0 : sw 0 = 1 := Equiv.swap_apply_left 0 1
    rcases hcase a with ha2 | ha0 <;> rcases hcase b with hb2 | hb0
    · have ha0' : σ ((σ.symm 1).succAbove a) ≠ 0 := fun h ↦ by simp [h] at ha2
      have ha1' : σ ((σ.symm 1).succAbove a) ≠ 1 := fun h ↦ by simp [h] at ha2
      have hb0' : σ ((σ.symm 1).succAbove b) ≠ 0 := fun h ↦ by simp [h] at hb2
      have hb1' : σ ((σ.symm 1).succAbove b) ≠ 1 := fun h ↦ by simp [h] at hb2
      rw [Equiv.swap_apply_of_ne_of_ne ha0' ha1', Equiv.swap_apply_of_ne_of_ne hb0' hb1']
    · rw [hb0, Equiv.apply_symm_apply]
      have ha0' : σ ((σ.symm 1).succAbove a) ≠ 0 := fun h ↦ by simp [h] at ha2
      have ha1' : σ ((σ.symm 1).succAbove a) ≠ 1 := fun h ↦ by simp [h] at ha2
      rw [Equiv.swap_apply_of_ne_of_ne ha0' ha1', hsw0]
      exact iff_of_false (not_lt_of_ge (Fin.le_def.mpr (by change 1 ≤ _; omega)))
        (Fin.not_lt_zero _)
    · rw [ha0, Equiv.apply_symm_apply, hsw0]
      have hb0' : σ ((σ.symm 1).succAbove b) ≠ 0 := fun h ↦ by simp [h] at hb2
      have hb1' : σ ((σ.symm 1).succAbove b) ≠ 1 := fun h ↦ by simp [h] at hb2
      rw [Equiv.swap_apply_of_ne_of_ne hb0' hb1']
      exact iff_of_true (Fin.lt_def.mpr (by change 1 < _; omega))
        (Fin.lt_def.mpr (by change 0 < _; omega))
    · rw [ha0, hb0]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  refine ⟨hw0, ?_, ?_, ?_⟩
  · rintro ⟨hm1, hm2⟩
    obtain ⟨hs', hlt, hdesc⟩ := (lastAscentPos_eq_iff hs σ).mp hσ
    rw [lastAscentPos_eq_iff (by omega : 1 ≤ s - 1)]
    refine ⟨by omega, ?_, ?_⟩
    · rw [hval_lt]
      have h1' : (σ.symm 1).succAbove ⟨s - 1 - 1, by omega⟩ = ⟨s - 1, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      have h2' : (σ.symm 1).succAbove ⟨s - 1, by omega⟩ = ⟨s, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      rw [h1', h2']; exact hlt
    · intro k hk1 hk2
      rw [hval_lt]
      have h1' : (σ.symm 1).succAbove ⟨k + 1, hk2⟩ = ⟨k + 2, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
      have h2' : (σ.symm 1).succAbove ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
      rw [h1', h2']
      exact hdesc (k + 1) (by omega) (by omega)
  · intro hs_eq
    have hw_le : lastAscentPos w ≤ s - 1 := by
      by_contra hgt
      have h1_le : 1 ≤ lastAscentPos w := by omega
      obtain ⟨r', hlt', _⟩ := (lastAscentPos_eq_iff h1_le w).mp rfl
      rw [hval_lt] at hlt'
      have h1' : (σ.symm 1).succAbove ⟨lastAscentPos w - 1, by omega⟩ =
          ⟨lastAscentPos w, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      have h2' : (σ.symm 1).succAbove ⟨lastAscentPos w, r'⟩ = ⟨lastAscentPos w + 1, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
      rw [h1', h2'] at hlt'
      obtain ⟨_, _, hdesc⟩ := (lastAscentPos_eq_iff hs σ).mp hσ
      exact lt_asymm hlt' (hdesc (lastAscentPos w) (by omega) (by omega))
    have ht_le : t ≤ lastAscentPos w := by
      have hmem : (⟨t - 1, by omega⟩ : Fin (n + 1)) ∈ w.ascentSet := by
        rw [Equiv.Perm.mem_ascentSet_iff, Equiv.Perm.isAscentAt_iff]
        refine ⟨by dsimp; omega, ?_⟩
        have ht_eq : (⟨t - 1, by omega⟩ : Fin (n + 1)) = w.symm 0 := Fin.ext (by dsimp; omega)
        have hw_pos : w ⟨t - 1 + 1, by omega⟩ ≠ 0 := fun h0' ↦ by
          have := congrArg Fin.val (w.injective (h0'.trans (w.apply_symm_apply 0).symm))
          dsimp at this; omega
        have hw_z : w ⟨t - 1, by omega⟩ = 0 := by rw [ht_eq, Equiv.apply_symm_apply]
        rw [hw_z]
        exact Fin.pos_iff_ne_zero.mpr hw_pos
      have hle := Finset.le_sup (f := fun i : Fin (n + 1) ↦ i.val + 1) hmem
      dsimp at hle
      change t - 1 + 1 ≤ lastAscentPos w at hle
      omega
    exact ⟨ht_le, hw_le⟩
  · intro hlast
    have hsn' : s ≤ n := by
      by_contra hgt
      have heq : s = n + 1 := by omega
      obtain ⟨_, hlt, _⟩ := (lastAscentPos_eq_iff hs σ).mp hσ
      have hsymm1 : (⟨s, by omega⟩ : Fin (n + 2)) = σ.symm 1 := Fin.ext (by dsimp; omega)
      have hs_eq : (⟨s - 1, by omega⟩ : Fin (n + 2)) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hsymm1, Equiv.apply_symm_apply] at hlt
      have hv0 : (σ ⟨s - 1, by omega⟩).val < 1 := hlt
      have h0' : σ ⟨s - 1, by omega⟩ = 0 := Fin.ext (Nat.lt_one_iff.mp hv0)
      have := congrArg Fin.val (σ.injective (h0'.trans (σ.apply_symm_apply 0).symm))
      dsimp at this; omega
    refine ⟨hsn', ?_⟩
    obtain ⟨hs', hlt, hdesc⟩ := (lastAscentPos_eq_iff hs σ).mp hσ
    rw [lastAscentPos_eq_iff hs]
    refine ⟨by omega, ?_, ?_⟩
    · rw [hval_lt]
      have hsymm1 : σ.symm 1 = Fin.last (n + 1) := Fin.ext (by simp; omega)
      rw [hsymm1, Fin.succAbove_last]
      exact hlt
    · intro k hk1 hk2
      rw [hval_lt]
      have hsymm1 : σ.symm 1 = Fin.last (n + 1) := Fin.ext (by simp; omega)
      rw [hsymm1, Fin.succAbove_last]
      exact hdesc k hk1 (by omega)

/-- Forward construction of `σ` from `(w, j)` in Case 1 (`ℓ ≤ t - 1`) for `τ₁`, and in
Cases 2/3/4 (`t + 1 ≤ ℓ ≤ s` or `ℓ = n + 2`) via `Equiv.swap 0 1 * insertZero w j`. -/
private lemma insertOne_lastAscentPos_and_pos {n s t : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n + 1)
    (ht : 1 ≤ t) (hts : t < s) {w : Perm (Fin (n + 1))} (hw_pos : (w.symm 0).val + 1 = t)
    {j : Fin (n + 2)} (hj_gt : t - 1 < j.val) :
    let σ := Equiv.swap (0 : Fin (n + 2)) 1 * insertZero w j
    (σ.symm 0).val + 1 = t ∧
    σ.symm 1 = j ∧
    (j.val + 1 ≤ s - 1 → lastAscentPos w = s - 1 → lastAscentPos σ = s) ∧
    (j.val + 1 = s → t ≤ lastAscentPos w → lastAscentPos w ≤ s - 1 → lastAscentPos σ = s) ∧
    (j = Fin.last (n + 1) → lastAscentPos w = s → lastAscentPos σ = s) := by
  let sw : Perm (Fin (n + 2)) := Equiv.swap 0 1
  let σ' := insertZero w j
  let σ := sw * σ'
  have hσ0 : σ.symm 0 = σ'.symm 1 := by apply σ.injective; simp [σ, sw]
  have hσ1 : σ.symm 1 = j := by apply σ.injective; simp [σ, σ', sw]
  have hw_lt : (w.symm 0).castSucc < j := Fin.lt_def.mpr (by simp; omega)
  have hσ'1 : σ'.symm 1 = (w.symm 0).castSucc := by
    change j.succAbove (w.symm 0) = (w.symm 0).castSucc
    exact Fin.succAbove_of_castSucc_lt _ _ hw_lt
  have ht_pos : (σ.symm 0).val + 1 = t := by
    rw [hσ0, hσ'1]; simp [hw_pos]
  have hval_lt : ∀ a b : Fin (n + 1),
      (σ (j.succAbove a) < σ (j.succAbove b) ↔ w a < w b) := fun a b ↦ by
    simp only [σ, Perm.mul_apply, σ', insertZero_apply_succAbove]
    have ha_ne0 : (w a).succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have hb_ne0 : (w b).succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    by_cases ha1 : w a = 0 <;> by_cases hb1 : w b = 0
    · simp [ha1, hb1]
    · have hwa_lt : w a < w b := by rw [ha1]; exact Fin.pos_iff_ne_zero.mpr hb1
      have hwb_ge : 2 ≤ ((w b).succ : Fin (n + 2)).val := by
        change 2 ≤ (w b).val + 1
        have : (w b).val ≠ 0 := fun h ↦ hb1 (Fin.ext h)
        omega
      have hsw_a : sw (w a).succ = 0 := by rw [ha1]; exact Equiv.swap_apply_right 0 1
      have hsw_b : sw (w b).succ = (w b).succ := Equiv.swap_apply_of_ne_of_ne hb_ne0
        (fun h ↦ hb1 (Fin.succ_injective _ h))
      rw [hsw_a, hsw_b]
      exact iff_of_true (Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero _)) hwa_lt
    · have hwb_lt : ¬ w a < w b := by rw [hb1]; exact Fin.not_lt_zero _
      have hsw_b : sw (w b).succ = 0 := by rw [hb1]; exact Equiv.swap_apply_right 0 1
      have hsw_a : sw (w a).succ = (w a).succ := Equiv.swap_apply_of_ne_of_ne ha_ne0
        (fun h ↦ ha1 (Fin.succ_injective _ h))
      rw [hsw_a, hsw_b]
      exact iff_of_false (Fin.not_lt_zero _) hwb_lt
    · have hsw_a : sw (w a).succ = (w a).succ := Equiv.swap_apply_of_ne_of_ne ha_ne0
        (fun h ↦ ha1 (Fin.succ_injective _ h))
      have hsw_b : sw (w b).succ = (w b).succ := Equiv.swap_apply_of_ne_of_ne hb_ne0
        (fun h ↦ hb1 (Fin.succ_injective _ h))
      rw [hsw_a, hsw_b, Fin.succ_lt_succ_iff]
  have hzero_at_t : σ ⟨t - 1, by omega⟩ = 0 := by
    have : (⟨t - 1, by omega⟩ : Fin (n + 2)) = σ.symm 0 := Fin.ext (by dsimp; omega)
    rw [this, Equiv.apply_symm_apply]
  have hone_at_j : σ j = 1 := by rw [← hσ1, Equiv.apply_symm_apply]
  refine ⟨ht_pos, hσ1, ?_, ?_, ?_⟩
  · intro hj_le hw_s
    obtain ⟨hs', hlt, hdesc⟩ := (lastAscentPos_eq_iff (by omega : 1 ≤ s - 1) w).mp hw_s
    rw [lastAscentPos_eq_iff hs]
    refine ⟨by omega, ?_, ?_⟩
    · have h1 : (⟨s - 1, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨s - 2, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      have h2 : (⟨s, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨s - 1, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      rw [h1, h2, hval_lt]
      have ha : (⟨s - 2, by omega⟩ : Fin (n + 1)) = ⟨s - 1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [ha]; exact hlt
    · intro k hk1 hk2
      have h1 : (⟨k + 1, hk2⟩ : Fin (n + 2)) = j.succAbove ⟨k, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
      have h2 : (⟨k, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k - 1, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      rw [h1, h2, hval_lt]
      have ha : (⟨k - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      have hdd := hdesc (k - 1) (by omega) (by omega)
      rwa [ha] at hdd
  · intro hj_eq hw_ge hw_le
    rw [lastAscentPos_eq_iff hs]
    refine ⟨by omega, ?_, ?_⟩
    · have hj_pt : (⟨s - 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext (by dsimp; omega)
      rw [hj_pt, hone_at_j]
      exact Fin.lt_def.mpr (by
        have h0' : σ ⟨s, by omega⟩ ≠ 0 := fun h ↦ by
          have := congrArg Fin.val (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
          dsimp at this; omega
        have h1' : σ ⟨s, by omega⟩ ≠ 1 := fun h ↦ by
          have := congrArg Fin.val (σ.injective (h.trans (σ.apply_symm_apply 1).symm))
          dsimp at this; omega
        have hv0 : (σ ⟨s, by omega⟩).val ≠ 0 := fun h ↦ h0' (Fin.ext h)
        have hv1 : (σ ⟨s, by omega⟩).val ≠ 1 := fun h ↦ h1' (Fin.ext h)
        change 1 < (σ ⟨s, by omega⟩).val; omega)
    · intro k hk1 hk2
      have h1 : (⟨k + 1, hk2⟩ : Fin (n + 2)) = j.succAbove ⟨k, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
      have h2 : (⟨k, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k - 1, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      rw [h1, h2, hval_lt]
      have hlt_w : (⟨k - 1, by omega⟩ : Fin (n + 1)) < ⟨k, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      exact gt_of_lastAscentPos_eq (by omega : 1 ≤ lastAscentPos w) rfl (by dsimp; omega) hlt_w
  · intro hj_last hw_s
    obtain ⟨hs', hlt, hdesc⟩ := (lastAscentPos_eq_iff hs w).mp hw_s
    rw [lastAscentPos_eq_iff hs]
    refine ⟨by omega, ?_, ?_⟩
    · have h1 : (⟨s - 1, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨s - 1, by omega⟩ := by
        ext; simp [hj_last]
      have h2 : (⟨s, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨s, hs'⟩ := by
        ext; simp [hj_last]
      rw [h1, h2, hval_lt]; exact hlt
    · intro k hk1 hk2
      by_cases hkn : k + 1 = n + 1
      · have h2 : (⟨k, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k, by omega⟩ := by
          ext; simp [hj_last]
        have h1 : (⟨k + 1, hk2⟩ : Fin (n + 2)) = j := by
          rw [hj_last]; exact Fin.ext (by simp; omega)
        rw [h1, h2, hone_at_j]
        have h0' : σ (j.succAbove ⟨k, by omega⟩) ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
          have hja : (j.succAbove ⟨k, by omega⟩).val = k := by
            have := congrArg Fin.val h2; dsimp at this; exact this.symm
          rw [hja] at hv; change k = (σ.symm 0).val at hv; omega
        have h1' : σ (j.succAbove ⟨k, by omega⟩) ≠ 1 := fun h ↦ by
          have := σ.injective (h.trans hone_at_j.symm)
          exact Fin.succAbove_ne _ _ this
        have hv0 : (σ (j.succAbove ⟨k, by omega⟩)).val ≠ 0 := fun h ↦ h0' (Fin.ext h)
        have hv1 : (σ (j.succAbove ⟨k, by omega⟩)).val ≠ 1 := fun h ↦ h1' (Fin.ext h)
        exact Fin.lt_def.mpr (by change 1 < (σ (j.succAbove ⟨k, by omega⟩)).val; omega)
      · have h2 : (⟨k, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k, by omega⟩ := by
          ext; simp [hj_last]
        have h1 : (⟨k + 1, hk2⟩ : Fin (n + 2)) = j.succAbove ⟨k + 1, by omega⟩ := by
          ext; simp [hj_last]
        rw [h1, h2, hval_lt]
        exact hdesc k hk1 (by omega)

/-- Interior recurrence for `1\underline{2}34`: for `1 ≤ t < s ≤ n - 1`,
`P_{n, τ_1, s, t}(x)` equals
`∑_{ℓ=1}^{t-1} P_{n-1, τ_1, s-1, ℓ}(x) + (s - t - 1) x P_{n-1, τ_1, s-1, t}(x) +`
`∑_{j=t}^s P_{n-1, τ_1, j, t}(x)`. -/
theorem genPoly1234At2ByAscentMin_rec_lt (n s t : ℕ) (ht : 1 ≤ t) (hts : t < s) (hsn : s ≤ n - 1) :
    genPoly1234At2ByAscentMin n s t =
      (∑ ℓ ∈ Finset.Icc 1 (t - 1), genPoly1234At2ByAscentMin (n - 1) (s - 1) ℓ) +
      ((s - t - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
        genPoly1234At2ByAscentMin (n - 1) (s - 1) t +
      ∑ j ∈ Finset.Icc t s, genPoly1234At2ByAscentMin (n - 1) j t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hs : 1 ≤ s := by omega
  change genPoly1234At2ByAscentMin (m + 2) s t =
    (∑ ℓ ∈ Finset.Icc 1 (t - 1), genPoly1234At2ByAscentMin (m + 1) (s - 1) ℓ) +
    ((s - t - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
      genPoly1234At2ByAscentMin (m + 1) (s - 1) t +
    ∑ j ∈ Finset.Icc t s, genPoly1234At2ByAscentMin (m + 1) j t
  rw [genPoly1234At2ByAscentMin_succ]
  let S := (Finset.univ : Finset (Perm (Fin (m + 2)))).filter
    (fun σ ↦ lastAscentPos σ = s ∧ (σ.symm 0).val + 1 = t)
  let S₁ := S.filter (fun σ ↦ (σ.symm 1).val + 1 ≤ t - 1)
  let S₂ := S.filter (fun σ ↦ t + 1 ≤ (σ.symm 1).val + 1 ∧ (σ.symm 1).val + 1 ≤ s - 1)
  let S₃ := S.filter (fun σ ↦ (σ.symm 1).val + 1 = s)
  let S₄ := S.filter (fun σ ↦ (σ.symm 1).val + 1 = m + 2)
  have hpart : S = S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    ext σ
    simp only [Finset.mem_union, S₁, S₂, S₃, S₄, Finset.mem_filter]
    constructor
    · intro hS
      have hS' := hS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hS'
      rcases pos_one_cases_of_lastAscentPos hs (by omega) ht hts hS'.1 hS'.2 with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl (Or.inl ⟨hS, h1⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hS, h2⟩))
      · exact Or.inl (Or.inr ⟨hS, h3⟩)
      · exact Or.inr ⟨hS, h4⟩
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun σ h12 h3 ↦ by
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd1234 : Disjoint (S₁ ∪ S₂ ∪ S₃) S₄ := Finset.disjoint_left.mpr fun σ h123 h4 ↦ by
    simp only [Finset.mem_union, S₁, S₂, S₃, S₄, Finset.mem_filter] at h123 h4
    rcases h123 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
  change ∑ σ ∈ S, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp1234At2) = _
  rw [hpart, Finset.sum_union hd1234, Finset.sum_union hd123, Finset.sum_union hd12]
  have hsum1 : ∑ σ ∈ S₁, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp1234At2) =
      ∑ ℓ ∈ Finset.Icc 1 (t - 1), genPoly1234At2ByAscentMin (m + 1) (s - 1) ℓ := by
    let T₁ := (Finset.Icc 1 (t - 1)).biUnion (fun ℓ ↦
      (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun w ↦ lastAscentPos w = s - 1 ∧ (w.symm 0).val + 1 = ℓ))
    have hT1_sum : ∑ w ∈ T₁, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp1234At2) =
        ∑ ℓ ∈ Finset.Icc 1 (t - 1), genPoly1234At2ByAscentMin (m + 1) (s - 1) ℓ := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun ℓ _ ↦ (genPoly1234At2ByAscentMin_succ m (s - 1) ℓ).symm
      · intro ℓ₁ _ ℓ₂ _ hne
        change Disjoint ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter _)
          ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter _)
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_filter] at hw1 hw2
        exact hne (hw1.2.2.symm.trans hw2.2.2)
    rw [← hT1_sum]
    let j0 : Fin (m + 2) := ⟨t - 1, by omega⟩
    refine (Finset.sum_bij (fun w _ ↦ insertZero w j0) ?_ ?_ ?_ ?_).symm
    · intro w hw
      simp only [T₁, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw
      rcases hw with ⟨ℓ, ⟨hℓ1, hℓ2⟩, hw_s, hw_ℓ⟩
      have h01 : (w.symm 0).castSucc < j0 := by
        rw [Fin.lt_def]
        change (w.symm 0).val < (⟨t - 1, _⟩ : Fin (m + 2)).val
        dsimp; omega
      have hsymm1 : (insertZero w j0).symm 1 = (w.symm 0).castSucc := by
        change (insertZero w j0).symm (0 : Fin (m + 1)).succ = (w.symm 0).castSucc
        rw [insertZero_symm_succ]
        exact Fin.succAbove_of_castSucc_lt _ _ h01
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hj0_val : j0.val = t - 1 := rfl
      have hsm : s ≤ m + 1 := by omega
      have hsymm0 : ((insertZero w j0).symm 0).val + 1 = t := by
        rw [insertZero_symm_zero, hj0_val]; omega
      have h1_val : ((insertZero w j0).symm 1).val + 1 ≤ t - 1 := by
        have hv : ((insertZero w j0).symm 1).val = (w.symm 0).val := by
          rw [hsymm1]; rfl
        omega
      have hj0_le : j0.val + 1 ≤ t := by rw [hj0_val]; omega
      exact ⟨⟨insertZero_lastAscentPos_of_lt (n := m) hs hsm ht hts w j0
        hj0_le hw_s, hsymm0⟩, h1_val⟩
    · intro w₁ _ w₂ _ h
      have := congrArg deleteZero h
      simpa only [deleteZero_insertZero] using this
    · intro σ hσ
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases hσ with ⟨⟨hσ_s, hσ_t⟩, hσ_1⟩
      have hsymm0 : σ.symm 0 = j0 := Fin.ext (by dsimp [j0]; omega)
      refine ⟨deleteZero σ, ?_, ?_⟩
      · have hw_ℓ : ((deleteZero σ).symm 0).val + 1 ≤ t - 1 := by
          have h1 : (σ.symm 0).succAbove ((deleteZero σ).symm 0) = σ.symm 1 :=
            succAbove_symm_zero_deleteZero_succ σ
          have hlt' : ((deleteZero σ).symm 0).castSucc < σ.symm 0 := by
            by_contra hge
            have hle : σ.symm 0 ≤ ((deleteZero σ).symm 0).castSucc := not_lt.mp hge
            have hge1 : σ.symm 0 ≤ (σ.symm 0).succAbove ((deleteZero σ).symm 0) := by
              rw [Fin.succAbove_of_le_castSucc _ _ hle]
              exact Fin.le_def.mpr (by
                change (σ.symm 0).val ≤ ((deleteZero σ).symm 0).val + 1
                have : (σ.symm 0).val ≤ ((deleteZero σ).symm 0).val := hle; omega)
            rw [h1] at hge1
            have : (σ.symm 0).val ≤ (σ.symm 1).val := hge1
            omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at h1
          have := congrArg Fin.val h1
          change ((deleteZero σ).symm 0).val = (σ.symm 1).val at this
          omega
        simp only [T₁, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨((deleteZero σ).symm 0).val + 1, ⟨Nat.succ_pos _, hw_ℓ⟩,
          deleteZero_lastAscentPos_of_lt hs (by omega) ht hts σ hσ_s hσ_t hσ_1, rfl⟩
      · conv_rhs => rw [← insertZero_deleteZero σ, hsymm0]
    · intro w hw
      simp only [T₁, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw
      rcases hw with ⟨ℓ, ⟨_, hℓ2⟩, _, hw_ℓ⟩
      have h0 : (w.symm 0).val < j0.val := by dsimp [j0]; omega
      rw [pmpCount_pmp1234At2_insertZero_of_symm_zero_lt w j0 h0]
  have hsum2 : ∑ σ ∈ S₂, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp1234At2) =
      ((s - t - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
        genPoly1234At2ByAscentMin (m + 1) (s - 1) t := by
    rw [genPoly1234At2ByAscentMin_succ]
    let W₂ := (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
      (fun w ↦ lastAscentPos w = s - 1 ∧ (w.symm 0).val + 1 = t)
    let J₂ := Finset.Icc (t + 1) (s - 1)
    have hcard : J₂.card = s - t - 1 := by
      dsimp [J₂]; rw [Nat.card_Icc]; omega
    have hprod : ∑ p ∈ J₂ ×ˢ W₂,
        (Polynomial.X : Polynomial ℕ) ^ (pmpCount p.2 pmp1234At2 + 1) =
        ((s - t - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
          ∑ w ∈ W₂, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp1234At2) := by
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
      rcases hp with ⟨⟨hℓ1, hℓ2⟩, ⟨hw_s, hw_t⟩⟩
      let j : Fin (m + 2) := ⟨ℓ - 1, by omega⟩
      have hj_val : j.val = ℓ - 1 := rfl
      have hj_gt : t - 1 < j.val := by rw [hj_val]; omega
      have hres := insertOne_lastAscentPos_and_pos (n := m) hs (by omega) ht hts
        (w := w) hw_t (j := j) hj_gt
      simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hres.2.2.1 (by rw [hj_val]; omega) hw_s, hres.1⟩, ?_⟩
      rw [hres.2.1, hj_val]; omega
    · rintro ⟨ℓ₁, w₁⟩ hp₁ ⟨ℓ₂, w₂⟩ hp₂ h
      simp only [Finset.mem_product, J₂, Finset.mem_Icc] at hp₁ hp₂
      have h_ins : insertZero w₁ ⟨ℓ₁ - 1, by omega⟩ = insertZero w₂ ⟨ℓ₂ - 1, by omega⟩ :=
        mul_left_cancel h
      have h0 : (insertZero w₁ ⟨ℓ₁ - 1, by omega⟩).symm 0 =
          (insertZero w₂ ⟨ℓ₂ - 1, by omega⟩).symm 0 := congrArg (fun p ↦ p.symm 0) h_ins
      simp only [insertZero_symm_zero] at h0
      have hℓ_eq : ℓ₁ = ℓ₂ := by
        have := congrArg Fin.val h0; dsimp at this; omega
      subst hℓ_eq
      have hw_eq : w₁ = w₂ := by
        have := congrArg deleteZero h_ins
        simpa only [deleteZero_insertZero] using this
      subst hw_eq; rfl
    · intro σ hσ
      simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases hσ with ⟨⟨hσ_s, hσ_t⟩, hmid⟩
      have h01 : σ.symm 0 < σ.symm 1 := Fin.lt_def.mpr (by omega)
      have hres := deleteOne_lastAscentPos_and_pos hs (by omega) ht hts hσ_s hσ_t h01
      refine ⟨((σ.symm 1).val + 1, deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ)), ?_, ?_⟩
      · simp only [Finset.mem_product, J₂, W₂, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨hmid, hres.2.1 hmid, hres.1⟩
      have hsymm : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 = σ.symm 1 := by
        apply (Equiv.swap (0 : Fin (m + 2)) 1 * σ).injective
        simp only [Perm.mul_apply, Equiv.apply_symm_apply]
        exact (Equiv.swap_apply_right (0 : Fin (m + 2)) 1).symm
      have hins : insertZero (deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ))
          ⟨(σ.symm 1).val + 1 - 1, by omega⟩ = Equiv.swap (0 : Fin (m + 2)) 1 * σ := by
        have heq : (⟨(σ.symm 1).val + 1 - 1, by omega⟩ : Fin (m + 2)) = σ.symm 1 :=
          Fin.ext (by simp)
        rw [heq, ← hsymm, insertZero_deleteZero]
      rw [hins, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    · rintro ⟨ℓ, w⟩ hp
      simp only [Finset.mem_product, J₂, W₂, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      rcases hp with ⟨⟨hℓ1, hℓ2⟩, ⟨hw_s, hw_t⟩⟩
      let j : Fin (m + 2) := ⟨ℓ - 1, by omega⟩
      have hj_val : j.val = ℓ - 1 := rfl
      let σ := Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j
      have hj_gt : t - 1 < j.val := by rw [hj_val]; omega
      have hres := insertOne_lastAscentPos_and_pos hs (by omega : s ≤ m + 1) ht hts hw_t hj_gt
      have hσ_s : lastAscentPos σ = s :=
        hres.2.2.1 (by rw [hj_val]; omega) hw_s
      have hσ_t : (σ.symm 0).val + 1 = t := hres.1
      have hσ_1 : σ.symm 1 = j := hres.2.1
      have h01 : σ.symm 0 < σ.symm 1 := by
        rw [Fin.lt_def, hσ_1, hj_val]
        omega
      have hmatch : HasPmpMatch σ pmp1234At2 (σ.symm 1) :=
        hasPmpMatch_pmp1234At2_at_symm_one_of_mid hs (by omega) ht hσ_s hσ_t
          (by rw [hσ_1, hj_val]; omega)
      have hdel := pmpCount_pmp1234At2_deleteOne_eq σ h01
      simp only [hmatch, ite_true] at hdel
      have hσ_del : deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ) = w := by
        have hsw : Equiv.swap (0 : Fin (m + 2)) 1 * σ = insertZero w j := by
          simp only [σ, ← mul_assoc, Equiv.swap_mul_self, one_mul]
        rw [hsw, deleteZero_insertZero]
      rw [hdel, hσ_del]
  have hsum34 : ∑ σ ∈ S₃, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp1234At2) +
      ∑ σ ∈ S₄, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp1234At2) =
      ∑ j ∈ Finset.Icc t s, genPoly1234At2ByAscentMin (m + 1) j t := by
    have hsum3 : ∑ σ ∈ S₃, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp1234At2) =
        ∑ j ∈ Finset.Icc t (s - 1), genPoly1234At2ByAscentMin (m + 1) j t := by
      let T₃ := (Finset.Icc t (s - 1)).biUnion (fun j ↦
        (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
          (fun w ↦ lastAscentPos w = j ∧ (w.symm 0).val + 1 = t))
      have hT3_sum : ∑ w ∈ T₃, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp1234At2) =
          ∑ j ∈ Finset.Icc t (s - 1), genPoly1234At2ByAscentMin (m + 1) j t := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ ↦ (genPoly1234At2ByAscentMin_succ m j t).symm
        · intro j₁ _ j₂ _ hne
          change Disjoint ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter _)
            ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter _)
          rw [Finset.disjoint_left]
          intro w hw1 hw2; simp only [Finset.mem_filter] at hw1 hw2
          exact hne (hw1.2.1.symm.trans hw2.2.1)
      rw [← hT3_sum]
      let j0 : Fin (m + 2) := ⟨s - 1, by omega⟩
      have hj0_val : j0.val = s - 1 := rfl
      refine (Finset.sum_bij (fun w _ ↦ Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j0)
        ?_ ?_ ?_ ?_).symm
      · intro w hw
        simp only [T₃, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and] at hw
        rcases hw with ⟨j, ⟨hj1, hj2⟩, hw_j, hw_t⟩
        have hj0_gt : t - 1 < j0.val := by rw [hj0_val]; omega
        have hres := insertOne_lastAscentPos_and_pos (n := m) hs (by omega) ht hts
          (w := w) hw_t (j := j0) hj0_gt
        simp only [S₃, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨hres.2.2.2.1 (by rw [hj0_val]; omega) (hw_j ▸ hj1) (hw_j ▸ hj2),
          hres.1⟩, ?_⟩
        rw [hres.2.1, hj0_val]; omega
      · intro w₁ _ w₂ _ h
        have h_ins := mul_left_cancel h
        have := congrArg deleteZero h_ins
        simpa only [deleteZero_insertZero] using this
      · intro σ hσ
        simp only [S₃, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        rcases hσ with ⟨⟨hσ_s, hσ_t⟩, hσ_1⟩
        have h01 : σ.symm 0 < σ.symm 1 := Fin.lt_def.mpr (by omega)
        have hres := deleteOne_lastAscentPos_and_pos hs (by omega) ht hts hσ_s hσ_t h01
        have hj_range := hres.2.2.1 hσ_1
        refine ⟨deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ), ?_, ?_⟩
        · simp only [T₃, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨lastAscentPos (deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ)), hj_range,
            rfl, hres.1⟩
        · have hsymm : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 = j0 := by
            apply (Equiv.swap (0 : Fin (m + 2)) 1 * σ).injective
            simp only [Perm.mul_apply, Equiv.apply_symm_apply]
            have heq : j0 = σ.symm 1 := Fin.ext (by rw [hj0_val]; omega)
            rw [heq, Equiv.apply_symm_apply]; rfl
          have hins : insertZero (deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ)) j0 =
              Equiv.swap (0 : Fin (m + 2)) 1 * σ := by
            rw [← hsymm, insertZero_deleteZero]
          rw [hins, ← mul_assoc, Equiv.swap_mul_self, one_mul]
      · intro w hw
        simp only [T₃, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and] at hw
        rcases hw with ⟨j, ⟨hj1, hj2⟩, hw_j, hw_t⟩
        let σ := Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j0
        have hj0_gt : t - 1 < j0.val := by rw [hj0_val]; omega
        have hres := insertOne_lastAscentPos_and_pos (n := m) hs (by omega) ht hts
          (w := w) hw_t (j := j0) hj0_gt
        have hσ_s : lastAscentPos σ = s :=
          hres.2.2.2.1 (by rw [hj0_val]; omega) (hw_j ▸ hj1) (hw_j ▸ hj2)
        have hσ_1 : σ.symm 1 = j0 := hres.2.1
        have hσ_t : (σ.symm 0).val + 1 = t := hres.1
        have h01 : σ.symm 0 < σ.symm 1 := by
          rw [Fin.lt_def, hσ_1, hj0_val]
          omega
        have hnot : ¬ HasPmpMatch σ pmp1234At2 (σ.symm 1) :=
          not_hasPmpMatch_pmp1234At2_at_symm_one_of_s_or_last hs (by omega) hσ_s
            (Or.inl (by rw [hσ_1, hj0_val]; omega))
        have hdel := pmpCount_pmp1234At2_deleteOne_eq σ h01
        simp only [hnot, ite_false, add_zero] at hdel
        have hσ_del : deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ) = w := by
          have hsw : Equiv.swap (0 : Fin (m + 2)) 1 * σ = insertZero w j0 := by
            simp only [σ, ← mul_assoc, Equiv.swap_mul_self, one_mul]
          rw [hsw, deleteZero_insertZero]
        rw [hdel, hσ_del]
    have hsum4 : ∑ σ ∈ S₄, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp1234At2) =
        genPoly1234At2ByAscentMin (m + 1) s t := by
      by_cases hsm : s ≤ m
      · rw [genPoly1234At2ByAscentMin_succ]
        refine (Finset.sum_bij (fun w _ ↦
            Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w (Fin.last (m + 1))) ?_ ?_ ?_ ?_).symm
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have hres := insertOne_lastAscentPos_and_pos hs (by omega) ht hts hw.2
            (show t - 1 < (Fin.last (m + 1)).val by simp; omega)
          simp only [S₄, S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨hres.2.2.2.2 rfl hw.1, hres.1⟩, ?_⟩
          rw [hres.2.1]; simp
        · intro w₁ _ w₂ _ h
          have h_ins := mul_left_cancel h
          have := congrArg deleteZero h_ins
          simpa only [deleteZero_insertZero] using this
        · intro σ hσ
          simp only [S₄, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          rcases hσ with ⟨⟨hσ_s, hσ_t⟩, hσ_1⟩
          have h01 : σ.symm 0 < σ.symm 1 := Fin.lt_def.mpr (by omega)
          have hres := deleteOne_lastAscentPos_and_pos hs (by omega) ht hts hσ_s hσ_t h01
          refine ⟨deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(hres.2.2.2 hσ_1).2, hres.1⟩
          · have hsymm : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 = Fin.last (m + 1) := by
              apply (Equiv.swap (0 : Fin (m + 2)) 1 * σ).injective
              simp only [Perm.mul_apply, Equiv.apply_symm_apply]
              have heq : Fin.last (m + 1) = σ.symm 1 := Fin.ext (by simp; omega)
              rw [heq, Equiv.apply_symm_apply]; rfl
            have hins : insertZero (deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ))
                (Fin.last (m + 1)) = Equiv.swap (0 : Fin (m + 2)) 1 * σ := by
              rw [← hsymm, insertZero_deleteZero]
            rw [hins, ← mul_assoc, Equiv.swap_mul_self, one_mul]
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          let σ := Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w (Fin.last (m + 1))
          have hres := insertOne_lastAscentPos_and_pos hs (by omega) ht hts hw.2
            (show t - 1 < (Fin.last (m + 1)).val by simp; omega)
          have hσ_s : lastAscentPos σ = s := hres.2.2.2.2 rfl hw.1
          have hσ_1 : σ.symm 1 = Fin.last (m + 1) := hres.2.1
          have hσ_t : (σ.symm 0).val + 1 = t := hres.1
          have h01 : σ.symm 0 < σ.symm 1 := by
            rw [Fin.lt_def, hσ_1]
            change (σ.symm 0).val < m + 1
            omega
          have hnot : ¬ HasPmpMatch σ pmp1234At2 (σ.symm 1) :=
            not_hasPmpMatch_pmp1234At2_at_symm_one_of_s_or_last hs (by omega) hσ_s
              (Or.inr (by rw [hσ_1]; simp))
          have hdel := pmpCount_pmp1234At2_deleteOne_eq σ h01
          simp only [hnot, ite_false, add_zero] at hdel
          have hσ_del : deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ) = w := by
            have hsw : Equiv.swap (0 : Fin (m + 2)) 1 * σ = insertZero w (Fin.last (m + 1)) := by
              simp only [σ, ← mul_assoc, Equiv.swap_mul_self, one_mul]
            rw [hsw, deleteZero_insertZero]
          rw [hdel, hσ_del]
      · have heq : s = m + 1 := by omega
        subst heq
        have hS4_empty : S₄ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro σ hσ
          simp only [S₄, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          rcases hσ with ⟨⟨hσ_s, hσ_t⟩, hσ_1⟩
          have h01 : σ.symm 0 < σ.symm 1 := Fin.lt_def.mpr (by omega)
          have hres := deleteOne_lastAscentPos_and_pos hs (by omega) ht hts hσ_s hσ_t h01
          have hle := (hres.2.2.2 hσ_1).1
          omega
        have hgen0 : genPoly1234At2ByAscentMin (m + 1) (m + 1) t = 0 := by
          rw [genPoly1234At2ByAscentMin_succ]
          have hempty : (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
              (fun w ↦ lastAscentPos w = m + 1 ∧ (w.symm 0).val + 1 = t) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            simp only [Finset.mem_filter] at hw
            have := lastAscentPos_le w
            omega
          rw [hempty, Finset.sum_empty]
        rw [hS4_empty, Finset.sum_empty, hgen0]
    rw [hsum3, hsum4]
    have hIcc : Finset.Icc t s = insert s (Finset.Icc t (s - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs_not : s ∉ Finset.Icc t (s - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
    rw [hIcc, Finset.sum_insert hs_not, add_comm]
  rw [hsum1, hsum2, add_assoc, hsum34]


/-- Split-diagonal interior recurrence for `1\underline{2}34`: for `1 ≤ t < s ≤ n - 1`,
`P_{n, τ_1, s, t}(x)` equals
`∑_{ℓ=1}^{t-1} P_{n-1, τ_1, s-1, ℓ}(x) + (s - 1 - t) x P_{n-1, τ_1, s-1, t}(x) +`
`∑_{j=t+1}^s P_{n-1, τ_1, j, t}(x) + P_{n-1, τ_1, t, t}(x)`. -/
theorem genPoly1234At2ByAscentMin_rec_lt_literal (n s t : ℕ) (ht : 1 ≤ t) (hts : t < s)
    (hsn : s ≤ n - 1) :
    genPoly1234At2ByAscentMin n s t =
      (∑ ℓ ∈ Finset.Icc 1 (t - 1), genPoly1234At2ByAscentMin (n - 1) (s - 1) ℓ) +
      ((s - 1 - t : ℕ) : Polynomial ℕ) * Polynomial.X *
        genPoly1234At2ByAscentMin (n - 1) (s - 1) t +
      (∑ j ∈ Finset.Icc (t + 1) s, genPoly1234At2ByAscentMin (n - 1) j t) +
      genPoly1234At2ByAscentMin (n - 1) t t := by
  rw [genPoly1234At2ByAscentMin_rec_lt n s t ht hts hsn]
  have hIcc : Finset.Icc t s = insert t (Finset.Icc (t + 1) s) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have ht_not : t ∉ Finset.Icc (t + 1) s := by
    simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
  have hsub : s - t - 1 = s - 1 - t := by omega
  rw [hIcc, Finset.sum_insert ht_not, hsub]
  ring

end Lemma20

end MarkedPattern

end Papers.arxiv_2102_03867
