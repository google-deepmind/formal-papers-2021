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

public import Papers.arxiv_2102_03867.LengthFourEquiv

import Mathlib.Tactic.Ring

/-!
# Equivalence of `1\underline{2}34` and `1\underline{2}43` in `S_4^*` (Part II)

Formalization of Lemma 24 (`\label{recur_t2}`), Lemma 25, and Theorem 22 (`\label{len4}`)
from Section 4.2 of Jeffrey B. Remmel and Sittipong Thamrongpairoj,
*Positional Marked Patterns in Permutations*, `arXiv:2102.03867v4`,
proving `1\underline{2}34 \equiv_{pmp} 1\underline{2}43`.

## Main declarations

- **Lemma 24 (`\label{recur_t2}`) and literal counterexample**:
  `MarkedPattern.genPoly1243At2ByDescentMin_rec_succ`,
  `MarkedPattern.genPoly1243At2ByDescentMin_literal_counterexample`,
  `MarkedPattern.genPoly1243At2ByDescentMin_rec_lt`,
  `MarkedPattern.genPoly1243At2ByDescentMin_rec_lt_of_two_le`.
- **Lemma 25 and Theorem 22 (`\label{len4}`)**:
  `MarkedPattern.genPoly1234At2ByAscentMin_eq_byDescentMin`,
  `MarkedPattern.genPoly1234At2ByAscent_eq_byDescent`,
  `MarkedPattern.isPmpWilfEquivalent_pmp1234At2_pmp1243At2`.

## Source correspondence

Corresponds to Section 4.2 (lines 1239 and 1295–1392) of `arXiv:2102.03867v4`
(`pmp.tex`):
- Lemma 24 (`\label{recur_t2}`, line 1318): `MarkedPattern.genPoly1243At2ByDescentMin_rec_succ`,
  `MarkedPattern.genPoly1243At2ByDescentMin_literal_counterexample`,
  `MarkedPattern.genPoly1243At2ByDescentMin_rec_lt`,
  `MarkedPattern.genPoly1243At2ByDescentMin_rec_lt_of_two_le`.
- Lemma 25 (line 1364): `MarkedPattern.genPoly1234At2ByAscentMin_eq_byDescentMin`,
  `MarkedPattern.genPoly1234At2ByAscent_eq_byDescent`.
- Theorem 22 (`\label{len4}`, line 1239): `MarkedPattern.isPmpWilfEquivalent_pmp1234At2_pmp1243At2`.

## Formalization notes

- **Lemma 24 (`\label{recur_t2}`, line 1318) `t = 1` boundary case**:
  For `1 ≤ t < s ≤ n - 1`, under the standing convention `P_{n-1, τ_2, 0, 1}(x) = 0` (line 1325;
  `s' = 0` is infeasible), the final term `P_{n-1, τ_2, t-1, t}(x)` vanishes at `t = 1`, whereas
  deleting `2` from position `s + 1` when `1` is at `t = 1` can leave the identity permutation
  `1 ... (n - 1)` (contributing `1`; proved at `(3, 2, 1)` and `(4, 2, 1)` in
  `MarkedPattern.genPoly1243At2ByDescentMin_literal_counterexample`). Replacing the final term
  by `if t = 1 then 1 else P_{n-1, τ_2, t-1, t}(x)` repairs the first formula of Lemma 24 for all
  `1 ≤ t < s ≤ n - 1` (and accounts for the `t = 1` corner case `P_{n, τ_1, 1, 1}(x) = 1` in the
  proof of Lemma 25, line 1371), while for `2 ≤ t < s ≤ n - 1` the original formula holds verbatim
  (`MarkedPattern.genPoly1243At2ByDescentMin_rec_lt_of_two_le`).
-/

@[expose] public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

namespace MarkedPattern

/-! ### 1. Lemma 24: Recurrences for `1\underline{2}43` and Counterexample -/

section Lemma21

private lemma insertZero_lastDescentPos_of_succ {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n + 1)
    (w : Perm (Fin (n + 1))) (_hw : lastDescentPos w ≤ s)
    (htail : ∀ k l : Fin (n + 1), s ≤ k.val → k < l → w k < w l) :
    lastDescentPos (insertZero w ⟨s, by omega⟩) = s := by
  let j : Fin (n + 2) := ⟨s, by omega⟩
  rw [lastDescentPos_eq_iff hs]
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : (⟨s, by omega⟩ : Fin (n + 2)) = j := rfl
    rw [h1, insertZero_apply_self]
    exact Fin.pos_iff_ne_zero.mpr fun hz ↦ by
      have heq := (insertZero w j).injective (hz.trans (insertZero_apply_self w j).symm)
      have := congrArg Fin.val heq; dsimp [j] at this; omega
  · intro k hk1 hk2
    by_cases hks : k = s
    · subst hks
      have h1 : (⟨k, by omega⟩ : Fin (n + 2)) = j := rfl
      rw [h1, insertZero_apply_self]
      exact Fin.pos_iff_ne_zero.mpr fun hz ↦ by
        have heq := (insertZero w j).injective (hz.trans (insertZero_apply_self w j).symm)
        have := congrArg Fin.val heq; dsimp [j] at this; omega
    · have hjk : j < ⟨k, by omega⟩ := Fin.lt_def.mpr (by dsimp [j]; omega)
      have hjkl : j < ⟨k + 1, hk2⟩ := Fin.lt_def.mpr (by dsimp [j]; omega)
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hjk.ne'
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hjkl.ne'
      have hab : a < b := Fin.succAbove_lt_succAbove_iff.mp (by
        rw [ha, hb]; exact Fin.lt_def.mpr (by simp))
      have ha_ge : s ≤ a.val := by
        have ha_lt : j < j.succAbove a := ha ▸ hjk
        by_contra hlt
        have hcast : a.castSucc < j := Fin.lt_def.mpr (by dsimp [j]; omega)
        rw [Fin.succAbove_of_castSucc_lt j a hcast] at ha_lt
        exact lt_asymm hcast ha_lt
      rw [← ha, ← hb, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
      exact htail a b ha_ge hab

private lemma lastDescentPos_deleteZero_of_succ {n s : ℕ} (hs : 1 ≤ s) (_hsn : s ≤ n + 1)
    (σ : Perm (Fin (n + 2))) (hσ : lastDescentPos σ = s) (hpos : (σ.symm 0).val + 1 = s + 1) :
    lastDescentPos (deleteZero σ) ≤ s := by
  obtain ⟨hs', _, hasc⟩ := (lastDescentPos_eq_iff hs σ).mp hσ
  have hsymm : σ.symm 0 = ⟨s, by omega⟩ := Fin.ext (by dsimp; omega)
  by_contra hgt
  have hs1 : s + 1 ≤ lastDescentPos (deleteZero σ) := by omega
  obtain ⟨r', hlt', _⟩ := (lastDescentPos_eq_iff (by omega : 1 ≤ lastDescentPos (deleteZero σ))
    (deleteZero σ)).mp rfl
  let t := lastDescentPos (deleteZero σ)
  have hlt_del : deleteZero σ ⟨t, r'⟩ < deleteZero σ ⟨t - 1, by omega⟩ := hlt'
  rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero, hsymm] at hlt_del
  have h1 : (⟨s, by omega⟩ : Fin (n + 2)).succAbove ⟨t - 1, by omega⟩ = ⟨t, by omega⟩ := by
    ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
  have h2 : (⟨s, by omega⟩ : Fin (n + 2)).succAbove ⟨t, r'⟩ = ⟨t + 1, by omega⟩ := by
    ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
  rw [h1, h2] at hlt_del
  exact lt_asymm hlt_del (hasc t (by omega) (by omega))

/-- Boundary recurrence at `t = s + 1` for `1\underline{2}43`: for `1 ≤ s ≤ n - 1`,
`P_{n, τ_2, s, s+1}(x) = 1 + ∑_{j=1}^s P_{n-1, τ_2, j}(x)`. -/
theorem genPoly1243At2ByDescentMin_rec_succ (n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n - 1) :
    genPoly1243At2ByDescentMin n s (s + 1) =
      1 + ∑ j ∈ Finset.Icc 1 s, genPoly1243At2ByDescent (n - 1) j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  change genPoly1243At2ByDescentMin (m + 2) s (s + 1) =
    1 + ∑ j ∈ Finset.Icc 1 s, genPoly1243At2ByDescent (m + 1) j
  let j0 : Fin (m + 2) := ⟨s, by omega⟩
  have hfilter_eq : (Finset.univ : Finset (Perm (Fin (m + 2)))).filter
      (fun σ ↦ lastDescentPos σ = s ∧ (σ.symm 0).val + 1 = s + 1) =
      ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w ≤ s)).image
        (fun w ↦ insertZero w j0) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hσ, hpos⟩
      have hsymm : σ.symm 0 = j0 := Fin.ext (by dsimp [j0]; omega)
      refine ⟨deleteZero σ, ?_, ?_⟩
      · exact lastDescentPos_deleteZero_of_succ hs (by omega) σ hσ hpos
      · conv_rhs => rw [← insertZero_deleteZero σ, hsymm]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, by simp [j0]⟩
      by_cases hw0 : lastDescentPos w = 0
      · have htail : ∀ k l : Fin (m + 1), s ≤ k.val → k < l → w k < w l := fun k l _ hkl ↦ by
          have hid := (lastDescentPos_eq_zero_iff_eq_one w).mp hw0
          subst hid; exact hkl
        exact insertZero_lastDescentPos_of_succ hs (by omega) w hw htail
      · have hw_pos : 1 ≤ lastDescentPos w := Nat.pos_of_ne_zero hw0
        have htail : ∀ k l : Fin (m + 1), s ≤ k.val → k < l → w k < w l :=
          fun k l hk hkl ↦ lt_of_lastDescentPos_eq hw_pos rfl (by omega) hkl
        exact insertZero_lastDescentPos_of_succ hs (by omega) w hw htail
  rw [genPoly1243At2ByDescentMin_succ, hfilter_eq, Finset.sum_image]
  swap
  · intro w₁ _ w₂ _ h
    have := congrArg deleteZero h
    simpa only [deleteZero_insertZero] using this
  have hsum_eq : ∑ w ∈ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun w ↦ lastDescentPos w ≤ s),
      (Polynomial.X : Polynomial ℕ) ^ (pmpCount (insertZero w j0) pmp1243At2) =
      ∑ w ∈ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun w ↦ lastDescentPos w ≤ s),
      (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp1243At2) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have htail : ∀ k l : Fin (m + 2), j0 < k → k < l →
        insertZero w j0 k < insertZero w j0 l := fun k l hjk hkl ↦ by
      have hk_ne : k ≠ j0 := hjk.ne'
      have hl_ne : l ≠ j0 := (hjk.trans hkl).ne'
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk_ne
      obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl_ne
      have hk'l' : k' < l' := Fin.succAbove_lt_succAbove_iff.mp hkl
      have hk'_ge : s ≤ k'.val := by
        by_contra hlt
        have hcast : k'.castSucc < j0 := Fin.lt_def.mpr (by dsimp [j0]; omega)
        rw [Fin.succAbove_of_castSucc_lt j0 k' hcast] at hjk
        exact lt_asymm hcast hjk
      rw [insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
      by_cases hw0 : lastDescentPos w = 0
      · have hid := (lastDescentPos_eq_zero_iff_eq_one w).mp hw0
        subst hid; exact hk'l'
      · exact lt_of_lastDescentPos_eq (Nat.pos_of_ne_zero hw0) rfl (by omega) hk'l'
    rw [pmpCount_pmp1243At2_insertZero_of_tail_mono w j0 htail]
  rw [hsum_eq]
  have hpart : (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w ≤ s) =
      (Finset.Icc 0 s).biUnion (fun j ↦
        (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w = j)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨lastDescentPos w, ⟨Nat.zero_le _, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, heq⟩ ↦ heq ▸ h⟩
  have hdisj : ((Finset.Icc 0 s : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun j ↦
      (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w = j)) := by
    intro j₁ _ j₂ _ hne
    change Disjoint
      ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w = j₁))
      ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w = j₂))
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hIcc : Finset.Icc 0 s = insert 0 (Finset.Icc 1 s) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h0_not : 0 ∉ Finset.Icc 1 s := by simp
  rw [hIcc, Finset.sum_insert h0_not]
  have h0_val :
      ∑ w ∈ (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w = 0),
        (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp1243At2) = 1 := by
    have hid_set :
        (Finset.univ : Finset (Perm (Fin (m + 1)))).filter (fun w ↦ lastDescentPos w = 0) =
          {1} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        lastDescentPos_eq_zero_iff_eq_one]
    rw [hid_set, Finset.sum_singleton]
    have hcnt : pmpCount (1 : Perm (Fin (m + 1))) pmp1243At2 = 0 := by
      refine pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ ?_
      rw [hasPmpMatch_pmp1243At2_iff]
      rintro ⟨_, k, l, _, _, hkl, _, _, hlk⟩
      simp only [Perm.one_apply] at hlk
      exact lt_asymm hkl hlk
    rw [hcnt, pow_zero]
  rw [h0_val]
  rfl

private lemma pmpCount_pmp1243At2_fin3 (σ : Perm (Fin 3)) :
    pmpCount σ pmp1243At2 = 0 := by
  refine pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ ?_
  rw [hasPmpMatch_pmp1243At2_iff]
  rintro ⟨i, k, l, hiℓ, hℓk, hkl, _⟩
  omega

private lemma pmpCount_pmp1243At2_fin4_zero {σ : Perm (Fin 4)}
    (h2 : ¬ (σ 1 < σ 3 ∧ σ 3 < σ 2)) :
    pmpCount σ pmp1243At2 = 0 := by
  refine pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ ?_
  rw [hasPmpMatch_pmp1243At2_iff]
  rintro ⟨i, k, l, hiℓ, hℓk, hkl, hva, hvl, hlk⟩
  have hi' : i.val < ℓ.val := hiℓ
  have hk' : ℓ.val < k.val := hℓk
  have hl' : k.val < l.val := hkl
  have hll := l.isLt
  have h0123 : i.val = 0 ∧ ℓ.val = 1 ∧ k.val = 2 ∧ l.val = 3 := by omega
  have hℓ1 : ℓ = 1 := Fin.ext h0123.2.1
  have hk2 : k = 2 := Fin.ext h0123.2.2.1
  have hl3 : l = 3 := Fin.ext h0123.2.2.2
  rw [hℓ1, hl3] at hvl
  rw [hk2, hl3] at hlk
  exact h2 ⟨hvl, hlk⟩

private lemma genPoly1243At2ByDescentMin_3_2_1 : genPoly1243At2ByDescentMin 3 2 1 = 1 := by
  rw [genPoly1243At2ByDescentMin_succ]
  let p₁ : Perm (Fin 3) := Equiv.swap 1 2
  have hset : (Finset.univ : Finset (Perm (Fin 3))).filter
      (fun σ ↦ lastDescentPos σ = 2 ∧ (σ.symm 0).val + 1 = 1) = {p₁} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hσ, ht⟩
      obtain ⟨_, h12, _⟩ := (lastDescentPos_eq_iff (by decide) σ).mp hσ
      have hsymm0 : σ.symm 0 = 0 := Fin.ext (by change (σ.symm 0).val = 0; omega)
      have h0 : σ 0 = 0 := (congrArg σ hsymm0.symm).trans (σ.apply_symm_apply 0)
      have hne1 : σ 1 ≠ 0 := fun h ↦ Fin.zero_ne_one (σ.injective (h0.trans h.symm))
      have hne2 : σ 2 ≠ 0 := fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (σ.injective (h0.trans h.symm))
      have hv1 := (σ 1).isLt; have hv2 := (σ 2).isLt
      have h1ne0 : (σ 1).val ≠ 0 := fun h ↦ hne1 (Fin.ext h)
      have h2ne0 : (σ 2).val ≠ 0 := fun h ↦ hne2 (Fin.ext h)
      have hlt21 : (σ 2).val < (σ 1).val := h12
      have h1_eq : (σ 1).val = 2 := by omega
      have h2_eq : (σ 2).val = 1 := by omega
      ext i; fin_cases i
      · exact congrArg Fin.val h0
      · exact h1_eq.trans (by decide)
      · exact h2_eq.trans (by decide)
    · rintro rfl
      refine ⟨?_, by decide⟩
      rw [lastDescentPos_eq_iff (by decide)]
      exact ⟨by decide, by decide, fun k hk1 hk2 ↦ by omega⟩
  rw [hset, Finset.sum_singleton, pmpCount_pmp1243At2_fin3, pow_zero]

/-- Concrete values `P_{3, τ_2, 2, 1}(x) = 1` (witnessed by `132 ∈ S_3`) and
`P_{4, τ_2, 2, 1}(x) = 2`, showing that at `t = 1` the boundary contribution from deleting `2` when
`1` is at position `1` equals `1` rather than `P_{n-1, τ_2, 0, 1}(x) = 0`. -/
theorem genPoly1243At2ByDescentMin_literal_counterexample :
    genPoly1243At2ByDescentMin 3 2 1 = 1 ∧
      genPoly1243At2ByDescentMin 4 2 1 = 2 := by
  refine ⟨genPoly1243At2ByDescentMin_3_2_1, ?_⟩
  rw [genPoly1243At2ByDescentMin_succ]
  let p₁ : Perm (Fin 4) := Equiv.swap 1 2
  let p₂ : Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 2 3
  have hset : (Finset.univ : Finset (Perm (Fin 4))).filter
      (fun σ ↦ lastDescentPos σ = 2 ∧ (σ.symm 0).val + 1 = 1) = {p₁, p₂} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hσ, ht⟩
      obtain ⟨_, h21, hasc⟩ := (lastDescentPos_eq_iff (by decide) σ).mp hσ
      have h23 : σ 2 < σ 3 := hasc 2 le_rfl (by decide)
      have hsymm0 : σ.symm 0 = 0 := Fin.ext (by change (σ.symm 0).val = 0; omega)
      have h0 : σ 0 = 0 := (congrArg σ hsymm0.symm).trans (σ.apply_symm_apply 0)
      have h1ne : σ 1 ≠ 0 := fun h ↦ (by decide : (0 : Fin 4) ≠ 1) (σ.injective (h0.trans h.symm))
      have h2ne : σ 2 ≠ 0 := fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (σ.injective (h0.trans h.symm))
      have h3ne : σ 3 ≠ 0 := fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (σ.injective (h0.trans h.symm))
      have h12 : σ 1 ≠ σ 2 := fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (σ.injective h)
      have h13 : σ 1 ≠ σ 3 := fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (σ.injective h)
      have h23ne : σ 2 ≠ σ 3 := fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (σ.injective h)
      have hv1 := (σ 1).isLt; have hv2 := (σ 2).isLt; have hv3 := (σ 3).isLt
      have hv1ne : (σ 1).val ≠ 0 := fun h ↦ h1ne (Fin.ext h)
      have hv2ne : (σ 2).val ≠ 0 := fun h ↦ h2ne (Fin.ext h)
      have hv3ne : (σ 3).val ≠ 0 := fun h ↦ h3ne (Fin.ext h)
      have hv12 : (σ 1).val ≠ (σ 2).val := fun h ↦ h12 (Fin.ext h)
      have hv13 : (σ 1).val ≠ (σ 3).val := fun h ↦ h13 (Fin.ext h)
      have hv23 : (σ 2).val ≠ (σ 3).val := fun h ↦ h23ne (Fin.ext h)
      have hlt21 : (σ 2).val < (σ 1).val := h21
      have hlt23 : (σ 2).val < (σ 3).val := h23
      rcases (by omega : ((σ 1).val = 2 ∧ (σ 2).val = 1 ∧ (σ 3).val = 3) ∨
          ((σ 1).val = 3 ∧ (σ 2).val = 1 ∧ (σ 3).val = 2)) with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · left; ext i; fin_cases i
        · exact (congrArg Fin.val h0).trans (by decide)
        · exact a.trans (by decide)
        · exact b.trans (by decide)
        · exact c.trans (by decide)
      · right; ext i; fin_cases i
        · exact (congrArg Fin.val h0).trans (by decide)
        · exact a.trans (by decide)
        · exact b.trans (by decide)
        · exact c.trans (by decide)
    · rintro (rfl | rfl)
      · constructor
        · rw [lastDescentPos_eq_iff (by decide)]
          refine ⟨by decide, by decide, fun k hk1 hk2 ↦ ?_⟩
          have hk2' : k = 2 := by omega
          subst hk2'; change p₁ ⟨2, by decide⟩ < p₁ ⟨3, by decide⟩; decide
        · decide
      · constructor
        · rw [lastDescentPos_eq_iff (by decide)]
          refine ⟨by decide, by decide, fun k hk1 hk2 ↦ ?_⟩
          have hk2' : k = 2 := by omega
          subst hk2'; change p₂ ⟨2, by decide⟩ < p₂ ⟨3, by decide⟩; decide
        · decide
  have hp12 : p₁ ≠ p₂ := by decide
  have hc1 : pmpCount p₁ pmp1243At2 = 0 := pmpCount_pmp1243At2_fin4_zero (by decide)
  have hc2 : pmpCount p₂ pmp1243At2 = 0 := pmpCount_pmp1243At2_fin4_zero (by decide)
  rw [hset, Finset.sum_insert (by simp [hp12]), Finset.sum_singleton, hc1, hc2, pow_zero]
  ring

private lemma insertZero_lastDescentPos_of_lt {n s t : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n + 1)
    (ht : 1 ≤ t) (hts : t < s) (w : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (hj_val : j.val + 1 ≤ t) (hw_s : lastDescentPos w = s - 1) :
    lastDescentPos (insertZero w j) = s := by
  have hs2 : 2 ≤ s := by omega
  obtain ⟨hs', hlt, hasc⟩ := (lastDescentPos_eq_iff (by omega : 1 ≤ s - 1) w).mp hw_s
  rw [lastDescentPos_eq_iff hs]
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : (⟨s, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨s - 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    have h2 : (⟨s - 1, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨s - 2, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
    have ha : (⟨s - 2, by omega⟩ : Fin (n + 1)) = ⟨s - 1 - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha]; exact hlt
  · intro k hk1 hk2
    have h1 : (⟨k, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k - 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    have h2 : (⟨k + 1, hk2⟩ : Fin (n + 2)) = j.succAbove ⟨k, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    rw [h1, h2, insertZero_apply_succAbove, insertZero_apply_succAbove, Fin.succ_lt_succ_iff]
    have ha : (⟨k - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
    have haa := hasc (k - 1) (by omega) (by omega)
    rwa [ha] at haa

private lemma deleteZero_lastDescentPos_of_lt {n s t : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n + 1)
    (ht : 1 ≤ t) (hts : t < s) (σ : Perm (Fin (n + 2))) (hσ : lastDescentPos σ = s)
    (hpos : (σ.symm 0).val + 1 = t) (_h1 : (σ.symm 1).val + 1 ≤ t - 1) :
    lastDescentPos (deleteZero σ) = s - 1 := by
  have hs2 : 2 ≤ s := by omega
  obtain ⟨hs', hlt, hasc⟩ := (lastDescentPos_eq_iff hs σ).mp hσ
  rw [lastDescentPos_eq_iff (by omega : 1 ≤ s - 1)]
  refine ⟨by omega, ?_, ?_⟩
  · rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero]
    have h1' : (σ.symm 0).succAbove ⟨s - 1, by omega⟩ = ⟨s, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    have h2' : (σ.symm 0).succAbove ⟨s - 1 - 1, by omega⟩ = ⟨s - 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
    rw [h1', h2']; exact hlt
  · intro k hk1 hk2
    rw [← Fin.succ_lt_succ_iff, succ_deleteZero, succ_deleteZero]
    have h1' : (σ.symm 0).succAbove ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    have h2' : (σ.symm 0).succAbove ⟨k + 1, hk2⟩ = ⟨k + 2, by omega⟩ := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
    rw [h1', h2']
    exact hasc (k + 1) (by omega) (by omega)

private lemma pos_one_cases_of_lastDescentPos {n s t : ℕ} (hs : 1 ≤ s) (_hsn : s ≤ n + 1)
    (_ht : 1 ≤ t) (_hts : t < s) {σ : Perm (Fin (n + 2))} (hσ : lastDescentPos σ = s)
    (hpos : (σ.symm 0).val + 1 = t) :
    (σ.symm 1).val + 1 ≤ t - 1 ∨
      (t + 1 ≤ (σ.symm 1).val + 1 ∧ (σ.symm 1).val + 1 ≤ s - 1) ∨
      (σ.symm 1).val + 1 = s + 1 := by
  have hne : (σ.symm 1).val + 1 ≠ t := fun h ↦ by
    have : σ.symm 1 = σ.symm 0 := Fin.ext (by omega)
    exact Fin.zero_ne_one (σ.symm.injective this).symm
  by_cases h1 : (σ.symm 1).val + 1 ≤ t - 1
  · exact Or.inl h1
  · by_cases h2 : (σ.symm 1).val + 1 ≤ s - 1
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · by_cases h3 : (σ.symm 1).val + 1 = s + 1
      · exact Or.inr (Or.inr h3)
      · exfalso
        obtain ⟨_, hlt_desc, hasc⟩ := (lastDescentPos_eq_iff hs σ).mp hσ
        by_cases heq_s : (σ.symm 1).val + 1 = s
        · have h1v : σ ⟨s - 1, by omega⟩ = 1 := by
            have : (⟨s - 1, by omega⟩ : Fin (n + 2)) = σ.symm 1 := Fin.ext (by dsimp; omega)
            rw [this, Equiv.apply_symm_apply]
          rw [h1v] at hlt_desc
          have h0_ne : σ ⟨s, by omega⟩ ≠ 0 := fun h0 ↦ by
            have := congrArg Fin.val (σ.injective (h0.trans (σ.apply_symm_apply 0).symm))
            dsimp at this; omega
          have hv : (σ ⟨s, by omega⟩).val < 1 := hlt_desc
          have hv0 : (σ ⟨s, by omega⟩).val = 0 := by omega
          exact h0_ne (Fin.ext hv0)
        · have hge_s1 : s + 1 ≤ (σ.symm 1).val := by omega
          have hlt_val : σ ⟨(σ.symm 1).val - 1, by omega⟩ <
              σ ⟨(σ.symm 1).val, (σ.symm 1).isLt⟩ := by
            have hk := hasc ((σ.symm 1).val - 1) (by omega) (by have := (σ.symm 1).isLt; omega)
            have hsub : (σ.symm 1).val - 1 + 1 = (σ.symm 1).val := by omega
            convert hk using 2
            exact Fin.ext (by dsimp; omega)
          have h1v : σ ⟨(σ.symm 1).val, (σ.symm 1).isLt⟩ = 1 := σ.apply_symm_apply 1
          rw [h1v] at hlt_val
          have h0_ne : σ ⟨(σ.symm 1).val - 1, by omega⟩ ≠ 0 := fun h0 ↦ by
            have := congrArg Fin.val (σ.injective (h0.trans (σ.apply_symm_apply 0).symm))
            dsimp at this; omega
          have hv : (σ ⟨(σ.symm 1).val - 1, by omega⟩).val < 1 := hlt_val
          have hv0 : (σ ⟨(σ.symm 1).val - 1, by omega⟩).val = 0 := by omega
          exact h0_ne (Fin.ext hv0)

private lemma hasPmpMatch_pmp1243At2_at_symm_one_of_mid {n s t : ℕ} (hs : 1 ≤ s) (_hsn : s ≤ n + 1)
    (_ht : 1 ≤ t) {σ : Perm (Fin (n + 2))} (hσ : lastDescentPos σ = s)
    (hpos : (σ.symm 0).val + 1 = t)
    (hmid : t + 1 ≤ (σ.symm 1).val + 1 ∧ (σ.symm 1).val + 1 ≤ s - 1) :
    HasPmpMatch σ pmp1243At2 (σ.symm 1) := by
  obtain ⟨hs', hlt_desc, _⟩ := (lastDescentPos_eq_iff hs σ).mp hσ
  rw [hasPmpMatch_pmp1243At2_iff]
  refine ⟨σ.symm 0, ⟨s - 1, by omega⟩, ⟨s, hs'⟩, Fin.lt_def.mpr (by omega),
    Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega), ?_, ?_, hlt_desc⟩
  · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact Fin.zero_lt_one
  · rw [Equiv.apply_symm_apply]
    have h0_ne : σ ⟨s, hs'⟩ ≠ 0 := fun h0 ↦ by
      have := congrArg Fin.val (σ.injective (h0.trans (σ.apply_symm_apply 0).symm))
      dsimp at this; omega
    have h1_ne : σ ⟨s, hs'⟩ ≠ 1 := fun h1 ↦ by
      have := congrArg Fin.val (σ.injective (h1.trans (σ.apply_symm_apply 1).symm))
      dsimp at this; omega
    exact Fin.lt_def.mpr (by
      have hv0 : (σ ⟨s, hs'⟩).val ≠ 0 := fun h ↦ h0_ne (Fin.ext h)
      have hv1 : (σ ⟨s, hs'⟩).val ≠ 1 := fun h ↦ h1_ne (Fin.ext h)
      change 1 < (σ ⟨s, hs'⟩).val; omega)

private lemma not_hasPmpMatch_pmp1243At2_at_symm_one_of_succ {n s : ℕ} (hs : 1 ≤ s)
    (_hsn : s ≤ n + 1) {σ : Perm (Fin (n + 2))} (hσ : lastDescentPos σ = s)
    (hs1 : (σ.symm 1).val + 1 = s + 1) :
    ¬ HasPmpMatch σ pmp1243At2 (σ.symm 1) := by
  rw [hasPmpMatch_pmp1243At2_iff]
  rintro ⟨_, k, l, _, hℓk, hkl, _, _, hlk⟩
  have hk_ge : s ≤ k.val := by omega
  exact lt_asymm hlk (lt_of_lastDescentPos_eq hs hσ hk_ge hkl)

private lemma deleteOne_lastDescentPos_and_pos {n s t : ℕ} (hs : 1 ≤ s) (_hsn : s ≤ n + 1)
    (ht : 1 ≤ t) (hts : t < s) {σ : Perm (Fin (n + 2))} (hσ : lastDescentPos σ = s)
    (hpos : (σ.symm 0).val + 1 = t) (h01 : σ.symm 0 < σ.symm 1) :
    let w := deleteZero (Equiv.swap (0 : Fin (n + 2)) 1 * σ)
    (w.symm 0).val + 1 = t ∧
    ((t + 1 ≤ (σ.symm 1).val + 1 ∧ (σ.symm 1).val + 1 ≤ s - 1) → lastDescentPos w = s - 1) ∧
    ((σ.symm 1).val + 1 = s + 1 →
      (t = 1 → w = 1 ∨ (t + 1 ≤ lastDescentPos w ∧ lastDescentPos w ≤ s)) ∧
      (2 ≤ t → lastDescentPos w = t - 1 ∨ (t + 1 ≤ lastDescentPos w ∧ lastDescentPos w ≤ s))) := by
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
  refine ⟨hw0, ?_, ?_⟩
  · rintro ⟨hm1, hm2⟩
    obtain ⟨hs', hlt, hasc⟩ := (lastDescentPos_eq_iff hs σ).mp hσ
    rw [lastDescentPos_eq_iff (by omega : 1 ≤ s - 1)]
    refine ⟨by omega, ?_, ?_⟩
    · rw [hval_lt]
      have h1' : (σ.symm 1).succAbove ⟨s - 1, by omega⟩ = ⟨s, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      have h2' : (σ.symm 1).succAbove ⟨s - 1 - 1, by omega⟩ = ⟨s - 1, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      rw [h1', h2']; exact hlt
    · intro k hk1 hk2
      rw [hval_lt]
      have h1' : (σ.symm 1).succAbove ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
      have h2' : (σ.symm 1).succAbove ⟨k + 1, hk2⟩ = ⟨k + 2, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
      rw [h1', h2']
      exact hasc (k + 1) (by omega) (by omega)
  · intro hs1
    have hw_le : lastDescentPos w ≤ s := by
      by_contra hgt
      have h1_le : 1 ≤ lastDescentPos w := by omega
      obtain ⟨r', hlt', _⟩ := (lastDescentPos_eq_iff h1_le w).mp rfl
      rw [hval_lt] at hlt'
      have h1' : (σ.symm 1).succAbove ⟨lastDescentPos w, r'⟩ =
          ⟨lastDescentPos w + 1, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
      have h2' : (σ.symm 1).succAbove ⟨lastDescentPos w - 1, by omega⟩ =
          ⟨lastDescentPos w, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      rw [h1', h2'] at hlt'
      obtain ⟨_, _, hasc⟩ := (lastDescentPos_eq_iff hs σ).mp hσ
      exact lt_asymm hlt' (hasc (lastDescentPos w) (by omega) (by omega))
    have hnot_t : lastDescentPos w ≠ t := fun heq ↦ by
      obtain ⟨_, hlt_t, _⟩ := (lastDescentPos_eq_iff ht w).mp heq
      have h0_eq : (⟨t - 1, by omega⟩ : Fin (n + 1)) = w.symm 0 := Fin.ext (by dsimp; omega)
      rw [h0_eq, Equiv.apply_symm_apply] at hlt_t
      exact Fin.not_lt_zero _ hlt_t
    constructor
    · intro ht1
      by_cases hwd : lastDescentPos w = 0
      · exact Or.inl ((lastDescentPos_eq_zero_iff_eq_one w).mp hwd)
      · right; subst ht1
        have hw_pos : 1 ≤ lastDescentPos w := Nat.pos_of_ne_zero hwd
        change 2 ≤ lastDescentPos w ∧ lastDescentPos w ≤ s
        omega
    · intro ht2
      by_cases hwd : lastDescentPos w = 0
      · exfalso
        have hid := (lastDescentPos_eq_zero_iff_eq_one w).mp hwd
        have hw0' : (w.symm 0).val + 1 = 1 := by rw [hid]; rfl
        omega
      · have hge_t1 : t - 1 ≤ lastDescentPos w := by
          have hmem : (⟨t - 2, by omega⟩ : Fin (n + 1)) ∈ w.descentSet := by
            rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
            refine ⟨by dsimp; omega, ?_⟩
            have h0_eq : (⟨t - 2 + 1, by omega⟩ : Fin (n + 1)) = w.symm 0 :=
              Fin.ext (by dsimp; omega)
            have hw_ne : w ⟨t - 2, by omega⟩ ≠ 0 := fun h ↦ by
              have := congrArg Fin.val (w.injective (h.trans (w.apply_symm_apply 0).symm))
              dsimp at this; omega
            rw [h0_eq, Equiv.apply_symm_apply]
            exact Fin.pos_iff_ne_zero.mpr hw_ne
          have hle := Finset.le_sup (f := fun i : Fin (n + 1) ↦ i.val + 1) hmem
          dsimp at hle
          change t - 2 + 1 ≤ lastDescentPos w at hle
          omega
        by_cases heq : lastDescentPos w = t - 1
        · exact Or.inl heq
        · right
          change t + 1 ≤ lastDescentPos w ∧ lastDescentPos w ≤ s
          omega

private lemma insertOne_lastDescentPos_and_pos {n s t : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n + 1)
    (ht : 1 ≤ t) (hts : t < s) {w : Perm (Fin (n + 1))} (hw_pos : (w.symm 0).val + 1 = t)
    {j : Fin (n + 2)} (hj_gt : t - 1 < j.val) :
    let σ := Equiv.swap (0 : Fin (n + 2)) 1 * insertZero w j
    (σ.symm 0).val + 1 = t ∧
    σ.symm 1 = j ∧
    (j.val + 1 ≤ s - 1 → lastDescentPos w = s - 1 → lastDescentPos σ = s) ∧
    (j.val + 1 = s + 1 →
      (t = 1 → w = 1 → lastDescentPos σ = s) ∧
      (2 ≤ t → lastDescentPos w = t - 1 → lastDescentPos σ = s) ∧
      (t + 1 ≤ lastDescentPos w → lastDescentPos w ≤ s → lastDescentPos σ = s)) := by
  let sw : Perm (Fin (n + 2)) := Equiv.swap 0 1
  let σ' := insertZero w j
  let σ := sw * σ'
  have hσ0 : σ.symm 0 = σ'.symm 1 := by apply σ.injective; simp [σ, sw]
  have hσ1 : σ.symm 1 = j := by apply σ.injective; simp [σ, σ', sw]
  have hw_lt : (w.symm 0).castSucc < j := Fin.lt_def.mpr (by simp; omega)
  have hσ'1 : σ'.symm 1 = (w.symm 0).castSucc := by
    change j.succAbove (w.symm 0) = (w.symm 0).castSucc
    exact Fin.succAbove_of_castSucc_lt _ _ hw_lt
  have ht_pos : (σ.symm 0).val + 1 = t := by rw [hσ0, hσ'1]; simp [hw_pos]
  have hval_lt : ∀ a b : Fin (n + 1),
      (σ (j.succAbove a) < σ (j.succAbove b) ↔ w a < w b) := fun a b ↦ by
    simp only [σ, Perm.mul_apply, σ', insertZero_apply_succAbove]
    have ha_ne0 : (w a).succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have hb_ne0 : (w b).succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    by_cases ha1 : w a = 0 <;> by_cases hb1 : w b = 0
    · simp [ha1, hb1]
    · have hwa_lt : w a < w b := by rw [ha1]; exact Fin.pos_iff_ne_zero.mpr hb1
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
  have hone_at_j : σ j = 1 := by rw [← hσ1, Equiv.apply_symm_apply]
  have hgt1_at : ∀ u : Fin (n + 2), u ≠ σ.symm 0 → u ≠ j → 1 < (σ u).val := fun u hu0 huj ↦ by
    have h0' : σ u ≠ 0 := fun h ↦ hu0 (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
    have h1' : σ u ≠ 1 := fun h ↦ huj (σ.injective (h.trans hone_at_j.symm))
    have hv0 : (σ u).val ≠ 0 := fun h ↦ h0' (Fin.ext h)
    have hv1 : (σ u).val ≠ 1 := fun h ↦ h1' (Fin.ext h)
    omega
  refine ⟨ht_pos, hσ1, ?_, ?_⟩
  · intro hj_le hw_s
    obtain ⟨hs', hlt, hasc⟩ := (lastDescentPos_eq_iff (by omega : 1 ≤ s - 1) w).mp hw_s
    rw [lastDescentPos_eq_iff hs]
    refine ⟨by omega, ?_, ?_⟩
    · have h1 : (⟨s, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨s - 1, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      have h2 : (⟨s - 1, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨s - 2, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      rw [h1, h2, hval_lt]
      have ha : (⟨s - 2, by omega⟩ : Fin (n + 1)) = ⟨s - 1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [ha]; exact hlt
    · intro k hk1 hk2
      have h1 : (⟨k, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k - 1, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
      have h2 : (⟨k + 1, hk2⟩ : Fin (n + 2)) = j.succAbove ⟨k, by omega⟩ := by
        ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
      rw [h1, h2, hval_lt]
      have ha : (⟨k - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      have haa := hasc (k - 1) (by omega) (by omega)
      rwa [ha] at haa
  · intro hj_eq
    have hj_pt : (⟨s, by omega⟩ : Fin (n + 2)) = j := Fin.ext (by dsimp; omega)
    have hlt_s : σ ⟨s, by omega⟩ < σ ⟨s - 1, by omega⟩ := by
      rw [hj_pt, hone_at_j]
      refine Fin.lt_def.mpr (hgt1_at ⟨s - 1, by omega⟩ ?_ ?_)
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
    have htail_step : ∀ (htail : ∀ k l : Fin (n + 1), s ≤ k.val → k < l → w k < w l),
        lastDescentPos σ = s := fun htail ↦ by
      rw [lastDescentPos_eq_iff hs]
      refine ⟨by omega, hlt_s, fun k hk1 hk2 ↦ ?_⟩
      by_cases hks : k = s
      · subst hks; rw [hj_pt, hone_at_j]
        refine Fin.lt_def.mpr (hgt1_at ⟨k + 1, hk2⟩ ?_ ?_)
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · have h1 : (⟨k, by omega⟩ : Fin (n + 2)) = j.succAbove ⟨k - 1, by omega⟩ := by
          ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
        have h2 : (⟨k + 1, hk2⟩ : Fin (n + 2)) = j.succAbove ⟨k, by omega⟩ := by
          ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp
        rw [h1, h2, hval_lt]
        exact htail ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (by dsimp; omega)
          (Fin.lt_def.mpr (by dsimp; omega))
    refine ⟨?_, ?_, ?_⟩
    · intro _ hid
      exact htail_step fun k l _ hkl ↦ by subst hid; exact hkl
    · intro _ hw_eq
      exact htail_step fun k l hk hkl ↦
        lt_of_lastDescentPos_eq (by omega) hw_eq (by omega : t - 1 ≤ k.val) hkl
    · intro hw_ge hw_le
      exact htail_step fun k l hk hkl ↦
        lt_of_lastDescentPos_eq (by omega : 1 ≤ lastDescentPos w) rfl (le_trans hw_le hk) hkl

/-- Interior recurrence for `1\underline{2}43`: for `1 ≤ t < s ≤ n - 1`,
`P_{n, τ_2, s, t}(x)` equals
`∑_{ℓ=1}^{t-1} P_{n-1, τ_2, s-1, ℓ}(x) + (s - t - 1) x P_{n-1, τ_2, s-1, t}(x) +`
`∑_{j=t+1}^s P_{n-1, τ_2, j, t}(x) + (if t = 1 then 1 else P_{n-1, τ_2, t-1, t}(x))`. -/
theorem genPoly1243At2ByDescentMin_rec_lt (n s t : ℕ) (ht : 1 ≤ t) (hts : t < s)
    (hsn : s ≤ n - 1) :
    genPoly1243At2ByDescentMin n s t =
      (∑ ℓ ∈ Finset.Icc 1 (t - 1), genPoly1243At2ByDescentMin (n - 1) (s - 1) ℓ) +
      ((s - t - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
        genPoly1243At2ByDescentMin (n - 1) (s - 1) t +
      (∑ j ∈ Finset.Icc (t + 1) s, genPoly1243At2ByDescentMin (n - 1) j t) +
      (if t = 1 then 1 else genPoly1243At2ByDescentMin (n - 1) (t - 1) t) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hs : 1 ≤ s := by omega
  change genPoly1243At2ByDescentMin (m + 2) s t =
    (∑ ℓ ∈ Finset.Icc 1 (t - 1), genPoly1243At2ByDescentMin (m + 1) (s - 1) ℓ) +
    ((s - t - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
      genPoly1243At2ByDescentMin (m + 1) (s - 1) t +
    (∑ j ∈ Finset.Icc (t + 1) s, genPoly1243At2ByDescentMin (m + 1) j t) +
    (if t = 1 then 1 else genPoly1243At2ByDescentMin (m + 1) (t - 1) t)
  rw [genPoly1243At2ByDescentMin_succ]
  let S := (Finset.univ : Finset (Perm (Fin (m + 2)))).filter
    (fun σ ↦ lastDescentPos σ = s ∧ (σ.symm 0).val + 1 = t)
  let S₁ := S.filter (fun σ ↦ (σ.symm 1).val + 1 ≤ t - 1)
  let S₂ := S.filter (fun σ ↦ t + 1 ≤ (σ.symm 1).val + 1 ∧ (σ.symm 1).val + 1 ≤ s - 1)
  let S₃ := S.filter (fun σ ↦ (σ.symm 1).val + 1 = s + 1)
  have hpart : S = S₁ ∪ S₂ ∪ S₃ := by
    ext σ
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter]
    constructor
    · intro hS
      have hS' := hS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hS'
      rcases pos_one_cases_of_lastDescentPos hs (by omega) ht hts hS'.1 hS'.2 with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hS, h1⟩)
      · exact Or.inl (Or.inr ⟨hS, h2⟩)
      · exact Or.inr ⟨hS, h3⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun σ h12 h3 ↦ by
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  change ∑ σ ∈ S, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp1243At2) = _
  rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]
  have hsum1 : ∑ σ ∈ S₁, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp1243At2) =
      ∑ ℓ ∈ Finset.Icc 1 (t - 1), genPoly1243At2ByDescentMin (m + 1) (s - 1) ℓ := by
    let T₁ := (Finset.Icc 1 (t - 1)).biUnion (fun ℓ ↦
      (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun w ↦ lastDescentPos w = s - 1 ∧ (w.symm 0).val + 1 = ℓ))
    have hT1_sum : ∑ w ∈ T₁, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp1243At2) =
        ∑ ℓ ∈ Finset.Icc 1 (t - 1), genPoly1243At2ByDescentMin (m + 1) (s - 1) ℓ := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun ℓ _ ↦ (genPoly1243At2ByDescentMin_succ m (s - 1) ℓ).symm
      · intro ℓ₁ _ ℓ₂ _ hne
        change Disjoint ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter _)
          ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter _)
        rw [Finset.disjoint_left]
        intro w hw1 hw2; simp only [Finset.mem_filter] at hw1 hw2
        exact hne (hw1.2.2.symm.trans hw2.2.2)
    rw [← hT1_sum]
    let j0 : Fin (m + 2) := ⟨t - 1, by omega⟩
    have hj0_val : j0.val = t - 1 := rfl
    refine (Finset.sum_bij (fun w _ ↦ insertZero w j0) ?_ ?_ ?_ ?_).symm
    · intro w hw
      simp only [T₁, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw
      rcases hw with ⟨ℓ, ⟨hℓ1, hℓ2⟩, hw_s, hw_ℓ⟩
      have h01 : (w.symm 0).castSucc < j0 := by
        rw [Fin.lt_def]; change (w.symm 0).val < j0.val; rw [hj0_val]; omega
      have hsymm1 : (insertZero w j0).symm 1 = (w.symm 0).castSucc := by
        change (insertZero w j0).symm (0 : Fin (m + 1)).succ = (w.symm 0).castSucc
        rw [insertZero_symm_succ]; exact Fin.succAbove_of_castSucc_lt _ _ h01
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsm : s ≤ m + 1 := by omega
      have hsymm0 : ((insertZero w j0).symm 0).val + 1 = t := by
        rw [insertZero_symm_zero, hj0_val]; omega
      have h1_val : ((insertZero w j0).symm 1).val + 1 ≤ t - 1 := by
        have hv : ((insertZero w j0).symm 1).val = (w.symm 0).val := by rw [hsymm1]; rfl
        omega
      have hj0_le : j0.val + 1 ≤ t := by rw [hj0_val]; omega
      exact ⟨⟨insertZero_lastDescentPos_of_lt (n := m) hs hsm ht hts w j0
        hj0_le hw_s, hsymm0⟩, h1_val⟩
    · intro w₁ _ w₂ _ h
      have := congrArg deleteZero h; simpa only [deleteZero_insertZero] using this
    · intro σ hσ
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases hσ with ⟨⟨hσ_s, hσ_t⟩, hσ_1⟩
      have hsymm0 : σ.symm 0 = j0 := Fin.ext (by rw [hj0_val]; omega)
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
          deleteZero_lastDescentPos_of_lt hs (by omega) ht hts σ hσ_s hσ_t hσ_1, rfl⟩
      · conv_rhs => rw [← insertZero_deleteZero σ, hsymm0]
    · intro w hw
      simp only [T₁, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw
      rcases hw with ⟨ℓ, ⟨_, hℓ2⟩, _, hw_ℓ⟩
      have h0 : (w.symm 0).val < j0.val := by rw [hj0_val]; omega
      rw [pmpCount_pmp1243At2_insertZero_of_symm_zero_lt w j0 h0]
  have hsum2 : ∑ σ ∈ S₂, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp1243At2) =
      ((s - t - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
        genPoly1243At2ByDescentMin (m + 1) (s - 1) t := by
    rw [genPoly1243At2ByDescentMin_succ]
    let W₂ := (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
      (fun w ↦ lastDescentPos w = s - 1 ∧ (w.symm 0).val + 1 = t)
    let J₂ := Finset.Icc (t + 1) (s - 1)
    have hcard : J₂.card = s - t - 1 := by dsimp [J₂]; rw [Nat.card_Icc]; omega
    have hprod : ∑ p ∈ J₂ ×ˢ W₂,
        (Polynomial.X : Polynomial ℕ) ^ (pmpCount p.2 pmp1243At2 + 1) =
        ((s - t - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
          ∑ w ∈ W₂, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp1243At2) := by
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
      have hres := insertOne_lastDescentPos_and_pos (n := m) hs (by omega) ht hts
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
      have hℓ_eq : ℓ₁ = ℓ₂ := by have := congrArg Fin.val h0; dsimp at this; omega
      subst hℓ_eq
      have hw_eq : w₁ = w₂ := by
        have := congrArg deleteZero h_ins; simpa only [deleteZero_insertZero] using this
      subst hw_eq; rfl
    · intro σ hσ
      simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases hσ with ⟨⟨hσ_s, hσ_t⟩, hmid⟩
      have h01 : σ.symm 0 < σ.symm 1 := Fin.lt_def.mpr (by omega)
      have hres := deleteOne_lastDescentPos_and_pos hs (by omega) ht hts hσ_s hσ_t h01
      refine ⟨((σ.symm 1).val + 1, deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ)), ?_, ?_⟩
      · simp only [Finset.mem_product, J₂, W₂, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨hmid, hres.2.1 hmid, hres.1⟩
      · have hsymm : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 = σ.symm 1 := by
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
      have hres := insertOne_lastDescentPos_and_pos (n := m) hs (by omega) ht hts
        (w := w) hw_t (j := j) hj_gt
      have hσ_s : lastDescentPos σ = s := hres.2.2.1 (by rw [hj_val]; omega) hw_s
      have hσ_t : (σ.symm 0).val + 1 = t := hres.1
      have hσ_1 : σ.symm 1 = j := hres.2.1
      have h01 : σ.symm 0 < σ.symm 1 := by rw [Fin.lt_def, hσ_1, hj_val]; omega
      have hmatch : HasPmpMatch σ pmp1243At2 (σ.symm 1) :=
        hasPmpMatch_pmp1243At2_at_symm_one_of_mid hs (by omega) ht hσ_s hσ_t
          (by rw [hσ_1, hj_val]; omega)
      have hdel := pmpCount_pmp1243At2_deleteOne_eq σ h01
      simp only [hmatch, ite_true] at hdel
      have hσ_del : deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ) = w := by
        have hsw : Equiv.swap (0 : Fin (m + 2)) 1 * σ = insertZero w j := by
          simp only [σ, ← mul_assoc, Equiv.swap_mul_self, one_mul]
        rw [hsw, deleteZero_insertZero]
      rw [hdel, hσ_del]
  have hsum3 : ∑ σ ∈ S₃, (Polynomial.X : Polynomial ℕ) ^ (pmpCount σ pmp1243At2) =
      (∑ j ∈ Finset.Icc (t + 1) s, genPoly1243At2ByDescentMin (m + 1) j t) +
      (if t = 1 then 1 else genPoly1243At2ByDescentMin (m + 1) (t - 1) t) := by
    let j0 : Fin (m + 2) := ⟨s, by omega⟩
    have hj0_val : j0.val = s := rfl
    have hj0_gt : t - 1 < j0.val := by rw [hj0_val]; omega
    let T_mid := (Finset.Icc (t + 1) s).biUnion (fun j ↦
      (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
        (fun w ↦ lastDescentPos w = j ∧ (w.symm 0).val + 1 = t))
    let T_base := (Finset.univ : Finset (Perm (Fin (m + 1)))).filter
      (fun w ↦ (if t = 1 then w = 1 else lastDescentPos w = t - 1 ∧ (w.symm 0).val + 1 = t))
    have hdisj_T : Disjoint T_mid T_base := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [T_mid, T_base, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_univ, true_and] at hw1 hw2
      rcases hw1 with ⟨j, ⟨hj1, _⟩, hw_j, _⟩
      split_ifs at hw2 with ht1
      · subst hw2; rw [(lastDescentPos_eq_zero_iff_eq_one (1 : Perm (Fin (m + 1)))).mpr rfl] at hw_j
        omega
      · omega
    have hT_mid_sum : ∑ w ∈ T_mid, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp1243At2) =
        ∑ j ∈ Finset.Icc (t + 1) s, genPoly1243At2ByDescentMin (m + 1) j t := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ (genPoly1243At2ByDescentMin_succ m j t).symm
      · intro j₁ _ j₂ _ hne
        change Disjoint ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter _)
          ((Finset.univ : Finset (Perm (Fin (m + 1)))).filter _)
        rw [Finset.disjoint_left]
        intro w hw1 hw2; simp only [Finset.mem_filter] at hw1 hw2
        exact hne (hw1.2.1.symm.trans hw2.2.1)
    have hT_base_sum : ∑ w ∈ T_base, (Polynomial.X : Polynomial ℕ) ^ (pmpCount w pmp1243At2) =
        if t = 1 then 1 else genPoly1243At2ByDescentMin (m + 1) (t - 1) t := by
      split_ifs with ht1
      · have heq : T_base = {1} := by
          ext w; simp [T_base, ht1]
        rw [heq, Finset.sum_singleton]
        have hcnt : pmpCount (1 : Perm (Fin (m + 1))) pmp1243At2 = 0 := by
          refine pmpCount_eq_zero_of_forall_not _ _ fun ℓ ↦ ?_
          rw [hasPmpMatch_pmp1243At2_iff]
          rintro ⟨_, k, l, _, _, hkl, _, _, hlk⟩
          simp only [Perm.one_apply] at hlk
          exact lt_asymm hkl hlk
        rw [hcnt, pow_zero]
      · rw [genPoly1243At2ByDescentMin_succ]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext w; simp [T_base, ht1]
    rw [← hT_mid_sum, ← hT_base_sum, ← Finset.sum_union hdisj_T]
    refine (Finset.sum_bij (fun w _ ↦ Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j0)
      ?_ ?_ ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_union, T_mid, T_base, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hw_t : (w.symm 0).val + 1 = t := by
        rcases hw with ⟨j, _, _, hw_t⟩ | hw2
        · exact hw_t
        · split_ifs at hw2 with ht1
          · subst hw2; rw [ht1]; rfl
          · exact hw2.2
      have hres := insertOne_lastDescentPos_and_pos (n := m) hs (by omega) ht hts hw_t hj0_gt
      have hσ_s : lastDescentPos (Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j0) = s := by
        rcases hw with ⟨j, ⟨hj1, hj2⟩, hw_j, _⟩ | hw2
        · exact hres.2.2.2 (by rw [hj0_val]) |>.2.2 (hw_j ▸ hj1) (hw_j ▸ hj2)
        · split_ifs at hw2 with ht1
          · exact hres.2.2.2 (by rw [hj0_val]) |>.1 ht1 hw2
          · exact hres.2.2.2 (by rw [hj0_val]) |>.2.1 (by omega) hw2.1
      simp only [S₃, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hσ_s, hres.1⟩, ?_⟩
      rw [hres.2.1, hj0_val]
    · intro w₁ _ w₂ _ h
      have h_ins := mul_left_cancel h
      have := congrArg deleteZero h_ins
      simpa only [deleteZero_insertZero] using this
    · intro σ hσ
      simp only [S₃, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases hσ with ⟨⟨hσ_s, hσ_t⟩, hσ_1⟩
      have h01 : σ.symm 0 < σ.symm 1 := Fin.lt_def.mpr (by omega)
      have hres := deleteOne_lastDescentPos_and_pos hs (by omega) ht hts hσ_s hσ_t h01
      refine ⟨deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ), ?_, ?_⟩
      · simp only [Finset.mem_union, T_mid, T_base, Finset.mem_biUnion, Finset.mem_Icc,
          Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ht1 : t = 1
        · rcases (hres.2.2 hσ_1).1 ht1 with hw1 | ⟨hlo, hhi⟩
          · exact Or.inr (by simp [ht1, hw1])
          · exact Or.inl ⟨_, ⟨hlo, hhi⟩, rfl, hres.1⟩
        · rcases (hres.2.2 hσ_1).2 (by omega) with hw_eq | ⟨hlo, hhi⟩
          · exact Or.inr (by simp [ht1, hw_eq, hres.1])
          · exact Or.inl ⟨_, ⟨hlo, hhi⟩, rfl, hres.1⟩
      · have hsymm : (Equiv.swap (0 : Fin (m + 2)) 1 * σ).symm 0 = j0 := by
          apply (Equiv.swap (0 : Fin (m + 2)) 1 * σ).injective
          simp only [Perm.mul_apply, Equiv.apply_symm_apply]
          have heq : j0 = σ.symm 1 := Fin.ext (by rw [hj0_val]; omega)
          rw [heq, Equiv.apply_symm_apply]; exact (Equiv.swap_apply_right (0 : Fin (m + 2)) 1).symm
        have hins : insertZero (deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ)) j0 =
            Equiv.swap (0 : Fin (m + 2)) 1 * σ := by
          rw [← hsymm, insertZero_deleteZero]
        rw [hins, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    · intro w hw
      simp only [Finset.mem_union, T_mid, T_base, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hw_t : (w.symm 0).val + 1 = t := by
        rcases hw with ⟨j, _, _, hw_t⟩ | hw2
        · exact hw_t
        · split_ifs at hw2 with ht1
          · subst hw2; rw [ht1]; rfl
          · exact hw2.2
      let σ := Equiv.swap (0 : Fin (m + 2)) 1 * insertZero w j0
      have hres := insertOne_lastDescentPos_and_pos (n := m) hs (by omega) ht hts hw_t hj0_gt
      have hσ_s : lastDescentPos σ = s := by
        rcases hw with ⟨j, ⟨hj1, hj2⟩, hw_j, _⟩ | hw2
        · exact (hres.2.2.2 (by rw [hj0_val])).2.2 (hw_j ▸ hj1) (hw_j ▸ hj2)
        · split_ifs at hw2 with ht1
          · exact (hres.2.2.2 (by rw [hj0_val])).1 ht1 hw2
          · exact (hres.2.2.2 (by rw [hj0_val])).2.1 (by omega) hw2.1
      have hσ_1 : σ.symm 1 = j0 := hres.2.1
      have hσ_t : (σ.symm 0).val + 1 = t := hres.1
      have h01 : σ.symm 0 < σ.symm 1 := by rw [Fin.lt_def, hσ_1, hj0_val]; omega
      have hnot : ¬ HasPmpMatch σ pmp1243At2 (σ.symm 1) :=
        not_hasPmpMatch_pmp1243At2_at_symm_one_of_succ hs (by omega) hσ_s (by rw [hσ_1, hj0_val])
      have hdel := pmpCount_pmp1243At2_deleteOne_eq σ h01
      simp only [hnot, ite_false, add_zero] at hdel
      have hσ_del : deleteZero (Equiv.swap (0 : Fin (m + 2)) 1 * σ) = w := by
        have hsw : Equiv.swap (0 : Fin (m + 2)) 1 * σ = insertZero w j0 := by
          simp only [σ, ← mul_assoc, Equiv.swap_mul_self, one_mul]
        rw [hsw, deleteZero_insertZero]
      rw [hdel, hσ_del]
  rw [hsum1, hsum2, hsum3]
  ring

/-- Unconditional interior recurrence for `1\underline{2}43` when `2 ≤ t < s ≤ n - 1`. -/
theorem genPoly1243At2ByDescentMin_rec_lt_of_two_le (n s t : ℕ) (ht : 2 ≤ t) (hts : t < s)
    (hsn : s ≤ n - 1) :
    genPoly1243At2ByDescentMin n s t =
      (∑ ℓ ∈ Finset.Icc 1 (t - 1), genPoly1243At2ByDescentMin (n - 1) (s - 1) ℓ) +
      ((s - t - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
        genPoly1243At2ByDescentMin (n - 1) (s - 1) t +
      (∑ j ∈ Finset.Icc (t + 1) s, genPoly1243At2ByDescentMin (n - 1) j t) +
      genPoly1243At2ByDescentMin (n - 1) (t - 1) t := by
  rw [genPoly1243At2ByDescentMin_rec_lt n s t (by omega) hts hsn]
  simp [show t ≠ 1 by omega]

end Lemma21

/-! ### 2. Lemma 25 and Theorem 22 (`1\underline{2}34 \equiv_{pmp} 1\underline{2}43`) -/

section Lemma22AndTheorem19

private lemma genPoly_min_step (k : ℕ)
    (ih_min : ∀ m < k + 2, ∀ s t, 1 ≤ t → t < s → s ≤ m - 1 →
      genPoly1234At2ByAscentMin m s t = genPoly1243At2ByDescentMin m s t)
    (ih_s : ∀ m < k + 2, ∀ s, 1 ≤ s → s ≤ m - 1 →
      genPoly1234At2ByAscent m s = genPoly1243At2ByDescent m s)
    {s t : ℕ} (ht : 1 ≤ t) (hts : t < s) (hsn : s ≤ k + 1) :
    genPoly1234At2ByAscentMin (k + 2) s t = genPoly1243At2ByDescentMin (k + 2) s t := by
  rw [genPoly1234At2ByAscentMin_rec_lt (k + 2) s t ht hts hsn,
      genPoly1243At2ByDescentMin_rec_lt (k + 2) s t ht hts hsn]
  have hsub : k + 2 - 1 = k + 1 := rfl
  rw [hsub]
  have hsub1 : k + 1 - 1 = k := rfl
  have h1 : ∑ ℓ ∈ Finset.Icc 1 (t - 1), genPoly1234At2ByAscentMin (k + 1) (s - 1) ℓ =
      ∑ ℓ ∈ Finset.Icc 1 (t - 1), genPoly1243At2ByDescentMin (k + 1) (s - 1) ℓ := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Icc] at hℓ
    exact ih_min (k + 1) (Nat.lt_succ_self _) (s - 1) ℓ hℓ.1 (by omega)
      (Nat.sub_le_sub_right hsn 1)
  have h2 : ((s - t - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
      genPoly1234At2ByAscentMin (k + 1) (s - 1) t =
      ((s - t - 1 : ℕ) : Polynomial ℕ) * Polynomial.X *
        genPoly1243At2ByDescentMin (k + 1) (s - 1) t := by
    by_cases hts1 : t < s - 1
    · exact congrArg (((s - t - 1 : ℕ) : Polynomial ℕ) * Polynomial.X * ·)
        (ih_min (k + 1) (Nat.lt_succ_self _) (s - 1) t ht hts1 (Nat.sub_le_sub_right hsn 1))
    · have hzero : s - t - 1 = 0 := by omega
      simp [hzero]
  have hIcc : Finset.Icc t s = insert t (Finset.Icc (t + 1) s) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have ht_not : t ∉ Finset.Icc (t + 1) s := by
    simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
  rw [hIcc, Finset.sum_insert ht_not]
  have htail : ∑ j ∈ Finset.Icc (t + 1) s, genPoly1234At2ByAscentMin (k + 1) j t =
      ∑ j ∈ Finset.Icc (t + 1) s, genPoly1243At2ByDescentMin (k + 1) j t := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    by_cases hjk : j ≤ k
    · exact ih_min (k + 1) (Nat.lt_succ_self _) j t ht (by omega) (by rw [hsub1]; omega)
    · have heq : j = k + 1 := by omega
      subst heq
      have he1 : genPoly1234At2ByAscentMin (k + 1) (k + 1) t = 0 := by
        rw [genPoly1234At2ByAscentMin_succ]
        have hem : (Finset.univ : Finset (Perm (Fin (k + 1)))).filter
            (fun w ↦ lastAscentPos w = k + 1 ∧ (w.symm 0).val + 1 = t) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw; simp only [Finset.mem_filter] at hw
          have := lastAscentPos_le w; omega
        rw [hem, Finset.sum_empty]
      have he2 : genPoly1243At2ByDescentMin (k + 1) (k + 1) t = 0 := by
        rw [genPoly1243At2ByDescentMin_succ]
        have hem : (Finset.univ : Finset (Perm (Fin (k + 1)))).filter
            (fun w ↦ lastDescentPos w = k + 1 ∧ (w.symm 0).val + 1 = t) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw; simp only [Finset.mem_filter] at hw
          have := lastDescentPos_le w; omega
        rw [hem, Finset.sum_empty]
      rw [he1, he2]
  have hhead : genPoly1234At2ByAscentMin (k + 1) t t =
      if t = 1 then 1 else genPoly1243At2ByDescentMin (k + 1) (t - 1) t := by
    have hk_pos : 1 ≤ k := by omega
    have htk : t ≤ k := by omega
    rw [genPoly1234At2ByAscentMin_rec_diag (k + 1) t ht (by omega)]
    split_ifs with ht1
    · subst ht1
      simp only [tsub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
        Finset.sum_empty, add_zero]
    · have ht_sub : t - 1 + 1 = t := by omega
      have hsucc := genPoly1243At2ByDescentMin_rec_succ (k + 1) (t - 1) (by omega) (by omega)
      rw [ht_sub] at hsucc
      rw [hsucc, hsub1]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun j hj ↦
        ih_s k (by omega) j (Finset.mem_Icc.mp hj).1 (by
          have hj2 := (Finset.mem_Icc.mp hj).2
          change j ≤ k - 1
          omega))
  rw [h1, h2, htail, hhead, add_assoc]
  rw [add_comm (if t = 1 then (1 : Polynomial ℕ) else
        genPoly1243At2ByDescentMin (k + 1) (t - 1) t), ← add_assoc, ← add_assoc]

private lemma genPoly_diag_step (k : ℕ)
    (ih_s : ∀ s, 1 ≤ s → s ≤ k →
      genPoly1234At2ByAscent (k + 1) s = genPoly1243At2ByDescent (k + 1) s)
    {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ k + 1) :
    genPoly1234At2ByAscentMin (k + 2) s s + genPoly1234At2ByAscentMin (k + 2) s (k + 2) =
      genPoly1243At2ByDescentMin (k + 2) s (s + 1) := by
  rw [genPoly1234At2ByAscentMin_rec_diag (k + 2) s hs hsn,
      genPoly1234At2ByAscentMin_rec_last (k + 2) s hs hsn,
      genPoly1243At2ByDescentMin_rec_succ (k + 2) s hs hsn]
  have hsub : k + 2 - 1 = k + 1 := rfl
  rw [hsub]
  split_ifs with hsk
  · have hIcc : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs_not : s ∉ Finset.Icc 1 (s - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
    rw [hIcc, Finset.sum_insert hs_not]
    have hsum : ∑ j ∈ Finset.Icc 1 (s - 1), genPoly1234At2ByAscent (k + 1) j =
        ∑ j ∈ Finset.Icc 1 (s - 1), genPoly1243At2ByDescent (k + 1) j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact ih_s j hj.1 (by omega)
    have hs_eq := ih_s s hs (by omega)
    rw [hsum, hs_eq, add_assoc]
    congr 1
    exact add_comm _ _
  · have heq : s = k + 1 := by omega
    subst heq
    have hsub1 : k + 1 - 1 = k := rfl
    rw [hsub1]
    have hsum : ∑ j ∈ Finset.Icc 1 k, genPoly1234At2ByAscent (k + 1) j =
        ∑ j ∈ Finset.Icc 1 k, genPoly1243At2ByDescent (k + 1) j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact ih_s j hj.1 (by omega)
    have h1 : genPoly1243At2ByDescent (k + 1) (k + 1) = 0 := by
      rw [genPoly1243At2ByDescent_def]
      have hem : (Finset.univ : Finset (Perm (Fin (k + 1)))).filter
          (fun w ↦ lastDescentPos w = k + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw; simp only [Finset.mem_filter] at hw
        have := lastDescentPos_le w; omega
      rw [hem, Finset.sum_empty]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk1_not : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
    rw [hIcc, Finset.sum_insert hk1_not, h1, zero_add, hsum, add_zero]

private lemma genPoly_s_step (k : ℕ)
    (hmin : ∀ s t, 1 ≤ t → t < s → s ≤ k + 1 →
      genPoly1234At2ByAscentMin (k + 2) s t = genPoly1243At2ByDescentMin (k + 2) s t)
    (hdiag : ∀ s, 1 ≤ s → s ≤ k + 1 →
      genPoly1234At2ByAscentMin (k + 2) s s + genPoly1234At2ByAscentMin (k + 2) s (k + 2) =
        genPoly1243At2ByDescentMin (k + 2) s (s + 1))
    {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ k + 1) :
    genPoly1234At2ByAscent (k + 2) s = genPoly1243At2ByDescent (k + 2) s := by
  rw [genPoly1234At2ByAscent_eq_sum (k + 2) s hs hsn,
      genPoly1243At2ByDescent_eq_sum (k + 2) s hs hsn]
  have hIcc : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hs_not : s ∉ Finset.Icc 1 (s - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
  rw [hIcc, Finset.sum_insert hs_not]
  have hsum_min : ∑ t ∈ Finset.Icc 1 (s - 1), genPoly1234At2ByAscentMin (k + 2) s t =
      ∑ t ∈ Finset.Icc 1 (s - 1), genPoly1243At2ByDescentMin (k + 2) s t := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht
    exact hmin s t ht.1 (by omega) hsn
  have hdg := hdiag s hs hsn
  rw [hsum_min, ← hdg, ← add_assoc]
  exact congrArg (· + ∑ t ∈ Finset.Icc 1 (s - 1), genPoly1243At2ByDescentMin (k + 2) s t)
    (add_comm _ _)

private lemma genPoly_eq_all_of_lt (n : ℕ) :
    (∀ s t, 1 ≤ t → t < s → s ≤ n - 1 →
      genPoly1234At2ByAscentMin n s t = genPoly1243At2ByDescentMin n s t) ∧
    (∀ s, 1 ≤ s → s ≤ n - 1 →
      genPoly1234At2ByAscent n s = genPoly1243At2ByDescent n s) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact ⟨fun s t _ _ hsn ↦ by omega, fun s hs hsn ↦ by omega⟩
    · exact ⟨fun s t _ _ hsn ↦ by omega, fun s hs hsn ↦ by omega⟩
    · have ih_min : ∀ m < k + 2, ∀ s t, 1 ≤ t → t < s → s ≤ m - 1 →
          genPoly1234At2ByAscentMin m s t = genPoly1243At2ByDescentMin m s t :=
        fun m hm ↦ (ih m hm).1
      have ih_s : ∀ m < k + 2, ∀ s, 1 ≤ s → s ≤ m - 1 →
          genPoly1234At2ByAscent m s = genPoly1243At2ByDescent m s :=
        fun m hm ↦ (ih m hm).2
      have hmin : ∀ s t, 1 ≤ t → t < s → s ≤ k + 1 →
          genPoly1234At2ByAscentMin (k + 2) s t = genPoly1243At2ByDescentMin (k + 2) s t :=
        fun s t ht hts hsn ↦ genPoly_min_step k ih_min ih_s ht hts hsn
      have hdiag : ∀ s, 1 ≤ s → s ≤ k + 1 →
          genPoly1234At2ByAscentMin (k + 2) s s + genPoly1234At2ByAscentMin (k + 2) s (k + 2) =
            genPoly1243At2ByDescentMin (k + 2) s (s + 1) :=
        fun s hs hsn ↦ genPoly_diag_step k (ih_s (k + 1) (Nat.lt_succ_self _)) hs hsn
      exact ⟨hmin, fun s hs hsn ↦ genPoly_s_step k hmin hdiag hs hsn⟩

/-- Equality of doubly refined generating polynomials `P_{n, 1\underline{2}34, s, t}(x)` and
`P_{n, 1\underline{2}43, s, t}(x)` for all `n ≥ 1` and `1 ≤ t < s ≤ n - 1`. -/
theorem genPoly1234At2ByAscentMin_eq_byDescentMin (n s t : ℕ) (ht : 1 ≤ t) (hts : t < s)
    (hsn : s ≤ n - 1) :
    genPoly1234At2ByAscentMin n s t = genPoly1243At2ByDescentMin n s t :=
  (genPoly_eq_all_of_lt n).1 s t ht hts hsn

/-- Equality of singly refined generating polynomials `P_{n, 1\underline{2}34, s}(x)` and
`P_{n, 1\underline{2}43, s}(x)` for all `n ≥ 1` and `1 ≤ s ≤ n - 1`. -/
theorem genPoly1234At2ByAscent_eq_byDescent (n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n - 1) :
    genPoly1234At2ByAscent n s = genPoly1243At2ByDescent n s :=
  (genPoly_eq_all_of_lt n).2 s hs hsn

/-- `1\underline{2}34` and `1\underline{2}43` are `pmp`-Wilf equivalent
(`1\underline{2}34 \equiv_{pmp} 1\underline{2}43`). -/
theorem isPmpWilfEquivalent_pmp1234At2_pmp1243At2 :
    pmp1234At2.IsPmpWilfEquivalent pmp1243At2 := by
  intro n
  rw [pmpGenPoly_pmp1234At2 n, pmpGenPoly_pmp1243At2 n]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun s hs ↦
    genPoly1234At2ByAscent_eq_byDescent n s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2)

end Lemma22AndTheorem19

end MarkedPattern

end Papers.arxiv_2102_03867
