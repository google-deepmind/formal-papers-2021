module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14197.TernaryQueue

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-!
# Meet-in-the-Middle Queue Split and $S_3$-Symmetry Reduction for Ternary Twins

Formalization of the prefix/suffix reversal meet-in-the-middle characterization
(`hasRTwins_append_iff_qtState`) and the $S_3$-orbit canonical word count reduction
(`card_filter_hasRTwins_append_canonWords`) supporting Table 3 and
Theorem 1.1 of Dudek–Grytczuk–Ruciński, *Long twins in random words*
(`arXiv:2112.14197v3`).
-/

public section

namespace Papers.arxiv_2112_14197

open Finset

section MeetInMiddle

private lemma strictMono_lt_iff_fin_card {t L : ℕ} (f : Fin t → ℕ) (hf : StrictMono f) :
    ∀ j : Fin t, f j < L ↔ j.val < (Finset.univ.filter fun j : Fin t ↦ f j < L).card := by
  intro j
  let S : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ f i < L
  constructor
  · intro hjL
    have hsub : Finset.Iic j ⊆ S := by
      intro i hi
      rw [Finset.mem_Iic] at hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hf.monotone hi).trans_lt hjL⟩
    have hcard : (Finset.Iic j).card ≤ S.card := Finset.card_le_card hsub
    have hic : (Finset.Iic j).card = j.val + 1 := by
      rw [Fin.card_Iic]
    change j.val < S.card
    omega
  · intro hjN
    change j.val < S.card at hjN
    by_contra hjge
    have hge : L ≤ f j := Nat.not_lt.mp hjge
    have hsub : S ⊆ Finset.univ.filter fun i : Fin t ↦ i.val < j.val := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hij
      have hji : j ≤ i := Nat.not_lt.mp hij
      exact absurd (hi.2) (Nat.not_lt.mpr (hge.trans (hf.monotone hji)))
    have hcard := Finset.card_le_card hsub
    have hlt_card : (Finset.univ.filter fun i : Fin t ↦ i.val < j.val).card = j.val :=
      Finset.card_bij (fun i _ ↦ i.val)
        (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩) |>.trans
        (Finset.card_range j.val)
    omega

private lemma list_ofFn_getD {L : ℕ} (u : Fin L → Fin 3) {i : ℕ} (hi : i < L) :
    (List.ofFn u).getD i 0 = u ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma list_ofFn_rev_getD {R : ℕ} (v : Fin R → Fin 3) {i : ℕ} (hi : i < R) :
    (List.ofFn v).reverse.getD i 0 = v ⟨R - 1 - i, by omega⟩ := by
  rw [List.getD_eq_getElem?_getD]
  have hi' : i < (List.ofFn v).reverse.length := by simpa using hi
  rw [List.getElem?_eq_getElem hi', Option.getD_some, List.getElem_reverse]
  simp [List.length_ofFn, Nat.sub_sub]

private lemma fin_append_of_lt {L R : ℕ} (u : Fin L → Fin 3) (v : Fin R → Fin 3)
    {x : Fin (L + R)} (hx : x.val < L) :
    Fin.append u v x = u ⟨x.val, hx⟩ := by
  have hx' : x = Fin.castAdd R ⟨x.val, hx⟩ := Fin.ext rfl
  conv_lhs => rw [hx']
  exact Fin.append_left u v ⟨x.val, hx⟩

private lemma fin_append_of_ge {L R : ℕ} (u : Fin L → Fin 3) (v : Fin R → Fin 3)
    {x : Fin (L + R)} (hx : L ≤ x.val) :
    Fin.append u v x = v ⟨x.val - L, by omega⟩ := by
  have hx' : x = Fin.natAdd L ⟨x.val - L, by omega⟩ := by
    ext; change x.val = L + (x.val - L); omega
  conv_lhs => rw [hx']
  exact Fin.append_right u v ⟨x.val - L, by omega⟩

/-- Meet-in-the-middle characterization of `HasRTwins 2 t (Fin.append u v)` via `qtState u` and
`qtState (List.ofFn v).reverse`. -/
theorem hasRTwins_append_iff_qtState {L R t : ℕ} (u : Fin L → Fin 3) (v : Fin R → Fin 3) :
    HasRTwins 2 t (Fin.append u v) ↔
      ∃ (q : List (Fin 3)) (mL mR : ℕ),
        mL + 1 ≤ lookupQTrie (qtState (List.ofFn u)) q ∧
        mR + 1 ≤ lookupQTrie (qtState (List.ofFn v).reverse) q.reverse ∧
        t ≤ mL + q.length + mR := by
  constructor
  · intro htw
    rw [hasRTwins_two_iff_canon] at htw
    obtain ⟨e₀, e₁, hcanon, hagree⟩ := htw
    let aL : ℕ := (Finset.univ.filter fun j : Fin t ↦ (e₀ j).val < L).card
    let bL : ℕ := (Finset.univ.filter fun j : Fin t ↦ (e₁ j).val < L).card
    have haL_le : aL ≤ t :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hbL_le : bL ≤ t :=
      (Finset.card_filter_le _ _).trans (by simp)
    have he₀_iff := strictMono_lt_iff_fin_card (L := L) (fun j ↦ (e₀ j).val)
      (fun a b hab ↦ e₀.strictMono hab)
    have he₁_iff := strictMono_lt_iff_fin_card (L := L) (fun j ↦ (e₁ j).val)
      (fun a b hab ↦ e₁.strictMono hab)
    have haL_ge : ∀ k : ℕ, aL ≤ k → ∀ hk : k < t, L ≤ (e₀ ⟨k, hk⟩).val := fun k hk hk' ↦
      Nat.not_lt.mp fun hlt ↦ by
        have h' := (he₀_iff ⟨k, hk'⟩).mp hlt
        change k < aL at h'
        omega
    have hbL_ge : ∀ k : ℕ, bL ≤ k → ∀ hk : k < t, L ≤ (e₁ ⟨k, hk⟩).val := fun k hk hk' ↦
      Nat.not_lt.mp fun hlt ↦ by
        have h' := (he₁_iff ⟨k, hk'⟩).mp hlt
        change k < bL at h'
        omega
    have hba : bL ≤ aL := by
      refine Finset.card_le_card fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, (Fin.lt_def.mp (hcanon.lt_pair j)).trans hj.2⟩
    let AL : List ℕ := (List.range aL).map fun k ↦ if hk : k < t then (e₀ ⟨k, hk⟩).val else 0
    let BL : List ℕ := (List.range bL).map fun k ↦ if hk : k < t then (e₁ ⟨k, hk⟩).val else 0
    let AR : List ℕ := ((List.range (t - bL)).map fun k ↦
      if hk : bL + k < t then L + R - 1 - (e₁ ⟨bL + k, hk⟩).val else 0).reverse
    let BR : List ℕ := ((List.range (t - aL)).map fun k ↦
      if hk : aL + k < t then L + R - 1 - (e₀ ⟨aL + k, hk⟩).val else 0).reverse
    have hAL_len : AL.length = aL := by simp [AL]
    have hBL_len : BL.length = bL := by simp [BL]
    have hAR_len : AR.length = t - bL := by simp [AR]
    have hBR_len : BR.length = t - aL := by simp [BR]
    have hAL_get : ∀ (k : ℕ) (hk : k < aL),
        AL[k]'(by omega) = (e₀ ⟨k, hk.trans_le haL_le⟩).val := fun k hk ↦ by
      simp [AL, hk.trans_le haL_le]
    have hBL_get : ∀ (k : ℕ) (hk : k < bL),
        BL[k]'(by omega) = (e₁ ⟨k, hk.trans_le hbL_le⟩).val := fun k hk ↦ by
      simp [BL, hk.trans_le hbL_le]
    have hAR_get : ∀ (k : ℕ) (hk : k < t - bL),
        AR[k]'(by omega) = L + R - 1 - (e₁ ⟨t - 1 - k, by omega⟩).val := fun k hk ↦ by
      simp only [AR, List.getElem_reverse, List.length_map, List.length_range,
        List.getElem_map, List.getElem_range]
      have hsum : bL + (t - bL - 1 - k) = t - 1 - k := by omega
      simp [hsum, show t - 1 - k < t by omega]
    have hBR_get : ∀ (k : ℕ) (hk : k < t - aL),
        BR[k]'(by omega) = L + R - 1 - (e₀ ⟨t - 1 - k, by omega⟩).val := fun k hk ↦ by
      simp only [BR, List.getElem_reverse, List.length_map, List.length_range,
        List.getElem_map, List.getElem_range]
      have hsum : aL + (t - aL - 1 - k) = t - 1 - k := by omega
      simp [hsum, show t - 1 - k < t by omega]
    have hcL : CanonPrefix (List.ofFn u) AL BL := {
      pairwiseA := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [hAL_len] at hi hj
        rw [hAL_get i hi, hAL_get j hj]
        exact e₀.strictMono hij
      pairwiseB := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [hBL_len] at hi hj
        rw [hBL_get i hi, hBL_get j hj]
        exact e₁.strictMono hij
      ltA := fun a ha ↦ by
        rw [List.mem_iff_getElem] at ha
        obtain ⟨k, hk, rfl⟩ := ha
        rw [hAL_len] at hk
        rw [hAL_get k hk, List.length_ofFn]
        exact (he₀_iff ⟨k, hk.trans_le haL_le⟩).mpr hk
      ltB := fun b hb ↦ by
        rw [List.mem_iff_getElem] at hb
        obtain ⟨k, hk, rfl⟩ := hb
        rw [hBL_len] at hk
        rw [hBL_get k hk, List.length_ofFn]
        exact (he₁_iff ⟨k, hk.trans_le hbL_le⟩).mpr hk
      disj := fun x hxA hxB ↦ by
        rw [List.mem_iff_getElem] at hxA hxB
        obtain ⟨i, hi, rfl⟩ := hxA
        obtain ⟨j, hj, hji⟩ := hxB
        rw [hAL_len] at hi
        rw [hBL_len] at hj
        rw [hAL_get i hi, hBL_get j hj] at hji
        have hset := hcanon.disjoint
        rw [Set.disjoint_left] at hset
        exact hset ⟨⟨i, hi.trans_le haL_le⟩, rfl⟩ ⟨⟨j, hj.trans_le hbL_le⟩, Fin.ext hji⟩
      len_le := by omega
      order_lt := fun j hj ↦ by
        rw [hBL_len] at hj
        rw [hAL_get j (hj.trans_le hba), hBL_get j hj]
        exact hcanon.lt_pair ⟨j, hj.trans_le hbL_le⟩
      agree := fun j hj ↦ by
        rw [hBL_len] at hj
        have hiL := (he₀_iff ⟨j, (hj.trans_le hba).trans_le haL_le⟩).mpr (hj.trans_le hba)
        have hjL := (he₁_iff ⟨j, hj.trans_le hbL_le⟩).mpr hj
        rw [hAL_get j (hj.trans_le hba), hBL_get j hj, list_ofFn_getD u hiL,
          list_ofFn_getD u hjL, ← fin_append_of_lt u v hiL, ← fin_append_of_lt u v hjL]
        exact hagree ⟨j, hj.trans_le hbL_le⟩
    }
    have hcR : CanonPrefix (List.ofFn v).reverse AR BR := {
      pairwiseA := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [hAR_len] at hi hj
        rw [hAR_get i hi, hAR_get j hj]
        have h1 : t - 1 - j < t - 1 - i := by omega
        have hlt : e₁ ⟨t - 1 - j, by omega⟩ < e₁ ⟨t - 1 - i, by omega⟩ := e₁.strictMono h1
        have hge := hbL_ge (t - 1 - j) (by omega) (by omega)
        have hltR := (e₁ ⟨t - 1 - i, by omega⟩).isLt
        omega
      pairwiseB := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [hBR_len] at hi hj
        rw [hBR_get i hi, hBR_get j hj]
        have h1 : t - 1 - j < t - 1 - i := by omega
        have hlt : e₀ ⟨t - 1 - j, by omega⟩ < e₀ ⟨t - 1 - i, by omega⟩ := e₀.strictMono h1
        have hge := haL_ge (t - 1 - j) (by omega) (by omega)
        have hltR := (e₀ ⟨t - 1 - i, by omega⟩).isLt
        omega
      ltA := fun a ha ↦ by
        rw [List.mem_iff_getElem] at ha
        obtain ⟨k, hk, rfl⟩ := ha
        rw [hAR_len] at hk
        rw [hAR_get k hk, List.length_reverse, List.length_ofFn]
        have hge := hbL_ge (t - 1 - k) (by omega) (by omega)
        have hltR := (e₁ ⟨t - 1 - k, by omega⟩).isLt
        omega
      ltB := fun b hb ↦ by
        rw [List.mem_iff_getElem] at hb
        obtain ⟨k, hk, rfl⟩ := hb
        rw [hBR_len] at hk
        rw [hBR_get k hk, List.length_reverse, List.length_ofFn]
        have hge := haL_ge (t - 1 - k) (by omega) (by omega)
        have hltR := (e₀ ⟨t - 1 - k, by omega⟩).isLt
        omega
      disj := fun x hxA hxB ↦ by
        rw [List.mem_iff_getElem] at hxA hxB
        obtain ⟨i, hi, rfl⟩ := hxA
        obtain ⟨j, hj, hji⟩ := hxB
        rw [hAR_len] at hi
        rw [hBR_len] at hj
        rw [hAR_get i hi, hBR_get j hj] at hji
        have hlt1 := (e₁ ⟨t - 1 - i, by omega⟩).isLt
        have hlt0 := (e₀ ⟨t - 1 - j, by omega⟩).isLt
        have heq : (e₁ ⟨t - 1 - i, by omega⟩).val = (e₀ ⟨t - 1 - j, by omega⟩).val := by omega
        have hset := hcanon.disjoint
        rw [Set.disjoint_left] at hset
        exact hset ⟨⟨t - 1 - j, by omega⟩, rfl⟩ ⟨⟨t - 1 - i, by omega⟩, Fin.ext heq⟩
      len_le := by omega
      order_lt := fun j hj ↦ by
        rw [hBR_len] at hj
        rw [hAR_get j (by omega), hBR_get j hj]
        have hlt := hcanon.lt_pair ⟨t - 1 - j, by omega⟩
        have hlt1 := (e₁ ⟨t - 1 - j, by omega⟩).isLt
        have hge := haL_ge (t - 1 - j) (by omega) (by omega)
        omega
      agree := fun j hj ↦ by
        rw [hBR_len] at hj
        have hge0 := haL_ge (t - 1 - j) (by omega) (by omega)
        have hge1 := hbL_ge (t - 1 - j) (by omega) (by omega)
        have hlt0 := (e₀ ⟨t - 1 - j, by omega⟩).isLt
        have hlt1 := (e₁ ⟨t - 1 - j, by omega⟩).isLt
        rw [hAR_get j (by omega), hBR_get j hj,
          list_ofFn_rev_getD v (by omega), list_ofFn_rev_getD v (by omega)]
        have hi1 : R - 1 - (L + R - 1 - (e₁ ⟨t - 1 - j, by omega⟩).val) =
            (e₁ ⟨t - 1 - j, by omega⟩).val - L := by omega
        have hi0 : R - 1 - (L + R - 1 - (e₀ ⟨t - 1 - j, by omega⟩).val) =
            (e₀ ⟨t - 1 - j, by omega⟩).val - L := by omega
        simp_rw [hi1, hi0, ← fin_append_of_ge u v hge1, ← fin_append_of_ge u v hge0]
        exact (hagree ⟨t - 1 - j, by omega⟩).symm
    }
    let q := prefixQueue (List.ofFn u) AL BL
    have hq_len : q.length = aL - bL := by
      simp [q, prefixQueue_eq, hAL_len, hBL_len]
    have hqR : prefixQueue (List.ofFn v).reverse AR BR = q.reverse := by
      refine List.ext_getElem
        (by simp [q, prefixQueue_eq, hAR_len, hBR_len, hAL_len, hBL_len]; omega)
        fun k hk₁ hk₂ ↦ ?_
      simp only [prefixQueue_eq, List.length_map, List.length_drop, hAR_len, hBR_len] at hk₁
      have hkb : k < aL - bL := by
        have := hk₁
        have := haL_le
        have := hba
        omega
      simp only [q, prefixQueue_eq, List.getElem_map, List.getElem_drop, List.getElem_reverse,
        List.length_map, List.length_drop, hAL_len, hBL_len]
      have har_idx : AR[BR.length + k]'(by rw [hBR_len, hAR_len]; omega) =
          L + R - 1 - (e₁ ⟨t - 1 - (t - aL + k), by omega⟩).val := by
        have h1 : AR[BR.length + k]'(by rw [hBR_len, hAR_len]; omega) =
            AR[t - aL + k]'(by rw [hAR_len]; omega) := by
          simp [hBR_len]
        exact h1.trans (hAR_get (t - aL + k) (by omega))
      rw [har_idx, hAL_get (bL + (aL - bL - 1 - k)) (by omega)]
      have hlt_L := (he₀_iff ⟨bL + (aL - bL - 1 - k), by omega⟩).mpr
        (by change bL + (aL - bL - 1 - k) < aL; omega)
      have hge_R := hbL_ge (t - 1 - (t - aL + k)) (by omega) (by omega)
      have hlt1 := (e₁ ⟨t - 1 - (t - aL + k), by omega⟩).isLt
      rw [list_ofFn_rev_getD v (by omega), list_ofFn_getD u hlt_L]
      have his : R - 1 - (L + R - 1 - (e₁ ⟨t - 1 - (t - aL + k), by omega⟩).val) =
          (e₁ ⟨t - 1 - (t - aL + k), by omega⟩).val - L := by omega
      simp_rw [his, ← fin_append_of_ge u v hge_R, ← fin_append_of_lt u v hlt_L]
      have hidx_eq : t - 1 - (t - aL + k) = bL + (aL - bL - 1 - k) := by omega
      rw [show (⟨t - 1 - (t - aL + k), by omega⟩ : Fin t) =
          ⟨bL + (aL - bL - 1 - k), by omega⟩ from Fin.ext hidx_eq]
      exact (hagree ⟨bL + (aL - bL - 1 - k), by omega⟩).symm
    refine ⟨q, bL, t - aL, ?_, ?_, ?_⟩
    · exact (lookupQTrie_qtState_ge_iff (List.ofFn u) q bL).mpr
        ⟨AL, BL, hcL, rfl, by omega⟩
    · exact (lookupQTrie_qtState_ge_iff (List.ofFn v).reverse q.reverse (t - aL)).mpr
        ⟨AR, BR, hcR, hqR, by omega⟩
    · rw [hq_len]; omega
  · rintro ⟨q, mL, mR, hL, hR, ht⟩
    obtain ⟨AL, BL, hcL, hqL, hmL⟩ := (lookupQTrie_qtState_ge_iff (List.ofFn u) q mL).mp hL
    obtain ⟨AR, BR, hcR, hqR, hmR⟩ :=
      (lookupQTrie_qtState_ge_iff (List.ofFn v).reverse q.reverse mR).mp hR
    have hqL_len : q.length = AL.length - BL.length := by
      have := congrArg List.length hqL
      simpa [prefixQueue_eq] using this.symm
    have hqR_len : q.length = AR.length - BR.length := by
      have := congrArg List.length hqR
      simpa [prefixQueue_eq] using this.symm
    have hAL_eq : AL.length = BL.length + q.length := by
      have := hcL.len_le; omega
    have hAR_eq : AR.length = BR.length + q.length := by
      have := hcR.len_le; omega
    let M : ℕ := BL.length + q.length + BR.length
    have htM : t ≤ M := by omega
    refine HasRTwins.mono_len htM ?_
    let p₀ : Fin M → Fin (L + R) := fun j ↦
      if hj : j.val < AL.length then
        ⟨AL[j.val]'hj, (hcL.ltA _ (List.getElem_mem _)).trans_le (by simp)⟩
      else
        let k := BR.length - 1 - (j.val - AL.length)
        ⟨L + R - 1 - BR[k]'(by omega), by
          have hkR : BR[k]'(by omega) < R := by
            simpa using hcR.ltB _ (List.getElem_mem _)
          omega⟩
    let p₁ : Fin M → Fin (L + R) := fun j ↦
      if hj : j.val < BL.length then
        ⟨BL[j.val]'hj, (hcL.ltB _ (List.getElem_mem _)).trans_le (by simp)⟩
      else
        let k := AR.length - 1 - (j.val - BL.length)
        ⟨L + R - 1 - AR[k]'(by omega), by
          have hkR : AR[k]'(by omega) < R := by
            simpa using hcR.ltA _ (List.getElem_mem _)
          omega⟩
    have hp₀_mono : StrictMono p₀ := fun i j hij ↦ by
      dsimp only [p₀]
      by_cases hi : i.val < AL.length <;> by_cases hj : j.val < AL.length <;>
        simp only [hi, hj, ↓reduceDIte]
      · exact (List.pairwise_iff_getElem.mp hcL.pairwiseA) i.val j.val hi hj hij
      · have hiL : AL[i.val]'hi < L := by simpa using hcL.ltA _ (List.getElem_mem _)
        have hjR : BR[BR.length - 1 - (j.val - AL.length)]'(by omega) < R := by
          simpa using hcR.ltB _ (List.getElem_mem _)
        change AL[i.val]'hi < L + R - 1 - BR[BR.length - 1 - (j.val - AL.length)]'(by omega)
        omega
      · exact absurd (lt_of_le_of_lt (Nat.not_lt.mp hi) hij) (Nat.not_lt.mpr hj.le)
      · have hi' : BR.length - 1 - (j.val - AL.length) < BR.length - 1 - (i.val - AL.length) :=
          by omega
        have hlt := (List.pairwise_iff_getElem.mp hcR.pairwiseB) _ _ (by omega) (by omega) hi'
        have hkR : BR[BR.length - 1 - (i.val - AL.length)]'(by omega) < R := by
          simpa using hcR.ltB _ (List.getElem_mem _)
        change L + R - 1 - BR[BR.length - 1 - (i.val - AL.length)]'(by omega) <
          L + R - 1 - BR[BR.length - 1 - (j.val - AL.length)]'(by omega)
        omega
    have hp₁_mono : StrictMono p₁ := fun i j hij ↦ by
      dsimp only [p₁]
      by_cases hi : i.val < BL.length <;> by_cases hj : j.val < BL.length <;>
        simp only [hi, hj, ↓reduceDIte]
      · exact (List.pairwise_iff_getElem.mp hcL.pairwiseB) i.val j.val hi hj hij
      · have hiL : BL[i.val]'hi < L := by simpa using hcL.ltB _ (List.getElem_mem _)
        have hjR : AR[AR.length - 1 - (j.val - BL.length)]'(by omega) < R := by
          simpa using hcR.ltA _ (List.getElem_mem _)
        change BL[i.val]'hi < L + R - 1 - AR[AR.length - 1 - (j.val - BL.length)]'(by omega)
        omega
      · exact absurd (lt_of_le_of_lt (Nat.not_lt.mp hi) hij) (Nat.not_lt.mpr hj.le)
      · have hi' : AR.length - 1 - (j.val - BL.length) < AR.length - 1 - (i.val - BL.length) :=
          by omega
        have hlt := (List.pairwise_iff_getElem.mp hcR.pairwiseA) _ _ (by omega) (by omega) hi'
        have hkR : AR[AR.length - 1 - (i.val - BL.length)]'(by omega) < R := by
          simpa using hcR.ltA _ (List.getElem_mem _)
        change L + R - 1 - AR[AR.length - 1 - (i.val - BL.length)]'(by omega) <
          L + R - 1 - AR[AR.length - 1 - (j.val - BL.length)]'(by omega)
        omega
    let e₀ := OrderEmbedding.ofStrictMono p₀ hp₀_mono
    let e₁ := OrderEmbedding.ofStrictMono p₁ hp₁_mono
    rw [hasRTwins_iff]
    refine ⟨![e₀, e₁], ?_, ?_⟩
    · intro a b hab
      have hdisj : Disjoint (Set.range e₀) (Set.range e₁) := by
        rw [Set.disjoint_left]
        rintro x ⟨i, rfl⟩ ⟨j, hj⟩
        have hval := congrArg Fin.val hj
        dsimp only [e₀, e₁, OrderEmbedding.coe_ofStrictMono, p₀, p₁] at hval
        by_cases hi : i.val < AL.length <;> by_cases hj' : j.val < BL.length <;>
          simp only [hi, hj', ↓reduceDIte] at hval
        · exact hcL.disj (AL[i.val]'hi) (List.getElem_mem _)
            (by rw [← hval]; exact List.getElem_mem _)
        · have hiL : AL[i.val]'hi < L := by simpa using hcL.ltA _ (List.getElem_mem _)
          have hjR : AR[AR.length - 1 - (j.val - BL.length)]'(by omega) < R := by
            simpa using hcR.ltA _ (List.getElem_mem _)
          omega
        · have hjL : BL[j.val]'hj' < L := by simpa using hcL.ltB _ (List.getElem_mem _)
          have hiR : BR[BR.length - 1 - (i.val - AL.length)]'(by omega) < R := by
            simpa using hcR.ltB _ (List.getElem_mem _)
          omega
        · have hiR : BR[BR.length - 1 - (i.val - AL.length)]'(by omega) < R := by
            simpa using hcR.ltB _ (List.getElem_mem _)
          have hjR : AR[AR.length - 1 - (j.val - BL.length)]'(by omega) < R := by
            simpa using hcR.ltA _ (List.getElem_mem _)
          have heq : AR[AR.length - 1 - (j.val - BL.length)]'(by omega) =
              BR[BR.length - 1 - (i.val - AL.length)]'(by omega) := by omega
          exact hcR.disj _ (List.getElem_mem _) (by rw [heq]; exact List.getElem_mem _)
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hab
    · have h01 : ∀ j : Fin M, Fin.append u v (e₀ j) = Fin.append u v (e₁ j) := fun j ↦ by
        dsimp only [e₀, e₁, OrderEmbedding.coe_ofStrictMono, p₀, p₁]
        by_cases hjB : j.val < BL.length
        · have hjA : j.val < AL.length := lt_of_lt_of_le hjB hcL.len_le
          simp only [dite_eq_left hjA, dite_eq_left hjB]
          have hlt1 : AL[j.val]'hjA < L := by simpa using hcL.ltA _ (List.getElem_mem _)
          have hlt2 : BL[j.val]'hjB < L := by simpa using hcL.ltB _ (List.getElem_mem _)
          rw [fin_append_of_lt u v hlt1, fin_append_of_lt u v hlt2,
            ← list_ofFn_getD u hlt1, ← list_ofFn_getD u hlt2]
          exact hcL.agree j.val hjB
        · by_cases hjA : j.val < AL.length
          · simp only [dite_eq_left hjA, dite_eq_right hjB]
            have hlt1 : AL[j.val]'hjA < L := by simpa using hcL.ltA _ (List.getElem_mem _)
            have hk : j.val - BL.length < q.length := by omega
            have hidxR : AR.length - 1 - (j.val - BL.length) =
                BR.length + (q.length - 1 - (j.val - BL.length)) := by omega
            have har_lt : AR[AR.length - 1 - (j.val - BL.length)]'(by omega) < R := by
              simpa using hcR.ltA _ (List.getElem_mem _)
            have hge2 : L ≤ L + R - 1 - AR[AR.length - 1 - (j.val - BL.length)]'(by omega) := by
              omega
            rw [fin_append_of_lt u v hlt1, fin_append_of_ge u v hge2, ← list_ofFn_getD u hlt1]
            have hsub2 : L + R - 1 - AR[AR.length - 1 - (j.val - BL.length)]'(by omega) - L =
                R - 1 - AR[AR.length - 1 - (j.val - BL.length)]'(by omega) := by omega
            have hv2 : v ⟨R - 1 - AR[AR.length - 1 - (j.val - BL.length)]'(by omega), by omega⟩ =
                (List.ofFn v).reverse.getD
                  (AR[AR.length - 1 - (j.val - BL.length)]'(by omega)) 0 := by
              rw [list_ofFn_rev_getD v har_lt]
            rw [show (⟨L + R - 1 - AR[AR.length - 1 - (j.val - BL.length)]'(by omega) - L,
                by omega⟩ : Fin R) =
                ⟨R - 1 - AR[AR.length - 1 - (j.val - BL.length)]'(by omega), by omega⟩ from
                Fin.ext hsub2, hv2]
            have hq_l : (List.ofFn u).getD (AL[j.val]'hjA) 0 = q[j.val - BL.length]'hk := by
              have hq1 := congrArg (fun xs : List (Fin 3) ↦ xs[j.val - BL.length]?) hqL
              simp only [prefixQueue_eq, List.getElem?_map, List.getElem?_drop,
                show BL.length + (j.val - BL.length) = j.val by omega,
                List.getElem?_eq_getElem hjA, Option.map_some,
                List.getElem?_eq_getElem hk, Option.some.injEq] at hq1
              exact hq1
            have hq_r : (List.ofFn v).reverse.getD
                (AR[AR.length - 1 - (j.val - BL.length)]'(by omega)) 0 =
                q.reverse[q.length - 1 - (j.val - BL.length)]'(by simp; omega) := by
              have hq2 := congrArg (fun xs : List (Fin 3) ↦
                xs[q.length - 1 - (j.val - BL.length)]?) hqR
              simp only [prefixQueue_eq, List.getElem?_map, List.getElem?_drop, ← hidxR] at hq2
              rw [List.getElem?_eq_getElem (by omega), Option.map_some,
                List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at hq2
              exact hq2
            rw [hq_l, hq_r, List.getElem_reverse]
            congr 1; omega
          · simp only [dite_eq_right hjA, dite_eq_right hjB]
            have har_lt : AR[AR.length - 1 - (j.val - BL.length)]'(by omega) < R := by
              simpa using hcR.ltA _ (List.getElem_mem _)
            have hbr_lt : BR[BR.length - 1 - (j.val - AL.length)]'(by omega) < R := by
              simpa using hcR.ltB _ (List.getElem_mem _)
            have hge1 : L ≤ L + R - 1 - BR[BR.length - 1 - (j.val - AL.length)]'(by omega) := by
              omega
            have hge2 : L ≤ L + R - 1 - AR[AR.length - 1 - (j.val - BL.length)]'(by omega) := by
              omega
            rw [fin_append_of_ge u v hge1, fin_append_of_ge u v hge2]
            have hidx_eq : AR.length - 1 - (j.val - BL.length) =
                BR.length - 1 - (j.val - AL.length) := by omega
            have hv1 : v ⟨L + R - 1 - BR[BR.length - 1 - (j.val - AL.length)]'(by omega) - L,
                by omega⟩ =
                (List.ofFn v).reverse.getD
                  (BR[BR.length - 1 - (j.val - AL.length)]'(by omega)) 0 := by
              rw [list_ofFn_rev_getD v hbr_lt]; congr 1; ext; dsimp; omega
            have hv2 : v ⟨L + R - 1 - AR[AR.length - 1 - (j.val - BL.length)]'(by omega) - L,
                by omega⟩ =
                (List.ofFn v).reverse.getD
                  (AR[AR.length - 1 - (j.val - BL.length)]'(by omega)) 0 := by
              rw [list_ofFn_rev_getD v har_lt]; congr 1; ext; dsimp; omega
            rw [hv1, hv2]
            simp_rw [hidx_eq]
            exact (hcR.agree (BR.length - 1 - (j.val - AL.length)) (by omega)).symm
      intro a b j
      fin_cases a <;> fin_cases b
      · rfl
      · exact h01 j
      · exact (h01 j).symm
      · rfl

/-- Total count of `(Fin (L + R) → Fin 3)` words having `2`-twins of length `t`, reduced via
`canonWords L` and `S_3` symmetry. -/
theorem card_filter_hasRTwins_append_canonWords (L R t : ℕ) :
    (Finset.univ.filter fun w : Fin (L + R) → Fin 3 ↦ HasRTwins 2 t w).card =
      evalWeightedWords (fun uList ↦
        (Finset.univ.filter fun v : Fin R → Fin 3 ↦
          HasRTwins 2 t (Fin.append (fun i : Fin L ↦ uList.getD i.val 0) v)).card)
        (canonWords L) := by
  classical
  let f : List (Fin 3) → ℕ := fun uList ↦
    if h : uList.length = L then
      (Finset.univ.filter fun v : Fin R → Fin 3 ↦
        HasRTwins 2 t (Fin.append (fun i : Fin L ↦ uList[i.val]'(h ▸ i.isLt)) v)).card
    else 0
  have hf_sym : ∀ (σ : Equiv.Perm (Fin 3)) (xs : List (Fin 3)), f (xs.map σ) = f xs := by
    intro σ xs
    dsimp only [f]
    by_cases h : xs.length = L
    · have h' : (xs.map σ).length = L := by simpa using h
      rw [dite_eq_left h', dite_eq_left h]
      refine Finset.card_bij (fun v _ i ↦ σ⁻¹ (v i)) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hcomp :
            Fin.append (fun i : Fin L ↦ (xs.map σ)[i.val]'(h' ▸ i.isLt)) v =
              σ ∘ Fin.append (fun i : Fin L ↦ xs[i.val]'(h ▸ i.isLt)) (fun j ↦ σ⁻¹ (v j)) := by
          ext k
          cases k using Fin.addCases with
          | left i => simp [List.getElem_map]
          | right j => simp
        rw [hcomp, hasRTwins_map_iff σ.injective] at hv
        exact hv.2
      · intro v₁ _ v₂ _ h12
        funext j
        exact σ.symm.injective (congrFun h12 j)
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine ⟨fun j ↦ σ (v j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hcomp :
              Fin.append (fun i : Fin L ↦ (xs.map σ)[i.val]'(h' ▸ i.isLt)) (fun j ↦ σ (v j)) =
                σ ∘ Fin.append (fun i : Fin L ↦ xs[i.val]'(h ▸ i.isLt)) v := by
            ext k
            cases k using Fin.addCases with
            | left i => simp [List.getElem_map]
            | right j => simp
          rw [hcomp, hasRTwins_map_iff σ.injective]
          exact hv.2
        · ext j; simp
    · have h' : (xs.map σ).length ≠ L := by simpa using h
      rw [dite_eq_right h', dite_eq_right h]
  have heval := evalCanonWords_eq_sum (L := L) f hf_sym
  have hlhs :
      evalWeightedWords f (canonWords L) =
        evalWeightedWords (fun uList ↦
          (Finset.univ.filter fun v : Fin R → Fin 3 ↦
            HasRTwins 2 t (Fin.append (fun i : Fin L ↦ uList.getD i.val 0) v)).card)
          (canonWords L) := by
    simp only [evalWeightedWords_eq]
    congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    have hlen : p.1.length = L := canonWords_length hp
    congr 1
    dsimp only [f]
    rw [dite_eq_left hlen]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hu : (fun i : Fin L ↦ p.1[i.val]'(hlen ▸ i.isLt)) =
        (fun i : Fin L ↦ p.1.getD i.val 0) := by
      ext i
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ i.isLt), Option.getD_some]
    rw [hu]
  have hrhs :
      (∑ u : Fin L → Fin 3, f (List.ofFn u)) =
        (Finset.univ.filter fun w : Fin (L + R) → Fin 3 ↦ HasRTwins 2 t w).card := by
    have hsimp : ∀ u : Fin L → Fin 3,
        f (List.ofFn u) =
          (Finset.univ.filter fun v : Fin R → Fin 3 ↦ HasRTwins 2 t (Fin.append u v)).card := by
      intro u
      have hlen : (List.ofFn u).length = L := List.length_ofFn
      dsimp only [f]
      rw [dite_eq_left hlen]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hu : (fun i : Fin L ↦ (List.ofFn u)[i.val]'(by simp [hlen])) = u := by
        ext i; simp [List.getElem_ofFn]
      rw [hu]
    simp_rw [hsimp]
    let e : (Fin L → Fin 3) × (Fin R → Fin 3) ≃ (Fin (L + R) → Fin 3) :=
      { toFun := fun p ↦ Fin.append p.1 p.2
        invFun := fun w ↦ (fun i ↦ w (Fin.castAdd R i), fun j ↦ w (Fin.natAdd L j))
        left_inv := fun ⟨u, v⟩ ↦ by
          ext i <;> simp
        right_inv := fun w ↦ by
          ext k
          cases k using Fin.addCases with
          | left i => simp
          | right j => simp }
    have hcard :
        (Finset.univ.filter fun w : Fin (L + R) → Fin 3 ↦ HasRTwins 2 t w).card =
          (Finset.univ.filter fun p : (Fin L → Fin 3) × (Fin R → Fin 3) ↦
            HasRTwins 2 t (Fin.append p.1 p.2)).card := by
      refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hw_eq : Fin.append (fun i ↦ w (Fin.castAdd R i)) (fun j ↦ w (Fin.natAdd L j)) = w := by
          ext k
          cases k using Fin.addCases with
          | left i => simp
          | right j => simp
        simpa [e, hw_eq] using hw.2
      · intro w₁ _ w₂ _ h
        exact e.symm.injective h
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, e.symm_apply_apply p⟩
    rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_filter]
  rw [← hrhs, ← heval, hlhs]

end MeetInMiddle

end Papers.arxiv_2112_14197
