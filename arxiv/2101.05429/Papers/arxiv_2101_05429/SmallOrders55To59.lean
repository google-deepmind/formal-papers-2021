module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Ž. Đoković, "Some new symmetric
   Hadamard matrices", arXiv:2101.05429 (v2), https://arxiv.org/abs/2101.05429, DOI:
   https://doi.org/10.31799/1684-8853-2022-2-2-10. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05429.Propus
import Mathlib.Data.Nat.Bitwise

/-!
# Section 4: Propus Difference Families for Orders v = 55, 57, 59

This module formalizes the half-range compression example, the explicit propus difference
families (PDFs), and the complete verification of Conjecture 1 for orders `v = 55, 57, 59` from
Sections 3 and 4 of Dragomir Ž. Đoković, *"Some new symmetric Hadamard matrices"*
(`arXiv:2101.05429v2`), under standard Lean axioms:

- **Example 1**: half-range compression and reconstruction for the first `(s**)` PDF of order
  `v = 55`.
- **Order `v = 55`**: all 11 explicit PDFs covering the 6 normalized non-exceptional propus
  parameter sets (including the Turyn-series `(sss)` PDF for `(55; 23, 26, 26, 22; 42)`).
- **Order `v = 57`**: the multiplier subgroup `H₅₇ = {1, 7, 49} ≤ (ZMod 57)ˣ` and all 7 explicit
  PDFs covering the 4 normalized non-exceptional propus parameter sets (including the XXSW-series
  `(k*s)` PDF for `(57; 28, 28, 28, 21; 48)`, `H₅₇`-invariance of the `(s**)` PDFs for
  `(57; 27, 26, 26, 22; 44)` and `(57; 27, 25, 25, 23; 43)`, and the Turyn-series `(sss)` PDF
  for `(57; 25, 25, 25, 24; 42)`).
- **Order `v = 59`**: all 6 explicit PDFs covering the 3 normalized non-exceptional propus
  parameter sets, together with `exists_symmHadamard_236` establishing the existence of a
  symmetric Hadamard matrix of order `4 * 59 = 236`.
- **Conjecture 1 verification**: `propusExistenceConjectureAt_55`,
  `propusExistenceConjectureAt_57`, and `propusExistenceConjectureAt_59`.
-/

namespace Papers.arxiv_2101_05429

open _root_.Finset _root_.Matrix

public section

private def finsetOfList {v : ℕ} (L : List ℕ) : Finset (ZMod v) :=
  L.toFinset.image (Nat.cast : ℕ → ZMod v)

private lemma finsetOfList_append {v : ℕ} (L₁ L₂ : List ℕ) :
    finsetOfList (v := v) (L₁ ++ L₂) = finsetOfList L₁ ∪ finsetOfList L₂ := by
  simp [finsetOfList, List.toFinset_append, image_union]

private lemma finsetOfList_cons {v : ℕ} (a : ℕ) (L : List ℕ) :
    finsetOfList (v := v) (a :: L) = insert (a : ZMod v) (finsetOfList L) := by
  simp [finsetOfList]

private lemma finsetOfList_neg_map {v : ℕ} [NeZero v] (L : List ℕ) :
    finsetOfList (v := v) (L.map fun a ↦ (v - a % v) % v) =
      (finsetOfList (v := v) L).image Neg.neg := by
  ext x
  simp only [finsetOfList, mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨(a : ZMod v), ⟨a, ha, rfl⟩, ?_⟩
    have hlt : a % v < v := Nat.mod_lt a (NeZero.pos v)
    rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub,
      ZMod.natCast_mod]
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨(v - a % v) % v, ⟨a, ha, rfl⟩, ?_⟩
    have hlt : a % v < v := Nat.mod_lt a (NeZero.pos v)
    rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub,
      ZMod.natCast_mod]

private def symmList (v k : ℕ) (L' : List ℕ) : List ℕ :=
  let base := L' ++ L'.map (fun a ↦ (v - a % v) % v)
  if Even k then base else 0 :: base

private def skewList (v : ℕ) (L' : List ℕ) : List ℕ :=
  let half := List.range' 1 (v / 2)
  let comp := half.filter fun a ↦ !L'.contains a
  L' ++ comp.map (fun a ↦ (v - a % v) % v)

private lemma reconstructSymm_eq {v : ℕ} (k : ℕ) (X' : Finset (ZMod v)) :
    reconstructSymm k X' =
      if Even k then X' ∪ X'.image Neg.neg else insert 0 (X' ∪ X'.image Neg.neg) := rfl

private lemma reconstructSkew_eq (v : ℕ) (X' : Finset (ZMod v)) :
    reconstructSkew v X' = X' ∪ (halfRange v \ X').image Neg.neg := rfl

private lemma halfRange_eq (v : ℕ) :
    halfRange v = (Finset.Icc 1 (v / 2)).image (Nat.cast : ℕ → ZMod v) := rfl

private lemma finsetOfList_symmList {v : ℕ} [NeZero v] (k : ℕ) (L' : List ℕ) :
    finsetOfList (v := v) (symmList v k L') =
      reconstructSymm (v := v) k (finsetOfList (v := v) L') := by
  unfold symmList
  rw [reconstructSymm_eq]
  split_ifs
  · rw [finsetOfList_append, finsetOfList_neg_map]
  · rw [finsetOfList_cons, finsetOfList_append, finsetOfList_neg_map, Nat.cast_zero]

private lemma reconstructSymm_isNegClosed {v : ℕ} (k : ℕ) (X' : Finset (ZMod v)) :
    (reconstructSymm k X').IsNegClosed := by
  have hbase : (X' ∪ X'.image Neg.neg).IsNegClosed := by
    rw [Finset.isNegClosed_iff]
    intro x hx
    simp only [mem_union, mem_image] at hx ⊢
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl (by simpa using hy)
  rw [reconstructSymm_eq]
  split_ifs
  · exact hbase
  · rw [Finset.isNegClosed_iff] at hbase ⊢
    intro x hx
    simp only [mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · exact Or.inl neg_zero
    · exact Or.inr (hbase hx)

private lemma finsetOfList_subset_halfRange {v : ℕ} (L : List ℕ)
    (hL : L.all fun a ↦ decide (1 ≤ a ∧ a ≤ v / 2)) :
    finsetOfList (v := v) L ⊆ halfRange v := by
  intro x hx
  unfold finsetOfList at hx
  rcases mem_image.mp hx with ⟨a, ha, rfl⟩
  rw [List.mem_toFinset] at ha
  rw [List.all_eq_true] at hL
  have h1 := of_decide_eq_true (hL a ha)
  exact mem_image.mpr ⟨a, Finset.mem_Icc.mpr h1, rfl⟩

private lemma finsetOfList_skewList {v : ℕ} [NeZero v] (L' : List ℕ)
    (hL' : L'.all fun a ↦ decide (1 ≤ a ∧ a ≤ v / 2)) :
    finsetOfList (v := v) (skewList v L') =
      reconstructSkew v (finsetOfList (v := v) L') := by
  unfold skewList
  rw [reconstructSkew_eq, finsetOfList_append, finsetOfList_neg_map]
  congr 2
  ext x
  rw [halfRange_eq]
  simp only [finsetOfList, mem_sdiff, mem_image, Finset.mem_Icc,
    List.mem_toFinset, List.mem_filter, List.mem_range', Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not]
  constructor
  · rintro ⟨a, ⟨⟨k, hk, rfl⟩, haL⟩, rfl⟩
    refine ⟨⟨1 + k, ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · congr 1; omega
    · rintro ⟨b, hbL, hbeq⟩
      have h1 : 1 + 1 * k ≤ v / 2 := by omega
      rw [List.all_eq_true] at hL'
      have hb := of_decide_eq_true (hL' b hbL)
      have hval := congrArg ZMod.val hbeq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
      subst hval
      exact haL hbL
  · rintro ⟨⟨a, ⟨ha1, ha2⟩, rfl⟩, haX⟩
    refine ⟨a, ⟨⟨a - 1, by omega, by omega⟩, fun haL ↦ haX ⟨a, haL, rfl⟩⟩, rfl⟩

private lemma reconstructSkew_isSkewSubset {v : ℕ} [NeZero v] (hv : Odd v)
    {X' : Finset (ZMod v)} (hsub : X' ⊆ halfRange v) :
    IsSkewSubset (reconstructSkew v X') := by
  obtain ⟨h0H, hdisjH, hunionH⟩ := halfRange_partition hv
  rw [reconstructSkew_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mem_union, mem_image, mem_sdiff]
    rintro (h0X | h0_img)
    · exact h0H (hsub h0X)
    · obtain ⟨y, hy, hny⟩ := h0_img
      have hy0 : y = 0 := neg_eq_zero.mp hny
      exact h0H (hy0 ▸ hy.1)
  · rw [disjoint_left]
    intro x hx hnx
    simp only [mem_union, mem_image, mem_sdiff] at hx hnx
    obtain ⟨a, ha, hax⟩ := hnx
    cases hx with
    | inl hx' =>
      cases ha with
      | inl ha' =>
        have hmem : x ∈ (halfRange v).image Neg.neg :=
          mem_image.mpr ⟨a, hsub ha', hax⟩
        exact disjoint_left.mp hdisjH (hsub hx') hmem
      | inr ha_img =>
        obtain ⟨b, hb, hba⟩ := ha_img
        have hbx : b = x := by rw [← hax, ← hba, neg_neg]
        exact hb.2 (hbx ▸ hx')
    | inr hx_img =>
      obtain ⟨b, hb, hbx⟩ := hx_img
      have hab : a = b := neg_injective (hax.trans hbx.symm)
      cases ha with
      | inl ha' => exact hb.2 (hab ▸ ha')
      | inr ha_img =>
        obtain ⟨c, hc, hca⟩ := ha_img
        have hmem : b ∈ (halfRange v).image Neg.neg :=
          mem_image.mpr ⟨c, hc.1, hca.trans hab⟩
        exact disjoint_left.mp hdisjH hb.1 hmem
  · ext x
    simp only [mem_union, mem_image, mem_sdiff, mem_singleton, mem_univ, iff_true]
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    · left
      have hx_univ : x ∈ (halfRange v ∪ (halfRange v).image Neg.neg) ∪ {0} := by
        rw [hunionH]; exact mem_univ x
      simp only [mem_union, mem_image, mem_singleton] at hx_univ
      cases hx_univ with
      | inl hx_left =>
        cases hx_left with
        | inl hxH =>
          by_cases hxX : x ∈ X'
          · exact Or.inl (Or.inl hxX)
          · exact Or.inr ⟨-x, Or.inr ⟨x, ⟨hxH, hxX⟩, rfl⟩, neg_neg x⟩
        | inr hx_img =>
          obtain ⟨y, hyH, hy_eq⟩ := hx_img
          rw [← hy_eq]
          by_cases hyX : y ∈ X'
          · exact Or.inr ⟨y, Or.inl hyX, rfl⟩
          · exact Or.inl (Or.inr ⟨y, ⟨hyH, hyX⟩, rfl⟩)
      | inr h0 => exact absurd h0 hx0

private def nodupAndMask (v : ℕ) (L : List ℕ) : Bool × ℕ :=
  L.foldl (fun st a ↦
    let r := a % v
    (st.1 && !st.2.testBit r, st.2 ||| (1 <<< r))) (true, 0)

private def checkGSDFList (v : ℕ) (k0 k1 k2 k3 lam : ℕ) (L0 L1 L2 L3 : List ℕ) : Bool :=
  let s0 := nodupAndMask v L0
  let s1 := nodupAndMask v L1
  let s2 := nodupAndMask v L2
  let s3 := nodupAndMask v L3
  s0.1 && s1.1 && s2.1 && s3.1 &&
  L0.length == k0 && L1.length == k1 && L2.length == k2 && L3.length == k3 &&
  k0 + k1 + k2 + k3 == lam + v &&
  (List.range (v - 1)).all fun i ↦
    let d := i + 1
    let c0 := L0.countP fun a ↦ s0.2.testBit ((a + v - d) % v)
    let c1 := L1.countP fun a ↦ s1.2.testBit ((a + v - d) % v)
    let c2 := L2.countP fun a ↦ s2.2.testBit ((a + v - d) % v)
    let c3 := L3.countP fun a ↦ s3.2.testBit ((a + v - d) % v)
    c0 + c1 + c2 + c3 == lam

private lemma natCast_sub_mod_val {v : ℕ} [NeZero v] (a b : ℕ) :
    ((a : ZMod v) - (b : ZMod v)).val = (a + v - b % v) % v := by
  have hb : b % v < v := Nat.mod_lt b (NeZero.pos v)
  have hcast : (((a + v - b % v : ℕ) : ZMod v)) = (a : ZMod v) - (b : ZMod v) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
  rw [← hcast, ZMod.val_natCast]

private lemma nodupAndMask_spec (v : ℕ) (L : List ℕ) :
    ((nodupAndMask v L).1 = true → (L.map fun a ↦ a % v).Nodup) ∧
      ∀ x : ℕ, (nodupAndMask v L).2.testBit x = decide (x ∈ L.map fun a ↦ a % v) := by
  have hgen : ∀ (L' seen : List ℕ) (ok : Bool) (m : ℕ),
      (ok = true → (seen.map fun a ↦ a % v).Nodup) →
      (∀ x : ℕ, m.testBit x = decide (x ∈ seen.map fun a ↦ a % v)) →
      let res := L'.foldl (fun st a ↦
        let r := a % v
        (st.1 && !st.2.testBit r, st.2 ||| (1 <<< r))) (ok, m)
      (res.1 = true → ((seen.reverse ++ L').map fun a ↦ a % v).Nodup) ∧
        ∀ x : ℕ, res.2.testBit x = decide (x ∈ (seen.reverse ++ L').map fun a ↦ a % v) := by
    intro L'
    induction L' with
    | nil =>
      intro seen ok m hok hm
      simp only [List.foldl_nil, List.append_nil, List.map_reverse, List.nodup_reverse]
      refine ⟨hok, fun x ↦ ?_⟩
      rw [hm x]
      simp [List.mem_reverse]
    | cons a as ih =>
      intro seen ok m hok hm
      simp only [List.foldl_cons]
      have hok' : (ok && !m.testBit (a % v)) = true →
          ((a :: seen).map fun b ↦ b % v).Nodup := by
        intro h1
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, hok h1.1⟩
        have ht := hm (a % v)
        rw [h1.2] at ht
        simp [hmem] at ht
      have hm' : ∀ x : ℕ, (m ||| (1 <<< (a % v))).testBit x =
          decide (x ∈ (a :: seen).map fun b ↦ b % v) := by
        intro x
        rw [Nat.testBit_lor, Nat.one_shiftLeft, Nat.testBit_two_pow, hm x]
        by_cases hx : x ∈ seen.map fun b ↦ b % v
        · simp [hx]
        · by_cases hax : x = a % v <;> simp [hx, hax, eq_comm]
      have hrec := ih (a :: seen) (ok && !m.testBit (a % v)) (m ||| (1 <<< (a % v))) hok' hm'
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hrec
  have h := hgen L [] true 0 (by simp) (by simp)
  simp only [List.reverse_nil, List.nil_append] at h
  exact h

private lemma countP_mask_eq_addDiffCount {v : ℕ} [NeZero v] (L : List ℕ) (m : ℕ)
    (hnodup : (L.map fun a ↦ a % v).Nodup)
    (hm : ∀ x : ℕ, m.testBit x = decide (x ∈ L.map fun a ↦ a % v))
    (d : ZMod v) :
    (L.countP fun a ↦ m.testBit ((a + v - d.val) % v)) =
      Finset.addDiffCount (finsetOfList (v := v) L) (finsetOfList (v := v) L) d := by
  have hnodupZ : (L.map (Nat.cast : ℕ → ZMod v)).Nodup := by
    have hcomp : L.map (fun a ↦ a % v) =
        (L.map (Nat.cast : ℕ → ZMod v)).map ZMod.val := by
      simp [ZMod.val_natCast]
    rw [hcomp] at hnodup
    exact List.Nodup.of_map ZMod.val hnodup
  have hbit : ∀ a : ℕ, m.testBit ((a + v - d.val) % v) =
      decide ((a : ZMod v) - d ∈ finsetOfList (v := v) L) := by
    intro a
    rw [hm ((a + v - d.val) % v), decide_eq_decide]
    have hd_lt : d.val < v := @ZMod.val_lt v _ d
    have hval : ((a + v - d.val) % v) = ((a : ZMod v) - d).val := by
      have h1 := natCast_sub_mod_val (v := v) a d.val
      rw [Nat.mod_eq_of_lt hd_lt, ZMod.natCast_zmod_val] at h1
      exact h1.symm
    simp only [List.mem_map, finsetOfList, mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨b, hb, hbeq⟩
      refine ⟨b, hb, ?_⟩
      exact ZMod.val_injective v (by rw [ZMod.val_natCast, hbeq, hval])
    · rintro ⟨b, hb, hbeq⟩
      refine ⟨b, hb, ?_⟩
      rw [hval, ← hbeq, ZMod.val_natCast]
  have hfilt_gen : ∀ (L₀ : List ℕ) (p : ZMod v → Bool),
      List.map (Nat.cast : ℕ → ZMod v) (List.filter (fun a ↦ p (a : ZMod v)) L₀) =
        List.filter p (List.map (Nat.cast : ℕ → ZMod v) L₀) := by
    intro L₀ p
    induction L₀ with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.filter_cons, List.map_cons]
      split_ifs
      · simp only [List.map_cons, ih]
      · exact ih
  have hfilt_map := hfilt_gen L (fun x : ZMod v ↦ decide (x - d ∈ finsetOfList (v := v) L))
  have hmap :
      (List.filter (fun x : ZMod v ↦ decide (x - d ∈ finsetOfList (v := v) L))
          (List.map (Nat.cast : ℕ → ZMod v) L)).toFinset =
        (finsetOfList (v := v) L).filter fun x : ZMod v ↦ x - d ∈ finsetOfList (v := v) L := by
    ext x
    simp [finsetOfList]
  have hcount : (L.countP fun a ↦ m.testBit ((a + v - d.val) % v)) =
      #((finsetOfList (v := v) L).filter fun x : ZMod v ↦ x - d ∈ finsetOfList (v := v) L) := by
    simp only [hbit]
    rw [List.countP_eq_length_filter, ← List.length_map (f := (Nat.cast : ℕ → ZMod v)),
      hfilt_map, ← List.toFinset_card_of_nodup (hnodupZ.filter _), hmap]
  rw [hcount, Finset.addDiffCount_eq_card_filter_sub, Finset.card_filter, Finset.card_filter,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsub_eq : ∀ y : ZMod v, (x - y = d) ↔ (y = x - d) := fun y ↦
    ⟨fun h ↦ by rw [← h, sub_sub_cancel], fun h ↦ by rw [h, sub_sub_cancel]⟩
  simp only [hsub_eq, Finset.sum_ite_eq']

private lemma card_finsetOfList {v : ℕ} (L : List ℕ)
    (hnodup : (L.map fun a ↦ a % v).Nodup) :
    #(finsetOfList (v := v) L) = L.length := by
  have hnodupZ : (L.map (Nat.cast : ℕ → ZMod v)).Nodup := by
    have hcomp : L.map (fun a ↦ a % v) =
        (L.map (Nat.cast : ℕ → ZMod v)).map ZMod.val := by
      simp [ZMod.val_natCast]
    rw [hcomp] at hnodup
    exact List.Nodup.of_map ZMod.val hnodup
  have htoFinset : (L.map (Nat.cast : ℕ → ZMod v)).toFinset = finsetOfList (v := v) L := by
    ext x; simp [finsetOfList]
  rw [← htoFinset, List.toFinset_card_of_nodup hnodupZ, List.length_map]

private theorem isGoethalsSeidelDiffFamily_of_checkGSDFList {v : ℕ} [NeZero v]
    {k0 k1 k2 k3 lam : ℕ} {L0 L1 L2 L3 : List ℕ}
    (h : checkGSDFList v k0 k1 k2 k3 lam L0 L1 L2 L3 = true) :
    IsGoethalsSeidelDiffFamily v ![k0, k1, k2, k3] lam
      ![finsetOfList (v := v) L0, finsetOfList (v := v) L1,
        finsetOfList (v := v) L2, finsetOfList (v := v) L3] := by
  unfold checkGSDFList at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩, hl0⟩, hl1⟩, hl2⟩, hl3⟩, hsum⟩, harr⟩
  have hn0' := (nodupAndMask_spec v L0).1 hn0
  have hn1' := (nodupAndMask_spec v L1).1 hn1
  have hn2' := (nodupAndMask_spec v L2).1 hn2
  have hn3' := (nodupAndMask_spec v L3).1 hn3
  rw [isGoethalsSeidelDiffFamily_iff, isDifferenceFamily_iff, ZMod.card v]
  refine ⟨⟨rfl, fun i ↦ ?_, fun d hd ↦ ?_⟩, ?_⟩
  · fin_cases i <;> simp [card_finsetOfList, hn0', hn1', hn2', hn3', hl0, hl1, hl2, hl3]
  · have hd_pos : 1 ≤ d.val := Nat.succ_le_of_lt
      (Nat.pos_of_ne_zero fun h0 ↦ hd ((ZMod.val_eq_zero d).mp h0))
    have hd_lt : d.val < v := ZMod.val_lt d
    have h1 := harr (d.val - 1) (by omega)
    have hd1 : d.val - 1 + 1 = d.val := Nat.sub_add_cancel hd_pos
    rw [hd1] at h1
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [← countP_mask_eq_addDiffCount L0 _ hn0' (nodupAndMask_spec v L0).2 d,
      ← countP_mask_eq_addDiffCount L1 _ hn1' (nodupAndMask_spec v L1).2 d,
      ← countP_mask_eq_addDiffCount L2 _ hn2' (nodupAndMask_spec v L2).2 d,
      ← countP_mask_eq_addDiffCount L3 _ hn3' (nodupAndMask_spec v L3).2 d]
    exact h1
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    exact hsum

section Example1

/-- Half-range compression `X'₁` from Example 1 (Section 4) for the first PDF of order `v = 55`. -/
def example1_X1' : Finset (ZMod 55) :=
  finsetOfList [5, 6, 7, 9, 10, 13, 15, 16, 19, 21, 23, 25, 27]

/-- Negation `-X'₁` from Example 1 (Section 4). -/
def example1_neg_X1' : Finset (ZMod 55) :=
  finsetOfList [28, 30, 32, 34, 36, 39, 40, 42, 45, 46, 48, 49, 50]

/-- **Example 1** (Section 4): for `v = 55` and `k₁ = 27`, `-X'₁` equals
`{28, 30, 32, 34, 36, 39, 40, 42, 45, 46, 48, 49, 50}`, and `reconstructSymm 27 X'₁` equals
`insert 0 (X'₁ ∪ X'₁.image Neg.neg)`, has cardinality `27`, and is symmetric. -/
theorem example1_neg_and_reconstructSymm :
    example1_X1'.image Neg.neg = example1_neg_X1' ∧
      reconstructSymm (v := 55) 27 example1_X1' =
        insert 0 (example1_X1' ∪ example1_X1'.image Neg.neg) ∧
      #(reconstructSymm (v := 55) 27 example1_X1') = 27 ∧
      (reconstructSymm (v := 55) 27 example1_X1').IsNegClosed := by
  refine ⟨?_, ?_, by decide, reconstructSymm_isNegClosed 27 example1_X1'⟩
  · ext x; revert x; decide
  · ext x; revert x; decide

end Example1

section Order55

private lemma gsdf_of_lists {v : ℕ} [NeZero v] {k0 k1 k2 k3 lam : ℕ}
    {L0 L1 L2 L3 : List ℕ} {X : Fin 4 → Finset (ZMod v)}
    (hX : X = ![finsetOfList L0, finsetOfList L1, finsetOfList L2, finsetOfList L3])
    (h : checkGSDFList v k0 k1 k2 k3 lam L0 L1 L2 L3 = true) :
    IsGoethalsSeidelDiffFamily v ![k0, k1, k2, k3] lam X :=
  hX ▸ isGoethalsSeidelDiffFamily_of_checkGSDFList h

/-- PDF 1 for `v = 55`: `(55; 27, 25, 25, 21; 43) (s**)`. -/
def pdf55_1 : Fin 4 → Finset (ZMod 55) :=
  let X1 := reconstructSymm (v := 55) 27
    (finsetOfList [5, 6, 7, 9, 10, 13, 15, 16, 19, 21, 23, 25, 27])
  let X2 := finsetOfList [0, 1, 2, 3, 4, 6, 9, 10, 14, 17, 19, 24, 26, 29, 30, 34, 37, 38, 39,
    40, 41, 47, 48, 52, 53]
  let X4 := finsetOfList [0, 3, 4, 5, 10, 11, 12, 14, 16, 17, 18, 19, 21, 22, 24, 30, 36, 43,
    44, 46, 47]
  ![X1, X2, X2, X4]

theorem pdf55_1_isCanonical :
    IsCanonicalPropusDiffFamily 55 ![27, 25, 25, 21] 43 pdf55_1 ∧
      HasSymmetrySymbol .symm .any .any pdf55_1 := by
  have hs0 : (pdf55_1 0).IsNegClosed := reconstructSymm_isNegClosed 27 _
  have hgs : IsGoethalsSeidelDiffFamily 55 ![27, 25, 25, 21] 43 pdf55_1 :=
    gsdf_of_lists
      (L0 := symmList 55 27 [5, 6, 7, 9, 10, 13, 15, 16, 19, 21, 23, 25, 27])
      (L1 := [0, 1, 2, 3, 4, 6, 9, 10, 14, 17, 19, 24, 26, 29, 30, 34, 37, 38, 39,
        40, 41, 47, 48, 52, 53])
      (L2 := [0, 1, 2, 3, 4, 6, 9, 10, 14, 17, 19, 24, 26, 29, 30, 34, 37, 38, 39,
        40, 41, 47, 48, 52, 53])
      (L3 := [0, 3, 4, 5, 10, 11, 12, 14, 16, 17, 18, 19, 21, 22, 24, 30, 36, 43,
        44, 46, 47])
      (by ext i; fin_cases i <;> simp [pdf55_1, finsetOfList_symmList]) (by decide)
  exact ⟨⟨hgs, rfl, hs0⟩, ⟨hs0, trivial, trivial⟩⟩

/-- PDF 2 for `v = 55`: `(55; 27, 25, 25, 21; 43) (**s)`. -/
def pdf55_2 : Fin 4 → Finset (ZMod 55) :=
  let X1 := finsetOfList [0, 4, 5, 6, 7, 9, 10, 12, 15, 20, 21, 24, 25, 26, 28, 32, 33, 34, 38,
    39, 41, 44, 45, 51, 52, 53, 54]
  let X2 := finsetOfList [0, 3, 5, 7, 8, 9, 10, 19, 23, 25, 28, 31, 32, 33, 34, 36, 37, 40, 41,
    43, 44, 45, 47, 48, 53]
  let X4 := reconstructSymm (v := 55) 21 (finsetOfList [2, 4, 6, 9, 12, 13, 18, 19, 20, 23])
  ![X1, X2, X2, X4]

theorem pdf55_2_isDualPDF :
    IsGoethalsSeidelDiffFamily 55 ![27, 25, 25, 21] 43 pdf55_2 ∧
      pdf55_2 1 = pdf55_2 2 ∧ (pdf55_2 3).IsNegClosed ∧
      HasSymmetrySymbol .any .any .symm pdf55_2 := by
  have hs3 : (pdf55_2 3).IsNegClosed := reconstructSymm_isNegClosed 21 _
  have hgs : IsGoethalsSeidelDiffFamily 55 ![27, 25, 25, 21] 43 pdf55_2 :=
    gsdf_of_lists
      (L0 := [0, 4, 5, 6, 7, 9, 10, 12, 15, 20, 21, 24, 25, 26, 28, 32, 33, 34, 38,
        39, 41, 44, 45, 51, 52, 53, 54])
      (L1 := [0, 3, 5, 7, 8, 9, 10, 19, 23, 25, 28, 31, 32, 33, 34, 36, 37, 40, 41,
        43, 44, 45, 47, 48, 53])
      (L2 := [0, 3, 5, 7, 8, 9, 10, 19, 23, 25, 28, 31, 32, 33, 34, 36, 37, 40, 41,
        43, 44, 45, 47, 48, 53])
      (L3 := symmList 55 21 [2, 4, 6, 9, 12, 13, 18, 19, 20, 23])
      (by ext i; fin_cases i <;> simp [pdf55_2, finsetOfList_symmList]) (by decide)
  exact ⟨hgs, rfl, hs3, ⟨trivial, trivial, hs3⟩⟩

/-- PDF 3 for `v = 55`: `(55; 27, 24, 24, 22; 42) (s**)`. -/
def pdf55_3 : Fin 4 → Finset (ZMod 55) :=
  let X1 := reconstructSymm (v := 55) 27
    (finsetOfList [1, 4, 6, 7, 9, 11, 14, 15, 18, 20, 23, 24, 27])
  let X2 := finsetOfList [0, 4, 6, 7, 12, 14, 15, 16, 18, 23, 25, 26, 30, 31, 33, 34, 35, 36, 37,
    40, 41, 46, 47, 53]
  let X4 := finsetOfList [0, 1, 4, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 31, 33, 36, 42,
    43, 44, 46]
  ![X1, X2, X2, X4]

theorem pdf55_3_isCanonical :
    IsCanonicalPropusDiffFamily 55 ![27, 24, 24, 22] 42 pdf55_3 ∧
      HasSymmetrySymbol .symm .any .any pdf55_3 := by
  have hs0 : (pdf55_3 0).IsNegClosed := reconstructSymm_isNegClosed 27 _
  have hgs : IsGoethalsSeidelDiffFamily 55 ![27, 24, 24, 22] 42 pdf55_3 :=
    gsdf_of_lists
      (L0 := symmList 55 27 [1, 4, 6, 7, 9, 11, 14, 15, 18, 20, 23, 24, 27])
      (L1 := [0, 4, 6, 7, 12, 14, 15, 16, 18, 23, 25, 26, 30, 31, 33, 34, 35, 36, 37,
        40, 41, 46, 47, 53])
      (L2 := [0, 4, 6, 7, 12, 14, 15, 16, 18, 23, 25, 26, 30, 31, 33, 34, 35, 36, 37,
        40, 41, 46, 47, 53])
      (L3 := [0, 1, 4, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 31, 33, 36, 42,
        43, 44, 46])
      (by ext i; fin_cases i <;> simp [pdf55_3, finsetOfList_symmList]) (by decide)
  exact ⟨⟨hgs, rfl, hs0⟩, ⟨hs0, trivial, trivial⟩⟩

/-- PDF 4 for `v = 55`: `(55; 27, 24, 24, 22; 42) (**s)`. -/
def pdf55_4 : Fin 4 → Finset (ZMod 55) :=
  let X1 := finsetOfList [0, 1, 5, 8, 10, 12, 15, 16, 17, 24, 25, 26, 29, 30, 34, 37, 39, 40, 41,
    42, 44, 47, 48, 50, 52, 53, 54]
  let X2 := finsetOfList [0, 10, 13, 14, 15, 16, 17, 20, 21, 22, 24, 26, 30, 31, 33, 34, 35, 41,
    43, 44, 47, 49, 50, 53]
  let X4 := reconstructSymm (v := 55) 22 (finsetOfList [1, 6, 11, 12, 13, 16, 19, 20, 22, 24, 27])
  ![X1, X2, X2, X4]

theorem pdf55_4_isDualPDF :
    IsGoethalsSeidelDiffFamily 55 ![27, 24, 24, 22] 42 pdf55_4 ∧
      pdf55_4 1 = pdf55_4 2 ∧ (pdf55_4 3).IsNegClosed ∧
      HasSymmetrySymbol .any .any .symm pdf55_4 := by
  have hs3 : (pdf55_4 3).IsNegClosed := reconstructSymm_isNegClosed 22 _
  have hgs : IsGoethalsSeidelDiffFamily 55 ![27, 24, 24, 22] 42 pdf55_4 :=
    gsdf_of_lists
      (L0 := [0, 1, 5, 8, 10, 12, 15, 16, 17, 24, 25, 26, 29, 30, 34, 37, 39, 40, 41,
        42, 44, 47, 48, 50, 52, 53, 54])
      (L1 := [0, 10, 13, 14, 15, 16, 17, 20, 21, 22, 24, 26, 30, 31, 33, 34, 35, 41,
        43, 44, 47, 49, 50, 53])
      (L2 := [0, 10, 13, 14, 15, 16, 17, 20, 21, 22, 24, 26, 30, 31, 33, 34, 35, 41,
        43, 44, 47, 49, 50, 53])
      (L3 := symmList 55 22 [1, 6, 11, 12, 13, 16, 19, 20, 22, 24, 27])
      (by ext i; fin_cases i <;> simp [pdf55_4, finsetOfList_symmList]) (by decide)
  exact ⟨hgs, rfl, hs3, ⟨trivial, trivial, hs3⟩⟩

/-- PDF 5 for `v = 55`: `(55; 26, 23, 23, 24; 41) (s**)`. -/
def pdf55_5 : Fin 4 → Finset (ZMod 55) :=
  let X1 := reconstructSymm (v := 55) 26
    (finsetOfList [1, 2, 5, 8, 10, 11, 13, 14, 15, 19, 21, 23, 27])
  let X2 := finsetOfList [0, 2, 3, 4, 5, 6, 7, 10, 11, 14, 18, 24, 25, 30, 35, 37, 39, 40, 41,
    42, 50, 51, 52]
  let X4 := finsetOfList [0, 2, 5, 6, 8, 14, 16, 19, 20, 21, 22, 24, 25, 28, 31, 32, 33, 37, 38,
    40, 45, 47, 49, 52]
  ![X1, X2, X2, X4]

theorem pdf55_5_isCanonical :
    IsCanonicalPropusDiffFamily 55 ![26, 23, 23, 24] 41 pdf55_5 ∧
      HasSymmetrySymbol .symm .any .any pdf55_5 := by
  have hs0 : (pdf55_5 0).IsNegClosed := reconstructSymm_isNegClosed 26 _
  have hgs : IsGoethalsSeidelDiffFamily 55 ![26, 23, 23, 24] 41 pdf55_5 :=
    gsdf_of_lists
      (L0 := symmList 55 26 [1, 2, 5, 8, 10, 11, 13, 14, 15, 19, 21, 23, 27])
      (L1 := [0, 2, 3, 4, 5, 6, 7, 10, 11, 14, 18, 24, 25, 30, 35, 37, 39, 40, 41,
        42, 50, 51, 52])
      (L2 := [0, 2, 3, 4, 5, 6, 7, 10, 11, 14, 18, 24, 25, 30, 35, 37, 39, 40, 41,
        42, 50, 51, 52])
      (L3 := [0, 2, 5, 6, 8, 14, 16, 19, 20, 21, 22, 24, 25, 28, 31, 32, 33, 37, 38,
        40, 45, 47, 49, 52])
      (by ext i; fin_cases i <;> simp [pdf55_5, finsetOfList_symmList]) (by decide)
  exact ⟨⟨hgs, rfl, hs0⟩, ⟨hs0, trivial, trivial⟩⟩

/-- PDF 6 for `v = 55`: `(55; 26, 23, 23, 24; 41) (**s)`. -/
def pdf55_6 : Fin 4 → Finset (ZMod 55) :=
  let X1 := finsetOfList [0, 2, 7, 11, 14, 15, 17, 18, 23, 24, 25, 28, 29, 30, 31, 36, 37, 38, 39,
    42, 44, 45, 46, 48, 50, 53]
  let X2 := finsetOfList [0, 3, 8, 12, 13, 14, 18, 19, 23, 26, 33, 34, 36, 38, 42, 45, 46, 47, 48,
    49, 50, 51, 52]
  let X4 := reconstructSymm (v := 55) 24
    (finsetOfList [1, 2, 7, 10, 11, 13, 17, 19, 21, 24, 26, 27])
  ![X1, X2, X2, X4]

theorem pdf55_6_isDualPDF :
    IsGoethalsSeidelDiffFamily 55 ![26, 23, 23, 24] 41 pdf55_6 ∧
      pdf55_6 1 = pdf55_6 2 ∧ (pdf55_6 3).IsNegClosed ∧
      HasSymmetrySymbol .any .any .symm pdf55_6 := by
  have hs3 : (pdf55_6 3).IsNegClosed := reconstructSymm_isNegClosed 24 _
  have hgs : IsGoethalsSeidelDiffFamily 55 ![26, 23, 23, 24] 41 pdf55_6 :=
    gsdf_of_lists
      (L0 := [0, 2, 7, 11, 14, 15, 17, 18, 23, 24, 25, 28, 29, 30, 31, 36, 37, 38, 39,
        42, 44, 45, 46, 48, 50, 53])
      (L1 := [0, 3, 8, 12, 13, 14, 18, 19, 23, 26, 33, 34, 36, 38, 42, 45, 46, 47, 48,
        49, 50, 51, 52])
      (L2 := [0, 3, 8, 12, 13, 14, 18, 19, 23, 26, 33, 34, 36, 38, 42, 45, 46, 47, 48,
        49, 50, 51, 52])
      (L3 := symmList 55 24 [1, 2, 7, 10, 11, 13, 17, 19, 21, 24, 26, 27])
      (by ext i; fin_cases i <;> simp [pdf55_6, finsetOfList_symmList]) (by decide)
  exact ⟨hgs, rfl, hs3, ⟨trivial, trivial, hs3⟩⟩

/-- PDF 7 for `v = 55`: `(55; 24, 27, 27, 21; 44) (s**)`. -/
def pdf55_7 : Fin 4 → Finset (ZMod 55) :=
  let X1 := reconstructSymm (v := 55) 24
    (finsetOfList [6, 8, 10, 13, 15, 16, 18, 19, 20, 22, 25, 26])
  let X2 := finsetOfList [0, 2, 4, 5, 8, 13, 14, 16, 17, 19, 25, 26, 27, 32, 33, 34, 37, 38, 39,
    40, 41, 42, 44, 49, 50, 53, 54]
  let X4 := finsetOfList [0, 4, 5, 8, 11, 12, 13, 16, 18, 20, 22, 24, 31, 33, 34, 36, 37, 41, 42,
    44, 51]
  ![X1, X2, X2, X4]

theorem pdf55_7_isCanonical :
    IsCanonicalPropusDiffFamily 55 ![24, 27, 27, 21] 44 pdf55_7 ∧
      HasSymmetrySymbol .symm .any .any pdf55_7 := by
  have hs0 : (pdf55_7 0).IsNegClosed := reconstructSymm_isNegClosed 24 _
  have hgs : IsGoethalsSeidelDiffFamily 55 ![24, 27, 27, 21] 44 pdf55_7 :=
    gsdf_of_lists
      (L0 := symmList 55 24 [6, 8, 10, 13, 15, 16, 18, 19, 20, 22, 25, 26])
      (L1 := [0, 2, 4, 5, 8, 13, 14, 16, 17, 19, 25, 26, 27, 32, 33, 34, 37, 38, 39,
        40, 41, 42, 44, 49, 50, 53, 54])
      (L2 := [0, 2, 4, 5, 8, 13, 14, 16, 17, 19, 25, 26, 27, 32, 33, 34, 37, 38, 39,
        40, 41, 42, 44, 49, 50, 53, 54])
      (L3 := [0, 4, 5, 8, 11, 12, 13, 16, 18, 20, 22, 24, 31, 33, 34, 36, 37, 41, 42,
        44, 51])
      (by ext i; fin_cases i <;> simp [pdf55_7, finsetOfList_symmList]) (by decide)
  exact ⟨⟨hgs, rfl, hs0⟩, ⟨hs0, trivial, trivial⟩⟩

/-- PDF 8 for `v = 55`: `(55; 24, 27, 27, 21; 44) (**s)`. -/
def pdf55_8 : Fin 4 → Finset (ZMod 55) :=
  let X1 := finsetOfList [0, 3, 11, 12, 13, 14, 16, 17, 23, 24, 26, 27, 29, 30, 35, 38, 39, 40,
    41, 42, 47, 48, 49, 50]
  let X2 := finsetOfList [0, 1, 3, 4, 5, 6, 8, 9, 14, 16, 18, 21, 22, 27, 28, 32, 35, 36, 37, 39,
    43, 47, 49, 51, 52, 53, 54]
  let X4 := reconstructSymm (v := 55) 21 (finsetOfList [3, 5, 9, 10, 14, 16, 17, 20, 23, 25])
  ![X1, X2, X2, X4]

theorem pdf55_8_isDualPDF :
    IsGoethalsSeidelDiffFamily 55 ![24, 27, 27, 21] 44 pdf55_8 ∧
      pdf55_8 1 = pdf55_8 2 ∧ (pdf55_8 3).IsNegClosed ∧
      HasSymmetrySymbol .any .any .symm pdf55_8 := by
  have hs3 : (pdf55_8 3).IsNegClosed := reconstructSymm_isNegClosed 21 _
  have hgs : IsGoethalsSeidelDiffFamily 55 ![24, 27, 27, 21] 44 pdf55_8 :=
    gsdf_of_lists
      (L0 := [0, 3, 11, 12, 13, 14, 16, 17, 23, 24, 26, 27, 29, 30, 35, 38, 39, 40,
        41, 42, 47, 48, 49, 50])
      (L1 := [0, 1, 3, 4, 5, 6, 8, 9, 14, 16, 18, 21, 22, 27, 28, 32, 35, 36, 37, 39,
        43, 47, 49, 51, 52, 53, 54])
      (L2 := [0, 1, 3, 4, 5, 6, 8, 9, 14, 16, 18, 21, 22, 27, 28, 32, 35, 36, 37, 39,
        43, 47, 49, 51, 52, 53, 54])
      (L3 := symmList 55 21 [3, 5, 9, 10, 14, 16, 17, 20, 23, 25])
      (by ext i; fin_cases i <;> simp [pdf55_8, finsetOfList_symmList]) (by decide)
  exact ⟨hgs, rfl, hs3, ⟨trivial, trivial, hs3⟩⟩

/-- PDF 9 for `v = 55`: `(55; 24, 25, 25, 22; 41) (s**)`. -/
def pdf55_9 : Fin 4 → Finset (ZMod 55) :=
  let X1 := reconstructSymm (v := 55) 24
    (finsetOfList [1, 3, 5, 6, 7, 11, 14, 15, 16, 18, 21, 25])
  let X2 := finsetOfList [0, 9, 11, 12, 14, 17, 20, 22, 23, 24, 25, 26, 27, 30, 31, 33, 37, 38,
    42, 46, 47, 48, 49, 52, 54]
  let X4 := finsetOfList [0, 4, 5, 7, 8, 11, 12, 16, 18, 19, 21, 24, 25, 26, 28, 34, 35, 39, 41,
    43, 53, 54]
  ![X1, X2, X2, X4]

theorem pdf55_9_isCanonical :
    IsCanonicalPropusDiffFamily 55 ![24, 25, 25, 22] 41 pdf55_9 ∧
      HasSymmetrySymbol .symm .any .any pdf55_9 := by
  have hs0 : (pdf55_9 0).IsNegClosed := reconstructSymm_isNegClosed 24 _
  have hgs : IsGoethalsSeidelDiffFamily 55 ![24, 25, 25, 22] 41 pdf55_9 :=
    gsdf_of_lists
      (L0 := symmList 55 24 [1, 3, 5, 6, 7, 11, 14, 15, 16, 18, 21, 25])
      (L1 := [0, 9, 11, 12, 14, 17, 20, 22, 23, 24, 25, 26, 27, 30, 31, 33, 37, 38,
        42, 46, 47, 48, 49, 52, 54])
      (L2 := [0, 9, 11, 12, 14, 17, 20, 22, 23, 24, 25, 26, 27, 30, 31, 33, 37, 38,
        42, 46, 47, 48, 49, 52, 54])
      (L3 := [0, 4, 5, 7, 8, 11, 12, 16, 18, 19, 21, 24, 25, 26, 28, 34, 35, 39, 41,
        43, 53, 54])
      (by ext i; fin_cases i <;> simp [pdf55_9, finsetOfList_symmList]) (by decide)
  exact ⟨⟨hgs, rfl, hs0⟩, ⟨hs0, trivial, trivial⟩⟩

/-- PDF 10 for `v = 55`: `(55; 24, 25, 25, 22; 41) (**s)`. -/
def pdf55_10 : Fin 4 → Finset (ZMod 55) :=
  let X1 := finsetOfList [0, 2, 3, 5, 13, 14, 16, 17, 21, 22, 23, 26, 29, 32, 37, 38, 42, 43, 44,
    45, 46, 48, 49, 51]
  let X2 := finsetOfList [0, 1, 2, 3, 4, 10, 11, 15, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 32,
    34, 35, 39, 40, 44, 46]
  let X4 := reconstructSymm (v := 55) 22 (finsetOfList [2, 3, 5, 7, 10, 11, 15, 21, 23, 25, 26])
  ![X1, X2, X2, X4]

theorem pdf55_10_isDualPDF :
    IsGoethalsSeidelDiffFamily 55 ![24, 25, 25, 22] 41 pdf55_10 ∧
      pdf55_10 1 = pdf55_10 2 ∧ (pdf55_10 3).IsNegClosed ∧
      HasSymmetrySymbol .any .any .symm pdf55_10 := by
  have hs3 : (pdf55_10 3).IsNegClosed := reconstructSymm_isNegClosed 22 _
  have hgs : IsGoethalsSeidelDiffFamily 55 ![24, 25, 25, 22] 41 pdf55_10 :=
    gsdf_of_lists
      (L0 := [0, 2, 3, 5, 13, 14, 16, 17, 21, 22, 23, 26, 29, 32, 37, 38, 42, 43, 44,
        45, 46, 48, 49, 51])
      (L1 := [0, 1, 2, 3, 4, 10, 11, 15, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 32,
        34, 35, 39, 40, 44, 46])
      (L2 := [0, 1, 2, 3, 4, 10, 11, 15, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 32,
        34, 35, 39, 40, 44, 46])
      (L3 := symmList 55 22 [2, 3, 5, 7, 10, 11, 15, 21, 23, 25, 26])
      (by ext i; fin_cases i <;> simp [pdf55_10, finsetOfList_symmList]) (by decide)
  exact ⟨hgs, rfl, hs3, ⟨trivial, trivial, hs3⟩⟩

/-- PDF 11 for `v = 55` (Turyn series): `(55; 23, 26, 26, 22; 42) (sss)`, satisfying both `(s**)`
and `(**s)`. -/
def pdf55_11 : Fin 4 → Finset (ZMod 55) :=
  let X1 := reconstructSymm (v := 55) 23 (finsetOfList [6, 7, 10, 11, 15, 17, 18, 19, 21, 24, 26])
  let X2 := reconstructSymm (v := 55) 26
    (finsetOfList [1, 2, 4, 8, 14, 16, 17, 18, 19, 23, 24, 25, 27])
  let X4 := reconstructSymm (v := 55) 22 (finsetOfList [6, 7, 10, 11, 15, 17, 18, 19, 21, 24, 26])
  ![X1, X2, X2, X4]

theorem pdf55_11_isCanonical_and_dual :
    IsCanonicalPropusDiffFamily 55 ![23, 26, 26, 22] 42 pdf55_11 ∧
      (pdf55_11 3).IsNegClosed ∧ HasSymmetrySymbol .symm .symm .symm pdf55_11 := by
  have hs0 : (pdf55_11 0).IsNegClosed := reconstructSymm_isNegClosed 23 _
  have hs1 : (pdf55_11 1).IsNegClosed := reconstructSymm_isNegClosed 26 _
  have hs3 : (pdf55_11 3).IsNegClosed := reconstructSymm_isNegClosed 22 _
  have hgs : IsGoethalsSeidelDiffFamily 55 ![23, 26, 26, 22] 42 pdf55_11 :=
    gsdf_of_lists
      (L0 := symmList 55 23 [6, 7, 10, 11, 15, 17, 18, 19, 21, 24, 26])
      (L1 := symmList 55 26 [1, 2, 4, 8, 14, 16, 17, 18, 19, 23, 24, 25, 27])
      (L2 := symmList 55 26 [1, 2, 4, 8, 14, 16, 17, 18, 19, 23, 24, 25, 27])
      (L3 := symmList 55 22 [6, 7, 10, 11, 15, 17, 18, 19, 21, 24, 26])
      (by ext i; fin_cases i <;> simp [pdf55_11, finsetOfList_symmList]) (by decide)
  exact ⟨⟨hgs, rfl, hs0⟩, hs3, ⟨hs0, hs1, hs3⟩⟩

end Order55

section Order57

/-- Multiplier subgroup `H₅₇ = {1, 7, 49}` of `(ZMod 57)ˣ` (Section 4). -/
def H₅₇ : Finset (ZMod 57) :=
  finsetOfList (v := 57) [1, 7, 49]

private lemma mem_H57_iff (h : ZMod 57) : h ∈ H₅₇ ↔ h = 1 ∨ h = 7 ∨ h = 49 := by
  simp [H₅₇, finsetOfList]

/-- `H₅₇` is a multiplier subgroup of `(ZMod 57)ˣ`. -/
theorem isUnitSubgroupSet_H57 : IsUnitSubgroupSet H₅₇ := by
  refine ⟨(mem_H57_iff 1).mpr (Or.inl rfl), fun h hh ↦ ?_, fun a ha b hb ↦ ?_⟩
  · rcases (mem_H57_iff h).mp hh with rfl | rfl | rfl
    · exact isUnit_one
    · exact ⟨{ val := 7, inv := 49, val_inv := rfl, inv_val := rfl }, rfl⟩
    · exact ⟨{ val := 49, inv := 7, val_inv := rfl, inv_val := rfl }, rfl⟩
  · rcases (mem_H57_iff a).mp ha with rfl | rfl | rfl <;>
      rcases (mem_H57_iff b).mp hb with rfl | rfl | rfl <;>
      rw [mem_H57_iff]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private lemma h57_inv_of_mul7 {S : Finset (ZMod 57)}
    (h7 : ∀ x : ZMod 57, x ∈ S ↔ (7 : ZMod 57) * x ∈ S) :
    ∀ h ∈ H₅₇, ∀ x : ZMod 57, x ∈ S ↔ h * x ∈ S := by
  intro h hh x
  rcases (mem_H57_iff h).mp hh with rfl | rfl | rfl
  · simp
  · exact h7 x
  · have h49 : (49 : ZMod 57) = (7 : ZMod 57) * (7 : ZMod 57) := rfl
    rw [h49, mul_assoc]
    exact (h7 x).trans (h7 ((7 : ZMod 57) * x))

private lemma finsetOfList_mul7_57 (L : List ℕ)
    (hL : L.all fun a ↦ decide ((7 * a) % 57 ∈ L)) :
    ∀ x : ZMod 57, x ∈ finsetOfList (v := 57) L ↔
      (7 : ZMod 57) * x ∈ finsetOfList (v := 57) L := by
  rw [List.all_eq_true] at hL
  have hmul : ∀ x : ZMod 57, x ∈ finsetOfList (v := 57) L →
      (7 : ZMod 57) * x ∈ finsetOfList (v := 57) L := by
    intro x hx
    unfold finsetOfList at hx ⊢
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    rw [List.mem_toFinset] at ha
    have ha7 : (7 * a) % 57 ∈ L := of_decide_eq_true (hL a ha)
    refine mem_image.mpr ⟨(7 * a) % 57, List.mem_toFinset.mpr ha7, ?_⟩
    have hmod : (((7 * a) % 57 : ℕ) : ZMod 57) = ((7 * a : ℕ) : ZMod 57) :=
      ZMod.natCast_mod (7 * a) 57
    rw [hmod]
    push_cast
    rfl
  intro x
  refine ⟨hmul x, fun h7x ↦ ?_⟩
  have h1 := hmul ((7 : ZMod 57) * x) h7x
  have h2 := hmul ((7 : ZMod 57) * ((7 : ZMod 57) * x)) h1
  have h343 : (7 : ZMod 57) * ((7 : ZMod 57) * ((7 : ZMod 57) * x)) = x := by
    calc
      (7 : ZMod 57) * ((7 : ZMod 57) * ((7 : ZMod 57) * x))
        = ((7 : ZMod 57) ^ 3) * x := by ring
      _ = 1 * x := by congr 1
      _ = x := one_mul x
  rwa [h343] at h2

/-- PDF 1 for `v = 57`: `(57; 28, 28, 28, 21; 48) (s**)`. -/
def pdf57_1 : Fin 4 → Finset (ZMod 57) :=
  let X1 := reconstructSymm (v := 57) 28
    (finsetOfList [1, 2, 6, 8, 10, 11, 14, 16, 17, 18, 21, 22, 25, 27])
  let X2 := finsetOfList [0, 2, 3, 5, 6, 7, 11, 12, 13, 15, 18, 23, 24, 25, 26, 27, 28, 29, 30,
    32, 34, 39, 40, 42, 46, 49, 50, 55]
  let X4 := finsetOfList [0, 1, 2, 3, 5, 6, 8, 9, 12, 13, 14, 15, 19, 23, 30, 31, 32, 39, 45, 48,
    51]
  ![X1, X2, X2, X4]

theorem pdf57_1_isCanonical :
    IsCanonicalPropusDiffFamily 57 ![28, 28, 28, 21] 48 pdf57_1 ∧
      HasSymmetrySymbol .symm .any .any pdf57_1 := by
  have hs0 : (pdf57_1 0).IsNegClosed := reconstructSymm_isNegClosed 28 _
  have hgs : IsGoethalsSeidelDiffFamily 57 ![28, 28, 28, 21] 48 pdf57_1 :=
    gsdf_of_lists
      (L0 := symmList 57 28 [1, 2, 6, 8, 10, 11, 14, 16, 17, 18, 21, 22, 25, 27])
      (L1 := [0, 2, 3, 5, 6, 7, 11, 12, 13, 15, 18, 23, 24, 25, 26, 27, 28, 29, 30,
        32, 34, 39, 40, 42, 46, 49, 50, 55])
      (L2 := [0, 2, 3, 5, 6, 7, 11, 12, 13, 15, 18, 23, 24, 25, 26, 27, 28, 29, 30,
        32, 34, 39, 40, 42, 46, 49, 50, 55])
      (L3 := [0, 1, 2, 3, 5, 6, 8, 9, 12, 13, 14, 15, 19, 23, 30, 31, 32, 39, 45, 48, 51])
      (by ext i; fin_cases i <;> simp [pdf57_1, finsetOfList_symmList]) (by decide)
  exact ⟨⟨hgs, rfl, hs0⟩, ⟨hs0, trivial, trivial⟩⟩

/-- PDF 2 for `v = 57` (XXSW series): `(57; 28, 28, 28, 21; 48) (k*s)`, satisfying `(**s)`. -/
def pdf57_2 : Fin 4 → Finset (ZMod 57) :=
  let X1 := reconstructSkew 57 (finsetOfList [2, 4, 12, 13, 15, 21, 23, 24, 25, 27, 28])
  let X2 := finsetOfList [1, 3, 5, 8, 9, 12, 15, 20, 23, 24, 26, 27, 29, 31, 32, 33, 35, 36, 37,
    41, 42, 45, 49, 50, 51, 52, 53, 55]
  let X4 := reconstructSymm (v := 57) 21 (finsetOfList [1, 4, 6, 13, 14, 15, 19, 20, 21, 26])
  ![X1, X2, X2, X4]

theorem pdf57_2_isDualPDF :
    IsGoethalsSeidelDiffFamily 57 ![28, 28, 28, 21] 48 pdf57_2 ∧
      pdf57_2 1 = pdf57_2 2 ∧ (pdf57_2 3).IsNegClosed ∧
      HasSymmetrySymbol .skew .any .symm pdf57_2 := by
  have hk0 : IsSkewSubset (pdf57_2 0) :=
    reconstructSkew_isSkewSubset ⟨28, rfl⟩
      (finsetOfList_subset_halfRange [2, 4, 12, 13, 15, 21, 23, 24, 25, 27, 28] (by decide))
  have hs3 : (pdf57_2 3).IsNegClosed := reconstructSymm_isNegClosed 21 _
  have h0 := finsetOfList_skewList (v := 57) [2, 4, 12, 13, 15, 21, 23, 24, 25, 27, 28] (by decide)
  have hgs : IsGoethalsSeidelDiffFamily 57 ![28, 28, 28, 21] 48 pdf57_2 :=
    gsdf_of_lists
      (L0 := skewList 57 [2, 4, 12, 13, 15, 21, 23, 24, 25, 27, 28])
      (L1 := [1, 3, 5, 8, 9, 12, 15, 20, 23, 24, 26, 27, 29, 31, 32, 33, 35, 36, 37,
        41, 42, 45, 49, 50, 51, 52, 53, 55])
      (L2 := [1, 3, 5, 8, 9, 12, 15, 20, 23, 24, 26, 27, 29, 31, 32, 33, 35, 36, 37,
        41, 42, 45, 49, 50, 51, 52, 53, 55])
      (L3 := symmList 57 21 [1, 4, 6, 13, 14, 15, 19, 20, 21, 26])
      (by ext i; fin_cases i <;> simp [pdf57_2, finsetOfList_symmList, h0]) (by decide)
  exact ⟨hgs, rfl, hs3, ⟨hk0, trivial, hs3⟩⟩

/-- PDF 3 for `v = 57`: `(57; 27, 26, 26, 22; 44) (s**)`, with all blocks `H₅₇`-invariant. -/
def pdf57_3 : Fin 4 → Finset (ZMod 57) :=
  let X1 := reconstructSymm (v := 57) 27
    (finsetOfList [3, 6, 9, 10, 11, 13, 15, 19, 20, 21, 23, 24, 26])
  let X2 := finsetOfList [4, 6, 8, 9, 15, 16, 19, 23, 25, 28, 30, 31, 37, 38, 39, 42, 43, 44, 45,
    46, 47, 48, 50, 51, 55, 56]
  let X4 := finsetOfList [2, 4, 6, 9, 10, 11, 13, 14, 20, 22, 25, 26, 28, 30, 34, 38, 39, 40, 41,
    42, 45, 52]
  ![X1, X2, X2, X4]

theorem pdf57_3_isCanonical_and_H57_invariant :
    IsCanonicalPropusDiffFamily 57 ![27, 26, 26, 22] 44 pdf57_3 ∧
      HasSymmetrySymbol .symm .any .any pdf57_3 ∧
      ∀ i : Fin 4, ∀ h ∈ H₅₇, ∀ x : ZMod 57, x ∈ pdf57_3 i ↔ h * x ∈ pdf57_3 i := by
  have hs0 : (pdf57_3 0).IsNegClosed := reconstructSymm_isNegClosed 27 _
  have hgs : IsGoethalsSeidelDiffFamily 57 ![27, 26, 26, 22] 44 pdf57_3 :=
    gsdf_of_lists
      (L0 := symmList 57 27 [3, 6, 9, 10, 11, 13, 15, 19, 20, 21, 23, 24, 26])
      (L1 := [4, 6, 8, 9, 15, 16, 19, 23, 25, 28, 30, 31, 37, 38, 39, 42, 43, 44, 45,
        46, 47, 48, 50, 51, 55, 56])
      (L2 := [4, 6, 8, 9, 15, 16, 19, 23, 25, 28, 30, 31, 37, 38, 39, 42, 43, 44, 45,
        46, 47, 48, 50, 51, 55, 56])
      (L3 := [2, 4, 6, 9, 10, 11, 13, 14, 20, 22, 25, 26, 28, 30, 34, 38, 39, 40, 41,
        42, 45, 52])
      (by ext i; fin_cases i <;> simp [pdf57_3, finsetOfList_symmList]) (by decide)
  refine ⟨⟨hgs, rfl, hs0⟩, ⟨hs0, trivial, trivial⟩, fun i ↦ h57_inv_of_mul7 ?_⟩
  fin_cases i
  · change ∀ x : ZMod 57, x ∈ pdf57_3 0 ↔ 7 * x ∈ pdf57_3 0
    rw [show pdf57_3 0 = finsetOfList (v := 57)
        (symmList 57 27 [3, 6, 9, 10, 11, 13, 15, 19, 20, 21, 23, 24, 26]) by
      simp [pdf57_3, finsetOfList_symmList]]
    exact finsetOfList_mul7_57 _ (by decide)
  · exact finsetOfList_mul7_57 [4, 6, 8, 9, 15, 16, 19, 23, 25, 28, 30, 31, 37, 38, 39, 42, 43,
      44, 45, 46, 47, 48, 50, 51, 55, 56] (by decide)
  · exact finsetOfList_mul7_57 [4, 6, 8, 9, 15, 16, 19, 23, 25, 28, 30, 31, 37, 38, 39, 42, 43,
      44, 45, 46, 47, 48, 50, 51, 55, 56] (by decide)
  · exact finsetOfList_mul7_57 [2, 4, 6, 9, 10, 11, 13, 14, 20, 22, 25, 26, 28, 30, 34, 38, 39,
      40, 41, 42, 45, 52] (by decide)

/-- PDF 4 for `v = 57`: `(57; 27, 26, 26, 22; 44) (**s)`. -/
def pdf57_4 : Fin 4 → Finset (ZMod 57) :=
  let X1 := finsetOfList [0, 8, 9, 10, 12, 13, 15, 18, 19, 20, 25, 30, 33, 34, 37, 40, 41, 43, 47,
    48, 49, 51, 52, 53, 54, 55, 56]
  let X2 := finsetOfList [0, 4, 8, 9, 11, 16, 17, 18, 22, 24, 25, 26, 27, 28, 30, 31, 33, 34, 37,
    38, 42, 43, 51, 53, 54, 55]
  let X4 := reconstructSymm (v := 57) 22 (finsetOfList [2, 4, 7, 9, 11, 12, 14, 17, 21, 23, 28])
  ![X1, X2, X2, X4]

theorem pdf57_4_isDualPDF :
    IsGoethalsSeidelDiffFamily 57 ![27, 26, 26, 22] 44 pdf57_4 ∧
      pdf57_4 1 = pdf57_4 2 ∧ (pdf57_4 3).IsNegClosed ∧
      HasSymmetrySymbol .any .any .symm pdf57_4 := by
  have hs3 : (pdf57_4 3).IsNegClosed := reconstructSymm_isNegClosed 22 _
  have hgs : IsGoethalsSeidelDiffFamily 57 ![27, 26, 26, 22] 44 pdf57_4 :=
    gsdf_of_lists
      (L0 := [0, 8, 9, 10, 12, 13, 15, 18, 19, 20, 25, 30, 33, 34, 37, 40, 41, 43, 47,
        48, 49, 51, 52, 53, 54, 55, 56])
      (L1 := [0, 4, 8, 9, 11, 16, 17, 18, 22, 24, 25, 26, 27, 28, 30, 31, 33, 34, 37,
        38, 42, 43, 51, 53, 54, 55])
      (L2 := [0, 4, 8, 9, 11, 16, 17, 18, 22, 24, 25, 26, 27, 28, 30, 31, 33, 34, 37,
        38, 42, 43, 51, 53, 54, 55])
      (L3 := symmList 57 22 [2, 4, 7, 9, 11, 12, 14, 17, 21, 23, 28])
      (by ext i; fin_cases i <;> simp [pdf57_4, finsetOfList_symmList]) (by decide)
  exact ⟨hgs, rfl, hs3, ⟨trivial, trivial, hs3⟩⟩

/-- PDF 5 for `v = 57`: `(57; 27, 25, 25, 23; 43) (s**)`, with all blocks `H₅₇`-invariant. -/
def pdf57_5 : Fin 4 → Finset (ZMod 57) :=
  let X1 := reconstructSymm (v := 57) 27
    (finsetOfList [3, 6, 9, 10, 11, 13, 15, 19, 20, 21, 23, 24, 26])
  let X2 := finsetOfList [2, 3, 4, 14, 16, 21, 22, 24, 25, 28, 29, 30, 32, 33, 36, 38, 39, 40, 41,
    43, 45, 52, 53, 54, 55]
  let X4 := finsetOfList [1, 2, 5, 7, 10, 13, 14, 17, 19, 24, 29, 30, 32, 34, 35, 36, 38, 39, 41,
    45, 49, 53, 54]
  ![X1, X2, X2, X4]

theorem pdf57_5_isCanonical_and_H57_invariant :
    IsCanonicalPropusDiffFamily 57 ![27, 25, 25, 23] 43 pdf57_5 ∧
      HasSymmetrySymbol .symm .any .any pdf57_5 ∧
      ∀ i : Fin 4, ∀ h ∈ H₅₇, ∀ x : ZMod 57, x ∈ pdf57_5 i ↔ h * x ∈ pdf57_5 i := by
  have hs0 : (pdf57_5 0).IsNegClosed := reconstructSymm_isNegClosed 27 _
  have hgs : IsGoethalsSeidelDiffFamily 57 ![27, 25, 25, 23] 43 pdf57_5 :=
    gsdf_of_lists
      (L0 := symmList 57 27 [3, 6, 9, 10, 11, 13, 15, 19, 20, 21, 23, 24, 26])
      (L1 := [2, 3, 4, 14, 16, 21, 22, 24, 25, 28, 29, 30, 32, 33, 36, 38, 39, 40, 41,
        43, 45, 52, 53, 54, 55])
      (L2 := [2, 3, 4, 14, 16, 21, 22, 24, 25, 28, 29, 30, 32, 33, 36, 38, 39, 40, 41,
        43, 45, 52, 53, 54, 55])
      (L3 := [1, 2, 5, 7, 10, 13, 14, 17, 19, 24, 29, 30, 32, 34, 35, 36, 38, 39, 41,
        45, 49, 53, 54])
      (by ext i; fin_cases i <;> simp [pdf57_5, finsetOfList_symmList]) (by decide)
  refine ⟨⟨hgs, rfl, hs0⟩, ⟨hs0, trivial, trivial⟩, fun i ↦ h57_inv_of_mul7 ?_⟩
  fin_cases i
  · change ∀ x : ZMod 57, x ∈ pdf57_5 0 ↔ 7 * x ∈ pdf57_5 0
    rw [show pdf57_5 0 = finsetOfList (v := 57)
        (symmList 57 27 [3, 6, 9, 10, 11, 13, 15, 19, 20, 21, 23, 24, 26]) by
      simp [pdf57_5, finsetOfList_symmList]]
    exact finsetOfList_mul7_57 _ (by decide)
  · exact finsetOfList_mul7_57 [2, 3, 4, 14, 16, 21, 22, 24, 25, 28, 29, 30, 32, 33, 36, 38, 39,
      40, 41, 43, 45, 52, 53, 54, 55] (by decide)
  · exact finsetOfList_mul7_57 [2, 3, 4, 14, 16, 21, 22, 24, 25, 28, 29, 30, 32, 33, 36, 38, 39,
      40, 41, 43, 45, 52, 53, 54, 55] (by decide)
  · exact finsetOfList_mul7_57 [1, 2, 5, 7, 10, 13, 14, 17, 19, 24, 29, 30, 32, 34, 35, 36, 38,
      39, 41, 45, 49, 53, 54] (by decide)

/-- PDF 6 for `v = 57`: `(57; 27, 25, 25, 23; 43) (**s)`. -/
def pdf57_6 : Fin 4 → Finset (ZMod 57) :=
  let X1 := finsetOfList [0, 1, 7, 11, 15, 16, 17, 19, 20, 21, 24, 25, 26, 28, 30, 35, 36, 37, 38,
    40, 44, 46, 47, 48, 49, 51, 54]
  let X2 := finsetOfList [0, 1, 2, 3, 7, 10, 14, 17, 19, 20, 23, 26, 31, 32, 34, 36, 37, 38, 41,
    42, 43, 44, 45, 46, 49]
  let X4 := reconstructSymm (v := 57) 23 (finsetOfList [2, 4, 6, 9, 10, 11, 15, 16, 18, 23, 26])
  ![X1, X2, X2, X4]

theorem pdf57_6_isDualPDF :
    IsGoethalsSeidelDiffFamily 57 ![27, 25, 25, 23] 43 pdf57_6 ∧
      pdf57_6 1 = pdf57_6 2 ∧ (pdf57_6 3).IsNegClosed ∧
      HasSymmetrySymbol .any .any .symm pdf57_6 := by
  have hs3 : (pdf57_6 3).IsNegClosed := reconstructSymm_isNegClosed 23 _
  have hgs : IsGoethalsSeidelDiffFamily 57 ![27, 25, 25, 23] 43 pdf57_6 :=
    gsdf_of_lists
      (L0 := [0, 1, 7, 11, 15, 16, 17, 19, 20, 21, 24, 25, 26, 28, 30, 35, 36, 37, 38,
        40, 44, 46, 47, 48, 49, 51, 54])
      (L1 := [0, 1, 2, 3, 7, 10, 14, 17, 19, 20, 23, 26, 31, 32, 34, 36, 37, 38, 41,
        42, 43, 44, 45, 46, 49])
      (L2 := [0, 1, 2, 3, 7, 10, 14, 17, 19, 20, 23, 26, 31, 32, 34, 36, 37, 38, 41,
        42, 43, 44, 45, 46, 49])
      (L3 := symmList 57 23 [2, 4, 6, 9, 10, 11, 15, 16, 18, 23, 26])
      (by ext i; fin_cases i <;> simp [pdf57_6, finsetOfList_symmList]) (by decide)
  exact ⟨hgs, rfl, hs3, ⟨trivial, trivial, hs3⟩⟩

/-- PDF 7 for `v = 57` (Turyn series): `(57; 25, 25, 25, 24; 42) (sss)`, satisfying both `(s**)`
and `(**s)`. -/
def pdf57_7 : Fin 4 → Finset (ZMod 57) :=
  let X1 := reconstructSymm (v := 57) 25
    (finsetOfList [2, 3, 8, 9, 10, 18, 20, 22, 23, 24, 26, 27])
  let X2 := reconstructSymm (v := 57) 25
    (finsetOfList [6, 7, 9, 10, 14, 16, 19, 21, 24, 25, 27, 28])
  let X4 := reconstructSymm (v := 57) 24
    (finsetOfList [2, 3, 8, 9, 10, 18, 20, 22, 23, 24, 26, 27])
  ![X1, X2, X2, X4]

theorem pdf57_7_isCanonical_and_dual :
    IsCanonicalPropusDiffFamily 57 ![25, 25, 25, 24] 42 pdf57_7 ∧
      (pdf57_7 3).IsNegClosed ∧ HasSymmetrySymbol .symm .symm .symm pdf57_7 := by
  have hs0 : (pdf57_7 0).IsNegClosed := reconstructSymm_isNegClosed 25 _
  have hs1 : (pdf57_7 1).IsNegClosed := reconstructSymm_isNegClosed 25 _
  have hs3 : (pdf57_7 3).IsNegClosed := reconstructSymm_isNegClosed 24 _
  have hgs : IsGoethalsSeidelDiffFamily 57 ![25, 25, 25, 24] 42 pdf57_7 :=
    gsdf_of_lists
      (L0 := symmList 57 25 [2, 3, 8, 9, 10, 18, 20, 22, 23, 24, 26, 27])
      (L1 := symmList 57 25 [6, 7, 9, 10, 14, 16, 19, 21, 24, 25, 27, 28])
      (L2 := symmList 57 25 [6, 7, 9, 10, 14, 16, 19, 21, 24, 25, 27, 28])
      (L3 := symmList 57 24 [2, 3, 8, 9, 10, 18, 20, 22, 23, 24, 26, 27])
      (by ext i; fin_cases i <;> simp [pdf57_7, finsetOfList_symmList]) (by decide)
  exact ⟨⟨hgs, rfl, hs0⟩, hs3, ⟨hs0, hs1, hs3⟩⟩

end Order57

section Order59

/-- PDF 1 for `v = 59`: `(59; 28, 29, 29, 22; 49) (s**)`. -/
def pdf59_1 : Fin 4 → Finset (ZMod 59) :=
  let X1 := reconstructSymm (v := 59) 28
    (finsetOfList [1, 3, 5, 8, 10, 11, 13, 15, 16, 20, 21, 22, 26, 29])
  let X2 := finsetOfList [0, 1, 3, 7, 8, 9, 10, 12, 13, 15, 16, 19, 21, 22, 25, 27, 29, 34, 35,
    36, 37, 38, 39, 40, 44, 51, 54, 55, 58]
  let X4 := finsetOfList [0, 3, 4, 5, 7, 8, 14, 15, 16, 17, 19, 22, 24, 27, 28, 33, 39, 49, 53,
    54, 55, 56]
  ![X1, X2, X2, X4]

theorem pdf59_1_isCanonical :
    IsCanonicalPropusDiffFamily 59 ![28, 29, 29, 22] 49 pdf59_1 ∧
      HasSymmetrySymbol .symm .any .any pdf59_1 := by
  have hs0 : (pdf59_1 0).IsNegClosed := reconstructSymm_isNegClosed 28 _
  have hgs : IsGoethalsSeidelDiffFamily 59 ![28, 29, 29, 22] 49 pdf59_1 :=
    gsdf_of_lists
      (L0 := symmList 59 28 [1, 3, 5, 8, 10, 11, 13, 15, 16, 20, 21, 22, 26, 29])
      (L1 := [0, 1, 3, 7, 8, 9, 10, 12, 13, 15, 16, 19, 21, 22, 25, 27, 29, 34, 35,
        36, 37, 38, 39, 40, 44, 51, 54, 55, 58])
      (L2 := [0, 1, 3, 7, 8, 9, 10, 12, 13, 15, 16, 19, 21, 22, 25, 27, 29, 34, 35,
        36, 37, 38, 39, 40, 44, 51, 54, 55, 58])
      (L3 := [0, 3, 4, 5, 7, 8, 14, 15, 16, 17, 19, 22, 24, 27, 28, 33, 39, 49, 53,
        54, 55, 56])
      (by ext i; fin_cases i <;> simp [pdf59_1, finsetOfList_symmList]) (by decide)
  exact ⟨⟨hgs, rfl, hs0⟩, ⟨hs0, trivial, trivial⟩⟩

/-- PDF 2 for `v = 59`: `(59; 28, 29, 29, 22; 49) (**s)`. -/
def pdf59_2 : Fin 4 → Finset (ZMod 59) :=
  let X1 := finsetOfList [0, 5, 6, 7, 8, 9, 10, 12, 17, 18, 20, 25, 26, 27, 34, 35, 39, 42, 44,
    45, 47, 48, 49, 50, 51, 54, 55, 58]
  let X2 := finsetOfList [0, 1, 2, 3, 4, 5, 6, 9, 11, 13, 14, 18, 20, 24, 25, 26, 29, 31, 32, 35,
    37, 44, 45, 47, 48, 51, 55, 56, 58]
  let X4 := reconstructSymm (v := 59) 22 (finsetOfList [1, 5, 7, 11, 15, 16, 18, 20, 21, 23, 29])
  ![X1, X2, X2, X4]

theorem pdf59_2_isDualPDF :
    IsGoethalsSeidelDiffFamily 59 ![28, 29, 29, 22] 49 pdf59_2 ∧
      pdf59_2 1 = pdf59_2 2 ∧ (pdf59_2 3).IsNegClosed ∧
      HasSymmetrySymbol .any .any .symm pdf59_2 := by
  have hs3 : (pdf59_2 3).IsNegClosed := reconstructSymm_isNegClosed 22 _
  have hgs : IsGoethalsSeidelDiffFamily 59 ![28, 29, 29, 22] 49 pdf59_2 :=
    gsdf_of_lists
      (L0 := [0, 5, 6, 7, 8, 9, 10, 12, 17, 18, 20, 25, 26, 27, 34, 35, 39, 42, 44,
        45, 47, 48, 49, 50, 51, 54, 55, 58])
      (L1 := [0, 1, 2, 3, 4, 5, 6, 9, 11, 13, 14, 18, 20, 24, 25, 26, 29, 31, 32, 35,
        37, 44, 45, 47, 48, 51, 55, 56, 58])
      (L2 := [0, 1, 2, 3, 4, 5, 6, 9, 11, 13, 14, 18, 20, 24, 25, 26, 29, 31, 32, 35,
        37, 44, 45, 47, 48, 51, 55, 56, 58])
      (L3 := symmList 59 22 [1, 5, 7, 11, 15, 16, 18, 20, 21, 23, 29])
      (by ext i; fin_cases i <;> simp [pdf59_2, finsetOfList_symmList]) (by decide)
  exact ⟨hgs, rfl, hs3, ⟨trivial, trivial, hs3⟩⟩

/-- PDF 3 for `v = 59`: `(59; 27, 25, 25, 26; 44) (s**)`. -/
def pdf59_3 : Fin 4 → Finset (ZMod 59) :=
  let X1 := reconstructSymm (v := 59) 27
    (finsetOfList [2, 4, 7, 8, 12, 13, 15, 16, 17, 18, 20, 23, 29])
  let X2 := finsetOfList [1, 2, 4, 5, 12, 13, 17, 19, 20, 21, 22, 23, 26, 27, 31, 35, 37, 38, 40,
    44, 47, 49, 50, 55, 57]
  let X4 := finsetOfList [3, 7, 12, 13, 14, 16, 18, 19, 20, 22, 23, 24, 25, 26, 31, 32, 33, 34,
    36, 38, 43, 45, 46, 50, 51, 53]
  ![X1, X2, X2, X4]

theorem pdf59_3_isCanonical :
    IsCanonicalPropusDiffFamily 59 ![27, 25, 25, 26] 44 pdf59_3 ∧
      HasSymmetrySymbol .symm .any .any pdf59_3 := by
  have hs0 : (pdf59_3 0).IsNegClosed := reconstructSymm_isNegClosed 27 _
  have hgs : IsGoethalsSeidelDiffFamily 59 ![27, 25, 25, 26] 44 pdf59_3 :=
    gsdf_of_lists
      (L0 := symmList 59 27 [2, 4, 7, 8, 12, 13, 15, 16, 17, 18, 20, 23, 29])
      (L1 := [1, 2, 4, 5, 12, 13, 17, 19, 20, 21, 22, 23, 26, 27, 31, 35, 37, 38, 40,
        44, 47, 49, 50, 55, 57])
      (L2 := [1, 2, 4, 5, 12, 13, 17, 19, 20, 21, 22, 23, 26, 27, 31, 35, 37, 38, 40,
        44, 47, 49, 50, 55, 57])
      (L3 := [3, 7, 12, 13, 14, 16, 18, 19, 20, 22, 23, 24, 25, 26, 31, 32, 33, 34,
        36, 38, 43, 45, 46, 50, 51, 53])
      (by ext i; fin_cases i <;> simp [pdf59_3, finsetOfList_symmList]) (by decide)
  exact ⟨⟨hgs, rfl, hs0⟩, ⟨hs0, trivial, trivial⟩⟩

/-- PDF 4 for `v = 59`: `(59; 27, 25, 25, 26; 44) (**s)`. -/
def pdf59_4 : Fin 4 → Finset (ZMod 59) :=
  let X1 := finsetOfList [0, 1, 3, 5, 6, 7, 8, 9, 12, 15, 18, 20, 28, 29, 31, 33, 34, 35, 38, 42,
    44, 47, 48, 49, 55, 56, 58]
  let X2 := finsetOfList [0, 3, 4, 5, 7, 10, 16, 21, 22, 24, 25, 26, 28, 29, 32, 33, 34, 38, 39,
    40, 41, 43, 48, 49, 52]
  let X4 := reconstructSymm (v := 59) 26
    (finsetOfList [1, 3, 5, 7, 10, 12, 13, 15, 18, 19, 20, 27, 28])
  ![X1, X2, X2, X4]

theorem pdf59_4_isDualPDF :
    IsGoethalsSeidelDiffFamily 59 ![27, 25, 25, 26] 44 pdf59_4 ∧
      pdf59_4 1 = pdf59_4 2 ∧ (pdf59_4 3).IsNegClosed ∧
      HasSymmetrySymbol .any .any .symm pdf59_4 := by
  have hs3 : (pdf59_4 3).IsNegClosed := reconstructSymm_isNegClosed 26 _
  have hgs : IsGoethalsSeidelDiffFamily 59 ![27, 25, 25, 26] 44 pdf59_4 :=
    gsdf_of_lists
      (L0 := [0, 1, 3, 5, 6, 7, 8, 9, 12, 15, 18, 20, 28, 29, 31, 33, 34, 35, 38, 42,
        44, 47, 48, 49, 55, 56, 58])
      (L1 := [0, 3, 4, 5, 7, 10, 16, 21, 22, 24, 25, 26, 28, 29, 32, 33, 34, 38, 39,
        40, 41, 43, 48, 49, 52])
      (L2 := [0, 3, 4, 5, 7, 10, 16, 21, 22, 24, 25, 26, 28, 29, 32, 33, 34, 38, 39,
        40, 41, 43, 48, 49, 52])
      (L3 := symmList 59 26 [1, 3, 5, 7, 10, 12, 13, 15, 18, 19, 20, 27, 28])
      (by ext i; fin_cases i <;> simp [pdf59_4, finsetOfList_symmList]) (by decide)
  exact ⟨hgs, rfl, hs3, ⟨trivial, trivial, hs3⟩⟩

/-- PDF 5 for `v = 59`: `(59; 26, 28, 28, 23; 46) (s**)`. -/
def pdf59_5 : Fin 4 → Finset (ZMod 59) :=
  let X1 := reconstructSymm (v := 59) 26
    (finsetOfList [4, 6, 10, 12, 13, 15, 17, 21, 22, 24, 25, 27, 29])
  let X2 := finsetOfList [0, 1, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 21, 22, 23, 27, 33, 34, 36,
    37, 39, 41, 42, 45, 52, 55, 56, 57]
  let X4 := finsetOfList [0, 7, 9, 12, 13, 14, 22, 25, 26, 27, 28, 31, 33, 35, 39, 40, 46, 47, 49,
    51, 55, 57, 58]
  ![X1, X2, X2, X4]

theorem pdf59_5_isCanonical :
    IsCanonicalPropusDiffFamily 59 ![26, 28, 28, 23] 46 pdf59_5 ∧
      HasSymmetrySymbol .symm .any .any pdf59_5 := by
  have hs0 : (pdf59_5 0).IsNegClosed := reconstructSymm_isNegClosed 26 _
  have hgs : IsGoethalsSeidelDiffFamily 59 ![26, 28, 28, 23] 46 pdf59_5 :=
    gsdf_of_lists
      (L0 := symmList 59 26 [4, 6, 10, 12, 13, 15, 17, 21, 22, 24, 25, 27, 29])
      (L1 := [0, 1, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 21, 22, 23, 27, 33, 34, 36,
        37, 39, 41, 42, 45, 52, 55, 56, 57])
      (L2 := [0, 1, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 21, 22, 23, 27, 33, 34, 36,
        37, 39, 41, 42, 45, 52, 55, 56, 57])
      (L3 := [0, 7, 9, 12, 13, 14, 22, 25, 26, 27, 28, 31, 33, 35, 39, 40, 46, 47, 49,
        51, 55, 57, 58])
      (by ext i; fin_cases i <;> simp [pdf59_5, finsetOfList_symmList]) (by decide)
  exact ⟨⟨hgs, rfl, hs0⟩, ⟨hs0, trivial, trivial⟩⟩

/-- PDF 6 for `v = 59`: `(59; 26, 28, 28, 23; 46) (**s)`. -/
def pdf59_6 : Fin 4 → Finset (ZMod 59) :=
  let X1 := finsetOfList [2, 3, 10, 12, 13, 14, 16, 18, 19, 26, 28, 29, 36, 38, 39, 40, 42, 44,
    46, 47, 49, 50, 53, 54, 55, 57]
  let X2 := finsetOfList [4, 5, 7, 11, 12, 16, 17, 24, 25, 26, 27, 28, 29, 33, 34, 37, 39, 40, 42,
    43, 44, 45, 47, 49, 51, 53, 56, 58]
  let X4 := reconstructSymm (v := 59) 23 (finsetOfList [1, 4, 5, 7, 8, 11, 14, 20, 25, 28, 29])
  ![X1, X2, X2, X4]

theorem pdf59_6_isDualPDF :
    IsGoethalsSeidelDiffFamily 59 ![26, 28, 28, 23] 46 pdf59_6 ∧
      pdf59_6 1 = pdf59_6 2 ∧ (pdf59_6 3).IsNegClosed ∧
      HasSymmetrySymbol .any .any .symm pdf59_6 := by
  have hs3 : (pdf59_6 3).IsNegClosed := reconstructSymm_isNegClosed 23 _
  have hgs : IsGoethalsSeidelDiffFamily 59 ![26, 28, 28, 23] 46 pdf59_6 :=
    gsdf_of_lists
      (L0 := [2, 3, 10, 12, 13, 14, 16, 18, 19, 26, 28, 29, 36, 38, 39, 40, 42, 44,
        46, 47, 49, 50, 53, 54, 55, 57])
      (L1 := [4, 5, 7, 11, 12, 16, 17, 24, 25, 26, 27, 28, 29, 33, 34, 37, 39, 40, 42,
        43, 44, 45, 47, 49, 51, 53, 56, 58])
      (L2 := [4, 5, 7, 11, 12, 16, 17, 24, 25, 26, 27, 28, 29, 33, 34, 37, 39, 40, 42,
        43, 44, 45, 47, 49, 51, 53, 56, 58])
      (L3 := symmList 59 23 [1, 4, 5, 7, 8, 11, 14, 20, 25, 28, 29])
      (by ext i; fin_cases i <;> simp [pdf59_6, finsetOfList_symmList]) (by decide)
  exact ⟨hgs, rfl, hs3, ⟨trivial, trivial, hs3⟩⟩

/-- **Existence of a symmetric Hadamard matrix of order `4 * 59 = 236`** (Sections 3 and 4):
constructed via the propus array from the `(59; 28, 29, 29, 22; 49) (s**)` PDF. -/
theorem exists_symmHadamard_236 :
    ∃ H : Matrix (Fin 236) (Fin 236) ℤ, H.IsHadamard ∧ H.IsSymm := by
  obtain ⟨hH, hS⟩ := pdf59_1_isCanonical.1.isHadamard_and_isSymm_propusArray
  let e : Fin 236 ≃ Fin 4 × ZMod 59 := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨(propusArray (fun i ↦ pmBlockMatrix (pdf59_1 i) ℤ)).submatrix e e, ?_, ?_⟩
  · exact (Matrix.isHadamard_submatrix_equiv_iff e e).mpr hH
  · ext i j
    exact congrFun (congrFun hS.eq (e i)) (e j)

end Order59

section Conjecture1Verification

private def isNormalizedNonExceptionalTriple (v k0 k1 k3 : ℕ) : Bool :=
  let s := k0 + 2 * k1 + k3
  k3 <= k0 && v <= s &&
    k0 * (k0 - 1) + 2 * (k1 * (k1 - 1)) + k3 * (k3 - 1) == (s - v) * (v - 1) &&
    !(k0 == k1 && k1 == k3)

private def triplesForK0K3 (v k0 k3 : ℕ) : List (ℕ × ℕ × ℕ) :=
  let m := v / 2 + 1
  let lo := (v - k0 - k3) / 2
  (List.range' lo (m - lo)).foldl (fun acc k1 ↦
    if isNormalizedNonExceptionalTriple v k0 k1 k3 then
      (k0, k1, k3) :: acc
    else acc) []

private def triplesForK0 (v k0 : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (k0 + 1)).flatMap (triplesForK0K3 v k0)

private lemma mem_foldl_push {α β : Type*} (f : α → List β → List β)
    (hf : ∀ a acc, acc ⊆ f a acc) (L : List α) (acc : List β) :
    acc ⊆ L.foldl (fun s a ↦ f a s) acc := by
  induction L generalizing acc with
  | nil => exact List.Subset.refl acc
  | cons a as ih =>
    simp only [List.foldl_cons]
    exact List.Subset.trans (hf a acc) (ih (f a acc))

private lemma mem_foldl_step {α : Type} (f : α → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ))
    (hf : ∀ a acc, acc ⊆ f a acc) (hmono : ∀ a acc₁ acc₂, acc₁ ⊆ acc₂ → f a acc₁ ⊆ f a acc₂)
    (L : List α) (a : α) (acc : List (ℕ × ℕ × ℕ))
    (x : ℕ × ℕ × ℕ) (ha : a ∈ L) (hx : x ∈ f a acc) :
    x ∈ L.foldl (fun s b ↦ f b s) acc := by
  induction L generalizing acc with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hbs
    · exact mem_foldl_push f hf bs (f a acc) hx
    · exact ih (f b acc) hbs (hmono a acc (f b acc) (hf b acc) hx)

private lemma mem_triplesForK0_of_lt {v k0 k1 k3 : ℕ}
    (hk1 : k1 < v / 2 + 1) (hk3 : k3 ≤ k0) (hsum : v ≤ k0 + 2 * k1 + k3)
    (hok : isNormalizedNonExceptionalTriple v k0 k1 k3 = true) :
    (k0, k1, k3) ∈ triplesForK0 v k0 := by
  refine List.mem_flatMap.mpr ⟨k3, List.mem_range.mpr (by omega), ?_⟩
  dsimp only [triplesForK0K3]
  let m := v / 2 + 1
  let lo := (v - k0 - k3) / 2
  let step1 (a1 : ℕ) (acc : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
    if isNormalizedNonExceptionalTriple v k0 a1 k3 then (k0, a1, k3) :: acc else acc
  have hsub1 : ∀ a1 acc, acc ⊆ step1 a1 acc := by
    intro a1 acc; dsimp [step1]; split_ifs
    · exact List.subset_cons_self _ _
    · exact List.Subset.refl _
  have hmono1 : ∀ a1 acc₁ acc₂, acc₁ ⊆ acc₂ → step1 a1 acc₁ ⊆ step1 a1 acc₂ := by
    intro a1 acc₁ acc₂ hsub; dsimp [step1]; split_ifs
    · exact List.cons_subset_cons _ hsub
    · exact hsub
  have hlo_le : lo ≤ k1 := by dsimp [lo]; omega
  have hk1_mem : k1 ∈ List.range' lo (m - lo) :=
    List.mem_range'.mpr ⟨k1 - lo, by omega, by omega⟩
  refine mem_foldl_step step1 hsub1 hmono1 (List.range' lo (m - lo)) k1 []
    (k0, k1, k3) hk1_mem ?_
  simp [step1, hok]

private lemma mem_triplesForK0 {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    (hNorm : IsNormalizedPropusParamSet v k lam) (hNotExc : ¬ IsExceptionalPPS v k lam) :
    (k 0, k 1, k 3) ∈ triplesForK0 v (k 0) ∧
      k 0 < v / 2 + 1 ∧
      lam = k 0 + 2 * k 1 + k 3 - v ∧
      k = ![k 0, k 1, k 1, k 3] := by
  obtain ⟨⟨hcount, hsum⟩, h12, h30, hle⟩ := hNorm
  have hk_eq : k = ![k 0, k 1, k 1, k 3] := by
    ext i
    fin_cases i <;> simp [h12]
  have hsum4 : k 0 + 2 * k 1 + k 3 = lam + v := by
    simp only [Fin.sum_univ_four, h12] at hsum
    omega
  have hlam : lam = k 0 + 2 * k 1 + k 3 - v := by omega
  have hcount4 :
      k 0 * (k 0 - 1) + 2 * (k 1 * (k 1 - 1)) + k 3 * (k 3 - 1) =
        (k 0 + 2 * k 1 + k 3 - v) * (v - 1) := by
    simp only [Fin.sum_univ_four, ← h12] at hcount
    rw [← hlam]
    linarith
  have hne : ¬ (k 0 = k 1 ∧ k 1 = k 3) := by
    rintro ⟨h01, h13⟩
    refine hNotExc ⟨⟨⟨hcount, hsum⟩, ⟨1, 2, by decide, h12⟩⟩, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp <;> omega
  refine ⟨?_, Nat.lt_succ_of_le (hle 0), hlam, hk_eq⟩
  refine mem_triplesForK0_of_lt (Nat.lt_succ_of_le (hle 1)) h30 (by omega) ?_
  simp only [isNormalizedNonExceptionalTriple, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff]
  refine ⟨⟨⟨h30, by omega⟩, hcount4⟩, ?_⟩
  by_cases h01 : k 0 = k 1
  · right; rw [beq_eq_false_iff_ne]; omega
  · left; rw [beq_eq_false_iff_ne]; exact h01

private def expected55 : ℕ → List (ℕ × ℕ × ℕ)
  | 23 => [(23, 26, 22)]
  | 24 => [(24, 27, 21), (24, 25, 22)]
  | 26 => [(26, 23, 24)]
  | 27 => [(27, 25, 21), (27, 24, 22)]
  | _ => []

private lemma mem_expected55_of_lt {k0 : ℕ} (hk0 : k0 < 28) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ triplesForK0 55 k0) :
    p ∈ ([(23, 26, 22), (24, 25, 22), (24, 27, 21),
      (26, 23, 24), (27, 24, 22), (27, 25, 21)] : List (ℕ × ℕ × ℕ)) := by
  have heq : triplesForK0 55 k0 = expected55 k0 := by
    interval_cases k0 <;> rfl
  rw [heq] at hp
  have hsub : expected55 k0 ⊆ [(23, 26, 22), (24, 25, 22), (24, 27, 21),
      (26, 23, 24), (27, 24, 22), (27, 25, 21)] := by
    interval_cases k0 <;> simp [expected55]
  exact hsub hp

private def expected57 : ℕ → List (ℕ × ℕ × ℕ)
  | 25 => [(25, 25, 24)]
  | 27 => [(27, 26, 22), (27, 25, 23)]
  | 28 => [(28, 28, 21)]
  | _ => []

private lemma mem_expected57_of_lt {k0 : ℕ} (hk0 : k0 < 29) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ triplesForK0 57 k0) :
    p ∈ ([(25, 25, 24), (27, 25, 23), (27, 26, 22), (28, 28, 21)] : List (ℕ × ℕ × ℕ)) := by
  have heq : triplesForK0 57 k0 = expected57 k0 := by
    interval_cases k0 <;> rfl
  rw [heq] at hp
  have hsub : expected57 k0 ⊆ [(25, 25, 24), (27, 25, 23), (27, 26, 22), (28, 28, 21)] := by
    interval_cases k0 <;> simp [expected57]
  exact hsub hp

private def expected59 : ℕ → List (ℕ × ℕ × ℕ)
  | 26 => [(26, 28, 23)]
  | 27 => [(27, 25, 26)]
  | 28 => [(28, 29, 22)]
  | _ => []

private lemma mem_expected59_of_lt {k0 : ℕ} (hk0 : k0 < 30) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ triplesForK0 59 k0) :
    p ∈ ([(26, 28, 23), (27, 25, 26), (28, 29, 22)] : List (ℕ × ℕ × ℕ)) := by
  have heq : triplesForK0 59 k0 = expected59 k0 := by
    interval_cases k0 <;> rfl
  rw [heq] at hp
  have hsub : expected59 k0 ⊆ [(26, 28, 23), (27, 25, 26), (28, 29, 22)] := by
    interval_cases k0 <;> simp [expected59]
  exact hsub hp

/-- **Verification of Conjecture 1 for `v = 55`** (Section 4): every normalized and
non-exceptional propus parameter set of order `55` admits both `(s**)` and `(**s)` PDFs. -/
theorem propusExistenceConjectureAt_55 : PropusExistenceConjectureAt 55 := by
  intro k lam hNorm hNotExc
  obtain ⟨hmem, hk0_lt, hlam, hk_eq⟩ := mem_triplesForK0 hNorm hNotExc
  have hlist := mem_expected55_of_lt hk0_lt hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlist
  rcases hlist with ⟨hk0, hk1, hk3⟩ | ⟨hk0, hk1, hk3⟩ | ⟨hk0, hk1, hk3⟩ |
    ⟨hk0, hk1, hk3⟩ | ⟨hk0, hk1, hk3⟩ | ⟨hk0, hk1, hk3⟩
  · have hlam' : lam = 42 := by omega
    have hk' : k = ![23, 26, 26, 22] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf55_11, pdf55_11_isCanonical_and_dual.1⟩,
      ⟨pdf55_11, pdf55_11_isCanonical_and_dual.1.1, pdf55_11_isCanonical_and_dual.1.2.1,
        pdf55_11_isCanonical_and_dual.2.1⟩⟩
  · have hlam' : lam = 41 := by omega
    have hk' : k = ![24, 25, 25, 22] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf55_9, pdf55_9_isCanonical.1⟩,
      ⟨pdf55_10, pdf55_10_isDualPDF.1, pdf55_10_isDualPDF.2.1, pdf55_10_isDualPDF.2.2.1⟩⟩
  · have hlam' : lam = 44 := by omega
    have hk' : k = ![24, 27, 27, 21] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf55_7, pdf55_7_isCanonical.1⟩,
      ⟨pdf55_8, pdf55_8_isDualPDF.1, pdf55_8_isDualPDF.2.1, pdf55_8_isDualPDF.2.2.1⟩⟩
  · have hlam' : lam = 41 := by omega
    have hk' : k = ![26, 23, 23, 24] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf55_5, pdf55_5_isCanonical.1⟩,
      ⟨pdf55_6, pdf55_6_isDualPDF.1, pdf55_6_isDualPDF.2.1, pdf55_6_isDualPDF.2.2.1⟩⟩
  · have hlam' : lam = 42 := by omega
    have hk' : k = ![27, 24, 24, 22] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf55_3, pdf55_3_isCanonical.1⟩,
      ⟨pdf55_4, pdf55_4_isDualPDF.1, pdf55_4_isDualPDF.2.1, pdf55_4_isDualPDF.2.2.1⟩⟩
  · have hlam' : lam = 43 := by omega
    have hk' : k = ![27, 25, 25, 21] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf55_1, pdf55_1_isCanonical.1⟩,
      ⟨pdf55_2, pdf55_2_isDualPDF.1, pdf55_2_isDualPDF.2.1, pdf55_2_isDualPDF.2.2.1⟩⟩

/-- **Verification of Conjecture 1 for `v = 57`** (Section 4): every normalized and
non-exceptional propus parameter set of order `57` admits both `(s**)` and `(**s)` PDFs. -/
theorem propusExistenceConjectureAt_57 : PropusExistenceConjectureAt 57 := by
  intro k lam hNorm hNotExc
  obtain ⟨hmem, hk0_lt, hlam, hk_eq⟩ := mem_triplesForK0 hNorm hNotExc
  have hlist := mem_expected57_of_lt hk0_lt hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlist
  rcases hlist with ⟨hk0, hk1, hk3⟩ | ⟨hk0, hk1, hk3⟩ | ⟨hk0, hk1, hk3⟩ | ⟨hk0, hk1, hk3⟩
  · have hlam' : lam = 42 := by omega
    have hk' : k = ![25, 25, 25, 24] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf57_7, pdf57_7_isCanonical_and_dual.1⟩,
      ⟨pdf57_7, pdf57_7_isCanonical_and_dual.1.1, pdf57_7_isCanonical_and_dual.1.2.1,
        pdf57_7_isCanonical_and_dual.2.1⟩⟩
  · have hlam' : lam = 43 := by omega
    have hk' : k = ![27, 25, 25, 23] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf57_5, pdf57_5_isCanonical_and_H57_invariant.1⟩,
      ⟨pdf57_6, pdf57_6_isDualPDF.1, pdf57_6_isDualPDF.2.1, pdf57_6_isDualPDF.2.2.1⟩⟩
  · have hlam' : lam = 44 := by omega
    have hk' : k = ![27, 26, 26, 22] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf57_3, pdf57_3_isCanonical_and_H57_invariant.1⟩,
      ⟨pdf57_4, pdf57_4_isDualPDF.1, pdf57_4_isDualPDF.2.1, pdf57_4_isDualPDF.2.2.1⟩⟩
  · have hlam' : lam = 48 := by omega
    have hk' : k = ![28, 28, 28, 21] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf57_1, pdf57_1_isCanonical.1⟩,
      ⟨pdf57_2, pdf57_2_isDualPDF.1, pdf57_2_isDualPDF.2.1, pdf57_2_isDualPDF.2.2.1⟩⟩

/-- **Verification of Conjecture 1 for `v = 59`** (Section 4): every normalized and
non-exceptional propus parameter set of order `59` admits both `(s**)` and `(**s)` PDFs. -/
theorem propusExistenceConjectureAt_59 : PropusExistenceConjectureAt 59 := by
  intro k lam hNorm hNotExc
  obtain ⟨hmem, hk0_lt, hlam, hk_eq⟩ := mem_triplesForK0 hNorm hNotExc
  have hlist := mem_expected59_of_lt hk0_lt hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlist
  rcases hlist with ⟨hk0, hk1, hk3⟩ | ⟨hk0, hk1, hk3⟩ | ⟨hk0, hk1, hk3⟩
  · have hlam' : lam = 46 := by omega
    have hk' : k = ![26, 28, 28, 23] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf59_5, pdf59_5_isCanonical.1⟩,
      ⟨pdf59_6, pdf59_6_isDualPDF.1, pdf59_6_isDualPDF.2.1, pdf59_6_isDualPDF.2.2.1⟩⟩
  · have hlam' : lam = 44 := by omega
    have hk' : k = ![27, 25, 25, 26] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf59_3, pdf59_3_isCanonical.1⟩,
      ⟨pdf59_4, pdf59_4_isDualPDF.1, pdf59_4_isDualPDF.2.1, pdf59_4_isDualPDF.2.2.1⟩⟩
  · have hlam' : lam = 49 := by omega
    have hk' : k = ![28, 29, 29, 22] := by rw [hk_eq, hk0, hk1, hk3]
    subst hlam' hk'
    exact ⟨⟨pdf59_1, pdf59_1_isCanonical.1⟩,
      ⟨pdf59_2, pdf59_2_isDualPDF.1, pdf59_2_isDualPDF.2.1, pdf59_2_isDualPDF.2.2.1⟩⟩

end Conjecture1Verification

end

end Papers.arxiv_2101_05429
