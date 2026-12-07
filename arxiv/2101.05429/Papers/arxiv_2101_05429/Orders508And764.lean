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

/-!
# Symmetric Hadamard Matrices of Orders 508 and 764

This module formalizes Section 2 of Dragomir Ž. Đoković, *"Some new symmetric Hadamard matrices"*
(`arXiv:2101.05429v2`) under standard Lean axioms:

- `finsetOfList`: helper constructing a `Finset (ZMod v)` from a list of natural-number
  representatives.
- `H₁₂₇`, `isUnitSubgroupSet_H₁₂₇`, and the five pairwise distinct propus difference families
  `pdf127_1`–`pdf127_5` in `ZMod 127` built as unions of orbits of `H₁₂₇ = {1, 19, 107}`,
  yielding `exists_symmHadamard_508` (existence of a symmetric Hadamard matrix of order `508`).
- `H₁₉₁`, `isUnitSubgroupSet_H₁₉₁`, and the propus difference family `pdf191` in `ZMod 191`
  built as unions of orbits of `H₁₉₁ = {1, 39, 49, 109, 184}`, yielding
  `exists_symmHadamard_764` (existence of a symmetric Hadamard matrix of order `764`).
-/

namespace Papers.arxiv_2101_05429

open _root_.Finset _root_.Matrix

@[expose] public section

section FastVerification

/-- Construct a finite subset of `ZMod v` from a list of natural-number representatives. -/
def finsetOfList {v : ℕ} (L : List ℕ) : Finset (ZMod v) :=
  L.toFinset.image (Nat.cast : ℕ → ZMod v)

private lemma mem_finsetOfList_iff {v : ℕ} (L : List ℕ) (x : ZMod v) :
    x ∈ finsetOfList (v := v) L ↔ ∃ a ∈ L, (a : ZMod v) = x := by
  simp [finsetOfList]

private def checkUnitSubgroup (v : ℕ) (HL : List ℕ) : Bool :=
  let mods := HL.map (· % v)
  mods.contains (1 % v) &&
  HL.all (fun h ↦ Nat.gcd h v == 1) &&
  HL.all (fun a ↦ HL.all (fun b ↦ mods.contains ((a * b) % v)))

private lemma mem_mods_iff_cast_mem {v : ℕ} [NeZero v] (HL : List ℕ) (n : ℕ) :
    (HL.map (· % v)).contains (n % v) = true ↔ (n : ZMod v) ∈ finsetOfList (v := v) HL := by
  simp only [List.contains_iff_mem, List.mem_map, mem_finsetOfList_iff]
  constructor
  · rintro ⟨a, ha, hmod⟩
    refine ⟨a, ha, ?_⟩
    apply ZMod.val_injective v
    rw [ZMod.val_natCast, ZMod.val_natCast, hmod]
  · rintro ⟨a, ha, heq⟩
    refine ⟨a, ha, ?_⟩
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    exact hval

private lemma isUnitSubgroupSet_of_checkUnitSubgroup {v : ℕ} [NeZero v] (HL : List ℕ)
    (h : checkUnitSubgroup v HL = true) :
    IsUnitSubgroupSet (finsetOfList (v := v) HL) := by
  unfold checkUnitSubgroup at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨h1, hcop⟩, hmul⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.cast_one]
    exact (mem_mods_iff_cast_mem HL 1).mp h1
  · intro x hx
    rcases (mem_finsetOfList_iff HL x).mp hx with ⟨a, ha, rfl⟩
    rw [ZMod.isUnit_iff_coprime]
    exact hcop a ha
  · intro x hx y hy
    rcases (mem_finsetOfList_iff HL x).mp hx with ⟨a, ha, rfl⟩
    rcases (mem_finsetOfList_iff HL y).mp hy with ⟨b, hb, rfl⟩
    rw [← Nat.cast_mul]
    exact (mem_mods_iff_cast_mem HL (a * b)).mp (hmul a ha b hb)

private def orbitElemsNat (v : ℕ) (HL YL : List ℕ) : List ℕ :=
  (List.range v).filter fun x ↦ HL.any fun h ↦ YL.any fun y ↦ (h * y) % v == x

private lemma orbitUnion_eq_image {v : ℕ} (H Y : Finset (ZMod v)) :
    orbitUnion H Y = (H ×ˢ Y).image fun p ↦ p.1 * p.2 :=
  rfl

private lemma mem_orbitElemsNat_iff {v : ℕ} [NeZero v] (HL YL : List ℕ) (x : ZMod v) :
    x.val ∈ orbitElemsNat v HL YL ↔
      x ∈ orbitUnion (finsetOfList (v := v) HL) (finsetOfList (v := v) YL) := by
  rw [orbitUnion_eq_image]
  simp only [orbitElemsNat, List.mem_filter, List.mem_range, ZMod.val_lt, true_and,
    List.any_eq_true, beq_iff_eq, mem_image, mem_product, Prod.exists,
    mem_finsetOfList_iff]
  constructor
  · rintro ⟨h, hh, y, hy, hmod⟩
    refine ⟨(h : ZMod v), (y : ZMod v), ⟨⟨h, hh, rfl⟩, ⟨y, hy, rfl⟩⟩, ?_⟩
    apply ZMod.val_injective v
    rw [← Nat.cast_mul, ZMod.val_natCast, hmod]
  · rintro ⟨_, _, ⟨⟨h, hh, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
    refine ⟨h, hh, y, hy, ?_⟩
    rw [← Nat.cast_mul, ZMod.val_natCast]

private lemma orbitElemsNat_nodup (v : ℕ) (HL YL : List ℕ) :
    (orbitElemsNat v HL YL).Nodup :=
  List.nodup_range.filter _

private lemma orbitElemsNat_lt (v : ℕ) (HL YL : List ℕ) (a : ℕ)
    (ha : a ∈ orbitElemsNat v HL YL) : a < v := by
  simp only [orbitElemsNat, List.mem_filter, List.mem_range] at ha
  exact ha.1

private def toMask (E : List ℕ) : ℕ :=
  E.foldl (fun acc a ↦ acc ||| (1 <<< a)) 0

private lemma testBit_foldl_or (L : List ℕ) (acc i : ℕ) :
    (L.foldl (fun s a ↦ s ||| (1 <<< a)) acc).testBit i =
      (acc.testBit i || decide (i ∈ L)) := by
  induction L generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hia : a = i <;> by_cases hmem : i ∈ as <;> simp [hia, hmem, Ne.symm]

private lemma testBit_toMask (E : List ℕ) (i : ℕ) :
    (toMask E).testBit i = decide (i ∈ E) := by
  unfold toMask
  rw [testBit_foldl_or]
  simp

private def rotMask (m v d : ℕ) : ℕ :=
  ((m <<< d) ||| (m >>> (v - d))) &&& ((1 <<< v) - 1)

private lemma testBit_rotMask {m v d a : ℕ}
    (hm : ∀ i, v ≤ i → m.testBit i = false) (hd1 : 1 ≤ d) (hdv : d < v) :
    (rotMask m v d).testBit a = (decide (a < v) && m.testBit ((a + v - d) % v)) := by
  unfold rotMask
  rw [Nat.testBit_and, Nat.shiftLeft_eq 1 v, one_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hav : a < v
  · simp only [hav, decide_true, Bool.true_and]
    by_cases had : d ≤ a
    · have hmod : (a + v - d) % v = a - d := by
        have : a + v - d = (a - d) + v := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hge : v ≤ (v - d) + a := by omega
      simp [had, hm _ hge, hmod]
    · have hmod : (a + v - d) % v = a + v - d := Nat.mod_eq_of_lt (by omega)
      have hge : ¬ (a ≥ d) := by omega
      have hadd : (v - d) + a = a + v - d := by omega
      simp [hge, hadd, hmod]
  · simp [hav]

private def popcount4 (x : ℕ) : ℕ :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)

private def popcount16 (x : ℕ) : ℕ :=
  popcount4 x + popcount4 (x >>> 4) + popcount4 (x >>> 8) + popcount4 (x >>> 12)

private def popcount64 (x : ℕ) : ℕ :=
  popcount16 x + popcount16 (x >>> 16) + popcount16 (x >>> 32) + popcount16 (x >>> 48)

private def popcount256 (x : ℕ) : ℕ :=
  popcount64 x + popcount64 (x >>> 64) + popcount64 (x >>> 128) + popcount64 (x >>> 192)

private lemma rangeFilter_add (a b : ℕ) (p : ℕ → Bool) :
    ((List.range (a + b)).filter p).length =
      ((List.range a).filter p).length + ((List.range b).filter fun i ↦ p (a + i)).length := by
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  rfl

private lemma shiftRight_and_one_eq_ite (x k : ℕ) :
    ((x >>> k) &&& 1) = if x.testBit k then 1 else 0 := by
  have h0 : x.testBit k = decide ((x >>> k) % 2 = 1) := by
    rw [← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
  rw [Nat.and_one_is_mod, h0]
  have hmod : (x >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h1 : (x >>> k) % 2 = 1
  · simp [h1]
  · have h2 : (x >>> k) % 2 = 0 := by omega
    simp [h2]

private lemma popcount4_eq (x : ℕ) :
    ((List.range 4).filter fun i ↦ x.testBit i).length = popcount4 x := by
  have hr : List.range 4 = [0, 1, 2, 3] := by decide
  rw [hr]
  unfold popcount4
  rw [← Nat.shiftRight_zero (n := x)]
  simp only [List.filter_cons, List.filter_nil, shiftRight_and_one_eq_ite, Nat.testBit_zero]
  by_cases h0 : x % 2 = 1 <;> cases h1 : x.testBit 1 <;> cases h2 : x.testBit 2 <;>
    cases h3 : x.testBit 3 <;> simp [h0, h1, h2, h3]

private lemma rangeFilter_four_mul (k x : ℕ) :
    ((List.range (4 * k)).filter fun i ↦ x.testBit i).length =
      ((List.range k).filter fun i ↦ x.testBit i).length +
      ((List.range k).filter fun i ↦ (x >>> k).testBit i).length +
      ((List.range k).filter fun i ↦ (x >>> (2 * k)).testBit i).length +
      ((List.range k).filter fun i ↦ (x >>> (3 * k)).testBit i).length := by
  have h4 : 4 * k = 3 * k + k := by omega
  have h3 : 3 * k = 2 * k + k := by omega
  have h2 : 2 * k = k + k := by omega
  rw [h4, rangeFilter_add, h3, rangeFilter_add, h2, rangeFilter_add]
  simp only [Nat.testBit_shiftRight]

private lemma popcount16_eq (x : ℕ) :
    ((List.range 16).filter fun i ↦ x.testBit i).length = popcount16 x := by
  have h := rangeFilter_four_mul 4 x
  unfold popcount16
  rw [← popcount4_eq x, ← popcount4_eq (x >>> 4), ← popcount4_eq (x >>> 8),
    ← popcount4_eq (x >>> 12)]
  exact h

private lemma popcount64_eq (x : ℕ) :
    ((List.range 64).filter fun i ↦ x.testBit i).length = popcount64 x := by
  have h := rangeFilter_four_mul 16 x
  unfold popcount64
  rw [← popcount16_eq x, ← popcount16_eq (x >>> 16), ← popcount16_eq (x >>> 32),
    ← popcount16_eq (x >>> 48)]
  exact h

private lemma popcount256_eq (x : ℕ) :
    ((List.range 256).filter fun i ↦ x.testBit i).length = popcount256 x := by
  have h := rangeFilter_four_mul 64 x
  unfold popcount256
  rw [← popcount64_eq x, ← popcount64_eq (x >>> 64), ← popcount64_eq (x >>> 128),
    ← popcount64_eq (x >>> 192)]
  exact h

private lemma popcount256_eq_range_filter {v x : ℕ} (hv : v ≤ 256)
    (hx : ∀ i, v ≤ i → x.testBit i = false) :
    popcount256 x = ((List.range v).filter fun i ↦ x.testBit i).length := by
  rw [← popcount256_eq]
  have h256 : 256 = v + (256 - v) := by omega
  conv_lhs => rw [h256]
  rw [rangeFilter_add]
  have hnil : ((List.range (256 - v)).filter fun i ↦ x.testBit (v + i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i _
    simp [hx (v + i) (by omega)]
  rw [hnil, List.length_nil, Nat.add_zero]

private def allRange8 (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, d, v => if d == 0 || v ≤ d then true else f d
  | n + 1, d, v =>
    if v ≤ d then true
    else allRange8 f n d v && allRange8 f n (d + (1 <<< n)) v

private lemma allRange8_sound (f : ℕ → Bool) (n d v : ℕ)
    (h : allRange8 f n d v = true) :
    ∀ k < 2 ^ n, 1 ≤ d + k → d + k < v → f (d + k) = true := by
  induction n generalizing d with
  | zero =>
    intro k hk hd1 hdv
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [Nat.add_zero] at hd1 hdv ⊢
    simp only [allRange8, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    split_ifs at h with hcond
    · omega
    · exact h
  | succ n ih =>
    simp only [allRange8] at h
    split_ifs at h with hvd
    · intro k _ _ hdkv; omega
    · simp only [Bool.and_eq_true, Nat.shiftLeft_eq, one_mul] at h
      intro k hk hd1 hdkv
      by_cases hlt : k < 2 ^ n
      · exact ih d h.1 k hlt hd1 hdkv
      · have hk2 : k - 2 ^ n < 2 ^ n := by rw [pow_succ'] at hk; omega
        have heq : d + 2 ^ n + (k - 2 ^ n) = d + k := by omega
        rw [← heq] at hd1 hdkv ⊢
        exact ih (d + 2 ^ n) h.2 (k - 2 ^ n) hk2 hd1 hdkv

private def checkGSDFMasks (v lam m0 m1 m2 m3 : ℕ) : Bool :=
  allRange8 (fun d ↦
    popcount256 (m0 &&& rotMask m0 v d) +
    popcount256 (m1 &&& rotMask m1 v d) +
    popcount256 (m2 &&& rotMask m2 v d) +
    popcount256 (m3 &&& rotMask m3 v d) == lam) 8 0 v

private def checkGSDFNatList (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ)
    (E0 E1 E2 E3 : List ℕ) : Bool :=
  decide (E0.length = k 0 ∧ E1.length = k 1 ∧ E2.length = k 2 ∧ E3.length = k 3) &&
  decide (k 0 + k 1 + k 2 + k 3 = lam + v) &&
  checkGSDFMasks v lam (toMask E0) (toMask E1) (toMask E2) (toMask E3)

private lemma card_eq_length_of_nodup {v : ℕ} [NeZero v] (E : List ℕ) (X : Finset (ZMod v))
    (hnodup : E.Nodup) (hsub : ∀ a ∈ E, a < v) (hE : ∀ x : ZMod v, x.val ∈ E ↔ x ∈ X) :
    #X = E.length := by
  have hmap_nodup : (E.map (Nat.cast : ℕ → ZMod v)).Nodup := by
    refine List.Nodup.map_on ?_ hnodup
    intro a ha b hb heq
    have h1 := congrArg ZMod.val heq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hsub a ha),
      ZMod.val_natCast, Nat.mod_eq_of_lt (hsub b hb)] at h1
    exact h1
  have htoFinset : (E.map (Nat.cast : ℕ → ZMod v)).toFinset = X := by
    ext x
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← hE, ZMod.val_natCast, Nat.mod_eq_of_lt (hsub a ha)]
      exact ha
    · intro hx
      exact ⟨x.val, (hE x).mpr hx, ZMod.natCast_zmod_val x⟩
  conv_lhs => rw [← htoFinset]
  rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map]

private lemma addDiffCount_self_eq_card_filter {v : ℕ}
    (X : Finset (ZMod v)) (d : ZMod v) :
    Finset.addDiffCount X X d = #(X.filter fun a : ZMod v ↦ a - d ∈ X) := by
  rw [Finset.addDiffCount_eq_card_filter_sub]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    refine ⟨hp.1.1, ?_⟩
    have hb : p.1 - d = p.2 := by rw [← hp.2, sub_sub_self]
    rw [hb]
    exact hp.1.2
  · intro p₁ hp₁ p₂ hp₂ h1
    simp only [mem_filter, mem_product] at hp₁ hp₂
    ext
    · exact h1
    · have hb1 : p₁.1 - d = p₁.2 := by rw [← hp₁.2, sub_sub_self]
      have hb2 : p₂.1 - d = p₂.2 := by rw [← hp₂.2, sub_sub_self]
      rw [← hb1, ← hb2, h1]
  · intro a ha
    simp only [mem_filter] at ha
    refine ⟨(a, a - d), ?_, rfl⟩
    simp [mem_filter, mem_product, ha.1, ha.2]

private lemma popcount256_mask_eq_addDiffCount {v : ℕ} [NeZero v] (hv : v ≤ 256)
    (E : List ℕ) (X : Finset (ZMod v))
    (hnodup : E.Nodup) (hsub : ∀ a ∈ E, a < v) (hE : ∀ x : ZMod v, x.val ∈ E ↔ x ∈ X)
    {d : ℕ} (hd1 : 1 ≤ d) (hdv : d < v) :
    popcount256 (toMask E &&& rotMask (toMask E) v d) =
      Finset.addDiffCount X X (d : ZMod v) := by
  have hm_hi : ∀ i, v ≤ i → (toMask E).testBit i = false := by
    intro i hi
    rw [testBit_toMask, decide_eq_false_iff_not]
    exact fun hmem ↦ Nat.not_lt_of_ge hi (hsub i hmem)
  have hx_hi : ∀ i, v ≤ i → (toMask E &&& rotMask (toMask E) v d).testBit i = false := by
    intro i hi
    rw [Nat.testBit_and, hm_hi i hi, Bool.false_and]
  rw [popcount256_eq_range_filter hv hx_hi, addDiffCount_self_eq_card_filter]
  have hperm : ((List.range v).filter fun i ↦ decide (i ∈ E)).Perm E := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnodup]
    intro i
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub i h, h⟩⟩
  have hlen_eq :
      ((List.range v).filter fun i ↦ (toMask E &&& rotMask (toMask E) v d).testBit i).length =
        (E.filter fun a ↦ decide ((a + v - d) % v ∈ E)).length := by
    have hfilt : ((List.range v).filter fun i ↦ (toMask E &&& rotMask (toMask E) v d).testBit i) =
        ((List.range v).filter fun i ↦ decide (i ∈ E)).filter
          fun a ↦ decide ((a + v - d) % v ∈ E) := by
      rw [List.filter_filter]
      refine List.filter_congr fun i hi ↦ ?_
      have hiv : i < v := List.mem_range.mp hi
      rw [Nat.testBit_and, testBit_toMask, testBit_rotMask hm_hi hd1 hdv, testBit_toMask]
      simp [hiv, Bool.and_comm]
    rw [hfilt]
    exact (hperm.filter _).length_eq
  rw [hlen_eq]
  let F := E.filter fun a ↦ decide ((a + v - d) % v ∈ E)
  have hF_nodup : F.Nodup := hnodup.filter _
  have hF_map_nodup : (F.map (Nat.cast : ℕ → ZMod v)).Nodup := by
    refine List.Nodup.map_on ?_ hF_nodup
    intro a ha b hb heq
    have ha' := List.mem_of_mem_filter ha
    have hb' := List.mem_of_mem_filter hb
    have h1 := congrArg ZMod.val heq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hsub a ha'),
      ZMod.val_natCast, Nat.mod_eq_of_lt (hsub b hb')] at h1
    exact h1
  have hF_toFinset : (F.map (Nat.cast : ℕ → ZMod v)).toFinset =
      X.filter fun a : ZMod v ↦ a - (d : ZMod v) ∈ X := by
    ext x
    simp only [F, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_filter]
    constructor
    · rintro ⟨a, ⟨haE, hmodE⟩, rfl⟩
      have ha_lt : a < v := hsub a haE
      have haval : ((a : ZMod v).val) = a := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt]
      refine ⟨by rw [← hE, haval]; exact haE, ?_⟩
      have hsub_cast : (a : ZMod v) - (d : ZMod v) = ((a + v - d : ℕ) : ZMod v) := by
        have hle : d ≤ a + v := by omega
        rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [← hE, hsub_cast, ZMod.val_natCast]
      exact hmodE
    · rintro ⟨hxX, hsubX⟩
      refine ⟨x.val, ⟨(hE x).mpr hxX, ?_⟩, ZMod.natCast_zmod_val x⟩
      have hx_lt : x.val < v := ZMod.val_lt x
      have hsub_cast : ((x.val + v - d : ℕ) : ZMod v) = x - (d : ZMod v) := by
        have hle : d ≤ x.val + v := by omega
        rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
      have hmem := (hE (x - (d : ZMod v))).mpr hsubX
      rw [← hsub_cast, ZMod.val_natCast] at hmem
      exact hmem
  change F.length = _
  rw [← hF_toFinset, List.toFinset_card_of_nodup hF_map_nodup, List.length_map]

private lemma isGoethalsSeidelDiffFamily_of_checkGSDFNatList {v : ℕ} [NeZero v] (hv : v ≤ 256)
    {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset (ZMod v)}
    {E0 E1 E2 E3 : List ℕ}
    (hn0 : E0.Nodup) (hs0 : ∀ a ∈ E0, a < v) (hE0 : ∀ x : ZMod v, x.val ∈ E0 ↔ x ∈ X 0)
    (hn1 : E1.Nodup) (hs1 : ∀ a ∈ E1, a < v) (hE1 : ∀ x : ZMod v, x.val ∈ E1 ↔ x ∈ X 1)
    (hn2 : E2.Nodup) (hs2 : ∀ a ∈ E2, a < v) (hE2 : ∀ x : ZMod v, x.val ∈ E2 ↔ x ∈ X 2)
    (hn3 : E3.Nodup) (hs3 : ∀ a ∈ E3, a < v) (hE3 : ∀ x : ZMod v, x.val ∈ E3 ↔ x ∈ X 3)
    (h : checkGSDFNatList v k lam E0 E1 E2 E3 = true) :
    IsGoethalsSeidelDiffFamily v k lam X := by
  unfold checkGSDFNatList checkGSDFMasks at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hk0, hk1, hk2, hk3⟩, hsum⟩, hdiff⟩
  have hall := allRange8_sound _ 8 0 v hdiff
  refine ⟨⟨ZMod.card v, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [card_eq_length_of_nodup E0 (X 0) hn0 hs0 hE0, hk0]
    · rw [card_eq_length_of_nodup E1 (X 1) hn1 hs1 hE1, hk1]
    · rw [card_eq_length_of_nodup E2 (X 2) hn2 hs2 hE2, hk2]
    · rw [card_eq_length_of_nodup E3 (X 3) hn3 hs3 hE3, hk3]
  · intro d hd
    have hd_pos : 1 ≤ d.val := Nat.succ_le_of_lt
      (Nat.pos_of_ne_zero fun h0 ↦ hd ((ZMod.val_eq_zero d).mp h0))
    have hd_lt : d.val < v := ZMod.val_lt d
    have hd_256 : d.val < 2 ^ 8 := by omega
    have h1 := hall d.val hd_256 (by omega) (by omega)
    simp only [Nat.zero_add, beq_iff_eq] at h1
    simp only [Fin.sum_univ_four]
    rw [← ZMod.natCast_zmod_val d,
      ← popcount256_mask_eq_addDiffCount hv E0 (X 0) hn0 hs0 hE0 hd_pos hd_lt,
      ← popcount256_mask_eq_addDiffCount hv E1 (X 1) hn1 hs1 hE1 hd_pos hd_lt,
      ← popcount256_mask_eq_addDiffCount hv E2 (X 2) hn2 hs2 hE2 hd_pos hd_lt,
      ← popcount256_mask_eq_addDiffCount hv E3 (X 3) hn3 hs3 hE3 hd_pos hd_lt]
    exact h1
  · simp only [Fin.sum_univ_four]
    omega

private def checkNegClosedNat (v : ℕ) (E : List ℕ) : Bool :=
  E.all fun a ↦ E.contains ((v - a) % v)

private lemma isNegClosed_of_checkNegClosedNat {v : ℕ} [NeZero v]
    {E : List ℕ} {X : Finset (ZMod v)}
    (hE : ∀ x : ZMod v, x.val ∈ E ↔ x ∈ X)
    (h : checkNegClosedNat v E = true) :
    X.IsNegClosed := by
  rw [Finset.isNegClosed_iff]
  intro x hx
  unfold checkNegClosedNat at h
  simp only [List.all_eq_true, List.contains_iff_mem] at h
  have h1 := h x.val ((hE x).mpr hx)
  have hneg_val : (-x).val = (v - x.val) % v := by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have : NeZero x := ⟨hx0⟩
      rw [ZMod.val_neg_of_ne_zero,
        Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos v) (ZMod.val_pos.mpr hx0))]
  rw [← hneg_val] at h1
  exact (hE (-x)).mp h1

private lemma ne_of_elemsNat_ne {v : ℕ}
    {E1 E2 : List ℕ} {X1 X2 : Finset (ZMod v)}
    (hs1 : ∀ a ∈ E1, a < v)
    (hE1 : ∀ x : ZMod v, x.val ∈ E1 ↔ x ∈ X1)
    (hE2 : ∀ x : ZMod v, x.val ∈ E2 ↔ x ∈ X2)
    (hne : ∃ a ∈ E1, a ∉ E2) :
    X1 ≠ X2 := by
  rcases hne with ⟨a, ha1, ha2⟩
  have hval : ((a : ZMod v).val) = a := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hs1 a ha1)]
  intro heq
  apply ha2
  rw [← hval, hE2, ← heq, ← hE1, hval]
  exact ha1

end FastVerification

section Order508And764

/-- The order-`3` multiplier subgroup `H₁₂₇ = {1, 19, 107}` of `(ZMod 127)ˣ` (Section 2). -/
def H₁₂₇ : Finset (ZMod 127) :=
  finsetOfList (v := 127) [1, 19, 107]

/-- `H₁₂₇` is a subgroup of `(ZMod 127)ˣ`. -/
theorem isUnitSubgroupSet_H₁₂₇ : IsUnitSubgroupSet H₁₂₇ :=
  isUnitSubgroupSet_of_checkUnitSubgroup [1, 19, 107] (by decide)

private def reps127_1_1 : List ℕ :=
  [4, 5, 6, 9, 12, 15, 23, 24, 30, 33, 36, 39, 45, 52, 58, 59, 60, 64, 66]

private def reps127_1_2 : List ℕ :=
  [0, 4, 5, 6, 13, 15, 17, 26, 30, 32, 40, 46, 51, 53, 58, 59, 60, 64, 65, 66, 72]

private def reps127_1_4 : List ℕ :=
  [0, 2, 4, 8, 9, 12, 15, 23, 24, 26, 30, 33, 40, 46, 51, 52, 53, 65, 71]

private def elems127_1_1 : List ℕ :=
  [4, 5, 6, 7, 9, 12, 14, 15, 23, 24, 27, 28, 30, 31, 33, 35, 36, 39, 42, 44, 45, 47, 48, 49,
   52, 56, 58, 59, 60, 62, 64, 66, 70, 73, 74, 75, 76, 77, 81, 86, 90, 93, 95, 99, 101, 102,
   103, 105, 106, 109, 110, 111, 114, 116, 117, 119, 124]

private def elems127_1_2 : List ℕ :=
  [0, 4, 5, 6, 7, 13, 15, 17, 26, 27, 30, 31, 32, 35, 40, 41, 46, 47, 51, 53, 58, 59, 60, 62,
   64, 65, 66, 69, 70, 72, 73, 76, 77, 80, 81, 83, 84, 86, 89, 90, 92, 95, 96, 97, 98, 100,
   105, 110, 111, 112, 113, 114, 115, 117, 118, 120, 121, 122, 123, 124, 125]

private def elems127_1_4 : List ℕ :=
  [0, 2, 4, 8, 9, 12, 14, 15, 23, 24, 25, 26, 28, 30, 31, 33, 35, 38, 40, 44, 46, 47, 48, 51,
   52, 53, 56, 62, 65, 71, 74, 75, 76, 79, 80, 81, 83, 87, 89, 92, 94, 96, 97, 99, 101, 102,
   103, 104, 112, 113, 115, 118, 119, 123, 125]

private lemma orbitElems_127_1_1 : orbitElemsNat 127 [1, 19, 107] reps127_1_1 = elems127_1_1 := by
  decide

private lemma orbitElems_127_1_2 : orbitElemsNat 127 [1, 19, 107] reps127_1_2 = elems127_1_2 := by
  decide

private lemma orbitElems_127_1_4 : orbitElemsNat 127 [1, 19, 107] reps127_1_4 = elems127_1_4 := by
  decide

/-- First `(127; 57, 61, 61, 55; 107)` `(**s)` propus difference family in `ZMod 127`
(Section 2). -/
def pdf127_1 : Fin 4 → Finset (ZMod 127) :=
  let x1 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [4, 5, 6, 9, 12, 15, 23, 24, 30, 33, 36, 39, 45, 52, 58, 59, 60, 64, 66])
  let x2 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [0, 4, 5, 6, 13, 15, 17, 26, 30, 32, 40, 46, 51, 53, 58, 59, 60, 64, 65, 66, 72])
  let x4 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [0, 2, 4, 8, 9, 12, 15, 23, 24, 26, 30, 33, 40, 46, 51, 52, 53, 65, 71])
  ![x1, x2, x2, x4]

/-- `pdf127_1` is a `(127; 57, 61, 61, 55; 107)` Goethals–Seidel difference family. -/
theorem pdf127_1_gsdf : IsGoethalsSeidelDiffFamily 127 ![57, 61, 61, 55] 107 pdf127_1 := by
  have hn1 : elems127_1_1.Nodup := orbitElems_127_1_1 ▸ orbitElemsNat_nodup _ _ _
  have hs1 : ∀ a ∈ elems127_1_1, a < 127 := orbitElems_127_1_1 ▸ orbitElemsNat_lt _ _ _
  have he1 : ∀ x : ZMod 127, x.val ∈ elems127_1_1 ↔ x ∈ pdf127_1 0 :=
    orbitElems_127_1_1 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_1_1
  have hn2 : elems127_1_2.Nodup := orbitElems_127_1_2 ▸ orbitElemsNat_nodup _ _ _
  have hs2 : ∀ a ∈ elems127_1_2, a < 127 := orbitElems_127_1_2 ▸ orbitElemsNat_lt _ _ _
  have he2 : ∀ x : ZMod 127, x.val ∈ elems127_1_2 ↔ x ∈ pdf127_1 1 :=
    orbitElems_127_1_2 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_1_2
  have he3 : ∀ x : ZMod 127, x.val ∈ elems127_1_2 ↔ x ∈ pdf127_1 2 := he2
  have hn4 : elems127_1_4.Nodup := orbitElems_127_1_4 ▸ orbitElemsNat_nodup _ _ _
  have hs4 : ∀ a ∈ elems127_1_4, a < 127 := orbitElems_127_1_4 ▸ orbitElemsNat_lt _ _ _
  have he4 : ∀ x : ZMod 127, x.val ∈ elems127_1_4 ↔ x ∈ pdf127_1 3 :=
    orbitElems_127_1_4 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_1_4
  exact isGoethalsSeidelDiffFamily_of_checkGSDFNatList (by omega)
    hn1 hs1 he1 hn2 hs2 he2 hn2 hs2 he3 hn4 hs4 he4 (by decide)

/-- `pdf127_1` has symmetry symbol `(**s)`. -/
theorem pdf127_1_symm : HasSymmetrySymbol .any .any .symm pdf127_1 := by
  have he4 : ∀ x : ZMod 127, x.val ∈ elems127_1_4 ↔ x ∈ pdf127_1 3 :=
    orbitElems_127_1_4 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_1_4
  exact ⟨trivial, trivial, isNegClosed_of_checkNegClosedNat he4 (by decide)⟩

private def reps127_2_1 : List ℕ :=
  [1, 5, 6, 11, 13, 15, 16, 17, 20, 23, 24, 29, 32, 45, 46, 52, 58, 66, 71, 72]

private def reps127_2_2 : List ℕ :=
  [2, 4, 5, 11, 12, 15, 16, 18, 22, 23, 29, 33, 36, 39, 46, 51, 52, 53, 60, 71]

private def reps127_2_4 : List ℕ :=
  [6, 8, 17, 20, 22, 23, 30, 33, 36, 39, 45, 51, 58, 59, 60, 64, 66, 71]

private def elems127_2_1 : List ℕ :=
  [1, 5, 6, 7, 11, 13, 15, 16, 17, 19, 20, 23, 24, 27, 28, 29, 31, 32, 34, 41, 43, 45, 46, 48,
   50, 52, 55, 56, 58, 61, 66, 69, 71, 72, 75, 77, 79, 81, 82, 84, 86, 93, 95, 96, 98, 99, 100,
   103, 104, 107, 108, 110, 111, 112, 114, 116, 120, 121, 122, 126]

private def elems127_2_2 : List ℕ :=
  [2, 4, 5, 11, 12, 14, 15, 16, 18, 21, 22, 23, 27, 29, 31, 33, 34, 36, 37, 38, 39, 42, 43, 46,
   47, 48, 49, 50, 51, 52, 53, 55, 56, 60, 61, 68, 70, 71, 76, 79, 80, 81, 82, 83, 87, 88, 95,
   96, 99, 101, 102, 103, 104, 106, 109, 112, 118, 119, 123, 124]

private def elems127_2_4 : List ℕ :=
  [6, 7, 8, 17, 20, 22, 23, 25, 30, 33, 35, 36, 37, 39, 41, 42, 45, 48, 49, 51, 56, 58, 59, 60,
   62, 64, 66, 68, 69, 70, 71, 73, 77, 79, 80, 86, 90, 93, 94, 102, 104, 105, 106, 108, 109,
   110, 111, 114, 116, 117, 119, 123, 124, 126]

private lemma orbitElems_127_2_1 : orbitElemsNat 127 [1, 19, 107] reps127_2_1 = elems127_2_1 := by
  decide

private lemma orbitElems_127_2_2 : orbitElemsNat 127 [1, 19, 107] reps127_2_2 = elems127_2_2 := by
  decide

private lemma orbitElems_127_2_4 : orbitElemsNat 127 [1, 19, 107] reps127_2_4 = elems127_2_4 := by
  decide

/-- Second `(127; 60, 60, 60, 54; 107)` `(s**)` propus difference family in `ZMod 127`
(Section 2). -/
def pdf127_2 : Fin 4 → Finset (ZMod 127) :=
  let x1 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [1, 5, 6, 11, 13, 15, 16, 17, 20, 23, 24, 29, 32, 45, 46, 52, 58, 66, 71, 72])
  let x2 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [2, 4, 5, 11, 12, 15, 16, 18, 22, 23, 29, 33, 36, 39, 46, 51, 52, 53, 60, 71])
  let x4 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [6, 8, 17, 20, 22, 23, 30, 33, 36, 39, 45, 51, 58, 59, 60, 64, 66, 71])
  ![x1, x2, x2, x4]

/-- `pdf127_2` is a `(127; 60, 60, 60, 54; 107)` Goethals–Seidel difference family. -/
theorem pdf127_2_gsdf : IsGoethalsSeidelDiffFamily 127 ![60, 60, 60, 54] 107 pdf127_2 := by
  have hn1 : elems127_2_1.Nodup := orbitElems_127_2_1 ▸ orbitElemsNat_nodup _ _ _
  have hs1 : ∀ a ∈ elems127_2_1, a < 127 := orbitElems_127_2_1 ▸ orbitElemsNat_lt _ _ _
  have he1 : ∀ x : ZMod 127, x.val ∈ elems127_2_1 ↔ x ∈ pdf127_2 0 :=
    orbitElems_127_2_1 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_2_1
  have hn2 : elems127_2_2.Nodup := orbitElems_127_2_2 ▸ orbitElemsNat_nodup _ _ _
  have hs2 : ∀ a ∈ elems127_2_2, a < 127 := orbitElems_127_2_2 ▸ orbitElemsNat_lt _ _ _
  have he2 : ∀ x : ZMod 127, x.val ∈ elems127_2_2 ↔ x ∈ pdf127_2 1 :=
    orbitElems_127_2_2 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_2_2
  have he3 : ∀ x : ZMod 127, x.val ∈ elems127_2_2 ↔ x ∈ pdf127_2 2 := he2
  have hn4 : elems127_2_4.Nodup := orbitElems_127_2_4 ▸ orbitElemsNat_nodup _ _ _
  have hs4 : ∀ a ∈ elems127_2_4, a < 127 := orbitElems_127_2_4 ▸ orbitElemsNat_lt _ _ _
  have he4 : ∀ x : ZMod 127, x.val ∈ elems127_2_4 ↔ x ∈ pdf127_2 3 :=
    orbitElems_127_2_4 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_2_4
  exact isGoethalsSeidelDiffFamily_of_checkGSDFNatList (by omega)
    hn1 hs1 he1 hn2 hs2 he2 hn2 hs2 he3 hn4 hs4 he4 (by decide)

/-- `pdf127_2` has symmetry symbol `(s**)`. -/
theorem pdf127_2_symm : HasSymmetrySymbol .symm .any .any pdf127_2 := by
  have he1 : ∀ x : ZMod 127, x.val ∈ elems127_2_1 ↔ x ∈ pdf127_2 0 :=
    orbitElems_127_2_1 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_2_1
  exact ⟨isNegClosed_of_checkNegClosedNat he1 (by decide), trivial, trivial⟩

private def reps127_3_1 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 15, 17, 23, 24, 32, 33, 39, 46, 64, 65]

private def reps127_3_2 : List ℕ :=
  [2, 5, 9, 10, 12, 13, 15, 16, 17, 29, 33, 36, 39, 40, 45, 51, 53, 58, 60, 66]

private def reps127_3_4 : List ℕ :=
  [1, 5, 6, 10, 11, 13, 16, 17, 20, 23, 30, 32, 45, 58, 64, 65, 66, 71]

private def elems127_3_1 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 17, 19, 23, 24, 27, 28, 31, 32, 33, 34, 38, 39,
   41, 44, 46, 47, 48, 56, 57, 64, 65, 67, 69, 73, 74, 75, 76, 81, 82, 87, 92, 95, 96, 97, 100,
   101, 102, 106, 107, 109, 112, 114, 117, 119, 120, 121, 122]

private def elems127_3_2 : List ℕ :=
  [2, 5, 9, 10, 12, 13, 14, 15, 16, 17, 27, 29, 31, 33, 36, 38, 39, 40, 41, 42, 43, 44, 45, 49,
   50, 51, 53, 54, 55, 58, 60, 61, 63, 66, 69, 70, 74, 77, 80, 81, 83, 86, 87, 89, 93, 95, 101,
   102, 106, 109, 110, 111, 116, 118, 119, 120, 121, 123, 124, 125]

private def elems127_3_4 : List ℕ :=
  [1, 5, 6, 7, 10, 11, 13, 16, 17, 19, 20, 23, 27, 30, 32, 34, 35, 41, 45, 48, 50, 54, 56, 58,
   61, 62, 63, 64, 65, 66, 69, 71, 73, 77, 79, 82, 86, 92, 93, 95, 97, 100, 104, 107, 108, 110,
   111, 114, 116, 117, 120, 121, 122, 126]

private lemma orbitElems_127_3_1 : orbitElemsNat 127 [1, 19, 107] reps127_3_1 = elems127_3_1 := by
  decide

private lemma orbitElems_127_3_2 : orbitElemsNat 127 [1, 19, 107] reps127_3_2 = elems127_3_2 := by
  decide

private lemma orbitElems_127_3_4 : orbitElemsNat 127 [1, 19, 107] reps127_3_4 = elems127_3_4 := by
  decide

/-- Third `(127; 60, 60, 60, 54; 107)` `(**s)` propus difference family in `ZMod 127`
(Section 2). -/
def pdf127_3 : Fin 4 → Finset (ZMod 127) :=
  let x1 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 15, 17, 23, 24, 32, 33, 39, 46, 64, 65])
  let x2 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [2, 5, 9, 10, 12, 13, 15, 16, 17, 29, 33, 36, 39, 40, 45, 51, 53, 58, 60, 66])
  let x4 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [1, 5, 6, 10, 11, 13, 16, 17, 20, 23, 30, 32, 45, 58, 64, 65, 66, 71])
  ![x1, x2, x2, x4]

/-- `pdf127_3` is a `(127; 60, 60, 60, 54; 107)` Goethals–Seidel difference family. -/
theorem pdf127_3_gsdf : IsGoethalsSeidelDiffFamily 127 ![60, 60, 60, 54] 107 pdf127_3 := by
  have hn1 : elems127_3_1.Nodup := orbitElems_127_3_1 ▸ orbitElemsNat_nodup _ _ _
  have hs1 : ∀ a ∈ elems127_3_1, a < 127 := orbitElems_127_3_1 ▸ orbitElemsNat_lt _ _ _
  have he1 : ∀ x : ZMod 127, x.val ∈ elems127_3_1 ↔ x ∈ pdf127_3 0 :=
    orbitElems_127_3_1 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_3_1
  have hn2 : elems127_3_2.Nodup := orbitElems_127_3_2 ▸ orbitElemsNat_nodup _ _ _
  have hs2 : ∀ a ∈ elems127_3_2, a < 127 := orbitElems_127_3_2 ▸ orbitElemsNat_lt _ _ _
  have he2 : ∀ x : ZMod 127, x.val ∈ elems127_3_2 ↔ x ∈ pdf127_3 1 :=
    orbitElems_127_3_2 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_3_2
  have he3 : ∀ x : ZMod 127, x.val ∈ elems127_3_2 ↔ x ∈ pdf127_3 2 := he2
  have hn4 : elems127_3_4.Nodup := orbitElems_127_3_4 ▸ orbitElemsNat_nodup _ _ _
  have hs4 : ∀ a ∈ elems127_3_4, a < 127 := orbitElems_127_3_4 ▸ orbitElemsNat_lt _ _ _
  have he4 : ∀ x : ZMod 127, x.val ∈ elems127_3_4 ↔ x ∈ pdf127_3 3 :=
    orbitElems_127_3_4 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_3_4
  exact isGoethalsSeidelDiffFamily_of_checkGSDFNatList (by omega)
    hn1 hs1 he1 hn2 hs2 he2 hn2 hs2 he3 hn4 hs4 he4 (by decide)

/-- `pdf127_3` has symmetry symbol `(**s)`. -/
theorem pdf127_3_symm : HasSymmetrySymbol .any .any .symm pdf127_3 := by
  have he4 : ∀ x : ZMod 127, x.val ∈ elems127_3_4 ↔ x ∈ pdf127_3 3 :=
    orbitElems_127_3_4 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_3_4
  exact ⟨trivial, trivial, isNegClosed_of_checkNegClosedNat he4 (by decide)⟩

private def reps127_4_1 : List ℕ :=
  [0, 2, 3, 4, 5, 12, 13, 16, 17, 18, 20, 22, 29, 30, 46, 51, 53, 58, 59, 71]

private def reps127_4_2 : List ℕ :=
  [8, 9, 10, 16, 20, 22, 23, 24, 26, 29, 32, 36, 45, 46, 51, 52, 59, 60, 65, 78]

private def reps127_4_4 : List ℕ :=
  [0, 3, 5, 10, 11, 17, 18, 22, 24, 29, 32, 39, 45, 52, 58, 59, 60, 64, 72]

private def elems127_4_1 : List ℕ :=
  [0, 2, 3, 4, 5, 12, 13, 14, 16, 17, 18, 20, 21, 22, 27, 29, 30, 35, 37, 38, 41, 43, 46, 47,
   50, 51, 53, 55, 57, 58, 59, 61, 62, 67, 68, 69, 71, 76, 79, 80, 83, 86, 87, 88, 90, 95, 96,
   101, 104, 105, 108, 110, 112, 118, 120, 121, 123, 126]

private def elems127_4_2 : List ℕ :=
  [8, 9, 10, 16, 20, 22, 23, 24, 25, 26, 28, 29, 32, 36, 37, 42, 43, 44, 45, 46, 48, 49, 50, 51,
   52, 54, 55, 56, 59, 60, 61, 63, 65, 68, 70, 74, 75, 78, 80, 85, 90, 91, 92, 93, 94, 96, 97,
   99, 100, 103, 105, 108, 112, 113, 115, 116, 122, 123, 124, 126]

private def elems127_4_4 : List ℕ :=
  [0, 3, 5, 10, 11, 17, 18, 21, 22, 24, 27, 28, 29, 32, 34, 37, 39, 41, 43, 45, 52, 54, 55, 57,
   58, 59, 60, 63, 64, 67, 68, 69, 70, 72, 73, 75, 82, 84, 86, 88, 90, 93, 95, 98, 99, 100, 103,
   105, 106, 109, 110, 116, 117, 122, 124]

private lemma orbitElems_127_4_1 : orbitElemsNat 127 [1, 19, 107] reps127_4_1 = elems127_4_1 := by
  decide

private lemma orbitElems_127_4_2 : orbitElemsNat 127 [1, 19, 107] reps127_4_2 = elems127_4_2 := by
  decide

private lemma orbitElems_127_4_4 : orbitElemsNat 127 [1, 19, 107] reps127_4_4 = elems127_4_4 := by
  decide

/-- Fourth `(127; 58, 60, 60, 55; 106)` `(**s)` propus difference family in `ZMod 127`
(Section 2). -/
def pdf127_4 : Fin 4 → Finset (ZMod 127) :=
  let x1 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [0, 2, 3, 4, 5, 12, 13, 16, 17, 18, 20, 22, 29, 30, 46, 51, 53, 58, 59, 71])
  let x2 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [8, 9, 10, 16, 20, 22, 23, 24, 26, 29, 32, 36, 45, 46, 51, 52, 59, 60, 65, 78])
  let x4 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [0, 3, 5, 10, 11, 17, 18, 22, 24, 29, 32, 39, 45, 52, 58, 59, 60, 64, 72])
  ![x1, x2, x2, x4]

/-- `pdf127_4` is a `(127; 58, 60, 60, 55; 106)` Goethals–Seidel difference family. -/
theorem pdf127_4_gsdf : IsGoethalsSeidelDiffFamily 127 ![58, 60, 60, 55] 106 pdf127_4 := by
  have hn1 : elems127_4_1.Nodup := orbitElems_127_4_1 ▸ orbitElemsNat_nodup _ _ _
  have hs1 : ∀ a ∈ elems127_4_1, a < 127 := orbitElems_127_4_1 ▸ orbitElemsNat_lt _ _ _
  have he1 : ∀ x : ZMod 127, x.val ∈ elems127_4_1 ↔ x ∈ pdf127_4 0 :=
    orbitElems_127_4_1 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_4_1
  have hn2 : elems127_4_2.Nodup := orbitElems_127_4_2 ▸ orbitElemsNat_nodup _ _ _
  have hs2 : ∀ a ∈ elems127_4_2, a < 127 := orbitElems_127_4_2 ▸ orbitElemsNat_lt _ _ _
  have he2 : ∀ x : ZMod 127, x.val ∈ elems127_4_2 ↔ x ∈ pdf127_4 1 :=
    orbitElems_127_4_2 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_4_2
  have he3 : ∀ x : ZMod 127, x.val ∈ elems127_4_2 ↔ x ∈ pdf127_4 2 := he2
  have hn4 : elems127_4_4.Nodup := orbitElems_127_4_4 ▸ orbitElemsNat_nodup _ _ _
  have hs4 : ∀ a ∈ elems127_4_4, a < 127 := orbitElems_127_4_4 ▸ orbitElemsNat_lt _ _ _
  have he4 : ∀ x : ZMod 127, x.val ∈ elems127_4_4 ↔ x ∈ pdf127_4 3 :=
    orbitElems_127_4_4 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_4_4
  exact isGoethalsSeidelDiffFamily_of_checkGSDFNatList (by omega)
    hn1 hs1 he1 hn2 hs2 he2 hn2 hs2 he3 hn4 hs4 he4 (by decide)

/-- `pdf127_4` has symmetry symbol `(**s)`. -/
theorem pdf127_4_symm : HasSymmetrySymbol .any .any .symm pdf127_4 := by
  have he4 : ∀ x : ZMod 127, x.val ∈ elems127_4_4 ↔ x ∈ pdf127_4 3 :=
    orbitElems_127_4_4 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_4_4
  exact ⟨trivial, trivial, isNegClosed_of_checkNegClosedNat he4 (by decide)⟩

private def reps127_5_1 : List ℕ :=
  [2, 4, 6, 10, 12, 13, 15, 17, 23, 24, 26, 36, 40, 46, 51, 52, 58, 64, 71, 78]

private def reps127_5_2 : List ℕ :=
  [1, 2, 3, 4, 10, 16, 17, 18, 20, 23, 29, 30, 45, 51, 52, 58, 64, 66, 72]

private def reps127_5_4 : List ℕ :=
  [0, 2, 5, 8, 9, 10, 11, 13, 15, 17, 18, 30, 39, 40, 46, 53, 58, 60, 66, 78]

private def elems127_5_1 : List ℕ :=
  [2, 4, 6, 7, 10, 12, 13, 14, 15, 17, 23, 24, 26, 28, 31, 36, 38, 40, 41, 42, 46, 47, 48, 49,
   51, 52, 54, 56, 58, 63, 64, 69, 71, 73, 75, 76, 78, 79, 80, 81, 85, 86, 87, 89, 91, 96, 99,
   101, 103, 104, 110, 112, 113, 114, 115, 117, 120, 121, 123, 125]

private def elems127_5_2 : List ℕ :=
  [1, 2, 3, 4, 10, 16, 17, 18, 19, 20, 21, 23, 29, 30, 35, 38, 41, 43, 45, 47, 48, 50, 51, 52,
   54, 55, 56, 57, 58, 61, 62, 63, 64, 66, 67, 69, 72, 73, 76, 77, 80, 84, 86, 87, 88, 93, 98,
   99, 103, 107, 108, 110, 111, 116, 117, 123, 126]

private def elems127_5_4 : List ℕ :=
  [0, 2, 5, 8, 9, 10, 11, 13, 15, 17, 18, 21, 25, 27, 30, 31, 34, 35, 38, 39, 40, 41, 44, 46,
   53, 54, 58, 60, 62, 63, 66, 69, 70, 74, 77, 78, 81, 82, 83, 85, 86, 87, 88, 89, 91, 94, 95,
   96, 106, 109, 110, 111, 112, 118, 120, 121, 124, 125]

private lemma orbitElems_127_5_1 : orbitElemsNat 127 [1, 19, 107] reps127_5_1 = elems127_5_1 := by
  decide

private lemma orbitElems_127_5_2 : orbitElemsNat 127 [1, 19, 107] reps127_5_2 = elems127_5_2 := by
  decide

private lemma orbitElems_127_5_4 : orbitElemsNat 127 [1, 19, 107] reps127_5_4 = elems127_5_4 := by
  decide

/-- Fifth `(127; 60, 57, 57, 58; 105)` `(s**)` propus difference family in `ZMod 127`
(Section 2). -/
def pdf127_5 : Fin 4 → Finset (ZMod 127) :=
  let x1 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [2, 4, 6, 10, 12, 13, 15, 17, 23, 24, 26, 36, 40, 46, 51, 52, 58, 64, 71, 78])
  let x2 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [1, 2, 3, 4, 10, 16, 17, 18, 20, 23, 29, 30, 45, 51, 52, 58, 64, 66, 72])
  let x4 := orbitUnion H₁₂₇ (finsetOfList (v := 127)
    [0, 2, 5, 8, 9, 10, 11, 13, 15, 17, 18, 30, 39, 40, 46, 53, 58, 60, 66, 78])
  ![x1, x2, x2, x4]

/-- `pdf127_5` is a `(127; 60, 57, 57, 58; 105)` Goethals–Seidel difference family. -/
theorem pdf127_5_gsdf : IsGoethalsSeidelDiffFamily 127 ![60, 57, 57, 58] 105 pdf127_5 := by
  have hn1 : elems127_5_1.Nodup := orbitElems_127_5_1 ▸ orbitElemsNat_nodup _ _ _
  have hs1 : ∀ a ∈ elems127_5_1, a < 127 := orbitElems_127_5_1 ▸ orbitElemsNat_lt _ _ _
  have he1 : ∀ x : ZMod 127, x.val ∈ elems127_5_1 ↔ x ∈ pdf127_5 0 :=
    orbitElems_127_5_1 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_5_1
  have hn2 : elems127_5_2.Nodup := orbitElems_127_5_2 ▸ orbitElemsNat_nodup _ _ _
  have hs2 : ∀ a ∈ elems127_5_2, a < 127 := orbitElems_127_5_2 ▸ orbitElemsNat_lt _ _ _
  have he2 : ∀ x : ZMod 127, x.val ∈ elems127_5_2 ↔ x ∈ pdf127_5 1 :=
    orbitElems_127_5_2 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_5_2
  have he3 : ∀ x : ZMod 127, x.val ∈ elems127_5_2 ↔ x ∈ pdf127_5 2 := he2
  have hn4 : elems127_5_4.Nodup := orbitElems_127_5_4 ▸ orbitElemsNat_nodup _ _ _
  have hs4 : ∀ a ∈ elems127_5_4, a < 127 := orbitElems_127_5_4 ▸ orbitElemsNat_lt _ _ _
  have he4 : ∀ x : ZMod 127, x.val ∈ elems127_5_4 ↔ x ∈ pdf127_5 3 :=
    orbitElems_127_5_4 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_5_4
  exact isGoethalsSeidelDiffFamily_of_checkGSDFNatList (by omega)
    hn1 hs1 he1 hn2 hs2 he2 hn2 hs2 he3 hn4 hs4 he4 (by decide)

/-- `pdf127_5` has symmetry symbol `(s**)`. -/
theorem pdf127_5_symm : HasSymmetrySymbol .symm .any .any pdf127_5 := by
  have he1 : ∀ x : ZMod 127, x.val ∈ elems127_5_1 ↔ x ∈ pdf127_5 0 :=
    orbitElems_127_5_1 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_5_1
  exact ⟨isNegClosed_of_checkNegClosedNat he1 (by decide), trivial, trivial⟩

/-- The five explicit propus difference families in `ZMod 127` are pairwise distinct. -/
theorem pdf127_pairwise_ne :
    let families : Fin 5 → (Fin 4 → Finset (ZMod 127)) :=
      ![pdf127_1, pdf127_2, pdf127_3, pdf127_4, pdf127_5]
    ∀ i j : Fin 5, i ≠ j → families i ≠ families j := by
  have hs1 : ∀ a ∈ elems127_1_1, a < 127 := orbitElems_127_1_1 ▸ orbitElemsNat_lt _ _ _
  have he1 : ∀ x : ZMod 127, x.val ∈ elems127_1_1 ↔ x ∈ pdf127_1 0 :=
    orbitElems_127_1_1 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_1_1
  have hs2 : ∀ a ∈ elems127_2_1, a < 127 := orbitElems_127_2_1 ▸ orbitElemsNat_lt _ _ _
  have he2 : ∀ x : ZMod 127, x.val ∈ elems127_2_1 ↔ x ∈ pdf127_2 0 :=
    orbitElems_127_2_1 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_2_1
  have hs3 : ∀ a ∈ elems127_3_1, a < 127 := orbitElems_127_3_1 ▸ orbitElemsNat_lt _ _ _
  have he3 : ∀ x : ZMod 127, x.val ∈ elems127_3_1 ↔ x ∈ pdf127_3 0 :=
    orbitElems_127_3_1 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_3_1
  have hs4 : ∀ a ∈ elems127_4_1, a < 127 := orbitElems_127_4_1 ▸ orbitElemsNat_lt _ _ _
  have he4 : ∀ x : ZMod 127, x.val ∈ elems127_4_1 ↔ x ∈ pdf127_4 0 :=
    orbitElems_127_4_1 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_4_1
  have hs5 : ∀ a ∈ elems127_5_1, a < 127 := orbitElems_127_5_1 ▸ orbitElemsNat_lt _ _ _
  have he5 : ∀ x : ZMod 127, x.val ∈ elems127_5_1 ↔ x ∈ pdf127_5 0 :=
    orbitElems_127_5_1 ▸ mem_orbitElemsNat_iff [1, 19, 107] reps127_5_1
  have h12 : pdf127_1 ≠ pdf127_2 := fun h ↦
    ne_of_elemsNat_ne hs1 he1 he2 (by decide) (congrFun h 0)
  have h13 : pdf127_1 ≠ pdf127_3 := fun h ↦
    ne_of_elemsNat_ne hs1 he1 he3 (by decide) (congrFun h 0)
  have h14 : pdf127_1 ≠ pdf127_4 := fun h ↦
    ne_of_elemsNat_ne hs1 he1 he4 (by decide) (congrFun h 0)
  have h15 : pdf127_1 ≠ pdf127_5 := fun h ↦
    ne_of_elemsNat_ne hs1 he1 he5 (by decide) (congrFun h 0)
  have h23 : pdf127_2 ≠ pdf127_3 := fun h ↦
    ne_of_elemsNat_ne hs2 he2 he3 (by decide) (congrFun h 0)
  have h24 : pdf127_2 ≠ pdf127_4 := fun h ↦
    ne_of_elemsNat_ne hs2 he2 he4 (by decide) (congrFun h 0)
  have h25 : pdf127_2 ≠ pdf127_5 := fun h ↦
    ne_of_elemsNat_ne hs2 he2 he5 (by decide) (congrFun h 0)
  have h34 : pdf127_3 ≠ pdf127_4 := fun h ↦
    ne_of_elemsNat_ne hs3 he3 he4 (by decide) (congrFun h 0)
  have h35 : pdf127_3 ≠ pdf127_5 := fun h ↦
    ne_of_elemsNat_ne hs3 he3 he5 (by decide) (congrFun h 0)
  have h45 : pdf127_4 ≠ pdf127_5 := fun h ↦
    ne_of_elemsNat_ne hs4 he4 he5 (by decide) (congrFun h 0)
  intro families i j hij
  match i, j with
  | 0, 0 => exact absurd rfl hij
  | 0, 1 => exact h12
  | 0, 2 => exact h13
  | 0, 3 => exact h14
  | 0, 4 => exact h15
  | 1, 0 => exact h12.symm
  | 1, 1 => exact absurd rfl hij
  | 1, 2 => exact h23
  | 1, 3 => exact h24
  | 1, 4 => exact h25
  | 2, 0 => exact h13.symm
  | 2, 1 => exact h23.symm
  | 2, 2 => exact absurd rfl hij
  | 2, 3 => exact h34
  | 2, 4 => exact h35
  | 3, 0 => exact h14.symm
  | 3, 1 => exact h24.symm
  | 3, 2 => exact h34.symm
  | 3, 3 => exact absurd rfl hij
  | 3, 4 => exact h45
  | 4, 0 => exact h15.symm
  | 4, 1 => exact h25.symm
  | 4, 2 => exact h35.symm
  | 4, 3 => exact h45.symm
  | 4, 4 => exact absurd rfl hij

/-- Existence of a symmetric Hadamard matrix of order `4 * 127 = 508` (Section 2). -/
theorem exists_symmHadamard_508 :
    ∃ H : Matrix (Fin 4 × ZMod 127) (Fin 4 × ZMod 127) ℤ, H.IsHadamard ∧ H.IsSymm := by
  refine ⟨propusArray (fun i ↦ pmBlockMatrix (pdf127_2 i) ℤ), ?_⟩
  exact IsCanonicalPropusDiffFamily.isHadamard_and_isSymm_propusArray
    ⟨pdf127_2_gsdf, rfl, pdf127_2_symm.1⟩

/-- The order-`5` multiplier subgroup `H₁₉₁ = {1, 39, 49, 109, 184}` of `(ZMod 191)ˣ`
(Section 2). -/
def H₁₉₁ : Finset (ZMod 191) :=
  finsetOfList (v := 191) [1, 39, 49, 109, 184]

/-- `H₁₉₁` is a subgroup of `(ZMod 191)ˣ`. -/
theorem isUnitSubgroupSet_H₁₉₁ : IsUnitSubgroupSet H₁₉₁ :=
  isUnitSubgroupSet_of_checkUnitSubgroup [1, 39, 49, 109, 184] (by decide)

private def reps191_1 : List ℕ :=
  [0, 1, 3, 4, 7, 9, 16, 17, 18, 21, 22, 28, 31, 36, 57, 61, 62, 68, 112]

private def reps191_2 : List ℕ :=
  [1, 4, 14, 16, 18, 19, 22, 23, 28, 29, 31, 32, 34, 36, 38, 61, 62, 68]

private def reps191_4 : List ℕ :=
  [1, 2, 9, 11, 12, 17, 18, 22, 28, 29, 31, 32, 38, 41, 56, 61, 66]

private def elems191_1 : List ℕ :=
  [0, 1, 3, 4, 5, 7, 9, 16, 17, 18, 20, 21, 22, 25, 26, 28, 31, 35, 36, 37, 39, 44, 45, 49,
   51, 52, 54, 55, 57, 59, 61, 62, 63, 65, 67, 68, 69, 72, 73, 74, 79, 82, 85, 87, 90, 94, 97,
   101, 104, 106, 109, 112, 117, 118, 119, 122, 123, 124, 126, 128, 129, 130, 132, 134, 136,
   137, 139, 140, 142, 146, 147, 152, 154, 155, 156, 160, 163, 165, 166, 169, 170, 171, 173,
   174, 175, 182, 184, 186, 187, 188, 190]

private def elems191_2 : List ℕ :=
  [1, 4, 5, 14, 16, 18, 19, 20, 22, 23, 24, 25, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40,
   45, 49, 50, 51, 52, 54, 58, 61, 62, 63, 65, 67, 68, 73, 77, 79, 84, 85, 87, 93, 94, 97, 102,
   104, 105, 106, 109, 113, 116, 118, 123, 124, 126, 129, 130, 131, 132, 133, 137, 138, 139,
   143, 144, 145, 146, 154, 155, 156, 158, 161, 163, 164, 165, 167, 168, 169, 172, 173, 176,
   179, 180, 182, 184, 186, 187, 189]

private def elems191_4 : List ℕ :=
  [1, 2, 9, 11, 12, 15, 17, 18, 22, 26, 27, 28, 29, 31, 32, 35, 37, 38, 39, 40, 41, 47, 49, 50,
   52, 53, 56, 59, 61, 63, 65, 66, 69, 70, 71, 72, 76, 78, 83, 84, 86, 87, 90, 91, 94, 95, 98,
   99, 102, 105, 106, 107, 109, 111, 114, 116, 118, 123, 124, 127, 128, 129, 131, 132, 134, 137,
   143, 145, 146, 155, 157, 158, 160, 162, 165, 176, 177, 178, 179, 181, 182, 183, 184, 186, 187]

private lemma orbitElems_191_1 :
    orbitElemsNat 191 [1, 39, 49, 109, 184] reps191_1 = elems191_1 := by
  decide

private lemma orbitElems_191_2 :
    orbitElemsNat 191 [1, 39, 49, 109, 184] reps191_2 = elems191_2 := by
  decide

private lemma orbitElems_191_4 :
    orbitElemsNat 191 [1, 39, 49, 109, 184] reps191_4 = elems191_4 := by
  decide

/-- The `(191; 91, 90, 90, 85; 165)` `(s**)` propus difference family in `ZMod 191`
(Section 2). -/
def pdf191 : Fin 4 → Finset (ZMod 191) :=
  let x1 := orbitUnion H₁₉₁ (finsetOfList (v := 191)
    [0, 1, 3, 4, 7, 9, 16, 17, 18, 21, 22, 28, 31, 36, 57, 61, 62, 68, 112])
  let x2 := orbitUnion H₁₉₁ (finsetOfList (v := 191)
    [1, 4, 14, 16, 18, 19, 22, 23, 28, 29, 31, 32, 34, 36, 38, 61, 62, 68])
  let x4 := orbitUnion H₁₉₁ (finsetOfList (v := 191)
    [1, 2, 9, 11, 12, 17, 18, 22, 28, 29, 31, 32, 38, 41, 56, 61, 66])
  ![x1, x2, x2, x4]

/-- `pdf191` is a `(191; 91, 90, 90, 85; 165)` Goethals–Seidel difference family. -/
theorem pdf191_gsdf : IsGoethalsSeidelDiffFamily 191 ![91, 90, 90, 85] 165 pdf191 := by
  have hn1 : elems191_1.Nodup := orbitElems_191_1 ▸ orbitElemsNat_nodup _ _ _
  have hs1 : ∀ a ∈ elems191_1, a < 191 := orbitElems_191_1 ▸ orbitElemsNat_lt _ _ _
  have he1 : ∀ x : ZMod 191, x.val ∈ elems191_1 ↔ x ∈ pdf191 0 :=
    orbitElems_191_1 ▸ mem_orbitElemsNat_iff [1, 39, 49, 109, 184] reps191_1
  have hn2 : elems191_2.Nodup := orbitElems_191_2 ▸ orbitElemsNat_nodup _ _ _
  have hs2 : ∀ a ∈ elems191_2, a < 191 := orbitElems_191_2 ▸ orbitElemsNat_lt _ _ _
  have he2 : ∀ x : ZMod 191, x.val ∈ elems191_2 ↔ x ∈ pdf191 1 :=
    orbitElems_191_2 ▸ mem_orbitElemsNat_iff [1, 39, 49, 109, 184] reps191_2
  have he3 : ∀ x : ZMod 191, x.val ∈ elems191_2 ↔ x ∈ pdf191 2 := he2
  have hn4 : elems191_4.Nodup := orbitElems_191_4 ▸ orbitElemsNat_nodup _ _ _
  have hs4 : ∀ a ∈ elems191_4, a < 191 := orbitElems_191_4 ▸ orbitElemsNat_lt _ _ _
  have he4 : ∀ x : ZMod 191, x.val ∈ elems191_4 ↔ x ∈ pdf191 3 :=
    orbitElems_191_4 ▸ mem_orbitElemsNat_iff [1, 39, 49, 109, 184] reps191_4
  exact isGoethalsSeidelDiffFamily_of_checkGSDFNatList (by omega)
    hn1 hs1 he1 hn2 hs2 he2 hn2 hs2 he3 hn4 hs4 he4 (by decide)

/-- `pdf191` has symmetry symbol `(s**)`. -/
theorem pdf191_symm : HasSymmetrySymbol .symm .any .any pdf191 := by
  have he1 : ∀ x : ZMod 191, x.val ∈ elems191_1 ↔ x ∈ pdf191 0 :=
    orbitElems_191_1 ▸ mem_orbitElemsNat_iff [1, 39, 49, 109, 184] reps191_1
  exact ⟨isNegClosed_of_checkNegClosedNat he1 (by decide), trivial, trivial⟩

/-- Existence of a symmetric Hadamard matrix of order `4 * 191 = 764` (Section 2). -/
theorem exists_symmHadamard_764 :
    ∃ H : Matrix (Fin 4 × ZMod 191) (Fin 4 × ZMod 191) ℤ, H.IsHadamard ∧ H.IsSymm := by
  refine ⟨propusArray (fun i ↦ pmBlockMatrix (pdf191 i) ℤ), ?_⟩
  exact IsCanonicalPropusDiffFamily.isHadamard_and_isSymm_propusArray
    ⟨pdf191_gsdf, rfl, pdf191_symm.1⟩

end Order508And764

end

end Papers.arxiv_2101_05429
