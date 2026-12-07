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
# Section 4: Propus Difference Families for Orders `v = 61` and `v = 63`

This module formalizes the Section 4 constructions and Conjecture 1 verification for `v = 61`
and `v = 63` from Dragomir Ž. Đoković, *"Some new symmetric Hadamard matrices"*
(`arXiv:2101.05429v2`) under standard Lean axioms:

- `H₆₁_₁`, `H₆₁_₂`: the multiplier subgroups `{1, 13, 47}` (order `3`) and `{1, 9, 20, 34, 58}`
  (order `5`) in `(ZMod 61)ˣ`, verified via `IsUnitSubgroupSet`.
- All `11` explicit propus difference families (PDFs) for `v = 61` across the `6` normalized
  parameter sets, including the Turyn `(sss)` family and XXSW `(k*s)` family for
  `(61; 30, 25, 25, 30; 49)`, multiplier subgroup invariances, and the dual `(**s)` family for
  `(61; 25, 30, 30, 25; 49)` obtained via `swap03`.
- `H₆₃_₁`, `H₆₃_₂`: the multiplier subgroups `{1, 4, 16}` and `{1, 25, 58}` (each of order `3`) in
  `(ZMod 63)ˣ`, verified via `IsUnitSubgroupSet`.
- All `11` explicit PDFs for `v = 63` across the `6` normalized parameter sets, including the
  `H₆₃_₂`-invariant Turyn `(sss)` family for `(63; 31, 26, 26, 30; 50)` and all `H₆₃_₁`- and
  `H₆₃_₂`-invariant families.
- `propusExistenceConjectureAt_61`, `propusExistenceConjectureAt_63`: exhaustive parameter
  classification and verification of Conjecture 1 at `v = 61` and `v = 63`.
-/

open Finset

namespace Papers.arxiv_2101_05429

@[expose] public section

/-- Convert a list of natural numbers into a `Finset (ZMod v)`. -/
def listToZMod {v : ℕ} (L : List ℕ) : Finset (ZMod v) :=
  L.toFinset.image (Nat.cast : ℕ → ZMod v)

section VerificationHelpers

private lemma reconstructSymm_eq {v : ℕ} (k : ℕ) (X' : Finset (ZMod v)) :
    reconstructSymm k X' =
      if Even k then X' ∪ X'.image Neg.neg else insert 0 (X' ∪ X'.image Neg.neg) := rfl

private lemma halfRange_eq (v : ℕ) :
    halfRange v = (Finset.Icc 1 (v / 2)).image (Nat.cast : ℕ → ZMod v) := rfl

private lemma reconstructSkew_eq (v : ℕ) (X' : Finset (ZMod v)) :
    reconstructSkew v X' = X' ∪ (halfRange v \ X').image Neg.neg := rfl

private lemma orbitUnion_eq {v : ℕ} (H Y : Finset (ZMod v)) :
    orbitUnion H Y = (H ×ˢ Y).image fun p ↦ p.1 * p.2 := rfl

private lemma checkGSDFZMod_eq (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ)
    (X : Fin 4 → Finset (ZMod v)) :
    checkGSDFZMod v k lam X =
      (decide (#(X 0) = k 0 ∧ #(X 1) = k 1 ∧ #(X 2) = k 2 ∧ #(X 3) = k 3) &&
       decide (k 0 + k 1 + k 2 + k 3 = lam + v) &&
       let h0 := diffCountsArr v (X 0)
       let h1 := diffCountsArr v (X 1)
       let h2 := diffCountsArr v (X 2)
       let h3 := diffCountsArr v (X 3)
       (List.range (v - 1)).all fun i ↦
         let d := i + 1
         h0[d]! + h1[d]! + h2[d]! + h3[d]! == lam) := rfl

private lemma hasSymmetrySymbol_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s1 s2 s4 : BlockSymmetryType) (X : Fin 4 → Finset G) :
    HasSymmetrySymbol s1 s2 s4 X = (s1.Holds (X 0) ∧ s2.Holds (X 1) ∧ s4.Holds (X 3)) := rfl

private lemma blockSymmetryType_holds_symm_eq {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (X : Finset G) :
    BlockSymmetryType.symm.Holds X = X.IsNegClosed := rfl

private lemma blockSymmetryType_holds_skew_eq {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (X : Finset G) :
    BlockSymmetryType.skew.Holds X = IsSkewSubset X := rfl

private lemma vec4_zero {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_one {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_two {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_three {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
private lemma vec4_mk0 {α : Type*} (a b c d : α) (h : 0 < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨0, h⟩ = a := rfl
private lemma vec4_mk1 {α : Type*} (a b c d : α) (h : 1 < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨1, h⟩ = b := rfl
private lemma vec4_mk2 {α : Type*} (a b c d : α) (h : 2 < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨2, h⟩ = c := rfl
private lemma vec4_mk3 {α : Type*} (a b c d : α) (h : 3 < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨3, h⟩ = d := rfl

private lemma mem_finsetOfList_iff {v : ℕ} (L : List ℕ) (x : ZMod v) :
    x ∈ listToZMod L ↔ ∃ a ∈ L, (a : ZMod v) = x := by
  simp [listToZMod]

private def modBitmask (v : ℕ) (L : List ℕ) : ℕ :=
  L.foldl (fun m a ↦ m ||| (1 <<< (a % v))) 0

private lemma modBitmask_testBit_preserve (v d : ℕ) :
    ∀ (M : List ℕ) (m : ℕ), m.testBit d = true →
      (M.foldl (fun m' x ↦ m' ||| (1 <<< (x % v))) m).testBit d = true
  | [], _, hm => hm
  | x :: xs, m, hm => by
    simp only [List.foldl_cons]
    apply modBitmask_testBit_preserve v d xs
    rw [Nat.testBit_or, hm, Bool.true_or]

private lemma modBitmask_testBit_of_mem (v : ℕ) :
    ∀ (M : List ℕ) (m : ℕ) (a : ℕ), a ∈ M →
      (M.foldl (fun m' x ↦ m' ||| (1 <<< (x % v))) m).testBit (a % v) = true
  | [], _, _, ha => by cases ha
  | x :: xs, m, a, ha => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · apply modBitmask_testBit_preserve v (a % v) xs
      rw [Nat.testBit_or, Bool.or_eq_true]
      right
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul,
        Nat.div_self (Nat.two_pow_pos _)]
    · exact modBitmask_testBit_of_mem v xs _ a hxs

private lemma modBitmask_mem_bit (v : ℕ) (L : List ℕ) (a : ℕ) (ha : a ∈ L) (d : ℕ)
    (hd : a % v = d) : ((modBitmask v L >>> d) &&& 1) = 1 := by
  subst hd
  have htb := modBitmask_testBit_of_mem v L 0 a ha
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, decide_eq_true_eq] at htb
  rw [Nat.and_one_is_mod]
  exact htb

private lemma modBitmask_testBit_imp (v d : ℕ) :
    ∀ (M : List ℕ) (m : ℕ),
      (M.foldl (fun m' a ↦ m' ||| (1 <<< (a % v))) m).testBit d = true →
      m.testBit d = true ∨ ∃ a ∈ M, a % v = d
  | [], _, h => Or.inl h
  | a :: as, m, h => by
    simp only [List.foldl_cons] at h
    rcases modBitmask_testBit_imp v d as _ h with hstep | hex
    · rw [Nat.testBit_or, Bool.or_eq_true] at hstep
      rcases hstep with hm | hbit
      · exact Or.inl hm
      · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at hbit
        by_cases hda : a % v = d
        · exact Or.inr ⟨a, List.mem_cons_self, hda⟩
        · exfalso
          rcases Nat.lt_or_gt_of_ne hda with hlt | hgt
          · have hdiv : 2 ^ (a % v) / 2 ^ d = 0 :=
              Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hlt)
            rw [hdiv] at hbit
            simp at hbit
          · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
            rw [hk, show d + k + 1 = d + (k + 1) by omega, Nat.pow_add,
              Nat.mul_div_cancel_left _ (Nat.two_pow_pos d), Nat.pow_succ,
              Nat.mul_mod_left] at hbit
            simp at hbit
    · rcases hex with ⟨b, hb, hbd⟩
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hbd⟩

private lemma modBitmask_bit_imp (v : ℕ) (L : List ℕ) (d : ℕ)
    (h : ((modBitmask v L >>> d) &&& 1 == 1) = true) : ∃ a ∈ L, a % v = d := by
  rw [beq_iff_eq] at h
  have htb : (modBitmask v L).testBit d = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at *
    exact decide_eq_true h
  rcases modBitmask_testBit_imp v d L 0 htb with h0 | hex
  · simp at h0
  · exact hex

private def isModSubset (v : ℕ) (L₁ L₂ : List ℕ) : Bool :=
  let mask := modBitmask v L₂
  L₁.all fun a ↦ ((mask >>> (a % v)) &&& 1) == 1

private lemma isModSubset_imp {v : ℕ} {L₁ L₂ : List ℕ}
    (h : isModSubset v L₁ L₂ = true) :
    ∀ a ∈ L₁, ∃ b ∈ L₂, a % v = b % v := by
  unfold isModSubset at h
  simp only [List.all_eq_true] at h
  intro a ha
  rcases modBitmask_bit_imp v L₂ (a % v) (h a ha) with ⟨b, hb, hba⟩
  exact ⟨b, hb, hba.symm⟩

private lemma finsetOfList_eq_of_mod_mem (v : ℕ) (L₁ L₂ : List ℕ)
    (h12 : isModSubset v L₁ L₂ = true)
    (h21 : isModSubset v L₂ L₁ = true) :
    listToZMod (v := v) L₁ = listToZMod (v := v) L₂ := by
  have h12' := isModSubset_imp h12
  have h21' := isModSubset_imp h21
  have hcast_eq : ∀ x y : ℕ, x % v = y % v → (x : ZMod v) = (y : ZMod v) := by
    intro x y h
    rw [← ZMod.natCast_mod x v, ← ZMod.natCast_mod y v, h]
  ext x
  simp only [mem_finsetOfList_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases h12' a ha with ⟨b, hb, hab⟩
    exact ⟨b, hb, (hcast_eq a b hab).symm⟩
  · rintro ⟨b, hb, rfl⟩
    rcases h21' b hb with ⟨a, ha, hba⟩
    exact ⟨a, ha, (hcast_eq b a hba).symm⟩

private lemma reconstructSymm_isNegClosed {v : ℕ} (k : ℕ) (X' : Finset (ZMod v)) :
    (reconstructSymm k X').IsNegClosed := by
  rw [Finset.isNegClosed_iff]
  intro x hx
  by_cases hk : Even k
  · simp only [reconstructSymm_eq, hk, ↓reduceIte, mem_union, mem_image] at hx ⊢
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl (by simpa using hy)
  · simp only [reconstructSymm_eq, hk, ↓reduceIte, mem_insert, mem_union, mem_image] at hx ⊢
    rcases hx with rfl | hx | ⟨y, hy, rfl⟩
    · exact Or.inl neg_zero
    · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
    · exact Or.inr (Or.inl (by simpa using hy))

private def symmList (v k : ℕ) (L : List ℕ) : List ℕ :=
  let negL := L.map fun a ↦ (v - a % v) % v
  if Even k then L ++ negL else 0 :: (L ++ negL)

private lemma natCast_negMod {v : ℕ} [NeZero v] (a : ℕ) :
    (((v - a % v) % v : ℕ) : ZMod v) = -(a : ZMod v) := by
  have hpos : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
  have hlt : a % v < v := Nat.mod_lt a hpos
  have hsub : ((v - a % v : ℕ) : ZMod v) = (v : ZMod v) - ((a % v : ℕ) : ZMod v) :=
    Nat.cast_sub (le_of_lt hlt)
  rw [ZMod.natCast_mod, hsub, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

private lemma reconstructSymm_finsetOfList {v : ℕ} [NeZero v] (k : ℕ) (L : List ℕ) :
    reconstructSymm k (listToZMod (v := v) L) = listToZMod (v := v) (symmList v k L) := by
  ext x
  by_cases hk : Even k
  · simp only [reconstructSymm_eq, symmList, listToZMod, hk, ↓reduceIte, mem_union, mem_image,
      List.mem_toFinset, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨y, ⟨a, ha, rfl⟩, rfl⟩)
      · exact ⟨a, Or.inl ha, rfl⟩
      · exact ⟨(v - a % v) % v, Or.inr ⟨a, ha, rfl⟩, natCast_negMod a⟩
    · rintro ⟨b, hb | ⟨a, ha, rfl⟩, rfl⟩
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr ⟨(a : ZMod v), ⟨a, ha, rfl⟩, (natCast_negMod a).symm⟩
  · simp only [reconstructSymm_eq, symmList, listToZMod, hk, ↓reduceIte, mem_insert, mem_union,
      mem_image, List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_map]
    constructor
    · rintro (rfl | ⟨a, ha, rfl⟩ | ⟨y, ⟨a, ha, rfl⟩, rfl⟩)
      · exact ⟨0, Or.inl rfl, Nat.cast_zero⟩
      · exact ⟨a, Or.inr (Or.inl ha), rfl⟩
      · exact ⟨(v - a % v) % v, Or.inr (Or.inr ⟨a, ha, rfl⟩), natCast_negMod a⟩
    · rintro ⟨b, rfl | hb | ⟨a, ha, rfl⟩, rfl⟩
      · exact Or.inl Nat.cast_zero
      · exact Or.inr (Or.inl ⟨b, hb, rfl⟩)
      · exact Or.inr (Or.inr ⟨(a : ZMod v), ⟨a, ha, rfl⟩, (natCast_negMod a).symm⟩)

private def skewList (v : ℕ) (L : List ℕ) : List ℕ :=
  let half := (List.range (v / 2)).map (· + 1)
  let comp := half.filter fun a ↦ !(L.any fun b ↦ decide (b % v = a % v))
  L ++ comp.map fun a ↦ (v - a % v) % v

private lemma reconstructSkew_finsetOfList {v : ℕ} [NeZero v] (L : List ℕ) :
    reconstructSkew v (listToZMod (v := v) L) = listToZMod (v := v) (skewList v L) := by
  ext x
  simp only [reconstructSkew_eq, skewList, listToZMod, halfRange_eq, mem_union, mem_image,
    mem_sdiff, Finset.mem_Icc, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_range, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨y, ⟨⟨a, ⟨ha1, ha2⟩, rfl⟩, hnot⟩, rfl⟩)
    · exact ⟨a, Or.inl ha, rfl⟩
    · refine ⟨(v - a % v) % v, Or.inr ⟨a, ⟨⟨a - 1, by omega, by omega⟩, ?_⟩, rfl⟩,
        natCast_negMod a⟩
      intro b hb heq
      apply hnot
      refine ⟨b, hb, ?_⟩
      have hcast := congrArg (Nat.cast : ℕ → ZMod v) heq
      simpa [ZMod.natCast_mod] using hcast
  · rintro ⟨b, hb | ⟨a, ⟨⟨m, hm, rfl⟩, hnot⟩, rfl⟩, rfl⟩
    · exact Or.inl ⟨b, hb, rfl⟩
    · refine Or.inr ⟨((m + 1 : ℕ) : ZMod v), ⟨⟨m + 1, ⟨by omega, by omega⟩, rfl⟩, ?_⟩,
        (natCast_negMod (m + 1)).symm⟩
      rintro ⟨c, hc, hceq⟩
      apply hnot c hc
      have hval := congrArg ZMod.val hceq
      have hm1 : m + 1 < v := by omega
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm1] at hval
      exact hval.trans (Nat.mod_eq_of_lt hm1).symm

private lemma isSkewSubset_finsetOfList (v : ℕ) [NeZero v] (L : List ℕ)
    (h0 : (L.all fun a ↦ decide (a % v ≠ 0)) = true)
    (hdisj : (L.all fun a ↦ L.all fun b ↦ decide ((a + b) % v ≠ 0)) = true)
    (hcov : (let mask := modBitmask v L
      (List.range (v - 1)).all fun i ↦
        let d := i + 1
        (((mask >>> d) &&& 1) == 1) || (((mask >>> ((v - d) % v)) &&& 1) == 1)) = true) :
    IsSkewSubset (listToZMod (v := v) L) := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h0 hdisj hcov
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_finsetOfList_iff]
    rintro ⟨a, ha, ha0⟩
    have hval := congrArg ZMod.val ha0
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    exact h0 a ha hval
  · rw [disjoint_left]
    intro x hx hnx
    rw [mem_finsetOfList_iff] at hx
    rcases mem_image.mp hnx with ⟨y, hy, rfl⟩
    rw [mem_finsetOfList_iff] at hy
    rcases hx with ⟨b, hb, hbeq⟩
    rcases hy with ⟨a, ha, rfl⟩
    have hsum0 : ((a + b : ℕ) : ZMod v) = 0 := by
      rw [Nat.cast_add, hbeq, add_neg_cancel]
    have hval := congrArg ZMod.val hsum0
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    exact hdisj a ha b hb hval
  · ext x
    simp only [mem_union, mem_image, mem_singleton, mem_univ, iff_true, mem_finsetOfList_iff]
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    · left
      have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h)
      have hx_lt : x.val < v := ZMod.val_lt x
      have hcase := hcov (x.val - 1) (by omega)
      have hd_eq : x.val - 1 + 1 = x.val := Nat.sub_add_cancel hx_pos
      rw [hd_eq] at hcase
      rcases hcase with hmem | hneg
      · rcases modBitmask_bit_imp v L x.val hmem with ⟨a, ha, hav⟩
        left
        refine ⟨a, ha, ?_⟩
        rw [← ZMod.natCast_mod a v, hav, ZMod.natCast_zmod_val]
      · rcases modBitmask_bit_imp v L ((v - x.val) % v) hneg with ⟨a, ha, hav⟩
        right
        refine ⟨(a : ZMod v), ⟨a, ha, rfl⟩, ?_⟩
        have hcast : (a : ZMod v) = (((v - x.val) % v : ℕ) : ZMod v) := by
          rw [← ZMod.natCast_mod a v, hav]
        rw [hcast, ZMod.natCast_mod, Nat.cast_sub (le_of_lt hx_lt), ZMod.natCast_self, zero_sub,
          ZMod.natCast_zmod_val, neg_neg]

private lemma isUnitSubgroupSet_finsetOfList (v : ℕ) (L : List ℕ)
    (h1 : (L.any fun a ↦ decide (a % v = 1 % v)) = true)
    (hinv : (L.all fun a ↦ L.any fun b ↦ decide ((a * b) % v = 1 % v)) = true)
    (hmul : (L.all fun a ↦ L.all fun b ↦ L.any fun c ↦ decide ((a * b) % v = c % v)) = true) :
    IsUnitSubgroupSet (listToZMod (v := v) L) := by
  simp only [List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h1 hinv hmul
  have hcast_eq : ∀ x y : ℕ, x % v = y % v → (x : ZMod v) = (y : ZMod v) := by
    intro x y h
    rw [← ZMod.natCast_mod x v, ← ZMod.natCast_mod y v, h]
  refine ⟨?_, ?_, ?_⟩
  · rcases h1 with ⟨a, ha, ha1⟩
    rw [mem_finsetOfList_iff]
    exact ⟨a, ha, by simpa using hcast_eq a 1 ha1⟩
  · intro h hh
    rw [mem_finsetOfList_iff] at hh
    rcases hh with ⟨a, ha, rfl⟩
    rcases hinv a ha with ⟨b, hb, hab⟩
    have hmul1 : (a : ZMod v) * (b : ZMod v) = 1 := by
      rw [← Nat.cast_mul]
      simpa using hcast_eq (a * b) 1 hab
    exact ⟨⟨(a : ZMod v), (b : ZMod v), hmul1, by rw [mul_comm, hmul1]⟩, rfl⟩
  · intro x hx y hy
    rw [mem_finsetOfList_iff] at hx hy ⊢
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    rcases hmul a ha b hb with ⟨c, hc, habc⟩
    refine ⟨c, hc, ?_⟩
    rw [← Nat.cast_mul]
    exact (hcast_eq (a * b) c habc).symm

private lemma orbitUnion_finsetOfList_eq_self (v : ℕ) (LH LX : List ℕ)
    (h1 : (LH.any fun a ↦ decide (a % v = 1 % v)) = true)
    (hclosed : (let mask := modBitmask v LX
      LH.all fun a ↦ LX.all fun x ↦ ((mask >>> ((a * x) % v)) &&& 1) == 1) = true) :
    orbitUnion (listToZMod (v := v) LH) (listToZMod (v := v) LX) = listToZMod LX := by
  simp only [List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h1 hclosed
  have hcast_eq : ∀ x y : ℕ, x % v = y % v → (x : ZMod v) = (y : ZMod v) := by
    intro x y h
    rw [← ZMod.natCast_mod x v, ← ZMod.natCast_mod y v, h]
  ext z
  simp only [orbitUnion_eq, mem_image, mem_product, mem_finsetOfList_iff]
  constructor
  · rintro ⟨⟨h, x⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
    rcases modBitmask_bit_imp v LX ((a * b) % v) (hclosed a ha b hb) with ⟨c, hc, habc⟩
    refine ⟨c, hc, ?_⟩
    rw [← Nat.cast_mul]
    exact (hcast_eq (a * b) c habc.symm).symm
  · rintro ⟨b, hb, rfl⟩
    rcases h1 with ⟨a, ha, ha1⟩
    have ha_one : (a : ZMod v) = 1 := by simpa using hcast_eq a 1 ha1
    exact ⟨((a : ZMod v), (b : ZMod v)), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, by rw [ha_one, one_mul]⟩

private lemma orbitUnion_reconstructSymm_finsetOfList (v : ℕ) [NeZero v] (k : ℕ)
    (LH LX' : List ℕ)
    (h1 : (LH.any fun a ↦ decide (a % v = 1 % v)) = true)
    (hclosed : (let sym := symmList v k LX'
      let mask := modBitmask v sym
      LH.all fun a ↦ sym.all fun x ↦ ((mask >>> ((a * x) % v)) &&& 1) == 1) = true) :
    orbitUnion (listToZMod (v := v) LH) (reconstructSymm k (listToZMod (v := v) LX')) =
      reconstructSymm k (listToZMod (v := v) LX') := by
  rw [reconstructSymm_finsetOfList (v := v)]
  exact orbitUnion_finsetOfList_eq_self v LH (symmList v k LX') h1 hclosed

private def diffCountAt (v mask : ℕ) (L : List ℕ) (d : ℕ) : ℕ :=
  L.foldl (fun acc b ↦ acc + ((mask >>> ((b + d) % v)) &&& 1)) 0

private def isSortedLt : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSortedLt (b :: rest)

private def checkGSDFList (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) (L0 L1 L2 L3 : List ℕ) : Bool :=
  isSortedLt L0 && isSortedLt L1 && isSortedLt L2 && isSortedLt L3 &&
  (L0.all fun a ↦ decide (a < v)) && (L1.all fun a ↦ decide (a < v)) &&
  (L2.all fun a ↦ decide (a < v)) && (L3.all fun a ↦ decide (a < v)) &&
  decide (L0.length = k 0 ∧ L1.length = k 1 ∧ L2.length = k 2 ∧ L3.length = k 3) &&
  decide (k 0 + k 1 + k 2 + k 3 = lam + v) &&
  let m0 := modBitmask v L0
  let m1 := modBitmask v L1
  let m2 := modBitmask v L2
  let m3 := modBitmask v L3
  (List.range (v - 1)).all fun i ↦
    let d := i + 1
    diffCountAt v m0 L0 d + diffCountAt v m1 L1 d +
      diffCountAt v m2 L2 d + diffCountAt v m3 L3 d == lam

private lemma isSortedLt_imp_pairwise {L : List ℕ} (h : isSortedLt L = true) :
    L.Pairwise (· < ·) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    cases tl with
    | nil => exact List.pairwise_singleton _ _
    | cons b rest =>
      simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpair := ih h.2
      rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, hpair⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp hpair).1 x hx')

private lemma card_finsetOfList_of_sorted {v : ℕ} {L : List ℕ}
    (hsort : L.Pairwise (· < ·)) (hlt : ∀ a ∈ L, a < v) :
    #(listToZMod (v := v) L) = L.length := by
  have hnodup : (L.map (Nat.cast : ℕ → ZMod v)).Nodup := by
    refine List.Nodup.map_on ?_ (List.Pairwise.nodup hsort)
    intro a ha b hb heq
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a ha), ZMod.val_natCast,
      Nat.mod_eq_of_lt (hlt b hb)] at hval
  have htoFinset : listToZMod (v := v) L = (L.map (Nat.cast : ℕ → ZMod v)).toFinset := by
    ext x
    simp [listToZMod]
  rw [htoFinset, List.toFinset_card_of_nodup hnodup, List.length_map]

private lemma diffCountAt_eq_diffCountsArr {v : ℕ} [NeZero v] {L : List ℕ}
    (hsort : L.Pairwise (· < ·)) (hlt : ∀ a ∈ L, a < v) {d : ℕ} (hd : d < v) :
    diffCountAt v (modBitmask v L) L d = (diffCountsArr v (listToZMod (v := v) L))[d]! := by
  let dz : ZMod v := (d : ZMod v)
  have hdz_val : dz.val = d := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd]
  rw [← hdz_val, diffCountsArr_getElem_eq_addDiffCount, Finset.addDiffCount_eq_card_filter_sub]
  set X : Finset (ZMod v) := listToZMod (v := v) L
  have hbij : #((X ×ˢ X).filter fun p : ZMod v × ZMod v ↦ p.1 - p.2 = dz) =
      #(X.filter fun b : ZMod v ↦ b + dz ∈ X) := by
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_filter]
      refine ⟨hp.1.2, ?_⟩
      have hsub : p.1 = p.2 + dz := by rw [sub_eq_iff_eq_add.mp hp.2, add_comm]
      rw [← hsub]
      exact hp.1.1
    · intro p hp q hq heq
      rw [Finset.mem_filter] at hp hq
      have hp1 : p.1 = p.2 + dz := by rw [sub_eq_iff_eq_add.mp hp.2, add_comm]
      have hq1 : q.1 = q.2 + dz := by rw [sub_eq_iff_eq_add.mp hq.2, add_comm]
      ext
      · rw [hp1, hq1, heq]
      · exact heq
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨(b + dz, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hb.2, hb.1⟩, add_sub_cancel_left b dz⟩, rfl⟩
  rw [hbij]
  have htoFinset : X = (L.map (Nat.cast : ℕ → ZMod v)).toFinset := by
    ext x
    simp [X, listToZMod]
  have hfilt_eq : X.filter (fun b : ZMod v ↦ b + dz ∈ X) =
      ((L.filter fun b : ℕ ↦ decide ((b : ZMod v) + dz ∈ X)).map
        (Nat.cast : ℕ → ZMod v)).toFinset := by
    ext y
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq, htoFinset]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h2⟩
      exact ⟨a, ⟨ha, h2⟩, rfl⟩
    · rintro ⟨a, ⟨ha, h2⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, h2⟩
  have hnodup_filt : ((L.filter fun b : ℕ ↦ decide ((b : ZMod v) + dz ∈ X)).map
      (Nat.cast : ℕ → ZMod v)).Nodup := by
    refine List.Nodup.map_on ?_ (List.Pairwise.nodup (hsort.filter _))
    intro a ha b hb heq
    rw [List.mem_filter] at ha hb
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a ha.1), ZMod.val_natCast,
      Nat.mod_eq_of_lt (hlt b hb.1)] at hval
  have hcard_filt : #(X.filter fun b : ZMod v ↦ b + dz ∈ X) =
      (L.filter fun b : ℕ ↦ decide ((b : ZMod v) + dz ∈ X)).length := by
    rw [hfilt_eq, List.toFinset_card_of_nodup hnodup_filt, List.length_map]
  rw [hcard_filt]
  have hfold : ∀ (M : List ℕ) (init : ℕ),
      M.foldl (fun acc b ↦ acc + ((modBitmask v L >>> ((b + d) % v)) &&& 1)) init =
        init + (M.filter fun b : ℕ ↦ decide ((b : ZMod v) + dz ∈ X)).length := by
    intro M
    induction M with
    | nil => intro init; simp
    | cons b bs ih =>
      intro init
      simp only [List.foldl_cons, List.filter_cons]
      rw [ih]
      have hbit_iff : (((modBitmask v L >>> ((b + d) % v)) &&& 1) = 1) ↔
          ((b : ZMod v) + dz ∈ X) := by
        constructor
        · intro h1
          rcases modBitmask_bit_imp v L ((b + d) % v) (beq_iff_eq.mpr h1) with ⟨a, ha, had⟩
          rw [mem_finsetOfList_iff]
          refine ⟨a, ha, ?_⟩
          have hcast : ((a : ℕ) : ZMod v) = (((b + d : ℕ)) : ZMod v) := by
            rw [← ZMod.natCast_mod a v, ← ZMod.natCast_mod (b + d) v, had]
          simpa [dz, Nat.cast_add] using hcast
        · intro hmem
          rw [mem_finsetOfList_iff] at hmem
          rcases hmem with ⟨a, ha, haeq⟩
          have hcast : ((a : ℕ) : ZMod v) = (((b + d : ℕ)) : ZMod v) := by
            simpa [dz, Nat.cast_add] using haeq
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_natCast, ZMod.val_natCast] at hval
          exact modBitmask_mem_bit v L a ha ((b + d) % v) hval
      by_cases hmem : (b : ZMod v) + dz ∈ X
      · have h1 : ((modBitmask v L >>> ((b + d) % v)) &&& 1) = 1 := hbit_iff.mpr hmem
        simp only [h1, hmem, decide_true, ↓reduceIte, List.length_cons]
        omega
      · have hne1 : ((modBitmask v L >>> ((b + d) % v)) &&& 1) ≠ 1 := fun h ↦ hmem (hbit_iff.mp h)
        have hle1 : ((modBitmask v L >>> ((b + d) % v)) &&& 1) ≤ 1 := by
          rw [Nat.and_one_is_mod]
          exact Nat.lt_succ_iff.mp
            (Nat.mod_lt (modBitmask v L >>> ((b + d) % v)) (by decide : 0 < 2))
        have h0 : ((modBitmask v L >>> ((b + d) % v)) &&& 1) = 0 := by omega
        simp only [h0, hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
  rw [hdz_val]
  dsimp only [diffCountAt]
  exact (hfold L 0).trans (zero_add _)

private lemma isGoethalsSeidelDiffFamily_of_checkGSDFList (v : ℕ) [NeZero v]
    {k : Fin 4 → ℕ} {lam : ℕ} {L0 L1 L2 L3 : List ℕ}
    (h : checkGSDFList v k lam L0 L1 L2 L3 = true) :
    IsGoethalsSeidelDiffFamily v k lam
      ![listToZMod (v := v) L0, listToZMod (v := v) L1,
        listToZMod (v := v) L2, listToZMod (v := v) L3] := by
  unfold checkGSDFList at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hlt0⟩, hlt1⟩, hlt2⟩, hlt3⟩,
    hlen0, hlen1, hlen2, hlen3⟩, hsum⟩, harr⟩
  have hp0 := isSortedLt_imp_pairwise hs0
  have hp1 := isSortedLt_imp_pairwise hs1
  have hp2 := isSortedLt_imp_pairwise hs2
  have hp3 := isSortedLt_imp_pairwise hs3
  refine isGoethalsSeidelDiffFamily_of_checkGSDFZMod ?_
  rw [checkGSDFZMod_eq]
  simp only [vec4_zero, vec4_one, vec4_two, vec4_three,
    card_finsetOfList_of_sorted (v := v) hp0 hlt0, card_finsetOfList_of_sorted (v := v) hp1 hlt1,
    card_finsetOfList_of_sorted (v := v) hp2 hlt2, card_finsetOfList_of_sorted (v := v) hp3 hlt3,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨⟨⟨hlen0, hlen1, hlen2, hlen3⟩, hsum⟩, fun i hi ↦ ?_⟩
  have hpos : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
  have hd : i + 1 < v := by omega
  have h1 := harr i hi
  rw [diffCountAt_eq_diffCountsArr (v := v) hp0 hlt0 hd,
    diffCountAt_eq_diffCountsArr (v := v) hp1 hlt1 hd,
    diffCountAt_eq_diffCountsArr (v := v) hp2 hlt2 hd,
    diffCountAt_eq_diffCountsArr (v := v) hp3 hlt3 hd] at h1
  exact h1

private lemma verify_pdf_sxx (v : ℕ) [NeZero v] {k0 k1 k3 lam : ℕ}
    {X1' L0 L1 L3 : List ℕ}
    (hchk : checkGSDFList v ![k0, k1, k1, k3] lam L0 L1 L1 L3 = true)
    (hs1 : isModSubset v (symmList v k0 X1') L0 = true)
    (hs2 : isModSubset v L0 (symmList v k0 X1') = true) :
    let X : Fin 4 → Finset (ZMod v) :=
      ![reconstructSymm k0 (listToZMod (v := v) X1'), listToZMod (v := v) L1,
        listToZMod (v := v) L1, listToZMod (v := v) L3]
    IsGoethalsSeidelDiffFamily v ![k0, k1, k1, k3] lam X ∧
      X 1 = X 2 ∧ HasSymmetrySymbol .symm .any .any X := by
  dsimp only
  have hgs : IsGoethalsSeidelDiffFamily v ![k0, k1, k1, k3] lam
      ![reconstructSymm k0 (listToZMod (v := v) X1'), listToZMod (v := v) L1,
        listToZMod (v := v) L1, listToZMod (v := v) L3] := by
    have h1 := isGoethalsSeidelDiffFamily_of_checkGSDFList v hchk
    convert h1 using 1
    funext i; fin_cases i
    · dsimp only [vec4_zero]
      rw [reconstructSymm_finsetOfList (v := v)]
      exact finsetOfList_eq_of_mod_mem v _ _ hs1 hs2
    · rfl
    · rfl
    · rfl
  refine ⟨hgs, rfl, ?_⟩
  rw [hasSymmetrySymbol_eq, blockSymmetryType_holds_symm_eq]
  exact ⟨reconstructSymm_isNegClosed _ _, trivial, trivial⟩

private lemma verify_pdf_xxs (v : ℕ) [NeZero v] {k0 k1 k3 lam : ℕ}
    {L0 L1 X4' L3 : List ℕ}
    (hchk : checkGSDFList v ![k0, k1, k1, k3] lam L0 L1 L1 L3 = true)
    (hs1 : isModSubset v (symmList v k3 X4') L3 = true)
    (hs2 : isModSubset v L3 (symmList v k3 X4') = true) :
    let X : Fin 4 → Finset (ZMod v) :=
      ![listToZMod (v := v) L0, listToZMod (v := v) L1, listToZMod (v := v) L1,
        reconstructSymm k3 (listToZMod (v := v) X4')]
    IsGoethalsSeidelDiffFamily v ![k0, k1, k1, k3] lam X ∧
      X 1 = X 2 ∧ HasSymmetrySymbol .any .any .symm X := by
  dsimp only
  have hgs : IsGoethalsSeidelDiffFamily v ![k0, k1, k1, k3] lam
      ![listToZMod (v := v) L0, listToZMod (v := v) L1, listToZMod (v := v) L1,
        reconstructSymm k3 (listToZMod (v := v) X4')] := by
    have h1 := isGoethalsSeidelDiffFamily_of_checkGSDFList v hchk
    convert h1 using 1
    funext i; fin_cases i
    · rfl
    · rfl
    · rfl
    · dsimp only [vec4_three]
      rw [reconstructSymm_finsetOfList (v := v)]
      exact finsetOfList_eq_of_mod_mem v _ _ hs1 hs2
  refine ⟨hgs, rfl, ?_⟩
  rw [hasSymmetrySymbol_eq, blockSymmetryType_holds_symm_eq]
  exact ⟨trivial, trivial, reconstructSymm_isNegClosed _ _⟩

private lemma verify_pdf_sxx_inv (v : ℕ) [NeZero v] {k0 k1 k3 lam : ℕ}
    {LH X1' L0 L1 L3 : List ℕ}
    (hchk : checkGSDFList v ![k0, k1, k1, k3] lam L0 L1 L1 L3 = true)
    (hs1 : isModSubset v (symmList v k0 X1') L0 = true)
    (hs2 : isModSubset v L0 (symmList v k0 X1') = true)
    (h1 : (LH.any fun a ↦ decide (a % v = 1 % v)) = true)
    (hc0 : (let sym := symmList v k0 X1'; let mask := modBitmask v sym
      LH.all fun a ↦ sym.all fun x ↦ ((mask >>> ((a * x) % v)) &&& 1) == 1) = true)
    (hc1 : (let mask := modBitmask v L1
      LH.all fun a ↦ L1.all fun x ↦ ((mask >>> ((a * x) % v)) &&& 1) == 1) = true)
    (hc3 : (let mask := modBitmask v L3
      LH.all fun a ↦ L3.all fun x ↦ ((mask >>> ((a * x) % v)) &&& 1) == 1) = true) :
    let X : Fin 4 → Finset (ZMod v) :=
      ![reconstructSymm k0 (listToZMod X1'), listToZMod L1, listToZMod L1, listToZMod L3]
    IsGoethalsSeidelDiffFamily v ![k0, k1, k1, k3] lam X ∧
      X 1 = X 2 ∧ HasSymmetrySymbol .symm .any .any X ∧
      ∀ i : Fin 4, orbitUnion (listToZMod (v := v) LH) (X i) = X i := by
  have hv := verify_pdf_sxx v (L0 := L0) hchk hs1 hs2
  refine ⟨hv.1, hv.2.1, hv.2.2, fun i ↦ ?_⟩
  fin_cases i
  · exact orbitUnion_reconstructSymm_finsetOfList v k0 LH X1' h1 hc0
  · exact orbitUnion_finsetOfList_eq_self v LH L1 h1 hc1
  · exact orbitUnion_finsetOfList_eq_self v LH L1 h1 hc1
  · exact orbitUnion_finsetOfList_eq_self v LH L3 h1 hc3

private lemma verify_pdf_xxs_inv (v : ℕ) [NeZero v] {k0 k1 k3 lam : ℕ}
    {LH L0 L1 X4' L3 : List ℕ}
    (hchk : checkGSDFList v ![k0, k1, k1, k3] lam L0 L1 L1 L3 = true)
    (hs1 : isModSubset v (symmList v k3 X4') L3 = true)
    (hs2 : isModSubset v L3 (symmList v k3 X4') = true)
    (h1 : (LH.any fun a ↦ decide (a % v = 1 % v)) = true)
    (hc0 : (let mask := modBitmask v L0
      LH.all fun a ↦ L0.all fun x ↦ ((mask >>> ((a * x) % v)) &&& 1) == 1) = true)
    (hc1 : (let mask := modBitmask v L1
      LH.all fun a ↦ L1.all fun x ↦ ((mask >>> ((a * x) % v)) &&& 1) == 1) = true)
    (hc3 : (let sym := symmList v k3 X4'; let mask := modBitmask v sym
      LH.all fun a ↦ sym.all fun x ↦ ((mask >>> ((a * x) % v)) &&& 1) == 1) = true) :
    let X : Fin 4 → Finset (ZMod v) :=
      ![listToZMod L0, listToZMod L1, listToZMod L1, reconstructSymm k3 (listToZMod X4')]
    IsGoethalsSeidelDiffFamily v ![k0, k1, k1, k3] lam X ∧
      X 1 = X 2 ∧ HasSymmetrySymbol .any .any .symm X ∧
      ∀ i : Fin 4, orbitUnion (listToZMod (v := v) LH) (X i) = X i := by
  have hv := verify_pdf_xxs v (L3 := L3) hchk hs1 hs2
  refine ⟨hv.1, hv.2.1, hv.2.2, fun i ↦ ?_⟩
  fin_cases i
  · exact orbitUnion_finsetOfList_eq_self v LH L0 h1 hc0
  · exact orbitUnion_finsetOfList_eq_self v LH L1 h1 hc1
  · exact orbitUnion_finsetOfList_eq_self v LH L1 h1 hc1
  · exact orbitUnion_reconstructSymm_finsetOfList v k3 LH X4' h1 hc3

end VerificationHelpers

section Order61

/-- Multiplier subgroup `H₁ = {1, 13, 47}` of order `3` in `(ZMod 61)ˣ` (Section 4). -/
def H₆₁_₁ : Finset (ZMod 61) :=
  listToZMod [1, 13, 47]

/-- Multiplier subgroup `H₂ = {1, 9, 20, 34, 58}` of order `5` in `(ZMod 61)ˣ` (Section 4). -/
def H₆₁_₂ : Finset (ZMod 61) :=
  listToZMod [1, 9, 20, 34, 58]

/-- `H₆₁_₁` is a unit subgroup of `ZMod 61`. -/
theorem H₆₁_₁_isUnitSubgroupSet : IsUnitSubgroupSet H₆₁_₁ :=
  isUnitSubgroupSet_finsetOfList 61 [1, 13, 47] (by decide) (by decide) (by decide)

/-- `H₆₁_₂` is a unit subgroup of `ZMod 61`. -/
theorem H₆₁_₂_isUnitSubgroupSet : IsUnitSubgroupSet H₆₁_₂ :=
  isUnitSubgroupSet_finsetOfList 61 [1, 9, 20, 34, 58] (by decide) (by decide) (by decide)

/-- Explicit PDF `(61; 30, 29, 29, 23; 50)` of symmetry type `(s**)` (Section 4). -/
def pdf_61_30_29_29_23_sxx : Fin 4 → Finset (ZMod 61) :=
  let x1 := reconstructSymm 30
    (listToZMod [2, 3, 8, 10, 11, 13, 14, 16, 18, 20, 22, 23, 24, 28, 30])
  let x2 := listToZMod [0, 1, 2, 4, 9, 10, 11, 13, 18, 19, 22, 24, 26, 27, 37, 38, 39, 40,
    42, 43, 44, 48, 49, 51, 52, 55, 56, 58, 59]
  let x4 := listToZMod [0, 6, 7, 8, 11, 12, 14, 16, 17, 23, 26, 30, 31, 33, 34, 35, 37, 38,
    40, 43, 45, 49, 50]
  ![x1, x2, x2, x4]

/-- Verification of `pdf_61_30_29_29_23_sxx`. -/
theorem pdf_61_30_29_29_23_sxx_spec :
    IsGoethalsSeidelDiffFamily 61 ![30, 29, 29, 23] 50 pdf_61_30_29_29_23_sxx ∧
      pdf_61_30_29_29_23_sxx 1 = pdf_61_30_29_29_23_sxx 2 ∧
      HasSymmetrySymbol .symm .any .any pdf_61_30_29_29_23_sxx :=
  verify_pdf_sxx 61
    (L0 := [2, 3, 8, 10, 11, 13, 14, 16, 18, 20, 22, 23, 24, 28, 30, 31, 33, 37, 38, 39, 41,
      43, 45, 47, 48, 50, 51, 53, 58, 59]) (by decide) (by decide) (by decide)

/-- Explicit PDF `(61; 30, 29, 29, 23; 50)` of symmetry type `(**s)` (Section 4). -/
def pdf_61_30_29_29_23_xxs : Fin 4 → Finset (ZMod 61) :=
  let x1 := listToZMod [1, 2, 5, 6, 7, 8, 11, 12, 14, 15, 19, 20, 21, 22, 24, 27, 28, 30, 31,
    32, 38, 39, 40, 41, 43, 45, 46, 55, 58, 60]
  let x2 := listToZMod [0, 2, 4, 8, 9, 10, 13, 14, 17, 18, 20, 23, 24, 25, 26, 27, 32, 37, 38,
    44, 45, 47, 49, 53, 55, 56, 58, 59, 60]
  let x4 := reconstructSymm 23 (listToZMod [2, 10, 13, 15, 17, 18, 19, 21, 22, 26, 29])
  ![x1, x2, x2, x4]

/-- Verification of `pdf_61_30_29_29_23_xxs`. -/
theorem pdf_61_30_29_29_23_xxs_spec :
    IsGoethalsSeidelDiffFamily 61 ![30, 29, 29, 23] 50 pdf_61_30_29_29_23_xxs ∧
      pdf_61_30_29_29_23_xxs 1 = pdf_61_30_29_29_23_xxs 2 ∧
      HasSymmetrySymbol .any .any .symm pdf_61_30_29_29_23_xxs :=
  verify_pdf_xxs 61
    (L3 := [0, 2, 10, 13, 15, 17, 18, 19, 21, 22, 26, 29, 32, 35, 39, 40, 42, 43, 44, 46, 48,
      51, 59]) (by decide) (by decide) (by decide)

/-- Explicit `H₆₁_₂`-invariant PDF `(61; 30, 26, 26, 26; 47)` of symmetry type `(s**)`
(Section 4). -/
def pdf_61_30_26_26_26_sxx : Fin 4 → Finset (ZMod 61) :=
  let x1 := reconstructSymm 30
    (listToZMod [1, 3, 4, 5, 9, 12, 13, 14, 15, 16, 19, 20, 22, 25, 27])
  let x2 := listToZMod [0, 1, 6, 8, 9, 11, 12, 20, 21, 25, 26, 28, 30, 32, 34, 37, 38, 42,
    43, 44, 47, 51, 54, 57, 58, 59]
  let x4 := listToZMod [0, 3, 5, 6, 21, 23, 24, 26, 27, 30, 32, 33, 39, 41, 43, 44, 45, 46,
    48, 50, 51, 52, 53, 54, 59, 60]
  ![x1, x2, x2, x4]

/-- Verification of `pdf_61_30_26_26_26_sxx`, including `H₆₁_₂`-invariance of all blocks. -/
theorem pdf_61_30_26_26_26_sxx_spec :
    IsGoethalsSeidelDiffFamily 61 ![30, 26, 26, 26] 47 pdf_61_30_26_26_26_sxx ∧
      pdf_61_30_26_26_26_sxx 1 = pdf_61_30_26_26_26_sxx 2 ∧
      HasSymmetrySymbol .symm .any .any pdf_61_30_26_26_26_sxx ∧
      ∀ i : Fin 4, orbitUnion H₆₁_₂ (pdf_61_30_26_26_26_sxx i) = pdf_61_30_26_26_26_sxx i :=
  verify_pdf_sxx_inv 61
    (L0 := [1, 3, 4, 5, 9, 12, 13, 14, 15, 16, 19, 20, 22, 25, 27, 34, 36, 39, 41, 42, 45, 46,
      47, 48, 49, 52, 56, 57, 58, 60])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit PDF `(61; 30, 26, 26, 26; 47)` of symmetry type `(**s)` (Section 4). -/
def pdf_61_30_26_26_26_xxs : Fin 4 → Finset (ZMod 61) :=
  let x1 := listToZMod [0, 2, 4, 5, 6, 8, 9, 10, 12, 18, 19, 21, 22, 23, 25, 26, 27, 28, 30,
    32, 34, 36, 37, 42, 49, 55, 56, 57, 58, 59]
  let x2 := listToZMod [0, 2, 5, 8, 9, 10, 15, 18, 24, 27, 28, 31, 33, 35, 38, 39, 44, 45, 46,
    47, 49, 50, 51, 52, 59, 60]
  let x4 := reconstructSymm 26 (listToZMod [2, 3, 6, 9, 11, 14, 18, 19, 21, 23, 24, 25, 29])
  ![x1, x2, x2, x4]

/-- Verification of `pdf_61_30_26_26_26_xxs`. -/
theorem pdf_61_30_26_26_26_xxs_spec :
    IsGoethalsSeidelDiffFamily 61 ![30, 26, 26, 26] 47 pdf_61_30_26_26_26_xxs ∧
      pdf_61_30_26_26_26_xxs 1 = pdf_61_30_26_26_26_xxs 2 ∧
      HasSymmetrySymbol .any .any .symm pdf_61_30_26_26_26_xxs :=
  verify_pdf_xxs 61
    (L3 := [2, 3, 6, 9, 11, 14, 18, 19, 21, 23, 24, 25, 29, 32, 36, 37, 38, 40, 42, 43, 47, 50,
      52, 55, 58, 59]) (by decide) (by decide) (by decide)

/-- Explicit Turyn-series PDF `(61; 30, 25, 25, 30; 49)` of symmetry type `(sss)` (Section 4),
simultaneously providing both `(s**)` and `(**s)` symmetry symbols. -/
def pdf_61_30_25_25_30_sss : Fin 4 → Finset (ZMod 61) :=
  let x1 := reconstructSymm 30
    (listToZMod [1, 2, 6, 8, 9, 12, 13, 14, 15, 16, 17, 19, 24, 25, 28])
  let x2 := reconstructSymm 25 (listToZMod [1, 5, 6, 8, 10, 11, 12, 14, 20, 24, 27, 29])
  let x4 := reconstructSymm 30
    (listToZMod [3, 4, 5, 7, 10, 11, 18, 20, 21, 22, 23, 26, 27, 29, 30])
  ![x1, x2, x2, x4]

/-- Verification of `pdf_61_30_25_25_30_sss`. -/
theorem pdf_61_30_25_25_30_sss_spec :
    IsGoethalsSeidelDiffFamily 61 ![30, 25, 25, 30] 49 pdf_61_30_25_25_30_sss ∧
      pdf_61_30_25_25_30_sss 1 = pdf_61_30_25_25_30_sss 2 ∧
      HasSymmetrySymbol .symm .symm .symm pdf_61_30_25_25_30_sss := by
  have hgs : IsGoethalsSeidelDiffFamily 61 ![30, 25, 25, 30] 49 pdf_61_30_25_25_30_sss := by
    have h1 := isGoethalsSeidelDiffFamily_of_checkGSDFList 61 (k := ![30, 25, 25, 30])
      (lam := 49)
      (L0 := [1, 2, 6, 8, 9, 12, 13, 14, 15, 16, 17, 19, 24, 25, 28, 33, 36, 37, 42, 44, 45, 46,
        47, 48, 49, 52, 53, 55, 59, 60])
      (L1 := [0, 1, 5, 6, 8, 10, 11, 12, 14, 20, 24, 27, 29, 32, 34, 37, 41, 47, 49, 50, 51, 53,
        55, 56, 60])
      (L2 := [0, 1, 5, 6, 8, 10, 11, 12, 14, 20, 24, 27, 29, 32, 34, 37, 41, 47, 49, 50, 51, 53,
        55, 56, 60])
      (L3 := [3, 4, 5, 7, 10, 11, 18, 20, 21, 22, 23, 26, 27, 29, 30, 31, 32, 34, 35, 38, 39, 40,
        41, 43, 50, 51, 54, 56, 57, 58]) (by decide)
    convert h1 using 1
    funext i; fin_cases i
    · dsimp only [pdf_61_30_25_25_30_sss]
      rw [vec4_mk0, vec4_mk0, reconstructSymm_finsetOfList (v := 61)]
      apply finsetOfList_eq_of_mod_mem 61 <;> decide
    · dsimp only [pdf_61_30_25_25_30_sss]
      rw [vec4_mk1, vec4_mk1, reconstructSymm_finsetOfList (v := 61)]
      apply finsetOfList_eq_of_mod_mem 61 <;> decide
    · dsimp only [pdf_61_30_25_25_30_sss]
      rw [vec4_mk2, vec4_mk2, reconstructSymm_finsetOfList (v := 61)]
      apply finsetOfList_eq_of_mod_mem 61 <;> decide
    · dsimp only [pdf_61_30_25_25_30_sss]
      rw [vec4_mk3, vec4_mk3, reconstructSymm_finsetOfList (v := 61)]
      apply finsetOfList_eq_of_mod_mem 61 <;> decide
  refine ⟨hgs, rfl, ?_⟩
  rw [hasSymmetrySymbol_eq, blockSymmetryType_holds_symm_eq]
  exact ⟨reconstructSymm_isNegClosed 30 _, reconstructSymm_isNegClosed 25 _,
    reconstructSymm_isNegClosed 30 _⟩

/-- Explicit XXSW-series PDF `(61; 30, 25, 25, 30; 49)` of symmetry type `(k*s)` (Section 4). -/
def pdf_61_30_25_25_30_kxs : Fin 4 → Finset (ZMod 61) :=
  let x1 := reconstructSkew 61
    (listToZMod [3, 4, 6, 13, 14, 15, 16, 19, 21, 22, 23, 24, 26, 27, 30])
  let x2 := listToZMod [5, 6, 8, 12, 14, 15, 17, 20, 31, 32, 33, 36, 40, 44, 45, 46, 48, 49,
    51, 53, 54, 55, 56, 59, 60]
  let x4 := reconstructSymm 30
    (listToZMod [1, 3, 5, 9, 10, 13, 15, 16, 17, 20, 22, 26, 27, 29, 30])
  ![x1, x2, x2, x4]

/-- Verification of `pdf_61_30_25_25_30_kxs`. -/
theorem pdf_61_30_25_25_30_kxs_spec :
    IsGoethalsSeidelDiffFamily 61 ![30, 25, 25, 30] 49 pdf_61_30_25_25_30_kxs ∧
      pdf_61_30_25_25_30_kxs 1 = pdf_61_30_25_25_30_kxs 2 ∧
      HasSymmetrySymbol .skew .any .symm pdf_61_30_25_25_30_kxs := by
  have hx0 : pdf_61_30_25_25_30_kxs 0 = listToZMod
      [3, 4, 6, 13, 14, 15, 16, 19, 21, 22, 23, 24, 26, 27, 30, 32, 33, 36, 41, 43, 44, 49,
       50, 51, 52, 53, 54, 56, 59, 60] := by
    dsimp only [pdf_61_30_25_25_30_kxs, vec4_zero]
    rw [reconstructSkew_finsetOfList (v := 61)]
    apply finsetOfList_eq_of_mod_mem 61 <;> decide
  have hgs : IsGoethalsSeidelDiffFamily 61 ![30, 25, 25, 30] 49 pdf_61_30_25_25_30_kxs := by
    have h1 := isGoethalsSeidelDiffFamily_of_checkGSDFList 61 (k := ![30, 25, 25, 30])
      (lam := 49)
      (L0 := [3, 4, 6, 13, 14, 15, 16, 19, 21, 22, 23, 24, 26, 27, 30, 32, 33, 36, 41, 43, 44, 49,
        50, 51, 52, 53, 54, 56, 59, 60])
      (L1 := [5, 6, 8, 12, 14, 15, 17, 20, 31, 32, 33, 36, 40, 44, 45, 46, 48, 49, 51, 53, 54, 55,
        56, 59, 60])
      (L2 := [5, 6, 8, 12, 14, 15, 17, 20, 31, 32, 33, 36, 40, 44, 45, 46, 48, 49, 51, 53, 54, 55,
        56, 59, 60])
      (L3 := [1, 3, 5, 9, 10, 13, 15, 16, 17, 20, 22, 26, 27, 29, 30, 31, 32, 34, 35, 39, 41, 44,
        45, 46, 48, 51, 52, 56, 58, 60]) (by decide)
    convert h1 using 1
    funext i; fin_cases i
    · dsimp only [pdf_61_30_25_25_30_kxs]; rw [vec4_mk0, vec4_mk0]
      dsimp only [pdf_61_30_25_25_30_kxs] at hx0
      exact hx0
    · dsimp only [pdf_61_30_25_25_30_kxs]; rw [vec4_mk1, vec4_mk1]
    · dsimp only [pdf_61_30_25_25_30_kxs]; rw [vec4_mk2, vec4_mk2]
    · dsimp only [pdf_61_30_25_25_30_kxs]
      rw [vec4_mk3, vec4_mk3, reconstructSymm_finsetOfList (v := 61)]
      apply finsetOfList_eq_of_mod_mem 61 <;> decide
  have hskew : BlockSymmetryType.skew.Holds (pdf_61_30_25_25_30_kxs 0) := by
    rw [blockSymmetryType_holds_skew_eq, hx0]
    exact isSkewSubset_finsetOfList 61 _ (by decide) (by decide) (by decide)
  refine ⟨hgs, rfl, hskew, trivial, ?_⟩
  rw [blockSymmetryType_holds_symm_eq]
  exact reconstructSymm_isNegClosed 30 _

/-- Explicit PDF `(61; 28, 28, 28, 24; 47)` of symmetry type `(s**)` (Section 4). -/
def pdf_61_28_28_28_24_sxx : Fin 4 → Finset (ZMod 61) :=
  let x1 := reconstructSymm 28 (listToZMod [1, 4, 6, 7, 8, 10, 11, 14, 19, 20, 22, 26, 28, 30])
  let x2 := listToZMod [0, 1, 6, 10, 12, 13, 17, 21, 22, 23, 26, 27, 29, 32, 34, 35, 36, 39,
    40, 42, 43, 50, 52, 54, 57, 58, 59, 60]
  let x4 := listToZMod [0, 5, 6, 8, 18, 23, 24, 28, 32, 34, 37, 42, 43, 44, 48, 49, 50, 51,
    52, 54, 55, 56, 57, 58]
  ![x1, x2, x2, x4]

/-- Verification of `pdf_61_28_28_28_24_sxx`. -/
theorem pdf_61_28_28_28_24_sxx_spec :
    IsGoethalsSeidelDiffFamily 61 ![28, 28, 28, 24] 47 pdf_61_28_28_28_24_sxx ∧
      pdf_61_28_28_28_24_sxx 1 = pdf_61_28_28_28_24_sxx 2 ∧
      HasSymmetrySymbol .symm .any .any pdf_61_28_28_28_24_sxx :=
  verify_pdf_sxx 61
    (L0 := [1, 4, 6, 7, 8, 10, 11, 14, 19, 20, 22, 26, 28, 30, 31, 33, 35, 39, 41, 42, 47, 50,
      51, 53, 54, 55, 57, 60]) (by decide) (by decide) (by decide)

/-- Explicit `H₆₁_₁`-invariant PDF `(61; 28, 28, 28, 24; 47)` of symmetry type `(**s)`
(Section 4). -/
def pdf_61_28_28_28_24_xxs : Fin 4 → Finset (ZMod 61) :=
  let x1 := listToZMod [0, 1, 3, 4, 5, 9, 12, 13, 14, 15, 18, 19, 27, 32, 34, 39, 40, 46, 47,
    48, 49, 50, 51, 52, 53, 56, 57, 60]
  let x2 := listToZMod [0, 1, 2, 4, 5, 7, 11, 13, 14, 21, 22, 24, 26, 29, 30, 31, 33, 36, 37,
    41, 42, 45, 47, 48, 52, 54, 58, 60]
  let x4 := reconstructSymm 24 (listToZMod [1, 3, 11, 13, 14, 16, 19, 20, 21, 22, 25, 29])
  ![x1, x2, x2, x4]

/-- Verification of `pdf_61_28_28_28_24_xxs`, including `H₆₁_₁`-invariance of all blocks. -/
theorem pdf_61_28_28_28_24_xxs_spec :
    IsGoethalsSeidelDiffFamily 61 ![28, 28, 28, 24] 47 pdf_61_28_28_28_24_xxs ∧
      pdf_61_28_28_28_24_xxs 1 = pdf_61_28_28_28_24_xxs 2 ∧
      HasSymmetrySymbol .any .any .symm pdf_61_28_28_28_24_xxs ∧
      ∀ i : Fin 4, orbitUnion H₆₁_₁ (pdf_61_28_28_28_24_xxs i) = pdf_61_28_28_28_24_xxs i :=
  verify_pdf_xxs_inv 61
    (L3 := [1, 3, 11, 13, 14, 16, 19, 20, 21, 22, 25, 29, 32, 36, 39, 40, 41, 42, 45, 47, 48,
      50, 58, 60])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit PDF `(61; 28, 27, 27, 25; 46)` of symmetry type `(s**)` (Section 4). -/
def pdf_61_28_27_27_25_sxx : Fin 4 → Finset (ZMod 61) :=
  let x1 := reconstructSymm 28 (listToZMod [1, 2, 3, 4, 5, 7, 9, 11, 17, 18, 20, 24, 27, 29])
  let x2 := listToZMod [0, 4, 6, 7, 11, 12, 15, 18, 19, 21, 26, 30, 31, 32, 33, 35, 36, 41,
    43, 44, 45, 48, 49, 51, 52, 53, 54]
  let x4 := listToZMod [0, 4, 10, 11, 13, 16, 17, 21, 22, 27, 30, 32, 37, 38, 40, 42, 43, 44,
    46, 47, 51, 53, 54, 55, 56]
  ![x1, x2, x2, x4]

/-- Verification of `pdf_61_28_27_27_25_sxx`. -/
theorem pdf_61_28_27_27_25_sxx_spec :
    IsGoethalsSeidelDiffFamily 61 ![28, 27, 27, 25] 46 pdf_61_28_27_27_25_sxx ∧
      pdf_61_28_27_27_25_sxx 1 = pdf_61_28_27_27_25_sxx 2 ∧
      HasSymmetrySymbol .symm .any .any pdf_61_28_27_27_25_sxx :=
  verify_pdf_sxx 61
    (L0 := [1, 2, 3, 4, 5, 7, 9, 11, 17, 18, 20, 24, 27, 29, 32, 34, 37, 41, 43, 44, 50, 52,
      54, 56, 57, 58, 59, 60]) (by decide) (by decide) (by decide)

/-- Explicit `H₆₁_₁`-invariant PDF `(61; 28, 27, 27, 25; 46)` of symmetry type `(**s)`
(Section 4). -/
def pdf_61_28_27_27_25_xxs : Fin 4 → Finset (ZMod 61) :=
  let x1 := listToZMod [0, 7, 11, 18, 21, 22, 23, 24, 28, 29, 30, 31, 32, 35, 36, 37, 40, 41,
    42, 44, 45, 50, 51, 53, 54, 55, 58, 59]
  let x2 := listToZMod [1, 3, 7, 8, 9, 10, 13, 19, 23, 24, 27, 28, 30, 31, 35, 37, 39, 43, 44,
    46, 47, 49, 54, 55, 56, 57, 59]
  let x4 := reconstructSymm 25 (listToZMod [1, 3, 8, 10, 13, 14, 16, 18, 19, 20, 22, 25])
  ![x1, x2, x2, x4]

/-- Verification of `pdf_61_28_27_27_25_xxs`, including `H₆₁_₁`-invariance of all blocks. -/
theorem pdf_61_28_27_27_25_xxs_spec :
    IsGoethalsSeidelDiffFamily 61 ![28, 27, 27, 25] 46 pdf_61_28_27_27_25_xxs ∧
      pdf_61_28_27_27_25_xxs 1 = pdf_61_28_27_27_25_xxs 2 ∧
      HasSymmetrySymbol .any .any .symm pdf_61_28_27_27_25_xxs ∧
      ∀ i : Fin 4, orbitUnion H₆₁_₁ (pdf_61_28_27_27_25_xxs i) = pdf_61_28_27_27_25_xxs i :=
  verify_pdf_xxs_inv 61
    (L3 := [0, 1, 3, 8, 10, 13, 14, 16, 18, 19, 20, 22, 25, 36, 39, 41, 42, 43, 45, 47, 48, 51,
      53, 58, 60])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit `H₆₁_₁`-invariant PDF `(61; 25, 30, 30, 25; 49)` of symmetry type `(s**)`
(Section 4). -/
def pdf_61_25_30_30_25_sxx : Fin 4 → Finset (ZMod 61) :=
  let x1 := reconstructSymm 25 (listToZMod [1, 3, 8, 10, 13, 14, 16, 18, 19, 20, 22, 25])
  let x2 := listToZMod [2, 6, 7, 14, 17, 18, 22, 23, 24, 26, 27, 28, 30, 33, 35, 36, 38, 41,
    42, 44, 45, 46, 48, 49, 51, 53, 55, 58, 59, 60]
  let x4 := listToZMod [0, 1, 2, 3, 6, 13, 14, 17, 19, 26, 27, 31, 32, 33, 37, 38, 39, 40, 46,
    47, 48, 49, 50, 54, 60]
  ![x1, x2, x2, x4]

/-- Verification of `pdf_61_25_30_30_25_sxx`, including `H₆₁_₁`-invariance of all blocks. -/
theorem pdf_61_25_30_30_25_sxx_spec :
    IsGoethalsSeidelDiffFamily 61 ![25, 30, 30, 25] 49 pdf_61_25_30_30_25_sxx ∧
      pdf_61_25_30_30_25_sxx 1 = pdf_61_25_30_30_25_sxx 2 ∧
      HasSymmetrySymbol .symm .any .any pdf_61_25_30_30_25_sxx ∧
      ∀ i : Fin 4, orbitUnion H₆₁_₁ (pdf_61_25_30_30_25_sxx i) = pdf_61_25_30_30_25_sxx i :=
  verify_pdf_sxx_inv 61
    (L0 := [0, 1, 3, 8, 10, 13, 14, 16, 18, 19, 20, 22, 25, 36, 39, 41, 42, 43, 45, 47, 48, 51,
      53, 58, 60])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Dual `(**s)` PDF for `(61; 25, 30, 30, 25; 49)` obtained by swapping `X₁ ↔ X₄` (`swap03`) in
`pdf_61_25_30_30_25_sxx`. -/
theorem pdf_61_25_30_30_25_xxs_spec :
    let Y := swap03 pdf_61_25_30_30_25_sxx
    IsGoethalsSeidelDiffFamily 61 ![25, 30, 30, 25] 49 Y ∧
      Y 1 = Y 2 ∧ HasSymmetrySymbol .any .any .symm Y := by
  have hk : swap03 (![25, 30, 30, 25] : Fin 4 → ℕ) = ![25, 30, 30, 25] := by
    funext i; fin_cases i <;> rfl
  have hgs := pdf_61_25_30_30_25_sxx_spec.1.swap03
  rw [hk] at hgs
  exact ⟨hgs, rfl, ⟨trivial, trivial, pdf_61_25_30_30_25_sxx_spec.2.2.1.1⟩⟩

/-- Section 4 closing remark for `v = 61`: `pdf_61_28_27_27_25_xxs` and `pdf_61_25_30_30_25_sxx`
have different parameter sets yet share the exact same symmetric block of size `25`. -/
theorem shared_symm_block_61 :
    pdf_61_28_27_27_25_xxs 3 = pdf_61_25_30_30_25_sxx 0 := rfl

end Order61

section Order63

/-- Multiplier subgroup `H₁ = {1, 4, 16}` of order `3` in `(ZMod 63)ˣ` (Section 4). -/
def H₆₃_₁ : Finset (ZMod 63) :=
  listToZMod [1, 4, 16]

/-- Multiplier subgroup `H₂ = {1, 25, 58}` of order `3` in `(ZMod 63)ˣ` (Section 4). -/
def H₆₃_₂ : Finset (ZMod 63) :=
  listToZMod [1, 25, 58]

/-- `H₆₃_₁` is a unit subgroup of `ZMod 63`. -/
theorem H₆₃_₁_isUnitSubgroupSet : IsUnitSubgroupSet H₆₃_₁ :=
  isUnitSubgroupSet_finsetOfList 63 [1, 4, 16] (by decide) (by decide) (by decide)

/-- `H₆₃_₂` is a unit subgroup of `ZMod 63`. -/
theorem H₆₃_₂_isUnitSubgroupSet : IsUnitSubgroupSet H₆₃_₂ :=
  isUnitSubgroupSet_finsetOfList 63 [1, 25, 58] (by decide) (by decide) (by decide)

/-- Explicit `H₆₃_₂`-invariant Turyn-series PDF `(63; 31, 26, 26, 30; 50)` of symmetry type
`(sss)` (Section 4), providing both `(s**)` and `(**s)` symmetry symbols. -/
def pdf_63_31_26_26_30_sss : Fin 4 → Finset (ZMod 63) :=
  let x1 := reconstructSymm 31
    (listToZMod [1, 3, 4, 5, 7, 12, 14, 15, 19, 20, 25, 26, 28, 29, 31])
  let x2 := reconstructSymm 26 (listToZMod [7, 8, 9, 11, 14, 18, 19, 21, 23, 27, 28, 29, 31])
  let x4 := reconstructSymm 30
    (listToZMod [1, 3, 4, 5, 7, 12, 14, 15, 19, 20, 25, 26, 28, 29, 31])
  ![x1, x2, x2, x4]

/-- Verification of `pdf_63_31_26_26_30_sss`, including `H₆₃_₂`-invariance of all blocks. -/
theorem pdf_63_31_26_26_30_sss_spec :
    IsGoethalsSeidelDiffFamily 63 ![31, 26, 26, 30] 50 pdf_63_31_26_26_30_sss ∧
      pdf_63_31_26_26_30_sss 1 = pdf_63_31_26_26_30_sss 2 ∧
      HasSymmetrySymbol .symm .symm .symm pdf_63_31_26_26_30_sss ∧
      ∀ i : Fin 4, orbitUnion H₆₃_₂ (pdf_63_31_26_26_30_sss i) = pdf_63_31_26_26_30_sss i := by
  have hgs : IsGoethalsSeidelDiffFamily 63 ![31, 26, 26, 30] 50 pdf_63_31_26_26_30_sss := by
    have h1 := isGoethalsSeidelDiffFamily_of_checkGSDFList 63 (k := ![31, 26, 26, 30])
      (lam := 50)
      (L0 := [0, 1, 3, 4, 5, 7, 12, 14, 15, 19, 20, 25, 26, 28, 29, 31, 32, 34, 35, 37, 38, 43,
        44, 48, 49, 51, 56, 58, 59, 60, 62])
      (L1 := [7, 8, 9, 11, 14, 18, 19, 21, 23, 27, 28, 29, 31, 32, 34, 35, 36, 40, 42, 44, 45, 49,
        52, 54, 55, 56])
      (L2 := [7, 8, 9, 11, 14, 18, 19, 21, 23, 27, 28, 29, 31, 32, 34, 35, 36, 40, 42, 44, 45, 49,
        52, 54, 55, 56])
      (L3 := [1, 3, 4, 5, 7, 12, 14, 15, 19, 20, 25, 26, 28, 29, 31, 32, 34, 35, 37, 38, 43, 44,
        48, 49, 51, 56, 58, 59, 60, 62]) (by decide)
    convert h1 using 1
    funext i; fin_cases i
    · dsimp only [pdf_63_31_26_26_30_sss]
      rw [vec4_mk0, vec4_mk0, reconstructSymm_finsetOfList (v := 63)]
      apply finsetOfList_eq_of_mod_mem 63 <;> decide
    · dsimp only [pdf_63_31_26_26_30_sss]
      rw [vec4_mk1, vec4_mk1, reconstructSymm_finsetOfList (v := 63)]
      apply finsetOfList_eq_of_mod_mem 63 <;> decide
    · dsimp only [pdf_63_31_26_26_30_sss]
      rw [vec4_mk2, vec4_mk2, reconstructSymm_finsetOfList (v := 63)]
      apply finsetOfList_eq_of_mod_mem 63 <;> decide
    · dsimp only [pdf_63_31_26_26_30_sss]
      rw [vec4_mk3, vec4_mk3, reconstructSymm_finsetOfList (v := 63)]
      apply finsetOfList_eq_of_mod_mem 63 <;> decide
  refine ⟨hgs, rfl, ?_, fun i ↦ ?_⟩
  · rw [hasSymmetrySymbol_eq, blockSymmetryType_holds_symm_eq]
    exact ⟨reconstructSymm_isNegClosed 31 _, reconstructSymm_isNegClosed 26 _,
      reconstructSymm_isNegClosed 30 _⟩
  · fin_cases i
    · exact orbitUnion_reconstructSymm_finsetOfList 63 31 _ _ (by decide) (by decide)
    · exact orbitUnion_reconstructSymm_finsetOfList 63 26 _ _ (by decide) (by decide)
    · exact orbitUnion_reconstructSymm_finsetOfList 63 26 _ _ (by decide) (by decide)
    · exact orbitUnion_reconstructSymm_finsetOfList 63 30 _ _ (by decide) (by decide)

/-- Explicit `H₆₃_₁`-invariant PDF `(63; 30, 30, 30, 24; 51)` of symmetry type `(s**)`
(Section 4). -/
def pdf_63_30_30_30_24_sxx : Fin 4 → Finset (ZMod 63) :=
  let x1 := reconstructSymm 30
    (listToZMod [1, 2, 4, 8, 9, 11, 13, 16, 18, 19, 22, 25, 26, 27, 31])
  let x2 := listToZMod [7, 9, 11, 13, 14, 15, 18, 19, 22, 25, 26, 27, 28, 30, 35, 36, 37, 38,
    39, 41, 44, 45, 49, 50, 51, 52, 54, 56, 57, 60]
  let x4 := listToZMod [5, 9, 13, 15, 17, 18, 19, 20, 22, 23, 25, 26, 29, 31, 36, 37, 38, 41,
    51, 52, 53, 55, 60, 61]
  ![x1, x2, x2, x4]

/-- Verification of `pdf_63_30_30_30_24_sxx`, including `H₆₃_₁`-invariance of all blocks. -/
theorem pdf_63_30_30_30_24_sxx_spec :
    IsGoethalsSeidelDiffFamily 63 ![30, 30, 30, 24] 51 pdf_63_30_30_30_24_sxx ∧
      pdf_63_30_30_30_24_sxx 1 = pdf_63_30_30_30_24_sxx 2 ∧
      HasSymmetrySymbol .symm .any .any pdf_63_30_30_30_24_sxx ∧
      ∀ i : Fin 4, orbitUnion H₆₃_₁ (pdf_63_30_30_30_24_sxx i) = pdf_63_30_30_30_24_sxx i :=
  verify_pdf_sxx_inv 63
    (L0 := [1, 2, 4, 8, 9, 11, 13, 16, 18, 19, 22, 25, 26, 27, 31, 32, 36, 37, 38, 41, 44, 45,
      47, 50, 52, 54, 55, 59, 61, 62])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit `H₆₃_₁`-invariant PDF `(63; 30, 30, 30, 24; 51)` of symmetry type `(**s)`
(Section 4). -/
def pdf_63_30_30_30_24_xxs : Fin 4 → Finset (ZMod 63) :=
  let x1 := listToZMod [3, 5, 6, 9, 10, 12, 13, 14, 17, 18, 19, 20, 23, 24, 26, 29, 30, 33, 34,
    35, 36, 38, 39, 40, 41, 48, 52, 53, 56, 57]
  let x2 := listToZMod [3, 5, 7, 9, 10, 12, 13, 15, 17, 18, 19, 20, 23, 26, 27, 28, 29, 34, 36,
    38, 40, 41, 45, 48, 49, 51, 52, 53, 54, 60]
  let x4 := reconstructSymm 24 (listToZMod [5, 7, 9, 10, 14, 17, 18, 20, 23, 27, 28, 29])
  ![x1, x2, x2, x4]

/-- Verification of `pdf_63_30_30_30_24_xxs`, including `H₆₃_₁`-invariance of all blocks. -/
theorem pdf_63_30_30_30_24_xxs_spec :
    IsGoethalsSeidelDiffFamily 63 ![30, 30, 30, 24] 51 pdf_63_30_30_30_24_xxs ∧
      pdf_63_30_30_30_24_xxs 1 = pdf_63_30_30_30_24_xxs 2 ∧
      HasSymmetrySymbol .any .any .symm pdf_63_30_30_30_24_xxs ∧
      ∀ i : Fin 4, orbitUnion H₆₃_₁ (pdf_63_30_30_30_24_xxs i) = pdf_63_30_30_30_24_xxs i :=
  verify_pdf_xxs_inv 63
    (L3 := [5, 7, 9, 10, 14, 17, 18, 20, 23, 27, 28, 29, 34, 35, 36, 40, 43, 45, 46, 49, 53, 54,
      56, 58])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit `H₆₃_₂`-invariant PDF `(63; 30, 27, 27, 27; 48)` of symmetry type `(s**)`
(Section 4). -/
def pdf_63_30_27_27_27_sxx : Fin 4 → Finset (ZMod 63) :=
  let x1 := reconstructSymm 30
    (listToZMod [1, 5, 8, 9, 11, 16, 17, 18, 19, 22, 23, 25, 27, 29, 31])
  let x2 := listToZMod [3, 4, 7, 12, 15, 16, 17, 20, 22, 26, 27, 28, 29, 32, 37, 41, 43, 44,
    45, 46, 47, 48, 49, 51, 54, 59, 60]
  let x4 := listToZMod [4, 6, 9, 10, 13, 17, 18, 19, 24, 27, 29, 31, 32, 33, 34, 36, 37, 40,
    41, 43, 44, 45, 47, 52, 54, 55, 61]
  ![x1, x2, x2, x4]

/-- Verification of `pdf_63_30_27_27_27_sxx`, including `H₆₃_₂`-invariance of all blocks. -/
theorem pdf_63_30_27_27_27_sxx_spec :
    IsGoethalsSeidelDiffFamily 63 ![30, 27, 27, 27] 48 pdf_63_30_27_27_27_sxx ∧
      pdf_63_30_27_27_27_sxx 1 = pdf_63_30_27_27_27_sxx 2 ∧
      HasSymmetrySymbol .symm .any .any pdf_63_30_27_27_27_sxx ∧
      ∀ i : Fin 4, orbitUnion H₆₃_₂ (pdf_63_30_27_27_27_sxx i) = pdf_63_30_27_27_27_sxx i :=
  verify_pdf_sxx_inv 63
    (L0 := [1, 5, 8, 9, 11, 16, 17, 18, 19, 22, 23, 25, 27, 29, 31, 32, 34, 36, 38, 40, 41, 44,
      45, 46, 47, 52, 54, 55, 58, 62])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit `H₆₃_₁`-invariant PDF `(63; 30, 27, 27, 27; 48)` of symmetry type `(**s)`
(Section 4). -/
def pdf_63_30_27_27_27_xxs : Fin 4 → Finset (ZMod 63) :=
  let x1 := listToZMod [3, 6, 11, 12, 13, 19, 22, 23, 24, 25, 26, 27, 29, 30, 33, 37, 38, 39,
    41, 43, 44, 45, 46, 48, 50, 52, 53, 54, 57, 58]
  let x2 := listToZMod [3, 11, 12, 13, 14, 15, 19, 22, 25, 26, 31, 35, 37, 38, 41, 43, 44, 46,
    48, 50, 51, 52, 55, 56, 58, 60, 61]
  let x4 := reconstructSymm 27 (listToZMod [1, 4, 7, 9, 14, 16, 18, 21, 22, 25, 26, 27, 28])
  ![x1, x2, x2, x4]

/-- Verification of `pdf_63_30_27_27_27_xxs`, including `H₆₃_₁`-invariance of all blocks. -/
theorem pdf_63_30_27_27_27_xxs_spec :
    IsGoethalsSeidelDiffFamily 63 ![30, 27, 27, 27] 48 pdf_63_30_27_27_27_xxs ∧
      pdf_63_30_27_27_27_xxs 1 = pdf_63_30_27_27_27_xxs 2 ∧
      HasSymmetrySymbol .any .any .symm pdf_63_30_27_27_27_xxs ∧
      ∀ i : Fin 4, orbitUnion H₆₃_₁ (pdf_63_30_27_27_27_xxs i) = pdf_63_30_27_27_27_xxs i :=
  verify_pdf_xxs_inv 63
    (L3 := [0, 1, 4, 7, 9, 14, 16, 18, 21, 22, 25, 26, 27, 28, 35, 36, 37, 38, 41, 42, 45, 47,
      49, 54, 56, 59, 62])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit PDF `(63; 29, 31, 31, 24; 52)` of symmetry type `(s**)` (Section 4). -/
def pdf_63_29_31_31_24_sxx : Fin 4 → Finset (ZMod 63) :=
  let x1 := reconstructSymm 29 (listToZMod [2, 3, 5, 8, 9, 10, 12, 15, 16, 22, 24, 26, 28, 31])
  let x2 := listToZMod [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 15, 20, 23, 24, 28, 29, 30, 31, 34,
    40, 42, 43, 45, 49, 50, 52, 58, 59, 60, 61]
  let x4 := listToZMod [0, 2, 8, 9, 10, 12, 15, 16, 20, 25, 26, 30, 33, 34, 37, 39, 45, 46, 48,
    50, 57, 60, 61, 62]
  ![x1, x2, x2, x4]

/-- Verification of `pdf_63_29_31_31_24_sxx`. -/
theorem pdf_63_29_31_31_24_sxx_spec :
    IsGoethalsSeidelDiffFamily 63 ![29, 31, 31, 24] 52 pdf_63_29_31_31_24_sxx ∧
      pdf_63_29_31_31_24_sxx 1 = pdf_63_29_31_31_24_sxx 2 ∧
      HasSymmetrySymbol .symm .any .any pdf_63_29_31_31_24_sxx :=
  verify_pdf_sxx 63
    (L0 := [0, 2, 3, 5, 8, 9, 10, 12, 15, 16, 22, 24, 26, 28, 31, 32, 35, 37, 39, 41, 47, 48,
      51, 53, 54, 55, 58, 60, 61]) (by decide) (by decide) (by decide)

/-- Explicit PDF `(63; 29, 31, 31, 24; 52)` of symmetry type `(**s)` (Section 4). -/
def pdf_63_29_31_31_24_xxs : Fin 4 → Finset (ZMod 63) :=
  let x1 := listToZMod [1, 2, 3, 11, 15, 18, 19, 21, 22, 26, 27, 28, 29, 30, 33, 34, 35, 36, 38,
    39, 45, 48, 49, 51, 52, 55, 59, 60, 61]
  let x2 := listToZMod [0, 2, 3, 5, 10, 11, 17, 18, 19, 21, 23, 24, 28, 30, 32, 36, 37, 38, 39,
    40, 41, 42, 43, 45, 46, 48, 51, 52, 53, 56, 62]
  let x4 := reconstructSymm 24 (listToZMod [2, 6, 10, 11, 12, 14, 17, 20, 22, 25, 27, 29])
  ![x1, x2, x2, x4]

/-- Verification of `pdf_63_29_31_31_24_xxs`. -/
theorem pdf_63_29_31_31_24_xxs_spec :
    IsGoethalsSeidelDiffFamily 63 ![29, 31, 31, 24] 52 pdf_63_29_31_31_24_xxs ∧
      pdf_63_29_31_31_24_xxs 1 = pdf_63_29_31_31_24_xxs 2 ∧
      HasSymmetrySymbol .any .any .symm pdf_63_29_31_31_24_xxs :=
  verify_pdf_xxs 63
    (L3 := [2, 6, 10, 11, 12, 14, 17, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 46, 49, 51, 52, 53,
      57, 61]) (by decide) (by decide) (by decide)

/-- Explicit `H₆₃_₁`-invariant PDF `(63; 27, 31, 31, 25; 51)` of symmetry type `(s**)`
(Section 4). -/
def pdf_63_27_31_31_25_sxx : Fin 4 → Finset (ZMod 63) :=
  let x1 := reconstructSymm 27 (listToZMod [2, 3, 7, 8, 10, 12, 14, 15, 21, 23, 28, 29, 31])
  let x2 := listToZMod [3, 6, 7, 11, 12, 13, 14, 19, 22, 23, 24, 25, 26, 28, 29, 33, 35, 37, 38,
    41, 42, 43, 44, 46, 48, 49, 50, 52, 53, 56, 58]
  let x4 := listToZMod [3, 5, 12, 13, 15, 17, 19, 20, 22, 23, 25, 26, 29, 30, 37, 38, 39, 41,
    42, 48, 51, 52, 53, 57, 60]
  ![x1, x2, x2, x4]

/-- Verification of `pdf_63_27_31_31_25_sxx`, including `H₆₃_₁`-invariance of all blocks. -/
theorem pdf_63_27_31_31_25_sxx_spec :
    IsGoethalsSeidelDiffFamily 63 ![27, 31, 31, 25] 51 pdf_63_27_31_31_25_sxx ∧
      pdf_63_27_31_31_25_sxx 1 = pdf_63_27_31_31_25_sxx 2 ∧
      HasSymmetrySymbol .symm .any .any pdf_63_27_31_31_25_sxx ∧
      ∀ i : Fin 4, orbitUnion H₆₃_₁ (pdf_63_27_31_31_25_sxx i) = pdf_63_27_31_31_25_sxx i :=
  verify_pdf_sxx_inv 63
    (L0 := [0, 2, 3, 7, 8, 10, 12, 14, 15, 21, 23, 28, 29, 31, 32, 34, 35, 40, 42, 48, 49, 51,
      53, 55, 56, 60, 61])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit PDF `(63; 27, 31, 31, 25; 51)` of symmetry type `(**s)` (Section 4). -/
def pdf_63_27_31_31_25_xxs : Fin 4 → Finset (ZMod 63) :=
  let x1 := listToZMod [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 15, 19, 23, 25, 28, 31, 32, 39, 40, 47,
    49, 51, 52, 53, 58, 59, 62]
  let x2 := listToZMod [0, 1, 6, 7, 9, 10, 13, 14, 16, 18, 19, 23, 24, 28, 30, 35, 37, 38, 40,
    41, 43, 44, 46, 47, 48, 49, 50, 54, 59, 61, 62]
  let x4 := reconstructSymm 25 (listToZMod [1, 2, 4, 6, 10, 14, 16, 17, 19, 21, 27, 28])
  ![x1, x2, x2, x4]

/-- Verification of `pdf_63_27_31_31_25_xxs`. -/
theorem pdf_63_27_31_31_25_xxs_spec :
    IsGoethalsSeidelDiffFamily 63 ![27, 31, 31, 25] 51 pdf_63_27_31_31_25_xxs ∧
      pdf_63_27_31_31_25_xxs 1 = pdf_63_27_31_31_25_xxs 2 ∧
      HasSymmetrySymbol .any .any .symm pdf_63_27_31_31_25_xxs :=
  verify_pdf_xxs 63
    (L3 := [0, 1, 2, 4, 6, 10, 14, 16, 17, 19, 21, 27, 28, 35, 36, 42, 44, 46, 47, 49, 53, 57,
      59, 61, 62]) (by decide) (by decide) (by decide)

/-- Explicit `H₆₃_₂`-invariant PDF `(63; 27, 29, 29, 26; 48)` of symmetry type `(s**)`
(Section 4). -/
def pdf_63_27_29_29_26_sxx : Fin 4 → Finset (ZMod 63) :=
  let x1 := reconstructSymm 27 (listToZMod [1, 2, 3, 5, 10, 12, 13, 15, 19, 21, 25, 29, 31])
  let x2 := listToZMod [2, 7, 9, 10, 13, 14, 18, 20, 21, 26, 27, 28, 29, 32, 35, 36, 40, 42,
    44, 45, 49, 50, 52, 53, 54, 55, 56, 59, 61]
  let x4 := listToZMod [4, 7, 8, 9, 11, 16, 17, 18, 20, 21, 22, 23, 26, 28, 29, 32, 36, 37, 41,
    42, 43, 44, 46, 47, 49, 59]
  ![x1, x2, x2, x4]

/-- Verification of `pdf_63_27_29_29_26_sxx`, including `H₆₃_₂`-invariance of all blocks. -/
theorem pdf_63_27_29_29_26_sxx_spec :
    IsGoethalsSeidelDiffFamily 63 ![27, 29, 29, 26] 48 pdf_63_27_29_29_26_sxx ∧
      pdf_63_27_29_29_26_sxx 1 = pdf_63_27_29_29_26_sxx 2 ∧
      HasSymmetrySymbol .symm .any .any pdf_63_27_29_29_26_sxx ∧
      ∀ i : Fin 4, orbitUnion H₆₃_₂ (pdf_63_27_29_29_26_sxx i) = pdf_63_27_29_29_26_sxx i :=
  verify_pdf_sxx_inv 63
    (L0 := [0, 1, 2, 3, 5, 10, 12, 13, 15, 19, 21, 25, 29, 31, 32, 34, 38, 42, 44, 48, 50, 51,
      53, 58, 60, 61, 62])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit PDF `(63; 27, 29, 29, 26; 48)` of symmetry type `(**s)` (Section 4). -/
def pdf_63_27_29_29_26_xxs : Fin 4 → Finset (ZMod 63) :=
  let x1 := listToZMod [0, 1, 3, 5, 6, 8, 9, 12, 15, 17, 21, 25, 26, 27, 28, 29, 31, 35, 36, 41,
    43, 46, 48, 53, 54, 57, 61]
  let x2 := listToZMod [0, 2, 3, 5, 9, 10, 21, 25, 26, 27, 28, 30, 31, 33, 34, 35, 41, 42, 43,
    44, 45, 46, 49, 53, 54, 55, 57, 59, 60]
  let x4 := reconstructSymm 26 (listToZMod [1, 3, 4, 10, 11, 14, 16, 18, 20, 23, 26, 27, 31])
  ![x1, x2, x2, x4]

/-- Verification of `pdf_63_27_29_29_26_xxs`. -/
theorem pdf_63_27_29_29_26_xxs_spec :
    IsGoethalsSeidelDiffFamily 63 ![27, 29, 29, 26] 48 pdf_63_27_29_29_26_xxs ∧
      pdf_63_27_29_29_26_xxs 1 = pdf_63_27_29_29_26_xxs 2 ∧
      HasSymmetrySymbol .any .any .symm pdf_63_27_29_29_26_xxs :=
  verify_pdf_xxs 63
    (L3 := [1, 3, 4, 10, 11, 14, 16, 18, 20, 23, 26, 27, 31, 32, 36, 37, 40, 43, 45, 47, 49, 52,
      53, 59, 60, 62]) (by decide) (by decide) (by decide)

end Order63

section ConjectureVerification61To63

private def validNormalizedABC (v a b c : ℕ) : Bool :=
  let lam := a + 2 * b + c - v
  a ≤ v / 2 && b ≤ v / 2 && c ≤ a &&
  v ≤ a + 2 * b + c &&
  a * (a - 1) + 2 * (b * (b - 1)) + c * (c - 1) == lam * (v - 1)

private lemma validNormalizedABC_61_check :
    (List.range 31).all (fun a ↦
      (List.range 31).all (fun b ↦
        (List.range (a + 1)).all (fun c ↦
          !validNormalizedABC 61 a b c ||
            decide ((a = 30 ∧ b = 29 ∧ c = 23) ∨
              (a = 30 ∧ b = 26 ∧ c = 26) ∨
              (a = 30 ∧ b = 25 ∧ c = 30) ∨
              (a = 28 ∧ b = 28 ∧ c = 24) ∨
              (a = 28 ∧ b = 27 ∧ c = 25) ∨
              (a = 25 ∧ b = 30 ∧ c = 25))))) = true := by
  decide

private lemma validNormalizedABC_61_imp {a b c : ℕ} (h : validNormalizedABC 61 a b c = true) :
    (a = 30 ∧ b = 29 ∧ c = 23) ∨
    (a = 30 ∧ b = 26 ∧ c = 26) ∨
    (a = 30 ∧ b = 25 ∧ c = 30) ∨
    (a = 28 ∧ b = 28 ∧ c = 24) ∨
    (a = 28 ∧ b = 27 ∧ c = 25) ∨
    (a = 25 ∧ b = 30 ∧ c = 25) := by
  have h1 := validNormalizedABC_61_check
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h1
  have habc := h
  unfold validNormalizedABC at habc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at habc
  rcases h1 a (by omega) b (by omega) c (by omega) with hfalse | hcases
  · rw [h] at hfalse; cases hfalse
  · exact hcases

private lemma validNormalizedABC_63_check :
    (List.range 32).all (fun a ↦
      (List.range 32).all (fun b ↦
        (List.range (a + 1)).all (fun c ↦
          !validNormalizedABC 63 a b c ||
            decide ((a = 31 ∧ b = 26 ∧ c = 30) ∨
              (a = 30 ∧ b = 30 ∧ c = 24) ∨
              (a = 30 ∧ b = 27 ∧ c = 27) ∨
              (a = 29 ∧ b = 31 ∧ c = 24) ∨
              (a = 27 ∧ b = 31 ∧ c = 25) ∨
              (a = 27 ∧ b = 29 ∧ c = 26))))) = true := by
  decide

private lemma validNormalizedABC_63_imp {a b c : ℕ} (h : validNormalizedABC 63 a b c = true) :
    (a = 31 ∧ b = 26 ∧ c = 30) ∨
    (a = 30 ∧ b = 30 ∧ c = 24) ∨
    (a = 30 ∧ b = 27 ∧ c = 27) ∨
    (a = 29 ∧ b = 31 ∧ c = 24) ∨
    (a = 27 ∧ b = 31 ∧ c = 25) ∨
    (a = 27 ∧ b = 29 ∧ c = 26) := by
  have h1 := validNormalizedABC_63_check
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h1
  have habc := h
  unfold validNormalizedABC at habc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at habc
  rcases h1 a (by omega) b (by omega) c (by omega) with hfalse | hcases
  · rw [h] at hfalse; cases hfalse
  · exact hcases

/-- **Section 4 Verification (`v = 61`)**: Conjecture 1 holds for `v = 61`; every normalized
propus parameter set `(61; k₁, k₂, k₃, k₄; λ)` admits both `(s**)` and `(**s)` propus difference
families over `ZMod 61`. -/
theorem propusExistenceConjectureAt_61 : PropusExistenceConjectureAt 61 := by
  intro k lam hnorm _
  have hcount := hnorm.1.1
  have hsum := hnorm.1.2
  have hk12 : k 1 = k 2 := hnorm.2.1
  have hk30 : k 3 ≤ k 0 := hnorm.2.2.1
  have hk_le : ∀ i : Fin 4, k i ≤ 30 := hnorm.2.2.2
  simp only [Fin.sum_univ_four] at hcount hsum
  have habc : validNormalizedABC 61 (k 0) (k 1) (k 3) = true := by
    have h0 := hk_le 0
    have h1 := hk_le 1
    unfold validNormalizedABC
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨h0, h1⟩, hk30⟩, by omega⟩, ?_⟩
    have hlam : k 0 + 2 * k 1 + k 3 - 61 = lam := by omega
    rw [← hlam, ← hk12] at hcount
    omega
  have hk_eq : k = ![k 0, k 1, k 1, k 3] := by
    ext i; fin_cases i <;> simp [hk12]
  rcases validNormalizedABC_61_imp habc with
    ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩
  · have hlam : lam = 50 := by omega
    rw [hk_eq, h0, h1, h3, hlam]
    exact ⟨⟨pdf_61_30_29_29_23_sxx, pdf_61_30_29_29_23_sxx_spec.1,
        pdf_61_30_29_29_23_sxx_spec.2.1, pdf_61_30_29_29_23_sxx_spec.2.2.1⟩,
      ⟨pdf_61_30_29_29_23_xxs, pdf_61_30_29_29_23_xxs_spec.1,
        pdf_61_30_29_29_23_xxs_spec.2.1, pdf_61_30_29_29_23_xxs_spec.2.2.2.2⟩⟩
  · have hlam : lam = 47 := by omega
    rw [hk_eq, h0, h1, h3, hlam]
    exact ⟨⟨pdf_61_30_26_26_26_sxx, pdf_61_30_26_26_26_sxx_spec.1,
        pdf_61_30_26_26_26_sxx_spec.2.1, pdf_61_30_26_26_26_sxx_spec.2.2.1.1⟩,
      ⟨pdf_61_30_26_26_26_xxs, pdf_61_30_26_26_26_xxs_spec.1,
        pdf_61_30_26_26_26_xxs_spec.2.1, pdf_61_30_26_26_26_xxs_spec.2.2.2.2⟩⟩
  · have hlam : lam = 49 := by omega
    rw [hk_eq, h0, h1, h3, hlam]
    exact ⟨⟨pdf_61_30_25_25_30_sss, pdf_61_30_25_25_30_sss_spec.1,
        pdf_61_30_25_25_30_sss_spec.2.1, pdf_61_30_25_25_30_sss_spec.2.2.1⟩,
      ⟨pdf_61_30_25_25_30_sss, pdf_61_30_25_25_30_sss_spec.1,
        pdf_61_30_25_25_30_sss_spec.2.1, pdf_61_30_25_25_30_sss_spec.2.2.2.2⟩⟩
  · have hlam : lam = 47 := by omega
    rw [hk_eq, h0, h1, h3, hlam]
    exact ⟨⟨pdf_61_28_28_28_24_sxx, pdf_61_28_28_28_24_sxx_spec.1,
        pdf_61_28_28_28_24_sxx_spec.2.1, pdf_61_28_28_28_24_sxx_spec.2.2.1⟩,
      ⟨pdf_61_28_28_28_24_xxs, pdf_61_28_28_28_24_xxs_spec.1,
        pdf_61_28_28_28_24_xxs_spec.2.1, pdf_61_28_28_28_24_xxs_spec.2.2.1.2.2⟩⟩
  · have hlam : lam = 46 := by omega
    rw [hk_eq, h0, h1, h3, hlam]
    exact ⟨⟨pdf_61_28_27_27_25_sxx, pdf_61_28_27_27_25_sxx_spec.1,
        pdf_61_28_27_27_25_sxx_spec.2.1, pdf_61_28_27_27_25_sxx_spec.2.2.1⟩,
      ⟨pdf_61_28_27_27_25_xxs, pdf_61_28_27_27_25_xxs_spec.1,
        pdf_61_28_27_27_25_xxs_spec.2.1, pdf_61_28_27_27_25_xxs_spec.2.2.1.2.2⟩⟩
  · have hlam : lam = 49 := by omega
    rw [hk_eq, h0, h1, h3, hlam]
    exact ⟨⟨pdf_61_25_30_30_25_sxx, pdf_61_25_30_30_25_sxx_spec.1,
        pdf_61_25_30_30_25_sxx_spec.2.1, pdf_61_25_30_30_25_sxx_spec.2.2.1.1⟩,
      ⟨swap03 pdf_61_25_30_30_25_sxx, pdf_61_25_30_30_25_xxs_spec.1,
        pdf_61_25_30_30_25_xxs_spec.2.1, pdf_61_25_30_30_25_xxs_spec.2.2.2.2⟩⟩

/-- **Section 4 Verification (`v = 63`)**: Conjecture 1 holds for `v = 63`; every normalized
propus parameter set `(63; k₁, k₂, k₃, k₄; λ)` admits both `(s**)` and `(**s)` propus difference
families over `ZMod 63`. -/
theorem propusExistenceConjectureAt_63 : PropusExistenceConjectureAt 63 := by
  intro k lam hnorm _
  have hcount := hnorm.1.1
  have hsum := hnorm.1.2
  have hk12 : k 1 = k 2 := hnorm.2.1
  have hk30 : k 3 ≤ k 0 := hnorm.2.2.1
  have hk_le : ∀ i : Fin 4, k i ≤ 31 := hnorm.2.2.2
  simp only [Fin.sum_univ_four] at hcount hsum
  have habc : validNormalizedABC 63 (k 0) (k 1) (k 3) = true := by
    have h0 := hk_le 0
    have h1 := hk_le 1
    unfold validNormalizedABC
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨h0, h1⟩, hk30⟩, by omega⟩, ?_⟩
    have hlam : k 0 + 2 * k 1 + k 3 - 63 = lam := by omega
    rw [← hlam, ← hk12] at hcount
    omega
  have hk_eq : k = ![k 0, k 1, k 1, k 3] := by
    ext i; fin_cases i <;> simp [hk12]
  rcases validNormalizedABC_63_imp habc with
    ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩
  · have hlam : lam = 50 := by omega
    rw [hk_eq, h0, h1, h3, hlam]
    exact ⟨⟨pdf_63_31_26_26_30_sss, pdf_63_31_26_26_30_sss_spec.1,
        pdf_63_31_26_26_30_sss_spec.2.1, pdf_63_31_26_26_30_sss_spec.2.2.1.1⟩,
      ⟨pdf_63_31_26_26_30_sss, pdf_63_31_26_26_30_sss_spec.1,
        pdf_63_31_26_26_30_sss_spec.2.1, pdf_63_31_26_26_30_sss_spec.2.2.1.2.2⟩⟩
  · have hlam : lam = 51 := by omega
    rw [hk_eq, h0, h1, h3, hlam]
    exact ⟨⟨pdf_63_30_30_30_24_sxx, pdf_63_30_30_30_24_sxx_spec.1,
        pdf_63_30_30_30_24_sxx_spec.2.1, pdf_63_30_30_30_24_sxx_spec.2.2.1.1⟩,
      ⟨pdf_63_30_30_30_24_xxs, pdf_63_30_30_30_24_xxs_spec.1,
        pdf_63_30_30_30_24_xxs_spec.2.1, pdf_63_30_30_30_24_xxs_spec.2.2.1.2.2⟩⟩
  · have hlam : lam = 48 := by omega
    rw [hk_eq, h0, h1, h3, hlam]
    exact ⟨⟨pdf_63_30_27_27_27_sxx, pdf_63_30_27_27_27_sxx_spec.1,
        pdf_63_30_27_27_27_sxx_spec.2.1, pdf_63_30_27_27_27_sxx_spec.2.2.1.1⟩,
      ⟨pdf_63_30_27_27_27_xxs, pdf_63_30_27_27_27_xxs_spec.1,
        pdf_63_30_27_27_27_xxs_spec.2.1, pdf_63_30_27_27_27_xxs_spec.2.2.1.2.2⟩⟩
  · have hlam : lam = 52 := by omega
    rw [hk_eq, h0, h1, h3, hlam]
    exact ⟨⟨pdf_63_29_31_31_24_sxx, pdf_63_29_31_31_24_sxx_spec.1,
        pdf_63_29_31_31_24_sxx_spec.2.1, pdf_63_29_31_31_24_sxx_spec.2.2.1⟩,
      ⟨pdf_63_29_31_31_24_xxs, pdf_63_29_31_31_24_xxs_spec.1,
        pdf_63_29_31_31_24_xxs_spec.2.1, pdf_63_29_31_31_24_xxs_spec.2.2.2.2⟩⟩
  · have hlam : lam = 51 := by omega
    rw [hk_eq, h0, h1, h3, hlam]
    exact ⟨⟨pdf_63_27_31_31_25_sxx, pdf_63_27_31_31_25_sxx_spec.1,
        pdf_63_27_31_31_25_sxx_spec.2.1, pdf_63_27_31_31_25_sxx_spec.2.2.1.1⟩,
      ⟨pdf_63_27_31_31_25_xxs, pdf_63_27_31_31_25_xxs_spec.1,
        pdf_63_27_31_31_25_xxs_spec.2.1, pdf_63_27_31_31_25_xxs_spec.2.2.2.2⟩⟩
  · have hlam : lam = 48 := by omega
    rw [hk_eq, h0, h1, h3, hlam]
    exact ⟨⟨pdf_63_27_29_29_26_sxx, pdf_63_27_29_29_26_sxx_spec.1,
        pdf_63_27_29_29_26_sxx_spec.2.1, pdf_63_27_29_29_26_sxx_spec.2.2.1.1⟩,
      ⟨pdf_63_27_29_29_26_xxs, pdf_63_27_29_29_26_xxs_spec.1,
        pdf_63_27_29_29_26_xxs_spec.2.1, pdf_63_27_29_29_26_xxs_spec.2.2.2.2⟩⟩

end ConjectureVerification61To63

end

end Papers.arxiv_2101_05429
