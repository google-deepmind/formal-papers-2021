module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "A propos des nombres de
   Conway: Lettre \`a un ami", arXiv:2101.11790 (v2), https://arxiv.org/abs/2101.11790. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11790.RingStructure
public import Mathlib.Algebra.Field.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Conway Multiplicative Inverse, Ordered Field Structure, and Dextronomes

This module formalizes the multiplicative inverse, ordered field structure, setwise product and
inverse operations, and characteristic positive names (dextronomes) on `SurrealNumber.{u}` from
Section 6 (*La multiplication*) of Labib Haddad's *A propos des nombres de Conway : Lettre à un
ami* (`arXiv:2101.11790v2`). All results are proved under standard Lean axioms.

## Main declarations

- `SurrealNumber.instInv`, `SurrealNumber.instField`: Conway's recursive multiplicative inverse
  and the commutative field structure on `SurrealNumber.{u}` (forming a totally ordered field
  together with `SurrealNumber.instIsStrictOrderedRing`).
- `SurrealNumber.half_mul_two`, `SurrealNumber.half_eq_two_inv`, `SurrealNumber.inv_two`:
  `half * two = 1` and `two⁻¹ = half`.
- `SurrealNumber.setMulEl`, `SurrealNumber.elMulSet`, `SurrealNumber.setMulSet`,
  `SurrealNumber.setInv`: setwise multiplication and inversion on `Set SurrealNumber.{u}`.
- `SurrealNumber.conwayInvName`, `SurrealNumber.conwayInvName_isNameOf`: Conway's inductive
  inverse name `{E | F}` naming `a⁻¹` for `0 < a`.
- `SurrealNumber.IsDextronome`, `SurrealNumber.dextronome_bounds`,
  `SurrealNumber.exists_dextronome_of_pos`, `SurrealNumber.exists_dextronome_iff_pos`:
  characteristic names `{X | Y}` of positive Conway numbers satisfying `0 < X < a < Y` with
  nonempty `X`.

## Source correspondence

- `Conway.tex` lines 633–635: existence of multiplicative inverses `x * (1 / x) = 1` for `x ≠ 0`
  and the ordered field axioms.
- `Conway.tex` lines 639–640: dextronomes `{X | Y}` for `a > 0` (`Y > a > X > 0`).
- `Conway.tex` lines 653–663: setwise multiplication `X * Y` and inverse name `{E | F}` for
  `a > 0`.

## Formalization Notes

None in this module; see `Papers/arxiv_2101_11790/README.md` (`## Formalization Notes`) for
`Conway.tex` lines 639–640, 657–658, and 663.
-/

public section

namespace Papers.arxiv_2101_11790

universe u

namespace SurrealNumber

/-! ### Conway's Recursive Multiplicative Inverse -/

private noncomputable def invStep (a : SurrealNumber.{u})
    (rec : ∀ x : SurrealNumber.{u}, gen x < gen a → SurrealNumber.{u}) :
    ℕ → Set SurrealNumber.{u} × Set SurrealNumber.{u}
  | 0 => ({0}, ∅)
  | n + 1 =>
    let p := invStep a rec n
    let g : Total (gen a) → SurrealNumber.{u} → SurrealNumber.{u} :=
      fun t z ↦ (1 + (t.val - a) * z) * rec t.val t.gen_lt
    let Lpos : Set (Total (gen a)) := {t | t ∈ leftSet a ∧ 0 < t.val}
    (p.1 ∪ Set.image2 g (rightSet a) p.1 ∪ Set.image2 g Lpos p.2,
     p.2 ∪ Set.image2 g Lpos p.1 ∪ Set.image2 g (rightSet a) p.2)

private theorem small_invStep (a : SurrealNumber.{u})
    (rec : ∀ x : SurrealNumber.{u}, gen x < gen a → SurrealNumber.{u}) :
    ∀ n : ℕ, Small.{u} (invStep a rec n).1 ∧ Small.{u} (invStep a rec n).2
  | 0 => ⟨by dsimp only [invStep]; exact small_single 0,
      by dsimp only [invStep]; infer_instance⟩
  | n + 1 => by
    have ih := small_invStep a rec n
    have _ := ih.1
    have _ := ih.2
    have _ : Small.{u} (rightSet a) := small_of_injective Subtype.val_injective
    have _ : Small.{u} {t : Total (gen a) | t ∈ leftSet a ∧ 0 < t.val} :=
      small_of_injective Subtype.val_injective
    let g : Total (gen a) → SurrealNumber.{u} → SurrealNumber.{u} :=
      fun t z ↦ (1 + (t.val - a) * z) * rec t.val t.gen_lt
    have _ := small_image2 g (rightSet a) (invStep a rec n).1
    have _ := small_image2 g {t : Total (gen a) | t ∈ leftSet a ∧ 0 < t.val} (invStep a rec n).2
    have _ := small_image2 g {t : Total (gen a) | t ∈ leftSet a ∧ 0 < t.val} (invStep a rec n).1
    have _ := small_image2 g (rightSet a) (invStep a rec n).2
    exact ⟨by dsimp only [invStep]; infer_instance, by dsimp only [invStep]; infer_instance⟩

private noncomputable def invPosRec (a : SurrealNumber.{u})
    (rec : ∀ x : SurrealNumber.{u}, gen x < gen a → SurrealNumber.{u}) :
    SurrealNumber.{u} :=
  let E : Set SurrealNumber.{u} := ⋃ n, (invStep a rec n).1
  let F : Set SurrealNumber.{u} := ⋃ n, (invStep a rec n).2
  have _ : ∀ n, Small.{u} (invStep a rec n).1 := fun n ↦ (small_invStep a rec n).1
  have _ : ∀ n, Small.{u} (invStep a rec n).2 := fun n ↦ (small_invStep a rec n).2
  have hE : Small.{u} E := small_iUnion _
  have hF : Small.{u} F := small_iUnion _
  by
    classical
    exact if h : SetLtSet E F then @mediator E F hE hF h else 0

private noncomputable def invPosRaw : SurrealNumber.{u} → SurrealNumber.{u} :=
  WellFounded.fix (InvImage.wf gen Ordinal.lt_wf) invPosRec

private noncomputable def invSetPair (a : SurrealNumber.{u}) (n : ℕ) :
    Set SurrealNumber.{u} × Set SurrealNumber.{u} :=
  invStep a (fun x _ ↦ invPosRaw x) n

private noncomputable def invLeftSet (a : SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  ⋃ n, (invSetPair a n).1

private noncomputable def invRightSet (a : SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  ⋃ n, (invSetPair a n).2

private instance small_invLeftSet (a : SurrealNumber.{u}) : Small.{u} (invLeftSet a) := by
  have _ : ∀ n, Small.{u} (invSetPair a n).1 := fun n ↦ (small_invStep a _ n).1
  exact small_iUnion _

private instance small_invRightSet (a : SurrealNumber.{u}) : Small.{u} (invRightSet a) := by
  have _ : ∀ n, Small.{u} (invSetPair a n).2 := fun n ↦ (small_invStep a _ n).2
  exact small_iUnion _

private theorem zero_mem_invLeftSet (a : SurrealNumber.{u}) :
    (0 : SurrealNumber.{u}) ∈ invLeftSet a :=
  Set.mem_iUnion.mpr ⟨0, Set.mem_singleton 0⟩

private theorem inv_step_ring_id (a t z tinv : SurrealNumber.{u}) (ht : t * tinv = 1) :
    t * (a * ((1 + (t - a) * z) * tinv) - 1) = -((t - a) * (1 - a * z)) := by
  calc
    t * (a * ((1 + (t - a) * z) * tinv) - 1)
      = a * (1 + (t - a) * z) * (t * tinv) - t := by ring
    _ = a * (1 + (t - a) * z) * 1 - t := by rw [ht]
    _ = -((t - a) * (1 - a * z)) := by ring

private theorem mul_inv_step_term (a t z tinv : SurrealNumber.{u}) (ht : t * tinv = 1) :
    t * ((1 + (t - a) * z) * tinv) = 1 + t * z - a * z := by
  calc
    t * ((1 + (t - a) * z) * tinv)
      = (1 + (t - a) * z) * (t * tinv) := by ring
    _ = (1 + (t - a) * z) * 1 := by rw [ht]
    _ = 1 + t * z - a * z := by ring

private theorem lt_one_of_pos_mul_sub_neg {t x : SurrealNumber.{u}} (ht : 0 < t)
    (h : t * (x - 1) < 0) : x < 1 := by
  rw [← sub_neg]
  by_contra hge
  push Not at hge
  exact not_le_of_gt h (mul_nonneg (le_of_lt ht) hge)

private theorem one_lt_of_pos_mul_sub_pos {t x : SurrealNumber.{u}} (ht : 0 < t)
    (h : 0 < t * (x - 1)) : 1 < x := by
  rw [← sub_pos]
  by_contra hle
  push Not at hle
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hle) h

private theorem invSetPair_bounds_aux {a : SurrealNumber.{u}} (ha : 0 < a)
    (ih : ∀ x : SurrealNumber.{u}, gen x < gen a → 0 < x →
      0 < invPosRaw x ∧ x * invPosRaw x = 1) :
    ∀ n : ℕ,
      (∀ l ∈ (invSetPair a n).1, a * l < 1) ∧
      (∀ r ∈ (invSetPair a n).2, 1 < a * r)
  | 0 => by
    refine ⟨?_, fun _ h ↦ False.elim h⟩
    rintro l rfl
    simpa only [SurrealNumber.mul_zero] using zero_lt_one
  | n + 1 => by
    obtain ⟨ihL, ihR⟩ := invSetPair_bounds_aux ha ih n
    have ht_right : ∀ t ∈ rightSet a,
        0 < t.val ∧ 0 < t.val - a ∧ t.val * invPosRaw t.val = 1 := by
      intro t ht
      have hta : a < t.val := mem_rightSet_iff.mp ht
      have ht0 : 0 < t.val := lt_trans ha hta
      exact ⟨ht0, sub_pos.mpr hta, (ih t.val t.gen_lt ht0).2⟩
    have ht_left : ∀ t ∈ leftSet a, 0 < t.val →
        0 < -(t.val - a) ∧ t.val * invPosRaw t.val = 1 := by
      intro t ht ht0
      have hta : t.val < a := lt_of_le_of_gen_lt t.gen_lt (mem_leftSet_iff.mp ht)
      exact ⟨neg_pos.mpr (sub_neg.mpr hta), (ih t.val t.gen_lt ht0).2⟩
    refine ⟨?_, ?_⟩
    · rintro z ((hl | ⟨t, ht, l, hl, rfl⟩) | ⟨t, ⟨ht, ht0⟩, r, hr, rfl⟩)
      · exact ihL z hl
      · obtain ⟨ht0, hta, hinv⟩ := ht_right t ht
        refine lt_one_of_pos_mul_sub_neg ht0 ?_
        rw [inv_step_ring_id a t.val l (invPosRaw t.val) hinv]
        exact neg_lt_zero.mpr (SurrealNumber.mul_pos hta (sub_pos.mpr (ihL l hl)))
      · obtain ⟨hta, hinv⟩ := ht_left t ht ht0
        refine lt_one_of_pos_mul_sub_neg ht0 ?_
        rw [inv_step_ring_id a t.val r (invPosRaw t.val) hinv]
        have heq : -((t.val - a) * (1 - a * r)) = -( (-(t.val - a)) * (a * r - 1) ) := by ring
        rw [heq]
        exact neg_lt_zero.mpr (SurrealNumber.mul_pos hta (sub_pos.mpr (ihR r hr)))
    · rintro z ((hr | ⟨t, ⟨ht, ht0⟩, l, hl, rfl⟩) | ⟨t, ht, r, hr, rfl⟩)
      · exact ihR z hr
      · obtain ⟨hta, hinv⟩ := ht_left t ht ht0
        refine one_lt_of_pos_mul_sub_pos ht0 ?_
        rw [inv_step_ring_id a t.val l (invPosRaw t.val) hinv]
        have heq : -((t.val - a) * (1 - a * l)) = -(t.val - a) * (1 - a * l) := by ring
        rw [heq]
        exact SurrealNumber.mul_pos hta (sub_pos.mpr (ihL l hl))
      · obtain ⟨ht0, hta, hinv⟩ := ht_right t ht
        refine one_lt_of_pos_mul_sub_pos ht0 ?_
        rw [inv_step_ring_id a t.val r (invPosRaw t.val) hinv]
        have heq : -((t.val - a) * (1 - a * r)) = (t.val - a) * (a * r - 1) := by ring
        rw [heq]
        exact SurrealNumber.mul_pos hta (sub_pos.mpr (ihR r hr))

private theorem eq_one_of_gen_eq_one_of_pos {w : SurrealNumber.{u}} (hg : gen w = 1)
    (hpos : 0 < w) : w = 1 := by
  refine ext_of_gen_eq (hg.trans gen_one.symm) (fun u hu ↦ ?_)
  rw [hg, Order.lt_one_iff] at hu
  rw [eq_zero_of_gen_eq_zero hu]
  exact iff_of_true (le_of_lt hpos) (le_of_lt zero_lt_one)

private theorem invPosRaw_spec_aux :
    ∀ α : Ordinal.{u}, ∀ a : SurrealNumber.{u}, gen a = α → 0 < a →
      0 < invPosRaw a ∧ a * invPosRaw a = 1 := by
  intro α
  refine WellFoundedLT.induction (motive := fun α : Ordinal.{u} ↦
    ∀ a : SurrealNumber.{u}, gen a = α → 0 < a → 0 < invPosRaw a ∧ a * invPosRaw a = 1) α ?_
  intro α ih a ha_gen ha
  have ih' : ∀ x : SurrealNumber.{u}, gen x < gen a → 0 < x →
      0 < invPosRaw x ∧ x * invPosRaw x = 1 := fun x hx hx0 ↦
    ih (gen x) (ha_gen ▸ hx) x rfl hx0
  have hL_bnd : ∀ l ∈ invLeftSet a, a * l < 1 := by
    rintro l hl
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hl
    exact (invSetPair_bounds_aux ha ih' n).1 l hn
  have hR_bnd : ∀ r ∈ invRightSet a, 1 < a * r := by
    rintro r hr
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hr
    exact (invSetPair_bounds_aux ha ih' n).2 r hn
  have hEF : SetLtSet (invLeftSet a) (invRightSet a) := by
    rw [setLtSet_def]
    intro l hl r hr
    have hmul : a * l < a * r := lt_trans (hL_bnd l hl) (hR_bnd r hr)
    rcases lt_trichotomy l r with hlr | rfl | hrl
    · exact hlr
    · exact False.elim (lt_irrefl _ hmul)
    · exact False.elim (lt_asymm hmul (mul_lt_mul_of_pos_left hrl ha))
  have hb_eq : invPosRaw a =
      @mediator (invLeftSet a) (invRightSet a) (small_invLeftSet a) (small_invRightSet a) hEF := by
    classical
    rw [invPosRaw, WellFounded.fix_eq]
    change (if h : SetLtSet (invLeftSet a) (invRightSet a) then
      @mediator (invLeftSet a) (invRightSet a)
        (small_invLeftSet a) (small_invRightSet a) h else 0) = _
    rw [dite_eq_left hEF]
  let b := invPosRaw a
  have hb_int : b ∈ setOpenInterval (invLeftSet a) (invRightSet a) := by
    change invPosRaw a ∈ setOpenInterval (invLeftSet a) (invRightSet a)
    rw [hb_eq]
    exact @mediator_mem_setOpenInterval _ _ (small_invLeftSet a) (small_invRightSet a) hEF
  have hb_int' := mem_setOpenInterval_iff.mp hb_int
  rw [setLtEl_def, elLtSet_def] at hb_int'
  have hb_pos : 0 < b := hb_int'.1 0 (zero_mem_invLeftSet a)
  let Lpos : Set (Total (gen a)) := {t | t ∈ leftSet a ∧ 0 < t.val}
  let n₁L : Set SurrealNumber.{u} := {0} ∪ Total.val '' Lpos
  let n₁R : Set SurrealNumber.{u} := Total.val '' rightSet a
  have hLpos_small : Small.{u} Lpos := small_of_injective Subtype.val_injective
  have hn₁L_small : Small.{u} n₁L := by
    have _ := small_single (0 : SurrealNumber.{u})
    have _ := small_image Total.val Lpos
    infer_instance
  have hn₁R_small : Small.{u} n₁R := small_image Total.val (rightSet a)
  have hn₁_lt : SetLtSet n₁L n₁R := by
    refine SetLtEl.trans_elLtSet (z := a) ?_ ?_
    · rw [setLtEl_def]
      rintro x (rfl | ⟨t, ⟨ht, _⟩, rfl⟩)
      · exact ha
      · exact lt_of_le_of_gen_lt t.gen_lt (mem_leftSet_iff.mp ht)
    · rw [elLtSet_def]
      rintro y ⟨t, ht, rfl⟩
      exact mem_rightSet_iff.mp ht
  let n₁ : Name.{u} := ⟨n₁L, n₁R, hn₁L_small, hn₁R_small, hn₁_lt⟩
  have hn₁ : n₁.IsNameOf a := by
    rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def,
      cutOf_left, cutOf_right]
    refine ⟨⟨?_, ?_⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rintro x (rfl | ⟨t, ⟨ht, _⟩, rfl⟩)
      · exact ha
      · exact lt_of_le_of_gen_lt t.gen_lt (mem_leftSet_iff.mp ht)
    · rintro y ⟨t, ht, rfl⟩
      exact mem_rightSet_iff.mp ht
    · rcases le_or_gt t.val 0 with ht0 | ht0
      · exact ⟨0, Or.inl rfl, ht0⟩
      · exact ⟨t.val, Or.inr ⟨t, ⟨ht, ht0⟩, rfl⟩, le_rfl⟩
    · exact ⟨t.val, ⟨t, ht, rfl⟩, le_rfl⟩
  let n₂ : Name.{u} :=
    ⟨invLeftSet a, invRightSet a, small_invLeftSet a, small_invRightSet a, hEF⟩
  have hn₂ : n₂.IsNameOf b := by
    rw [Name.isNameOf_iff, Name.val_def]
    exact hb_eq.symm
  have hmul_name := mulName_isNameOf n₁ n₂ a b hn₁ hn₂
  have h1_int : (1 : SurrealNumber.{u}) ∈
      setOpenInterval (mulName n₁ n₂ a b hn₁ hn₂).left (mulName n₁ n₂ a b hn₁ hn₂).right := by
    rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, mulName_left, mulName_right,
      mulNameLeft_def, mulNameRight_def]
    refine ⟨?_, ?_⟩
    · rintro z (⟨x, hx, y, hy, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
      · rcases hx with rfl | ⟨t, ⟨ht, ht0⟩, rfl⟩
        · simpa using hL_bnd y hy
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
          have hmem : (1 + (t.val - a) * y) * invPosRaw t.val ∈ invRightSet a :=
            Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ⟨t, ⟨ht, ht0⟩, y, hn, rfl⟩)⟩
          have hlt := mul_lt_mul_of_pos_left (hb_int'.2 _ hmem) ht0
          rw [mul_inv_step_term a t.val y (invPosRaw t.val) (ih' t.val t.gen_lt ht0).2,
            lt_sub_iff_add_lt] at hlt
          rwa [sub_lt_iff_lt_add]
      · rcases hu with ⟨t, ht, rfl⟩
        have hta : a < t.val := mem_rightSet_iff.mp ht
        have ht0 : 0 < t.val := lt_trans ha hta
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
        have hmem : (1 + (t.val - a) * v) * invPosRaw t.val ∈ invRightSet a :=
          Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨t, ht, v, hn, rfl⟩⟩
        have hlt := mul_lt_mul_of_pos_left (hb_int'.2 _ hmem) ht0
        rw [mul_inv_step_term a t.val v (invPosRaw t.val) (ih' t.val t.gen_lt ht0).2,
          lt_sub_iff_add_lt] at hlt
        rwa [sub_lt_iff_lt_add]
    · rintro z (⟨x, hx, v, hv, rfl⟩ | ⟨u, hu, y, hy, rfl⟩)
      · rcases hx with rfl | ⟨t, ⟨ht, ht0⟩, rfl⟩
        · simpa using hR_bnd v hv
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
          have hmem : (1 + (t.val - a) * v) * invPosRaw t.val ∈ invLeftSet a :=
            Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨t, ⟨ht, ht0⟩, v, hn, rfl⟩⟩
          have hlt := mul_lt_mul_of_pos_left (hb_int'.1 _ hmem) ht0
          rw [mul_inv_step_term a t.val v (invPosRaw t.val) (ih' t.val t.gen_lt ht0).2,
            sub_lt_iff_lt_add] at hlt
          rwa [lt_sub_iff_add_lt]
      · rcases hu with ⟨t, ht, rfl⟩
        have hta : a < t.val := mem_rightSet_iff.mp ht
        have ht0 : 0 < t.val := lt_trans ha hta
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        have hmem : (1 + (t.val - a) * y) * invPosRaw t.val ∈ invLeftSet a :=
          Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ⟨t, ht, y, hn, rfl⟩)⟩
        have hlt := mul_lt_mul_of_pos_left (hb_int'.1 _ hmem) ht0
        rw [mul_inv_step_term a t.val y (invPosRaw t.val) (ih' t.val t.gen_lt ht0).2,
          sub_lt_iff_lt_add] at hlt
        rwa [lt_sub_iff_add_lt]
  have hgen_le : gen (a * b) ≤ 1 := by
    have hg := (mulName n₁ n₂ a b hn₁ hn₂).gen_val_le h1_int
    rw [(Name.isNameOf_iff _ _).mp hmul_name, gen_one] at hg
    exact hg
  have hab_pos : 0 < a * b := SurrealNumber.mul_pos ha hb_pos
  have hgen_pos : 0 < gen (a * b) := by
    by_contra hle
    push Not at hle
    have h0 : gen (a * b) = 0 := le_antisymm hle (zero_le)
    exact ne_of_gt hab_pos (eq_zero_of_gen_eq_zero h0)
  have hgen_one : gen (a * b) = 1 := le_antisymm hgen_le (Order.one_le_iff_pos.mpr hgen_pos)
  exact ⟨hb_pos, eq_one_of_gen_eq_one_of_pos hgen_one hab_pos⟩

private theorem invPosRaw_spec {a : SurrealNumber.{u}} (ha : 0 < a) :
    0 < invPosRaw a ∧ a * invPosRaw a = 1 :=
  invPosRaw_spec_aux (gen a) a rfl ha

private theorem invSetPair_setLtSet {a : SurrealNumber.{u}} (ha : 0 < a) :
    SetLtSet (invLeftSet a) (invRightSet a) := by
  have ih : ∀ x : SurrealNumber.{u}, gen x < gen a → 0 < x →
      0 < invPosRaw x ∧ x * invPosRaw x = 1 := fun x _ hx ↦ invPosRaw_spec hx
  rw [setLtSet_def]
  intro l hl r hr
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hl
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hr
  have hmul : a * l < a * r :=
    lt_trans ((invSetPair_bounds_aux ha ih m).1 l hm) ((invSetPair_bounds_aux ha ih k).2 r hk)
  rcases lt_trichotomy l r with hlr | rfl | hrl
  · exact hlr
  · exact False.elim (lt_irrefl _ hmul)
  · exact False.elim (lt_asymm hmul (mul_lt_mul_of_pos_left hrl ha))

/-! ### Multiplicative Inverse and Field Structure (`Conway.tex` lines 633–635) -/

/-- Conway's multiplicative inverse on `SurrealNumber.{u}` (`Conway.tex` line 633). -/
noncomputable def inv (a : SurrealNumber.{u}) : SurrealNumber.{u} := by
  classical
  exact if 0 < a then invPosRaw a else if a < 0 then -invPosRaw (-a) else 0

/-- Multiplicative inverse instance on `SurrealNumber.{u}`. -/
noncomputable instance instInv : Inv SurrealNumber.{u} where
  inv := inv

theorem inv_def (a : SurrealNumber.{u}) : a⁻¹ = inv a := by rfl

theorem inv_of_pos {a : SurrealNumber.{u}} (ha : 0 < a) : 0 < a⁻¹ ∧ a * a⁻¹ = 1 := by
  classical
  have h : a⁻¹ = invPosRaw a := by
    change (if 0 < a then invPosRaw a else if a < 0 then -invPosRaw (-a) else 0) = _
    split_ifs
    rfl
  rw [h]
  exact invPosRaw_spec ha

protected theorem inv_zero : (0 : SurrealNumber.{u})⁻¹ = 0 := by
  classical
  change (if 0 < (0 : SurrealNumber.{u}) then invPosRaw 0
    else if (0 : SurrealNumber.{u}) < 0 then -invPosRaw (-0) else 0) = 0
  split_ifs with h
  · exact False.elim (lt_irrefl 0 h)
  · rfl

protected theorem mul_inv_cancel {a : SurrealNumber.{u}} (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  classical
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · have hpos' : 0 < -a := neg_pos.mpr hneg
    have h : a⁻¹ = -invPosRaw (-a) := by
      change (if 0 < a then invPosRaw a else if a < 0 then -invPosRaw (-a) else 0) = _
      split_ifs with h1
      · exact False.elim (lt_asymm h1 hneg)
      · rfl
    rw [h]
    calc
      a * -invPosRaw (-a) = (-a) * invPosRaw (-a) := by ring
      _ = 1 := (invPosRaw_spec hpos').2
  · exact absurd rfl ha
  · exact (inv_of_pos hpos).2

/-- `SurrealNumber.{u}` forms a commutative field under Conway addition and multiplication
(`Conway.tex` lines 633–635). -/
noncomputable instance instField : Field SurrealNumber.{u} where
  exists_pair_ne := ⟨0, 1, ne_of_lt zero_lt_one⟩
  mul_inv_cancel _ ha := SurrealNumber.mul_inv_cancel ha
  inv_zero := SurrealNumber.inv_zero
  nnqsmul := _
  qsmul := _

/-- `1/2 * 2 = 1` (`Conway.tex` lines 381, 633). -/
@[simp]
theorem half_mul_two : (half : SurrealNumber.{u}) * two = 1 := by
  rw [← one_add_one, mul_add, mul_one, half_add_half]

/-- `1/2 = 2⁻¹`. -/
theorem half_eq_two_inv : (half : SurrealNumber.{u}) = two⁻¹ :=
  eq_inv_of_mul_eq_one_left half_mul_two

/-- `2⁻¹ = 1/2`. -/
@[simp]
theorem inv_two : (two : SurrealNumber.{u})⁻¹ = half :=
  half_eq_two_inv.symm

/-! ### Setwise Multiplication, Setwise Inversion, and Conway Inverse Name -/

/-- Setwise right multiplication `X * a = {x * a | x ∈ X}` (`Conway.tex` line 558). -/
noncomputable def setMulEl (X : Set SurrealNumber.{u}) (a : SurrealNumber.{u}) :
    Set SurrealNumber.{u} :=
  (· * a) '' X

/-- Setwise left multiplication `a * Y = {a * y | y ∈ Y}` (`Conway.tex` line 558). -/
noncomputable def elMulSet (a : SurrealNumber.{u}) (Y : Set SurrealNumber.{u}) :
    Set SurrealNumber.{u} :=
  (a * ·) '' Y

/-- Setwise product `X * Y = {x * y | x ∈ X, y ∈ Y}` (`Conway.tex` line 654). -/
noncomputable def setMulSet (X Y : Set SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  {z | ∃ x ∈ X, ∃ y ∈ Y, x * y = z}

/-- Setwise inverse `X⁻¹ = {x⁻¹ | x ∈ X}`. -/
noncomputable def setInv (X : Set SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  Inv.inv '' X

theorem setMulEl_def (X : Set SurrealNumber.{u}) (a : SurrealNumber.{u}) :
    setMulEl X a = (· * a) '' X := by rfl

theorem elMulSet_def (a : SurrealNumber.{u}) (Y : Set SurrealNumber.{u}) :
    elMulSet a Y = (a * ·) '' Y := by rfl

theorem setMulSet_def (X Y : Set SurrealNumber.{u}) :
    setMulSet X Y = {z | ∃ x ∈ X, ∃ y ∈ Y, x * y = z} := by rfl

theorem setInv_def (X : Set SurrealNumber.{u}) : setInv X = Inv.inv '' X := by rfl

@[simp]
theorem mem_setMulEl_iff {X : Set SurrealNumber.{u}} {a z : SurrealNumber.{u}} :
    z ∈ setMulEl X a ↔ ∃ x ∈ X, x * a = z :=
  Set.mem_image _ _ _

@[simp]
theorem mem_elMulSet_iff {a : SurrealNumber.{u}} {Y : Set SurrealNumber.{u}}
    {z : SurrealNumber.{u}} : z ∈ elMulSet a Y ↔ ∃ y ∈ Y, a * y = z :=
  Set.mem_image _ _ _

@[simp]
theorem mem_setMulSet_iff {X Y : Set SurrealNumber.{u}} {z : SurrealNumber.{u}} :
    z ∈ setMulSet X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x * y = z :=
  Iff.rfl

@[simp]
theorem mem_setInv_iff {X : Set SurrealNumber.{u}} {z : SurrealNumber.{u}} :
    z ∈ setInv X ↔ ∃ x ∈ X, x⁻¹ = z :=
  Set.mem_image _ _ _

theorem mul_mem_setMulEl {X : Set SurrealNumber.{u}} {x : SurrealNumber.{u}} (hx : x ∈ X)
    (a : SurrealNumber.{u}) : x * a ∈ setMulEl X a :=
  ⟨x, hx, rfl⟩

theorem mul_mem_elMulSet (a : SurrealNumber.{u}) {Y : Set SurrealNumber.{u}}
    {y : SurrealNumber.{u}} (hy : y ∈ Y) : a * y ∈ elMulSet a Y :=
  ⟨y, hy, rfl⟩

theorem mul_mem_setMulSet {X Y : Set SurrealNumber.{u}} {x y : SurrealNumber.{u}}
    (hx : x ∈ X) (hy : y ∈ Y) : x * y ∈ setMulSet X Y :=
  ⟨x, hx, y, hy, rfl⟩

theorem inv_mem_setInv {X : Set SurrealNumber.{u}} {x : SurrealNumber.{u}} (hx : x ∈ X) :
    x⁻¹ ∈ setInv X :=
  ⟨x, hx, rfl⟩

instance small_setMulEl (X : Set SurrealNumber.{u}) [Small.{u} X] (a : SurrealNumber.{u}) :
    Small.{u} (setMulEl X a) :=
  small_image (· * a) X

instance small_elMulSet (a : SurrealNumber.{u}) (Y : Set SurrealNumber.{u}) [Small.{u} Y] :
    Small.{u} (elMulSet a Y) :=
  small_image (a * ·) Y

instance small_setMulSet (X Y : Set SurrealNumber.{u}) [Small.{u} X] [Small.{u} Y] :
    Small.{u} (setMulSet X Y) :=
  small_image2 (· * ·) X Y

instance small_setInv (X : Set SurrealNumber.{u}) [Small.{u} X] :
    Small.{u} (setInv X) :=
  small_image Inv.inv X

@[simp]
theorem setMulEl_empty (a : SurrealNumber.{u}) : setMulEl ∅ a = ∅ := Set.image_empty _

@[simp]
theorem elMulSet_empty (a : SurrealNumber.{u}) : elMulSet a ∅ = ∅ := Set.image_empty _

@[simp]
theorem setMulSet_empty_left (Y : Set SurrealNumber.{u}) : setMulSet ∅ Y = ∅ := by
  ext z; simp

@[simp]
theorem setMulSet_empty_right (X : Set SurrealNumber.{u}) : setMulSet X ∅ = ∅ := by
  ext z; simp

@[simp]
theorem setInv_empty : setInv (∅ : Set SurrealNumber.{u}) = ∅ := Set.image_empty _

@[simp]
theorem setMulEl_one (X : Set SurrealNumber.{u}) : setMulEl X 1 = X := by ext z; simp

@[simp]
theorem one_elMulSet (Y : Set SurrealNumber.{u}) : elMulSet 1 Y = Y := by ext z; simp

theorem setMulEl_comm (X : Set SurrealNumber.{u}) (a : SurrealNumber.{u}) :
    setMulEl X a = elMulSet a X := by
  ext z; simp [mul_comm]

/-- Product of two sets of strictly positive Conway numbers is strictly positive
(`Conway.tex` line 655). -/
theorem elLtSet_zero_setMulSet {X Y : Set SurrealNumber.{u}} (hX : ElLtSet 0 X)
    (hY : ElLtSet 0 Y) : ElLtSet 0 (setMulSet X Y) := by
  rw [elLtSet_def] at hX hY ⊢
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact SurrealNumber.mul_pos (hX x hx) (hY y hy)

/-- Conway's inductive inverse name `{E | F}` for a strictly positive Conway number `a > 0`
(`Conway.tex` line 663). -/
noncomputable def conwayInvName (a : SurrealNumber.{u}) (ha : 0 < a) : Name.{u} where
  left := invLeftSet a
  right := invRightSet a
  small_left := small_invLeftSet a
  small_right := small_invRightSet a
  lt := invSetPair_setLtSet ha

theorem zero_mem_conwayInvName_left {a : SurrealNumber.{u}} (ha : 0 < a) :
    0 ∈ (conwayInvName a ha).left :=
  zero_mem_invLeftSet a

theorem mul_lt_one_of_mem_conwayInvName_left {a : SurrealNumber.{u}} (ha : 0 < a)
    {l : SurrealNumber.{u}} (hl : l ∈ (conwayInvName a ha).left) : a * l < 1 := by
  have ih : ∀ x : SurrealNumber.{u}, gen x < gen a → 0 < x →
      0 < invPosRaw x ∧ x * invPosRaw x = 1 := fun x _ hx ↦ invPosRaw_spec hx
  change l ∈ invLeftSet a at hl
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hl
  exact (invSetPair_bounds_aux ha ih n).1 l hn

theorem one_lt_mul_of_mem_conwayInvName_right {a : SurrealNumber.{u}} (ha : 0 < a)
    {r : SurrealNumber.{u}} (hr : r ∈ (conwayInvName a ha).right) : 1 < a * r := by
  have ih : ∀ x : SurrealNumber.{u}, gen x < gen a → 0 < x →
      0 < invPosRaw x ∧ x * invPosRaw x = 1 := fun x _ hx ↦ invPosRaw_spec hx
  change r ∈ invRightSet a at hr
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hr
  exact (invSetPair_bounds_aux ha ih n).2 r hn

/-- Conway's inductive inverse name `{E | F}` is a name of `a⁻¹` for every `0 < a`
(`Conway.tex` line 663). -/
theorem conwayInvName_isNameOf (a : SurrealNumber.{u}) (ha : 0 < a) :
    (conwayInvName a ha).IsNameOf a⁻¹ := by
  classical
  rw [Name.isNameOf_iff, Name.val_def]
  have hinv : a⁻¹ = invPosRaw a := by
    rw [inv_def]
    change (if 0 < a then invPosRaw a else if a < 0 then -invPosRaw (-a) else 0) = _
    split_ifs
    rfl
  rw [hinv, invPosRaw, WellFounded.fix_eq]
  change @mediator (invLeftSet a) (invRightSet a) (small_invLeftSet a) (small_invRightSet a)
      (invSetPair_setLtSet ha) =
    if h : SetLtSet (invLeftSet a) (invRightSet a) then
      @mediator (invLeftSet a) (invRightSet a) (small_invLeftSet a) (small_invRightSet a) h
    else 0
  exact (dite_eq_left (invSetPair_setLtSet ha)).symm

/-! ### Dextronomes (`Conway.tex` lines 639–640) -/

/-- A name `n = {X | Y}` of a strictly positive Conway number `a > 0` is a *dextronome* if
`0 < X` and `X` is nonempty (`Conway.tex` lines 639–640). -/
def IsDextronome (n : Name.{u}) (a : SurrealNumber.{u}) : Prop :=
  0 < a ∧ n.IsNameOf a ∧ ElLtSet 0 n.left ∧ n.left.Nonempty

/-- Definitional unfolding of `IsDextronome`. -/
theorem isDextronome_def (n : Name.{u}) (a : SurrealNumber.{u}) :
    IsDextronome n a = (0 < a ∧ n.IsNameOf a ∧ ElLtSet 0 n.left ∧ n.left.Nonempty) := by rfl

/-- Characterization of `IsDextronome`. -/
theorem isDextronome_iff (n : Name.{u}) (a : SurrealNumber.{u}) :
    IsDextronome n a ↔ 0 < a ∧ n.IsNameOf a ∧ ElLtSet 0 n.left ∧ n.left.Nonempty :=
  Iff.rfl

/-- A dextronome names a strictly positive Conway number. -/
theorem IsDextronome.pos {n : Name.{u}} {a : SurrealNumber.{u}} (h : IsDextronome n a) :
    0 < a :=
  h.1

/-- Underlying `Name.IsNameOf` witness of a dextronome. -/
theorem IsDextronome.isNameOf {n : Name.{u}} {a : SurrealNumber.{u}} (h : IsDextronome n a) :
    n.IsNameOf a :=
  h.2.1

/-- The left set of a dextronome consists of strictly positive Conway numbers. -/
theorem IsDextronome.elLtSet_left {n : Name.{u}} {a : SurrealNumber.{u}} (h : IsDextronome n a) :
    ElLtSet 0 n.left :=
  h.2.2.1

/-- The left set of a dextronome is nonempty. -/
theorem IsDextronome.left_nonempty {n : Name.{u}} {a : SurrealNumber.{u}}
    (h : IsDextronome n a) : n.left.Nonempty :=
  h.2.2.2

/-- Any name `{X | Y}` of `a > 0` with `0 < X` is a dextronome (since `0 ∈ leftSet a` forces
`X` to be nonempty by cofinality). -/
theorem IsDextronome.of_pos {n : Name.{u}} {a : SurrealNumber.{u}}
    (ha : 0 < a) (hn : n.IsNameOf a) (hpos : ElLtSet 0 n.left) :
    IsDextronome n a := by
  have hgen0 : gen (0 : SurrealNumber.{u}) < gen a := by
    rw [gen_zero]
    by_contra hle
    push Not at hle
    exact ne_of_gt ha (eq_zero_of_gen_eq_zero (le_antisymm hle zero_le))
  let t : Total (gen a) := ⟨0, hgen0⟩
  have ht : t ∈ (cutOf a).left := by
    rw [cutOf_left, mem_leftSet_iff]
    exact le_of_lt ha
  obtain ⟨x, hx, _⟩ := ((isNameOf_iff_witness n a).mp hn).2.1 t ht
  exact ⟨ha, hn, hpos, ⟨x, hx⟩⟩

/-- Any name `{X | Y}` of `a` with `0 < X` and `X` nonempty is a dextronome. -/
theorem IsDextronome.of_nonempty {n : Name.{u}} {a : SurrealNumber.{u}}
    (hn : n.IsNameOf a) (hpos : ElLtSet 0 n.left) (hne : n.left.Nonempty) :
    IsDextronome n a := by
  obtain ⟨x, hx⟩ := hne
  have ha_int := mem_setOpenInterval_iff.mp ((isNameOf_iff_witness n a).mp hn).1
  have ha : 0 < a := lt_trans (elLtSet_def.mp hpos x hx) (setLtEl_def.mp ha_int.1 x hx)
  exact ⟨ha, hn, hpos, ⟨x, hx⟩⟩

/-- No name of a nonpositive Conway number `a ≤ 0` is a dextronome. -/
theorem not_isDextronome_of_nonpos {n : Name.{u}} {a : SurrealNumber.{u}} (ha : a ≤ 0) :
    ¬ IsDextronome n a :=
  fun h ↦ not_lt_of_ge ha h.pos

/-- Every dextronome `{X | Y}` of `a` satisfies `0 < X < a < Y` (`Conway.tex` lines 639–640). -/
theorem dextronome_bounds {n : Name.{u}} {a : SurrealNumber.{u}} (h : IsDextronome n a) :
    ElLtSet 0 n.left ∧ SetLtEl n.left a ∧ ElLtSet a n.right := by
  have ha := mem_setOpenInterval_iff.mp ((isNameOf_iff_witness n a).mp h.isNameOf).1
  exact ⟨h.elLtSet_left, ha.1, ha.2⟩

/-- Every strictly positive Conway number `a > 0` admits a dextronome `{X | Y}`
(`Conway.tex` lines 639–640). -/
theorem exists_dextronome_of_pos {a : SurrealNumber.{u}} (ha : 0 < a) :
    ∃ n : Name.{u}, IsDextronome n a := by
  classical
  let X : Set SurrealNumber.{u} := (intimateName a).left ∩ openInterval 0 a
  by_cases hX : X.Nonempty
  · have hX_small : Small.{u} X := by
      have _ := (intimateName a).small_left
      exact small_subset Set.inter_subset_left
    have hX_lt : SetLtSet X (intimateName a).right := by
      have ha_int := mem_setOpenInterval_iff.mp
        ((isNameOf_iff_witness (intimateName a) a).mp (intimateName_isNameOf a)).1
      rw [setLtSet_def]
      intro x hx y hy
      exact lt_trans (mem_openInterval_iff.mp hx.2).2 (elLtSet_def.mp ha_int.2 y hy)
    let n : Name.{u} := ⟨X, (intimateName a).right, hX_small, (intimateName a).small_right, hX_lt⟩
    refine ⟨n, ha, ?_, ?_, hX⟩
    · refine isNameOf_of_mutuallyCofinal_mutuallyCoinitial n a ?_ ?_
      · rw [mutuallyCofinal_iff, isCofinalTo_iff, isCofinalTo_iff]
        refine ⟨fun x hx ↦ ⟨x, hx.1, le_rfl⟩, fun x hx ↦ ?_⟩
        rcases le_or_gt x 0 with hx0 | hx0
        · obtain ⟨x₀, hx₀⟩ := hX
          exact ⟨x₀, hx₀, le_trans hx0 (le_of_lt (mem_openInterval_iff.mp hx₀.2).1)⟩
        · have hxa : x < a := by
            have ha_int := mem_setOpenInterval_iff.mp
              ((isNameOf_iff_witness (intimateName a) a).mp (intimateName_isNameOf a)).1
            exact setLtEl_def.mp ha_int.1 x hx
          exact ⟨x, ⟨hx, mem_openInterval_iff.mpr ⟨hx0, hxa⟩⟩, le_rfl⟩
      · rw [mutuallyCoinitial_iff]
        exact ⟨IsCoinitialTo.refl _, IsCoinitialTo.refl _⟩
    · rw [elLtSet_def]
      intro x hx
      exact (mem_openInterval_iff.mp hx.2).1
  · have hhalf_a_pos : 0 < half * a := SurrealNumber.mul_pos zero_lt_half ha
    have hhalf_a_lt : half * a < a := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right half_lt_one ha
    have hlt : SetLtSet ({half * a} : Set SurrealNumber.{u}) (intimateName a).right := by
      have ha_int := mem_setOpenInterval_iff.mp
        ((isNameOf_iff_witness (intimateName a) a).mp (intimateName_isNameOf a)).1
      rw [setLtSet_def]
      rintro _ rfl y hy
      exact lt_trans hhalf_a_lt (elLtSet_def.mp ha_int.2 y hy)
    let n : Name.{u} :=
      ⟨{half * a}, (intimateName a).right, small_single _, (intimateName a).small_right, hlt⟩
    refine ⟨n, ha, ?_, ?_, ⟨half * a, rfl⟩⟩
    · rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def,
        cutOf_left, cutOf_right]
      have ha_int := mem_setOpenInterval_iff.mp
        ((isNameOf_iff_witness (intimateName a) a).mp (intimateName_isNameOf a)).1
      refine ⟨⟨by rintro _ rfl; exact hhalf_a_lt, elLtSet_def.mp ha_int.2⟩,
        fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · refine ⟨half * a, rfl, ?_⟩
        by_contra hnot
        push Not at hnot
        have ht0 : 0 < t.val := lt_trans hhalf_a_pos hnot
        have hta : t.val < a := lt_of_le_of_gen_lt t.gen_lt (mem_leftSet_iff.mp ht)
        have hmem_L : t.val ∈ (intimateName a).left := by
          rw [intimateName_left]
          exact ⟨t, ht, rfl⟩
        exact hX ⟨t.val, hmem_L, mem_openInterval_iff.mpr ⟨ht0, hta⟩⟩
      · refine ⟨t.val, ?_, le_rfl⟩
        change t.val ∈ (intimateName a).right
        rw [intimateName_right]
        exact ⟨t, ht, rfl⟩
    · rw [elLtSet_def]
      rintro _ rfl
      exact hhalf_a_pos

/-- A Conway number admits a dextronome if and only if it is strictly positive
(`Conway.tex` lines 639–640). -/
theorem exists_dextronome_iff_pos (a : SurrealNumber.{u}) :
    (∃ n : Name.{u}, IsDextronome n a) ↔ 0 < a :=
  ⟨fun ⟨_, h⟩ ↦ h.pos, fun ha ↦ exists_dextronome_of_pos ha⟩

example : ∃ n : Name.{u}, IsDextronome n (1 : SurrealNumber.{u}) :=
  exists_dextronome_of_pos zero_lt_one

example : ¬ IsDextronome (intimateName (0 : SurrealNumber.{u})) 0 :=
  not_isDextronome_of_nonpos le_rfl

example : ¬ IsDextronome (intimateName (-1 : SurrealNumber.{u})) (-1) :=
  not_isDextronome_of_nonpos (le_of_lt (neg_lt_zero.mpr zero_lt_one))

example (α : Ordinal.{u}) :
    ¬ IsDextronome (intimateName (-ordinalToSurreal α)) (-ordinalToSurreal α) := by
  refine not_isDextronome_of_nonpos (neg_nonpos.mpr ?_)
  rw [← ordinalToSurreal_zero]
  exact ordinalToSurreal.le_iff_le.mpr zero_le

end SurrealNumber

end Papers.arxiv_2101_11790
