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

public import Papers.arxiv_2101_11790.Addition
public import PaperLib.SetTheory.Ordinal.Hessenberg
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs

import Mathlib.Tactic.Abel

/-!
# Conway Multiplication and Ordered Commutative Ring Structure

This module defines Conway's recursive multiplication on `SurrealNumber.{u}` and proves the
ordered commutative ring axioms (`CommRing`, `IsStrictOrderedRing`) together with Conway's general
name-invariance theorem for multiplication (`mulName_isNameOf`), laying the foundation for
Section 6 (*La multiplication*) of Labib Haddad's *A propos des nombres de Conway : Lettre à un ami*
(`arXiv:2101.11790v2`).

## Main declarations

- `SurrealNumber.instMul`, `SurrealNumber.mul_def`: Conway's recursive multiplication on
  `SurrealNumber.{u}` defined by transfinite recursion on the Hessenberg natural sum
  `Ordinal.nadd (gen a) (gen b)`.
- `SurrealNumber.mul_lt_mul_four`: Conway's four-variable inequality
  `p₁ < p₂ → q₁ < q₂ → p₁ * q₂ + p₂ * q₁ < p₁ * q₁ + p₂ * q₂`.
- `SurrealNumber.mulName`, `SurrealNumber.mulName_isNameOf`: general name-invariance theorem
  showing `{X·b + a·Y - X·Y, U·b + a·V - U·V | X·b + a·V - X·V, U·b + a·Y - U·Y}` names `a * b`
  for arbitrary names `{X | U}` of `a` and `{Y | V}` of `b`.
- `SurrealNumber.instCommRing`, `SurrealNumber.instIsStrictOrderedRing`: ordered commutative ring
  structure on `SurrealNumber.{u}`.

## Source correspondence

- `Conway.tex` lines 633–635, 653–659: recursive multiplication, commutativity, associativity,
  distributivity, and positivity `0 < x → 0 < y → 0 < x * y` (with general Conway product names).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `Conway.tex` lines 634 and
657–658.
-/

public section

namespace Papers.arxiv_2101_11790

universe u

namespace SurrealNumber

open Ordinal (nadd)

/-! ### Recursive Definition and Conway's Four-Variable Inequality -/

private noncomputable def mulRecStep (p : SurrealNumber.{u} × SurrealNumber.{u})
    (rec : ∀ q : SurrealNumber.{u} × SurrealNumber.{u},
      nadd (gen q.1) (gen q.2) < nadd (gen p.1) (gen p.2) → SurrealNumber.{u}) :
    SurrealNumber.{u} :=
  let a := p.1
  let b := p.2
  let f : ∀ (x : Total (gen a)) (y : Total (gen b)), SurrealNumber.{u} := fun x y ↦
    rec (x.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le x.gen_lt le_rfl) +
      rec (a, y.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl y.gen_lt) -
      rec (x.val, y.val) (Ordinal.nadd_lt_nadd_of_lt_of_le x.gen_lt (le_of_lt y.gen_lt))
  let L : Set SurrealNumber.{u} :=
    Set.range (fun q : leftSet a × leftSet b ↦ f q.1.1 q.2.1) ∪
      Set.range (fun q : rightSet a × rightSet b ↦ f q.1.1 q.2.1)
  let R : Set SurrealNumber.{u} :=
    Set.range (fun q : leftSet a × rightSet b ↦ f q.1.1 q.2.1) ∪
      Set.range (fun q : rightSet a × leftSet b ↦ f q.1.1 q.2.1)
  have hL : Small.{u} L := by
    have := small_range (fun q : leftSet a × leftSet b ↦ f q.1.1 q.2.1)
    have := small_range (fun q : rightSet a × rightSet b ↦ f q.1.1 q.2.1)
    infer_instance
  have hR : Small.{u} R := by
    have := small_range (fun q : leftSet a × rightSet b ↦ f q.1.1 q.2.1)
    have := small_range (fun q : rightSet a × leftSet b ↦ f q.1.1 q.2.1)
    infer_instance
  by
    classical
    exact if h : SetLtSet L R then @mediator L R hL hR h else 0

private abbrev mulRel : SurrealNumber.{u} × SurrealNumber.{u} →
    SurrealNumber.{u} × SurrealNumber.{u} → Prop :=
  InvImage (· < ·) (fun p ↦ nadd (gen p.1) (gen p.2))

private theorem mulRel_wf : WellFounded (mulRel.{u}) :=
  InvImage.wf (fun p : SurrealNumber.{u} × SurrealNumber.{u} ↦ nadd (gen p.1) (gen p.2))
    Ordinal.lt_wf

private noncomputable def mulPair : SurrealNumber.{u} × SurrealNumber.{u} → SurrealNumber.{u} :=
  WellFounded.fix mulRel_wf mulRecStep

/-- Conway's recursive multiplication on `SurrealNumber.{u}` defined via transfinite recursion
on `Ordinal.nadd (gen a) (gen b)`. -/
noncomputable def mul (a b : SurrealNumber.{u}) : SurrealNumber.{u} := mulPair (a, b)

/-- Conway's recursive multiplication instance on `SurrealNumber.{u}`. -/
noncomputable instance instMul : Mul SurrealNumber.{u} where
  mul := mul

theorem mul_def (a b : SurrealNumber.{u}) : a * b = mul a b := by rfl

private noncomputable def mulL (a b : SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  Set.range (fun q : leftSet a × leftSet b ↦
    q.1.1.val * b + a * q.2.1.val - q.1.1.val * q.2.1.val) ∪
    Set.range (fun q : rightSet a × rightSet b ↦
      q.1.1.val * b + a * q.2.1.val - q.1.1.val * q.2.1.val)

private noncomputable def mulR (a b : SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  Set.range (fun q : leftSet a × rightSet b ↦
    q.1.1.val * b + a * q.2.1.val - q.1.1.val * q.2.1.val) ∪
    Set.range (fun q : rightSet a × leftSet b ↦
      q.1.1.val * b + a * q.2.1.val - q.1.1.val * q.2.1.val)

private instance small_mulL (a b : SurrealNumber.{u}) : Small.{u} (mulL a b) := by
  unfold mulL
  have := small_range (fun q : leftSet a × leftSet b ↦
    q.1.1.val * b + a * q.2.1.val - q.1.1.val * q.2.1.val)
  have := small_range (fun q : rightSet a × rightSet b ↦
    q.1.1.val * b + a * q.2.1.val - q.1.1.val * q.2.1.val)
  infer_instance

private instance small_mulR (a b : SurrealNumber.{u}) : Small.{u} (mulR a b) := by
  unfold mulR
  have := small_range (fun q : leftSet a × rightSet b ↦
    q.1.1.val * b + a * q.2.1.val - q.1.1.val * q.2.1.val)
  have := small_range (fun q : rightSet a × leftSet b ↦
    q.1.1.val * b + a * q.2.1.val - q.1.1.val * q.2.1.val)
  infer_instance

private theorem mul_eq_mediator (a b : SurrealNumber.{u}) (h : SetLtSet (mulL a b) (mulR a b)) :
    a * b = mediator (mulL a b) (mulR a b) h := by
  classical
  rw [mul_def, mul, mulPair, WellFounded.fix_eq]
  change (if h' : SetLtSet (mulL a b) (mulR a b) then
    @mediator (mulL a b) (mulR a b) (small_mulL a b) (small_mulR a b) h' else 0) = _
  rw [dite_eq_left h]

private theorem mul_mem_interval_of_setLtSet {a b : SurrealNumber.{u}}
    (h : SetLtSet (mulL a b) (mulR a b)) : a * b ∈ setOpenInterval (mulL a b) (mulR a b) := by
  rw [mul_eq_mediator a b h]
  exact mediator_mem_setOpenInterval h

private theorem sub_lt_sub_of_four {a b x y x' y' : SurrealNumber.{u}}
    (h : x * b + a * y + x' * y' < x' * b + a * y' + x * y) :
    x * b + a * y - x * y < x' * b + a * y' - x' * y' := by
  have h1 : x * b + a * y - x * y + (x * y + x' * y') = x * b + a * y + x' * y' := by abel
  have h2 : x' * b + a * y' - x' * y' + (x * y + x' * y') = x' * b + a * y' + x * y := by abel
  rw [← add_lt_add_iff_right (x * y + x' * y'), h1, h2]
  exact h

private theorem setLtSet_mul_and_four_aux :
    ∀ γ : Ordinal.{u},
      (∀ a b : SurrealNumber.{u}, nadd (gen a) (gen b) ≤ γ →
        SetLtSet (mulL a b) (mulR a b)) ∧
      (∀ p₁ p₂ q₁ q₂ : SurrealNumber.{u},
        nadd (max (gen p₁) (gen p₂)) (max (gen q₁) (gen q₂)) ≤ γ →
        p₁ < p₂ → q₁ < q₂ → p₁ * q₂ + p₂ * q₁ < p₁ * q₁ + p₂ * q₂) := by
  intro γ
  refine WellFoundedLT.induction (motive := fun γ : Ordinal.{u} ↦
    (∀ a b : SurrealNumber.{u}, nadd (gen a) (gen b) ≤ γ →
      SetLtSet (mulL a b) (mulR a b)) ∧
    (∀ p₁ p₂ q₁ q₂ : SurrealNumber.{u},
      nadd (max (gen p₁) (gen p₂)) (max (gen q₁) (gen q₂)) ≤ γ →
      p₁ < p₂ → q₁ < q₂ → p₁ * q₂ + p₂ * q₁ < p₁ * q₁ + p₂ * q₂)) γ ?_
  intro γ ih
  have hP4_lt : ∀ p₁ p₂ q₁ q₂ : SurrealNumber.{u},
      nadd (max (gen p₁) (gen p₂)) (max (gen q₁) (gen q₂)) < γ →
      p₁ < p₂ → q₁ < q₂ → p₁ * q₂ + p₂ * q₁ < p₁ * q₁ + p₂ * q₂ :=
    fun p₁ p₂ q₁ q₂ hlt hp hq ↦ (ih _ hlt).2 p₁ p₂ q₁ q₂ le_rfl hp hq
  have hP4_le : ∀ p₁ p₂ q₁ q₂ : SurrealNumber.{u},
      nadd (max (gen p₁) (gen p₂)) (max (gen q₁) (gen q₂)) < γ →
      p₁ ≤ p₂ → q₁ ≤ q₂ → p₁ * q₂ + p₂ * q₁ ≤ p₁ * q₁ + p₂ * q₂ := by
    intro p₁ p₂ q₁ q₂ hlt hp hq
    rcases eq_or_lt_of_le hp with rfl | hplt
    · exact le_of_eq (by abel)
    · rcases eq_or_lt_of_le hq with rfl | hqlt
      · exact le_of_eq (by abel)
      · exact le_of_lt (hP4_lt p₁ p₂ q₁ q₂ hlt hplt hqlt)
  have hstep1 : ∀ a b : SurrealNumber.{u}, nadd (gen a) (gen b) ≤ γ →
      SetLtSet (mulL a b) (mulR a b) := by
    intro a b hab
    rw [setLtSet_def]
    rintro _ (⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩ | ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, rfl⟩)
      _ (⟨⟨⟨x', hx'⟩, ⟨v', hv'⟩⟩, rfl⟩ | ⟨⟨⟨u', hu'⟩, ⟨y', hy'⟩⟩, rfl⟩)
    · refine sub_lt_sub_of_four ?_
      have hx_a : x.val < a := lt_of_le_of_gen_lt x.gen_lt (mem_leftSet_iff.mp hx)
      have hx'_a : x'.val < a := lt_of_le_of_gen_lt x'.gen_lt (mem_leftSet_iff.mp hx')
      have hy_b : y.val < b := lt_of_le_of_gen_lt y.gen_lt (mem_leftSet_iff.mp hy)
      have hv'_b : b < v'.val := mem_rightSet_iff.mp hv'
      rcases le_total x.val x'.val with hxx' | hx'x
      · have h1 := hP4_le x.val x'.val y.val b (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_lt_of_le (max_lt x.gen_lt x'.gen_lt)
            (max_le (le_of_lt y.gen_lt) le_rfl)) hab) hxx' (le_of_lt hy_b)
        have h2 := hP4_lt x'.val a y.val v'.val (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_le_of_lt (max_le (le_of_lt x'.gen_lt) le_rfl)
            (max_lt y.gen_lt v'.gen_lt)) hab) hx'_a (lt_trans hy_b hv'_b)
        have h1' : x.val * b + x'.val * y.val ≤ x'.val * b + x.val * y.val := by
          simpa only [add_comm] using h1
        have h2' : x'.val * v'.val + a * y.val < x'.val * y.val + a * v'.val := h2
        have hsum := _root_.add_lt_add_of_le_of_lt h1' h2'
        have hl : (x.val * b + x'.val * y.val) + (x'.val * v'.val + a * y.val) =
            (x.val * b + a * y.val + x'.val * v'.val) + x'.val * y.val := by abel
        have hr : (x'.val * b + x.val * y.val) + (x'.val * y.val + a * v'.val) =
            (x'.val * b + a * v'.val + x.val * y.val) + x'.val * y.val := by abel
        rwa [hl, hr, add_lt_add_iff_right] at hsum
      · have h1 := hP4_le x'.val x.val b v'.val (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_lt_of_le (max_lt x'.gen_lt x.gen_lt)
            (max_le le_rfl (le_of_lt v'.gen_lt))) hab) hx'x (le_of_lt hv'_b)
        have h2 := hP4_lt x.val a y.val v'.val (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_le_of_lt (max_le (le_of_lt x.gen_lt) le_rfl)
            (max_lt y.gen_lt v'.gen_lt)) hab) hx_a (lt_trans hy_b hv'_b)
        have h1' : x'.val * v'.val + x.val * b ≤ x'.val * b + x.val * v'.val := h1
        have h2' : x.val * v'.val + a * y.val < x.val * y.val + a * v'.val := h2
        have hsum := _root_.add_lt_add_of_le_of_lt h1' h2'
        have hl : (x'.val * v'.val + x.val * b) + (x.val * v'.val + a * y.val) =
            (x.val * b + a * y.val + x'.val * v'.val) + x.val * v'.val := by abel
        have hr : (x'.val * b + x.val * v'.val) + (x.val * y.val + a * v'.val) =
            (x'.val * b + a * v'.val + x.val * y.val) + x.val * v'.val := by abel
        rwa [hl, hr, add_lt_add_iff_right] at hsum
    · refine sub_lt_sub_of_four ?_
      have hx_a : x.val < a := lt_of_le_of_gen_lt x.gen_lt (mem_leftSet_iff.mp hx)
      have hu'_a : a < u'.val := mem_rightSet_iff.mp hu'
      have hy_b : y.val < b := lt_of_le_of_gen_lt y.gen_lt (mem_leftSet_iff.mp hy)
      have hy'_b : y'.val < b := lt_of_le_of_gen_lt y'.gen_lt (mem_leftSet_iff.mp hy')
      rcases le_total y.val y'.val with hyy' | hy'y
      · have h1 := hP4_lt x.val u'.val y'.val b (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_lt_of_le (max_lt x.gen_lt u'.gen_lt)
            (max_le (le_of_lt y'.gen_lt) le_rfl)) hab) (lt_trans hx_a hu'_a) hy'_b
        have h2 := hP4_le x.val a y.val y'.val (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_le_of_lt (max_le (le_of_lt x.gen_lt) le_rfl)
            (max_lt y.gen_lt y'.gen_lt)) hab) (le_of_lt hx_a) hyy'
        have hsum := _root_.add_lt_add_of_lt_of_le h1 h2
        have hl : (x.val * b + u'.val * y'.val) + (x.val * y'.val + a * y.val) =
            (x.val * b + a * y.val + u'.val * y'.val) + x.val * y'.val := by abel
        have hr : (x.val * y'.val + u'.val * b) + (x.val * y.val + a * y'.val) =
            (u'.val * b + a * y'.val + x.val * y.val) + x.val * y'.val := by abel
        rwa [hl, hr, add_lt_add_iff_right] at hsum
      · have h1 := hP4_lt x.val u'.val y.val b (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_lt_of_le (max_lt x.gen_lt u'.gen_lt)
            (max_le (le_of_lt y.gen_lt) le_rfl)) hab) (lt_trans hx_a hu'_a) hy_b
        have h2 := hP4_le a u'.val y'.val y.val (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_le_of_lt (max_le le_rfl (le_of_lt u'.gen_lt))
            (max_lt y'.gen_lt y.gen_lt)) hab) (le_of_lt hu'_a) hy'y
        have hsum := _root_.add_lt_add_of_lt_of_le h1 h2
        have hl : (x.val * b + u'.val * y.val) + (a * y.val + u'.val * y'.val) =
            (x.val * b + a * y.val + u'.val * y'.val) + u'.val * y.val := by abel
        have hr : (x.val * y.val + u'.val * b) + (a * y'.val + u'.val * y.val) =
            (u'.val * b + a * y'.val + x.val * y.val) + u'.val * y.val := by abel
        rwa [hl, hr, add_lt_add_iff_right] at hsum
    · refine sub_lt_sub_of_four ?_
      have hu_a : a < u.val := mem_rightSet_iff.mp hu
      have hx'_a : x'.val < a := lt_of_le_of_gen_lt x'.gen_lt (mem_leftSet_iff.mp hx')
      have hv_b : b < v.val := mem_rightSet_iff.mp hv
      have hv'_b : b < v'.val := mem_rightSet_iff.mp hv'
      rcases le_total v.val v'.val with hvv' | hv'v
      · have h1 := hP4_le x'.val a v.val v'.val (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_le_of_lt (max_le (le_of_lt x'.gen_lt) le_rfl)
            (max_lt v.gen_lt v'.gen_lt)) hab) (le_of_lt hx'_a) hvv'
        have h2 := hP4_lt x'.val u.val b v.val (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_lt_of_le (max_lt x'.gen_lt u.gen_lt)
            (max_le le_rfl (le_of_lt v.gen_lt))) hab) (lt_trans hx'_a hu_a) hv_b
        have hsum := _root_.add_lt_add_of_le_of_lt h1 h2
        have hl : (x'.val * v'.val + a * v.val) + (x'.val * v.val + u.val * b) =
            (u.val * b + a * v.val + x'.val * v'.val) + x'.val * v.val := by abel
        have hr : (x'.val * v.val + a * v'.val) + (x'.val * b + u.val * v.val) =
            (x'.val * b + a * v'.val + u.val * v.val) + x'.val * v.val := by abel
        rwa [hl, hr, add_lt_add_iff_right] at hsum
      · have h1 := hP4_le a u.val v'.val v.val (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_le_of_lt (max_le le_rfl (le_of_lt u.gen_lt))
            (max_lt v'.gen_lt v.gen_lt)) hab) (le_of_lt hu_a) hv'v
        have h2 := hP4_lt x'.val u.val b v'.val (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_lt_of_le (max_lt x'.gen_lt u.gen_lt)
            (max_le le_rfl (le_of_lt v'.gen_lt))) hab) (lt_trans hx'_a hu_a) hv'_b
        have hsum := _root_.add_lt_add_of_le_of_lt h1 h2
        have hl : (a * v.val + u.val * v'.val) + (x'.val * v'.val + u.val * b) =
            (u.val * b + a * v.val + x'.val * v'.val) + u.val * v'.val := by abel
        have hr : (a * v'.val + u.val * v.val) + (x'.val * b + u.val * v'.val) =
            (x'.val * b + a * v'.val + u.val * v.val) + u.val * v'.val := by abel
        rwa [hl, hr, add_lt_add_iff_right] at hsum
    · refine sub_lt_sub_of_four ?_
      have hu_a : a < u.val := mem_rightSet_iff.mp hu
      have hu'_a : a < u'.val := mem_rightSet_iff.mp hu'
      have hv_b : b < v.val := mem_rightSet_iff.mp hv
      have hy'_b : y'.val < b := lt_of_le_of_gen_lt y'.gen_lt (mem_leftSet_iff.mp hy')
      rcases le_total u.val u'.val with huu' | hu'u
      · have h1 := hP4_le u.val u'.val y'.val b (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_lt_of_le (max_lt u.gen_lt u'.gen_lt)
            (max_le (le_of_lt y'.gen_lt) le_rfl)) hab) huu' (le_of_lt hy'_b)
        have h2 := hP4_lt a u.val y'.val v.val (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_le_of_lt (max_le le_rfl (le_of_lt u.gen_lt))
            (max_lt y'.gen_lt v.gen_lt)) hab) hu_a (lt_trans hy'_b hv_b)
        have h1' : u.val * b + u'.val * y'.val ≤ u.val * y'.val + u'.val * b := h1
        have hsum := _root_.add_lt_add_of_le_of_lt h1' h2
        have hl : (u.val * b + u'.val * y'.val) + (a * v.val + u.val * y'.val) =
            (u.val * b + a * v.val + u'.val * y'.val) + u.val * y'.val := by abel
        have hr : (u.val * y'.val + u'.val * b) + (a * y'.val + u.val * v.val) =
            (u'.val * b + a * y'.val + u.val * v.val) + u.val * y'.val := by abel
        rwa [hl, hr, add_lt_add_iff_right] at hsum
      · have h1 := hP4_le u'.val u.val b v.val (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_lt_of_le (max_lt u'.gen_lt u.gen_lt)
            (max_le le_rfl (le_of_lt v.gen_lt))) hab) hu'u (le_of_lt hv_b)
        have h2 := hP4_lt a u'.val y'.val v.val (lt_of_lt_of_le
          (Ordinal.nadd_lt_nadd_of_le_of_lt (max_le le_rfl (le_of_lt u'.gen_lt))
            (max_lt y'.gen_lt v.gen_lt)) hab) hu'_a (lt_trans hy'_b hv_b)
        have hsum := _root_.add_lt_add_of_le_of_lt h1 h2
        have hl : (u'.val * v.val + u.val * b) + (a * v.val + u'.val * y'.val) =
            (u.val * b + a * v.val + u'.val * y'.val) + u'.val * v.val := by abel
        have hr : (u'.val * b + u.val * v.val) + (a * y'.val + u'.val * v.val) =
            (u'.val * b + a * y'.val + u.val * v.val) + u'.val * v.val := by abel
        rwa [hl, hr, add_lt_add_iff_right] at hsum
  refine ⟨hstep1, ?_⟩
  intro p₁ p₂ q₁ q₂ hpq hp hq
  let m : SurrealNumber.{u} × SurrealNumber.{u} × SurrealNumber.{u} × SurrealNumber.{u} →
      Ordinal.{u} := fun t ↦ nadd (nadd (gen t.1) (gen t.2.1)) (nadd (gen t.2.2.1) (gen t.2.2.2))
  have hinner : ∀ μ : Ordinal.{u}, ∀ t₁ t₂ s₁ s₂ : SurrealNumber.{u},
      m (t₁, t₂, s₁, s₂) = μ →
      nadd (max (gen t₁) (gen t₂)) (max (gen s₁) (gen s₂)) ≤ γ →
      t₁ < t₂ → s₁ < s₂ → t₁ * s₂ + t₂ * s₁ < t₁ * s₁ + t₂ * s₂ := by
    intro μ
    refine WellFoundedLT.induction (motive := fun μ : Ordinal.{u} ↦
      ∀ t₁ t₂ s₁ s₂ : SurrealNumber.{u},
        m (t₁, t₂, s₁, s₂) = μ →
        nadd (max (gen t₁) (gen t₂)) (max (gen s₁) (gen s₂)) ≤ γ →
        t₁ < t₂ → s₁ < s₂ → t₁ * s₂ + t₂ * s₁ < t₁ * s₁ + t₂ * s₂) μ ?_
    intro μ ihm t₁ t₂ s₁ s₂ hμ hγ ht hs
    rcases lt_trichotomy (gen t₁) (gen t₂) with ht12 | ht_eq | ht21
    · rcases lt_trichotomy (gen s₁) (gen s₂) with hs12 | hs_eq | hs21
      · have ht2s2 := mul_mem_interval_of_setLtSet (hstep1 t₂ s₂ (le_trans
          (Ordinal.nadd_le_nadd (le_max_right _ _) (le_max_right _ _)) hγ))
        rw [mem_setOpenInterval_iff, setLtEl_def] at ht2s2
        let t₁' : Total (gen t₂) := ⟨t₁, ht12⟩
        let s₁' : Total (gen s₂) := ⟨s₁, hs12⟩
        have hlt := ht2s2.1 (t₁'.val * s₂ + t₂ * s₁'.val - t₁'.val * s₁'.val)
          (Or.inl ⟨⟨⟨t₁', mem_leftSet_iff.mpr (le_of_lt ht)⟩,
            ⟨s₁', mem_leftSet_iff.mpr (le_of_lt hs)⟩⟩, rfl⟩)
        simpa only [sub_lt_iff_lt_add, add_comm (t₁ * s₁) (t₂ * s₂)] using hlt
      · obtain ⟨w, hwg, hsw1, hsw2⟩ := exists_older_between hs_eq hs
        have hwg1 : gen w < gen s₁ := hwg
        have hwg2 : gen w < gen s₂ := hs_eq ▸ hwg
        have hmax1 : max (gen s₁) (gen w) ≤ max (gen s₁) (gen s₂) :=
          max_le (le_max_left _ _) (le_trans (le_of_lt hwg2) (le_max_right _ _))
        have hmax2 : max (gen w) (gen s₂) ≤ max (gen s₁) (gen s₂) :=
          max_le (le_trans (le_of_lt hwg1) (le_max_left _ _)) (le_max_right _ _)
        have hm1 : m (t₁, t₂, s₁, w) < μ := hμ ▸ Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
          (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl hwg2)
        have hm2 : m (t₁, t₂, w, s₂) < μ := hμ ▸ Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
          (Ordinal.nadd_lt_nadd_of_lt_of_le hwg1 le_rfl)
        have hA := ihm _ hm1 t₁ t₂ s₁ w rfl
          (le_trans (Ordinal.nadd_le_nadd le_rfl hmax1) hγ) ht hsw1
        have hB := ihm _ hm2 t₁ t₂ w s₂ rfl
          (le_trans (Ordinal.nadd_le_nadd le_rfl hmax2) hγ) ht hsw2
        have hsum := _root_.add_lt_add hA hB
        have hl : (t₁ * w + t₂ * s₁) + (t₁ * s₂ + t₂ * w) =
            (t₁ * s₂ + t₂ * s₁) + (t₁ * w + t₂ * w) := by abel
        have hr : (t₁ * s₁ + t₂ * w) + (t₁ * w + t₂ * s₂) =
            (t₁ * s₁ + t₂ * s₂) + (t₁ * w + t₂ * w) := by abel
        rwa [hl, hr, add_lt_add_iff_right] at hsum
      · have ht2s1 := mul_mem_interval_of_setLtSet (hstep1 t₂ s₁ (le_trans
          (Ordinal.nadd_le_nadd (le_max_right _ _) (le_max_left _ _)) hγ))
        rw [mem_setOpenInterval_iff, elLtSet_def] at ht2s1
        let t₁' : Total (gen t₂) := ⟨t₁, ht12⟩
        let s₂' : Total (gen s₁) := ⟨s₂, hs21⟩
        have hlt := ht2s1.2 (t₁'.val * s₁ + t₂ * s₂'.val - t₁'.val * s₂'.val)
          (Or.inl ⟨⟨⟨t₁', mem_leftSet_iff.mpr (le_of_lt ht)⟩,
            ⟨s₂', mem_rightSet_iff.mpr hs⟩⟩, rfl⟩)
        rw [lt_sub_iff_add_lt] at hlt
        dsimp only [t₁', s₂'] at hlt
        have hl : t₂ * s₁ + t₁ * s₂ = t₁ * s₂ + t₂ * s₁ := by abel
        rwa [← hl]
    · obtain ⟨z, hzg, htz1, htz2⟩ := exists_older_between ht_eq ht
      have hzg1 : gen z < gen t₁ := hzg
      have hzg2 : gen z < gen t₂ := ht_eq ▸ hzg
      have hmax1 : max (gen t₁) (gen z) ≤ max (gen t₁) (gen t₂) :=
        max_le (le_max_left _ _) (le_trans (le_of_lt hzg2) (le_max_right _ _))
      have hmax2 : max (gen z) (gen t₂) ≤ max (gen t₁) (gen t₂) :=
        max_le (le_trans (le_of_lt hzg1) (le_max_left _ _)) (le_max_right _ _)
      have hm1 : m (t₁, z, s₁, s₂) < μ := hμ ▸ Ordinal.nadd_lt_nadd_of_lt_of_le
        (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl hzg2) le_rfl
      have hm2 : m (z, t₂, s₁, s₂) < μ := hμ ▸ Ordinal.nadd_lt_nadd_of_lt_of_le
        (Ordinal.nadd_lt_nadd_of_lt_of_le hzg1 le_rfl) le_rfl
      have hA := ihm _ hm1 t₁ z s₁ s₂ rfl
        (le_trans (Ordinal.nadd_le_nadd hmax1 le_rfl) hγ) htz1 hs
      have hB := ihm _ hm2 z t₂ s₁ s₂ rfl
        (le_trans (Ordinal.nadd_le_nadd hmax2 le_rfl) hγ) htz2 hs
      have hsum := _root_.add_lt_add hA hB
      have hl : (t₁ * s₂ + z * s₁) + (z * s₂ + t₂ * s₁) =
          (t₁ * s₂ + t₂ * s₁) + (z * s₁ + z * s₂) := by abel
      have hr : (t₁ * s₁ + z * s₂) + (z * s₁ + t₂ * s₂) =
          (t₁ * s₁ + t₂ * s₂) + (z * s₁ + z * s₂) := by abel
      rwa [hl, hr, add_lt_add_iff_right] at hsum
    · rcases lt_trichotomy (gen s₁) (gen s₂) with hs12 | hs_eq | hs21
      · have ht1s2 := mul_mem_interval_of_setLtSet (hstep1 t₁ s₂ (le_trans
          (Ordinal.nadd_le_nadd (le_max_left _ _) (le_max_right _ _)) hγ))
        rw [mem_setOpenInterval_iff, elLtSet_def] at ht1s2
        let t₂' : Total (gen t₁) := ⟨t₂, ht21⟩
        let s₁' : Total (gen s₂) := ⟨s₁, hs12⟩
        have hlt := ht1s2.2 (t₂'.val * s₂ + t₁ * s₁'.val - t₂'.val * s₁'.val)
          (Or.inr ⟨⟨⟨t₂', mem_rightSet_iff.mpr ht⟩,
            ⟨s₁', mem_leftSet_iff.mpr (le_of_lt hs)⟩⟩, rfl⟩)
        rw [lt_sub_iff_add_lt] at hlt
        dsimp only [t₂', s₁'] at hlt
        simpa only [add_comm (t₂ * s₂) (t₁ * s₁)] using hlt
      · obtain ⟨w, hwg, hsw1, hsw2⟩ := exists_older_between hs_eq hs
        have hwg1 : gen w < gen s₁ := hwg
        have hwg2 : gen w < gen s₂ := hs_eq ▸ hwg
        have hmax1 : max (gen s₁) (gen w) ≤ max (gen s₁) (gen s₂) :=
          max_le (le_max_left _ _) (le_trans (le_of_lt hwg2) (le_max_right _ _))
        have hmax2 : max (gen w) (gen s₂) ≤ max (gen s₁) (gen s₂) :=
          max_le (le_trans (le_of_lt hwg1) (le_max_left _ _)) (le_max_right _ _)
        have hm1 : m (t₁, t₂, s₁, w) < μ := hμ ▸ Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
          (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl hwg2)
        have hm2 : m (t₁, t₂, w, s₂) < μ := hμ ▸ Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
          (Ordinal.nadd_lt_nadd_of_lt_of_le hwg1 le_rfl)
        have hA := ihm _ hm1 t₁ t₂ s₁ w rfl
          (le_trans (Ordinal.nadd_le_nadd le_rfl hmax1) hγ) ht hsw1
        have hB := ihm _ hm2 t₁ t₂ w s₂ rfl
          (le_trans (Ordinal.nadd_le_nadd le_rfl hmax2) hγ) ht hsw2
        have hsum := _root_.add_lt_add hA hB
        have hl : (t₁ * w + t₂ * s₁) + (t₁ * s₂ + t₂ * w) =
            (t₁ * s₂ + t₂ * s₁) + (t₁ * w + t₂ * w) := by abel
        have hr : (t₁ * s₁ + t₂ * w) + (t₁ * w + t₂ * s₂) =
            (t₁ * s₁ + t₂ * s₂) + (t₁ * w + t₂ * w) := by abel
        rwa [hl, hr, add_lt_add_iff_right] at hsum
      · have ht1s1 := mul_mem_interval_of_setLtSet (hstep1 t₁ s₁ (le_trans
          (Ordinal.nadd_le_nadd (le_max_left _ _) (le_max_left _ _)) hγ))
        rw [mem_setOpenInterval_iff, setLtEl_def] at ht1s1
        let t₂' : Total (gen t₁) := ⟨t₂, ht21⟩
        let s₂' : Total (gen s₁) := ⟨s₂, hs21⟩
        have hlt := ht1s1.1 (t₂'.val * s₁ + t₁ * s₂'.val - t₂'.val * s₂'.val)
          (Or.inr ⟨⟨⟨t₂', mem_rightSet_iff.mpr ht⟩,
            ⟨s₂', mem_rightSet_iff.mpr hs⟩⟩, rfl⟩)
        rw [sub_lt_iff_lt_add] at hlt
        dsimp only [t₂', s₂'] at hlt
        simpa only [add_comm (t₂ * s₁) (t₁ * s₂)] using hlt
  exact hinner (m (p₁, p₂, q₁, q₂)) p₁ p₂ q₁ q₂ rfl hpq hp hq

private theorem setLtSet_mul (a b : SurrealNumber.{u}) : SetLtSet (mulL a b) (mulR a b) :=
  (setLtSet_mul_and_four_aux (nadd (gen a) (gen b))).1 a b le_rfl

/-- Conway's four-variable inequality for surreal multiplication:
`p₁ < p₂ → q₁ < q₂ → p₁ * q₂ + p₂ * q₁ < p₁ * q₁ + p₂ * q₂`. -/
theorem mul_lt_mul_four {p₁ p₂ q₁ q₂ : SurrealNumber.{u}} (hp : p₁ < p₂) (hq : q₁ < q₂) :
    p₁ * q₂ + p₂ * q₁ < p₁ * q₁ + p₂ * q₂ :=
  (setLtSet_mul_and_four_aux (nadd (max (gen p₁) (gen p₂)) (max (gen q₁) (gen q₂)))).2
    p₁ p₂ q₁ q₂ le_rfl hp hq

/-- Weak four-variable inequality for surreal multiplication. -/
theorem mul_le_mul_four {p₁ p₂ q₁ q₂ : SurrealNumber.{u}} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    p₁ * q₂ + p₂ * q₁ ≤ p₁ * q₁ + p₂ * q₂ := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · exact le_of_eq (by abel)
  · rcases eq_or_lt_of_le hq with rfl | hq'
    · exact le_of_eq (by abel)
    · exact le_of_lt (mul_lt_mul_four hp' hq')

private noncomputable def intimateMulName (a b : SurrealNumber.{u}) : Name.{u} where
  left := mulL a b
  right := mulR a b
  small_left := small_mulL a b
  small_right := small_mulR a b
  lt := setLtSet_mul a b

private theorem intimateMulName_isNameOf (a b : SurrealNumber.{u}) :
    (intimateMulName a b).IsNameOf (a * b) := by
  rw [Name.isNameOf_iff, Name.val_def]
  exact (mul_eq_mediator a b (setLtSet_mul a b)).symm

/-! ### Conway Product Name and Name-Invariance Theorem -/

/-- Left set `{X·b + a·Y - X·Y, U·b + a·V - U·V}` of Conway's general product name. -/
noncomputable def mulNameLeft (X Y U V : Set SurrealNumber.{u})
    (a b : SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  {z | ∃ x ∈ X, ∃ y ∈ Y, x * b + a * y - x * y = z} ∪
    {z | ∃ u ∈ U, ∃ v ∈ V, u * b + a * v - u * v = z}

/-- Right set `{X·b + a·V - X·V, U·b + a·Y - U·Y}` of Conway's general product name. -/
noncomputable def mulNameRight (X Y U V : Set SurrealNumber.{u})
    (a b : SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  {z | ∃ x ∈ X, ∃ v ∈ V, x * b + a * v - x * v = z} ∪
    {z | ∃ u ∈ U, ∃ y ∈ Y, u * b + a * y - u * y = z}

theorem mulNameLeft_def (X Y U V : Set SurrealNumber.{u}) (a b : SurrealNumber.{u}) :
    mulNameLeft X Y U V a b =
      {z | ∃ x ∈ X, ∃ y ∈ Y, x * b + a * y - x * y = z} ∪
        {z | ∃ u ∈ U, ∃ v ∈ V, u * b + a * v - u * v = z} := by rfl

theorem mulNameRight_def (X Y U V : Set SurrealNumber.{u}) (a b : SurrealNumber.{u}) :
    mulNameRight X Y U V a b =
      {z | ∃ x ∈ X, ∃ v ∈ V, x * b + a * v - x * v = z} ∪
        {z | ∃ u ∈ U, ∃ y ∈ Y, u * b + a * y - u * y = z} := by rfl

@[simp]
theorem mem_mulNameLeft_iff {X Y U V : Set SurrealNumber.{u}} {a b z : SurrealNumber.{u}} :
    z ∈ mulNameLeft X Y U V a b ↔
      (∃ x ∈ X, ∃ y ∈ Y, x * b + a * y - x * y = z) ∨
        (∃ u ∈ U, ∃ v ∈ V, u * b + a * v - u * v = z) :=
  Iff.rfl

@[simp]
theorem mem_mulNameRight_iff {X Y U V : Set SurrealNumber.{u}} {a b z : SurrealNumber.{u}} :
    z ∈ mulNameRight X Y U V a b ↔
      (∃ x ∈ X, ∃ v ∈ V, x * b + a * v - x * v = z) ∨
        (∃ u ∈ U, ∃ y ∈ Y, u * b + a * y - u * y = z) :=
  Iff.rfl

private instance small_mulNameLeft (X Y U V : Set SurrealNumber.{u})
    [Small.{u} X] [Small.{u} Y] [Small.{u} U] [Small.{u} V] (a b : SurrealNumber.{u}) :
    Small.{u} (mulNameLeft X Y U V a b) := by
  unfold mulNameLeft
  have := small_image2 (fun x y ↦ x * b + a * y - x * y) X Y
  have := small_image2 (fun u v ↦ u * b + a * v - u * v) U V
  have h1 : {z | ∃ x ∈ X, ∃ y ∈ Y, x * b + a * y - x * y = z} =
      Set.image2 (fun x y ↦ x * b + a * y - x * y) X Y := rfl
  have h2 : {z | ∃ u ∈ U, ∃ v ∈ V, u * b + a * v - u * v = z} =
      Set.image2 (fun u v ↦ u * b + a * v - u * v) U V := rfl
  rw [h1, h2]
  infer_instance

private instance small_mulNameRight (X Y U V : Set SurrealNumber.{u})
    [Small.{u} X] [Small.{u} Y] [Small.{u} U] [Small.{u} V] (a b : SurrealNumber.{u}) :
    Small.{u} (mulNameRight X Y U V a b) := by
  unfold mulNameRight
  have := small_image2 (fun x v ↦ x * b + a * v - x * v) X V
  have := small_image2 (fun u y ↦ u * b + a * y - u * y) U Y
  have h1 : {z | ∃ x ∈ X, ∃ v ∈ V, x * b + a * v - x * v = z} =
      Set.image2 (fun x v ↦ x * b + a * v - x * v) X V := rfl
  have h2 : {z | ∃ u ∈ U, ∃ y ∈ Y, u * b + a * y - u * y = z} =
      Set.image2 (fun u y ↦ u * b + a * y - u * y) U Y := rfl
  rw [h1, h2]
  infer_instance

/-- Conway's general product name `{X·b + a·Y - X·Y, U·b + a·V - U·V |
X·b + a·V - X·V, U·b + a·Y - U·Y}` formed from names `n₁ = {X | U}` of `a` and `n₂ = {Y | V}` of
`b`. -/
noncomputable def mulName (n₁ n₂ : Name.{u}) (a b : SurrealNumber.{u})
    (hn₁ : n₁.IsNameOf a) (hn₂ : n₂.IsNameOf b) : Name.{u} where
  left := mulNameLeft n₁.left n₂.left n₁.right n₂.right a b
  right := mulNameRight n₁.left n₂.left n₁.right n₂.right a b
  small_left := by
    have := n₁.small_left; have := n₂.small_left; have := n₁.small_right; have := n₂.small_right
    infer_instance
  small_right := by
    have := n₁.small_left; have := n₂.small_left; have := n₁.small_right; have := n₂.small_right
    infer_instance
  lt := by
    have h₁ := mem_setOpenInterval_iff.mp ((isNameOf_iff_witness n₁ a).mp hn₁).1
    have h₂ := mem_setOpenInterval_iff.mp ((isNameOf_iff_witness n₂ b).mp hn₂).1
    rw [setLtEl_def, elLtSet_def] at h₁ h₂
    refine SetLtEl.trans_elLtSet (z := a * b) ?_ ?_
    · rw [setLtEl_def]
      rintro z (⟨x, hx, y, hy, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
      · rw [sub_lt_iff_lt_add]
        simpa only [add_comm (a * b) (x * y)] using mul_lt_mul_four (h₁.1 x hx) (h₂.1 y hy)
      · rw [sub_lt_iff_lt_add]
        have hlt := mul_lt_mul_four (h₁.2 u hu) (h₂.2 v hv)
        have hl : u * b + a * v = a * v + u * b := by abel
        rwa [hl]
    · rw [elLtSet_def]
      rintro w (⟨x, hx, v, hv, rfl⟩ | ⟨u, hu, y, hy, rfl⟩)
      · rw [lt_sub_iff_add_lt]
        have hlt := mul_lt_mul_four (h₁.1 x hx) (h₂.2 v hv)
        have hl : a * b + x * v = x * v + a * b := by abel
        rwa [hl]
      · rw [lt_sub_iff_add_lt]
        have hlt := mul_lt_mul_four (h₁.2 u hu) (h₂.1 y hy)
        have hr : a * y + u * b = u * b + a * y := by abel
        rwa [hr] at hlt

@[simp]
theorem mulName_left (n₁ n₂ : Name.{u}) (a b : SurrealNumber.{u})
    (hn₁ : n₁.IsNameOf a) (hn₂ : n₂.IsNameOf b) :
    (mulName n₁ n₂ a b hn₁ hn₂).left =
      mulNameLeft n₁.left n₂.left n₁.right n₂.right a b := by rfl

@[simp]
theorem mulName_right (n₁ n₂ : Name.{u}) (a b : SurrealNumber.{u})
    (hn₁ : n₁.IsNameOf a) (hn₂ : n₂.IsNameOf b) :
    (mulName n₁ n₂ a b hn₁ hn₂).right =
      mulNameRight n₁.left n₂.left n₁.right n₂.right a b := by rfl

/-- **Name-Invariance Theorem for Multiplication**: for any names `n₁ = {X | U}` of `a` and
`n₂ = {Y | V}` of `b`, `mulName n₁ n₂ a b hn₁ hn₂` is a name of `a * b`. -/
theorem mulName_isNameOf (n₁ n₂ : Name.{u}) (a b : SurrealNumber.{u})
    (hn₁ : n₁.IsNameOf a) (hn₂ : n₂.IsNameOf b) :
    (mulName n₁ n₂ a b hn₁ hn₂).IsNameOf (a * b) := by
  obtain ⟨ha_int, hL₁, hR₁⟩ := (isNameOf_iff_witness n₁ a).mp hn₁
  obtain ⟨hb_int, hL₂, hR₂⟩ := (isNameOf_iff_witness n₂ b).mp hn₂
  have ha' := mem_setOpenInterval_iff.mp ha_int
  have hb' := mem_setOpenInterval_iff.mp hb_int
  rw [setLtEl_def, elLtSet_def] at ha' hb'
  obtain ⟨_, hL_ab, hR_ab⟩ := (isNameOf_iff_witness (intimateMulName a b) (a * b)).mp
    (intimateMulName_isNameOf a b)
  rw [cutOf_left] at hL₁ hL₂
  rw [cutOf_right] at hR₁ hR₂
  rw [isNameOf_iff_witness]
  refine ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
    refine ⟨?_, ?_⟩
    · rintro z (⟨x, hx, y, hy, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
      · rw [sub_lt_iff_lt_add]
        simpa only [add_comm (a * b) (x * y)] using mul_lt_mul_four (ha'.1 x hx) (hb'.1 y hy)
      · rw [sub_lt_iff_lt_add]
        have hlt := mul_lt_mul_four (ha'.2 u hu) (hb'.2 v hv)
        have hl : u * b + a * v = a * v + u * b := by abel
        rwa [hl]
    · rintro w (⟨x, hx, v, hv, rfl⟩ | ⟨u, hu, y, hy, rfl⟩)
      · rw [lt_sub_iff_add_lt]
        have hlt := mul_lt_mul_four (ha'.1 x hx) (hb'.2 v hv)
        have hl : a * b + x * v = x * v + a * b := by abel
        rwa [hl]
      · rw [lt_sub_iff_add_lt]
        have hlt := mul_lt_mul_four (ha'.2 u hu) (hb'.1 y hy)
        have hr : a * y + u * b = u * b + a * y := by abel
        rwa [hr] at hlt
  · obtain ⟨w, hw, htw⟩ := hL_ab t ht
    rcases hw with ⟨⟨⟨ta, hta⟩, ⟨tb, htb⟩⟩, rfl⟩ | ⟨⟨⟨ua, hua⟩, ⟨vb, hvb⟩⟩, rfl⟩
    · obtain ⟨x, hx, htax⟩ := hL₁ ta hta
      obtain ⟨y, hy, htby⟩ := hL₂ tb htb
      refine ⟨x * b + a * y - x * y, Or.inl ⟨x, hx, y, hy, rfl⟩, le_trans htw ?_⟩
      have htb_b : tb.val < b := lt_of_le_of_gen_lt tb.gen_lt (mem_leftSet_iff.mp htb)
      have h1 := mul_le_mul_four htax (le_of_lt htb_b)
      have h2 := mul_le_mul_four (le_of_lt (ha'.1 x hx)) htby
      have hsum := _root_.add_le_add h1 h2
      have hl : (ta.val * b + x * tb.val) + (x * y + a * tb.val) =
          (ta.val * b + a * tb.val + x * y) + x * tb.val := by abel
      have hr : (ta.val * tb.val + x * b) + (x * tb.val + a * y) =
          (x * b + a * y + ta.val * tb.val) + x * tb.val := by abel
      rw [hl, hr, add_le_add_iff_right] at hsum
      have hl' : ta.val * b + a * tb.val - ta.val * tb.val + (ta.val * tb.val + x * y) =
          ta.val * b + a * tb.val + x * y := by abel
      have hr' : x * b + a * y - x * y + (ta.val * tb.val + x * y) =
          x * b + a * y + ta.val * tb.val := by abel
      rwa [← add_le_add_iff_right (ta.val * tb.val + x * y), hl', hr']
    · obtain ⟨u, hu, huau⟩ := hR₁ ua hua
      obtain ⟨v, hv, hvbv⟩ := hR₂ vb hvb
      refine ⟨u * b + a * v - u * v, Or.inr ⟨u, hu, v, hv, rfl⟩, le_trans htw ?_⟩
      have hvb_b : b < vb.val := mem_rightSet_iff.mp hvb
      have h1 := mul_le_mul_four (le_of_lt (ha'.2 u hu)) hvbv
      have h2 := mul_le_mul_four huau (le_of_lt hvb_b)
      have hsum := _root_.add_le_add h1 h2
      have hl : (a * vb.val + u * v) + (u * vb.val + ua.val * b) =
          (ua.val * b + a * vb.val + u * v) + u * vb.val := by abel
      have hr : (a * v + u * vb.val) + (u * b + ua.val * vb.val) =
          (u * b + a * v + ua.val * vb.val) + u * vb.val := by abel
      rw [hl, hr, add_le_add_iff_right] at hsum
      have hl' : ua.val * b + a * vb.val - ua.val * vb.val + (ua.val * vb.val + u * v) =
          ua.val * b + a * vb.val + u * v := by abel
      have hr' : u * b + a * v - u * v + (ua.val * vb.val + u * v) =
          u * b + a * v + ua.val * vb.val := by abel
      rwa [← add_le_add_iff_right (ua.val * vb.val + u * v), hl', hr']
  · obtain ⟨w, hw, hwt⟩ := hR_ab t ht
    rcases hw with ⟨⟨⟨ta, hta⟩, ⟨vb, hvb⟩⟩, rfl⟩ | ⟨⟨⟨ua, hua⟩, ⟨tb, htb⟩⟩, rfl⟩
    · obtain ⟨x, hx, htax⟩ := hL₁ ta hta
      obtain ⟨v, hv, hvbv⟩ := hR₂ vb hvb
      refine ⟨x * b + a * v - x * v, Or.inl ⟨x, hx, v, hv, rfl⟩, le_trans ?_ hwt⟩
      have hvb_b : b < vb.val := mem_rightSet_iff.mp hvb
      have h1 := mul_le_mul_four (le_of_lt (ha'.1 x hx)) hvbv
      have h2 := mul_le_mul_four htax (le_of_lt hvb_b)
      have hsum := _root_.add_le_add h1 h2
      have hl : (x * vb.val + a * v) + (ta.val * vb.val + x * b) =
          (x * b + a * v + ta.val * vb.val) + x * vb.val := by abel
      have hr : (x * v + a * vb.val) + (ta.val * b + x * vb.val) =
          (ta.val * b + a * vb.val + x * v) + x * vb.val := by abel
      rw [hl, hr, add_le_add_iff_right] at hsum
      have hl' : x * b + a * v - x * v + (x * v + ta.val * vb.val) =
          x * b + a * v + ta.val * vb.val := by abel
      have hr' : ta.val * b + a * vb.val - ta.val * vb.val + (x * v + ta.val * vb.val) =
          ta.val * b + a * vb.val + x * v := by abel
      rwa [← add_le_add_iff_right (x * v + ta.val * vb.val), hl', hr']
    · obtain ⟨u, hu, huau⟩ := hR₁ ua hua
      obtain ⟨y, hy, htby⟩ := hL₂ tb htb
      refine ⟨u * b + a * y - u * y, Or.inr ⟨u, hu, y, hy, rfl⟩, le_trans ?_ hwt⟩
      have htb_b : tb.val < b := lt_of_le_of_gen_lt tb.gen_lt (mem_leftSet_iff.mp htb)
      have h1 := mul_le_mul_four (le_of_lt (ha'.2 u hu)) htby
      have h2 := mul_le_mul_four huau (le_of_lt htb_b)
      have hsum := _root_.add_le_add h1 h2
      have hl : (a * y + u * tb.val) + (u * b + ua.val * tb.val) =
          (u * b + a * y + ua.val * tb.val) + u * tb.val := by abel
      have hr : (a * tb.val + u * y) + (u * tb.val + ua.val * b) =
          (ua.val * b + a * tb.val + u * y) + u * tb.val := by abel
      rw [hl, hr, add_le_add_iff_right] at hsum
      have hl' : u * b + a * y - u * y + (u * y + ua.val * tb.val) =
          u * b + a * y + ua.val * tb.val := by abel
      have hr' : ua.val * b + a * tb.val - ua.val * tb.val + (u * y + ua.val * tb.val) =
          ua.val * b + a * tb.val + u * y := by abel
      rwa [← add_le_add_iff_right (u * y + ua.val * tb.val), hl', hr']

/-! ### Commutative Ring and Ordered Ring Axioms -/

private theorem eq_of_isNameOf_eq_sets {n₁ n₂ : Name.{u}} {a b : SurrealNumber.{u}}
    (hn₁ : n₁.IsNameOf a) (hn₂ : n₂.IsNameOf b)
    (hL : n₁.left = n₂.left) (hR : n₁.right = n₂.right) : a = b := by
  rw [Name.isNameOf_iff] at hn₁ hn₂
  rw [← hn₁, ← hn₂]
  have h : n₁ = n₂ := Name.ext hL hR
  rw [h]

protected theorem mul_zero (a : SurrealNumber.{u}) : a * 0 = 0 := by
  have hn := mulName_isNameOf (intimateName a) (intimateName 0) a 0
    (intimateName_isNameOf a) (intimateName_isNameOf 0)
  have h0 : (intimateName (0 : SurrealNumber.{u})).IsNameOf 0 := intimateName_isNameOf 0
  refine eq_of_isNameOf_eq_sets hn h0 ?_ ?_ <;> ext z
  · simp [mulNameLeft]
  · simp [mulNameRight]

protected theorem mul_comm (a b : SurrealNumber.{u}) : a * b = b * a := by
  have hwf : WellFounded (fun p q : SurrealNumber.{u} × SurrealNumber.{u} ↦
      nadd (gen p.1) (gen p.2) < nadd (gen q.1) (gen q.2)) := mulRel_wf
  refine WellFounded.induction hwf (a, b) (C := fun p ↦ p.1 * p.2 = p.2 * p.1) ?_
  rintro ⟨a, b⟩ ih
  have h₁ := mulName_isNameOf (intimateName a) (intimateName b) a b
    (intimateName_isNameOf a) (intimateName_isNameOf b)
  have h₂ := mulName_isNameOf (intimateName b) (intimateName a) b a
    (intimateName_isNameOf b) (intimateName_isNameOf a)
  refine eq_of_isNameOf_eq_sets h₁ h₂ ?_ ?_ <;> ext z
  · simp only [mulName_left, mulNameLeft, Set.mem_union, Set.mem_ofPred_eq,
      intimateName_left, intimateName_right, Set.mem_image]
    constructor
    · rintro (⟨x, ⟨tx, htx, rfl⟩, y, ⟨ty, hty, rfl⟩, rfl⟩ |
          ⟨u, ⟨tu, htu, rfl⟩, v, ⟨tv, htv, rfl⟩, rfl⟩)
      · left
        refine ⟨ty.val, ⟨ty, hty, rfl⟩, tx.val, ⟨tx, htx, rfl⟩, ?_⟩
        rw [ih (tx.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, ty.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl ty.gen_lt),
          ih (tx.val, ty.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt (le_of_lt ty.gen_lt))]
        abel
      · right
        refine ⟨tv.val, ⟨tv, htv, rfl⟩, tu.val, ⟨tu, htu, rfl⟩, ?_⟩
        rw [ih (tu.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, tv.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tv.gen_lt),
          ih (tu.val, tv.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt (le_of_lt tv.gen_lt))]
        abel
    · rintro (⟨y, ⟨ty, hty, rfl⟩, x, ⟨tx, htx, rfl⟩, rfl⟩ |
          ⟨v, ⟨tv, htv, rfl⟩, u, ⟨tu, htu, rfl⟩, rfl⟩)
      · left
        refine ⟨tx.val, ⟨tx, htx, rfl⟩, ty.val, ⟨ty, hty, rfl⟩, ?_⟩
        rw [ih (tx.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, ty.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl ty.gen_lt),
          ih (tx.val, ty.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt (le_of_lt ty.gen_lt))]
        abel
      · right
        refine ⟨tu.val, ⟨tu, htu, rfl⟩, tv.val, ⟨tv, htv, rfl⟩, ?_⟩
        rw [ih (tu.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, tv.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tv.gen_lt),
          ih (tu.val, tv.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt (le_of_lt tv.gen_lt))]
        abel
  · simp only [mulName_right, mulNameRight, Set.mem_union, Set.mem_ofPred_eq,
      intimateName_left, intimateName_right, Set.mem_image]
    constructor
    · rintro (⟨x, ⟨tx, htx, rfl⟩, v, ⟨tv, htv, rfl⟩, rfl⟩ |
          ⟨u, ⟨tu, htu, rfl⟩, y, ⟨ty, hty, rfl⟩, rfl⟩)
      · right
        refine ⟨tv.val, ⟨tv, htv, rfl⟩, tx.val, ⟨tx, htx, rfl⟩, ?_⟩
        rw [ih (tx.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, tv.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tv.gen_lt),
          ih (tx.val, tv.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt (le_of_lt tv.gen_lt))]
        abel
      · left
        refine ⟨ty.val, ⟨ty, hty, rfl⟩, tu.val, ⟨tu, htu, rfl⟩, ?_⟩
        rw [ih (tu.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, ty.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl ty.gen_lt),
          ih (tu.val, ty.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt (le_of_lt ty.gen_lt))]
        abel
    · rintro (⟨y, ⟨ty, hty, rfl⟩, u, ⟨tu, htu, rfl⟩, rfl⟩ |
          ⟨v, ⟨tv, htv, rfl⟩, x, ⟨tx, htx, rfl⟩, rfl⟩)
      · right
        refine ⟨tu.val, ⟨tu, htu, rfl⟩, ty.val, ⟨ty, hty, rfl⟩, ?_⟩
        rw [ih (tu.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, ty.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl ty.gen_lt),
          ih (tu.val, ty.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt (le_of_lt ty.gen_lt))]
        abel
      · left
        refine ⟨tx.val, ⟨tx, htx, rfl⟩, tv.val, ⟨tv, htv, rfl⟩, ?_⟩
        rw [ih (tx.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, tv.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tv.gen_lt),
          ih (tx.val, tv.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt (le_of_lt tv.gen_lt))]
        abel

protected theorem zero_mul (a : SurrealNumber.{u}) : 0 * a = 0 :=
  (SurrealNumber.mul_comm 0 a).trans (SurrealNumber.mul_zero a)

private noncomputable def oneSimpleName : Name.{u} where
  left := {0}
  right := ∅
  small_left := small_single 0
  small_right := inferInstance
  lt := by rw [setLtSet_def]; intro _ _ _ h; exact False.elim h

private theorem oneSimpleName_isNameOf : (oneSimpleName.{u}).IsNameOf 1 := by
  rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
    cutOf_right]
  refine ⟨⟨by rintro _ rfl; exact zero_lt_one, fun _ h ↦ False.elim h⟩, fun t _ ↦ ⟨0, rfl, ?_⟩,
    fun t ht ↦ ?_⟩
  · have hlt : gen t.val < 1 := gen_one ▸ t.gen_lt
    rw [Order.lt_one_iff] at hlt
    rw [eq_zero_of_gen_eq_zero hlt]
  · have hlt : gen t.val < 1 := gen_one ▸ t.gen_lt
    rw [Order.lt_one_iff] at hlt
    exact False.elim (lt_asymm zero_lt_one (eq_zero_of_gen_eq_zero hlt ▸ mem_rightSet_iff.mp ht))

protected theorem mul_one (a : SurrealNumber.{u}) : a * 1 = a := by
  refine WellFoundedLT.induction (motive := fun α : Ordinal.{u} ↦
    ∀ a : SurrealNumber.{u}, gen a = α → a * 1 = a) (gen a) ?_ a rfl
  intro α ih a ha
  have h1 := mulName_isNameOf (intimateName a) oneSimpleName a 1
    (intimateName_isNameOf a) oneSimpleName_isNameOf
  have h2 := intimateName_isNameOf a
  refine eq_of_isNameOf_eq_sets h1 h2 ?_ ?_ <;> ext z
  · simp only [mulName_left, mulNameLeft, oneSimpleName, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, false_and, exists_false, and_false,
      or_false, intimateName_left, Set.mem_image]
    constructor
    · rintro ⟨x, ⟨tx, htx, rfl⟩, y, rfl, rfl⟩
      simp only [ih (gen tx.val) (ha ▸ tx.gen_lt) tx.val rfl, SurrealNumber.mul_zero,
        _root_.add_zero, _root_.sub_zero]
      exact ⟨tx, htx, rfl⟩
    · rintro ⟨tx, htx, rfl⟩
      refine ⟨tx.val, ⟨tx, htx, rfl⟩, 0, rfl, ?_⟩
      simp only [ih (gen tx.val) (ha ▸ tx.gen_lt) tx.val rfl, SurrealNumber.mul_zero,
        _root_.add_zero, _root_.sub_zero]
  · simp only [mulName_right, mulNameRight, oneSimpleName, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, false_and, exists_false, and_false,
      false_or, intimateName_right, Set.mem_image]
    constructor
    · rintro ⟨u, ⟨tu, htu, rfl⟩, y, rfl, rfl⟩
      simp only [ih (gen tu.val) (ha ▸ tu.gen_lt) tu.val rfl, SurrealNumber.mul_zero,
        _root_.add_zero, _root_.sub_zero]
      exact ⟨tu, htu, rfl⟩
    · rintro ⟨tu, htu, rfl⟩
      refine ⟨tu.val, ⟨tu, htu, rfl⟩, 0, rfl, ?_⟩
      simp only [ih (gen tu.val) (ha ▸ tu.gen_lt) tu.val rfl, SurrealNumber.mul_zero,
        _root_.add_zero, _root_.sub_zero]

protected theorem one_mul (a : SurrealNumber.{u}) : 1 * a = a :=
  (SurrealNumber.mul_comm 1 a).trans (SurrealNumber.mul_one a)

protected theorem neg_mul (a b : SurrealNumber.{u}) : (-a) * b = -(a * b) := by
  have hwf : WellFounded (fun p q : SurrealNumber.{u} × SurrealNumber.{u} ↦
      nadd (gen p.1) (gen p.2) < nadd (gen q.1) (gen q.2)) := mulRel_wf
  refine WellFounded.induction hwf (a, b) (C := fun p ↦ (-p.1) * p.2 = -(p.1 * p.2)) ?_
  rintro ⟨a, b⟩ ih
  have hn1 : (negName (intimateName a)).IsNameOf (-a) :=
    negName_isNameOf (intimateName_isNameOf a)
  have hL_eq := mulName_isNameOf (negName (intimateName a)) (intimateName b) (-a) b
    hn1 (intimateName_isNameOf b)
  have hR_eq : (negName (intimateMulName a b)).IsNameOf (-(a * b)) :=
    negName_isNameOf (intimateMulName_isNameOf a b)
  refine eq_of_isNameOf_eq_sets hL_eq hR_eq ?_ ?_ <;> ext z
  · simp only [mulName_left, mulNameLeft, negName_left, negName_right, setNeg_def,
      Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, intimateName_left, intimateName_right]
    change (∃ x, (∃ x', (∃ t ∈ rightSet a, t.val = x') ∧ -x' = x) ∧
          ∃ y, (∃ t ∈ leftSet b, t.val = y) ∧ x * b + (-a) * y - x * y = z) ∨
        (∃ u, (∃ u', (∃ t ∈ leftSet a, t.val = u') ∧ -u' = u) ∧
          ∃ v, (∃ t ∈ rightSet b, t.val = v) ∧ u * b + (-a) * v - u * v = z) ↔
      ∃ w ∈ mulR a b, -w = z
    simp only [mulR, Set.mem_union, Set.mem_range, Prod.exists]
    constructor
    · rintro (⟨x, ⟨x', ⟨tx, htx, rfl⟩, rfl⟩, y, ⟨ty, hty, rfl⟩, rfl⟩ |
          ⟨u, ⟨u', ⟨tu, htu, rfl⟩, rfl⟩, v, ⟨tv, htv, rfl⟩, rfl⟩)
      · refine ⟨tx.val * b + a * ty.val - tx.val * ty.val, Or.inr ⟨⟨tx, htx⟩, ⟨ty, hty⟩, rfl⟩, ?_⟩
        rw [ih (tx.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, ty.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl ty.gen_lt),
          ih (tx.val, ty.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt (le_of_lt ty.gen_lt))]
        abel
      · refine ⟨tu.val * b + a * tv.val - tu.val * tv.val, Or.inl ⟨⟨tu, htu⟩, ⟨tv, htv⟩, rfl⟩, ?_⟩
        rw [ih (tu.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, tv.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tv.gen_lt),
          ih (tu.val, tv.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt (le_of_lt tv.gen_lt))]
        abel
    · rintro ⟨w, (⟨⟨tu, htu⟩, ⟨tv, htv⟩, rfl⟩ | ⟨⟨tx, htx⟩, ⟨ty, hty⟩, rfl⟩), rfl⟩
      · refine Or.inr ⟨-tu.val, ⟨tu.val, ⟨tu, htu, rfl⟩, rfl⟩, tv.val, ⟨tv, htv, rfl⟩, ?_⟩
        rw [ih (tu.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, tv.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tv.gen_lt),
          ih (tu.val, tv.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt (le_of_lt tv.gen_lt))]
        abel
      · refine Or.inl ⟨-tx.val, ⟨tx.val, ⟨tx, htx, rfl⟩, rfl⟩, ty.val, ⟨ty, hty, rfl⟩, ?_⟩
        rw [ih (tx.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, ty.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl ty.gen_lt),
          ih (tx.val, ty.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt (le_of_lt ty.gen_lt))]
        abel
  · simp only [mulName_right, mulNameRight, negName_left, negName_right, setNeg_def,
      Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, intimateName_left, intimateName_right]
    change (∃ x, (∃ x', (∃ t ∈ rightSet a, t.val = x') ∧ -x' = x) ∧
          ∃ v, (∃ t ∈ rightSet b, t.val = v) ∧ x * b + (-a) * v - x * v = z) ∨
        (∃ u, (∃ u', (∃ t ∈ leftSet a, t.val = u') ∧ -u' = u) ∧
          ∃ y, (∃ t ∈ leftSet b, t.val = y) ∧ u * b + (-a) * y - u * y = z) ↔
      ∃ w ∈ mulL a b, -w = z
    simp only [mulL, Set.mem_union, Set.mem_range, Prod.exists]
    constructor
    · rintro (⟨x, ⟨x', ⟨tx, htx, rfl⟩, rfl⟩, v, ⟨tv, htv, rfl⟩, rfl⟩ |
          ⟨u, ⟨u', ⟨tu, htu, rfl⟩, rfl⟩, y, ⟨ty, hty, rfl⟩, rfl⟩)
      · refine ⟨tx.val * b + a * tv.val - tx.val * tv.val, Or.inr ⟨⟨tx, htx⟩, ⟨tv, htv⟩, rfl⟩, ?_⟩
        rw [ih (tx.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, tv.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tv.gen_lt),
          ih (tx.val, tv.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt (le_of_lt tv.gen_lt))]
        abel
      · refine ⟨tu.val * b + a * ty.val - tu.val * ty.val, Or.inl ⟨⟨tu, htu⟩, ⟨ty, hty⟩, rfl⟩, ?_⟩
        rw [ih (tu.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, ty.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl ty.gen_lt),
          ih (tu.val, ty.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt (le_of_lt ty.gen_lt))]
        abel
    · rintro ⟨w, (⟨⟨tu, htu⟩, ⟨ty, hty⟩, rfl⟩ | ⟨⟨tx, htx⟩, ⟨tv, htv⟩, rfl⟩), rfl⟩
      · refine Or.inr ⟨-tu.val, ⟨tu.val, ⟨tu, htu, rfl⟩, rfl⟩, ty.val, ⟨ty, hty, rfl⟩, ?_⟩
        rw [ih (tu.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, ty.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl ty.gen_lt),
          ih (tu.val, ty.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt (le_of_lt ty.gen_lt))]
        abel
      · refine Or.inl ⟨-tx.val, ⟨tx.val, ⟨tx, htx, rfl⟩, rfl⟩, tv.val, ⟨tv, htv, rfl⟩, ?_⟩
        rw [ih (tx.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, tv.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tv.gen_lt),
          ih (tx.val, tv.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt (le_of_lt tv.gen_lt))]
        abel

protected theorem mul_neg (a b : SurrealNumber.{u}) : a * (-b) = -(a * b) := by
  rw [SurrealNumber.mul_comm a (-b), SurrealNumber.neg_mul, SurrealNumber.mul_comm b a]

protected theorem mul_add (a b c : SurrealNumber.{u}) : a * (b + c) = a * b + a * c := by
  let rank : SurrealNumber.{u} × SurrealNumber.{u} × SurrealNumber.{u} → Ordinal.{u} :=
    fun t ↦ nadd (gen t.1) (nadd (gen t.2.1) (gen t.2.2))
  have hwf : WellFounded (InvImage (· < ·) rank) := InvImage.wf rank Ordinal.lt_wf
  refine WellFounded.induction hwf (a, b, c)
    (C := fun t ↦ t.1 * (t.2.1 + t.2.2) = t.1 * t.2.1 + t.1 * t.2.2) ?_
  rintro ⟨a, b, c⟩ ih
  have hn_bc := addName_isNameOf (intimateName b) (intimateName c) b c
    (intimateName_isNameOf b) (intimateName_isNameOf c)
  have hL := mulName_isNameOf (intimateName a) (addName (intimateName b) (intimateName c) b c
    (intimateName_isNameOf b) (intimateName_isNameOf c)) a (b + c)
    (intimateName_isNameOf a) hn_bc
  have h_ab := mulName_isNameOf (intimateName a) (intimateName b) a b
    (intimateName_isNameOf a) (intimateName_isNameOf b)
  have h_ac := mulName_isNameOf (intimateName a) (intimateName c) a c
    (intimateName_isNameOf a) (intimateName_isNameOf c)
  have hR := addName_isNameOf _ _ (a * b) (a * c) h_ab h_ac
  refine eq_of_isNameOf_eq_sets hL hR ?_ ?_ <;> ext z
  · simp only [mulName_left, mulNameLeft, addName_left, addName_right, setAddEl_def, elAddSet_def,
      Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, intimateName_left, intimateName_right]
    constructor
    · rintro (⟨x, ⟨tx, htx, rfl⟩, w, (⟨y, ⟨ty, hty, rfl⟩, rfl⟩ | ⟨w₀, ⟨tw, htw, rfl⟩, rfl⟩), rfl⟩ |
          ⟨u, ⟨tu, htu, rfl⟩, w, (⟨v, ⟨tv, htv, rfl⟩, rfl⟩ | ⟨w₀, ⟨tw, htw, rfl⟩, rfl⟩), rfl⟩)
      · left
        refine ⟨tx.val * b + a * ty.val - tx.val * ty.val,
          Or.inl ⟨tx.val, ⟨tx, htx, rfl⟩, ty.val, ⟨ty, hty, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tx.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, ty.val, c) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_lt_of_le ty.gen_lt le_rfl)),
          ih (tx.val, ty.val, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_lt_of_le ty.gen_lt le_rfl)))]
        abel
      · right
        refine ⟨tx.val * c + a * tw.val - tx.val * tw.val,
          Or.inl ⟨tx.val, ⟨tx, htx, rfl⟩, tw.val, ⟨tw, htw, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tx.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, b, tw.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)),
          ih (tx.val, b, tw.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)))]
        abel
      · left
        refine ⟨tu.val * b + a * tv.val - tu.val * tv.val,
          Or.inr ⟨tu.val, ⟨tu, htu, rfl⟩, tv.val, ⟨tv, htv, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tu.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, tv.val, c) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_lt_of_le tv.gen_lt le_rfl)),
          ih (tu.val, tv.val, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_lt_of_le tv.gen_lt le_rfl)))]
        abel
      · right
        refine ⟨tu.val * c + a * tw.val - tu.val * tw.val,
          Or.inr ⟨tu.val, ⟨tu, htu, rfl⟩, tw.val, ⟨tw, htw, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tu.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, b, tw.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)),
          ih (tu.val, b, tw.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)))]
        abel
    · rintro (⟨_, (⟨x, ⟨tx, htx, rfl⟩, y, ⟨ty, hty, rfl⟩, rfl⟩ |
            ⟨u, ⟨tu, htu, rfl⟩, v, ⟨tv, htv, rfl⟩, rfl⟩), rfl⟩ |
          ⟨_, (⟨x, ⟨tx, htx, rfl⟩, w, ⟨tw, htw, rfl⟩, rfl⟩ |
            ⟨u, ⟨tu, htu, rfl⟩, w, ⟨tw, htw, rfl⟩, rfl⟩), rfl⟩)
      · left
        refine ⟨tx.val, ⟨tx, htx, rfl⟩, ty.val + c, Or.inl ⟨ty.val, ⟨ty, hty, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tx.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, ty.val, c) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_lt_of_le ty.gen_lt le_rfl)),
          ih (tx.val, ty.val, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_lt_of_le ty.gen_lt le_rfl)))]
        abel
      · right
        refine ⟨tu.val, ⟨tu, htu, rfl⟩, tv.val + c, Or.inl ⟨tv.val, ⟨tv, htv, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tu.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, tv.val, c) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_lt_of_le tv.gen_lt le_rfl)),
          ih (tu.val, tv.val, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_lt_of_le tv.gen_lt le_rfl)))]
        abel
      · left
        refine ⟨tx.val, ⟨tx, htx, rfl⟩, b + tw.val, Or.inr ⟨tw.val, ⟨tw, htw, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tx.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, b, tw.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)),
          ih (tx.val, b, tw.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)))]
        abel
      · right
        refine ⟨tu.val, ⟨tu, htu, rfl⟩, b + tw.val, Or.inr ⟨tw.val, ⟨tw, htw, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tu.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, b, tw.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)),
          ih (tu.val, b, tw.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)))]
        abel
  · simp only [mulName_right, mulNameRight, addName_left, addName_right, setAddEl_def,
      elAddSet_def, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, intimateName_left,
      intimateName_right]
    constructor
    · rintro (⟨x, ⟨tx, htx, rfl⟩, w, (⟨v, ⟨tv, htv, rfl⟩, rfl⟩ | ⟨w₀, ⟨tw, htw, rfl⟩, rfl⟩), rfl⟩ |
          ⟨u, ⟨tu, htu, rfl⟩, w, (⟨y, ⟨ty, hty, rfl⟩, rfl⟩ | ⟨w₀, ⟨tw, htw, rfl⟩, rfl⟩), rfl⟩)
      · left
        refine ⟨tx.val * b + a * tv.val - tx.val * tv.val,
          Or.inl ⟨tx.val, ⟨tx, htx, rfl⟩, tv.val, ⟨tv, htv, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tx.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, tv.val, c) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_lt_of_le tv.gen_lt le_rfl)),
          ih (tx.val, tv.val, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_lt_of_le tv.gen_lt le_rfl)))]
        abel
      · right
        refine ⟨tx.val * c + a * tw.val - tx.val * tw.val,
          Or.inl ⟨tx.val, ⟨tx, htx, rfl⟩, tw.val, ⟨tw, htw, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tx.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, b, tw.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)),
          ih (tx.val, b, tw.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)))]
        abel
      · left
        refine ⟨tu.val * b + a * ty.val - tu.val * ty.val,
          Or.inr ⟨tu.val, ⟨tu, htu, rfl⟩, ty.val, ⟨ty, hty, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tu.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, ty.val, c) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_lt_of_le ty.gen_lt le_rfl)),
          ih (tu.val, ty.val, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_lt_of_le ty.gen_lt le_rfl)))]
        abel
      · right
        refine ⟨tu.val * c + a * tw.val - tu.val * tw.val,
          Or.inr ⟨tu.val, ⟨tu, htu, rfl⟩, tw.val, ⟨tw, htw, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tu.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, b, tw.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)),
          ih (tu.val, b, tw.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)))]
        abel
    · rintro (⟨_, (⟨x, ⟨tx, htx, rfl⟩, v, ⟨tv, htv, rfl⟩, rfl⟩ |
            ⟨u, ⟨tu, htu, rfl⟩, y, ⟨ty, hty, rfl⟩, rfl⟩), rfl⟩ |
          ⟨_, (⟨x, ⟨tx, htx, rfl⟩, w, ⟨tw, htw, rfl⟩, rfl⟩ |
            ⟨u, ⟨tu, htu, rfl⟩, w, ⟨tw, htw, rfl⟩, rfl⟩), rfl⟩)
      · left
        refine ⟨tx.val, ⟨tx, htx, rfl⟩, tv.val + c, Or.inl ⟨tv.val, ⟨tv, htv, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tx.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, tv.val, c) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_lt_of_le tv.gen_lt le_rfl)),
          ih (tx.val, tv.val, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_lt_of_le tv.gen_lt le_rfl)))]
        abel
      · right
        refine ⟨tu.val, ⟨tu, htu, rfl⟩, ty.val + c, Or.inl ⟨ty.val, ⟨ty, hty, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tu.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, ty.val, c) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_lt_of_le ty.gen_lt le_rfl)),
          ih (tu.val, ty.val, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_lt_of_le ty.gen_lt le_rfl)))]
        abel
      · left
        refine ⟨tx.val, ⟨tx, htx, rfl⟩, b + tw.val, Or.inr ⟨tw.val, ⟨tw, htw, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tx.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt le_rfl),
          ih (a, b, tw.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)),
          ih (tx.val, b, tw.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tx.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)))]
        abel
      · right
        refine ⟨tu.val, ⟨tu, htu, rfl⟩, b + tw.val, Or.inr ⟨tw.val, ⟨tw, htw, rfl⟩, rfl⟩, ?_⟩
        rw [ih (tu.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt le_rfl),
          ih (a, b, tw.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)),
          ih (tu.val, b, tw.val) (Ordinal.nadd_lt_nadd_of_lt_of_le tu.gen_lt
            (le_of_lt (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl tw.gen_lt)))]
        abel

protected theorem add_mul (a b c : SurrealNumber.{u}) : (a + b) * c = a * c + b * c := by
  rw [SurrealNumber.mul_comm (a + b) c, SurrealNumber.mul_add, SurrealNumber.mul_comm c a,
    SurrealNumber.mul_comm c b]

protected theorem sub_mul (a b c : SurrealNumber.{u}) : (a - b) * c = a * c - b * c := by
  change (a + -b) * c = a * c + -(b * c)
  rw [SurrealNumber.add_mul, SurrealNumber.neg_mul]

protected theorem mul_sub (a b c : SurrealNumber.{u}) : a * (b - c) = a * b - a * c := by
  change a * (b + -c) = a * b + -(a * c)
  rw [SurrealNumber.mul_add, SurrealNumber.mul_neg]

protected theorem mul_assoc (a b c : SurrealNumber.{u}) : a * b * c = a * (b * c) := by
  let rank : SurrealNumber.{u} × SurrealNumber.{u} × SurrealNumber.{u} → Ordinal.{u} :=
    fun t ↦ nadd (gen t.1) (nadd (gen t.2.1) (gen t.2.2))
  have hwf : WellFounded (InvImage (· < ·) rank) := InvImage.wf rank Ordinal.lt_wf
  refine WellFounded.induction hwf (a, b, c)
    (C := fun t ↦ t.1 * t.2.1 * t.2.2 = t.1 * (t.2.1 * t.2.2)) ?_
  rintro ⟨a, b, c⟩ ih
  have hab := mulName_isNameOf (intimateName a) (intimateName b) a b
    (intimateName_isNameOf a) (intimateName_isNameOf b)
  have hbc := mulName_isNameOf (intimateName b) (intimateName c) b c
    (intimateName_isNameOf b) (intimateName_isNameOf c)
  have hL := mulName_isNameOf _ (intimateName c) (a * b) c hab (intimateName_isNameOf c)
  have hR := mulName_isNameOf (intimateName a) _ a (b * c) (intimateName_isNameOf a) hbc
  have assoc_term : ∀ (p : Total (gen a)) (q : Total (gen b)) (r : Total (gen c)),
      (p.val * b + a * q.val - p.val * q.val) * c +
          a * b * r.val - (p.val * b + a * q.val - p.val * q.val) * r.val =
        p.val * (b * c) + a * (q.val * c + b * r.val - q.val * r.val) -
          p.val * (q.val * c + b * r.val - q.val * r.val) := by
    intro p q r
    simp only [SurrealNumber.add_mul, SurrealNumber.sub_mul, SurrealNumber.mul_add,
      SurrealNumber.mul_sub]
    rw [ih (p.val, b, c) (Ordinal.nadd_lt_nadd_of_lt_of_le p.gen_lt le_rfl),
      ih (a, q.val, c) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
        (Ordinal.nadd_lt_nadd_of_lt_of_le q.gen_lt le_rfl)),
      ih (p.val, q.val, c) (Ordinal.nadd_lt_nadd_of_lt_of_le p.gen_lt
        (le_of_lt (Ordinal.nadd_lt_nadd_of_lt_of_le q.gen_lt le_rfl))),
      ih (a, b, r.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
        (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl r.gen_lt)),
      ih (p.val, b, r.val) (Ordinal.nadd_lt_nadd_of_lt_of_le p.gen_lt
        (le_of_lt (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl r.gen_lt))),
      ih (a, q.val, r.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
        (Ordinal.nadd_lt_nadd_of_lt_of_le q.gen_lt (le_of_lt r.gen_lt))),
      ih (p.val, q.val, r.val) (Ordinal.nadd_lt_nadd_of_lt_of_le p.gen_lt
        (le_of_lt (Ordinal.nadd_lt_nadd_of_lt_of_le q.gen_lt (le_of_lt r.gen_lt))))]
    abel
  refine eq_of_isNameOf_eq_sets hL hR ?_ ?_ <;> ext z
  · simp only [mulName_left, mulName_right, mulNameLeft, mulNameRight, Set.mem_union,
      Set.mem_ofPred_eq, intimateName_left, intimateName_right, Set.mem_image]
    constructor
    · rintro (⟨l, (⟨x, ⟨tx, htx, rfl⟩, y, ⟨ty, hty, rfl⟩, rfl⟩ |
            ⟨u, ⟨tu, htu, rfl⟩, v, ⟨tv, htv, rfl⟩, rfl⟩),
          w, ⟨tz, htz, rfl⟩, rfl⟩ |
        ⟨r, (⟨x, ⟨tx, htx, rfl⟩, v, ⟨tv, htv, rfl⟩, rfl⟩ |
            ⟨u, ⟨tu, htu, rfl⟩, y, ⟨ty, hty, rfl⟩, rfl⟩),
          w, ⟨tw, htw, rfl⟩, rfl⟩)
      · exact Or.inl ⟨tx.val, ⟨tx, htx, rfl⟩, ty.val * c + b * tz.val - ty.val * tz.val,
          Or.inl ⟨ty.val, ⟨ty, hty, rfl⟩, tz.val, ⟨tz, htz, rfl⟩, rfl⟩,
          (assoc_term tx ty tz).symm⟩
      · exact Or.inr ⟨tu.val, ⟨tu, htu, rfl⟩, tv.val * c + b * tz.val - tv.val * tz.val,
          Or.inr ⟨tv.val, ⟨tv, htv, rfl⟩, tz.val, ⟨tz, htz, rfl⟩, rfl⟩,
          (assoc_term tu tv tz).symm⟩
      · exact Or.inl ⟨tx.val, ⟨tx, htx, rfl⟩, tv.val * c + b * tw.val - tv.val * tw.val,
          Or.inr ⟨tv.val, ⟨tv, htv, rfl⟩, tw.val, ⟨tw, htw, rfl⟩, rfl⟩,
          (assoc_term tx tv tw).symm⟩
      · exact Or.inr ⟨tu.val, ⟨tu, htu, rfl⟩, ty.val * c + b * tw.val - ty.val * tw.val,
          Or.inl ⟨ty.val, ⟨ty, hty, rfl⟩, tw.val, ⟨tw, htw, rfl⟩, rfl⟩,
          (assoc_term tu ty tw).symm⟩
    · rintro (⟨x, ⟨tx, htx, rfl⟩, l, (⟨y, ⟨ty, hty, rfl⟩, w, ⟨tz, htz, rfl⟩, rfl⟩ |
            ⟨v, ⟨tv, htv, rfl⟩, w, ⟨tw, htw, rfl⟩, rfl⟩), rfl⟩ |
        ⟨u, ⟨tu, htu, rfl⟩, r, (⟨y, ⟨ty, hty, rfl⟩, w, ⟨tw, htw, rfl⟩, rfl⟩ |
            ⟨v, ⟨tv, htv, rfl⟩, w, ⟨tz, htz, rfl⟩, rfl⟩), rfl⟩)
      · exact Or.inl ⟨tx.val * b + a * ty.val - tx.val * ty.val,
          Or.inl ⟨tx.val, ⟨tx, htx, rfl⟩, ty.val, ⟨ty, hty, rfl⟩, rfl⟩,
          tz.val, ⟨tz, htz, rfl⟩, assoc_term tx ty tz⟩
      · exact Or.inr ⟨tx.val * b + a * tv.val - tx.val * tv.val,
          Or.inl ⟨tx.val, ⟨tx, htx, rfl⟩, tv.val, ⟨tv, htv, rfl⟩, rfl⟩,
          tw.val, ⟨tw, htw, rfl⟩, assoc_term tx tv tw⟩
      · exact Or.inr ⟨tu.val * b + a * ty.val - tu.val * ty.val,
          Or.inr ⟨tu.val, ⟨tu, htu, rfl⟩, ty.val, ⟨ty, hty, rfl⟩, rfl⟩,
          tw.val, ⟨tw, htw, rfl⟩, assoc_term tu ty tw⟩
      · exact Or.inl ⟨tu.val * b + a * tv.val - tu.val * tv.val,
          Or.inr ⟨tu.val, ⟨tu, htu, rfl⟩, tv.val, ⟨tv, htv, rfl⟩, rfl⟩,
          tz.val, ⟨tz, htz, rfl⟩, assoc_term tu tv tz⟩
  · simp only [mulName_left, mulName_right, mulNameLeft, mulNameRight, Set.mem_union,
      Set.mem_ofPred_eq, intimateName_left, intimateName_right, Set.mem_image]
    constructor
    · rintro (⟨l, (⟨x, ⟨tx, htx, rfl⟩, y, ⟨ty, hty, rfl⟩, rfl⟩ |
            ⟨u, ⟨tu, htu, rfl⟩, v, ⟨tv, htv, rfl⟩, rfl⟩),
          w, ⟨tw, htw, rfl⟩, rfl⟩ |
        ⟨r, (⟨x, ⟨tx, htx, rfl⟩, v, ⟨tv, htv, rfl⟩, rfl⟩ |
            ⟨u, ⟨tu, htu, rfl⟩, y, ⟨ty, hty, rfl⟩, rfl⟩),
          w, ⟨tz, htz, rfl⟩, rfl⟩)
      · exact Or.inl ⟨tx.val, ⟨tx, htx, rfl⟩, ty.val * c + b * tw.val - ty.val * tw.val,
          Or.inl ⟨ty.val, ⟨ty, hty, rfl⟩, tw.val, ⟨tw, htw, rfl⟩, rfl⟩,
          (assoc_term tx ty tw).symm⟩
      · exact Or.inr ⟨tu.val, ⟨tu, htu, rfl⟩, tv.val * c + b * tw.val - tv.val * tw.val,
          Or.inr ⟨tv.val, ⟨tv, htv, rfl⟩, tw.val, ⟨tw, htw, rfl⟩, rfl⟩,
          (assoc_term tu tv tw).symm⟩
      · exact Or.inl ⟨tx.val, ⟨tx, htx, rfl⟩, tv.val * c + b * tz.val - tv.val * tz.val,
          Or.inr ⟨tv.val, ⟨tv, htv, rfl⟩, tz.val, ⟨tz, htz, rfl⟩, rfl⟩,
          (assoc_term tx tv tz).symm⟩
      · exact Or.inr ⟨tu.val, ⟨tu, htu, rfl⟩, ty.val * c + b * tz.val - ty.val * tz.val,
          Or.inl ⟨ty.val, ⟨ty, hty, rfl⟩, tz.val, ⟨tz, htz, rfl⟩, rfl⟩,
          (assoc_term tu ty tz).symm⟩
    · rintro (⟨x, ⟨tx, htx, rfl⟩, r, (⟨y, ⟨ty, hty, rfl⟩, w, ⟨tw, htw, rfl⟩, rfl⟩ |
            ⟨v, ⟨tv, htv, rfl⟩, w, ⟨tz, htz, rfl⟩, rfl⟩), rfl⟩ |
        ⟨u, ⟨tu, htu, rfl⟩, l, (⟨y, ⟨ty, hty, rfl⟩, w, ⟨tz, htz, rfl⟩, rfl⟩ |
            ⟨v, ⟨tv, htv, rfl⟩, w, ⟨tw, htw, rfl⟩, rfl⟩), rfl⟩)
      · exact Or.inl ⟨tx.val * b + a * ty.val - tx.val * ty.val,
          Or.inl ⟨tx.val, ⟨tx, htx, rfl⟩, ty.val, ⟨ty, hty, rfl⟩, rfl⟩,
          tw.val, ⟨tw, htw, rfl⟩, assoc_term tx ty tw⟩
      · exact Or.inr ⟨tx.val * b + a * tv.val - tx.val * tv.val,
          Or.inl ⟨tx.val, ⟨tx, htx, rfl⟩, tv.val, ⟨tv, htv, rfl⟩, rfl⟩,
          tz.val, ⟨tz, htz, rfl⟩, assoc_term tx tv tz⟩
      · exact Or.inr ⟨tu.val * b + a * ty.val - tu.val * ty.val,
          Or.inr ⟨tu.val, ⟨tu, htu, rfl⟩, ty.val, ⟨ty, hty, rfl⟩, rfl⟩,
          tz.val, ⟨tz, htz, rfl⟩, assoc_term tu ty tz⟩
      · exact Or.inl ⟨tu.val * b + a * tv.val - tu.val * tv.val,
          Or.inr ⟨tu.val, ⟨tu, htu, rfl⟩, tv.val, ⟨tv, htv, rfl⟩, rfl⟩,
          tw.val, ⟨tw, htw, rfl⟩, assoc_term tu tv tw⟩

/-- `SurrealNumber.{u}` forms a commutative ring under Conway addition and multiplication
(`Conway.tex` lines 633–635). -/
noncomputable instance instCommRing : CommRing SurrealNumber.{u} where
  zero_mul := SurrealNumber.zero_mul
  mul_zero := SurrealNumber.mul_zero
  one_mul := SurrealNumber.one_mul
  mul_one := SurrealNumber.mul_one
  mul_assoc := SurrealNumber.mul_assoc
  mul_comm := SurrealNumber.mul_comm
  left_distrib := SurrealNumber.mul_add
  right_distrib := SurrealNumber.add_mul
  neg_add_cancel := SurrealNumber.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

/-- Product of two strictly positive Conway numbers is strictly positive
(`Conway.tex` line 634, correcting the typographical `0 > 0` to `x > 0`). -/
protected theorem mul_pos {x y : SurrealNumber.{u}} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  have h4 := mul_lt_mul_four hx hy
  simpa only [SurrealNumber.zero_mul, SurrealNumber.mul_zero, _root_.zero_add,
    _root_.add_zero] using h4

/-- `SurrealNumber.{u}` is a strictly ordered commutative ring (`Conway.tex` lines 633–635). -/
noncomputable instance instIsStrictOrderedRing : IsStrictOrderedRing SurrealNumber.{u} where
  zero_le_one := le_of_lt zero_lt_one
  exists_pair_ne := ⟨0, 1, ne_of_lt zero_lt_one⟩
  add_le_add_left a b hab c := SurrealNumber.add_le_add hab le_rfl
  le_of_add_le_add_left a b c h := (SurrealNumber.add_le_add_iff_left b c a).mp h
  mul_lt_mul_of_pos_left a ha b c hbc := by
    have hpos : 0 < a * (c - b) := SurrealNumber.mul_pos ha (sub_pos.mpr hbc)
    rw [SurrealNumber.mul_sub, sub_pos] at hpos
    exact hpos
  mul_lt_mul_of_pos_right a ha b c hbc := by
    have hpos : 0 < (c - b) * a := SurrealNumber.mul_pos (sub_pos.mpr hbc) ha
    rw [SurrealNumber.sub_mul, sub_pos] at hpos
    exact hpos

end SurrealNumber

end Papers.arxiv_2101_11790
