module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. Gray, Nik Ruškuc, "ON GROUPS OF
   UNITS OF SPECIAL AND ONE-RELATOR INVERSE MONOIDS", arXiv:2103.02995v2,
   https://arxiv.org/abs/2103.02995, DOI: https://doi.org/10.1017/s1474748023000439. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02995.BenoisClosure
public import Papers.arxiv_2103_02995.FreeSubstitutions
public import Papers.arxiv_2103_02995.PosetMarkers

import PaperLib.GroupTheory.OneRelator.MagnusHelpers
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import TauCeti.GroupTheory.PresentedGroup

/-!
# Section 5: Concrete Examples (Motivating Monoid, O'Hare Monoid, and Higman's Example)

Formalizes Section 5 (L2147–2470) of Gray and Ruškuc, *On groups of units
of special and one-relator inverse monoids* (`arXiv:2103.02995v2`), together with the remaining
unit-presentation and non-isomorphism statements for the Section 3 motivating example (L702–715),
under standard Lean axioms.

## Main declarations

- **Motivating one-relator inverse monoid** (L702–715, L2154–2176):
  - `sec3NaivePresentedGroupEquivFreeGroup`: `Gp⟨x, y, z | x y x z x y x = 1⟩ ≃* F_{x,y}`;
  - `sec3MotivatingUnitsEquiv`: `Gp⟨x, t | x t² x t³ x t² x = 1⟩ ≃* U(Inv⟨a, b, c | …⟩)` via
    Corollary 3.13 (`HasPosetMarkers` on `{a, bcb⁻¹}`);
  - `sec3Motivating_isOneRelatorGroup_units` and `sec3Motivating_units_not_mulEquiv_naive`.
- **Subsection 5.1: O'Hare monoid** (L2185–2332):
  - `ohareNaivePresentedGroupEquivFreeGroup`: `H = Gp⟨α, β, γ, δ | α β γ δ β = 1⟩ ≃* F₃`;
  - `ohareAltRel`, `ohareEquivAlt`: alternative relator `u = (aba⁻¹)(aca⁻¹)(ad)…` presenting
    `OHare`;
  - `ohareAlt_minPieces`: minimal invertible pieces `[aba⁻¹, aca⁻¹, ad]` of `u`;
  - `ohareUnitsEquivPresentedGroup`, `ohareUnitsEquivPresentedGroup_via_poset`:
    `Gp⟨x, y, z | x y z y z² x² y z y z = 1⟩ ≃* U(OHare)` via both `(F3)` (Corollary 3.15) and
    poset markers (Theorem 3.11 / Corollary 3.13);
  - `ohareUnits_tietze_step1`, `ohareUnits_tietze_step2`, `ohareUnits_mulEquiv_freeGroup`,
    `ohare_isOneRelatorGroup_units`, `ohare_units_not_mulEquiv_naive`: `U(OHare) ≃* F₂ ≇ H`.
- **Subsection 5.2: The G. Higman / Pride example** (Proposition 5.1, L2364–2470):
  - `bs23_closure_a4_b_eq_top`: in `B = Gp⟨a, b | b⁻¹ a² b a⁻³ = 1⟩`, `⟨a⁴, b⟩ = B`;
  - `higmanX_isNielsenReduced`, `higmanX_lift_injective`, `higmanX_basisEquiv`:
    `X = {ab⁻¹a², b, a⁴}` is Nielsen reduced and freely generates a rank-3 subgroup of `F_{a,b}`;
  - `higmanKEquivFreeGroup`, `higman_not_freeForSubstitution`: `K = Gp⟨x, y, z | xyz⁻¹ = 1⟩ ≃* F₂`,
    yet `φ̂ : K → G = Gp⟨a, b | (ab⁻¹a²) b a⁻⁴ = 1⟩` maps `z² y ≠ y z³` to `a⁸ b = b a¹²`;
  - `not_isMinimalInvertible_pow_four`: `a⁴` cannot be a minimal invertible piece.

## Source correspondence

- Section 3 motivating example (`main.tex` L702–715) and Section 5
  opening (L2154–2176).
- Subsection 5.1 (L2185–2332).
- Subsection 5.2 and Proposition 5.1 (L2364–2470).
-/

public section

namespace Papers.arxiv_2103_02995

open PaperLib

universe u v

private local instance instDecidableEqFreeMonoidExamples {β : Type*} [DecidableEq β] :
    DecidableEq (FreeMonoid β) :=
  FreeMonoid.toListEquiv.decidableEq

private noncomputable def freeSubgroupBasisOfInj {α : Type u} {ι : Type v} {β : Type*}
    (F : PieceFactorisation α ι) (p : β → FreeGroup α)
    (hp_inj : Function.Injective (FreeGroup.lift p))
    (hp_mem : ∀ y : β, p y ∈ F.freeSubgroup)
    (hp_gen : ∀ q ∈ F.pieceSet, FreeMonoid.toFreeGroup q ∈ (FreeGroup.lift p).range) :
    FreeGroup β ≃* F.freeSubgroup := by
  have hle : ∀ g : FreeGroup β, FreeGroup.lift p g ∈ F.freeSubgroup := by
    intro g
    induction g using FreeGroup.induction_on with
    | one => simp
    | of y => simpa using hp_mem y
    | inv_of y _ => simpa using F.freeSubgroup.inv_mem (hp_mem y)
    | mul _ _ iha ihb => simpa [map_mul] using F.freeSubgroup.mul_mem iha ihb
  let φ : FreeGroup β →* F.freeSubgroup := (FreeGroup.lift p).codRestrict F.freeSubgroup hle
  refine MulEquiv.ofBijective φ ⟨fun x y hxy ↦ hp_inj (congrArg Subtype.val hxy), fun ⟨x, hx⟩ ↦ ?_⟩
  have hsub : F.freeSubgroup ≤ (FreeGroup.lift p).range := by
    rw [F.freeSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨q, hq, rfl⟩
    exact hp_gen q hq
  rcases hsub hx with ⟨g, rfl⟩
  exact ⟨g, Subtype.ext rfl⟩

private lemma freeSubgroupBasisOfInj_of {α : Type u} {ι : Type v} {β : Type*}
    (F : PieceFactorisation α ι) (p : β → FreeGroup α)
    (hp_inj : Function.Injective (FreeGroup.lift p))
    (hp_mem : ∀ y : β, p y ∈ F.freeSubgroup)
    (hp_gen : ∀ q ∈ F.pieceSet, FreeMonoid.toFreeGroup q ∈ (FreeGroup.lift p).range) (y : β) :
    (freeSubgroupBasisOfInj F p hp_inj hp_mem hp_gen (FreeGroup.of y)).1 = p y := by
  change FreeGroup.lift p (FreeGroup.of y) = p y
  exact FreeGroup.lift_apply_of

private lemma mem_pieceSet_minimalPieceFactorisation_unit {α : Type u}
    (w q : FreeMonoid (α × Bool)) :
    q ∈ (minimalPieceFactorisation (fun _ : Unit ↦ w)).pieceSet ↔
      q ∈ relatorMinPieceList ({w} : Set (FreeMonoid (α × Bool))) w (Set.mem_singleton w) := by
  rw [minimalPieceFactorisation_pieceSet, Set.range_const, mem_relatorMinimalPieces_iff]
  exact ⟨fun ⟨_, hr, hq⟩ ↦ by cases Set.mem_singleton_iff.mp hr; exact hq,
    fun hq ↦ ⟨w, Set.mem_singleton w, hq⟩⟩

private def specialInverseMonoidEquivOfMkEqOne {α : Type u}
    {Q₁ Q₂ : Set (FreeMonoid (α × Bool))}
    (h₁ : ∀ r ∈ Q₁, SpecialInverseMonoid.mkWord Q₂ r = 1)
    (h₂ : ∀ r ∈ Q₂, SpecialInverseMonoid.mkWord Q₁ r = 1) :
    SpecialInverseMonoid Q₁ ≃* SpecialInverseMonoid Q₂ :=
  SpecialInverseMonoid.equivOfConEq (SpecialInverseMonoid.conGen_specialInverseRel_eq h₁ h₂)

private lemma specialInverseMonoidEquivOfMkEqOne_mk {α : Type u}
    {Q₁ Q₂ : Set (FreeMonoid (α × Bool))}
    (h₁ : ∀ r ∈ Q₁, SpecialInverseMonoid.mkWord Q₂ r = 1)
    (h₂ : ∀ r ∈ Q₂, SpecialInverseMonoid.mkWord Q₁ r = 1)
    (w : FreeMonoid (α × Bool)) :
    specialInverseMonoidEquivOfMkEqOne h₁ h₂ (SpecialInverseMonoid.mkWord Q₁ w) =
      SpecialInverseMonoid.mkWord Q₂ w :=
  SpecialInverseMonoid.equivOfConEq_mkWord _ w

private lemma isUnit_star_examples {M : Type*} [InverseMonoid M] {x : M} (hx : IsUnit x) :
    IsUnit (star x) := by
  rcases hx with ⟨u, rfl⟩
  have hinv : star (↑u⁻¹ : M) = (u : M) := InverseMonoid.star_eq_of_mul_eq_one u.mul_inv
  refine ⟨⟨star (u : M), (u : M), ?_, ?_⟩, rfl⟩
  · have h := congrArg star u.inv_mul
    rwa [star_mul, hinv, star_one] at h
  · have h := congrArg star u.mul_inv
    rwa [star_mul, hinv, star_one] at h

private lemma not_isUnit_bicyclic_p_examples : ¬ IsUnit Semigroup.BicyclicMonoid.p := by
  rintro ⟨u, hup⟩
  have hmul : (↑u⁻¹ : Semigroup.BicyclicMonoid) * Semigroup.BicyclicMonoid.p = 1 := by
    rw [← hup]; exact u.inv_mul
  have h1 := congrArg Semigroup.BicyclicMonoid.left hmul
  have h2 := congrArg Semigroup.BicyclicMonoid.right hmul
  simp only [Semigroup.BicyclicMonoid.mul_left, Semigroup.BicyclicMonoid.mul_right,
    Semigroup.BicyclicMonoid.p_left, Semigroup.BicyclicMonoid.p_right,
    Semigroup.BicyclicMonoid.one_left, Semigroup.BicyclicMonoid.one_right] at h1 h2
  omega

private lemma isMinimalInvertible_of_prefix_bicyclic_hom {α M : Type*} [Monoid M]
    (π : FreeMonoid α →* M) (φ : M →* Semigroup.BicyclicMonoid)
    {w : FreeMonoid α} (hw_unit : IsUnit (π w)) (hw_ne : w ≠ 1)
    (hpref : ∀ k : ℕ, 0 < k → k < w.toList.length →
      φ (π (FreeMonoid.ofList (w.toList.take k))) = Semigroup.BicyclicMonoid.p) :
    FreeMonoid.IsMinimalInvertible π w := by
  refine ⟨hw_ne, hw_unit, fun p q hpq hp1 hq1 hp_unit ↦ ?_⟩
  have hlen : w.toList.length = p.toList.length + q.toList.length := by
    rw [hpq, FreeMonoid.toList_mul, List.length_append]
  have hp_pos : 0 < p.toList.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hp1 (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
  have hq_pos : 0 < q.toList.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hq1 (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
  have htake : FreeMonoid.ofList (w.toList.take p.toList.length) = p := by
    rw [hpq, FreeMonoid.toList_mul, List.take_left, FreeMonoid.ofList_toList]
  have hp_img := hpref p.toList.length hp_pos (by omega)
  rw [htake] at hp_img
  exact not_isUnit_bicyclic_p_examples (hp_img ▸ (hp_unit.map φ))

private def freeGroupHomEquivFun (γ H : Type*) [Group H] :
    (FreeGroup γ →* H) ≃ (γ → H) where
  toFun φ a := φ (FreeGroup.of a)
  invFun f := FreeGroup.lift f
  left_inv _ := FreeGroup.ext_hom _ _ fun _ ↦ by simp
  right_inv _ := by ext a; simp

private def homCongrOfMulEquiv {G₁ G₂ H : Type*} [Group G₁] [Group G₂] [Group H]
    (e : G₁ ≃* G₂) : (G₁ →* H) ≃ (G₂ →* H) where
  toFun φ := φ.comp e.symm.toMonoidHom
  invFun ψ := ψ.comp e.toMonoidHom
  left_inv φ := by ext x; simp
  right_inv ψ := by ext y; simp

/-! ## 1. Motivating One-Relator Inverse Monoid (`L702–715`, `L2155–2176`) -/

/-- Relator `x y x z x y x` obtained by naively turning the pieces `a, bc²b⁻¹, bc³b⁻¹` of the
motivating example into independent generators `0 ↦ x, 1 ↦ y, 2 ↦ z`. -/
@[expose] def sec3NaiveRel : FreeGroup (Fin 3) :=
  FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 2 *
    FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0

/-- The naive piece presentation `Gp⟨x, y, z | x y x z x y x = 1⟩` is isomorphic to the free
group `FreeGroup Bool` on `{x, y}` (`L704`, `L2160`). -/
def sec3NaivePresentedGroupEquivFreeGroup :
    PresentedGroup ({sec3NaiveRel} : Set (FreeGroup (Fin 3))) ≃* FreeGroup Bool := by
  let x : FreeGroup Bool := FreeGroup.of false
  let y : FreeGroup Bool := FreeGroup.of true
  let f : Fin 3 → FreeGroup Bool
    | 0 => x
    | 1 => y
    | 2 => (x * y * x)⁻¹ * (x * y * x)⁻¹
  have hf_rel : ∀ w ∈ ({sec3NaiveRel} : Set (FreeGroup (Fin 3))), FreeGroup.lift f w = 1 := by
    rintro _ rfl
    simp [sec3NaiveRel, f, x, y, mul_assoc]
  let g : Bool → PresentedGroup ({sec3NaiveRel} : Set (FreeGroup (Fin 3)))
    | false => PresentedGroup.of 0
    | true => PresentedGroup.of 1
  refine MonoidHom.toMulEquiv (PresentedGroup.toGroup hf_rel) (FreeGroup.lift g) ?_ ?_
  · apply PresentedGroup.ext
    intro i
    have hrel :
        (PresentedGroup.of 0 : PresentedGroup ({sec3NaiveRel} : Set (FreeGroup (Fin 3)))) *
          PresentedGroup.of 1 * PresentedGroup.of 0 * PresentedGroup.of 2 *
          PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0 = 1 := by
      have h1 := PresentedGroup.one_of_mem (rels := ({sec3NaiveRel} : Set (FreeGroup (Fin 3)))) rfl
      simp only [sec3NaiveRel] at h1
      exact h1
    fin_cases i
    · simp [f, x, g]
    · simp [f, y, g]
    · have hz : (PresentedGroup.of 2 : PresentedGroup ({sec3NaiveRel} : Set (FreeGroup (Fin 3)))) =
          (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0)⁻¹ *
            (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0)⁻¹ := by
        calc PresentedGroup.of (2 : Fin 3)
            = (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0)⁻¹ *
                (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0 *
                  PresentedGroup.of 2 * PresentedGroup.of 0 * PresentedGroup.of 1 *
                  PresentedGroup.of 0) *
                (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0)⁻¹ := by group
          _ = (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0)⁻¹ *
                (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0)⁻¹ := by
              rw [hrel, mul_one]
      simpa [f, x, y, g] using hz.symm
  · apply FreeGroup.ext_hom
    intro b
    cases b <;> simp [g, f, x, y]

/-- Basis `{a, bcb⁻¹}` (`0 ↦ a`, `1 ↦ b c b⁻¹`) for the minimal-piece subgroup `H` of the
motivating example (`L2164`). -/
@[expose] def sec3MotivatingBasis : Fin 2 → FreeGroup (Fin 3)
  | 0 => FreeGroup.of 0
  | 1 => FreeGroup.of 1 * FreeGroup.of 2 * (FreeGroup.of 1)⁻¹

/-- `{a, bcb⁻¹}` freely generates a rank-2 free subgroup of `FreeGroup (Fin 3)`. -/
theorem sec3MotivatingBasis_lift_injective :
    Function.Injective (FreeGroup.lift sec3MotivatingBasis) := by
  let a_mark : Fin 2 → Fin 3 := ![0, 2]
  exact lift_injective_of_private_markers (p := sec3MotivatingBasis) (a := a_mark)
    (fun i ↦ by fin_cases i <;> rw [mem_letterSet_iff] <;> decide)
    (fun i j hne ↦ by
      fin_cases i <;> fin_cases j <;> simp only [mem_letterSet_iff]
      all_goals first | exact (hne rfl).elim | decide)

/-- Free basis isomorphism `FreeGroup (Fin 2) ≃* H` onto the minimal-piece subgroup `H` of
`SpecialInverseMonoid sec3MotivatingRelSet` (`L2164`). -/
noncomputable def sec3MotivatingBasis_freeBasis :
    FreeGroup (Fin 2) ≃*
      (minimalPieceFactorisation (fun _ : Unit ↦ sec3MotivatingRel)).freeSubgroup := by
  let F := minimalPieceFactorisation (fun _ : Unit ↦ sec3MotivatingRel)
  have hmin :
      relatorMinPieceList ({sec3MotivatingRel} : Set (FreeMonoid (Fin 3 × Bool)))
          sec3MotivatingRel (Set.mem_singleton sec3MotivatingRel) =
        [sec3ExA, sec3PieceBC2, sec3ExA, sec3PieceBC3, sec3ExA, sec3PieceBC2, sec3ExA] :=
    sec3Motivating_minPieces
  refine freeSubgroupBasisOfInj F sec3MotivatingBasis sec3MotivatingBasis_lift_injective ?_ ?_
  · have hmem : ∀ q ∈ [sec3ExA, sec3PieceBC2, sec3ExA, sec3PieceBC3,
        sec3ExA, sec3PieceBC2, sec3ExA], FreeMonoid.toFreeGroup q ∈ F.freeSubgroup := by
      intro q hq
      refine F.toFreeGroup_mem_freeSubgroup ?_
      rw [mem_pieceSet_minimalPieceFactorisation_unit, hmin]
      exact hq
    have ha : sec3MotivatingBasis 0 ∈ F.freeSubgroup := by
      have ha' := hmem sec3ExA (by simp)
      have h0 : FreeMonoid.toFreeGroup sec3ExA = sec3MotivatingBasis 0 := rfl
      exact h0 ▸ ha'
    have hbc : sec3MotivatingBasis 1 ∈ F.freeSubgroup := by
      have hprod : FreeMonoid.toFreeGroup sec3PieceBC3 * (FreeMonoid.toFreeGroup sec3PieceBC2)⁻¹ =
          sec3MotivatingBasis 1 := by
        apply FreeGroup.toWord_injective
        decide
      exact hprod ▸ F.freeSubgroup.mul_mem (hmem sec3PieceBC3 (by simp))
        (F.freeSubgroup.inv_mem (hmem sec3PieceBC2 (by simp)))
    intro y
    fin_cases y <;> assumption
  · intro q hq
    rw [mem_pieceSet_minimalPieceFactorisation_unit, hmin] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have h1 : FreeGroup.lift sec3MotivatingBasis (FreeGroup.of 1 ^ 2) =
        FreeMonoid.toFreeGroup sec3PieceBC2 := by apply FreeGroup.toWord_injective; decide
    have h2 : FreeGroup.lift sec3MotivatingBasis (FreeGroup.of 1 ^ 3) =
        FreeMonoid.toFreeGroup sec3PieceBC3 := by apply FreeGroup.toWord_injective; decide
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact ⟨FreeGroup.of 0, rfl⟩
      | exact ⟨_, h1⟩
      | exact ⟨_, h2⟩

/-- The basis `{a, bcb⁻¹}` satisfies the poset-marker hypotheses of Theorem 3.11
(`HasPosetMarkers`, `L2165`). -/
theorem sec3MotivatingBasis_hasPosetMarkers : HasPosetMarkers sec3MotivatingBasis := by
  let a_mark : Fin 2 → Fin 3 := ![0, 2]
  refine hasPosetMarkers_of_private_markers (p := sec3MotivatingBasis) (a := a_mark) ?_ ?_
  · have hcr0 : FreeGroup.IsCyclicallyReduced (sec3MotivatingBasis 0).toWord := by
      change FreeGroup.IsCyclicallyReduced (FreeGroup.of (0 : Fin 3)).toWord
      rw [FreeGroup.toWord_of]
      exact FreeGroup.IsCyclicallyReduced.singleton
    have h0 : a_mark 0 ∈ letterSet (cyclicallyReduce (sec3MotivatingBasis 0)) := by
      rw [cyclicallyReduce_eq_self hcr0]
      simp [sec3MotivatingBasis, a_mark]
    have h1 : a_mark 1 ∈ letterSet (cyclicallyReduce (sec3MotivatingBasis 1)) := by
      have hconj : IsConj (cyclicallyReduce (sec3MotivatingBasis 1)) (FreeGroup.of 2) :=
        (isConj_cyclicallyReduce _).symm.trans
          (isConj_iff.mpr ⟨(FreeGroup.of 1)⁻¹, by simp [sec3MotivatingBasis, mul_assoc]⟩)
      have hcr2 : FreeGroup.IsCyclicallyReduced (FreeGroup.of (2 : Fin 3)).toWord := by
        rw [FreeGroup.toWord_of]
        exact FreeGroup.IsCyclicallyReduced.singleton
      rw [letterSet_eq_of_isCyclicallyReduced_of_isConj
        (isCyclicallyReduced_cyclicallyReduce _) hcr2 hconj]
      simp [a_mark]
    intro i
    fin_cases i <;> assumption
  · intro i j hne
    fin_cases i <;> fin_cases j <;> simp only [mem_letterSet_iff]
    all_goals first | exact (hne rfl).elim | decide

/-- The defining unit-group relator word `x t² x t³ x t² x` (`0 ↦ x`, `1 ↦ t`) for the Section 3
motivating example (`L714`, `L2175`). -/
@[expose] def sec3MotivatingUnitsRelWord : FreeMonoid (Fin 2 × Bool) :=
  let x : FreeMonoid (Fin 2 × Bool) := FreeMonoid.of (0, true)
  let t : FreeMonoid (Fin 2 × Bool) := FreeMonoid.of (1, true)
  x * t ^ 2 * x * t ^ 3 * x * t ^ 2 * x

/-- **Section 5 Motivating Example** (`L2155–2176`, `L714`): via Theorem 3.11 and Corollary 3.13,
the group of units `(SpecialInverseMonoid sec3MotivatingRelSet)ˣ` is isomorphic to
`Gp⟨x, t | x t² x t³ x t² x = 1⟩`. -/
noncomputable def sec3MotivatingUnitsEquiv :
    PresentedGroup
        ({FreeMonoid.toFreeGroup sec3MotivatingUnitsRelWord} : Set (FreeGroup (Fin 2))) ≃*
      (SpecialInverseMonoid sec3MotivatingRelSet)ˣ := by
  let q : Fin 3 → FreeMonoid (Fin 3 × Bool)
    | 0 => sec3ExA
    | 1 => sec3PieceBC2
    | 2 => sec3PieceBC3
  let q' : Fin 3 → FreeMonoid (Fin 2 × Bool)
    | 0 => FreeMonoid.of (0, true)
    | 1 => FreeMonoid.of (1, true) ^ 2
    | 2 => FreeMonoid.of (1, true) ^ 3
  let rOuter : FreeMonoid (Fin 3 × Bool) :=
    FreeMonoid.of (0, true) * FreeMonoid.of (1, true) * FreeMonoid.of (0, true) *
      FreeMonoid.of (2, true) * FreeMonoid.of (0, true) * FreeMonoid.of (1, true) *
      FreeMonoid.of (0, true)
  have hval : (fun y : Fin 2 ↦ (sec3MotivatingBasis_freeBasis (FreeGroup.of y)).1) =
      sec3MotivatingBasis := funext fun y ↦ by
    dsimp only [sec3MotivatingBasis_freeBasis]
    exact freeSubgroupBasisOfInj_of _ _ _ _ _ y
  have hq' : ∀ j : Fin 3,
      FreeGroup.lift (fun y : Fin 2 ↦ (sec3MotivatingBasis_freeBasis (FreeGroup.of y)).1)
        (FreeMonoid.toFreeGroup (q' j)) = FreeMonoid.toFreeGroup (q j) := by
    intro j
    rw [hval]
    fin_cases j <;> (apply FreeGroup.toWord_injective; decide)
  have hr : signedSubst q rOuter = sec3MotivatingRel := by
    simp only [rOuter, q, map_mul, signedSubst_of_true]
    exact FreeMonoid.ext (by decide)
  have hr' : signedSubst q' rOuter = sec3MotivatingUnitsRelWord := by
    simp [rOuter, q', sec3MotivatingUnitsRelWord, map_mul, mul_assoc]
  have hp : HasPosetMarkers
      fun y : Fin 2 ↦ (sec3MotivatingBasis_freeBasis (FreeGroup.of y)).1 :=
    hval.symm ▸ sec3MotivatingBasis_hasPosetMarkers
  have hiso := units_mulEquiv_presentedGroup_of_poset_markers sec3MotivatingRel
    sec3MotivatingBasis_freeBasis hp q q' hq' rOuter hr
  rw [hr'] at hiso
  exact hiso

/-- The group of units of the motivating monoid is a one-relator group (`L2173–2176`). -/
theorem sec3Motivating_isOneRelatorGroup_units :
    Group.IsOneRelatorGroup (SpecialInverseMonoid sec3MotivatingRelSet)ˣ := by
  have hval : (fun y : Fin 2 ↦ (sec3MotivatingBasis_freeBasis (FreeGroup.of y)).1) =
      sec3MotivatingBasis := funext fun y ↦ by
    dsimp only [sec3MotivatingBasis_freeBasis]
    exact freeSubgroupBasisOfInj_of _ _ _ _ _ y
  exact isOneRelatorGroup_units_of_poset_markers sec3MotivatingRel sec3MotivatingBasis_freeBasis
    (hval.symm ▸ sec3MotivatingBasis_hasPosetMarkers)

/-- The group of units of `SpecialInverseMonoid sec3MotivatingRelSet` is *not* isomorphic to the
naive piece group `PresentedGroup {sec3NaiveRel} ≃* FreeGroup Bool` (`L713`, `L2160`): the former
has only `2` homomorphisms to `Multiplicative (ZMod 2)` while `FreeGroup Bool` has `4`. -/
theorem sec3Motivating_units_not_mulEquiv_naive :
    IsEmpty ((SpecialInverseMonoid sec3MotivatingRelSet)ˣ ≃*
      PresentedGroup ({sec3NaiveRel} : Set (FreeGroup (Fin 3)))) := by
  refine ⟨fun e ↦ ?_⟩
  let rU := FreeMonoid.toFreeGroup sec3MotivatingUnitsRelWord
  have hfull : PresentedGroup ({rU} : Set (FreeGroup (Fin 2))) ≃* FreeGroup Bool :=
    (sec3MotivatingUnitsEquiv.trans e).trans sec3NaivePresentedGroupEquivFreeGroup
  let eqLeft : (PresentedGroup ({rU} : Set (FreeGroup (Fin 2))) →* Multiplicative (ZMod 2)) ≃
      Multiplicative (ZMod 2) :=
    { toFun := fun φ ↦ φ (PresentedGroup.of 0)
      invFun := fun c ↦
        PresentedGroup.toGroup (f := fun i : Fin 2 ↦ match i with | 0 => c | 1 => 1)
          (by
            rintro _ rfl
            have hc4 : ∀ z : Multiplicative (ZMod 2), z ^ 4 = 1 := by decide
            have hrel_c : c * 1 ^ 2 * c * 1 ^ 3 * c * 1 ^ 2 * c = 1 := by
              simpa [one_pow, mul_one, pow_succ, pow_zero, mul_assoc] using hc4 c
            simpa [rU, sec3MotivatingUnitsRelWord, map_mul, map_pow, mul_assoc] using hrel_c)
      left_inv := fun φ ↦ by
        apply PresentedGroup.ext
        intro i
        have hrU : rU = FreeGroup.of 0 * FreeGroup.of 1 ^ 2 * FreeGroup.of 0 *
            FreeGroup.of 1 ^ 3 * FreeGroup.of 0 * FreeGroup.of 1 ^ 2 * FreeGroup.of 0 := by
          apply FreeGroup.toWord_injective; decide
        have h1' : φ (PresentedGroup.mk ({rU} : Set (FreeGroup (Fin 2)))
            (FreeGroup.of 0 * FreeGroup.of 1 ^ 2 * FreeGroup.of 0 *
              FreeGroup.of 1 ^ 3 * FreeGroup.of 0 * FreeGroup.of 1 ^ 2 * FreeGroup.of 0)) = 1 := by
          rw [← hrU, PresentedGroup.one_of_mem (rels := ({rU} : Set _)) rfl, map_one]
        simp only [map_mul, map_pow] at h1'
        have h1'' : φ (PresentedGroup.of (0 : Fin 2)) * φ (PresentedGroup.of 1) ^ 2 *
            φ (PresentedGroup.of 0) * φ (PresentedGroup.of 1) ^ 3 * φ (PresentedGroup.of 0) *
            φ (PresentedGroup.of 1) ^ 2 * φ (PresentedGroup.of 0) = 1 := h1'
        have hrel :
            φ (PresentedGroup.of (0 : Fin 2)) ^ 4 * φ (PresentedGroup.of 1) ^ 7 = 1 := by
          have hcomm : ∀ a b : Multiplicative (ZMod 2),
              a ^ 4 * b ^ 7 = a * b ^ 2 * a * b ^ 3 * a * b ^ 2 * a := by decide
          rw [hcomm, h1'']
        have hpow4 : ∀ z : Multiplicative (ZMod 2), z ^ 4 = 1 := by decide
        have hpow7 : ∀ z : Multiplicative (ZMod 2), z ^ 7 = z := by decide
        rw [hpow4, one_mul, hpow7] at hrel
        fin_cases i
        · simp [PresentedGroup.of]
        · change 1 = φ (PresentedGroup.of 1)
          exact hrel.symm
      right_inv := fun c ↦ by simp [PresentedGroup.of] }
  let eqAll : Multiplicative (ZMod 2) ≃ (Bool → Multiplicative (ZMod 2)) :=
    eqLeft.symm.trans ((homCongrOfMulEquiv hfull).trans (freeGroupHomEquivFun Bool _))
  have hcard := Fintype.card_congr eqAll
  revert hcard
  decide

/-! ## 2. Subsection 5.1: The O'Hare Monoid (`L2185–2333`) -/

/-- Relator `α β γ δ β` defining the naive piece group `H = Gp⟨α, β, γ, δ | α β γ δ β = 1⟩`
for the O'Hare monoid (`L2218`). -/
@[expose] def ohareNaiveRel : FreeGroup (Fin 4) :=
  FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 3 * FreeGroup.of 1

/-- The naive piece group `H = Gp⟨α, β, γ, δ | α β γ δ β = 1⟩` of the O'Hare monoid is free
of rank 3 on `{α, β, γ}` (`L2222–2223`). -/
def ohareNaivePresentedGroupEquivFreeGroup :
    PresentedGroup ({ohareNaiveRel} : Set (FreeGroup (Fin 4))) ≃* FreeGroup (Fin 3) := by
  let α : FreeGroup (Fin 3) := FreeGroup.of 0
  let β : FreeGroup (Fin 3) := FreeGroup.of 1
  let γ : FreeGroup (Fin 3) := FreeGroup.of 2
  let f : Fin 4 → FreeGroup (Fin 3)
    | 0 => α
    | 1 => β
    | 2 => γ
    | 3 => (α * β * γ)⁻¹ * β⁻¹
  have hf_rel : ∀ w ∈ ({ohareNaiveRel} : Set (FreeGroup (Fin 4))), FreeGroup.lift f w = 1 := by
    rintro _ rfl
    simp [ohareNaiveRel, f, α, β, γ, mul_assoc]
  let g : Fin 3 → PresentedGroup ({ohareNaiveRel} : Set (FreeGroup (Fin 4))) :=
    fun i ↦ PresentedGroup.of i.castSucc
  refine MonoidHom.toMulEquiv (PresentedGroup.toGroup hf_rel) (FreeGroup.lift g) ?_ ?_
  · apply PresentedGroup.ext
    intro i
    have hrel :
        (PresentedGroup.of 0 : PresentedGroup ({ohareNaiveRel} : Set (FreeGroup (Fin 4)))) *
          PresentedGroup.of 1 * PresentedGroup.of 2 * PresentedGroup.of 3 *
          PresentedGroup.of 1 = 1 := by
      have h1 := PresentedGroup.one_of_mem (rels := ({ohareNaiveRel} : Set (FreeGroup (Fin 4)))) rfl
      simp only [ohareNaiveRel] at h1
      exact h1
    fin_cases i
    · simp [f, α, g]
    · simp [f, β, g]
    · simp [f, γ, g]
    · have hδ : (PresentedGroup.of 3 : PresentedGroup ({ohareNaiveRel} : Set (FreeGroup (Fin 4)))) =
          (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 2)⁻¹ *
            (PresentedGroup.of 1)⁻¹ := by
        calc PresentedGroup.of (3 : Fin 4)
            = (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 2)⁻¹ *
                (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 2 *
                  PresentedGroup.of 3 * PresentedGroup.of 1) * (PresentedGroup.of 1)⁻¹ := by group
          _ = (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 2)⁻¹ *
                (PresentedGroup.of 1)⁻¹ := by rw [hrel, mul_one]
      simpa [f, α, β, γ, g] using hδ.symm
  · apply FreeGroup.ext_hom
    intro j
    fin_cases j <;> simp [g, f, α, β, γ]

/-- Alternative invertible piece `x ≡ a b a⁻¹` for the O'Hare monoid (`L2241–2243`). -/
@[expose] def ohareAltX : FreeMonoid (Fin 4 × Bool) :=
  ohareA * ohareB * FreeMonoid.of (0, false)

/-- Alternative invertible piece `y ≡ a c a⁻¹` for the O'Hare monoid (`L2241–2243`). -/
@[expose] def ohareAltY : FreeMonoid (Fin 4 × Bool) :=
  ohareA * ohareC * FreeMonoid.of (0, false)

/-- Alternative invertible piece `z ≡ a d` (`= γ`) for the O'Hare monoid (`L2243`). -/
@[expose] def ohareAltZ : FreeMonoid (Fin 4 × Bool) :=
  ohareA * ohareD

/-- Alternative O'Hare relator `u ≡ (aba⁻¹)(aca⁻¹)(ad)(aca⁻¹)(ad)²(aba⁻¹)²(aca⁻¹)(ad)(aca⁻¹)(ad)`
(`L2248–2261`). -/
@[expose] def ohareAltRel : FreeMonoid (Fin 4 × Bool) :=
  ohareAltX * ohareAltY * ohareAltZ * ohareAltY * ohareAltZ * ohareAltZ *
    ohareAltX * ohareAltX * ohareAltY * ohareAltZ * ohareAltY * ohareAltZ

/-- Singleton relator set `{ohareAltRel}` (`L2268–2269`). -/
@[expose] def ohareAltRelSet : Set (FreeMonoid (Fin 4 × Bool)) := {ohareAltRel}

/-- The words `aba⁻¹`, `aca⁻¹`, and `ad` are units in `SpecialInverseMonoid ohareRelSet`
(`L2232–2245`). -/
theorem isUnit_ohareAltPieces :
    IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareAltX) ∧
      IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareAltY) ∧
      IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareAltZ) := by
  obtain ⟨hα, hβ, hγ, hδ⟩ := isUnit_ohare_pieces
  have hx_unit : IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareAltX) := by
    have hprod : IsUnit
        (SpecialInverseMonoid.mkWord ohareRelSet
          (ohareDelta * FreeMonoid.wordInv ohareAlpha)) := by
      rw [map_mul, SpecialInverseMonoid.mkWord_wordInv]
      exact hδ.mul (isUnit_star_examples hα)
    have hred : redWord (ohareDelta * FreeMonoid.wordInv ohareAlpha) = ohareAltX := by
      apply FreeMonoid.ext; rw [redWord_def, toList_freeGroupToWord]; decide
    rwa [← mk_redWord_eq_of_isUnit hprod, hred] at hprod
  have hy_unit : IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareAltY) := by
    have hprod : IsUnit
        (SpecialInverseMonoid.mkWord ohareRelSet
          (ohareBeta * FreeMonoid.wordInv ohareGamma)) := by
      rw [map_mul, SpecialInverseMonoid.mkWord_wordInv]
      exact hβ.mul (isUnit_star_examples hγ)
    have hred : redWord (ohareBeta * FreeMonoid.wordInv ohareGamma) = ohareAltY := by
      apply FreeMonoid.ext; rw [redWord_def, toList_freeGroupToWord]; decide
    rwa [← mk_redWord_eq_of_isUnit hprod, hred] at hprod
  exact ⟨hx_unit, hy_unit, hγ⟩

/-- Free reduction of `ohareAltRel` equals the original O'Hare relator `ohareRel` (`L2263`). -/
theorem redWord_ohareAltRel : redWord ohareAltRel = ohareRel := by
  apply FreeMonoid.ext; rw [redWord_def, toList_freeGroupToWord]; decide

/-- Presentation equivalence `Inv⟨a, b, c, d | r = 1⟩ ≃* Inv⟨a, b, c, d | u = 1⟩` between the
original and alternative O'Hare presentations (`L2274–2279`). -/
def ohareEquivAlt : SpecialInverseMonoid ohareRelSet ≃* SpecialInverseMonoid ohareAltRelSet := by
  refine specialInverseMonoidEquivOfMkEqOne (Q₁ := ohareRelSet) (Q₂ := ohareAltRelSet) ?_ ?_
  · intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    have h1 : SpecialInverseMonoid.mkWord ohareAltRelSet ohareAltRel = 1 :=
      SpecialInverseMonoid.mkWord_eq_one_of_mem _ (Set.mem_singleton ohareAltRel)
    have hu : IsUnit (SpecialInverseMonoid.mkWord ohareAltRelSet ohareAltRel) := h1 ▸ isUnit_one
    rw [← redWord_ohareAltRel, mk_redWord_eq_of_isUnit hu]
    exact h1
  · intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    obtain ⟨hx, hy, hz⟩ := isUnit_ohareAltPieces
    have hu_unit : IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareAltRel) := by
      simp only [ohareAltRel, map_mul]
      exact (((((((((((hx.mul hy).mul hz).mul hy).mul hz).mul hz).mul hx).mul hx).mul hy).mul
        hz).mul hy).mul hz)
    rw [← mk_redWord_eq_of_isUnit hu_unit, redWord_ohareAltRel]
    exact SpecialInverseMonoid.mkWord_eq_one_of_mem _ (Set.mem_singleton ohareRel)

private lemma ohareEquivAlt_mk (w : FreeMonoid (Fin 4 × Bool)) :
    ohareEquivAlt (SpecialInverseMonoid.mkWord ohareRelSet w) =
      SpecialInverseMonoid.mkWord ohareAltRelSet w := by
  exact specialInverseMonoidEquivOfMkEqOne_mk _ _ w

/-- Generator `a` (`0 : Fin 4`) is not invertible in `SpecialInverseMonoid ohareAltRelSet`
(`L2300–2301`). -/
theorem ohareAlt_not_isUnit_a : ¬ IsUnit (SpecialInverseMonoid.of ohareAltRelSet 0) := by
  intro hu
  have hu' : IsUnit (SpecialInverseMonoid.of ohareRelSet 0) := by
    have hmap : ohareEquivAlt.symm (SpecialInverseMonoid.of ohareAltRelSet 0) =
        SpecialInverseMonoid.of ohareRelSet 0 := by
      rw [← SpecialInverseMonoid.mkWord_of_true, ← ohareEquivAlt_mk,
        ohareEquivAlt.symm_apply_apply]
      rfl
    exact hmap ▸ hu.map ohareEquivAlt.symm
  exact surjective_ohareToBicyclic.2 hu'

/-- Unique minimal invertible piece decomposition of `ohareAltRel` in
`SpecialInverseMonoid ohareAltRelSet` (`L2298–2301`). -/
theorem ohareAlt_minPieces :
    relatorMinPieceList ohareAltRelSet ohareAltRel (Set.mem_singleton ohareAltRel) =
      [ohareAltX, ohareAltY, ohareAltZ, ohareAltY, ohareAltZ, ohareAltZ,
        ohareAltX, ohareAltX, ohareAltY, ohareAltZ, ohareAltY, ohareAltZ] := by
  let φ : SpecialInverseMonoid ohareAltRelSet →* Semigroup.BicyclicMonoid :=
    ohareToBicyclic.comp ohareEquivAlt.symm.toMonoidHom
  let π := SpecialInverseMonoid.mkWord ohareAltRelSet
  have hφ_of : ∀ i : Fin 4,
      φ (SpecialInverseMonoid.of ohareAltRelSet i) =
        ohareToBicyclic (SpecialInverseMonoid.of ohareRelSet i) := by
    intro i
    change ohareToBicyclic (ohareEquivAlt.symm (SpecialInverseMonoid.mkWord ohareAltRelSet
      (FreeMonoid.of (i, true)))) = _
    rw [← ohareEquivAlt_mk, ohareEquivAlt.symm_apply_apply]
    rfl
  have hφ_a : φ (π ohareA) = Semigroup.BicyclicMonoid.p := by
    change φ (SpecialInverseMonoid.of ohareAltRelSet 0) = Semigroup.BicyclicMonoid.p
    rw [hφ_of, ohareToBicyclic_of]
  have hφ_b : φ (π ohareB) = 1 := by
    change φ (SpecialInverseMonoid.of ohareAltRelSet 1) = 1
    rw [hφ_of, ohareToBicyclic_of]
  have hφ_c : φ (π ohareC) = 1 := by
    change φ (SpecialInverseMonoid.of ohareAltRelSet 2) = 1
    rw [hφ_of, ohareToBicyclic_of]
  obtain ⟨hx0, hy0, hz0⟩ := isUnit_ohareAltPieces
  have hx : IsUnit (π ohareAltX) := ohareEquivAlt_mk ohareAltX ▸ hx0.map ohareEquivAlt.toMonoidHom
  have hy : IsUnit (π ohareAltY) := ohareEquivAlt_mk ohareAltY ▸ hy0.map ohareEquivAlt.toMonoidHom
  have hz : IsUnit (π ohareAltZ) := ohareEquivAlt_mk ohareAltZ ▸ hz0.map ohareEquivAlt.toMonoidHom
  have hminX : FreeMonoid.IsMinimalInvertible π ohareAltX := by
    refine isMinimalInvertible_of_prefix_bicyclic_hom π φ hx (by decide) fun k hk0 hklt ↦ ?_
    have hlen : ohareAltX.toList.length = 3 := rfl
    rw [hlen] at hklt
    interval_cases k
    · rw [show FreeMonoid.ofList (ohareAltX.toList.take 1) = ohareA from FreeMonoid.ext (by decide)]
      exact hφ_a
    · rw [show FreeMonoid.ofList (ohareAltX.toList.take 2) = ohareA * ohareB from
          FreeMonoid.ext (by decide), map_mul, map_mul, hφ_a, hφ_b, mul_one]
  have hminY : FreeMonoid.IsMinimalInvertible π ohareAltY := by
    refine isMinimalInvertible_of_prefix_bicyclic_hom π φ hy (by decide) fun k hk0 hklt ↦ ?_
    have hlen : ohareAltY.toList.length = 3 := rfl
    rw [hlen] at hklt
    interval_cases k
    · rw [show FreeMonoid.ofList (ohareAltY.toList.take 1) = ohareA from FreeMonoid.ext (by decide)]
      exact hφ_a
    · rw [show FreeMonoid.ofList (ohareAltY.toList.take 2) = ohareA * ohareC from
          FreeMonoid.ext (by decide), map_mul, map_mul, hφ_a, hφ_c, mul_one]
  have hminZ : FreeMonoid.IsMinimalInvertible π ohareAltZ := by
    refine isMinimalInvertible_of_prefix_bicyclic_hom π φ hz (by decide) fun k hk0 hklt ↦ ?_
    have hlen : ohareAltZ.toList.length = 2 := rfl
    rw [hlen] at hklt
    interval_cases k
    rw [show FreeMonoid.ofList (ohareAltZ.toList.take 1) = ohareA from FreeMonoid.ext (by decide)]
    exact hφ_a
  symm
  refine relatorMinPieceList_unique (Set.mem_singleton ohareAltRel) ?_
    (by simp [ohareAltRel, mul_assoc])
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact hminX | exact hminY | exact hminZ

/-- Basis `{aba⁻¹, aca⁻¹, ad}` (`0 ↦ aba⁻¹`, `1 ↦ aca⁻¹`, `2 ↦ ad`) for the minimal-piece
subgroup of the O'Hare monoid (`L2307`, `L2316`). -/
@[expose] def ohareBasis : Fin 3 → FreeGroup (Fin 4)
  | 0 => FreeMonoid.toFreeGroup ohareAltX
  | 1 => FreeMonoid.toFreeGroup ohareAltY
  | 2 => FreeMonoid.toFreeGroup ohareAltZ

/-- The family `ohareBasis = {aba⁻¹, aca⁻¹, ad}` satisfies condition `(F3)`
(`HasTriangularSingleMarkers`) with private single-occurrence markers `b, c, d` (`L2306–2307`). -/
theorem ohareBasis_hasTriangularSingleMarkers : HasTriangularSingleMarkers ohareBasis := by
  rw [hasTriangularSingleMarkers_iff]
  refine ⟨![1, 2, 3], fun i ↦ by fin_cases i <;> decide, ?_⟩
  have hcheck : ∀ i j : Fin 3, j < i → ![1, 2, 3] i ∉ (ohareBasis j).toWord.map Prod.fst := by
    decide
  exact hcheck

/-- `ohareBasis` satisfies `HasPosetMarkers` (via `b, c, d` surviving cyclic reduction,
`L2316–2318`). -/
theorem ohareBasis_hasPosetMarkers : HasPosetMarkers ohareBasis := by
  let a_mark : Fin 3 → Fin 4 := ![1, 2, 3]
  refine hasPosetMarkers_of_private_markers (p := ohareBasis) (a := a_mark) ?_ ?_
  · have h0 : a_mark 0 ∈ letterSet (cyclicallyReduce (ohareBasis 0)) := by
      have hconj : IsConj (cyclicallyReduce (ohareBasis 0)) (FreeGroup.of 1) :=
        (isConj_cyclicallyReduce _).symm.trans (isConj_iff.mpr ⟨(FreeGroup.of 0)⁻¹, by
          apply FreeGroup.toWord_injective; decide⟩)
      have hcr : FreeGroup.IsCyclicallyReduced (FreeGroup.of (1 : Fin 4)).toWord := by
        rw [FreeGroup.toWord_of]; exact FreeGroup.IsCyclicallyReduced.singleton
      rw [letterSet_eq_of_isCyclicallyReduced_of_isConj
        (isCyclicallyReduced_cyclicallyReduce _) hcr hconj]
      simp [a_mark]
    have h1 : a_mark 1 ∈ letterSet (cyclicallyReduce (ohareBasis 1)) := by
      have hconj : IsConj (cyclicallyReduce (ohareBasis 1)) (FreeGroup.of 2) :=
        (isConj_cyclicallyReduce _).symm.trans (isConj_iff.mpr ⟨(FreeGroup.of 0)⁻¹, by
          apply FreeGroup.toWord_injective; decide⟩)
      have hcr : FreeGroup.IsCyclicallyReduced (FreeGroup.of (2 : Fin 4)).toWord := by
        rw [FreeGroup.toWord_of]; exact FreeGroup.IsCyclicallyReduced.singleton
      rw [letterSet_eq_of_isCyclicallyReduced_of_isConj
        (isCyclicallyReduced_cyclicallyReduce _) hcr hconj]
      simp [a_mark]
    have h2 : a_mark 2 ∈ letterSet (cyclicallyReduce (ohareBasis 2)) := by
      have hcr : FreeGroup.IsCyclicallyReduced (ohareBasis 2).toWord := by
        refine ⟨FreeGroup.isReduced_toWord, fun u hu v hv hfst ↦ ?_⟩
        have hw : (ohareBasis 2).toWord = [(0, true), (3, true)] := by decide
        rw [hw] at hu hv
        simp only [List.getLast?_cons, Option.mem_some_iff] at hu
        simp only [List.head?_cons, Option.mem_some_iff] at hv
        subst hu; subst hv; exact absurd hfst (by decide)
      rw [cyclicallyReduce_eq_self hcr, mem_letterSet_iff]
      decide
    intro i; fin_cases i <;> assumption
  · intro i j hne
    fin_cases i <;> fin_cases j <;> simp only [mem_letterSet_iff]
    all_goals first | exact (hne rfl).elim | decide

/-- `{aba⁻¹, aca⁻¹, ad}` freely generates a rank-3 free subgroup of `FreeGroup (Fin 4)`. -/
theorem ohareBasis_lift_injective : Function.Injective (FreeGroup.lift ohareBasis) :=
  lift_injective_of_private_markers (p := ohareBasis) (a := ![1, 2, 3])
    (fun i ↦ by fin_cases i <;> rw [mem_letterSet_iff] <;> decide)
    (fun i j hne ↦ by
      fin_cases i <;> fin_cases j <;> simp only [mem_letterSet_iff]
      all_goals first | exact (hne rfl).elim | decide)

/-- Free basis isomorphism `FreeGroup (Fin 3) ≃* H_alt` for the alternative O'Hare presentation. -/
noncomputable def ohareBasis_freeBasisAlt :
    FreeGroup (Fin 3) ≃*
      (minimalPieceFactorisation (fun _ : Unit ↦ ohareAltRel)).freeSubgroup := by
  let F := minimalPieceFactorisation (fun _ : Unit ↦ ohareAltRel)
  have hmin :
      relatorMinPieceList ({ohareAltRel} : Set (FreeMonoid (Fin 4 × Bool)))
          ohareAltRel (Set.mem_singleton ohareAltRel) =
        [ohareAltX, ohareAltY, ohareAltZ, ohareAltY, ohareAltZ, ohareAltZ,
          ohareAltX, ohareAltX, ohareAltY, ohareAltZ, ohareAltY, ohareAltZ] :=
    ohareAlt_minPieces
  refine freeSubgroupBasisOfInj F ohareBasis ohareBasis_lift_injective ?_ ?_
  · have hmem : ∀ q ∈ [ohareAltX, ohareAltY, ohareAltZ, ohareAltY, ohareAltZ, ohareAltZ,
        ohareAltX, ohareAltX, ohareAltY, ohareAltZ, ohareAltY, ohareAltZ],
        FreeMonoid.toFreeGroup q ∈ F.freeSubgroup := fun q hq ↦ by
      refine F.toFreeGroup_mem_freeSubgroup ?_
      rw [mem_pieceSet_minimalPieceFactorisation_unit, hmin]
      exact hq
    have hx := hmem ohareAltX (by simp)
    have hy := hmem ohareAltY (by simp)
    have hz := hmem ohareAltZ (by simp)
    intro y
    fin_cases y <;> assumption
  · intro q hq
    rw [mem_pieceSet_minimalPieceFactorisation_unit, hmin] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact ⟨FreeGroup.of 0, rfl⟩
      | exact ⟨FreeGroup.of 1, rfl⟩
      | exact ⟨FreeGroup.of 2, rfl⟩

/-- Free basis isomorphism `FreeGroup (Fin 3) ≃* H` for the original O'Hare presentation
(`L2316–2317`). -/
noncomputable def ohareBasis_freeBasis :
    FreeGroup (Fin 3) ≃*
      (minimalPieceFactorisation (fun _ : Unit ↦ ohareRel)).freeSubgroup := by
  let F := minimalPieceFactorisation (fun _ : Unit ↦ ohareRel)
  have hmin :
      relatorMinPieceList ({ohareRel} : Set (FreeMonoid (Fin 4 × Bool)))
          ohareRel (Set.mem_singleton ohareRel) =
        [ohareAlpha, ohareBeta, ohareGamma, ohareDelta, ohareBeta] :=
    ohare_minPieces
  refine freeSubgroupBasisOfInj F ohareBasis ohareBasis_lift_injective ?_ ?_
  · have hmem : ∀ q ∈ [ohareAlpha, ohareBeta, ohareGamma, ohareDelta, ohareBeta],
        FreeMonoid.toFreeGroup q ∈ F.freeSubgroup := fun q hq ↦ by
      refine F.toFreeGroup_mem_freeSubgroup ?_
      rw [mem_pieceSet_minimalPieceFactorisation_unit, hmin]
      exact hq
    have h0 : ohareBasis 0 ∈ F.freeSubgroup := by
      have hid : FreeMonoid.toFreeGroup ohareDelta * (FreeMonoid.toFreeGroup ohareAlpha)⁻¹ =
          ohareBasis 0 := by apply FreeGroup.toWord_injective; decide
      exact hid ▸ F.freeSubgroup.mul_mem (hmem ohareDelta (by simp))
        (F.freeSubgroup.inv_mem (hmem ohareAlpha (by simp)))
    have h1 : ohareBasis 1 ∈ F.freeSubgroup := by
      have hid : FreeMonoid.toFreeGroup ohareBeta * (FreeMonoid.toFreeGroup ohareGamma)⁻¹ =
          ohareBasis 1 := by apply FreeGroup.toWord_injective; decide
      exact hid ▸ F.freeSubgroup.mul_mem (hmem ohareBeta (by simp))
        (F.freeSubgroup.inv_mem (hmem ohareGamma (by simp)))
    have h2 : ohareBasis 2 ∈ F.freeSubgroup := hmem ohareGamma (by simp)
    intro y
    fin_cases y <;> assumption
  · intro q hq
    rw [mem_pieceSet_minimalPieceFactorisation_unit, hmin] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hα : FreeGroup.lift ohareBasis (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2) =
        FreeMonoid.toFreeGroup ohareAlpha := by apply FreeGroup.toWord_injective; decide
    have hβ : FreeGroup.lift ohareBasis (FreeGroup.of 1 * FreeGroup.of 2) =
        FreeMonoid.toFreeGroup ohareBeta := by apply FreeGroup.toWord_injective; decide
    have hγ : FreeGroup.lift ohareBasis (FreeGroup.of 2) =
        FreeMonoid.toFreeGroup ohareGamma := rfl
    have hδ : FreeGroup.lift ohareBasis (FreeGroup.of 0 ^ 2 * FreeGroup.of 1 * FreeGroup.of 2) =
        FreeMonoid.toFreeGroup ohareDelta := by apply FreeGroup.toWord_injective; decide
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, hα⟩ | exact ⟨_, hβ⟩ | exact ⟨_, hγ⟩ | exact ⟨_, hδ⟩

/-- The one-relator word `x y z y z² x² y z y z` (`0 ↦ x, 1 ↦ y, 2 ↦ z`) presenting `U(OHare)`
(`L2311`). -/
@[expose] def ohareUnitsWord : FreeMonoid (Fin 3 × Bool) :=
  let x : FreeMonoid (Fin 3 × Bool) := FreeMonoid.of (0, true)
  let y : FreeMonoid (Fin 3 × Bool) := FreeMonoid.of (1, true)
  let z : FreeMonoid (Fin 3 × Bool) := FreeMonoid.of (2, true)
  x * y * z * y * z * z * x * x * y * z * y * z

/-- **O'Hare Unit Group Presentation via `(F3)` / Corollary 3.15** (`L2303–2312`):
`Gp⟨x, y, z | x y z y z² x² y z y z = 1⟩ ≃* (SpecialInverseMonoid ohareRelSet)ˣ`. -/
noncomputable def ohareUnitsEquivPresentedGroup :
    PresentedGroup ({FreeMonoid.toFreeGroup ohareUnitsWord} : Set (FreeGroup (Fin 3))) ≃*
      (SpecialInverseMonoid ohareRelSet)ˣ := by
  let q : Fin 3 → FreeMonoid (Fin 4 × Bool)
    | 0 => ohareAltX
    | 1 => ohareAltY
    | 2 => ohareAltZ
  let q' : Fin 3 → FreeMonoid (Fin 3 × Bool) := fun i ↦ FreeMonoid.of (i, true)
  let rOuter : FreeMonoid (Fin 3 × Bool) := ohareUnitsWord
  have hval : (fun y : Fin 3 ↦ (ohareBasis_freeBasisAlt (FreeGroup.of y)).1) = ohareBasis :=
    funext fun y ↦ by
      dsimp only [ohareBasis_freeBasisAlt]
      exact freeSubgroupBasisOfInj_of _ _ _ _ _ y
  have hq' : ∀ j : Fin 3,
      FreeGroup.lift (fun y : Fin 3 ↦ (ohareBasis_freeBasisAlt (FreeGroup.of y)).1)
        (FreeMonoid.toFreeGroup (q' j)) = FreeMonoid.toFreeGroup (q j) := by
    intro j
    rw [hval]
    fin_cases j <;> rfl
  have hr : signedSubst q rOuter = ohareAltRel := by
    simp [rOuter, ohareUnitsWord, q, ohareAltRel, map_mul, mul_assoc]
  have hr' : signedSubst q' rOuter = ohareUnitsWord := by
    simp [rOuter, ohareUnitsWord, q', map_mul, mul_assoc]
  have hp : HasTriangularSingleMarkers
      fun y : Fin 3 ↦ (ohareBasis_freeBasisAlt (FreeGroup.of y)).1 :=
    hval.symm ▸ ohareBasis_hasTriangularSingleMarkers
  have hiso := units_singleton_mulEquiv_presentedGroup_of_F1_or_F2_or_F3 ohareAltRel
    ohareBasis_freeBasisAlt (Or.inr (Or.inr hp)) q q' hq' rOuter hr
  rw [hr'] at hiso
  exact hiso.trans (Units.mapEquiv ohareEquivAlt.symm)

/-- **O'Hare Unit Group Presentation via Theorem 3.11 / Corollary 3.13** (`L2316–2319`):
reproves `Gp⟨x, y, z | x y z y z² x² y z y z = 1⟩ ≃* (SpecialInverseMonoid ohareRelSet)ˣ` directly
from the original O'Hare pieces using `HasPosetMarkers ohareBasis`. -/
noncomputable def ohareUnitsEquivPresentedGroup_via_poset :
    PresentedGroup ({FreeMonoid.toFreeGroup ohareUnitsWord} : Set (FreeGroup (Fin 3))) ≃*
      (SpecialInverseMonoid ohareRelSet)ˣ := by
  let q : Fin 4 → FreeMonoid (Fin 4 × Bool)
    | 0 => ohareAlpha
    | 1 => ohareBeta
    | 2 => ohareGamma
    | 3 => ohareDelta
  let x : FreeMonoid (Fin 3 × Bool) := FreeMonoid.of (0, true)
  let y : FreeMonoid (Fin 3 × Bool) := FreeMonoid.of (1, true)
  let z : FreeMonoid (Fin 3 × Bool) := FreeMonoid.of (2, true)
  let q' : Fin 4 → FreeMonoid (Fin 3 × Bool)
    | 0 => x * y * z
    | 1 => y * z
    | 2 => z
    | 3 => x * x * y * z
  let rOuter : FreeMonoid (Fin 4 × Bool) :=
    FreeMonoid.of (0, true) * FreeMonoid.of (1, true) * FreeMonoid.of (2, true) *
      FreeMonoid.of (3, true) * FreeMonoid.of (1, true)
  have hval : (fun i : Fin 3 ↦ (ohareBasis_freeBasis (FreeGroup.of i)).1) = ohareBasis :=
    funext fun i ↦ by
      dsimp only [ohareBasis_freeBasis]
      exact freeSubgroupBasisOfInj_of _ _ _ _ _ i
  have hq' : ∀ j : Fin 4,
      FreeGroup.lift (fun i : Fin 3 ↦ (ohareBasis_freeBasis (FreeGroup.of i)).1)
        (FreeMonoid.toFreeGroup (q' j)) = FreeMonoid.toFreeGroup (q j) := by
    intro j
    rw [hval]
    fin_cases j
    · apply FreeGroup.toWord_injective; decide
    · apply FreeGroup.toWord_injective; decide
    · rfl
    · apply FreeGroup.toWord_injective; decide
  have hr : signedSubst q rOuter = ohareRel := by
    simp only [rOuter, q, map_mul, signedSubst_of_true]
    exact FreeMonoid.ext (by decide)
  have hr' : signedSubst q' rOuter = ohareUnitsWord := by
    simp [rOuter, q', ohareUnitsWord, x, y, z, map_mul, mul_assoc]
  have hp : HasPosetMarkers fun i : Fin 3 ↦ (ohareBasis_freeBasis (FreeGroup.of i)).1 :=
    hval.symm ▸ ohareBasis_hasPosetMarkers
  have hiso := units_mulEquiv_presentedGroup_of_poset_markers ohareRel
    ohareBasis_freeBasis hp q q' hq' rOuter hr
  rw [hr'] at hiso
  exact hiso

/-- Intermediate O'Hare Tietze relator `x t² z x² t²` (`0 ↦ x`, `1 ↦ z`, `2 ↦ t`) after setting
`t = yz` and eliminating `y = t z⁻¹` (`L2327–2329`). -/
@[expose] def ohareUnitsMidWord : FreeGroup (Fin 3) :=
  FreeGroup.of 0 * FreeGroup.of 2 * FreeGroup.of 2 * FreeGroup.of 1 *
    FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 2 * FreeGroup.of 2

/-- First O'Hare Tietze reduction (`L2327–2329`):
`Gp⟨x, y, z | x y z y z² x² y z y z = 1⟩ ≃* Gp⟨x, z, t | x t² z x² t² = 1⟩`. -/
def ohareUnits_tietze_step1 :
    PresentedGroup ({FreeMonoid.toFreeGroup ohareUnitsWord} : Set (FreeGroup (Fin 3))) ≃*
      PresentedGroup ({ohareUnitsMidWord} : Set (FreeGroup (Fin 3))) := by
  let f : Fin 3 → PresentedGroup ({ohareUnitsMidWord} : Set (FreeGroup (Fin 3)))
    | 0 => PresentedGroup.of 0
    | 1 => PresentedGroup.of 2 * (PresentedGroup.of 1)⁻¹
    | 2 => PresentedGroup.of 1
  have hf_rel : ∀ w ∈ ({FreeMonoid.toFreeGroup ohareUnitsWord} : Set (FreeGroup (Fin 3))),
      FreeGroup.lift f w = 1 := by
    rintro _ rfl
    have h1 :=
      PresentedGroup.one_of_mem (rels := ({ohareUnitsMidWord} : Set (FreeGroup (Fin 3)))) rfl
    have hmid :
        (PresentedGroup.of 0 : PresentedGroup ({ohareUnitsMidWord} : Set (FreeGroup (Fin 3)))) *
          PresentedGroup.of 2 * PresentedGroup.of 2 * PresentedGroup.of 1 *
          PresentedGroup.of 0 * PresentedGroup.of 0 * PresentedGroup.of 2 *
          PresentedGroup.of 2 = 1 := by
      simp only [ohareUnitsMidWord] at h1
      exact h1
    have hword : FreeMonoid.toFreeGroup ohareUnitsWord =
        FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 1 * FreeGroup.of 2 *
          FreeGroup.of 2 * FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 *
          FreeGroup.of 1 * FreeGroup.of 2 := by
      apply FreeGroup.toWord_injective; decide
    rw [hword]
    simp only [map_mul, FreeGroup.lift_apply_of, f]
    calc PresentedGroup.of (0 : Fin 3) * (PresentedGroup.of 2 * (PresentedGroup.of 1)⁻¹) *
            PresentedGroup.of 1 * (PresentedGroup.of 2 * (PresentedGroup.of 1)⁻¹) *
            PresentedGroup.of 1 * PresentedGroup.of 1 * PresentedGroup.of 0 *
            PresentedGroup.of 0 * (PresentedGroup.of 2 * (PresentedGroup.of 1)⁻¹) *
            PresentedGroup.of 1 * (PresentedGroup.of 2 * (PresentedGroup.of 1)⁻¹) *
            PresentedGroup.of 1
        = PresentedGroup.of 0 * PresentedGroup.of 2 * PresentedGroup.of 2 * PresentedGroup.of 1 *
            PresentedGroup.of 0 * PresentedGroup.of 0 * PresentedGroup.of 2 *
            PresentedGroup.of 2 := by group
      _ = 1 := hmid
  let g : Fin 3 → PresentedGroup ({FreeMonoid.toFreeGroup ohareUnitsWord} : Set (FreeGroup (Fin 3)))
    | 0 => PresentedGroup.of 0
    | 1 => PresentedGroup.of 2
    | 2 => PresentedGroup.of 1 * PresentedGroup.of 2
  have hg_rel : ∀ w ∈ ({ohareUnitsMidWord} : Set (FreeGroup (Fin 3))),
      FreeGroup.lift g w = 1 := by
    rintro _ rfl
    have hword : FreeMonoid.toFreeGroup ohareUnitsWord =
        FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 1 * FreeGroup.of 2 *
          FreeGroup.of 2 * FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 *
          FreeGroup.of 1 * FreeGroup.of 2 := by
      apply FreeGroup.toWord_injective; decide
    have h1 := PresentedGroup.one_of_mem
      (rels := ({FreeMonoid.toFreeGroup ohareUnitsWord} : Set (FreeGroup (Fin 3)))) rfl
    rw [hword] at h1
    rw [ohareUnitsMidWord]
    simp only [map_mul, FreeGroup.lift_apply_of, g]
    let x' : PresentedGroup ({FreeMonoid.toFreeGroup ohareUnitsWord} : Set (FreeGroup (Fin 3))) :=
      PresentedGroup.of 0
    let y' : PresentedGroup ({FreeMonoid.toFreeGroup ohareUnitsWord} : Set (FreeGroup (Fin 3))) :=
      PresentedGroup.of 1
    let z' : PresentedGroup ({FreeMonoid.toFreeGroup ohareUnitsWord} : Set (FreeGroup (Fin 3))) :=
      PresentedGroup.of 2
    have h1' : x' * y' * z' * y' * z' * z' * x' * x' * y' * z' * y' * z' = 1 := h1
    calc x' * (y' * z') * (y' * z') * z' * x' * x' * (y' * z') * (y' * z')
        = x' * y' * z' * y' * z' * z' * x' * x' * y' * z' * y' * z' := by group
      _ = 1 := h1'
  refine MonoidHom.toMulEquiv (PresentedGroup.toGroup hf_rel) (PresentedGroup.toGroup hg_rel)
    (PresentedGroup.ext fun i ↦ ?_) (PresentedGroup.ext fun i ↦ ?_)
  · change PresentedGroup.toGroup hg_rel (PresentedGroup.toGroup hf_rel (PresentedGroup.of i)) =
      PresentedGroup.of i
    fin_cases i <;> simp [f, g]
  · change PresentedGroup.toGroup hf_rel (PresentedGroup.toGroup hg_rel (PresentedGroup.of i)) =
      PresentedGroup.of i
    fin_cases i <;> simp [f, g]

/-- Second O'Hare Tietze reduction (`L2329–2331`): eliminating the redundant generator `z` from
`Gp⟨x, z, t | x t² z x² t² = 1⟩` yields `FreeGroup Bool` (`false ↦ x`, `true ↦ t`). -/
def ohareUnits_tietze_step2 :
    PresentedGroup ({ohareUnitsMidWord} : Set (FreeGroup (Fin 3))) ≃* FreeGroup Bool := by
  let x : FreeGroup Bool := FreeGroup.of false
  let t : FreeGroup Bool := FreeGroup.of true
  let f : Fin 3 → FreeGroup Bool
    | 0 => x
    | 1 => (x * t * t)⁻¹ * (x * x * t * t)⁻¹
    | 2 => t
  have hf_rel : ∀ w ∈ ({ohareUnitsMidWord} : Set (FreeGroup (Fin 3))),
      FreeGroup.lift f w = 1 := by
    rintro _ rfl
    simp [ohareUnitsMidWord, f, x, t, mul_assoc]
  let g : Bool → PresentedGroup ({ohareUnitsMidWord} : Set (FreeGroup (Fin 3)))
    | false => PresentedGroup.of 0
    | true => PresentedGroup.of 2
  refine MonoidHom.toMulEquiv (PresentedGroup.toGroup hf_rel) (FreeGroup.lift g) ?_ ?_
  · apply PresentedGroup.ext
    intro i
    have hrel :
        (PresentedGroup.of 0 : PresentedGroup ({ohareUnitsMidWord} : Set (FreeGroup (Fin 3)))) *
          PresentedGroup.of 2 * PresentedGroup.of 2 * PresentedGroup.of 1 *
          PresentedGroup.of 0 * PresentedGroup.of 0 * PresentedGroup.of 2 *
          PresentedGroup.of 2 = 1 := by
      have h1 := PresentedGroup.one_of_mem
        (rels := ({ohareUnitsMidWord} : Set (FreeGroup (Fin 3)))) rfl
      simp only [ohareUnitsMidWord] at h1
      exact h1
    fin_cases i
    · simp [f, x, g]
    · have hz :
          (PresentedGroup.of 1 : PresentedGroup ({ohareUnitsMidWord} : Set (FreeGroup (Fin 3)))) =
          (PresentedGroup.of 0 * PresentedGroup.of 2 * PresentedGroup.of 2)⁻¹ *
            (PresentedGroup.of 0 * PresentedGroup.of 0 * PresentedGroup.of 2 *
              PresentedGroup.of 2)⁻¹ := by
        calc PresentedGroup.of (1 : Fin 3)
            = (PresentedGroup.of 0 * PresentedGroup.of 2 * PresentedGroup.of 2)⁻¹ *
                (PresentedGroup.of 0 * PresentedGroup.of 2 * PresentedGroup.of 2 *
                  PresentedGroup.of 1 * PresentedGroup.of 0 * PresentedGroup.of 0 *
                  PresentedGroup.of 2 * PresentedGroup.of 2) *
                (PresentedGroup.of 0 * PresentedGroup.of 0 * PresentedGroup.of 2 *
                  PresentedGroup.of 2)⁻¹ := by group
          _ = (PresentedGroup.of 0 * PresentedGroup.of 2 * PresentedGroup.of 2)⁻¹ *
                (PresentedGroup.of 0 * PresentedGroup.of 0 * PresentedGroup.of 2 *
                  PresentedGroup.of 2)⁻¹ := by rw [hrel, mul_one]
      simpa [f, x, t, g] using hz.symm
    · simp [f, t, g]
  · apply FreeGroup.ext_hom
    intro b
    cases b <;> simp [g, f, x, t]

/-- **Subsection 5.1 Main Result** (`L2210`, `L2332`): the group of units of the O'Hare inverse
monoid is isomorphic to the free group of rank `2`. -/
theorem ohareUnits_mulEquiv_freeGroup :
    Nonempty ((SpecialInverseMonoid ohareRelSet)ˣ ≃* FreeGroup Bool) :=
  ⟨ohareUnitsEquivPresentedGroup.symm.trans (ohareUnits_tietze_step1.trans ohareUnits_tietze_step2)⟩

/-- The group of units of the O'Hare inverse monoid is a one-relator group (`L2215`). -/
theorem ohare_isOneRelatorGroup_units :
    Group.IsOneRelatorGroup (SpecialInverseMonoid ohareRelSet)ˣ := by
  obtain ⟨e⟩ := ohareUnits_mulEquiv_freeGroup
  exact @Group.IsOneRelatorGroup.of_mulEquiv _ _ _ _ (Group.isOneRelatorGroup_freeGroup Bool) e.symm

/-- The group of units of the O'Hare monoid is *not* isomorphic to the naive piece presentation
`H = Gp⟨α, β, γ, δ | α β γ δ β = 1⟩ ≃* FreeGroup (Fin 3)` (`L2216–2223`): `FreeGroup Bool` admits
`4` homomorphisms to `Multiplicative (ZMod 2)`, whereas `FreeGroup (Fin 3)` admits `8`. -/
theorem ohare_units_not_mulEquiv_naive :
    IsEmpty ((SpecialInverseMonoid ohareRelSet)ˣ ≃*
      PresentedGroup ({ohareNaiveRel} : Set (FreeGroup (Fin 4)))) := by
  obtain ⟨eU⟩ := ohareUnits_mulEquiv_freeGroup
  refine ⟨fun e ↦ ?_⟩
  let eF : FreeGroup Bool ≃* FreeGroup (Fin 3) :=
    (eU.symm.trans e).trans ohareNaivePresentedGroupEquivFreeGroup
  let eqAll : (Bool → Multiplicative (ZMod 2)) ≃ (Fin 3 → Multiplicative (ZMod 2)) :=
    (freeGroupHomEquivFun Bool _).symm.trans
      ((homCongrOfMulEquiv eF).trans (freeGroupHomEquivFun (Fin 3) _))
  have hcard := Fintype.card_congr eqAll
  revert hcard
  decide

/-! ## 3. Subsection 5.2: The G. Higman / Pride Example (Proposition 5.1, `L2364–2470`) -/

/-- Defining relator `b⁻¹ a² b a⁻³` (`false ↦ a`, `true ↦ b`) of the Baumslag–Solitar group
`BS(2, 3)` (`L2372`). -/
@[expose] def bs23Rel : FreeGroup Bool :=
  (FreeGroup.of true)⁻¹ * FreeGroup.of false ^ 2 * FreeGroup.of true * (FreeGroup.of false ^ 3)⁻¹

/-- In `B = BS(2, 3) = Gp⟨a, b | b⁻¹ a² b = a³⟩`, the two elements `a⁴` and `b` generate the entire
group `B` (`L2383–2392`). -/
theorem bs23_closure_a4_b_eq_top :
    Subgroup.closure
        ({(PresentedGroup.of (rels := ({bs23Rel} : Set (FreeGroup Bool))) false) ^ 4,
          PresentedGroup.of (rels := ({bs23Rel} : Set (FreeGroup Bool))) true} :
          Set (PresentedGroup ({bs23Rel} : Set (FreeGroup Bool)))) =
      ⊤ := by
  let B := PresentedGroup ({bs23Rel} : Set (FreeGroup Bool))
  let a : B := PresentedGroup.of false
  let b : B := PresentedGroup.of true
  let H : Subgroup B := Subgroup.closure ({a ^ 4, b} : Set B)
  have ha4 : a ^ 4 ∈ H := Subgroup.subset_closure (by simp)
  have hb : b ∈ H := Subgroup.subset_closure (by simp)
  have hrel : b⁻¹ * a ^ 2 * b = a ^ 3 := by
    have h1 := PresentedGroup.one_of_mem (rels := ({bs23Rel} : Set (FreeGroup Bool))) rfl
    simp only [bs23Rel] at h1
    exact eq_of_mul_inv_eq_one h1
  have ha6 : b⁻¹ * a ^ 4 * b = a ^ 6 := by
    calc b⁻¹ * a ^ 4 * b = (b⁻¹ * a ^ 2 * b) * (b⁻¹ * a ^ 2 * b) := by group
      _ = a ^ 3 * a ^ 3 := by rw [hrel]
      _ = a ^ 6 := by group
  have ha2 : a ^ 2 ∈ H := by
    have heq : (b⁻¹ * a ^ 4 * b) * (a ^ 4)⁻¹ = a ^ 2 := by rw [ha6]; group
    rw [← heq]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hb) ha4) hb) (H.inv_mem ha4)
  have ha3 : a ^ 3 ∈ H := by
    rw [← hrel]
    exact H.mul_mem (H.mul_mem (H.inv_mem hb) ha2) hb
  have ha : a ∈ H := by
    have heq : a ^ 3 * (a ^ 2)⁻¹ = a := by group
    rw [← heq]
    exact H.mul_mem ha3 (H.inv_mem ha2)
  rw [eq_top_iff]
  rintro g -
  induction g using QuotientGroup.induction_on with
  | H w =>
    change PresentedGroup.mk _ w ∈ H
    induction w using FreeGroup.induction_on with
    | one => simp
    | of x => cases x <;> [exact ha; exact hb]
    | inv_of x _ => cases x <;> [exact H.inv_mem ha; exact H.inv_mem hb]
    | mul _ _ ihu ihv =>
      rw [map_mul]
      exact H.mul_mem ihu ihv

/-- The Higman / Pride Nielsen-reduced family `X = {a b⁻¹ a², b, a⁴}` in `FreeGroup Bool`
(`false ↦ a`, `true ↦ b`, `L2411–2417`). -/
@[expose] def higmanX : Fin 3 → FreeGroup Bool
  | 0 => FreeGroup.of false * (FreeGroup.of true)⁻¹ * FreeGroup.of false ^ 2
  | 1 => FreeGroup.of true
  | 2 => FreeGroup.of false ^ 4

/-- Signed generator list `X ∪ X⁻¹` for checking Lyndon–Schupp's Nielsen-reduced axioms. -/
@[expose] def higmanSignedList : List (FreeGroup Bool) :=
  (List.finRange 3).flatMap fun i ↦ [higmanX i, (higmanX i)⁻¹]

/-- Verification of Lyndon–Schupp's Nielsen-reduction axioms `(N0)–(N2)` for
`X = {a b⁻¹ a², b, a⁴}` (`L2411`, `L2434`). -/
theorem higmanX_isNielsenReduced :
    (∀ i : Fin 3, higmanX i ≠ 1) ∧
      (∀ u ∈ higmanSignedList, ∀ v ∈ higmanSignedList, u * v ≠ 1 →
        max u.toWord.length v.toWord.length ≤ (u * v).toWord.length) ∧
      (∀ u ∈ higmanSignedList, ∀ v ∈ higmanSignedList, ∀ w ∈ higmanSignedList,
        u * v ≠ 1 → v * w ≠ 1 →
        (u.toWord.length : ℤ) - v.toWord.length + w.toWord.length <
          ((u * v * w).toWord.length : ℤ)) := by
  decide

private def higmanPref : Fin 3 × Bool → List (Bool × Bool)
  | (0, true) => [(false, true), (true, false)]
  | (0, false) => [(false, false), (false, false), (true, true)]
  | (1, true) => [(true, true)]
  | (1, false) => [(true, false)]
  | (2, true) => [(false, true), (false, true)]
  | (2, false) => [(false, false), (false, false), (false, false)]

private def higmanGenWord (q : Fin 3 × Bool) : List (Bool × Bool) :=
  (cond q.2 (higmanX q.1) (higmanX q.1)⁻¹).toWord

private def higmanMid (q₁ q₂ : Fin 3 × Bool) : List (Bool × Bool) :=
  (FreeGroup.reduce (higmanGenWord q₁ ++ higmanPref q₂)).drop (higmanPref q₁).length

private def higmanRest (q : Fin 3 × Bool) : List (Bool × Bool) :=
  (higmanGenWord q).drop (higmanPref q).length

private lemma isReduced_iff_reduce_eq {α : Type*} [DecidableEq α] (L : List (α × Bool)) :
    FreeGroup.IsReduced L ↔ FreeGroup.reduce L = L := by
  refine ⟨FreeGroup.IsReduced.reduce_eq, fun h ↦ ?_⟩
  rw [← h, ← FreeGroup.toWord_mk]
  exact FreeGroup.isReduced_toWord

private lemma mk_reduce_eq {α : Type*} [DecidableEq α] (L : List (α × Bool)) :
    FreeGroup.mk (FreeGroup.reduce L) = FreeGroup.mk L := by
  rw [← FreeGroup.toWord_mk, FreeGroup.mk_toWord]

private lemma isReduced_append_of_last_head {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂)
    (hl : ∀ u ∈ L₁.getLast?, ∀ v ∈ L₂.head?, u.1 = v.1 → u.2 = v.2) :
    FreeGroup.IsReduced (L₁ ++ L₂) := by
  induction L₁ with
  | nil => simp [h₂]
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => simp [h₁]
      | cons b bs =>
        rw [List.singleton_append, FreeGroup.IsReduced, List.isChain_cons_cons]
        exact ⟨fun hfst ↦ hl a (by simp) b (by simp) hfst, by simpa [FreeGroup.IsReduced] using h₂⟩
    | cons a₂ t₂ =>
      rw [FreeGroup.IsReduced, List.isChain_cons_cons] at h₁
      have hlast : ∀ u ∈ (a₂ :: t₂).getLast?, ∀ v ∈ L₂.head?, u.1 = v.1 → u.2 = v.2 :=
        fun u hu v hv ↦ hl u (by simpa [List.getLast?_cons_cons] using hu) v hv
      have ih' := ih h₁.2 hlast
      rw [List.cons_append, List.cons_append, FreeGroup.IsReduced, List.isChain_cons_cons]
      exact ⟨h₁.1, ih'⟩

private lemma isReduced_drop_of_isReduced {α : Type*} (L₁ L₂ : List (α × Bool))
    (h : FreeGroup.IsReduced (L₁ ++ L₂)) : FreeGroup.IsReduced L₂ := by
  induction L₁ with
  | nil => simpa using h
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => simp [FreeGroup.IsReduced]
      | cons b bs =>
        rw [List.singleton_append, FreeGroup.IsReduced, List.isChain_cons_cons] at h
        exact h.2
    | cons a₂ t₂ =>
      rw [List.cons_append, List.cons_append, FreeGroup.IsReduced, List.isChain_cons_cons] at h
      exact ih h.2

private lemma last_of_append_isReduced {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.IsReduced (L₁ ++ L₂)) {u v : α × Bool}
    (hu : u ∈ L₁.getLast?) (hv : v ∈ L₂.head?) (hfst : u.1 = v.1) : u.2 = v.2 := by
  induction L₁ with
  | nil => simp at hu
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.mem_some_iff] at hu
      subst hu
      cases L₂ with
      | nil => simp at hv
      | cons b bs =>
        simp only [List.head?_cons, Option.mem_some_iff] at hv
        subst hv
        rw [List.singleton_append, FreeGroup.IsReduced, List.isChain_cons_cons] at h
        exact h.1 hfst
    | cons a₂ t₂ =>
      rw [List.cons_append, List.cons_append, FreeGroup.IsReduced, List.isChain_cons_cons] at h
      exact ih h.2 (by simpa [List.getLast?_cons_cons] using hu)

private lemma higman_step_reduce :
    ∀ q₁ q₂ : Fin 3 × Bool, q₂ ≠ (q₁.1, !q₁.2) →
      FreeGroup.reduce (higmanGenWord q₁ ++ higmanPref q₂) = higmanPref q₁ ++ higmanMid q₁ q₂ ∧
      FreeGroup.reduce (higmanPref q₁ ++ higmanMid q₁ q₂) = higmanPref q₁ ++ higmanMid q₁ q₂ ∧
      (higmanMid q₁ q₂).getLast? = (higmanPref q₂).getLast? ∧
      higmanMid q₁ q₂ ≠ [] := by
  decide

private lemma higman_base_pref :
    ∀ q : Fin 3 × Bool,
      higmanGenWord q = higmanPref q ++ higmanRest q ∧
      FreeGroup.reduce (higmanPref q ++ higmanRest q) = higmanPref q ++ higmanRest q := by
  decide

private lemma higman_reduced_word_prefix :
    ∀ (tl : List (Fin 3 × Bool)) (q : Fin 3 × Bool),
      FreeGroup.IsReduced (q :: tl) →
      ∃ rest : List (Bool × Bool),
        (FreeGroup.lift higmanX (FreeGroup.mk (q :: tl))).toWord = higmanPref q ++ rest ∧
          FreeGroup.IsReduced (higmanPref q ++ rest) := by
  intro tl
  induction tl with
  | nil =>
    intro q _
    obtain ⟨hgen, hred_reduce⟩ := higman_base_pref q
    have hred_gen := (isReduced_iff_reduce_eq _).mpr hred_reduce
    have hmk : FreeGroup.lift higmanX (FreeGroup.mk [q]) = FreeGroup.mk (higmanGenWord q) := by
      cases q.2 <;> simp [higmanGenWord, FreeGroup.mk_toWord]
    refine ⟨higmanRest q, ?_, hred_gen⟩
    rw [hmk, FreeGroup.toWord_mk, hgen, hred_reduce]
  | cons q₂ tl₂ ih =>
    intro q hred
    rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hred
    have hne : q₂ ≠ (q.1, !q.2) := fun heq ↦ by
      have hb := hred.1 (congrArg Prod.fst heq).symm
      rw [heq] at hb
      cases hq : q.2 <;> simp [hq] at hb
    obtain ⟨rest₂, hword₂, hred₂⟩ := ih q₂ hred.2
    obtain ⟨hstep, hred_pref_eq, hlast, hmid_ne⟩ := higman_step_reduce q q₂ hne
    have hred_pref := (isReduced_iff_reduce_eq _).mpr hred_pref_eq
    have hred_rest : FreeGroup.IsReduced rest₂ :=
      isReduced_drop_of_isReduced (higmanPref q₂) rest₂ hred₂
    have hlast_mid :
        ∀ u ∈ (higmanPref q ++ higmanMid q q₂).getLast?, ∀ v ∈ rest₂.head?,
          u.1 = v.1 → u.2 = v.2 := by
      intro u hu v hv hfst
      have hu_mid : u ∈ (higmanMid q q₂).getLast? := by
        simpa [List.getLast?_append_of_ne_nil _ hmid_ne] using hu
      rw [hlast] at hu_mid
      exact last_of_append_isReduced hred₂ hu_mid hv hfst
    have hred_full := isReduced_append_of_last_head hred_pref hred_rest hlast_mid
    have hcons_mk : FreeGroup.mk (q :: q₂ :: tl₂) =
        FreeGroup.mk [q] * FreeGroup.mk (q₂ :: tl₂) := by
      rw [FreeGroup.mul_mk, List.singleton_append]
    have hmk_q : FreeGroup.lift higmanX (FreeGroup.mk [q]) = FreeGroup.mk (higmanGenWord q) := by
      cases q.2 <;> simp [higmanGenWord, FreeGroup.mk_toWord]
    have hmk_tl : FreeGroup.lift higmanX (FreeGroup.mk (q₂ :: tl₂)) =
        FreeGroup.mk (higmanPref q₂ ++ rest₂) := by
      rw [← hword₂, FreeGroup.mk_toWord]
    have hmul_eq : FreeGroup.lift higmanX (FreeGroup.mk (q :: q₂ :: tl₂)) =
        FreeGroup.mk ((higmanPref q ++ higmanMid q q₂) ++ rest₂) := by
      rw [hcons_mk, map_mul, hmk_q, hmk_tl, FreeGroup.mul_mk, ← List.append_assoc,
        ← FreeGroup.mul_mk (L₁ := higmanGenWord q ++ higmanPref q₂) (L₂ := rest₂)]
      have hstep_mk : FreeGroup.mk (higmanGenWord q ++ higmanPref q₂) =
          FreeGroup.mk (higmanPref q ++ higmanMid q q₂) := by
        rw [← mk_reduce_eq (higmanGenWord q ++ higmanPref q₂), hstep]
      rw [hstep_mk, FreeGroup.mul_mk]
    refine ⟨higmanMid q q₂ ++ rest₂, ?_, ?_⟩
    · rw [hmul_eq, FreeGroup.toWord_mk, hred_full.reduce_eq, List.append_assoc]
    · rwa [← List.append_assoc]

/-- The Nielsen-reduced family `X = {a b⁻¹ a², b, a⁴}` is freely independent in `FreeGroup Bool`:
`FreeGroup.lift higmanX` is injective (`L2434–2435`). -/
theorem higmanX_lift_injective : Function.Injective (FreeGroup.lift higmanX) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw_ne
  cases hw_word : w.toWord with
  | nil => exact hw_ne (FreeGroup.toWord_injective (by simp [hw_word]))
  | cons q tl =>
    have hred : FreeGroup.IsReduced (q :: tl) := hw_word ▸ FreeGroup.isReduced_toWord
    obtain ⟨rest, hpref, _⟩ := higman_reduced_word_prefix tl q hred
    rw [← hw_word, FreeGroup.mk_toWord, hw, FreeGroup.toWord_one] at hpref
    have hlen := congrArg List.length hpref.symm
    rw [List.length_nil, List.length_append] at hlen
    rcases q with ⟨i, b⟩
    fin_cases i <;> cases b <;> simp [higmanPref] at hlen

/-- Free basis isomorphism `FreeGroup (Fin 3) ≃* Subgroup.closure (Set.range higmanX)`
(`L2434–2435`). -/
noncomputable def higmanX_basisEquiv :
    FreeGroup (Fin 3) ≃* Subgroup.closure (Set.range higmanX) :=
  MulEquiv.ofBijective
    ((FreeGroup.lift higmanX).codRestrict (Subgroup.closure (Set.range higmanX)) fun g ↦ by
      induction g using FreeGroup.induction_on with
      | one => simp
      | of i =>
        rw [FreeGroup.lift_apply_of]
        exact Subgroup.subset_closure ⟨i, rfl⟩
      | inv_of i _ =>
        rw [map_inv, FreeGroup.lift_apply_of]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, rfl⟩)
      | mul _ _ iha ihb =>
        rw [map_mul]
        exact Subgroup.mul_mem _ iha ihb)
    ⟨fun _ _ h ↦ higmanX_lift_injective (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
      have hle : Subgroup.closure (Set.range higmanX) ≤ (FreeGroup.lift higmanX).range := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨FreeGroup.of i, by simp⟩
      rcases hle hx with ⟨g, rfl⟩
      exact ⟨g, Subtype.ext rfl⟩⟩

/-- Relator `x y z⁻¹` defining `K = Gp⟨x, y, z | x y z⁻¹ = 1⟩` (`L2420`). -/
@[expose] def higmanRelK : FreeGroup (Fin 3) :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 2)⁻¹

/-- Relator `(a b⁻¹ a²) b a⁻⁴` defining `G = Gp⟨a, b | (a b⁻¹ a²) b a⁻⁴ = 1⟩` (`L2425`). -/
@[expose] def higmanRelG : FreeGroup Bool :=
  FreeGroup.of false * (FreeGroup.of true)⁻¹ * FreeGroup.of false ^ 2 * FreeGroup.of true *
    (FreeGroup.of false ^ 4)⁻¹

/-- `G = Gp⟨a, b | (a b⁻¹ a²) b a⁻⁴ = 1⟩` is canonically isomorphic to `BS(2, 3)` (`L2372`,
`L2425`). -/
def bs23EquivHigmanG :
    PresentedGroup ({bs23Rel} : Set (FreeGroup Bool)) ≃*
      PresentedGroup ({higmanRelG} : Set (FreeGroup Bool)) :=
  PresentedGroup.equivOfIsConjSingleton <| isConj_iff.mpr ⟨FreeGroup.of false, by
    simp [bs23Rel, higmanRelG]
    group⟩

/-- `K = Gp⟨x, y, z | x y z⁻¹ = 1⟩` is isomorphic to the rank-2 free group `FreeGroup Bool` on
`{y, z}` (`L2441`). -/
def higmanKEquivFreeGroup :
    PresentedGroup ({higmanRelK} : Set (FreeGroup (Fin 3))) ≃* FreeGroup Bool := by
  let y : FreeGroup Bool := FreeGroup.of false
  let z : FreeGroup Bool := FreeGroup.of true
  let f : Fin 3 → FreeGroup Bool
    | 0 => z * y⁻¹
    | 1 => y
    | 2 => z
  have hf_rel : ∀ w ∈ ({higmanRelK} : Set (FreeGroup (Fin 3))), FreeGroup.lift f w = 1 := by
    rintro _ rfl
    simp [higmanRelK, f, y, z]
  let g : Bool → PresentedGroup ({higmanRelK} : Set (FreeGroup (Fin 3)))
    | false => PresentedGroup.of 1
    | true => PresentedGroup.of 2
  refine MonoidHom.toMulEquiv (PresentedGroup.toGroup hf_rel) (FreeGroup.lift g) ?_ ?_
  · apply PresentedGroup.ext
    intro i
    have hrel :
        (PresentedGroup.of 0 : PresentedGroup ({higmanRelK} : Set (FreeGroup (Fin 3)))) *
          PresentedGroup.of 1 * (PresentedGroup.of 2)⁻¹ = 1 := by
      have h1 := PresentedGroup.one_of_mem (rels := ({higmanRelK} : Set (FreeGroup (Fin 3)))) rfl
      simp only [higmanRelK] at h1
      exact h1
    fin_cases i
    · have hx : (PresentedGroup.of 0 : PresentedGroup ({higmanRelK} : Set (FreeGroup (Fin 3)))) =
          PresentedGroup.of 2 * (PresentedGroup.of 1)⁻¹ := by
        calc PresentedGroup.of (0 : Fin 3)
            = (PresentedGroup.of 0 * PresentedGroup.of 1 * (PresentedGroup.of 2)⁻¹) *
                PresentedGroup.of 2 * (PresentedGroup.of 1)⁻¹ := by group
          _ = PresentedGroup.of 2 * (PresentedGroup.of 1)⁻¹ := by rw [hrel, one_mul]
      simpa [f, y, z, g] using hx.symm
    · simp [f, y, g]
    · simp [f, z, g]
  · apply FreeGroup.ext_hom
    intro b
    cases b <;> simp [g, f, y, z]

/-- **Proposition 5.1** (`L2410–2454`): although `X = {a b⁻¹ a², b, a⁴}`
is Nielsen reduced (hence a free basis of `⟨X⟩ ≤ F_{a,b}`), the induced homomorphism
`φ̂ : Gp⟨x, y, z | xyz⁻¹ = 1⟩ →* Gp⟨a, b | (ab⁻¹a²) b a⁻⁴ = 1⟩` fails to be injective (`z² y ≠ y z³`
in `K`, whereas `φ̂(z² y) = a⁸ b = b a¹² = φ̂(y z³)` in `G`); thus `X` is *not* free for
substitution into `{x y z⁻¹}`. -/
theorem higman_not_freeForSubstitution :
    (FreeGroup.lift higmanX '' ({higmanRelK} : Set (FreeGroup (Fin 3))) = {higmanRelG}) ∧
      ¬ Function.Injective (freeForSubstFreeGroupHom higmanX {higmanRelK}) ∧
      ¬ FreeForSubstitutionFreeGroup higmanX {higmanRelK} := by
  have himg :
      FreeGroup.lift higmanX '' ({higmanRelK} : Set (FreeGroup (Fin 3))) = {higmanRelG} := by
    rw [Set.image_singleton]
    simp [higmanRelK, higmanRelG, higmanX, mul_assoc]
  have hnot_inj : ¬ Function.Injective (freeForSubstFreeGroupHom higmanX {higmanRelK}) := by
    intro hinj
    let K := PresentedGroup ({higmanRelK} : Set (FreeGroup (Fin 3)))
    let w₁ : K := PresentedGroup.of 2 ^ 2 * PresentedGroup.of 1
    let w₂ : K := PresentedGroup.of 1 * PresentedGroup.of 2 ^ 3
    have hne : w₁ ≠ w₂ := by
      intro heq
      have hfree := congrArg higmanKEquivFreeGroup heq
      have h1 : higmanKEquivFreeGroup w₁ = FreeGroup.of true ^ 2 * FreeGroup.of false := by
        simp [w₁, higmanKEquivFreeGroup, PresentedGroup.of]
      have h2 : higmanKEquivFreeGroup w₂ = FreeGroup.of false * FreeGroup.of true ^ 3 := by
        simp [w₂, higmanKEquivFreeGroup, PresentedGroup.of]
      rw [h1, h2] at hfree
      have hword := congrArg FreeGroup.toWord hfree
      revert hword
      decide
    let G := PresentedGroup (FreeGroup.lift higmanX '' ({higmanRelK} : Set (FreeGroup (Fin 3))))
    let a : G := PresentedGroup.of false
    let b : G := PresentedGroup.of true
    have ha2b : a ^ 2 * b = b * a ^ 3 := by
      have h1 := PresentedGroup.one_of_mem
        (rels := FreeGroup.lift higmanX '' ({higmanRelK} : Set (FreeGroup (Fin 3))))
        ⟨higmanRelK, rfl, rfl⟩
      have hlift : FreeGroup.lift higmanX higmanRelK =
          FreeGroup.of false * (FreeGroup.of true)⁻¹ * FreeGroup.of false ^ 2 *
            FreeGroup.of true * (FreeGroup.of false ^ 4)⁻¹ := by
        simp [higmanRelK, higmanX, mul_assoc]
      rw [hlift] at h1
      change a * b⁻¹ * a ^ 2 * b * (a ^ 4)⁻¹ = 1 at h1
      calc a ^ 2 * b = b * (a⁻¹ * (a * b⁻¹ * a ^ 2 * b * (a ^ 4)⁻¹) * a ^ 4) := by group
        _ = b * (a⁻¹ * 1 * a ^ 4) := by rw [h1]
        _ = b * a ^ 3 := by group
    have hmap_eq : freeForSubstFreeGroupHom higmanX {higmanRelK} w₁ =
        freeForSubstFreeGroupHom higmanX {higmanRelK} w₂ := by
      simp only [w₁, w₂, map_mul, map_pow, freeForSubstFreeGroupHom_of, higmanX]
      change (a ^ 4) ^ 2 * b = b * (a ^ 4) ^ 3
      calc (a ^ 4) ^ 2 * b = a ^ 6 * (a ^ 2 * b) := by group
        _ = a ^ 6 * (b * a ^ 3) := by rw [ha2b]
        _ = a ^ 4 * (a ^ 2 * b) * a ^ 3 := by group
        _ = a ^ 4 * (b * a ^ 3) * a ^ 3 := by rw [ha2b]
        _ = a ^ 2 * (a ^ 2 * b) * a ^ 6 := by group
        _ = a ^ 2 * (b * a ^ 3) * a ^ 6 := by rw [ha2b]
        _ = (a ^ 2 * b) * a ^ 9 := by group
        _ = (b * a ^ 3) * a ^ 9 := by rw [ha2b]
        _ = b * (a ^ 4) ^ 3 := by group
    exact hne (hinj hmap_eq)
  exact ⟨himg, hnot_inj, (freeForSubstitutionFreeGroup_iff.not).mpr hnot_inj⟩

/-- Observation (`L2463–2465`): in any monoid `M`, if `a ^ 4` is invertible then `a` is invertible;
in particular, `a ^ 4` can never be a minimal invertible piece of an inverse monoid presentation. -/
theorem not_isMinimalInvertible_pow_four {α M : Type*} [Monoid M]
    (π : FreeMonoid α →* M) (a : FreeMonoid α) (ha : a ≠ 1) :
    ¬ FreeMonoid.IsMinimalInvertible π (a ^ 4) := by
  intro hmin
  have ha_unit : IsUnit (π a) := by
    rw [← isUnit_pow_iff (n := 4) (by decide), ← map_pow]
    exact hmin.2.1
  have ha3_ne : a ^ 3 ≠ 1 := by
    intro h3
    have hlen := congrArg (fun w : FreeMonoid α ↦ w.toList.length) h3
    rw [pow_succ, pow_succ, pow_one, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
      List.length_append, List.length_append, FreeMonoid.toList_one, List.length_nil] at hlen
    exact ha (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
  exact hmin.2.2 a (a ^ 3) (by rw [← pow_succ']) ha ha3_ne ha_unit

end Papers.arxiv_2103_02995
end
