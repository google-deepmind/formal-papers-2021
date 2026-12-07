module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Simion Breaz and Yiqiang Zhou,
"When is every non central-unit a sum of two nilpotents?", arXiv:2101.05449 (v3),
https://arxiv.org/abs/2101.05449. Original paper copyright (c) 2021 Simion Breaz and
Yiqiang Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Nilpotent.Defs

import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel

/-!
# The `2`-Nil-Sum Property, Refined Nilpotency Types, and Element Decompositions

Let `R` be an associative unital ring. Motivated by V\'{a}mos's `2`-good rings (every element is a
sum of two units) and C\u{a}lug\u{a}reanu--Lam's fine rings (every nonzero element is a sum of a
unit and a nilpotent), Breaz and Zhou study rings in which every element outside the group of
central units `Z(R) ∩ Rˣ` is a sum of two nilpotents (`2`-nilgood).

This module defines the element-level and ring-level predicates for `2`-good, fine, `2`-nilgood,
central-unit, and `2`-nil-sum decompositions (together with their bounded-index refinements of
type `(p, q)` and `(p, ∞)`), builds their complete rewrite, homomorphism, and ring-isomorphism
transfer APIs, establishes the foundational characterizations for trivial, reduced, and field
cases, and records concrete positive and negative benchmarks on `ZMod 4` and `ℤ`.

## Main declarations

* `Papers.arxiv_2101_05449.IsTwoGoodElem`, `Papers.arxiv_2101_05449.IsTwoGoodRing`: elements
  expressible as a sum of two units and rings in which every element is `2`-good.
* `Papers.arxiv_2101_05449.IsFineElem`, `Papers.arxiv_2101_05449.IsFineRing`,
  `Papers.arxiv_2101_05449.isFineElem_zero_iff_subsingleton`: elements expressible as a sum of a
  unit and a nilpotent, fine rings, and triviality of rings in which `0` is fine.
* `Papers.arxiv_2101_05449.IsTwoNilgoodElem`, `Papers.arxiv_2101_05449.IsCentralUnit`: sums of
  two nilpotents and central units `a ∈ Subring.center R ∧ IsUnit a`, together with
  `Papers.arxiv_2101_05449.isUnit_center_iff`.
* `Papers.arxiv_2101_05449.HasTwoNilSum`, `Papers.arxiv_2101_05449.HasTwoNilSumOfType`,
  `Papers.arxiv_2101_05449.HasTwoNilSumOfTypeTop`: the `2`-nil-sum property and its
  bounded-exponent refinements of types `(p, q)` and `(p, ∞)`.
* `Papers.arxiv_2101_05449.subsingleton_of_isCentralUnit_of_isTwoNilgoodElem`,
  `Papers.arxiv_2101_05449.exists_isCentralUnit_and_isTwoNilgoodElem_iff_subsingleton`: a central
  unit is `2`-nilgood if and only if the ring is trivial.
* `Papers.arxiv_2101_05449.HasTwoNilSum.isTwoGoodElem_of_not_isCentralUnit`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.isUnit_or_isTwoGoodElem`: every non-central-unit in a
  ring with the `2`-nil-sum property is `2`-good, so every element is either a unit or `2`-good.
* `Papers.arxiv_2101_05449.hasTwoNilSum_iff_isField_of_isReduced`,
  `Papers.arxiv_2101_05449.hasTwoNilSumOfType_one_one_iff_isField`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.hasTwoNilSumOfTypeTop_one_of_mul_comm`: characterizations
  of reduced rings with the `2`-nil-sum property, rings of type `(1, 1)`, and commutative rings
  with the `2`-nil-sum property.
* `Papers.arxiv_2101_05449.hasTwoNilSumOfType_zmod_four`,
  `Papers.arxiv_2101_05449.hasTwoNilSumOfTypeTop_two_zmod_four`,
  `Papers.arxiv_2101_05449.hasTwoNilSum_zmod_four`,
  `Papers.arxiv_2101_05449.not_hasTwoNilSum_int`: concrete benchmark witnesses on `ZMod 4` and
  `ℤ`.

## Source correspondence

* `main.tex`, Section 1 (lines 85--95):
  * `2`-good, fine, and `2`-nilgood elements and rings: `IsTwoGoodElem`, `IsTwoGoodRing`,
    `IsFineElem`, `IsFineRing`, `isFineElem_zero_iff_subsingleton`, `IsTwoNilgoodElem`.
  * Central units and the `2`-nil-sum property: `IsCentralUnit`, `HasTwoNilSum`,
    `subsingleton_of_isCentralUnit_of_isTwoNilgoodElem`,
    `exists_isCentralUnit_and_isTwoNilgoodElem_iff_subsingleton`,
    `HasTwoNilSum.isTwoGoodElem_of_not_isCentralUnit`,
    `HasTwoNilSum.isUnit_or_isTwoGoodElem`, `hasTwoNilSum_iff_isField_of_isReduced`.
* `main.tex`, Section 2 (line 163):
  * Refined types `(p, q)` and `(p, ∞)` and inline characterizations: `HasTwoNilSumOfType`,
    `HasTwoNilSumOfTypeTop`, `HasTwoNilSum.hasTwoNilSumOfTypeTop_one_of_mul_comm`,
    `hasTwoNilSumOfType_one_one_iff_isField`.

## Implementation notes

* In Section 1 (line 95) and Section 2 (line 163), `[Nontrivial R]` makes explicit the standard
  nonzero-ring convention whenever `IsField R` appears (`0 ≠ 1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05449

/-! ### `2`-good, fine, and `2`-nilgood elements and rings -/

section ElementAndRingDefs

variable {R : Type*} [Ring R]

/-- An element `a` of a ring `R` is *`2`-good* if `a = u + v` for two units `u, v : R`. -/
@[expose] def IsTwoGoodElem (a : R) : Prop :=
  ∃ u v : R, IsUnit u ∧ IsUnit v ∧ a = u + v

/-- Definitional expansion of `IsTwoGoodElem`. -/
theorem isTwoGoodElem_def (a : R) :
    IsTwoGoodElem a = (∃ u v : R, IsUnit u ∧ IsUnit v ∧ a = u + v) := rfl

@[grind =]
theorem isTwoGoodElem_iff {a : R} :
    IsTwoGoodElem a ↔ ∃ u v : R, IsUnit u ∧ IsUnit v ∧ a = u + v := Iff.rfl

/-- Negation preserves `2`-good elements. -/
theorem IsTwoGoodElem.neg {a : R} (ha : IsTwoGoodElem a) : IsTwoGoodElem (-a) := by
  rcases ha with ⟨u, v, hu, hv, rfl⟩
  exact ⟨-u, -v, hu.neg, hv.neg, by abel⟩

/-- Unital ring homomorphisms preserve `2`-good elements. -/
theorem IsTwoGoodElem.map {S F : Type*} [Ring S] [FunLike F R S] [RingHomClass F R S] (f : F)
    {a : R} (ha : IsTwoGoodElem a) : IsTwoGoodElem (f a) := by
  rcases ha with ⟨u, v, hu, hv, rfl⟩
  exact ⟨f u, f v, hu.map f, hv.map f, map_add f u v⟩

end ElementAndRingDefs

/-- A ring `R` is *`2`-good* if every element of `R` is `2`-good. -/
@[expose] def IsTwoGoodRing (R : Type*) [Ring R] : Prop :=
  ∀ a : R, IsTwoGoodElem a

/-- Definitional expansion of `IsTwoGoodRing`. -/
theorem isTwoGoodRing_def (R : Type*) [Ring R] :
    IsTwoGoodRing R = ∀ a : R, IsTwoGoodElem a := rfl

section FineDefs

variable {R : Type*} [Ring R]

@[grind =]
theorem isTwoGoodRing_iff : IsTwoGoodRing R ↔ ∀ a : R, IsTwoGoodElem a := Iff.rfl

/-- Ring equivalences preserve and reflect `2`-good rings. -/
theorem isTwoGoodRing_iff_of_ringEquiv {S : Type*} [Ring S] (e : R ≃+* S) :
    IsTwoGoodRing R ↔ IsTwoGoodRing S :=
  ⟨fun h s ↦ by simpa using (h (e.symm s)).map e,
   fun h r ↦ by simpa using (h (e r)).map e.symm⟩

/-- An element `a` of a ring `R` is *fine* if `a = u + b` for a unit `u` and a nilpotent `b`. -/
@[expose] def IsFineElem (a : R) : Prop :=
  ∃ u b : R, IsUnit u ∧ IsNilpotent b ∧ a = u + b

/-- Definitional expansion of `IsFineElem`. -/
theorem isFineElem_def (a : R) :
    IsFineElem a = (∃ u b : R, IsUnit u ∧ IsNilpotent b ∧ a = u + b) := rfl

@[grind =]
theorem isFineElem_iff {a : R} :
    IsFineElem a ↔ ∃ u b : R, IsUnit u ∧ IsNilpotent b ∧ a = u + b := Iff.rfl

/-- Negation preserves fine elements. -/
theorem IsFineElem.neg {a : R} (ha : IsFineElem a) : IsFineElem (-a) := by
  rcases ha with ⟨u, b, hu, hb, rfl⟩
  exact ⟨-u, -b, hu.neg, hb.neg, by abel⟩

/-- Unital ring homomorphisms preserve fine elements. -/
theorem IsFineElem.map {S F : Type*} [Ring S] [FunLike F R S] [RingHomClass F R S] (f : F)
    {a : R} (ha : IsFineElem a) : IsFineElem (f a) := by
  rcases ha with ⟨u, b, hu, hb, rfl⟩
  exact ⟨f u, f b, hu.map f, hb.map f, map_add f u b⟩

/-- The zero element of a ring `R` is fine if and only if `R` is trivial (`Subsingleton R`). -/
theorem isFineElem_zero_iff_subsingleton : IsFineElem (0 : R) ↔ Subsingleton R := by
  refine ⟨fun ⟨u, b, hu, hb, h0⟩ ↦ ?_, fun _ ↦ ⟨1, 0, isUnit_one, IsNilpotent.zero,
    Subsingleton.elim _ _⟩⟩
  have hub : u = -b := eq_neg_of_add_eq_zero_left h0.symm
  obtain ⟨n, hn⟩ := hb.neg
  rw [← hub] at hn
  exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp (hn ▸ hu.pow n))

end FineDefs

/-- A ring `R` is *fine* if every nonzero element of `R` is fine. -/
@[expose] def IsFineRing (R : Type*) [Ring R] : Prop :=
  ∀ a : R, a ≠ 0 → IsFineElem a

/-- Definitional expansion of `IsFineRing`. -/
theorem isFineRing_def (R : Type*) [Ring R] :
    IsFineRing R = ∀ a : R, a ≠ 0 → IsFineElem a := rfl

section TwoNilgoodDefs

variable {R : Type*} [Ring R]

@[grind =]
theorem isFineRing_iff : IsFineRing R ↔ ∀ a : R, a ≠ 0 → IsFineElem a := Iff.rfl

/-- Ring equivalences preserve and reflect fine rings. -/
theorem isFineRing_iff_of_ringEquiv {S : Type*} [Ring S] (e : R ≃+* S) :
    IsFineRing R ↔ IsFineRing S := by
  refine ⟨fun h s hs ↦ ?_, fun h r hr ↦ ?_⟩
  · have hsymm : e.symm s ≠ 0 := fun h0 ↦ hs (by simpa using congrArg e h0)
    simpa using (h (e.symm s) hsymm).map e
  · have he : e r ≠ 0 := fun h0 ↦ hr (e.injective (by simpa using h0))
    simpa using (h (e r) he).map e.symm

/-- An element `a` of a ring `R` is *`2`-nilgood* if `a = b₁ + b₂` for two nilpotent elements
`b₁, b₂ : R`. -/
@[expose] def IsTwoNilgoodElem (a : R) : Prop :=
  ∃ b₁ b₂ : R, IsNilpotent b₁ ∧ IsNilpotent b₂ ∧ a = b₁ + b₂

/-- Definitional expansion of `IsTwoNilgoodElem`. -/
theorem isTwoNilgoodElem_def (a : R) :
    IsTwoNilgoodElem a = (∃ b₁ b₂ : R, IsNilpotent b₁ ∧ IsNilpotent b₂ ∧ a = b₁ + b₂) := rfl

@[grind =]
theorem isTwoNilgoodElem_iff {a : R} :
    IsTwoNilgoodElem a ↔ ∃ b₁ b₂ : R, IsNilpotent b₁ ∧ IsNilpotent b₂ ∧ a = b₁ + b₂ := Iff.rfl

/-- Every nilpotent element is `2`-nilgood (`a = a + 0`). -/
theorem isTwoNilgoodElem_of_isNilpotent {a : R} (ha : IsNilpotent a) : IsTwoNilgoodElem a :=
  ⟨a, 0, ha, IsNilpotent.zero, (add_zero a).symm⟩

/-- `0` is `2`-nilgood in every ring. -/
@[simp]
theorem isTwoNilgoodElem_zero : IsTwoNilgoodElem (0 : R) :=
  isTwoNilgoodElem_of_isNilpotent IsNilpotent.zero

/-- Negation preserves `2`-nilgood elements. -/
theorem IsTwoNilgoodElem.neg {a : R} (ha : IsTwoNilgoodElem a) : IsTwoNilgoodElem (-a) := by
  rcases ha with ⟨b₁, b₂, hb₁, hb₂, rfl⟩
  exact ⟨-b₁, -b₂, hb₁.neg, hb₂.neg, by abel⟩

/-- Zero- and addition-preserving multiplicative homomorphisms preserve `2`-nilgood elements. -/
theorem IsTwoNilgoodElem.map {S F : Type*} [Ring S] [FunLike F R S] [RingHomClass F R S] (f : F)
    {a : R} (ha : IsTwoNilgoodElem a) : IsTwoNilgoodElem (f a) := by
  rcases ha with ⟨b₁, b₂, hb₁, hb₂, rfl⟩
  exact ⟨f b₁, f b₂, hb₁.map f, hb₂.map f, map_add f b₁ b₂⟩

/-- Every central `2`-nilgood element is nilpotent, since its two nilpotent summands commute. -/
theorem IsTwoNilgoodElem.isNilpotent_of_mem_center {a : R} (ha : IsTwoNilgoodElem a)
    (hc : a ∈ Subring.center R) : IsNilpotent a := by
  rcases ha with ⟨b₁, b₂, hb₁, hb₂, rfl⟩
  have hcomm_sum : b₁ * (b₁ + b₂) = (b₁ + b₂) * b₁ := Subring.mem_center_iff.mp hc b₁
  have hcomm : Commute b₁ b₂ := by
    have h1 : b₁ * b₁ + b₁ * b₂ = b₁ * b₁ + b₂ * b₁ := by
      simpa only [mul_add, add_mul] using hcomm_sum
    exact add_left_cancel h1
  exact hcomm.isNilpotent_add hb₁ hb₂

end TwoNilgoodDefs

/-! ### Central units -/

section CentralUnits

variable {R : Type*} [Ring R]

/-- An element `a` of a ring `R` is a *central unit* if `a ∈ Subring.center R` and `IsUnit a`. -/
@[expose] def IsCentralUnit (a : R) : Prop :=
  a ∈ Subring.center R ∧ IsUnit a

/-- Definitional expansion of `IsCentralUnit`. -/
theorem isCentralUnit_def (a : R) : IsCentralUnit a = (a ∈ Subring.center R ∧ IsUnit a) := rfl

@[simp, grind =]
theorem isCentralUnit_iff {a : R} : IsCentralUnit a ↔ a ∈ Subring.center R ∧ IsUnit a := Iff.rfl

/-- `1` is a central unit in every ring. -/
theorem isCentralUnit_one : IsCentralUnit (1 : R) :=
  ⟨Subring.one_mem _, isUnit_one⟩

/-- Negation preserves central units. -/
theorem IsCentralUnit.neg {a : R} (ha : IsCentralUnit a) : IsCentralUnit (-a) :=
  ⟨Subring.neg_mem _ ha.1, ha.2.neg⟩

/-- Multiplication preserves central units. -/
theorem IsCentralUnit.mul {a b : R} (ha : IsCentralUnit a) (hb : IsCentralUnit b) :
    IsCentralUnit (a * b) :=
  ⟨Subring.mul_mem _ ha.1 hb.1, ha.2.mul hb.2⟩

/-- Surjective unital ring homomorphisms preserve central units. -/
theorem IsCentralUnit.map_of_surjective {S F : Type*} [Ring S] [FunLike F R S]
    [RingHomClass F R S] {f : F} (hf : Function.Surjective f) {a : R} (ha : IsCentralUnit a) :
    IsCentralUnit (f a) := by
  refine ⟨Subring.mem_center_iff.mpr fun s ↦ ?_, ha.2.map f⟩
  obtain ⟨r, rfl⟩ := hf s
  rw [← map_mul, Subring.mem_center_iff.mp ha.1 r, map_mul]

/-- Ring equivalences preserve and reflect central units. -/
theorem isCentralUnit_ringEquiv_iff {S : Type*} [Ring S] (e : R ≃+* S)
    {a : R} : IsCentralUnit (e a) ↔ IsCentralUnit a :=
  ⟨fun h ↦ by simpa using h.map_of_surjective e.symm.surjective,
   fun h ↦ h.map_of_surjective e.surjective⟩

/-- An element `x` of the center `Subring.center R` is a unit in `Subring.center R` if and only if
its coercion `(x : R)` is a unit in `R` (the center is inverse-closed). -/
theorem isUnit_center_iff {x : Subring.center R} :
    IsUnit x ↔ IsUnit (x : R) := by
  refine ⟨fun h ↦ h.map (Subring.center R).subtype, fun ⟨u, hu⟩ ↦ ?_⟩
  have hinv_mem : (↑u⁻¹ : R) ∈ Subring.center R := by
    refine Subring.mem_center_iff.mpr fun g ↦ ?_
    have hgx : g * (u : R) = (u : R) * g := hu ▸ Subring.mem_center_iff.mp x.2 g
    calc
      g * ↑u⁻¹ = ↑u⁻¹ * ((u : R) * g) * ↑u⁻¹ := by simp
      _ = ↑u⁻¹ * (g * (u : R)) * ↑u⁻¹ := by rw [hgx]
      _ = ↑u⁻¹ * g := by simp [mul_assoc]
  exact ⟨⟨x, ⟨↑u⁻¹, hinv_mem⟩, Subtype.ext (by simp [← hu]), Subtype.ext (by simp [← hu])⟩, rfl⟩

/-- If an element of `R` is simultaneously a central unit and `2`-nilgood, then `R` is trivial. -/
theorem subsingleton_of_isCentralUnit_of_isTwoNilgoodElem {a : R} (hc : IsCentralUnit a)
    (hn : IsTwoNilgoodElem a) : Subsingleton R := by
  obtain ⟨k, hk⟩ := hn.isNilpotent_of_mem_center hc.1
  exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp (hk ▸ hc.2.pow k))

/-- A ring `R` possesses an element that is both a central unit and `2`-nilgood if and only if `R`
is trivial. -/
theorem exists_isCentralUnit_and_isTwoNilgoodElem_iff_subsingleton :
    (∃ a : R, IsCentralUnit a ∧ IsTwoNilgoodElem a) ↔ Subsingleton R :=
  ⟨fun ⟨_, hc, hn⟩ ↦ subsingleton_of_isCentralUnit_of_isTwoNilgoodElem hc hn,
   fun _ ↦ ⟨1, isCentralUnit_one, Subsingleton.elim (1 : R) 0 ▸ isTwoNilgoodElem_zero⟩⟩

end CentralUnits

/-! ### The `2`-nil-sum property and refined types `(p, q)` and `(p, ∞)` -/

/-- A ring `R` satisfies the *`2`-nil-sum property* if every element of `R` that is not a central
unit is `2`-nilgood (a sum of two nilpotent elements). -/
@[expose] def HasTwoNilSum (R : Type*) [Ring R] : Prop :=
  ∀ a : R, ¬ IsCentralUnit a → IsTwoNilgoodElem a

/-- Definitional expansion of `HasTwoNilSum`. -/
theorem hasTwoNilSum_def (R : Type*) [Ring R] :
    HasTwoNilSum R = ∀ a : R, ¬ IsCentralUnit a → IsTwoNilgoodElem a := rfl

/-- A ring `R` satisfies the *`2`-nil-sum property of type `(p, q)`* if every element `a : R` that
is not a central unit decomposes as `a = b + c` with `b ^ p = 0` and `c ^ q = 0`. -/
@[expose] def HasTwoNilSumOfType (R : Type*) [Ring R] (p q : ℕ) : Prop :=
  ∀ a : R, ¬ IsCentralUnit a → ∃ b c : R, b ^ p = 0 ∧ c ^ q = 0 ∧ a = b + c

/-- Definitional expansion of `HasTwoNilSumOfType`. -/
theorem hasTwoNilSumOfType_def (R : Type*) [Ring R] (p q : ℕ) :
    HasTwoNilSumOfType R p q =
      (∀ a : R, ¬ IsCentralUnit a → ∃ b c : R, b ^ p = 0 ∧ c ^ q = 0 ∧ a = b + c) := rfl

/-- A ring `R` satisfies the *`2`-nil-sum property of type `(p, ∞)`* if every element `a : R` that
is not a central unit decomposes as `a = b + c` with `b ^ p = 0` and `IsNilpotent c`. -/
@[expose] def HasTwoNilSumOfTypeTop (R : Type*) [Ring R] (p : ℕ) : Prop :=
  ∀ a : R, ¬ IsCentralUnit a → ∃ b c : R, b ^ p = 0 ∧ IsNilpotent c ∧ a = b + c

/-- Definitional expansion of `HasTwoNilSumOfTypeTop`. -/
theorem hasTwoNilSumOfTypeTop_def (R : Type*) [Ring R] (p : ℕ) :
    HasTwoNilSumOfTypeTop R p =
      (∀ a : R, ¬ IsCentralUnit a → ∃ b c : R, b ^ p = 0 ∧ IsNilpotent c ∧ a = b + c) := rfl

section TwoNilSum

variable {R : Type*} [Ring R]

@[grind =]
theorem hasTwoNilSum_iff : HasTwoNilSum R ↔ ∀ a : R, ¬ IsCentralUnit a → IsTwoNilgoodElem a :=
  Iff.rfl

/-- Ring equivalences preserve and reflect the `2`-nil-sum property. -/
theorem hasTwoNilSum_iff_of_ringEquiv {S : Type*} [Ring S] (e : R ≃+* S) :
    HasTwoNilSum R ↔ HasTwoNilSum S := by
  refine ⟨fun h s hs ↦ ?_, fun h r hr ↦ ?_⟩
  · have hsymm : ¬ IsCentralUnit (e.symm s) :=
      mt (isCentralUnit_ringEquiv_iff e).mpr (by simpa using hs)
    simpa using (h (e.symm s) hsymm).map e
  · have he : ¬ IsCentralUnit (e r) := mt (isCentralUnit_ringEquiv_iff e).mp hr
    simpa using (h (e r) he).map e.symm

/-- Every subsingleton ring satisfies the `2`-nil-sum property. -/
theorem HasTwoNilSum.of_subsingleton [Subsingleton R] : HasTwoNilSum R :=
  fun a _ ↦ Subsingleton.elim a 0 ▸ isTwoNilgoodElem_zero

/-- Every ring satisfying `IsField R` has the `2`-nil-sum property. -/
theorem HasTwoNilSum.of_isField (hR : IsField R) : HasTwoNilSum R := by
  intro a ha
  by_cases ha0 : a = 0
  · exact ha0 ▸ isTwoNilgoodElem_zero
  · obtain ⟨b, hab⟩ := hR.mul_inv_cancel ha0
    have hcenter : a ∈ Subring.center R := Subring.mem_center_iff.mpr fun r ↦ hR.mul_comm r a
    have hunit : IsUnit a := ⟨⟨a, b, hab, hR.mul_comm b a ▸ hab⟩, rfl⟩
    exact absurd ⟨hcenter, hunit⟩ ha

/-- Every field satisfies the `2`-nil-sum property. -/
@[simp]
theorem hasTwoNilSum_of_field {F : Type*} [Field F] : HasTwoNilSum F :=
  HasTwoNilSum.of_isField (Field.toIsField F)

/-- In a ring with the `2`-nil-sum property, every element `a` that is not a central unit is
`2`-good, via `a = (1 + b₁) + (-1 + b₂)`. -/
theorem HasTwoNilSum.isTwoGoodElem_of_not_isCentralUnit (hR : HasTwoNilSum R) {a : R}
    (ha : ¬ IsCentralUnit a) : IsTwoGoodElem a := by
  obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := hR a ha
  have hu₁ : IsUnit (1 + b₁) := hb₁.isUnit_one_add
  have hu₂ : IsUnit (-1 + b₂) := by
    have hneg : IsUnit (-(1 + -b₂)) := hb₂.neg.isUnit_one_add.neg
    rwa [show -(1 + -b₂) = -1 + b₂ by abel] at hneg
  exact ⟨1 + b₁, -1 + b₂, hu₁, hu₂, by abel⟩

/-- In a ring with the `2`-nil-sum property, every element is either a unit or a sum of two
units. -/
theorem HasTwoNilSum.isUnit_or_isTwoGoodElem (hR : HasTwoNilSum R) (a : R) :
    IsUnit a ∨ IsTwoGoodElem a := by
  by_cases ha : IsCentralUnit a
  · exact Or.inl ha.2
  · exact Or.inr (hR.isTwoGoodElem_of_not_isCentralUnit ha)

private theorem isField_of_forall_ne_zero_isCentralUnit [Nontrivial R]
    (hcentral : ∀ a : R, a ≠ 0 → IsCentralUnit a) : IsField R :=
  { exists_pair_ne := exists_pair_ne R
    mul_comm := fun a b ↦ by
      by_cases ha : a = 0
      · simp [ha]
      · exact (Subring.mem_center_iff.mp (hcentral a ha).1 b).symm
    mul_inv_cancel := fun {a} ha ↦ by
      obtain ⟨u, rfl⟩ := (hcentral a ha).2
      exact ⟨↑u⁻¹, u.mul_inv⟩ }

/-- A nontrivial reduced ring satisfies the `2`-nil-sum property if and only if it is a field. -/
theorem hasTwoNilSum_iff_isField_of_isReduced [Nontrivial R] [IsReduced R] :
    HasTwoNilSum R ↔ IsField R := by
  refine ⟨fun hR ↦ isField_of_forall_ne_zero_isCentralUnit fun a ha0 ↦ ?_, HasTwoNilSum.of_isField⟩
  by_contra hnc
  obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := hR a hnc
  rw [hb₁.eq_zero, hb₂.eq_zero, add_zero] at ha0
  exact ha0 rfl

@[grind =]
theorem hasTwoNilSumOfType_iff {p q : ℕ} :
    HasTwoNilSumOfType R p q ↔
      ∀ a : R, ¬ IsCentralUnit a → ∃ b c : R, b ^ p = 0 ∧ c ^ q = 0 ∧ a = b + c := Iff.rfl

/-- Ring equivalences preserve and reflect the `2`-nil-sum property of type `(p, q)`. -/
theorem hasTwoNilSumOfType_iff_of_ringEquiv {S : Type*} [Ring S] (e : R ≃+* S)
    {p q : ℕ} : HasTwoNilSumOfType R p q ↔ HasTwoNilSumOfType S p q := by
  refine ⟨fun h s hs ↦ ?_, fun h r hr ↦ ?_⟩
  · have hsymm : ¬ IsCentralUnit (e.symm s) :=
      mt (isCentralUnit_ringEquiv_iff e).mpr (by simpa using hs)
    obtain ⟨b, c, hb, hc, hsum⟩ := h (e.symm s) hsymm
    refine ⟨e b, e c, by rw [← map_pow, hb, map_zero], by rw [← map_pow, hc, map_zero], ?_⟩
    simpa [map_add] using congrArg e hsum
  · have he : ¬ IsCentralUnit (e r) := mt (isCentralUnit_ringEquiv_iff e).mp hr
    obtain ⟨b, c, hb, hc, hsum⟩ := h (e r) he
    refine ⟨e.symm b, e.symm c, by rw [← map_pow, hb, map_zero],
      by rw [← map_pow, hc, map_zero], ?_⟩
    simpa [map_add] using congrArg e.symm hsum

/-- Monotonicity of `HasTwoNilSumOfType` in both exponent bounds. -/
theorem HasTwoNilSumOfType.mono {p p' q q' : ℕ} (hp : p ≤ p') (hq : q ≤ q')
    (h : HasTwoNilSumOfType R p q) : HasTwoNilSumOfType R p' q' := by
  intro a ha
  obtain ⟨b, c, hb, hc, rfl⟩ := h a ha
  exact ⟨b, c, pow_eq_zero_of_le hp hb, pow_eq_zero_of_le hq hc, rfl⟩

/-- Symmetry of `HasTwoNilSumOfType` in `(p, q)`. -/
theorem HasTwoNilSumOfType.symm {p q : ℕ} (h : HasTwoNilSumOfType R p q) :
    HasTwoNilSumOfType R q p := by
  intro a ha
  obtain ⟨b, c, hb, hc, rfl⟩ := h a ha
  exact ⟨c, b, hc, hb, add_comm b c⟩

/-- On a nontrivial ring, `HasTwoNilSumOfType R p q` forces `0 < p` and `0 < q`. -/
theorem HasTwoNilSumOfType.pos_of_nontrivial [Nontrivial R] {p q : ℕ}
    (h : HasTwoNilSumOfType R p q) : 0 < p ∧ 0 < q := by
  have h0 : ¬ IsCentralUnit (0 : R) := fun hc ↦ not_isUnit_zero hc.2
  obtain ⟨b, c, hb, hc, _⟩ := h 0 h0
  refine ⟨Nat.pos_of_ne_zero fun hp0 ↦ ?_, Nat.pos_of_ne_zero fun hq0 ↦ ?_⟩
  · subst hp0; simp at hb
  · subst hq0; simp at hc

@[grind =]
theorem hasTwoNilSumOfTypeTop_iff {p : ℕ} :
    HasTwoNilSumOfTypeTop R p ↔
      ∀ a : R, ¬ IsCentralUnit a → ∃ b c : R, b ^ p = 0 ∧ IsNilpotent c ∧ a = b + c := Iff.rfl

/-- Ring equivalences preserve and reflect the `2`-nil-sum property of type `(p, ∞)`. -/
theorem hasTwoNilSumOfTypeTop_iff_of_ringEquiv {S : Type*} [Ring S] (e : R ≃+* S)
    {p : ℕ} : HasTwoNilSumOfTypeTop R p ↔ HasTwoNilSumOfTypeTop S p := by
  refine ⟨fun h s hs ↦ ?_, fun h r hr ↦ ?_⟩
  · have hsymm : ¬ IsCentralUnit (e.symm s) :=
      mt (isCentralUnit_ringEquiv_iff e).mpr (by simpa using hs)
    obtain ⟨b, c, hb, hc, hsum⟩ := h (e.symm s) hsymm
    refine ⟨e b, e c, by rw [← map_pow, hb, map_zero], hc.map e, ?_⟩
    simpa [map_add] using congrArg e hsum
  · have he : ¬ IsCentralUnit (e r) := mt (isCentralUnit_ringEquiv_iff e).mp hr
    obtain ⟨b, c, hb, hc, hsum⟩ := h (e r) he
    refine ⟨e.symm b, e.symm c, by rw [← map_pow, hb, map_zero], hc.map e.symm, ?_⟩
    simpa [map_add] using congrArg e.symm hsum

/-- Monotonicity of `HasTwoNilSumOfTypeTop` in the exponent bound `p`. -/
theorem HasTwoNilSumOfTypeTop.mono {p p' : ℕ} (hp : p ≤ p') (h : HasTwoNilSumOfTypeTop R p) :
    HasTwoNilSumOfTypeTop R p' := by
  intro a ha
  obtain ⟨b, c, hb, hc, rfl⟩ := h a ha
  exact ⟨b, c, pow_eq_zero_of_le hp hb, hc, rfl⟩

/-- Every ring with the `2`-nil-sum property of type `(p, ∞)` has the `2`-nil-sum property. -/
theorem HasTwoNilSumOfTypeTop.hasTwoNilSum {p : ℕ} (h : HasTwoNilSumOfTypeTop R p) :
    HasTwoNilSum R := by
  intro a ha
  obtain ⟨b, c, hb, hc, rfl⟩ := h a ha
  exact ⟨b, c, ⟨p, hb⟩, hc, rfl⟩

/-- On a nontrivial ring, `HasTwoNilSumOfTypeTop R p` forces `0 < p`. -/
theorem HasTwoNilSumOfTypeTop.pos_of_nontrivial [Nontrivial R] {p : ℕ}
    (h : HasTwoNilSumOfTypeTop R p) : 0 < p := by
  have h0 : ¬ IsCentralUnit (0 : R) := fun hc ↦ not_isUnit_zero hc.2
  obtain ⟨b, _, hb, _, _⟩ := h 0 h0
  refine Nat.pos_of_ne_zero fun hp0 ↦ ?_
  subst hp0; simp at hb

/-- Every ring with the `2`-nil-sum property of type `(p, q)` has type `(p, ∞)`. -/
theorem HasTwoNilSumOfType.hasTwoNilSumOfTypeTop {p q : ℕ} (h : HasTwoNilSumOfType R p q) :
    HasTwoNilSumOfTypeTop R p := by
  intro a ha
  obtain ⟨b, c, hb, hc, rfl⟩ := h a ha
  exact ⟨b, c, hb, ⟨q, hc⟩, rfl⟩

/-- Every ring with the `2`-nil-sum property of type `(p, q)` has the `2`-nil-sum property. -/
theorem HasTwoNilSumOfType.hasTwoNilSum {p q : ℕ} (h : HasTwoNilSumOfType R p q) :
    HasTwoNilSum R :=
  h.hasTwoNilSumOfTypeTop.hasTwoNilSum

/-- Every commutative ring (expressed over `[Ring R]` via `∀ a b : R, a * b = b * a`) with the
`2`-nil-sum property has type `(1, ∞)`. -/
theorem HasTwoNilSum.hasTwoNilSumOfTypeTop_one_of_mul_comm (hR : HasTwoNilSum R)
    (hcomm : ∀ a b : R, a * b = b * a) : HasTwoNilSumOfTypeTop R 1 := by
  intro a ha
  have hc : a ∈ Subring.center R := Subring.mem_center_iff.mpr fun r ↦ hcomm r a
  exact ⟨0, a, pow_one 0, (hR a ha).isNilpotent_of_mem_center hc, (zero_add a).symm⟩

/-- A nontrivial ring satisfies the `2`-nil-sum property of type `(1, 1)` if and only if it is a
field. -/
theorem hasTwoNilSumOfType_one_one_iff_isField [Nontrivial R] :
    HasTwoNilSumOfType R 1 1 ↔ IsField R := by
  refine ⟨fun h ↦ isField_of_forall_ne_zero_isCentralUnit fun a ha0 ↦ ?_, fun hR a ha ↦ ?_⟩
  · by_contra hnc
    obtain ⟨b, c, hb, hc, rfl⟩ := h a hnc
    rw [pow_one] at hb hc
    simp [hb, hc] at ha0
  · by_cases ha0 : a = 0
    · exact ⟨0, 0, pow_one 0, pow_one 0, by simp [ha0]⟩
    · obtain ⟨b, hab⟩ := hR.mul_inv_cancel ha0
      have hcenter : a ∈ Subring.center R := Subring.mem_center_iff.mpr fun r ↦ hR.mul_comm r a
      have hunit : IsUnit a := ⟨⟨a, b, hab, hR.mul_comm b a ▸ hab⟩, rfl⟩
      exact absurd ⟨hcenter, hunit⟩ ha

end TwoNilSum

/-! ### Concrete benchmarks on `ZMod 4` and `ℤ` -/

section Benchmarks

/-- `ZMod 4` is a nontrivial non-field ring satisfying the `2`-nil-sum property of type `(1, 2)`:
`1` and `3` are central units, while `0 = 0 + 0` (`0 ^ 1 = 0`) and `2 = 0 + 2` (`2 ^ 2 = 0`). -/
theorem hasTwoNilSumOfType_zmod_four : HasTwoNilSumOfType (ZMod 4) 1 2 := by
  intro a ha
  fin_cases a
  · exact ⟨0, 0, by decide, by decide, rfl⟩
  · exact absurd isCentralUnit_one ha
  · exact ⟨0, 2, by decide, by decide, rfl⟩
  · have h3 : IsCentralUnit (3 : ZMod 4) := by
      have heq : (3 : ZMod 4) = -1 := by decide
      exact heq ▸ isCentralUnit_one.neg
    exact absurd h3 ha

/-- `ZMod 4` satisfies the `2`-nil-sum property of type `(2, ∞)`. -/
theorem hasTwoNilSumOfTypeTop_two_zmod_four : HasTwoNilSumOfTypeTop (ZMod 4) 2 :=
  hasTwoNilSumOfType_zmod_four.symm.hasTwoNilSumOfTypeTop

/-- `ZMod 4` is a nontrivial non-field ring satisfying the `2`-nil-sum property: `1` and `3` are
central units while `0` and `2` are nilpotent (`2 ^ 2 = 0`). -/
theorem hasTwoNilSum_zmod_four : HasTwoNilSum (ZMod 4) :=
  hasTwoNilSumOfTypeTop_two_zmod_four.hasTwoNilSum

/-- The ring of integers `ℤ` does not satisfy the `2`-nil-sum property (`2` is neither a unit nor
a sum of nilpotents). -/
theorem not_hasTwoNilSum_int : ¬ HasTwoNilSum ℤ := by
  rw [hasTwoNilSum_iff_isField_of_isReduced]
  intro hF
  obtain ⟨b, hb⟩ := hF.mul_inv_cancel (by decide : (2 : ℤ) ≠ 0)
  omega

end Benchmarks

end Papers.arxiv_2101_05449
