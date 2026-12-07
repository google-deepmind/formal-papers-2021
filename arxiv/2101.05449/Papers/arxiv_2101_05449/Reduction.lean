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

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Defs
public import Papers.arxiv_2101_05449.Defs
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Structural Properties, the Reduction Theorem, and Commutativity of Type `(2, ∞)`

This module establishes the structural reduction theory and bounded-index commutativity results for
rings satisfying the `2`-nil-sum property:

* **Structural properties of `2`-nil-sum rings**: every central non-unit is nilpotent, the center
  `Subring.center R` of a nontrivial `2`-nil-sum ring is a local ring with nil Jacobson radical,
  every proper two-sided ideal is central, nil, and contained in `Ring.jacobson R`, the Jacobson
  radical `Ring.jacobson R` is itself central and nil, central units lift across arbitrary two-sided
  quotients, and every two-sided quotient inherits `Papers.arxiv_2101_05449.HasTwoNilSum`.
* **Reduction Theorem**: a nontrivial ring `R` satisfies `Papers.arxiv_2101_05449.HasTwoNilSum R`
  if and only if either `R` is a simple ring with `Papers.arxiv_2101_05449.HasTwoNilSum R` or `R`
  is a commutative local ring whose Jacobson radical `Ring.jacobson R` is nil.
* **Idempotent vanishing and commutativity of type `(2, ∞)`**: first we prove the theorem of
  Ferrero, Puczy\l{}owski, and Sidki that any idempotent `e = x + y` with `x ^ 2 = 0` and
  `IsNilpotent y` vanishes
  (`Papers.arxiv_2101_05449.eq_zero_of_isIdempotentElem_of_eq_add_sq_eq_zero_isNilpotent`);
  combining this with the Reduction Theorem yields that every ring satisfying
  `Papers.arxiv_2101_05449.HasTwoNilSumOfTypeTop R 2` is commutative
  (`Papers.arxiv_2101_05449.mul_comm_of_hasTwoNilSumOfTypeTop_two`).

## Main declarations

* `Papers.arxiv_2101_05449.HasTwoNilSum.isNilpotent_of_mem_center_of_not_isUnit`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.isNilpotent_of_mem_jacobson_center`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.isLocalRing_center`: central non-units are nilpotent and
  `Subring.center R` is local with nil Jacobson radical.
* `Papers.arxiv_2101_05449.HasTwoNilSum.mem_center_and_isNilpotent_of_mem_ideal`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.mem_center_and_isNilpotent_of_mem_twoSidedIdeal`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.le_jacobson_of_ne_top`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.asIdeal_le_jacobson_of_ne_top`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.le_jacobson_toTwoSided_of_ne_top`: proper two-sided ideals
  lie in `Subring.center R`, consist of nilpotents, and lie in `Ring.jacobson R`.
* `Papers.arxiv_2101_05449.HasTwoNilSum.jacobson_le_center`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.isNilpotent_of_mem_jacobson`: `Ring.jacobson R` is central
  and nil.
* `Papers.arxiv_2101_05449.HasTwoNilSum.isCentralUnit_of_quotient_mk_of_ne_top`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.exists_isCentralUnit_quotient_lift`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.isCentralUnit_of_twoSidedQuotient_mk_of_ne_top`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.exists_isCentralUnit_twoSidedQuotient_lift`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.quotient`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.twoSidedQuotient`: reflection and lifting of central units
  and quotient inheritance of `Papers.arxiv_2101_05449.HasTwoNilSum`.
* `Papers.arxiv_2101_05449.reduction_hasTwoNilSum_iff`,
  `Papers.arxiv_2101_05449.HasTwoNilSum.isSimpleRing_or_mul_comm`,
  `Papers.arxiv_2101_05449.hasTwoNilSum_iff_of_commRing`: the Reduction Theorem and its dichotomy
  and commutative specializations.
* `Papers.arxiv_2101_05449.eq_zero_of_isIdempotentElem_of_eq_add_sq_eq_zero_isNilpotent`,
  `Papers.arxiv_2101_05449.HasTwoNilSumOfTypeTop.eq_zero_or_eq_one_of_isIdempotentElem`,
  `Papers.arxiv_2101_05449.mul_comm_of_hasTwoNilSumOfTypeTop_two`,
  `Papers.arxiv_2101_05449.nonvacuous_mul_comm_of_hasTwoNilSumOfTypeTop_two`: vanishing of
  idempotents represented as a square-zero element plus a nilpotent, absence of nontrivial
  idempotents in type `(2, ∞)` rings, commutativity of rings of type `(2, ∞)`, and a
  standing-hypothesis witness on `ZMod 4`.

## Source correspondence

* `main.tex`, Section 2:
  * `` (lines 114--147):
    * (1): `Papers.arxiv_2101_05449.HasTwoNilSum.isNilpotent_of_mem_center_of_not_isUnit`,
      `Papers.arxiv_2101_05449.HasTwoNilSum.isNilpotent_of_mem_jacobson_center`,
      `Papers.arxiv_2101_05449.HasTwoNilSum.isLocalRing_center`.
    * (2): `Papers.arxiv_2101_05449.HasTwoNilSum.mem_center_and_isNilpotent_of_mem_ideal`,
      `Papers.arxiv_2101_05449.HasTwoNilSum.mem_center_and_isNilpotent_of_mem_twoSidedIdeal`.
    * (3): `Papers.arxiv_2101_05449.HasTwoNilSum.le_jacobson_of_ne_top`,
      `Papers.arxiv_2101_05449.HasTwoNilSum.asIdeal_le_jacobson_of_ne_top`,
      `Papers.arxiv_2101_05449.HasTwoNilSum.le_jacobson_toTwoSided_of_ne_top`.
    * (4): `Papers.arxiv_2101_05449.HasTwoNilSum.jacobson_le_center`,
      `Papers.arxiv_2101_05449.HasTwoNilSum.isNilpotent_of_mem_jacobson`.
    * (5): `Papers.arxiv_2101_05449.HasTwoNilSum.isCentralUnit_of_quotient_mk_of_ne_top`,
      `Papers.arxiv_2101_05449.HasTwoNilSum.exists_isCentralUnit_quotient_lift`,
      `Papers.arxiv_2101_05449.HasTwoNilSum.isCentralUnit_of_twoSidedQuotient_mk_of_ne_top`,
      `Papers.arxiv_2101_05449.HasTwoNilSum.exists_isCentralUnit_twoSidedQuotient_lift`,
      `Papers.arxiv_2101_05449.HasTwoNilSum.quotient`,
      `Papers.arxiv_2101_05449.HasTwoNilSum.twoSidedQuotient`.
  * `` (lines 149--158): `Papers.arxiv_2101_05449.reduction_hasTwoNilSum_iff`,
    `Papers.arxiv_2101_05449.HasTwoNilSum.isSimpleRing_or_mul_comm`,
    `Papers.arxiv_2101_05449.hasTwoNilSum_iff_of_commRing`.
  * `` (lines 167--191) and cited Proposition 2 of Ferrero--Puczy\l{}owski--Sidki:
    `Papers.arxiv_2101_05449.eq_zero_of_isIdempotentElem_of_eq_add_sq_eq_zero_isNilpotent`,
    `Papers.arxiv_2101_05449.HasTwoNilSumOfTypeTop.eq_zero_or_eq_one_of_isIdempotentElem`,
    `Papers.arxiv_2101_05449.mul_comm_of_hasTwoNilSumOfTypeTop_two`,
    `Papers.arxiv_2101_05449.nonvacuous_mul_comm_of_hasTwoNilSumOfTypeTop_two`.

## Implementation notes

* In ``(1) and ``, `[Nontrivial R]` makes explicit the standard
  nonzero-ring convention whenever `IsLocalRing` or `IsSimpleRing` appears (`0 ≠ 1`).
* For ``(5), existential lifting of central units
  (`Papers.arxiv_2101_05449.HasTwoNilSum.exists_isCentralUnit_quotient_lift`) holds for every
  two-sided ideal `I`, while reflection on arbitrary coset representatives
  (`Papers.arxiv_2101_05449.HasTwoNilSum.isCentralUnit_of_quotient_mk_of_ne_top`) holds for proper
  ideals `I ≠ ⊤`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05449

/-! ### Basic structural properties of `2`-nil-sum rings -/

section BasicProperties

variable {R : Type*} [Ring R]

/-- In a ring with the `2`-nil-sum property, every central element that is not a unit is
nilpotent. -/
theorem HasTwoNilSum.isNilpotent_of_mem_center_of_not_isUnit (hR : HasTwoNilSum R) {r : R}
    (hr : r ∈ Subring.center R) (hu : ¬ IsUnit r) : IsNilpotent r :=
  (hasTwoNilSum_iff.mp hR r (by simp [hu])).isNilpotent_of_mem_center hr

/-- In a ring with the `2`-nil-sum property, the Jacobson radical of the center `Subring.center R`
consists entirely of nilpotent elements. -/
theorem HasTwoNilSum.isNilpotent_of_mem_jacobson_center (hR : HasTwoNilSum R)
    {x : Subring.center R} (hx : x ∈ _root_.Ring.jacobson (Subring.center R)) : IsNilpotent x := by
  rcases subsingleton_or_nontrivial R with hSub | hNontriv
  · exact ⟨1, Subsingleton.elim _ _⟩
  · have hcent_nt : Nontrivial (Subring.center R) :=
      ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
    have hnot_unit : ¬ IsUnit x := fun hu ↦
      (_root_.Ring.jacobson_lt_top (Subring.center R)).ne (Ideal.eq_top_of_isUnit_mem _ hx hu)
    have hnot_unit_R : ¬ IsUnit (x : R) := mt isUnit_center_iff.mpr hnot_unit
    obtain ⟨n, hn⟩ := hR.isNilpotent_of_mem_center_of_not_isUnit x.2 hnot_unit_R
    exact ⟨n, Subtype.ext (by simpa using hn)⟩

/-- For a nontrivial ring `R` with the `2`-nil-sum property, the center `Subring.center R` is a
local ring. -/
theorem HasTwoNilSum.isLocalRing_center [Nontrivial R] (hR : HasTwoNilSum R) :
    IsLocalRing (Subring.center R) := by
  have hcent_nt : Nontrivial (Subring.center R) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_
  have ha_nil : IsNilpotent a := by
    obtain ⟨n, hn⟩ :=
      hR.isNilpotent_of_mem_center_of_not_isUnit a.2 (mt isUnit_center_iff.mpr ha)
    exact ⟨n, Subtype.ext (by simpa using hn)⟩
  have hb_nil : IsNilpotent b := by
    obtain ⟨n, hn⟩ :=
      hR.isNilpotent_of_mem_center_of_not_isUnit b.2 (mt isUnit_center_iff.mpr hb)
    exact ⟨n, Subtype.ext (by simpa using hn)⟩
  obtain ⟨k, hk⟩ := (Commute.all a b).isNilpotent_add ha_nil hb_nil
  exact fun hu ↦ zero_ne_one (isUnit_zero_iff.mp (hk ▸ hu.pow k))

/-- Every element of a proper two-sided ideal `I` of a ring `R` with the `2`-nil-sum property is
both central and nilpotent. -/
theorem HasTwoNilSum.mem_center_and_isNilpotent_of_mem_ideal (hR : HasTwoNilSum R)
    {I : Ideal R} [I.IsTwoSided] (hI : I ≠ ⊤) {a : R} (ha : a ∈ I) :
    a ∈ Subring.center R ∧ IsNilpotent a := by
  have haC : a ∈ Subring.center R := by
    by_contra haC
    have h1a : ¬ IsCentralUnit (1 + a) := by
      rw [isCentralUnit_iff]
      rintro ⟨hc1a, _⟩
      apply haC
      have hsub : 1 + a - 1 ∈ Subring.center R := Subring.sub_mem _ hc1a (Subring.one_mem _)
      simpa using hsub
    let π : R →+* R ⧸ I := Ideal.Quotient.mk I
    have hπ : π (1 + a) = 1 := by
      rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr ha, add_zero]
    have hnilgood : IsTwoNilgoodElem (1 : R ⧸ I) :=
      hπ ▸ (hasTwoNilSum_iff.mp hR (1 + a) h1a).map π
    have hsub : Subsingleton (R ⧸ I) :=
      subsingleton_of_isCentralUnit_of_isTwoNilgoodElem isCentralUnit_one hnilgood
    exact hI (Ideal.Quotient.subsingleton_iff.mp hsub)
  have hu : ¬ IsUnit a := fun hu ↦ hI (Ideal.eq_top_of_isUnit_mem I ha hu)
  exact ⟨haC, hR.isNilpotent_of_mem_center_of_not_isUnit haC hu⟩

private theorem asIdeal_ne_top_of_ne_top {I : TwoSidedIdeal R} (hI : I ≠ ⊤) :
    I.asIdeal ≠ ⊤ := by
  intro htop
  apply hI
  ext x
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have h1 : (1 : R) ∈ I := TwoSidedIdeal.mem_asIdeal.mp (htop ▸ Submodule.mem_top)
  simpa using I.mul_mem_left x 1 h1

/-- Every element of a proper `TwoSidedIdeal` of a ring `R` with the `2`-nil-sum property is both
central and nilpotent. -/
theorem HasTwoNilSum.mem_center_and_isNilpotent_of_mem_twoSidedIdeal (hR : HasTwoNilSum R)
    {I : TwoSidedIdeal R} (hI : I ≠ ⊤) {a : R} (ha : a ∈ I) :
    a ∈ Subring.center R ∧ IsNilpotent a :=
  hR.mem_center_and_isNilpotent_of_mem_ideal (asIdeal_ne_top_of_ne_top hI)
    (TwoSidedIdeal.mem_asIdeal.mpr ha)

/-- Every proper two-sided ideal `I` of a ring `R` with the `2`-nil-sum property is contained in
the Jacobson radical `Ring.jacobson R`. -/
theorem HasTwoNilSum.le_jacobson_of_ne_top (hR : HasTwoNilSum R) {I : Ideal R} [I.IsTwoSided]
    (hI : I ≠ ⊤) : I ≤ _root_.Ring.jacobson R := fun _ hx ↦
  TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
    (hR.mem_center_and_isNilpotent_of_mem_ideal hI (I.mul_mem_left y hx)).2

/-- For every proper `I : TwoSidedIdeal R` in a ring with the `2`-nil-sum property, `I.asIdeal` is
contained in `Ring.jacobson R`. -/
theorem HasTwoNilSum.asIdeal_le_jacobson_of_ne_top (hR : HasTwoNilSum R) {I : TwoSidedIdeal R}
    (hI : I ≠ ⊤) : I.asIdeal ≤ _root_.Ring.jacobson R :=
  hR.le_jacobson_of_ne_top (asIdeal_ne_top_of_ne_top hI)

/-- Every proper `I : TwoSidedIdeal R` in a ring with the `2`-nil-sum property is contained in
`(Ring.jacobson R).toTwoSided`. -/
theorem HasTwoNilSum.le_jacobson_toTwoSided_of_ne_top (hR : HasTwoNilSum R) {I : TwoSidedIdeal R}
    (hI : I ≠ ⊤) : I ≤ (_root_.Ring.jacobson R).toTwoSided := fun _ hx ↦
  Ideal.mem_toTwoSided.mpr
    (hR.asIdeal_le_jacobson_of_ne_top hI (TwoSidedIdeal.mem_asIdeal.mpr hx))

/-- In a ring `R` with the `2`-nil-sum property, the Jacobson radical `Ring.jacobson R` is
contained in the center `Subring.center R`. -/
theorem HasTwoNilSum.jacobson_le_center (hR : HasTwoNilSum R) ⦃x : R⦄
    (hx : x ∈ _root_.Ring.jacobson R) : x ∈ Subring.center R := by
  rcases subsingleton_or_nontrivial R with hSub | hNontriv
  · exact Subsingleton.elim x 0 ▸ Subring.zero_mem _
  · exact (hR.mem_center_and_isNilpotent_of_mem_ideal (_root_.Ring.jacobson_lt_top R).ne hx).1

/-- In a ring `R` with the `2`-nil-sum property, every element of `Ring.jacobson R` is
nilpotent. -/
theorem HasTwoNilSum.isNilpotent_of_mem_jacobson (hR : HasTwoNilSum R) ⦃x : R⦄
    (hx : x ∈ _root_.Ring.jacobson R) : IsNilpotent x := by
  rcases subsingleton_or_nontrivial R with hSub | hNontriv
  · exact ⟨1, Subsingleton.elim _ _⟩
  · exact (hR.mem_center_and_isNilpotent_of_mem_ideal (_root_.Ring.jacobson_lt_top R).ne hx).2

/-- Modulo a proper two-sided ideal `I` of a ring `R` with the `2`-nil-sum property, any element
whose residue class in `R ⧸ I` is a central unit is itself a central unit in `R`. -/
theorem HasTwoNilSum.isCentralUnit_of_quotient_mk_of_ne_top (hR : HasTwoNilSum R)
    {I : Ideal R} [I.IsTwoSided] (hI : I ≠ ⊤) {u : R}
    (hu : IsCentralUnit (Ideal.Quotient.mk I u)) : IsCentralUnit u := by
  by_contra hnc
  have hnil : IsTwoNilgoodElem (Ideal.Quotient.mk I u) :=
    (hasTwoNilSum_iff.mp hR u hnc).map (Ideal.Quotient.mk I)
  have hsub : Subsingleton (R ⧸ I) := subsingleton_of_isCentralUnit_of_isTwoNilgoodElem hu hnil
  exact hI (Ideal.Quotient.subsingleton_iff.mp hsub)

/-- For any two-sided ideal `I` of a ring `R` with the `2`-nil-sum property, every central unit of
`R ⧸ I` lifts to a central unit of `R`. -/
theorem HasTwoNilSum.exists_isCentralUnit_quotient_lift (hR : HasTwoNilSum R)
    (I : Ideal R) [I.IsTwoSided] {u : R ⧸ I} (hu : IsCentralUnit u) :
    ∃ v : R, IsCentralUnit v ∧ Ideal.Quotient.mk I v = u := by
  rcases eq_or_ne I ⊤ with rfl | hI
  · have hsub : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact ⟨1, isCentralUnit_one, Subsingleton.elim _ _⟩
  · obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact ⟨v, hR.isCentralUnit_of_quotient_mk_of_ne_top hI hu, rfl⟩

/-- Modulo a proper `I : TwoSidedIdeal R` of a ring `R` with the `2`-nil-sum property, any element
whose residue class in `R ⧸ I` is a central unit is itself a central unit in `R`. -/
theorem HasTwoNilSum.isCentralUnit_of_twoSidedQuotient_mk_of_ne_top (hR : HasTwoNilSum R)
    {I : TwoSidedIdeal R} (hI : I ≠ ⊤) {u : R}
    (hu : IsCentralUnit (TwoSidedIdeal.Quotient.mk I u)) : IsCentralUnit u :=
  hR.isCentralUnit_of_quotient_mk_of_ne_top (asIdeal_ne_top_of_ne_top hI)
    (by rwa [TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk])

/-- For any `I : TwoSidedIdeal R` of a ring `R` with the `2`-nil-sum property, every central unit
of `R ⧸ I` lifts to a central unit of `R`. -/
theorem HasTwoNilSum.exists_isCentralUnit_twoSidedQuotient_lift (hR : HasTwoNilSum R)
    (I : TwoSidedIdeal R) {u : R ⧸ I} (hu : IsCentralUnit u) :
    ∃ v : R, IsCentralUnit v ∧ TwoSidedIdeal.Quotient.mk I v = u := by
  obtain ⟨v, hv, hmk⟩ := hR.exists_isCentralUnit_quotient_lift I.asIdeal hu
  exact ⟨v, hv, by rwa [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]⟩

/-- Every quotient `R ⧸ I` of a ring `R` with the `2`-nil-sum property by a two-sided ideal `I`
inherits the `2`-nil-sum property. -/
theorem HasTwoNilSum.quotient (hR : HasTwoNilSum R) (I : Ideal R) [I.IsTwoSided] :
    HasTwoNilSum (R ⧸ I) := by
  refine hasTwoNilSum_iff.mpr fun u hu ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  have ha : ¬ IsCentralUnit a :=
    mt (fun hc ↦ hc.map_of_surjective Ideal.Quotient.mk_surjective) hu
  exact (hasTwoNilSum_iff.mp hR a ha).map (Ideal.Quotient.mk I)

/-- Every quotient `R ⧸ I` of a ring `R` with the `2`-nil-sum property by `I : TwoSidedIdeal R`
inherits the `2`-nil-sum property. -/
theorem HasTwoNilSum.twoSidedQuotient (hR : HasTwoNilSum R) (I : TwoSidedIdeal R) :
    HasTwoNilSum (R ⧸ I) :=
  hR.quotient I.asIdeal

end BasicProperties

/-! ### The Reduction Theorem -/

section ReductionTheorem

/-- **Reduction Theorem**: a nontrivial ring `R` satisfies the `2`-nil-sum property if and only if
either `R` is a simple ring with the `2`-nil-sum property or `R` is a commutative local ring with
nil Jacobson radical. -/
theorem reduction_hasTwoNilSum_iff {R : Type*} [Ring R] [Nontrivial R] :
    HasTwoNilSum R ↔
      (IsSimpleRing R ∧ HasTwoNilSum R) ∨
        ((∀ a b : R, a * b = b * a) ∧ IsLocalRing R ∧
          ∀ x ∈ _root_.Ring.jacobson R, IsNilpotent x) := by
  refine ⟨fun hR ↦ ?_, ?_⟩
  · by_cases hSimple : IsSimpleRing R
    · exact Or.inl ⟨hSimple, hR⟩
    · refine Or.inr ?_
      have hexJ : ∃ x ∈ _root_.Ring.jacobson R, x ≠ 0 := by
        by_contra! hJ0
        apply hSimple
        refine ⟨⟨fun I ↦ ?_⟩⟩
        by_cases hItop : I = ⊤
        · exact Or.inr hItop
        · refine Or.inl (le_bot_iff.mp fun y hy ↦ (TwoSidedIdeal.mem_bot R).mpr ?_)
          exact hJ0 y (hR.asIdeal_le_jacobson_of_ne_top hItop (TwoSidedIdeal.mem_asIdeal.mpr hy))
      obtain ⟨x, hxJ, hx0⟩ := hexJ
      have hxC : x ∈ Subring.center R := hR.jacobson_le_center hxJ
      let A : Ideal R :=
        { carrier := {r : R | r * x = 0}
          add_mem' := fun {r₁ r₂} hr₁ hr₂ ↦ by
            change (r₁ + r₂) * x = 0
            rw [add_mul, hr₁, hr₂, add_zero]
          zero_mem' := zero_mul x
          smul_mem' := fun s {r} hr ↦ by
            change (s * r) * x = 0
            rw [mul_assoc, hr, mul_zero] }
      have hA_twoSided : A.IsTwoSided :=
        ⟨fun {r} s hr ↦ by
          change (r * s) * x = 0
          rw [mul_assoc, Subring.mem_center_iff.mp hxC s, ← mul_assoc, hr, zero_mul]⟩
      have hA_ne_top : A ≠ ⊤ := by
        intro htop
        have h1 : (1 : R) ∈ A := htop ▸ Submodule.mem_top
        exact hx0 (by simpa [A] using h1)
      have hA_le_J : A ≤ _root_.Ring.jacobson R := hR.le_jacobson_of_ne_top hA_ne_top
      have hcomm_mod_J : ∀ a b : R, a * b - b * a ∈ _root_.Ring.jacobson R := by
        intro a b
        apply hA_le_J
        change (a * b - b * a) * x = 0
        have hbxJ : b * x ∈ _root_.Ring.jacobson R :=
          (_root_.Ring.jacobson R).mul_mem_left b hxJ
        have hbxC : b * x ∈ Subring.center R := hR.jacobson_le_center hbxJ
        have heq : (a * b) * x = (b * a) * x :=
          calc
            (a * b) * x = a * (b * x) := mul_assoc a b x
            _ = (b * x) * a := Subring.mem_center_iff.mp hbxC a
            _ = b * (x * a) := mul_assoc b x a
            _ = b * (a * x) := by rw [← Subring.mem_center_iff.mp hxC a]
            _ = (b * a) * x := (mul_assoc b a x).symm
        rw [sub_mul, heq, sub_self]
      let J : Ideal R := _root_.Ring.jacobson R
      let π : R →+* R ⧸ J := Ideal.Quotient.mk J
      have hQ_comm : ∀ u v : R ⧸ J, u * v = v * u := by
        intro u v
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
        exact sub_eq_zero.mp (by
          rw [← map_mul, ← map_mul, ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (hcomm_mod_J a b))
      have hQ_twoNil : HasTwoNilSum (R ⧸ J) := hR.quotient J
      have hunit_of_notMem_J : ∀ {a : R}, a ∉ J → IsCentralUnit a := by
        intro a haJ
        have hπa_center : π a ∈ Subring.center (R ⧸ J) :=
          Subring.mem_center_iff.mpr fun u ↦ hQ_comm u (π a)
        have hπa_unit : IsUnit (π a) := by
          by_contra hnu
          have hnil_Q : IsNilpotent (π a) :=
            hQ_twoNil.isNilpotent_of_mem_center_of_not_isUnit hπa_center hnu
          apply haJ
          refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ?_
          have hy_nil_Q : IsNilpotent (π (y * a)) := by
            rw [map_mul]
            exact (show Commute (π y) (π a) from hQ_comm (π y) (π a)).isNilpotent_mul_left hnil_Q
          obtain ⟨k, hk⟩ := hy_nil_Q
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
          obtain ⟨m, hm⟩ := hR.isNilpotent_of_mem_jacobson hk
          exact ⟨k * m, by rw [pow_mul, hm]⟩
        exact hR.isCentralUnit_of_quotient_mk_of_ne_top (_root_.Ring.jacobson_lt_top R).ne
          ⟨hπa_center, hπa_unit⟩
      have hall_center : ∀ a : R, a ∈ Subring.center R := fun a ↦ by
        by_cases haJ : a ∈ J
        · exact hR.jacobson_le_center haJ
        · exact (hunit_of_notMem_J haJ).1
      have hcomm : ∀ a b : R, a * b = b * a := fun a b ↦
        Subring.mem_center_iff.mp (hall_center b) a
      have hLocal : IsLocalRing R := by
        refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_
        have haJ : a ∈ J := by
          by_contra haJ; exact ha (hunit_of_notMem_J haJ).2
        have hbJ : b ∈ J := by
          by_contra hbJ; exact hb (hunit_of_notMem_J hbJ).2
        exact fun hab ↦ (_root_.Ring.jacobson_lt_top R).ne
          (Ideal.eq_top_of_isUnit_mem J (J.add_mem haJ hbJ) hab)
      exact ⟨hcomm, hLocal, fun z hz ↦ hR.isNilpotent_of_mem_jacobson hz⟩
  · rintro (⟨_, hR⟩ | ⟨hcomm, hLocal, hNil⟩)
    · exact hR
    · refine hasTwoNilSum_iff.mpr fun a ha ↦ ?_
      have hcenter : a ∈ Subring.center R := Subring.mem_center_iff.mpr fun r ↦ hcomm r a
      have hnu : ¬ IsUnit a := fun hu ↦ ha ⟨hcenter, hu⟩
      have haJ : a ∈ _root_.Ring.jacobson R := by
        refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ ?_
        by_contra hny
        have hy_nu : ¬ IsUnit (-(y * a)) := by
          intro hya
          have hya_pos : IsUnit (y * a) := by simpa using hya.neg
          obtain ⟨u, hu⟩ := hya_pos
          apply hnu
          have h1 : a * (y * ↑u⁻¹) = 1 := by
            calc
              a * (y * ↑u⁻¹) = (a * y) * ↑u⁻¹ := (mul_assoc a y _).symm
              _ = (y * a) * ↑u⁻¹ := by rw [hcomm a y]
              _ = 1 := by rw [← hu, Units.mul_inv]
          exact ⟨⟨a, y * ↑u⁻¹, h1, hcomm (y * ↑u⁻¹) a ▸ h1⟩, rfl⟩
        have hsum : ¬ IsUnit ((1 + y * a) + -(y * a)) := IsLocalRing.nonunits_add hny hy_nu
        simp at hsum
      exact isTwoNilgoodElem_of_isNilpotent (hNil a haJ)

/-- Every ring `R` with the `2`-nil-sum property is either a simple ring or commutative. -/
theorem HasTwoNilSum.isSimpleRing_or_mul_comm {R : Type*} [Ring R] (hR : HasTwoNilSum R) :
    IsSimpleRing R ∨ ∀ a b : R, a * b = b * a := by
  rcases subsingleton_or_nontrivial R with hSub | hNontriv
  · exact Or.inr fun _ _ ↦ Subsingleton.elim _ _
  · exact (reduction_hasTwoNilSum_iff.mp hR).imp And.left And.left

/-- A nontrivial commutative ring `R` satisfies the `2`-nil-sum property if and only if `R` is a
local ring with nil Jacobson radical. -/
theorem hasTwoNilSum_iff_of_commRing {R : Type*} [CommRing R] [Nontrivial R] :
    HasTwoNilSum R ↔ IsLocalRing R ∧ ∀ x ∈ _root_.Ring.jacobson R, IsNilpotent x := by
  refine ⟨fun hR ↦ ⟨?_, fun x hx ↦ hR.isNilpotent_of_mem_jacobson hx⟩,
    fun ⟨hLocal, hNil⟩ ↦ reduction_hasTwoNilSum_iff.mpr (Or.inr ⟨mul_comm, hLocal, hNil⟩)⟩
  refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_
  have ha_nil : IsNilpotent a :=
    hR.isNilpotent_of_mem_center_of_not_isUnit (Subring.mem_center_iff.mpr fun r ↦ mul_comm r a) ha
  have hb_nil : IsNilpotent b :=
    hR.isNilpotent_of_mem_center_of_not_isUnit (Subring.mem_center_iff.mpr fun r ↦ mul_comm r b) hb
  obtain ⟨k, hk⟩ := (Commute.all a b).isNilpotent_add ha_nil hb_nil
  exact fun hu ↦ zero_ne_one (isUnit_zero_iff.mp (hk ▸ hu.pow k))

end ReductionTheorem

/-! ### Idempotent vanishing and commutativity of type `(2, ∞)` -/

section TypeTwoCommutativity

private def oneSubPowCoeff {R : Type*} [Ring R] (y : R) : ℕ → R
  | 0 => 0
  | k + 1 => -1 + oneSubPowCoeff y k - oneSubPowCoeff y k * y

private theorem one_add_mul_oneSubPowCoeff {R : Type*} [Ring R] (y : R) :
    ∀ k : ℕ, 1 + y * oneSubPowCoeff y k = (1 - y) ^ k
  | 0 => by simp [oneSubPowCoeff]
  | k + 1 => by
    rw [pow_succ, ← one_add_mul_oneSubPowCoeff y k]
    simp only [oneSubPowCoeff]
    noncomm_ring

private theorem commute_oneSubPowCoeff {R : Type*} [Ring R] (y : R) :
    ∀ k : ℕ, Commute y (oneSubPowCoeff y k)
  | 0 => Commute.zero_right y
  | k + 1 => by
    simp only [oneSubPowCoeff]
    have hk := commute_oneSubPowCoeff y k
    exact ((Commute.one_right y).neg_right.add_right hk).sub_right (hk.mul_right (Commute.refl y))

private def idempotentNilCoeff {R : Type*} [Ring R] (y : R) : ℕ → R
  | 0 => 0
  | k + 1 => oneSubPowCoeff y (k + 1) + 1 + y * idempotentNilCoeff y k

private theorem commute_idempotentNilCoeff {R : Type*} [Ring R] (y : R) :
    ∀ k : ℕ, Commute y (idempotentNilCoeff y k)
  | 0 => Commute.zero_right y
  | k + 1 => by
    simp only [idempotentNilCoeff]
    exact ((commute_oneSubPowCoeff y (k + 1)).add_right (Commute.one_right y)).add_right
      ((Commute.refl y).mul_right (commute_idempotentNilCoeff y k))

private theorem mul_idempotent_eq_of_sq_eq_zero {R : Type*} [Ring R] {e x y : R}
    (he : IsIdempotentElem e) (hx : x ^ 2 = 0) (hexy : e = x + y) :
    y * e = e * (1 - y) + y ^ 2 := by
  have hex : e - y = x := by rw [hexy]; noncomm_ring
  have hsq : (e - y) * (e - y) = 0 := by rw [hex, ← sq, hx]
  have he2 : e * e = e := he
  calc
    y * e = (e * (1 - y) + y ^ 2) - (e * e - e * y - y * e + y * y) + (e * e - e) := by
      noncomm_ring
    _ = (e * (1 - y) + y ^ 2) - (e - y) * (e - y) + (e * e - e) := by
      have h1 : (e - y) * (e - y) = e * e - e * y - y * e + y * y := by noncomm_ring
      rw [h1]
    _ = e * (1 - y) + y ^ 2 := by rw [hsq, he2, sub_self, sub_zero, add_zero]

private theorem pow_succ_mul_idempotent_formula {R : Type*} [Ring R] {e x y : R}
    (he : IsIdempotentElem e) (hx : x ^ 2 = 0) (hexy : e = x + y) :
    ∀ k : ℕ, y ^ (k + 1) * e =
      e * (1 - y) ^ (k + 1) + y ^ 2 * (1 + y * idempotentNilCoeff y k)
  | 0 => by
    simp only [zero_add, pow_one, idempotentNilCoeff, mul_zero, add_zero, mul_one]
    exact mul_idempotent_eq_of_sq_eq_zero he hx hexy
  | k + 1 => by
    have hye := mul_idempotent_eq_of_sq_eq_zero he hx hexy
    have hk := pow_succ_mul_idempotent_formula he hx hexy k
    have hs := one_add_mul_oneSubPowCoeff y (k + 1)
    calc
      y ^ (k + 2) * e = y * (y ^ (k + 1) * e) := by rw [pow_succ' y (k + 1), mul_assoc]
      _ = (y * e) * (1 - y) ^ (k + 1) + y * (y ^ 2 * (1 + y * idempotentNilCoeff y k)) := by
        rw [hk]; noncomm_ring
      _ = (e * (1 - y) + y ^ 2) * (1 - y) ^ (k + 1) +
            y * (y ^ 2 * (1 + y * idempotentNilCoeff y k)) := by rw [hye]
      _ = e * ((1 - y) * (1 - y) ^ (k + 1)) + y ^ 2 * (1 - y) ^ (k + 1) +
            y ^ 2 * (y * (1 + y * idempotentNilCoeff y k)) := by noncomm_ring
      _ = e * (1 - y) ^ (k + 2) + y ^ 2 * (1 + y * oneSubPowCoeff y (k + 1)) +
            y ^ 2 * (y * (1 + y * idempotentNilCoeff y k)) := by
        rw [← pow_succ' (1 - y) (k + 1), ← hs]
      _ = e * (1 - y) ^ (k + 2) + y ^ 2 * (1 + y * idempotentNilCoeff y (k + 1)) := by
        simp only [idempotentNilCoeff]; noncomm_ring

private theorem mul_idempotent_eq_compress_of_sq_eq_zero_isNilpotent {R : Type*} [Ring R]
    {e x y : R} (he : IsIdempotentElem e) (hx : x ^ 2 = 0) (hy : IsNilpotent y)
    (hexy : e = x + y) : y * e = e * y * e := by
  have ⟨n, hyn⟩ := hy
  have hyn1 : y ^ (n + 1) = 0 := by rw [pow_succ, hyn, zero_mul]
  have hform := pow_succ_mul_idempotent_formula he hx hexy n
  rw [hyn1, zero_mul] at hform
  have h1e : (1 - e) * e = 0 := by
    have he2 : e * e = e := he
    calc (1 - e) * e = e - e * e := by noncomm_ring
      _ = 0 := by rw [he2, sub_self]
  have hkill : ((1 - e) * y ^ 2) * (1 + y * idempotentNilCoeff y n) = 0 := by
    calc
      ((1 - e) * y ^ 2) * (1 + y * idempotentNilCoeff y n) =
          ((1 - e) * e) * (1 - y) ^ (n + 1) +
            (1 - e) * (y ^ 2 * (1 + y * idempotentNilCoeff y n)) := by
        rw [h1e, zero_mul, zero_add, mul_assoc]
      _ = (1 - e) * (e * (1 - y) ^ (n + 1) + y ^ 2 * (1 + y * idempotentNilCoeff y n)) := by
        noncomm_ring
      _ = 0 := by rw [← hform, mul_zero]
  have hunit : IsUnit (1 + y * idempotentNilCoeff y n) :=
    ((commute_idempotentNilCoeff y n).isNilpotent_mul_right hy).isUnit_one_add
  obtain ⟨u, hu⟩ := hunit
  have hy2 : (1 - e) * y ^ 2 = 0 := by
    rw [← hu] at hkill
    calc
      (1 - e) * y ^ 2 = ((1 - e) * y ^ 2 * u) * ↑u⁻¹ := by simp [mul_assoc]
      _ = 0 := by rw [hkill, zero_mul]
  have hye := mul_idempotent_eq_of_sq_eq_zero he hx hexy
  have hdiff : (1 - e) * (y * e) = 0 := by
    calc
      (1 - e) * (y * e) = (1 - e) * (e * (1 - y) + y ^ 2) := by rw [hye]
      _ = ((1 - e) * e) * (1 - y) + (1 - e) * y ^ 2 := by noncomm_ring
      _ = 0 := by rw [h1e, hy2, zero_mul, add_zero]
  calc
    y * e = (1 - e) * (y * e) + e * y * e := by noncomm_ring
    _ = e * y * e := by rw [hdiff, zero_add]

/-- **Ferrero--Puczy\l{}owski--Sidki theorem for square-zero plus nilpotent**: in any ring `R`, if
an idempotent `e` decomposes as `e = x + y` where `x ^ 2 = 0` and `y` is nilpotent, then `e = 0`. -/
theorem eq_zero_of_isIdempotentElem_of_eq_add_sq_eq_zero_isNilpotent {R : Type*} [Ring R]
    {e x y : R} (he : IsIdempotentElem e) (hx : x ^ 2 = 0) (hy : IsNilpotent y)
    (hexy : e = x + y) : e = 0 := by
  have hye : y * e = e * y * e :=
    mul_idempotent_eq_compress_of_sq_eq_zero_isNilpotent he hx hy hexy
  have hey_op : MulOpposite.op y * MulOpposite.op e =
      MulOpposite.op e * MulOpposite.op y * MulOpposite.op e := by
    refine mul_idempotent_eq_compress_of_sq_eq_zero_isNilpotent
      (x := MulOpposite.op x) ?_ ?_ hy.op ?_
    · change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
      rw [← MulOpposite.op_mul, he]
    · rw [← MulOpposite.op_pow, hx, MulOpposite.op_zero]
    · rw [← MulOpposite.op_add, hexy]
  have hey : e * y = e * y * e := by
    have hunop := congrArg MulOpposite.unop hey_op
    simpa [mul_assoc] using hunop
  have hcomm_ey : e * y = y * e := hey.trans hye.symm
  have hcomm_xy : Commute x y := by
    have hex : x = e - y := by rw [hexy]; noncomm_ring
    change x * y = y * x
    rw [hex, sub_mul, mul_sub, hcomm_ey]
  obtain ⟨m, hm⟩ := hcomm_xy.isNilpotent_add ⟨2, hx⟩ hy
  rw [← hexy] at hm
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [pow_zero] at hm
    calc
      e = e * 1 := (mul_one e).symm
      _ = 0 := by rw [hm, mul_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rwa [he.pow_succ_eq k] at hm

/-- In a ring satisfying the `2`-nil-sum property of type `(2, ∞)`, the only idempotents are `0`
and `1`. -/
theorem HasTwoNilSumOfTypeTop.eq_zero_or_eq_one_of_isIdempotentElem {R : Type*} [Ring R]
    (hR : HasTwoNilSumOfTypeTop R 2) {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  by_cases he1 : e = 1
  · exact Or.inr he1
  · refine Or.inl ?_
    have hnc : ¬ IsCentralUnit e := by
      rintro ⟨_, u, hu⟩
      apply he1
      have heu : (u : R) * (e - 1) = 0 := by
        rw [hu, mul_sub, mul_one, he.eq, sub_self]
      have hsub : e - 1 = 0 := by
        calc
          e - 1 = ↑u⁻¹ * ((u : R) * (e - 1)) := by simp
          _ = 0 := by rw [heu, mul_zero]
      exact sub_eq_zero.mp hsub
    obtain ⟨x, y, hx, hy, hexy⟩ := hasTwoNilSumOfTypeTop_iff.mp hR e hnc
    exact eq_zero_of_isIdempotentElem_of_eq_add_sq_eq_zero_isNilpotent he hx hy hexy

private theorem central_isNilpotent_eq_zero_of_isSimpleRing {R : Type*} [Ring R] [Nontrivial R]
    [IsSimpleRing R] {z : R} (hzC : z ∈ Subring.center R) (hzN : IsNilpotent z) : z = 0 := by
  by_contra hz0
  let I : TwoSidedIdeal R :=
    TwoSidedIdeal.mk' {w : R | ∃ r : R, w = r * z}
      ⟨0, (zero_mul z).symm⟩
      (fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ + r₂, by rw [hr₁, hr₂, add_mul]⟩)
      (fun ⟨r, hr⟩ ↦ ⟨-r, by rw [hr, neg_mul]⟩)
      (fun {a _} ⟨r, hr⟩ ↦ ⟨a * r, by rw [hr, mul_assoc]⟩)
      (fun {_ b} ⟨r, hr⟩ ↦
        ⟨r * b, by rw [hr, mul_assoc, ← Subring.mem_center_iff.mp hzC b, ← mul_assoc]⟩)
  have hmem (w : R) : w ∈ I ↔ ∃ r : R, w = r * z :=
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ w
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    have hzI : z ∈ I := (hmem z).mpr ⟨1, (one_mul z).symm⟩
    rw [hbot, TwoSidedIdeal.mem_bot] at hzI
    exact hz0 hzI
  have hI_top : I = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top I).resolve_left hI_ne_bot
  obtain ⟨r, hr⟩ := (hmem 1).mp (hI_top ▸ trivial)
  have hcomm : Commute r z := Subring.mem_center_iff.mp hzC r
  obtain ⟨k, hk⟩ := hcomm.isNilpotent_mul_left hzN
  rw [← hr, one_pow] at hk
  exact one_ne_zero hk

private theorem exists_ne_zero_sq_eq_zero_of_pow_eq_zero {R : Type*} [Ring R] [Nontrivial R] :
    ∀ {n : ℕ} {w : R}, w ≠ 0 → w ^ n = 0 → ∃ x : R, x ≠ 0 ∧ x ^ 2 = 0
  | 0, _, _, hwn => by simp at hwn
  | 1, _, hw0, hwn => absurd (by simpa using hwn) hw0
  | n + 2, w, hw0, hwn => by
    by_cases hw2 : w ^ 2 = 0
    · exact ⟨w, hw0, hw2⟩
    · have hpow : (w ^ 2) ^ (n + 1) = 0 := by
        rw [← pow_mul]
        exact pow_eq_zero_of_le (by omega) hwn
      exact exists_ne_zero_sq_eq_zero_of_pow_eq_zero hw2 hpow

private theorem sq_zero_sandwich_odd {R : Type*} [Ring R] {x y : R} (hx : x ^ 2 = 0)
    (hy : y ^ 2 = 0) : ∀ j : ℕ, x * (x + y) ^ (2 * j + 1) * y = 0
  | 0 => by
    have hx2 : x * x = 0 := by simpa [sq] using hx
    have hy2 : y * y = 0 := by simpa [sq] using hy
    calc
      x * (x + y) ^ 1 * y = (x * x) * y + x * (y * y) := by rw [pow_one]; noncomm_ring
      _ = 0 := by rw [hx2, hy2, zero_mul, mul_zero, add_zero]
  | j + 1 => by
    have hx2 : x * x = 0 := by simpa [sq] using hx
    have hy2 : y * y = 0 := by simpa [sq] using hy
    have hstep : x * (x + y) ^ 2 = (x * y) * x := by
      calc
        x * (x + y) ^ 2 = (x * x) * x + (x * x) * y + (x * y) * x + x * (y * y) := by noncomm_ring
        _ = (x * y) * x := by rw [hx2, hy2]; noncomm_ring
    calc
      x * (x + y) ^ (2 * (j + 1) + 1) * y
        = (x * (x + y) ^ 2) * (x + y) ^ (2 * j + 1) * y := by
          rw [show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by omega, pow_add]
          noncomm_ring
      _ = (x * y) * (x * (x + y) ^ (2 * j + 1) * y) := by rw [hstep]; noncomm_ring
      _ = 0 := by rw [sq_zero_sandwich_odd hx hy j, mul_zero]

private theorem sq_zero_sandwich_even {R : Type*} [Ring R] {x y : R} (hx : x ^ 2 = 0)
    (hy : y ^ 2 = 0) :
    ∀ j : ℕ, x * (x + y) ^ (2 * j + 2) * y = (x * y) ^ j * (x * y) ^ 2
  | 0 => by
    have hx2 : x * x = 0 := by simpa [sq] using hx
    have hy2 : y * y = 0 := by simpa [sq] using hy
    calc
      x * (x + y) ^ 2 * y =
          (x * x) * x * y + (x * x) * (y * y) + (x * y) * (x * y) + x * (y * y) * y := by
        noncomm_ring
      _ = (x * y) ^ 0 * (x * y) ^ 2 := by rw [hx2, hy2]; noncomm_ring
  | j + 1 => by
    have hx2 : x * x = 0 := by simpa [sq] using hx
    have hy2 : y * y = 0 := by simpa [sq] using hy
    have hstep : x * (x + y) ^ 2 = (x * y) * x := by
      calc
        x * (x + y) ^ 2 = (x * x) * x + (x * x) * y + (x * y) * x + x * (y * y) := by noncomm_ring
        _ = (x * y) * x := by rw [hx2, hy2]; noncomm_ring
    calc
      x * (x + y) ^ (2 * (j + 1) + 2) * y
        = (x * (x + y) ^ 2) * (x + y) ^ (2 * j + 2) * y := by
          rw [show 2 * (j + 1) + 2 = 2 + (2 * j + 2) by omega, pow_add]
          noncomm_ring
      _ = (x * y) * (x * (x + y) ^ (2 * j + 2) * y) := by rw [hstep]; noncomm_ring
      _ = (x * y) * ((x * y) ^ j * (x * y) ^ 2) := by rw [sq_zero_sandwich_even hx hy j]
      _ = (x * y) ^ (j + 1) * (x * y) ^ 2 := by rw [← mul_assoc, ← pow_succ' (x * y) j]

private theorem sq_zero_sandwich_pow_succ {R : Type*} [Ring R] {x y : R} (hx : x ^ 2 = 0)
    (hy : y ^ 2 = 0) (d : ℕ) :
    (x * y = 0 → x * (x + y) ^ (d + 1) = 0) ∧
      ∃ a : R, Commute a (x * y) ∧ x * (x + y) ^ (d + 1) * y = a * (x * y) ^ 2 := by
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · have hx2 : x * x = 0 := by simpa [sq] using hx
    have hxu : x * (x + y) = x * y := by
      calc x * (x + y) = x * x + x * y := mul_add x x y
        _ = x * y := by rw [hx2, zero_add]
    rw [pow_succ' (x + y) d, ← mul_assoc, hxu, hxy, zero_mul]
  · rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨0, Commute.zero_left (x * y), ?_⟩
      rw [zero_mul, show j + j + 1 = 2 * j + 1 by omega]
      exact sq_zero_sandwich_odd hx hy j
    · refine ⟨(x * y) ^ j, Commute.pow_left (Commute.refl (x * y)) j, ?_⟩
      rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega]
      exact sq_zero_sandwich_even hx hy j

private theorem sq_zero_one_sub_pow_sandwich {R : Type*} [Ring R] {x y : R} (hx : x ^ 2 = 0)
    (hy : y ^ 2 = 0) :
    ∀ (n d : ℕ),
      (x * y = 0 → x * ((1 - (1 - (x + y)) ^ n) * (x + y) ^ d) = 0) ∧
        ∃ a : R, Commute a (x * y) ∧
          x * ((1 - (1 - (x + y)) ^ n) * (x + y) ^ d) * y = a * (x * y) ^ 2
  | 0, d => ⟨fun _ ↦ by simp, ⟨0, Commute.zero_left _, by simp⟩⟩
  | n + 1, d => by
    let u := x + y
    have hdecomp :
        (1 - (1 - u) ^ (n + 1)) * u ^ d =
          (1 - (1 - u) ^ n) * u ^ d + u ^ (d + 1) - (1 - (1 - u) ^ n) * u ^ (d + 1) := by
      rw [pow_succ (1 - u) n, pow_succ' u d]
      noncomm_ring
    obtain ⟨hz₁, a₁, hc₁, ha₁⟩ := sq_zero_one_sub_pow_sandwich hx hy n d
    obtain ⟨hz₂, a₂, hc₂, ha₂⟩ := sq_zero_sandwich_pow_succ hx hy d
    obtain ⟨hz₃, a₃, hc₃, ha₃⟩ := sq_zero_one_sub_pow_sandwich hx hy n (d + 1)
    refine ⟨fun hxy ↦ ?_, ⟨a₁ + a₂ - a₃, (hc₁.add_left hc₂).sub_left hc₃, ?_⟩⟩
    · change x * ((1 - (1 - u) ^ (n + 1)) * u ^ d) = 0
      rw [hdecomp, mul_sub, mul_add, hz₁ hxy, hz₂ hxy, hz₃ hxy, add_zero, sub_self]
    · change x * ((1 - (1 - u) ^ (n + 1)) * u ^ d) * y = (a₁ + a₂ - a₃) * (x * y) ^ 2
      calc
        x * ((1 - (1 - u) ^ (n + 1)) * u ^ d) * y =
            x * ((1 - (1 - u) ^ n) * u ^ d) * y + x * u ^ (d + 1) * y -
              x * ((1 - (1 - u) ^ n) * u ^ (d + 1)) * y := by
          rw [hdecomp]; noncomm_ring
        _ = (a₁ + a₂ - a₃) * (x * y) ^ 2 := by
          rw [ha₁, ha₂, ha₃]; noncomm_ring

/-- Every ring satisfying the `2`-nil-sum property of type `(2, ∞)` is commutative. -/
theorem mul_comm_of_hasTwoNilSumOfTypeTop_two {R : Type*} [Ring R]
    (hR : HasTwoNilSumOfTypeTop R 2) (a b : R) : a * b = b * a := by
  rcases subsingleton_or_nontrivial R with hSub | hNontriv
  · exact Subsingleton.elim _ _
  · by_contra hnc_ab
    have hnot_comm : ¬ ∀ c d : R, c * d = d * c := fun h ↦ hnc_ab (h a b)
    have hSimple : IsSimpleRing R :=
      (hR.hasTwoNilSum.isSimpleRing_or_mul_comm).resolve_right hnot_comm
    have hex_nil : ∃ w : R, w ≠ 0 ∧ IsNilpotent w := by
      by_contra! hred_all
      have hRed : IsReduced R := ⟨fun w hw ↦ by_contra fun hw0 ↦ hred_all w hw0 hw⟩
      have hF : IsField R := hasTwoNilSum_iff_isField_of_isReduced.mp hR.hasTwoNilSum
      exact hnot_comm hF.mul_comm
    obtain ⟨w, hw0, n_w, hwn⟩ := hex_nil
    obtain ⟨x, hx0, hx2⟩ := exists_ne_zero_sq_eq_zero_of_pow_eq_zero hw0 hwn
    have hx_not_center : x ∉ Subring.center R := fun hxC ↦
      hx0 (central_isNilpotent_eq_zero_of_isSimpleRing hxC ⟨2, hx2⟩)
    have h1x_nc : ¬ IsCentralUnit (1 - x) := by
      rw [isCentralUnit_iff]
      rintro ⟨hc1x, _⟩
      apply hx_not_center
      have hsub : 1 - (1 - x) ∈ Subring.center R := Subring.sub_mem _ (Subring.one_mem _) hc1x
      simpa using hsub
    obtain ⟨y, z, hy2, ⟨n, hzn⟩, h1x⟩ := hasTwoNilSumOfTypeTop_iff.mp hR (1 - x) h1x_nc
    have hz_eq : 1 - (x + y) = z := by
      calc 1 - (x + y) = (1 - x) - y := by noncomm_ring
        _ = z := by rw [h1x]; noncomm_ring
    have hu_pow : (1 - (x + y)) ^ n = 0 := by rwa [hz_eq]
    obtain ⟨hx_of_xy, a₀, hc_a₀, hxy_eq⟩ := sq_zero_one_sub_pow_sandwich hx2 hy2 n 0
    rw [hu_pow, sub_zero, pow_zero, mul_one, mul_one] at hx_of_xy hxy_eq
    let e : R := a₀ * (x * y)
    have he_idem : IsIdempotentElem e := by
      change (a₀ * (x * y)) * (a₀ * (x * y)) = a₀ * (x * y)
      calc
        (a₀ * (x * y)) * (a₀ * (x * y)) = a₀ * ((x * y) * a₀) * (x * y) := by noncomm_ring
        _ = a₀ * (a₀ * (x * y)) * (x * y) := by rw [hc_a₀.symm.eq]
        _ = a₀ * (a₀ * (x * y) ^ 2) := by noncomm_ring
        _ = a₀ * (x * y) := by rw [← hxy_eq]
    have he_ne_one : e ≠ 1 := by
      intro he1
      have hxya : (x * y) * a₀ = 1 := hc_a₀.symm.eq.trans he1
      have hx_eq : x = 0 := by
        calc
          x = x * ((x * y) * a₀) := by rw [hxya, mul_one]
          _ = x ^ 2 * (y * a₀) := by noncomm_ring
          _ = 0 := by rw [hx2, zero_mul]
      exact hx0 hx_eq
    have he0 : e = 0 :=
      (hR.eq_zero_or_eq_one_of_isIdempotentElem he_idem).resolve_right he_ne_one
    have hxy0 : x * y = 0 := by
      calc
        x * y = a₀ * (x * y) ^ 2 := hxy_eq
        _ = e * (x * y) := by dsimp [e]; noncomm_ring
        _ = 0 := by rw [he0, zero_mul]
    exact hx0 (hx_of_xy hxy0)

/-- Standing-hypothesis non-vacuity witness for Proposition 2.3 (``): `ZMod 4` is
a nontrivial non-field ring satisfying `HasTwoNilSumOfTypeTop (ZMod 4) 2` and commutativity. -/
theorem nonvacuous_mul_comm_of_hasTwoNilSumOfTypeTop_two :
    Nontrivial (ZMod 4) ∧ HasTwoNilSumOfTypeTop (ZMod 4) 2 ∧ ∀ a b : ZMod 4, a * b = b * a :=
  ⟨⟨⟨0, 1, by decide⟩⟩, hasTwoNilSumOfTypeTop_two_zmod_four, mul_comm⟩

end TypeTwoCommutativity

end Papers.arxiv_2101_05449
