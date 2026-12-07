module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bauer, "Instance reducibility and
   Weihrauch degrees", arXiv:2106.01734 (v5), https://arxiv.org/abs/2106.01734, DOI:
   https://doi.org/10.46298/lmcs-18(3:20)2022. Original paper copyright (c) 2022 Andrej Bauer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.CompleteBooleanAlgebra
public import Papers.arxiv_2106_01734.Defs

/-!
# Lattice, Heyting Implication, and Frame Structure of Instance Degrees

This file formalizes Section 2.3 of Andrej Bauer,
*Instance reducibility and Weihrauch degrees* (`arXiv:2106.01734v5`).

We construct explicit predicate-level bottom (`ibot`), top (`itop`), binary supremum (`isup`),
binary infimum (`iinf`), Heyting implication (`iimply`), set-indexed supremum (`iSupPred`), and
choice-free set-indexed infimum (`iInfPred`) operations on `InstancePred.{u}`, establish binary
distributivity, Frobenius frame distributivity, and surjective reindexing invariance, and lift
these operations to equip `InstanceDegree.{u}` with a canonical `Order.Frame` structure (hence a
complete lattice, Heyting algebra, bounded distributive lattice, and nontriviality `⊥ < ⊤`). Every
declaration in this module holds under standard Lean axioms and avoids `Classical.choice`.

## Main declarations

* `InstancePred.ibot`, `InstancePred.itop`, `InstancePred.itop_le_iff_exists_not`,
  `InstancePred.equiv_itop_iff_exists_not`:
  Bottom and top bundled predicates and the counterexample characterization of `itop`.
* `InstancePred.isup`, `InstancePred.iinf`, `InstancePred.isup_iinf_distrib_right`,
  `InstancePred.iinf_isup_distrib_right`:
  Binary suprema and infima on disjoint unions and products, together with mutual distributivity.
* `InstancePred.iimply`, `InstancePred.iinf_le_iff_le_iimply`:
  Heyting implication on `InstancePred.{u}` and its residuation law.
* `InstancePred.iSupPred`, `InstancePred.iInfPred`, `InstancePred.iinf_iSupPred_equiv`,
  `InstancePred.iSupPred_reindex_equiv`, `InstancePred.iInfPred_reindex_equiv`:
  Set-indexed suprema and choice-free inhabited-subset infima, Frobenius distributivity, and
  surjective reindexing equivalences.
* `InstanceDegree.instFrame`, `InstanceDegree.bot_lt_top_instanceDegree`,
  `InstanceDegree.instNontrivial`:
  Canonical `Order.Frame` structure on `InstanceDegree.{u}`, `@[simp]` quotient bridges, and strict
  separation `⊥ < ⊤`.

## Source correspondence

* Section 2.3 (`reducibility.tex`, ``):
  - Proposition 2.3 (``): `InstancePred.ibot`, `InstancePred.itop`,
    `InstancePred.itop_le_iff_exists_not`, `InstancePred.equiv_itop_iff_exists_not`,
    `InstancePred.isup`, `InstancePred.iinf`, `InstancePred.isup_iinf_distrib_right`,
    `InstancePred.iinf_isup_distrib_right`.
  - Proposition 2.4 (Heyting algebra, line 191): `InstancePred.iimply`,
    `InstancePred.iinf_le_iff_le_iimply`, `InstancePred.iimply_iinf_le`.
  - Proposition 2.5 (``): `InstancePred.iSupPred`,
    `InstancePred.le_iSupPred`, `InstancePred.iSupPred_le`, `InstancePred.iSupPred_le_iff`.
  - Proposition 2.6 (``, ``): `InstancePred.iInfPred`,
    `InstancePred.iInfPred_le`, `InstancePred.le_iInfPred`, `InstancePred.le_iInfPred_iff`,
    `InstancePred.iinf_iSupPred_equiv`, `InstancePred.iSupPred_reindex_equiv`,
    `InstancePred.iInfPred_reindex_equiv`, `InstanceDegree.instFrame`,
    `InstanceDegree.mk_iSupPred`, `InstanceDegree.mk_iInfPred`,
    `InstanceDegree.bot_lt_top_instanceDegree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_01734

universe u

/-! ### Explicit lattice, Heyting implication, and frame operations on predicates -/

namespace InstancePred

/-- Empty predicate on the empty type `PEmpty.{u + 1}`, representing the bottom instance degree. -/
@[expose]
def ibot : InstancePred.{u} := ⟨PEmpty.{u + 1}, PEmpty.elim⟩

theorem ibot_def : ibot.{u} = ⟨PEmpty.{u + 1}, PEmpty.elim⟩ := rfl
@[simp, grind =] theorem ibot_carrier : ibot.{u}.carrier = PEmpty.{u + 1} := rfl

/-- `ibot` is instance reducible to every bundled predicate. -/
theorem ibot_le (P : InstancePred.{u}) : ibot ≤ P := fun x ↦ PEmpty.elim x

/-- Empty predicate `False` on the unit type `PUnit.{u + 1}`, representing the top instance
degree. -/
@[expose]
def itop : InstancePred.{u} := ⟨PUnit.{u + 1}, fun _ ↦ False⟩

theorem itop_def : itop.{u} = ⟨PUnit.{u + 1}, fun _ ↦ False⟩ := rfl
@[simp, grind =] theorem itop_carrier : itop.{u}.carrier = PUnit.{u + 1} := rfl
@[simp, grind =] theorem itop_apply (x : PUnit.{u + 1}) : itop.{u} x = False := rfl

/-- Every bundled predicate is instance reducible to `itop`. -/
theorem le_itop (P : InstancePred.{u}) : P ≤ itop := fun _ ↦ ⟨PUnit.unit, False.elim⟩

/-- Counterexample characterization of the top degree: `itop ≤ P` iff `P` admits a counterexample
`a : P.carrier` with `¬ P a`. -/
theorem itop_le_iff_exists_not {P : InstancePred.{u}} : itop ≤ P ↔ ∃ a : P.carrier, ¬ P a :=
  ⟨fun h ↦ h PUnit.unit, fun ⟨a, ha⟩ _ ↦ ⟨a, ha⟩⟩

/-- A predicate is instance-equivalent to `itop` iff it admits a counterexample. -/
theorem equiv_itop_iff_exists_not {P : InstancePred.{u}} :
    P.InstanceEquiv itop ↔ ∃ a : P.carrier, ¬ P a :=
  ⟨fun h ↦ itop_le_iff_exists_not.mp h.2, fun h ↦ ⟨le_itop P, itop_le_iff_exists_not.mpr h⟩⟩

/-- Binary supremum `P ⊔ Q` of bundled predicates on the disjoint union `P.carrier ⊕ Q.carrier`. -/
@[expose]
def isup (P Q : InstancePred.{u}) : InstancePred.{u} :=
  ⟨P.carrier ⊕ Q.carrier, Sum.elim P.pred Q.pred⟩

theorem isup_def (P Q : InstancePred.{u}) :
    P.isup Q = ⟨P.carrier ⊕ Q.carrier, Sum.elim P.pred Q.pred⟩ := rfl

@[simp, grind =] theorem isup_carrier (P Q : InstancePred.{u}) :
    (P.isup Q).carrier = (P.carrier ⊕ Q.carrier) := rfl

@[simp, grind =] theorem isup_apply_inl (P Q : InstancePred.{u}) (x : P.carrier) :
    (P.isup Q) (Sum.inl x) = P x := rfl

@[simp, grind =] theorem isup_apply_inr (P Q : InstancePred.{u}) (y : Q.carrier) :
    (P.isup Q) (Sum.inr y) = Q y := rfl

theorem isup_apply (P Q : InstancePred.{u}) (z : P.carrier ⊕ Q.carrier) :
    (P.isup Q) z = Sum.elim P.pred Q.pred z := rfl

/-- Left canonical inclusion witnesses `P ≤ P.isup Q`. -/
theorem witnesses_isup_left (P Q : InstancePred.{u}) : P.Witnesses (P.isup Q) Sum.inl :=
  fun _ ↦ _root_.id

/-- Right canonical inclusion witnesses `Q ≤ P.isup Q`. -/
theorem witnesses_isup_right (P Q : InstancePred.{u}) : Q.Witnesses (P.isup Q) Sum.inr :=
  fun _ ↦ _root_.id

/-- Left upper-bound law for `isup`. -/
theorem le_isup_left (P Q : InstancePred.{u}) : P ≤ P.isup Q := (witnesses_isup_left P Q).le

/-- Right upper-bound law for `isup`. -/
theorem le_isup_right (P Q : InstancePred.{u}) : Q ≤ P.isup Q := (witnesses_isup_right P Q).le

/-- Least-upper-bound elimination rule for `isup`. -/
theorem isup_le {P Q R : InstancePred.{u}} (hPR : P ≤ R) (hQR : Q ≤ R) : P.isup Q ≤ R
  | Sum.inl x => hPR x
  | Sum.inr y => hQR y

/-- Universal property of `isup`. -/
theorem isup_le_iff {P Q R : InstancePred.{u}} : P.isup Q ≤ R ↔ P ≤ R ∧ Q ≤ R :=
  ⟨fun h ↦ ⟨(le_isup_left P Q).trans h, (le_isup_right P Q).trans h⟩,
    fun ⟨hPR, hQR⟩ ↦ isup_le hPR hQR⟩

/-- Binary infimum `P ⊓ Q` of bundled predicates on `P.carrier × Q.carrier` with disjunction
`(x, y) ↦ P x ∨ Q y`. -/
@[expose]
def iinf (P Q : InstancePred.{u}) : InstancePred.{u} :=
  ⟨P.carrier × Q.carrier, fun z ↦ P z.1 ∨ Q z.2⟩

theorem iinf_def (P Q : InstancePred.{u}) :
    P.iinf Q = ⟨P.carrier × Q.carrier, fun z ↦ P z.1 ∨ Q z.2⟩ := rfl

@[simp, grind =] theorem iinf_carrier (P Q : InstancePred.{u}) :
    (P.iinf Q).carrier = (P.carrier × Q.carrier) := rfl

@[simp, grind =] theorem iinf_apply (P Q : InstancePred.{u}) (z : P.carrier × Q.carrier) :
    (P.iinf Q) z ↔ P z.1 ∨ Q z.2 := Iff.rfl

/-- First projection witnesses `P.iinf Q ≤ P`. -/
theorem witnesses_iinf_left (P Q : InstancePred.{u}) : (P.iinf Q).Witnesses P Prod.fst :=
  fun _ ↦ Or.inl

/-- Second projection witnesses `P.iinf Q ≤ Q`. -/
theorem witnesses_iinf_right (P Q : InstancePred.{u}) : (P.iinf Q).Witnesses Q Prod.snd :=
  fun _ ↦ Or.inr

/-- Left lower-bound law for `iinf`. -/
theorem iinf_le_left (P Q : InstancePred.{u}) : P.iinf Q ≤ P := (witnesses_iinf_left P Q).le

/-- Right lower-bound law for `iinf`. -/
theorem iinf_le_right (P Q : InstancePred.{u}) : P.iinf Q ≤ Q := (witnesses_iinf_right P Q).le

/-- Greatest-lower-bound introduction rule for `iinf`. -/
theorem le_iinf {P Q R : InstancePred.{u}} (hRP : R ≤ P) (hRQ : R ≤ Q) : R ≤ P.iinf Q :=
  fun z ↦ let ⟨x, hx⟩ := hRP z; let ⟨y, hy⟩ := hRQ z; ⟨(x, y), fun h ↦ h.elim hx hy⟩

/-- Universal property of `iinf`. -/
theorem le_iinf_iff {P Q R : InstancePred.{u}} : R ≤ P.iinf Q ↔ R ≤ P ∧ R ≤ Q :=
  ⟨fun h ↦ ⟨h.trans (iinf_le_left P Q), h.trans (iinf_le_right P Q)⟩,
    fun ⟨hRP, hRQ⟩ ↦ le_iinf hRP hRQ⟩

/-- Distributivity of `iinf` over `isup`:
`((P.isup Q).iinf R)` is instance-equivalent to `(P.iinf R).isup (Q.iinf R)`. -/
theorem isup_iinf_distrib_right (P Q R : InstancePred.{u}) :
    ((P.isup Q).iinf R).InstanceEquiv ((P.iinf R).isup (Q.iinf R)) :=
  ⟨fun | ⟨Sum.inl x, z⟩ => ⟨Sum.inl (x, z), _root_.id⟩
       | ⟨Sum.inr y, z⟩ => ⟨Sum.inr (y, z), _root_.id⟩,
   fun | Sum.inl ⟨x, z⟩ => ⟨(Sum.inl x, z), _root_.id⟩
       | Sum.inr ⟨y, z⟩ => ⟨(Sum.inr y, z), _root_.id⟩⟩

/-- Distributivity of `isup` over `iinf`:
`((P.iinf Q).isup R)` is instance-equivalent to `(P.isup R).iinf (Q.isup R)`. -/
theorem iinf_isup_distrib_right (P Q R : InstancePred.{u}) :
    ((P.iinf Q).isup R).InstanceEquiv ((P.isup R).iinf (Q.isup R)) := by
  refine ⟨le_iinf
    (isup_le ((iinf_le_left P Q).trans (le_isup_left P R)) (le_isup_right P R))
    (isup_le ((iinf_le_right P Q).trans (le_isup_left Q R)) (le_isup_right Q R)), ?_⟩
  rintro ⟨x | z, y | w⟩
  · exact ⟨Sum.inl (x, y), _root_.id⟩
  · exact ⟨Sum.inr w, Or.inr⟩
  · exact ⟨Sum.inr z, Or.inl⟩
  · exact ⟨Sum.inr z, Or.inl⟩

/-- Heyting implication `P ⇨ Q` of bundled predicates on
`ULift.{u} { p : Prop // ∀ x : P.carrier, ∃ y : Q.carrier, Q y → P x ∨ p }`. -/
@[expose]
def iimply (P Q : InstancePred.{u}) : InstancePred.{u} :=
  ⟨ULift.{u} { p : Prop // ∀ x : P.carrier, ∃ y : Q.carrier, Q y → P x ∨ p }, fun p ↦ p.down.1⟩

theorem iimply_def (P Q : InstancePred.{u}) :
    P.iimply Q =
      ⟨ULift.{u} { p : Prop // ∀ x : P.carrier, ∃ y : Q.carrier, Q y → P x ∨ p },
        fun p ↦ p.down.1⟩ := rfl

@[simp, grind =] theorem iimply_carrier (P Q : InstancePred.{u}) :
    (P.iimply Q).carrier =
      ULift.{u} { p : Prop // ∀ x : P.carrier, ∃ y : Q.carrier, Q y → P x ∨ p } := rfl

@[simp, grind =] theorem iimply_apply (P Q : InstancePred.{u})
    (p : ULift.{u} { p : Prop // ∀ x : P.carrier, ∃ y : Q.carrier, Q y → P x ∨ p }) :
    (P.iimply Q) p = p.down.1 := rfl

/-- Heyting residuation law: `R.iinf P ≤ Q ↔ R ≤ P.iimply Q`. -/
theorem iinf_le_iff_le_iimply {P Q R : InstancePred.{u}} : R.iinf P ≤ Q ↔ R ≤ P.iimply Q := by
  constructor
  · intro h z
    refine ⟨⟨⟨R z, fun x ↦ ?_⟩⟩, _root_.id⟩
    obtain ⟨y, hy⟩ := h (z, x)
    exact ⟨y, fun hQy ↦ (hy hQy).symm⟩
  · rintro h ⟨z, x⟩
    obtain ⟨⟨⟨p, hp⟩⟩, hpz⟩ := h z
    obtain ⟨y, hy⟩ := hp x
    exact ⟨y, fun hQy ↦ (hy hQy).elim Or.inr (fun hp' ↦ Or.inl (hpz hp'))⟩

/-- Evaluation (modus ponens) law `(P.iimply Q).iinf P ≤ Q`. -/
theorem iimply_iinf_le (P Q : InstancePred.{u}) : (P.iimply Q).iinf P ≤ Q :=
  iinf_le_iff_le_iimply.mpr le_rfl

/-- Indexed supremum `⨆ i, P i` of a `Type u`-indexed family of bundled predicates on the sigma
type `Σ i : I, (P i).carrier`. -/
@[expose]
def iSupPred {I : Type u} (P : I → InstancePred.{u}) : InstancePred.{u} :=
  ⟨Σ i : I, (P i).carrier, fun u ↦ P u.1 u.2⟩

theorem iSupPred_def {I : Type u} (P : I → InstancePred.{u}) :
    iSupPred P = ⟨Σ i : I, (P i).carrier, fun u ↦ P u.1 u.2⟩ := rfl

@[simp, grind =] theorem iSupPred_carrier {I : Type u} (P : I → InstancePred.{u}) :
    (iSupPred P).carrier = (Σ i : I, (P i).carrier) := rfl

@[simp, grind =] theorem iSupPred_apply {I : Type u} (P : I → InstancePred.{u})
    (u : Σ i : I, (P i).carrier) : (iSupPred P) u = P u.1 u.2 := rfl

/-- Existential coproduct-inclusion characterization of `iSupPred`. -/
theorem iSupPred_apply_iff_exists {I : Type u} (P : I → InstancePred.{u})
    (u : Σ i : I, (P i).carrier) :
    (iSupPred P) u ↔ ∃ (i : I) (x : (P i).carrier), u = ⟨i, x⟩ ∧ P i x :=
  ⟨fun h ↦ ⟨u.1, u.2, rfl, h⟩, fun ⟨_, _, hu, h⟩ ↦ hu ▸ h⟩

/-- The `i`-th sigma inclusion witnesses `P i ≤ iSupPred P`. -/
theorem witnesses_iSupPred {I : Type u} (P : I → InstancePred.{u}) (i : I) :
    (P i).Witnesses (iSupPred P) (fun x ↦ ⟨i, x⟩) := fun _ ↦ _root_.id

/-- Upper-bound law `P i ≤ iSupPred P` for indexed suprema. -/
theorem le_iSupPred {I : Type u} (P : I → InstancePred.{u}) (i : I) : P i ≤ iSupPred P :=
  (witnesses_iSupPred P i).le

/-- Least-upper-bound elimination rule for `iSupPred`. -/
theorem iSupPred_le {I : Type u} {P : I → InstancePred.{u}} {Q : InstancePred.{u}}
    (h : ∀ i : I, P i ≤ Q) : iSupPred P ≤ Q := fun ⟨i, x⟩ ↦ h i x

/-- Universal property of `iSupPred`. -/
theorem iSupPred_le_iff {I : Type u} {P : I → InstancePred.{u}} {Q : InstancePred.{u}} :
    iSupPred P ≤ Q ↔ ∀ i : I, P i ≤ Q :=
  ⟨fun h i ↦ (le_iSupPred P i).trans h, iSupPred_le⟩

/-- Indexed infimum `⨅ i, P i` of a `Type u`-indexed family of bundled predicates on the product
`∀ i : I, { S : Set (P i).carrier // S.Nonempty }` of inhabited subsets, avoiding any choice
principle. -/
@[expose]
def iInfPred {I : Type u} (P : I → InstancePred.{u}) : InstancePred.{u} :=
  ⟨∀ i : I, { S : Set (P i).carrier // S.Nonempty }, fun f ↦ ∃ i : I, ∃ x ∈ (f i).1, P i x⟩

theorem iInfPred_def {I : Type u} (P : I → InstancePred.{u}) :
    iInfPred P =
      ⟨∀ i : I, { S : Set (P i).carrier // S.Nonempty },
        fun f ↦ ∃ i : I, ∃ x ∈ (f i).1, P i x⟩ := rfl

@[simp, grind =] theorem iInfPred_carrier {I : Type u} (P : I → InstancePred.{u}) :
    (iInfPred P).carrier = ∀ i : I, { S : Set (P i).carrier // S.Nonempty } := rfl

@[simp, grind =] theorem iInfPred_apply {I : Type u} (P : I → InstancePred.{u})
    (f : ∀ i : I, { S : Set (P i).carrier // S.Nonempty }) :
    (iInfPred P) f ↔ ∃ i : I, ∃ x ∈ (f i).1, P i x := Iff.rfl

/-- Lower-bound law `iInfPred P ≤ P j` for indexed infima. -/
theorem iInfPred_le {I : Type u} (P : I → InstancePred.{u}) (j : I) : iInfPred P ≤ P j :=
  fun f ↦ let ⟨x, hx⟩ := (f j).2; ⟨x, fun hPx ↦ ⟨j, x, hx, hPx⟩⟩

/-- Greatest-lower-bound introduction rule for `iInfPred`, witnessed explicitly by
`z ↦ fun i ↦ { x | P i x → Q z }`. -/
theorem le_iInfPred {I : Type u} {P : I → InstancePred.{u}} {Q : InstancePred.{u}}
    (h : ∀ i : I, Q ≤ P i) : Q ≤ iInfPred P := by
  refine Witnesses.le (f := fun z i ↦
    ⟨{ x : (P i).carrier | P i x → Q z }, by obtain ⟨x, hx⟩ := h i z; exact ⟨x, hx⟩⟩) ?_
  rintro z ⟨i, x, hx, hPx⟩
  exact hx hPx

/-- Universal property of `iInfPred`. -/
theorem le_iInfPred_iff {I : Type u} {P : I → InstancePred.{u}} {Q : InstancePred.{u}} :
    Q ≤ iInfPred P ↔ ∀ i : I, Q ≤ P i :=
  ⟨fun h i ↦ h.trans (iInfPred_le P i), le_iInfPred⟩

/-- Frobenius frame distributivity on bundled predicates:
`Q.iinf (iSupPred P)` is instance-equivalent to `iSupPred (fun i ↦ Q.iinf (P i))`. -/
theorem iinf_iSupPred_equiv {I : Type u} (Q : InstancePred.{u}) (P : I → InstancePred.{u}) :
    (Q.iinf (iSupPred P)).InstanceEquiv (iSupPred fun i ↦ Q.iinf (P i)) :=
  ⟨fun ⟨y, ⟨i, x⟩⟩ ↦ ⟨⟨i, (y, x)⟩, _root_.id⟩, fun ⟨i, ⟨y, x⟩⟩ ↦ ⟨(y, ⟨i, x⟩), _root_.id⟩⟩

/-- Symmetric Frobenius frame distributivity on bundled predicates:
`(iSupPred P).iinf Q` is instance-equivalent to `iSupPred (fun i ↦ (P i).iinf Q)`. -/
theorem iSupPred_iinf_equiv {I : Type u} (P : I → InstancePred.{u}) (Q : InstancePred.{u}) :
    ((iSupPred P).iinf Q).InstanceEquiv (iSupPred fun i ↦ (P i).iinf Q) :=
  ⟨fun ⟨⟨i, x⟩, y⟩ ↦ ⟨⟨i, (x, y)⟩, _root_.id⟩, fun ⟨i, ⟨x, y⟩⟩ ↦ ⟨(⟨i, x⟩, y), _root_.id⟩⟩

/-- Reindexing `iSupPred` along a surjective map `f : J → I` preserves instance equivalence. -/
theorem iSupPred_reindex_equiv {I J : Type u} {f : J → I} (hf : Function.Surjective f)
    (P : I → InstancePred.{u}) :
    (iSupPred P).InstanceEquiv (iSupPred fun j ↦ P (f j)) :=
  ⟨fun ⟨i, x⟩ ↦ by obtain ⟨j, rfl⟩ := hf i; exact ⟨⟨j, x⟩, _root_.id⟩,
   fun ⟨j, y⟩ ↦ ⟨⟨f j, y⟩, _root_.id⟩⟩

/-- Reindexing `iInfPred` along a surjective map `f : J → I` preserves instance equivalence. -/
theorem iInfPred_reindex_equiv {I J : Type u} {f : J → I} (hf : Function.Surjective f)
    (P : I → InstancePred.{u}) :
    (iInfPred P).InstanceEquiv (iInfPred fun j ↦ P (f j)) := by
  refine ⟨fun R ↦ ⟨fun j ↦ R (f j), fun ⟨j, x, hx, hPx⟩ ↦ ⟨f j, x, hx, hPx⟩⟩, fun R ↦ ?_⟩
  refine ⟨fun i ↦
    ⟨{ x : (P i).carrier | ∃ (j : J) (h : f j = i), ∃ y ∈ (R j).1, h ▸ y = x }, by
      obtain ⟨j, hj⟩ := hf i
      obtain ⟨y, hy⟩ := (R j).2
      exact ⟨hj ▸ y, j, hj, y, hy, rfl⟩⟩, ?_⟩
  rintro ⟨i, x, ⟨j, rfl, y, hy, rfl⟩, hPy⟩
  exact ⟨j, y, hy, hPy⟩

/-- Congruence of `isup` with respect to `InstanceEquiv`. -/
theorem InstanceEquiv.isup {P₁ P₂ Q₁ Q₂ : InstancePred.{u}}
    (hP : P₁.InstanceEquiv P₂) (hQ : Q₁.InstanceEquiv Q₂) :
    (P₁.isup Q₁).InstanceEquiv (P₂.isup Q₂) :=
  ⟨isup_le (hP.1.trans (le_isup_left P₂ Q₂)) (hQ.1.trans (le_isup_right P₂ Q₂)),
   isup_le (hP.2.trans (le_isup_left P₁ Q₁)) (hQ.2.trans (le_isup_right P₁ Q₁))⟩

/-- Congruence of `iinf` with respect to `InstanceEquiv`. -/
theorem InstanceEquiv.iinf {P₁ P₂ Q₁ Q₂ : InstancePred.{u}}
    (hP : P₁.InstanceEquiv P₂) (hQ : Q₁.InstanceEquiv Q₂) :
    (P₁.iinf Q₁).InstanceEquiv (P₂.iinf Q₂) :=
  ⟨le_iinf ((iinf_le_left P₁ Q₁).trans hP.1) ((iinf_le_right P₁ Q₁).trans hQ.1),
   le_iinf ((iinf_le_left P₂ Q₂).trans hP.2) ((iinf_le_right P₂ Q₂).trans hQ.2)⟩

/-- Congruence of `iimply` with respect to `InstanceEquiv`. -/
theorem InstanceEquiv.iimply {P₁ P₂ Q₁ Q₂ : InstancePred.{u}}
    (hP : P₁.InstanceEquiv P₂) (hQ : Q₁.InstanceEquiv Q₂) :
    (P₁.iimply Q₁).InstanceEquiv (P₂.iimply Q₂) :=
  ⟨iinf_le_iff_le_iimply.mp <|
      (le_iinf (iinf_le_left _ _) ((iinf_le_right _ _).trans hP.2)).trans
        ((iimply_iinf_le P₁ Q₁).trans hQ.1),
   iinf_le_iff_le_iimply.mp <|
      (le_iinf (iinf_le_left _ _) ((iinf_le_right _ _).trans hP.1)).trans
        ((iimply_iinf_le P₂ Q₂).trans hQ.2)⟩

end InstancePred

/-! ### Canonical `Order.Frame` and `HeytingAlgebra` structure on `InstanceDegree` -/

namespace InstanceDegree

/-- Canonical `Order.Frame` instance on `InstanceDegree.{u}`, equipping instance degrees with a
complete lattice, Heyting algebra, bounded distributive lattice, and frame structure without
`Classical.choice`. Binary joins, meets, Heyting implication, bottom, and top lift `isup`, `iinf`,
`iimply`, `ibot`, and `itop` directly on `InstancePred.{u}`, while arbitrary suprema and infima are
transported along `instanceDegreeOrderIsoUpperSet`. -/
instance instFrame : Order.Frame InstanceDegree.{u} where
  sup := Quotient.lift₂ (fun P Q ↦ mk (P.isup Q)) fun _ _ _ _ hP hQ ↦
    Quotient.sound (InstancePred.InstanceEquiv.isup hP hQ)
  le_sup_left a b := InstanceDegree.ind₂ (fun P Q ↦ InstancePred.le_isup_left P Q) a b
  le_sup_right a b := InstanceDegree.ind₂ (fun P Q ↦ InstancePred.le_isup_right P Q) a b
  sup_le a b c := InstanceDegree.ind₃ (fun _ _ _ hPR hQR ↦ InstancePred.isup_le hPR hQR) a b c
  inf := Quotient.lift₂ (fun P Q ↦ mk (P.iinf Q)) fun _ _ _ _ hP hQ ↦
    Quotient.sound (InstancePred.InstanceEquiv.iinf hP hQ)
  inf_le_left a b := InstanceDegree.ind₂ (fun P Q ↦ InstancePred.iinf_le_left P Q) a b
  inf_le_right a b := InstanceDegree.ind₂ (fun P Q ↦ InstancePred.iinf_le_right P Q) a b
  le_inf a b c := InstanceDegree.ind₃ (fun _ _ _ hRP hRQ ↦ InstancePred.le_iinf hRP hRQ) a b c
  bot := mk InstancePred.ibot
  bot_le := InstanceDegree.ind fun P ↦ InstancePred.ibot_le P
  top := mk InstancePred.itop
  le_top := InstanceDegree.ind fun P ↦ InstancePred.le_itop P
  himp := Quotient.lift₂ (fun P Q ↦ mk (P.iimply Q)) fun _ _ _ _ hP hQ ↦
    Quotient.sound (InstancePred.InstanceEquiv.iimply hP hQ)
  compl := Quotient.lift (fun P : InstancePred.{u} ↦ mk (P.iimply InstancePred.ibot))
    fun _ _ hP ↦ Quotient.sound (InstancePred.InstanceEquiv.iimply hP (.refl _))
  himp_bot a := InstanceDegree.ind (fun _ ↦ rfl) a
  le_himp_iff a b c := InstanceDegree.ind₃
    (fun R P Q ↦ (InstancePred.iinf_le_iff_le_iimply (P := P) (Q := Q) (R := R)).symm) a b c
  sSup S := instanceDegreeOrderIsoUpperSet.symm <| OrderDual.toDual
    ⟨{ p : Prop | ∃ d ∈ S, p ∈ OrderDual.ofDual (instanceDegreeOrderIsoUpperSet d) },
      fun _ _ hab ⟨d, hd, ha⟩ ↦
        ⟨d, hd, (OrderDual.ofDual (instanceDegreeOrderIsoUpperSet d)).upper hab ha⟩⟩
  isLUB_sSup S :=
    ⟨fun d hd ↦ by
      rw [OrderIso.le_symm_apply]
      exact fun _ hp ↦ ⟨d, hd, hp⟩,
     fun _ ha ↦ by
      rw [OrderIso.symm_apply_le]
      exact fun _ ⟨d, hd, hpd⟩ ↦
        (instanceDegreeOrderIsoUpperSet.map_rel_iff.mpr (ha hd)) hpd⟩
  sInf S := instanceDegreeOrderIsoUpperSet.symm <| OrderDual.toDual
    ⟨{ p : Prop | ∀ d ∈ S, p ∈ OrderDual.ofDual (instanceDegreeOrderIsoUpperSet d) },
      fun _ _ hab ha d hd ↦
        (OrderDual.ofDual (instanceDegreeOrderIsoUpperSet d)).upper hab (ha d hd)⟩
  isGLB_sInf S :=
    ⟨fun d hd ↦ by
      rw [OrderIso.symm_apply_le]
      exact fun _ hp ↦ hp d hd,
     fun _ ha ↦ by
      rw [OrderIso.le_symm_apply]
      exact fun _ hp d hd ↦
        (instanceDegreeOrderIsoUpperSet.map_rel_iff.mpr (ha hd)) hp⟩

@[simp, grind =] theorem mk_ibot : mk InstancePred.ibot = (⊥ : InstanceDegree.{u}) := rfl
@[simp, grind =] theorem mk_itop : mk InstancePred.itop = (⊤ : InstanceDegree.{u}) := rfl

@[simp, grind =] theorem mk_isup (P Q : InstancePred.{u}) : mk (P.isup Q) = mk P ⊔ mk Q := rfl

@[simp, grind =] theorem mk_iinf (P Q : InstancePred.{u}) : mk (P.iinf Q) = mk P ⊓ mk Q := rfl

@[simp, grind =] theorem mk_iimply (P Q : InstancePred.{u}) :
    mk (P.iimply Q) = mk P ⇨ mk Q := rfl

theorem compl_mk (P : InstancePred.{u}) : (mk P)ᶜ = mk (P.iimply InstancePred.ibot) := rfl

@[simp, grind =]
theorem mk_iSupPred {I : Type u} (P : I → InstancePred.{u}) :
    mk (InstancePred.iSupPred P) = ⨆ i, mk (P i) := by
  apply le_antisymm
  · generalize hd_eq : (⨆ i, mk (P i)) = d
    have hd : ∀ i, mk (P i) ≤ d := fun i ↦ hd_eq ▸ le_iSup (fun j ↦ mk (P j)) i
    clear hd_eq
    induction d using InstanceDegree.ind with
    | _ R => exact mk_le_mk.mpr (InstancePred.iSupPred_le fun i ↦ mk_le_mk.mp (hd i))
  · exact iSup_le fun i ↦ mk_le_mk.mpr (InstancePred.le_iSupPred P i)

@[simp, grind =]
theorem mk_iInfPred {I : Type u} (P : I → InstancePred.{u}) :
    mk (InstancePred.iInfPred P) = ⨅ i, mk (P i) := by
  apply le_antisymm
  · exact le_iInf fun i ↦ mk_le_mk.mpr (InstancePred.iInfPred_le P i)
  · generalize hd_eq : (⨅ i, mk (P i)) = d
    have hd : ∀ i, d ≤ mk (P i) := fun i ↦ hd_eq ▸ iInf_le (fun j ↦ mk (P j)) i
    clear hd_eq
    induction d using InstanceDegree.ind with
    | _ R => exact mk_le_mk.mpr (InstancePred.le_iInfPred fun i ↦ mk_le_mk.mp (hd i))

/-- Strict separation `(⊥ : InstanceDegree.{u}) < ⊤` between bottom and top instance degrees. -/
theorem bot_lt_top_instanceDegree : (⊥ : InstanceDegree.{u}) < ⊤ := by
  rw [lt_iff_le_not_ge]
  refine ⟨bot_le, fun h ↦ ?_⟩
  rw [← mk_itop, ← mk_ibot, mk_le_mk, InstancePred.itop_le_iff_exists_not] at h
  obtain ⟨x, _⟩ := h
  exact PEmpty.elim x

/-- The frame `InstanceDegree.{u}` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial : Nontrivial InstanceDegree.{u} :=
  ⟨⟨⊥, ⊤, bot_lt_top_instanceDegree.ne⟩⟩

end InstanceDegree

end Papers.arxiv_2106_01734

end
