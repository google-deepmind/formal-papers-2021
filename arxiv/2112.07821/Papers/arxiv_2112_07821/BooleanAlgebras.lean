module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussain Rashed, "The Stone's Representation Theorems and compactifications of a discrete space",
arXiv:2112.07821 (v1, 2021-12-14), https://arxiv.org/abs/2112.07821. Original paper copyright (c)
2021 Hussain Rashed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Data.Int.Interval

/-!
# Boolean Algebras and Their Homomorphisms

This module formalizes Boolean algebras, Boolean subalgebras (clopen subsets and
$G$-commensurated subsets), the quotient Boolean algebra of commensurated subsets modulo finite
symmetric difference (the space of ends), elementary algebraic and order-theoretic laws of Boolean
algebras, complement preservation by bounded lattice homomorphisms, uniqueness of the two-element
Boolean algebra, contravariant clopen pullbacks of continuous maps and homeomorphisms, and the
connectedness criterion for a two-element clopen Boolean algebra.

## Main declarations

- `Papers.arxiv_2112_07821.clopenSubalgebra`,
  `Papers.arxiv_2112_07821.clopenSubalgebraOrderIsoClopens`: the clopen Boolean
  subalgebra of a topological space and its order isomorphism with `TopologicalSpace.Clopens`.
- `Papers.arxiv_2112_07821.IsCommensurated`,
  `Papers.arxiv_2112_07821.commensuratedSubalgebra`: $G$-commensurated subsets of a
  $G$-set and their Boolean subalgebra.
- `Papers.arxiv_2112_07821.finiteSymmDiffRel`,
  `Papers.arxiv_2112_07821.equivalence_finiteSymmDiffRel`,
  `Papers.arxiv_2112_07821.finiteIdealOfCommensurated`,
  `Papers.arxiv_2112_07821.CommensuratedEnds`,
  `Papers.arxiv_2112_07821.mkCommensuratedEnds`,
  `Papers.arxiv_2112_07821.nontrivial_commensuratedEnds_int`: the finite symmetric
  difference equivalence relation and quotient Boolean algebra of commensurated subsets, together
  with a nontrivial witness on $\mathbb{Z}$.
- `Papers.arxiv_2112_07821.booleanAlgebra_laws`,
  `Papers.arxiv_2112_07821.compl_eq_of_inf_eq_bot_of_sup_eq_top`,
  `Papers.arxiv_2112_07821.compl_involutive`,
  `Papers.arxiv_2112_07821.compl_top_bot`,
  `Papers.arxiv_2112_07821.le_iff_sup_eq_right`,
  `Papers.arxiv_2112_07821.partialOrder_properties`: elementary algebraic, complement,
  and partial-order properties of Boolean algebras.
- `Papers.arxiv_2112_07821.hom_map_compl`,
  `Papers.arxiv_2112_07821.orderIsoBool_of_natCard_eq_two`: complement preservation for
  bounded lattice homomorphisms and uniqueness of the two-element Boolean algebra up to isomorphism.
- `Papers.arxiv_2112_07821.clopensComap`,
  `Papers.arxiv_2112_07821.clopensOrderIsoOfHomeomorph`,
  `Papers.arxiv_2112_07821.nonempty_clopens_orderIso_bool_iff_connectedSpace`:
  contravariant clopen pullbacks for continuous maps and homeomorphisms, and the connectedness
  characterization via two-element clopen algebras.

## Source correspondence

- `main.tex` (arXiv:2112.07821v2, Section 2, lines 129–239):
  - Example 2.4 (lines 150–152): `clopenSubalgebra`, `clopenSubalgebra_def`,
    `mem_clopenSubalgebra`, `clopenSubalgebraOrderIsoClopens`,
    `clopenSubalgebraOrderIsoClopens_apply`, `clopenSubalgebraOrderIsoClopens_symm_apply`.
  - Example 2.5 (lines 153–155): `IsCommensurated`, `isCommensurated_def`,
    `isCommensurated_iff`, `isCommensurated_empty`, `isCommensurated_compl`,
    `isCommensurated_union`, `isCommensurated_inter`, `isCommensurated_of_finite`,
    `isCommensurated_singleton`, `commensuratedSubalgebra`, `commensuratedSubalgebra_def`,
    `mem_commensuratedSubalgebra`, `singleton_mem_commensuratedSubalgebra`.
  - Example 2.6 (`SpaceOEnds`, lines 156–163): `finiteSymmDiffRel`, `finiteSymmDiffRel_def`,
    `equivalence_finiteSymmDiffRel`, `finiteIdealOfCommensurated`,
    `mem_finiteIdealOfCommensurated`, `symmDiff_mem_finiteIdealOfCommensurated_iff`,
    `CommensuratedEnds`, `mkCommensuratedEnds`, `mkCommensuratedEnds_eq_iff`,
    `mkCommensuratedEnds_sup`, `mkCommensuratedEnds_inf`, `mkCommensuratedEnds_compl`,
    `nontrivial_commensuratedEnds_int`.
  - Proposition 2.7 (lines 166–182): `booleanAlgebra_laws`.
  - Proposition 2.8 (`ComplementProperties`, lines 183–191):
    `compl_eq_of_inf_eq_bot_of_sup_eq_top`, `compl_involutive`, `compl_top_bot`.
  - Proposition 2.9 (lines 192–199): `le_iff_sup_eq_right`, `supEqRight_refl`,
    `supEqRight_antisymm`, `supEqRight_trans`.
  - Proposition 2.10 (`PartialOrderProperties`, lines 200–216): `partialOrder_properties`.
  - Homomorphism complement-preservation remark (lines 218–224): `hom_map_compl`.
  - Example 2.12 (lines 225–227): `orderIsoBool_of_natCard_eq_two`.
  - Proposition 2.13 (`ClopBoolean`, lines 229–237): `clopensComap`, `clopensComap_def`,
    `clopensOrderIsoOfHomeomorph`, `clopensOrderIsoOfHomeomorph_apply`,
    `clopensOrderIsoOfHomeomorph_symm_apply`.
  - Connectedness prose remark (line 239): `nonempty_clopens_orderIso_bool_iff_connectedSpace`.
-/

@[expose] public section

namespace Papers.arxiv_2112_07821

open scoped Pointwise symmDiff

/-! ### Clopen Boolean subalgebra -/

section ClopenSubalgebra

variable (X : Type*) [TopologicalSpace X]

/-- The Boolean subalgebra of all clopen subsets of a topological space `X`. -/
def clopenSubalgebra : BooleanSubalgebra (Set X) where
  carrier := {U : Set X | IsClopen U}
  supClosed' _ hU _ hV := hU.union hV
  infClosed' _ hU _ hV := hU.inter hV
  compl_mem' hU := hU.compl
  bot_mem' := isClopen_empty

/-- Definitional characterization of the carrier of `clopenSubalgebra X`. -/
theorem clopenSubalgebra_def :
    (clopenSubalgebra X : Set (Set X)) = {U : Set X | IsClopen U} := rfl

/-- Membership in `clopenSubalgebra X` is equivalent to being clopen. -/
@[simp, grind =]
theorem mem_clopenSubalgebra {U : Set X} : U ∈ clopenSubalgebra X ↔ IsClopen U := Iff.rfl

/-- Canonical order isomorphism between `clopenSubalgebra X` and `TopologicalSpace.Clopens X`. -/
def clopenSubalgebraOrderIsoClopens : clopenSubalgebra X ≃o TopologicalSpace.Clopens X where
  toFun U := ⟨U.1, U.2⟩
  invFun U := ⟨U.1, U.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem clopenSubalgebraOrderIsoClopens_apply (U : clopenSubalgebra X) :
    clopenSubalgebraOrderIsoClopens X U = ⟨U.1, U.2⟩ := rfl

@[simp, grind =]
theorem clopenSubalgebraOrderIsoClopens_symm_apply (U : TopologicalSpace.Clopens X) :
    (clopenSubalgebraOrderIsoClopens X).symm U = ⟨U.1, U.2⟩ := rfl

end ClopenSubalgebra

/-! ### Commensurated subsets and their quotient Boolean algebra -/

section Commensurated

/-- A subset `A` of a `G`-set `X` is `G`-commensurated (or `G`-almost invariant) if the symmetric
difference `(g • A) ∆ A` is finite for every `g : G`. -/
def IsCommensurated (G : Type*) {X : Type*} [Group G] [MulAction G X] (A : Set X) : Prop :=
  ∀ g : G, (symmDiff (g • A) A).Finite

/-- Definitional unfolding of `IsCommensurated`. -/
theorem isCommensurated_def (G : Type*) {X : Type*} [Group G] [MulAction G X] (A : Set X) :
    IsCommensurated G A = ∀ g : G, (symmDiff (g • A) A).Finite := rfl

/-- Equivalence characterization of `IsCommensurated`. -/
@[simp, grind =]
theorem isCommensurated_iff (G : Type*) {X : Type*} [Group G] [MulAction G X] (A : Set X) :
    IsCommensurated G A ↔ ∀ g : G, (symmDiff (g • A) A).Finite := Iff.rfl

section CommensuratedClosure

variable {G X : Type*} [Group G] [MulAction G X]

/-- The empty subset of a `G`-set is `G`-commensurated. -/
theorem isCommensurated_empty : IsCommensurated G (∅ : Set X) := fun g ↦ by
  simp

/-- The complement of a `G`-commensurated subset is `G`-commensurated. -/
theorem isCommensurated_compl {A : Set X} (hA : IsCommensurated G A) :
    IsCommensurated G Aᶜ := fun g ↦ by
  rw [Set.smul_set_compl, compl_symmDiff_compl]
  exact hA g

/-- The union of two `G`-commensurated subsets is `G`-commensurated. -/
theorem isCommensurated_union {A B : Set X} (hA : IsCommensurated G A)
    (hB : IsCommensurated G B) : IsCommensurated G (A ∪ B) := fun g ↦ by
  rw [Set.smul_set_union]
  exact ((hA g).union (hB g)).subset (BooleanAlgebra.sup_symmDiff_sup_le (g • A) (g • B) A B)

/-- The intersection of two `G`-commensurated subsets is `G`-commensurated. -/
theorem isCommensurated_inter {A B : Set X} (hA : IsCommensurated G A)
    (hB : IsCommensurated G B) : IsCommensurated G (A ∩ B) := fun g ↦ by
  rw [Set.smul_set_inter]
  exact ((hA g).union (hB g)).subset (BooleanAlgebra.inf_symmDiff_inf_le (g • A) (g • B) A B)

/-- Every finite subset of a `G`-set is `G`-commensurated. -/
theorem isCommensurated_of_finite {A : Set X} (hA : A.Finite) : IsCommensurated G A := fun g ↦
  ((hA.image (g • ·)).union hA).subset Set.symmDiff_subset_union

/-- Every singleton subset of a `G`-set is `G`-commensurated. -/
theorem isCommensurated_singleton (x : X) : IsCommensurated G ({x} : Set X) :=
  isCommensurated_of_finite (Set.finite_singleton x)

end CommensuratedClosure

variable (G X : Type*) [Group G] [MulAction G X]

/-- The Boolean subalgebra of all `G`-commensurated subsets of a `G`-set `X`. -/
def commensuratedSubalgebra : BooleanSubalgebra (Set X) where
  carrier := {A : Set X | IsCommensurated G A}
  supClosed' _ hA _ hB := isCommensurated_union hA hB
  infClosed' _ hA _ hB := isCommensurated_inter hA hB
  compl_mem' hA := isCommensurated_compl hA
  bot_mem' := isCommensurated_empty

/-- Definitional characterization of the carrier of `commensuratedSubalgebra G X`. -/
theorem commensuratedSubalgebra_def :
    (commensuratedSubalgebra G X : Set (Set X)) = {A : Set X | IsCommensurated G A} := rfl

/-- Membership in `commensuratedSubalgebra G X` is equivalent to `IsCommensurated G`. -/
@[simp, grind =]
theorem mem_commensuratedSubalgebra {A : Set X} :
    A ∈ commensuratedSubalgebra G X ↔ IsCommensurated G A := Iff.rfl

/-- Every singleton subset belongs to `commensuratedSubalgebra G X`. -/
theorem singleton_mem_commensuratedSubalgebra (x : X) :
    ({x} : Set X) ∈ commensuratedSubalgebra G X :=
  isCommensurated_singleton x

/-- The relation on `commensuratedSubalgebra G X` relating two `G`-commensurated subsets when their
symmetric difference is finite. -/
def finiteSymmDiffRel (A B : commensuratedSubalgebra G X) : Prop :=
  (symmDiff (A : Set X) (B : Set X)).Finite

/-- Definitional unfolding of `finiteSymmDiffRel`. -/
theorem finiteSymmDiffRel_def (A B : commensuratedSubalgebra G X) :
    finiteSymmDiffRel G X A B = (symmDiff (A : Set X) (B : Set X)).Finite := rfl

/-- The finite symmetric difference relation on `commensuratedSubalgebra G X` is an equivalence
relation. -/
theorem equivalence_finiteSymmDiffRel : Equivalence (finiteSymmDiffRel G X) where
  refl A := by
    change (symmDiff (A : Set X) (A : Set X)).Finite
    simp
  symm {A B} h := by
    change (symmDiff (A : Set X) (B : Set X)).Finite at h
    change (symmDiff (B : Set X) (A : Set X)).Finite
    rwa [symmDiff_comm]
  trans {A B C} hAB hBC := by
    change (symmDiff (A : Set X) (C : Set X)).Finite
    exact (hAB.union hBC).subset (symmDiff_triangle (A : Set X) (B : Set X) (C : Set X))

/-- The order ideal of finite subsets inside `commensuratedSubalgebra G X`. -/
def finiteIdealOfCommensurated : Order.Ideal (commensuratedSubalgebra G X) where
  carrier := {A : commensuratedSubalgebra G X | (A : Set X).Finite}
  lower' _ _ hBA hA := hA.subset hBA
  nonempty' := ⟨⊥, Set.finite_empty⟩
  directed' A hA B hB := ⟨A ⊔ B, hA.union hB, le_sup_left, le_sup_right⟩

/-- Membership in `finiteIdealOfCommensurated G X` is equivalent to finiteness of the underlying
set. -/
@[simp, grind =]
theorem mem_finiteIdealOfCommensurated {A : commensuratedSubalgebra G X} :
    A ∈ finiteIdealOfCommensurated G X ↔ (A : Set X).Finite := Iff.rfl

/-- Two commensurated subsets differ by an element of `finiteIdealOfCommensurated G X` if and only
if they are related by `finiteSymmDiffRel G X`. -/
theorem symmDiff_mem_finiteIdealOfCommensurated_iff (A B : commensuratedSubalgebra G X) :
    A ∆ B ∈ finiteIdealOfCommensurated G X ↔ finiteSymmDiffRel G X A B := Iff.rfl

/-- The quotient Boolean algebra of `G`-commensurated subsets of `X` modulo finite symmetric
difference. -/
abbrev CommensuratedEnds := (finiteIdealOfCommensurated G X).BooleanQuotient

/-- The canonical quotient projection from `commensuratedSubalgebra G X` onto
`CommensuratedEnds G X`. -/
def mkCommensuratedEnds :
    BoundedLatticeHom (commensuratedSubalgebra G X) (CommensuratedEnds G X) :=
  (finiteIdealOfCommensurated G X).mkBooleanQuotient

/-- Equality of classes in `CommensuratedEnds G X` is equivalent to finite symmetric difference. -/
@[simp, grind =]
theorem mkCommensuratedEnds_eq_iff (A B : commensuratedSubalgebra G X) :
    mkCommensuratedEnds G X A = mkCommensuratedEnds G X B ↔
      (symmDiff (A : Set X) (B : Set X)).Finite :=
  Order.Ideal.mkBooleanQuotient_eq_iff

/-- The join operation in `CommensuratedEnds G X` is induced by union. -/
theorem mkCommensuratedEnds_sup (A B : commensuratedSubalgebra G X) :
    mkCommensuratedEnds G X A ⊔ mkCommensuratedEnds G X B =
      mkCommensuratedEnds G X (A ⊔ B) :=
  (map_sup (mkCommensuratedEnds G X) A B).symm

/-- The meet operation in `CommensuratedEnds G X` is induced by intersection. -/
theorem mkCommensuratedEnds_inf (A B : commensuratedSubalgebra G X) :
    mkCommensuratedEnds G X A ⊓ mkCommensuratedEnds G X B =
      mkCommensuratedEnds G X (A ⊓ B) :=
  (map_inf (mkCommensuratedEnds G X) A B).symm

/-- The complement operation in `CommensuratedEnds G X` is induced by set complement. -/
theorem mkCommensuratedEnds_compl (A : commensuratedSubalgebra G X) :
    (mkCommensuratedEnds G X A)ᶜ = mkCommensuratedEnds G X Aᶜ :=
  (map_compl' (mkCommensuratedEnds G X) A).symm

end Commensurated

section CommensuratedWitness

private lemma int_nonneg_isCommensurated :
    IsCommensurated (Multiplicative ℤ)
      {x : Multiplicative ℤ | (0 : ℤ) ≤ Multiplicative.toAdd x} := by
  intro g
  set k : ℤ := Multiplicative.toAdd g
  set H : Set (Multiplicative ℤ) := {x : Multiplicative ℤ | (0 : ℤ) ≤ Multiplicative.toAdd x}
  have hsub : symmDiff (g • H) H ⊆
      Multiplicative.ofAdd '' (Set.Icc (-|k|) |k| : Set ℤ) := by
    intro x hx
    refine ⟨Multiplicative.toAdd x, ?_, rfl⟩
    have hmem_smul : x ∈ g • H ↔ k ≤ Multiplicative.toAdd x := by
      constructor
      · rintro ⟨y, hy, rfl⟩
        change 0 ≤ Multiplicative.toAdd y at hy
        change k ≤ k + Multiplicative.toAdd y
        omega
      · intro hkx
        refine ⟨g⁻¹ * x, ?_, mul_inv_cancel_left g x⟩
        change 0 ≤ -k + Multiplicative.toAdd x
        omega
    have hkabs1 : -|k| ≤ k := neg_abs_le k
    have hkabs2 : k ≤ |k| := le_abs_self k
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hk1 : k ≤ Multiplicative.toAdd x := hmem_smul.mp h1
      have h0 : ¬ (0 : ℤ) ≤ Multiplicative.toAdd x := h2
      constructor <;> omega
    · have h0 : (0 : ℤ) ≤ Multiplicative.toAdd x := h1
      have hk2 : ¬ k ≤ Multiplicative.toAdd x := fun h ↦ h2 (hmem_smul.mpr h)
      constructor <;> omega
  exact ((Set.finite_Icc (-|k|) |k|).image Multiplicative.ofAdd).subset hsub

private lemma int_nonneg_infinite :
    ({x : Multiplicative ℤ | (0 : ℤ) ≤ Multiplicative.toAdd x}).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ Multiplicative.ofAdd (n : ℤ))
    (fun m n h ↦ by
      have h' : (m : ℤ) = (n : ℤ) := Multiplicative.ofAdd.injective h
      exact Int.ofNat.inj h')
    (fun n ↦ Int.natCast_nonneg n)

/-- Concrete nontriviality witness: on `Multiplicative ℤ` acting on itself by left multiplication,
the nonnegative ray `{x | 0 ≤ toAdd x}` is commensurated and infinite, yielding a nontrivial
quotient Boolean algebra `CommensuratedEnds (Multiplicative ℤ) (Multiplicative ℤ)`. -/
theorem nontrivial_commensuratedEnds_int :
    Nontrivial (CommensuratedEnds (Multiplicative ℤ) (Multiplicative ℤ)) := by
  let H : commensuratedSubalgebra (Multiplicative ℤ) (Multiplicative ℤ) :=
    ⟨{x : Multiplicative ℤ | (0 : ℤ) ≤ Multiplicative.toAdd x}, int_nonneg_isCommensurated⟩
  refine ⟨⟨mkCommensuratedEnds (Multiplicative ℤ) (Multiplicative ℤ) H, ⊥, fun heq ↦ ?_⟩⟩
  have hbot : mkCommensuratedEnds (Multiplicative ℤ) (Multiplicative ℤ) H =
      mkCommensuratedEnds (Multiplicative ℤ) (Multiplicative ℤ) ⊥ := heq
  rw [mkCommensuratedEnds_eq_iff] at hbot
  have hfin : (H : Set (Multiplicative ℤ)).Finite := by
    change (symmDiff (H : Set (Multiplicative ℤ)) (⊥ : Set (Multiplicative ℤ))).Finite at hbot
    rwa [symmDiff_bot] at hbot
  exact int_nonneg_infinite hfin

end CommensuratedWitness

/-! ### Elementary laws, complements, and partial order of a Boolean algebra -/

section BooleanAlgebraLaws

variable {B : Type*} [BooleanAlgebra B]

/-- Fundamental idempotence and absorption laws of a Boolean algebra for `⊓`, `⊔`, `⊤`, and `⊥`. -/
theorem booleanAlgebra_laws (x : B) :
    (x ⊓ x = x) ∧ (x ⊔ x = x) ∧ (⊤ ⊓ x = x) ∧ (⊤ ⊔ x = ⊤) ∧ (⊥ ⊔ x = x) ∧ (⊥ ⊓ x = ⊥) :=
  ⟨inf_idem x, sup_idem x, top_inf_eq x, top_sup_eq x, bot_sup_eq x, bot_inf_eq x⟩

/-- Uniqueness of complements in a Boolean algebra: if `x ⊓ y = ⊥` and `x ⊔ y = ⊤`, then
`y = xᶜ`. -/
theorem compl_eq_of_inf_eq_bot_of_sup_eq_top {x y : B} (hinf : x ⊓ y = ⊥) (hsup : x ⊔ y = ⊤) :
    y = xᶜ := by
  have h1 : xᶜ = xᶜ ⊓ y := by
    calc
      xᶜ = xᶜ ⊓ ⊤ := (inf_top_eq xᶜ).symm
      _ = xᶜ ⊓ (x ⊔ y) := by rw [hsup]
      _ = (xᶜ ⊓ x) ⊔ (xᶜ ⊓ y) := inf_sup_left xᶜ x y
      _ = ⊥ ⊔ (xᶜ ⊓ y) := by rw [compl_inf_eq_bot]
      _ = xᶜ ⊓ y := bot_sup_eq (xᶜ ⊓ y)
  have h2 : xᶜ = y := by
    calc
      xᶜ = xᶜ ⊔ ⊥ := (sup_bot_eq xᶜ).symm
      _ = (xᶜ ⊓ y) ⊔ (x ⊓ y) := by rw [← h1, hinf]
      _ = (xᶜ ⊔ x) ⊓ y := (inf_sup_right xᶜ x y).symm
      _ = ⊤ ⊓ y := by rw [compl_sup_eq_top]
      _ = y := top_inf_eq y
  exact h2.symm

/-- Complementation in a Boolean algebra is involutive: `(xᶜ)ᶜ = x`. -/
theorem compl_involutive (x : B) : xᶜᶜ = x :=
  (compl_eq_of_inf_eq_bot_of_sup_eq_top (compl_inf_eq_bot (a := x))
    (compl_sup_eq_top (x := x))).symm

/-- Complements of the top and bottom elements in a Boolean algebra. -/
theorem compl_top_bot : (⊤ : B)ᶜ = ⊥ ∧ (⊥ : B)ᶜ = ⊤ :=
  ⟨(compl_eq_of_inf_eq_bot_of_sup_eq_top (top_inf_eq ⊥) (top_sup_eq ⊥)).symm,
    (compl_eq_of_inf_eq_bot_of_sup_eq_top (bot_inf_eq ⊤) (bot_sup_eq ⊤)).symm⟩

/-- In a Boolean algebra, the partial order `x ≤ y` coincides with `x ⊔ y = y`. -/
theorem le_iff_sup_eq_right {x y : B} : x ≤ y ↔ x ⊔ y = y :=
  sup_eq_right.symm

/-- Reflexivity of the relation `x ⊔ y = y` on a Boolean algebra. -/
theorem supEqRight_refl (x : B) : x ⊔ x = x := sup_idem x

/-- Antisymmetry of the relation `x ⊔ y = y` on a Boolean algebra. -/
theorem supEqRight_antisymm {x y : B} (hxy : x ⊔ y = y) (hyx : y ⊔ x = x) : x = y := by
  rw [← hyx, sup_comm, hxy]

/-- Transitivity of the relation `x ⊔ y = y` on a Boolean algebra. -/
theorem supEqRight_trans {x y z : B} (hxy : x ⊔ y = y) (hyz : y ⊔ z = z) : x ⊔ z = z := by
  rw [← hyz, ← sup_assoc, hxy]

/-- Partial-order properties of a Boolean algebra: bounds `⊥ ≤ x ≤ ⊤`, meet/join bounds,
monotonicity of `⊓` and `⊔`, and characterization of `x ⊔ y` as `IsLUB {x, y}` and `x ⊓ y` as
`IsGLB {x, y}`. -/
theorem partialOrder_properties (x y x' y' : B) :
    (⊥ ≤ x ∧ x ≤ ⊤) ∧
      (x ⊓ y ≤ x ∧ x ≤ x ⊔ y ∧ x ⊓ y ≤ y ∧ y ≤ x ⊔ y) ∧
      (x ≤ y → x' ≤ y' → x ⊓ x' ≤ y ⊓ y') ∧
      (x ≤ y → x' ≤ y' → x ⊔ x' ≤ y ⊔ y') ∧
      IsLUB {x, y} (x ⊔ y) ∧
      IsGLB {x, y} (x ⊓ y) :=
  ⟨⟨bot_le (a := x), le_top (a := x)⟩,
    ⟨inf_le_left, le_sup_left, inf_le_right, le_sup_right⟩,
    fun hxy hxy' ↦ inf_le_inf hxy hxy',
    fun hxy hxy' ↦ sup_le_sup hxy hxy',
    isLUB_pair,
    isGLB_pair⟩

end BooleanAlgebraLaws

/-! ### Homomorphisms and uniqueness of the two-element Boolean algebra -/

section HomomorphismsAndTwoElement

/-- Every bounded lattice homomorphism between Boolean algebras preserves complements. -/
theorem hom_map_compl {B B' : Type*} [BooleanAlgebra B] [BooleanAlgebra B']
    (φ : BoundedLatticeHom B B') (x : B) : φ xᶜ = (φ x)ᶜ := by
  apply compl_eq_of_inf_eq_bot_of_sup_eq_top
  · rw [← map_inf, inf_compl_eq_bot, map_bot]
  · rw [← map_sup, sup_compl_eq_top, map_top]

/-- Every Boolean algebra of cardinality `2` is order-isomorphic to `Bool`. -/
theorem orderIsoBool_of_natCard_eq_two {B : Type*} [BooleanAlgebra B] (hB : Nat.card B = 2) :
    Nonempty (B ≃o Bool) := by
  classical
  have hfin : Finite B := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = 2 := by simpa [Nat.card_eq_fintype_card] using hB
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : IsSimpleOrder B := by
    refine ⟨fun x ↦ ?_⟩
    by_contra hx
    push Not at hx
    obtain ⟨hbot, htop⟩ := hx
    have hsub : ({⊥, ⊤, x} : Finset B).card ≤ Fintype.card B := Finset.card_le_univ _
    have h3 : ({⊥, ⊤, x} : Finset B).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [htop.symm]
      · simp [bot_ne_top, hbot.symm]
    omega
  exact ⟨IsSimpleOrder.orderIsoBool⟩

end HomomorphismsAndTwoElement

/-! ### Clopen pullbacks and connectedness -/

section ClopenFunctoriality

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Contravariant bounded lattice homomorphism `Clopens Y → Clopens X` induced by a continuous map
`f : C(X, Y)` via preimage. -/
def clopensComap (f : C(X, Y)) :
    BoundedLatticeHom (TopologicalSpace.Clopens Y) (TopologicalSpace.Clopens X) :=
  TopologicalSpace.Clopens.comap f

/-- Definitional characterization of `clopensComap`. -/
theorem clopensComap_def (f : C(X, Y)) :
    clopensComap f = TopologicalSpace.Clopens.comap f := rfl

/-- Order isomorphism `Clopens Y ≃o Clopens X` induced by a homeomorphism `e : X ≃ₜ Y`. -/
def clopensOrderIsoOfHomeomorph (e : X ≃ₜ Y) :
    TopologicalSpace.Clopens Y ≃o TopologicalSpace.Clopens X where
  toFun := clopensComap ⟨e, e.continuous⟩
  invFun := clopensComap ⟨e.symm, e.symm.continuous⟩
  left_inv U := by
    ext y
    exact Eq.to_iff (congrArg (· ∈ U) (e.apply_symm_apply y))
  right_inv V := by
    ext x
    exact Eq.to_iff (congrArg (· ∈ V) (e.symm_apply_apply x))
  map_rel_iff' {U V} := by
    constructor
    · intro h y hy
      have hy' : e.symm y ∈ clopensComap ⟨e, e.continuous⟩ U := by
        change e (e.symm y) ∈ U
        rwa [e.apply_symm_apply]
      have hV : e.symm y ∈ clopensComap ⟨e, e.continuous⟩ V := h hy'
      change e (e.symm y) ∈ V at hV
      rwa [e.apply_symm_apply] at hV
    · intro h x hx
      exact h hx

@[simp, grind =]
theorem clopensOrderIsoOfHomeomorph_apply (e : X ≃ₜ Y) (U : TopologicalSpace.Clopens Y) :
    clopensOrderIsoOfHomeomorph e U = clopensComap ⟨e, e.continuous⟩ U := rfl

@[simp, grind =]
theorem clopensOrderIsoOfHomeomorph_symm_apply (e : X ≃ₜ Y) (V : TopologicalSpace.Clopens X) :
    (clopensOrderIsoOfHomeomorph e).symm V = clopensComap ⟨e.symm, e.symm.continuous⟩ V := rfl

/-- A nonempty topological space `X` is connected if and only if its clopen Boolean algebra is
order-isomorphic to the two-element Boolean algebra `Bool`. -/
theorem nonempty_clopens_orderIso_bool_iff_connectedSpace [Nonempty X] :
    Nonempty (TopologicalSpace.Clopens X ≃o Bool) ↔ ConnectedSpace X := by
  classical
  constructor
  · rintro ⟨e⟩
    rw [connectedSpace_iff_clopen]
    refine ⟨‹Nonempty X›, fun s hs ↦ ?_⟩
    let U : TopologicalSpace.Clopens X := ⟨s, hs⟩
    rcases Bool.eq_false_or_eq_true (e U) with htrue | hfalse
    · right
      have hU : U = ⊤ := e.injective (by rw [htrue, map_top]; rfl)
      exact congrArg (fun V : TopologicalSpace.Clopens X ↦ (V : Set X)) hU
    · left
      have hU : U = ⊥ := e.injective (by rw [hfalse, map_bot]; rfl)
      exact congrArg (fun V : TopologicalSpace.Clopens X ↦ (V : Set X)) hU
  · intro hconn
    have hnt : Nontrivial (TopologicalSpace.Clopens X) := by
      refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
      have hset : (∅ : Set X) = Set.univ :=
        congrArg (fun V : TopologicalSpace.Clopens X ↦ (V : Set X)) h
      exact Set.empty_ne_univ hset
    have hsimp : IsSimpleOrder (TopologicalSpace.Clopens X) := by
      refine ⟨fun U ↦ ?_⟩
      rcases (connectedSpace_iff_clopen.mp hconn).2 (U : Set X) U.isClopen with hbot | htop
      · exact Or.inl (TopologicalSpace.Clopens.ext hbot)
      · exact Or.inr (TopologicalSpace.Clopens.ext htop)
    exact ⟨IsSimpleOrder.orderIsoBool⟩

end ClopenFunctoriality

end Papers.arxiv_2112_07821
