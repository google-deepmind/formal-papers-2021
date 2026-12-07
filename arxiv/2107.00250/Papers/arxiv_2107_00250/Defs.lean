module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Mundici, "De Finetti for
   mathematics undergraduates", arXiv:2107.00250, https://arxiv.org/abs/2107.00250. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.SupIndep
public import Mathlib.Topology.Instances.RealVectorSpace
public import PaperLib.Order.BooleanAlgebra.StoneDuality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Compact

/-!
# States, Consistency, and State Spaces of Boolean Algebras

This module defines the foundational objects for the formalization of Daniele Mundici's
*"De Finetti for mathematics undergraduates"* (`arXiv:2107.00250v2`) under standard Lean axioms:

1. **States of a Boolean algebra** (`Definition 1.10`, ``): `State A` as
   `[0, 1]`-valued normalized finitely additive functions on a Boolean algebra `A`, with
   `FunLike`, `@[ext]`, `BoundedLatticeHom A Bool` embedding (`State.ofBoolHom`), restriction along
   Boolean homomorphisms (`State.comp`), subalgebra restriction (`State.restrict`), and finite
   additivity over `Finset.SupIndep` families.
2. **State spaces and extension sets** (``): the realization
   `State.toFunMap : State A → (A → ℝ)`, its range `stateSpace A`, convexity, compactness in the
   product topology (`IsCompact (stateSpace A)`), and the extension set `stateExtensions β`.
3. **De Finetti consistency / Dutch Book** (``,
   ``): `IsInconsistent`, `IsConsistent`, and
   `IsFinitelyConsistent` for partial books `β : E → ℝ` in a Boolean algebra `A`.

## Main declarations

- `Papers.arxiv_2107_00250.State`: state on a Boolean algebra `A`.
- `Papers.arxiv_2107_00250.State.ofBoolHom`: every `{0, 1}`-valued Boolean homomorphism is
  a state.
- `Papers.arxiv_2107_00250.State.map_finset_sup`: additivity over `Finset.SupIndep` families.
- `Papers.arxiv_2107_00250.stateSpace`: subset of `A → ℝ` realized by states of `A`.
- `Papers.arxiv_2107_00250.isCompact_stateSpace`,
  `Papers.arxiv_2107_00250.convex_stateSpace`: compactness and convexity of `stateSpace A`.
- `Papers.arxiv_2107_00250.stateExtensions`,
  `Papers.arxiv_2107_00250.isCompact_stateExtensions`,
  `Papers.arxiv_2107_00250.convex_stateExtensions`: states extending a book `β : E → ℝ`.
- `Papers.arxiv_2107_00250.IsInconsistent`, `Papers.arxiv_2107_00250.IsConsistent`,
  `Papers.arxiv_2107_00250.IsFinitelyConsistent`: de Finetti consistency predicates.

## Source correspondence

- `main.tex` (`arXiv:2107.00250v2`):
  - ``: `State` and basic properties (`map_bot`, `map_compl`, `map_sdiff`,
    `add_le_one_of_disjoint`, `mono`, `map_finset_sup`).
  - L1440-1441 ("every homomorphism of `A` into `{0, 1}` is a state"): `State.ofBoolHom`.
  - `` setup: `stateExtensions`, `stateExtensionValues`.
  - ``, ``:
    `IsInconsistent`, `IsConsistent`.
  - `` setup: `IsFinitelyConsistent`.
  - ``: `stateSpace`, `convex_stateSpace`,
    `isCompact_stateSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00250

open scoped BigOperators

section StateDefs

/-- A **state** (finitely additive probability measure) on a Boolean algebra `A` is a function
`σ : A → ℝ` taking values in `[0, 1]` with `σ ⊤ = 1` and `σ (x ⊔ y) = σ x + σ y` whenever
`Disjoint x y` (i.e., `x ⊓ y = ⊥`). -/
@[ext]
structure State (A : Type*) [BooleanAlgebra A] where
  /-- Underlying real-valued function on `A`. -/
  toFun : A → ℝ
  /-- Nonnegativity of `σ x`. -/
  nonneg' : ∀ x : A, 0 ≤ toFun x
  /-- Upper bound `σ x ≤ 1`. -/
  le_one' : ∀ x : A, toFun x ≤ 1
  /-- Normalization `σ ⊤ = 1`. -/
  map_top' : toFun ⊤ = 1
  /-- Finite additivity on disjoint (incompatible) events `x ⊓ y = ⊥`. -/
  map_sup_of_disjoint' : ∀ {x y : A}, Disjoint x y → toFun (x ⊔ y) = toFun x + toFun y

namespace State

variable {A : Type*} [BooleanAlgebra A]

instance instFunLike : FunLike (State A) A ℝ where
  coe σ := σ.toFun
  coe_injective σ₁ σ₂ h := by
    cases σ₁; cases σ₂; simp only [State.mk.injEq]; exact h

/-- Coercion of a `State` to its underlying function. -/
lemma coe_def (σ : State A) : (σ : A → ℝ) = σ.toFun := rfl

/-- Applying a `State.mk` constructor evaluates its underlying function. -/
@[simp, grind =]
lemma mk_apply (toFun : A → ℝ) (h0 h1 htop hadd) (x : A) :
    (⟨toFun, h0, h1, htop, hadd⟩ : State A) x = toFun x := rfl

/-- Nonnegativity of a state `σ x`. -/
lemma nonneg (σ : State A) (x : A) : 0 ≤ σ x := σ.nonneg' x

/-- Upper bound `σ x ≤ 1` for a state. -/
lemma le_one (σ : State A) (x : A) : σ x ≤ 1 := σ.le_one' x

/-- Every value `σ x` lies in `[0, 1]`. -/
lemma mem_Icc (σ : State A) (x : A) : σ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨σ.nonneg x, σ.le_one x⟩

/-- Normalization at the top element `⊤`. -/
@[simp, grind =]
lemma map_top (σ : State A) : σ ⊤ = 1 := σ.map_top'

/-- Additivity on disjoint elements `Disjoint x y`. -/
lemma map_sup_of_disjoint (σ : State A) {x y : A} (hxy : Disjoint x y) :
    σ (x ⊔ y) = σ x + σ y := σ.map_sup_of_disjoint' hxy

/-- Additivity when `x ⊓ y = ⊥`. -/
lemma map_sup_of_inf_eq_bot (σ : State A) {x y : A} (hxy : x ⊓ y = ⊥) :
    σ (x ⊔ y) = σ x + σ y :=
  σ.map_sup_of_disjoint (disjoint_iff.mpr hxy)

/-- Every state vanishes on `⊥`. -/
@[simp, grind =]
lemma map_bot (σ : State A) : σ ⊥ = 0 := by
  have h := σ.map_sup_of_disjoint (disjoint_bot_left : Disjoint (⊥ : A) ⊥)
  rw [bot_sup_eq] at h
  linarith

/-- Complementation law `σ xᶜ = 1 - σ x`. -/
@[simp, grind =]
lemma map_compl (σ : State A) (x : A) : σ xᶜ = 1 - σ x := by
  have h := σ.map_sup_of_disjoint (disjoint_compl_right : Disjoint x xᶜ)
  rw [sup_compl_eq_top, σ.map_top] at h
  linarith

/-- Sum of a state with its complement value equals `1`. -/
lemma add_compl (σ : State A) (x : A) : σ x + σ xᶜ = 1 := by
  rw [σ.map_compl]; ring

/-- Monotonicity of states: `x ≤ y → σ x ≤ σ y`. -/
lemma mono (σ : State A) {x y : A} (hxy : x ≤ y) : σ x ≤ σ y := by
  have hdisj : Disjoint x (y \ x) := disjoint_sdiff_self_right
  have hsup : x ⊔ (y \ x) = y := sup_sdiff_cancel_right hxy
  have hadd := σ.map_sup_of_disjoint hdisj
  rw [hsup] at hadd
  linarith [σ.nonneg (y \ x)]

/-- Difference formula when `x ≤ y`: `σ (y \ x) = σ y - σ x`. -/
lemma map_sdiff (σ : State A) {x y : A} (hxy : x ≤ y) : σ (y \ x) = σ y - σ x := by
  have hdisj : Disjoint x (y \ x) := disjoint_sdiff_self_right
  have hsup : x ⊔ (y \ x) = y := sup_sdiff_cancel_right hxy
  have hadd := σ.map_sup_of_disjoint hdisj
  rw [hsup] at hadd
  linarith

/-- For disjoint `x` and `y`, `σ x + σ y ≤ 1`. -/
lemma add_le_one_of_disjoint (σ : State A) {x y : A} (hxy : Disjoint x y) :
    σ x + σ y ≤ 1 := by
  rw [← σ.map_sup_of_disjoint hxy]
  exact σ.le_one (x ⊔ y)

/-- Inclusion-exclusion for states: `σ (x ⊔ y) + σ (x ⊓ y) = σ x + σ y`. -/
lemma map_sup_add_map_inf (σ : State A) (x y : A) :
    σ (x ⊔ y) + σ (x ⊓ y) = σ x + σ y := by
  have h1 : σ (x ⊔ y) = σ x + σ (y \ x) := by
    conv_lhs => rw [← sup_sdiff_self_right x y]
    exact σ.map_sup_of_disjoint disjoint_sdiff_self_right
  have h2 : σ y = σ (x ⊓ y) + σ (y \ x) := by
    have hdisj : Disjoint (x ⊓ y) (y \ x) :=
      disjoint_sdiff_self_right.mono_left inf_le_left
    have hsup : (x ⊓ y) ⊔ (y \ x) = y := by
      rw [sdiff_eq, inf_comm x y, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    conv_lhs => rw [← hsup]
    exact σ.map_sup_of_disjoint hdisj
  linarith

/-- Finite additivity of a state over any `Finset.SupIndep` family. -/
lemma map_finset_sup (σ : State A) {ι : Type*} (s : Finset ι) {f : ι → A}
    (hf : s.SupIndep f) : σ (s.sup f) = ∑ i ∈ s, σ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [σ.map_bot]
  | insert i s hi ih =>
    have hsi : s.SupIndep f := hf.subset (Finset.subset_insert i s)
    have hdisj : Disjoint (f i) (s.sup f) :=
      hf (Finset.subset_insert i s) (Finset.mem_insert_self i s) hi
    rw [Finset.sup_insert, Finset.sum_insert hi, σ.map_sup_of_disjoint hdisj, ih hsi]

/-- Finite additivity over a pairwise disjoint finite family. -/
lemma map_finset_sup_of_pairwiseDisjoint (σ : State A) {ι : Type*} (s : Finset ι)
    {f : ι → A} (hf : (s : Set ι).PairwiseDisjoint f) :
    σ (s.sup f) = ∑ i ∈ s, σ (f i) :=
  σ.map_finset_sup s hf.supIndep

/-- Pull back a state along any `BoundedLatticeHom B A`. -/
def comp {B : Type*} [BooleanAlgebra B] (σ : State A) (f : BoundedLatticeHom B A) :
    State B where
  toFun b := σ (f b)
  nonneg' b := σ.nonneg (f b)
  le_one' b := σ.le_one (f b)
  map_top' := by rw [BoundedLatticeHomClass.map_top f, σ.map_top]
  map_sup_of_disjoint' {x y} hxy := by
    rw [SupHomClass.map_sup f]
    refine σ.map_sup_of_disjoint (disjoint_iff.mpr ?_)
    rw [← InfHomClass.map_inf f, hxy.eq_bot, BoundedLatticeHomClass.map_bot f]

@[simp, grind =]
lemma comp_apply {B : Type*} [BooleanAlgebra B] (σ : State A) (f : BoundedLatticeHom B A)
    (b : B) : σ.comp f b = σ (f b) := by rfl

/-- Restriction of a state to a Boolean subalgebra `B : BooleanSubalgebra A`. -/
def restrict (σ : State A) (B : BooleanSubalgebra A) : State B :=
  σ.comp B.subtype

@[simp, grind =]
lemma restrict_apply (σ : State A) (B : BooleanSubalgebra A) (b : B) :
    σ.restrict B b = σ b.1 := by rfl

/-- Boolean indicator `Bool → ℝ` mapping `false ↦ 0` and `true ↦ 1`. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional unfolding of `State.boolToReal`. -/
lemma boolToReal_def (b : Bool) : boolToReal b = if b then 1 else 0 := by rfl

@[simp, grind =]
lemma boolToReal_false : boolToReal false = 0 := by rfl

@[simp, grind =]
lemma boolToReal_true : boolToReal true = 1 := by rfl

/-- Values of `boolToReal` are `0` or `1`. -/
lemma boolToReal_mem_zero_one (b : Bool) : boolToReal b = 0 ∨ boolToReal b = 1 := by
  cases b <;> simp

/-- Complementation law `boolToReal (!b) = 1 - boolToReal b`. -/
lemma boolToReal_compl (b : Bool) : boolToReal (!b) = 1 - boolToReal b := by
  cases b <;> norm_num

/-- Order preservation of `boolToReal`. -/
lemma boolToReal_le_iff {b₁ b₂ : Bool} : boolToReal b₁ ≤ boolToReal b₂ ↔ b₁ ≤ b₂ := by
  cases b₁ <;> cases b₂ <;> norm_num

/-- Every homomorphism `η : BoundedLatticeHom A Bool` induces a `{0, 1}`-valued state on `A`. -/
def ofBoolHom (η : BoundedLatticeHom A Bool) : State A where
  toFun x := boolToReal (η x)
  nonneg' x := by cases η x <;> norm_num
  le_one' x := by cases η x <;> norm_num
  map_top' := by simp
  map_sup_of_disjoint' {x y} hxy := by
    have hinf : η (x ⊓ y) = false := by
      rw [hxy.eq_bot, BoundedLatticeHomClass.map_bot η]; rfl
    rw [InfHomClass.map_inf η] at hinf
    rw [SupHomClass.map_sup η]
    have hcases : η x = true ∧ η y = true → False := fun ⟨hx, hy⟩ ↦ by
      rw [hx, hy] at hinf; exact Bool.false_ne_true hinf.symm
    cases hx : η x <;> cases hy : η y <;> simp_all [boolToReal]

@[simp, grind =]
lemma ofBoolHom_apply (η : BoundedLatticeHom A Bool) (x : A) :
    ofBoolHom η x = boolToReal (η x) := by rfl

/-- `State.ofBoolHom` is injective. -/
lemma ofBoolHom_injective : Function.Injective (ofBoolHom (A := A)) := by
  intro η₁ η₂ h
  ext x
  have hx := DFunLike.congr_fun h x
  simp only [ofBoolHom_apply] at hx
  cases h₁ : η₁ x <;> cases h₂ : η₂ x <;> simp_all [boolToReal]

end State

end StateDefs

section StateSpaceAndExtensions

/-- The set of functions `A → ℝ` realizing states of `A`, i.e., `S(A) ⊆ [0, 1]^A ⊆ ℝ^A`. -/
def stateSpace (A : Type*) [BooleanAlgebra A] : Set (A → ℝ) :=
  {f : A → ℝ | (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ f ⊤ = 1 ∧
    ∀ x y : A, Disjoint x y → f (x ⊔ y) = f x + f y}

/-- Equivalence between `State A` and `stateSpace A`. -/
def stateEquivStateSpace (A : Type*) [BooleanAlgebra A] : State A ≃ stateSpace A where
  toFun σ := ⟨σ, ⟨fun x ↦ σ.mem_Icc x, σ.map_top, fun _ _ h ↦ σ.map_sup_of_disjoint h⟩⟩
  invFun f :=
    { toFun := f.1
      nonneg' := fun x ↦ (f.2.1 x).1
      le_one' := fun x ↦ (f.2.1 x).2
      map_top' := f.2.2.1
      map_sup_of_disjoint' := fun {x y} h ↦ f.2.2.2 x y h }
  left_inv _ := rfl
  right_inv _ := rfl

variable {A : Type*} [BooleanAlgebra A]

/-- Membership characterization for `stateSpace A`. -/
lemma mem_stateSpace_iff {f : A → ℝ} :
    f ∈ stateSpace A ↔ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ f ⊤ = 1 ∧
      ∀ x y : A, Disjoint x y → f (x ⊔ y) = f x + f y := Iff.rfl

@[simp, grind =]
lemma coe_stateEquivStateSpace_apply (σ : State A) :
    ((stateEquivStateSpace A σ : stateSpace A) : A → ℝ) = σ := by rfl

@[simp, grind =]
lemma stateEquivStateSpace_symm_apply (f : stateSpace A) (x : A) :
    ((stateEquivStateSpace A).symm f) x = f.1 x := by rfl

end StateSpaceAndExtensions

section StateSpaceTopology

/-- The state space `stateSpace A` is closed in the product topology on `A → ℝ`. -/
theorem isClosed_stateSpace (A : Type*) [BooleanAlgebra A] : IsClosed (stateSpace A) := by
  have heq : stateSpace A =
      (⋂ x : A, {f : A → ℝ | f x ∈ Set.Icc (0 : ℝ) 1}) ∩
      {f : A → ℝ | f ⊤ = 1} ∩
      ⋂ (x : A) (y : A) (_ : Disjoint x y), {f : A → ℝ | f (x ⊔ y) = f x + f y} := by
    ext f
    simp only [stateSpace, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.mem_Icc]
    tauto
  rw [heq]
  refine (IsClosed.inter ?_ ?_).inter ?_
  · exact isClosed_iInter fun x ↦ isClosed_Icc.preimage (continuous_apply x)
  · exact isClosed_eq (continuous_apply (⊤ : A)) continuous_const
  · refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq (continuous_apply (x ⊔ y))
      ((continuous_apply x).add (continuous_apply y))

/-- The state space `stateSpace A` is compact in the product topology (via Tychonoff). -/
theorem isCompact_stateSpace (A : Type*) [BooleanAlgebra A] : IsCompact (stateSpace A) := by
  have hcube : IsCompact (Set.pi Set.univ fun _ : A ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hcube.of_isClosed_subset (isClosed_stateSpace A) fun f hf x _ ↦ hf.1 x

/-- The state space `stateSpace A` is convex in `A → ℝ`. -/
theorem convex_stateSpace (A : Type*) [BooleanAlgebra A] : Convex ℝ (stateSpace A) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun x ↦ ?_, ?_, fun x y hxy ↦ ?_⟩
  · have hfx := hf.1 x
    have hgx := hg.1 x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
    constructor
    · nlinarith [hfx.1, hgx.1]
    · nlinarith [hfx.2, hgx.2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.2.1, hg.2.1]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.2.2 x y hxy, hg.2.2 x y hxy]
    ring

end StateSpaceTopology

section ExtensionsAndNonempty

/-- The set of states of `A` (realized in `A → ℝ`) extending a function `β : E → ℝ` on a
subset `E : Set A`. -/
def stateExtensions {A : Type*} [BooleanAlgebra A] {E : Set A} (β : E → ℝ) : Set (A → ℝ) :=
  {f ∈ stateSpace A | ∀ h : E, f h.1 = β h}

/-- The set `S_β(h) = {σ(h) | σ ∈ S_β}` of values at `h : A` of all states extending `β`. -/
def stateExtensionValues {A : Type*} [BooleanAlgebra A] {E : Set A} (β : E → ℝ) (h : A) :
    Set ℝ :=
  {r : ℝ | ∃ σ : State A, (∀ e : E, σ e.1 = β e) ∧ σ h = r}

/-- Any nontrivial Boolean algebra admits at least one state (via Stone spectrum ultrafilters). -/
theorem nonempty_state (A : Type*) [BooleanAlgebra A] [Nontrivial A] : Nonempty (State A) := by
  obtain ⟨U⟩ := (StoneSpectrum.nonempty_iff_nontrivial (B := A)).mpr inferInstance
  let η := BooleanAlgebra.primePFilterEquivBoolHom A ⟨U.toPFilter, U.isPrime⟩
  exact ⟨State.ofBoolHom η⟩

variable {A : Type*} [BooleanAlgebra A]

lemma mem_stateExtensions_iff {E : Set A} {β : E → ℝ} {f : A → ℝ} :
    f ∈ stateExtensions β ↔ f ∈ stateSpace A ∧ ∀ h : E, f h.1 = β h := Iff.rfl

/-- `stateExtensions β` is closed in `A → ℝ`. -/
theorem isClosed_stateExtensions {E : Set A} (β : E → ℝ) : IsClosed (stateExtensions β) := by
  have heq : stateExtensions β =
      stateSpace A ∩ ⋂ h : E, {f : A → ℝ | f h.1 = β h} := by
    ext f; simp [stateExtensions]
  rw [heq]
  exact (isClosed_stateSpace A).inter
    (isClosed_iInter fun h ↦ isClosed_eq (continuous_apply h.1) continuous_const)

/-- `stateExtensions β` is compact in `A → ℝ`. -/
theorem isCompact_stateExtensions {E : Set A} (β : E → ℝ) : IsCompact (stateExtensions β) :=
  (isCompact_stateSpace A).of_isClosed_subset (isClosed_stateExtensions β) fun _ hf ↦ hf.1

/-- `stateExtensions β` is convex in `A → ℝ`. -/
theorem convex_stateExtensions {E : Set A} (β : E → ℝ) : Convex ℝ (stateExtensions β) := by
  intro f hf g hg a b ha hb hab
  refine ⟨convex_stateSpace A hf.1 hg.1 ha hb hab, fun h ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.2 h, hg.2 h]
  calc a * β h + b * β h = (a + b) * β h := by ring
  _ = β h := by rw [hab, one_mul]

lemma mem_stateExtensionValues_iff {E : Set A} {β : E → ℝ} {h : A} {r : ℝ} :
    r ∈ stateExtensionValues β h ↔ ∃ σ : State A, (∀ e : E, σ e.1 = β e) ∧ σ h = r := Iff.rfl

/-- `stateExtensionValues β h` is the image of `stateExtensions β` under evaluation at `h`. -/
lemma stateExtensionValues_eq_image {E : Set A} (β : E → ℝ) (h : A) :
    stateExtensionValues β h = (fun f : A → ℝ ↦ f h) '' stateExtensions β := by
  ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, ⟨(stateEquivStateSpace A σ).2, hσ⟩, rfl⟩
  · rintro ⟨f, ⟨hfS, hfβ⟩, rfl⟩
    exact ⟨(stateEquivStateSpace A).symm ⟨f, hfS⟩, hfβ, rfl⟩

end ExtensionsAndNonempty

section ConsistencyDefs

/-- A partial book `β : E → ℝ` on `E : Finset A` is **inconsistent in `A`** if there exists a
real betting function `s : E → ℝ` yielding strictly negative bookmaker balance against every
homomorphism `η : BoundedLatticeHom A Bool`. -/
def IsInconsistent (A : Type*) [BooleanAlgebra A] {E : Finset A} (β : E → ℝ) : Prop :=
  ∃ s : E → ℝ, ∀ η : BoundedLatticeHom A Bool,
    ∑ h : E, s h * (β h - State.boolToReal (η h.1)) < 0

/-- A partial book `β : E → ℝ` on a finite subset `E : Finset A` is **consistent in `A`** if it is
not inconsistent in `A`. -/
def IsConsistent (A : Type*) [BooleanAlgebra A] {E : Finset A} (β : E → ℝ) : Prop :=
  ¬ IsInconsistent A β

/-- A total function `f : A → ℝ` is **finitely consistent** if every finite restriction of `f` to
`E : Finset A` is consistent in `A`. -/
def IsFinitelyConsistent (A : Type*) [BooleanAlgebra A] (f : A → ℝ) : Prop :=
  ∀ E : Finset A, IsConsistent A (fun h : E ↦ f h.1)

variable {A : Type*} [BooleanAlgebra A]

lemma isInconsistent_iff {E : Finset A} {β : E → ℝ} :
    IsInconsistent A β ↔ ∃ s : E → ℝ, ∀ η : BoundedLatticeHom A Bool,
      ∑ h : E, s h * (β h - State.boolToReal (η h.1)) < 0 := Iff.rfl

lemma isConsistent_iff {E : Finset A} {β : E → ℝ} :
    IsConsistent A β ↔ ∀ s : E → ℝ, ∃ η : BoundedLatticeHom A Bool,
      0 ≤ ∑ h : E, s h * (β h - State.boolToReal (η h.1)) := by
  simp [IsConsistent, IsInconsistent]

lemma isFinitelyConsistent_iff {f : A → ℝ} :
    IsFinitelyConsistent A f ↔ ∀ E : Finset A, IsConsistent A (fun h : E ↦ f h.1) := Iff.rfl

/-- A consistent book on any finite set implies existence of at least one `Bool`-homomorphism. -/
lemma IsConsistent.nonempty_boolHom {E : Finset A} {β : E → ℝ} (hβ : IsConsistent A β) :
    Nonempty (BoundedLatticeHom A Bool) := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hβ ⟨0, fun η ↦ (h.false η).elim⟩

/-- Consistency of `β` implies `β h ∈ [0, 1]`. -/
lemma isConsistent_mem_Icc {E : Finset A} {β : E → ℝ}
    (hβ : IsConsistent A β) (h : E) : β h ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have h1 := (isConsistent_iff.mp hβ) (fun e ↦ if e = h then 1 else 0)
  have h2 := (isConsistent_iff.mp hβ) (fun e ↦ if e = h then -1 else 0)
  rcases h1 with ⟨η₁, hη₁⟩
  rcases h2 with ⟨η₂, hη₂⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hη₁ hη₂
  have hb₁ := State.boolToReal_mem_zero_one (η₁ h.1)
  have hb₂ := State.boolToReal_mem_zero_one (η₂ h.1)
  constructor
  · rcases hb₁ with h0 | h1' <;> linarith
  · rcases hb₂ with h0 | h1' <;> linarith

/-- Every `{0, 1}`-valued Boolean homomorphism restricts to a consistent book on any finite set. -/
lemma State.ofBoolHom_isConsistent (η : BoundedLatticeHom A Bool) (E : Finset A) :
    IsConsistent A (fun h : E ↦ State.ofBoolHom η h.1) := by
  intro ⟨s, hs⟩
  have hη := hs η
  simp only [State.ofBoolHom_apply, sub_self, mul_zero, Finset.sum_const_zero] at hη
  linarith

end ConsistencyDefs

end Papers.arxiv_2107_00250
