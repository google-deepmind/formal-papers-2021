module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wang, "First-Order Modal
   $\xi$-Calculus: On the Aspects of Application and Bisimulation", arXiv:2110.07689 (v4),
   https://arxiv.org/abs/2110.07689. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07689.Syntax
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Genealogical Kripke Models and Semantics of $\mathrm{FOMC}$

This module formalizes genealogical Kripke models, well-foundedness of the vertical child
hierarchy, recursive semantics of First-Order Modal $\xi$-Calculus ($\mathrm{FOMC}$),
well-definedness of semantics on $\mathrm{FOMC}$-sentences, and image-finiteness from Sections 2
and 4 of Xinyu Wang, *First-Order Modal $\xi$-Calculus: On the Aspects of Application and
Bisimulation* (`arXiv:2110.07689v4`):

- **Genealogical Kripke models (`GenealogicalKripkeModel`, `KripkeModel`)**: inductive tree-like
  hierarchy of Kripke models `(World, rel, val, Child, childWorld, child, assign, trans)` with
  non-empty world sets, local constant assignments `assign`, and state-tracking maps `trans` into
  child models.
- **No infinite descending chains (`ChildRel`, `wellFounded_childRel`,
  `no_infinite_descending_chain`)**: well-foundedness of the vertical child relation and
  nonexistence of infinite downward chains $\mathcal{M}_{i+1} \in N_{\mathcal{M}_i}$.
- **Recursive semantics and well-definedness (`eval`, `Models`, `EvalOK`, `IsSemanticValuation`,
  `semantics_wellDefined`)**: well-founded evaluation of $\mathrm{FOMC}$-sentences over
  model-variable environments `ModelEnv` and formula-variable environments `FormulaEnv`, together
  with definedness of variable lookups and uniqueness of the semantic valuation.
- **Image-finiteness and constant lifting (`RelIter`, `IsImageFinite`, `KripkeModel.liftConst`)**:
  horizontal and vertical image-finiteness and semantic invariance under constant-symbol lifting.

## Main declarations

- `Papers.arxiv_2110_07689.GenealogicalKripkeModel`, `Papers.arxiv_2110_07689.KripkeModel`:
  genealogical Kripke models.
- `Papers.arxiv_2110_07689.ChildRel`, `Papers.arxiv_2110_07689.wellFounded_childRel`,
  `Papers.arxiv_2110_07689.no_infinite_descending_chain`: well-foundedness and nonexistence of
  infinite downward chains.
- `Papers.arxiv_2110_07689.eval`, `Papers.arxiv_2110_07689.Models`: recursive semantics and
  satisfaction relation $\mathcal{M}, s \vDash \varphi$.
- `Papers.arxiv_2110_07689.EvalOK`, `Papers.arxiv_2110_07689.IsSemanticValuation`,
  `Papers.arxiv_2110_07689.semantics_wellDefined`: definedness and uniqueness of semantics on
  $\mathrm{FOMC}$-sentences.
- `Papers.arxiv_2110_07689.IsImageFinite`: recursive horizontal and vertical image-finiteness.

## Source correspondence

- `main.tex`: `GenealogicalKripkeModel`,
  `KripkeModel`.
- `main.tex`: `ChildRel`,
  `wellFounded_childRel`, `no_self_child`, `no_infinite_descending_chain`.
- `main.tex`: `ModelEnv`, `FormulaEnv`, `eval`,
  `Models`.
- `main.tex`: `FormulaEnvOK`, `EvalOK`,
  `IsSemanticValuation`, `isSemanticValuation_eval`, `isSemanticValuation_unique`,
  `semantics_wellDefined`.
- `main.tex` (Section 4, Image-Finite Genealogical Kripke Model):
  `RelIter`, `IsImageFinite`, `IsImageFinite.relIter_finite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_07689

universe u v w w'

/-- A genealogical Kripke model over propositional letters `P` and
constant symbols `C`, indexed by its world type `World : Type w`. -/
inductive GenealogicalKripkeModel (P : Type u) (C : Type v) :
    Type w → Type (max u v (w + 1)) where
  /-- Construct a genealogical Kripke model from a non-empty world set `World`, accessibility
  relation `rel`, valuation `val`, child index type `Child`, child world types `childWorld`,
  child models `child`, partial local-constant assignment `assign`, and state-tracking map
  `trans`. -/
  | mk {World : Type w}
      (nonempty : Nonempty World)
      (rel : World → World → Prop)
      (val : P → World → Prop)
      (Child : Type w)
      (childWorld : Child → Type w)
      (child : ∀ i : Child, GenealogicalKripkeModel P C (childWorld i))
      (assign : World → C → Option Child)
      (trans : World → ∀ i : Child, childWorld i) :
      GenealogicalKripkeModel P C World

namespace GenealogicalKripkeModel

variable {P : Type u} {C : Type v} {W : Type w}

/-- Witness that the world type of `M` is non-empty. -/
abbrev nonempty : GenealogicalKripkeModel P C W → Nonempty W
  | .mk h _ _ _ _ _ _ _ => h

/-- Horizontal accessibility relation $R_\mathcal{M}$ on worlds. -/
abbrev rel : GenealogicalKripkeModel P C W → (W → W → Prop)
  | .mk _ r _ _ _ _ _ _ => r

/-- Propositional valuation $V_\mathcal{M} : \mathbf{P} \to \mathcal{P}(S_\mathcal{M})$. -/
abbrev val : GenealogicalKripkeModel P C W → (P → W → Prop)
  | .mk _ _ v _ _ _ _ _ => v

/-- Index type of children models $N_\mathcal{M}$. -/
abbrev Child : GenealogicalKripkeModel P C W → Type w
  | .mk _ _ _ Ch _ _ _ _ => Ch

/-- World type of each child model indexed by `Child`. -/
abbrev childWorld (M : GenealogicalKripkeModel P C W) : M.Child → Type w :=
  match M with
  | .mk _ _ _ _ cW _ _ _ => cW

/-- Child genealogical Kripke model indexed by `i : M.Child`. -/
abbrev child (M : GenealogicalKripkeModel P C W) :
    ∀ i : M.Child, GenealogicalKripkeModel P C (M.childWorld i) :=
  match M with
  | .mk _ _ _ _ _ ch _ _ => ch

/-- Partial local-constant assignment
$I_\mathcal{M} : S_\mathcal{M} \times \mathbf{C} \rightharpoonup N_\mathcal{M}$. -/
abbrev assign (M : GenealogicalKripkeModel P C W) : W → C → Option M.Child :=
  match M with
  | .mk _ _ _ _ _ _ a _ => a

/-- Child-state tracking function $T_\mathcal{M}(s, \mathcal{N}) \in S_\mathcal{N}$. -/
abbrev trans (M : GenealogicalKripkeModel P C W) : W → ∀ i : M.Child, M.childWorld i :=
  match M with
  | .mk _ _ _ _ _ _ _ t => t

/-- Lift a genealogical Kripke model along `Sum.inl : C → C ⊕ A` by setting all fresh constants
`Sum.inr a` to `none`. -/
def liftConst (A : Type w') :
    {W : Type w} → GenealogicalKripkeModel P C W → GenealogicalKripkeModel P (C ⊕ A) W
  | _, .mk nonempty rel val Child childWorld child assign trans =>
    .mk nonempty rel val Child childWorld
      (fun i ↦ (child i).liftConst A)
      (fun s c ↦ match c with | .inl c₀ => assign s c₀ | .inr _ => none)
      trans

/-- Canonical map sending child indices of `M` to child indices of `M.liftConst A`. -/
def liftChild (A : Type w') :
    {W : Type w} → (M : GenealogicalKripkeModel P C W) → M.Child → (M.liftConst A).Child
  | _, .mk _ _ _ _ _ _ _ _, i => i

/-- Canonical map sending child indices of `M.liftConst A` back to child indices of `M`. -/
def unliftChild (A : Type w') :
    {W : Type w} → (M : GenealogicalKripkeModel P C W) → (M.liftConst A).Child → M.Child
  | _, .mk _ _ _ _ _ _ _ _, i => i

@[simp]
theorem unliftChild_liftChild (A : Type w') (M : GenealogicalKripkeModel P C W) (i : M.Child) :
    M.unliftChild A (M.liftChild A i) = i := by
  cases M; rfl

@[simp]
theorem liftChild_unliftChild (A : Type w') (M : GenealogicalKripkeModel P C W)
    (i : (M.liftConst A).Child) :
    M.liftChild A (M.unliftChild A i) = i := by
  cases M; rfl

@[simp]
theorem rel_liftConst (A : Type w') (M : GenealogicalKripkeModel P C W) :
    (M.liftConst A).rel = M.rel := by
  cases M; rfl

@[simp]
theorem val_liftConst (A : Type w') (M : GenealogicalKripkeModel P C W) :
    (M.liftConst A).val = M.val := by
  cases M; rfl

@[simp]
theorem assign_liftConst_inl (A : Type w') (M : GenealogicalKripkeModel P C W)
    (s : W) (c : C) :
    (M.liftConst A).assign s (.inl c) = (M.assign s c).map (M.liftChild A) := by
  cases M with
  | mk nonempty rel val Child childWorld child assign trans =>
    have h : liftChild A (mk nonempty rel val Child childWorld child assign trans) = id := rfl
    rw [h]
    simp [liftConst]

@[simp]
theorem assign_liftConst_inr (A : Type w') (M : GenealogicalKripkeModel P C W)
    (s : W) (a : A) :
    (M.liftConst A).assign s (.inr a) = none := by
  cases M; rfl

end GenealogicalKripkeModel

/-- A bundled genealogical Kripke model pairing a world type `World : Type w` with a
`GenealogicalKripkeModel P C World`. -/
abbrev KripkeModel (P : Type u) (C : Type v) :=
  Σ World : Type w, GenealogicalKripkeModel P C World

namespace KripkeModel

variable {P : Type u} {C : Type v}

/-- Construct a bundled `KripkeModel` from its components. -/
abbrev mk' {World : Type w}
    (nonempty : Nonempty World)
    (rel : World → World → Prop)
    (val : P → World → Prop)
    (Child : Type w)
    (childWorld : Child → Type w)
    (child : ∀ i : Child, GenealogicalKripkeModel P C (childWorld i))
    (assign : World → C → Option Child)
    (trans : World → ∀ i : Child, childWorld i) :
    KripkeModel P C :=
  ⟨World, .mk nonempty rel val Child childWorld child assign trans⟩

/-- World carrier $S_\mathcal{M}$ of `M`. -/
abbrev World (M : KripkeModel P C) : Type w := M.1

/-- Underlying `GenealogicalKripkeModel` structure of `M`. -/
abbrev model (M : KripkeModel P C) : GenealogicalKripkeModel P C M.World := M.2

/-- Nonemptiness witness for `M.World`. -/
abbrev nonempty (M : KripkeModel P C) : Nonempty M.World := M.2.nonempty

/-- Accessibility relation $R_\mathcal{M}$. -/
abbrev rel (M : KripkeModel P C) : M.World → M.World → Prop := M.2.rel

/-- Valuation $V_\mathcal{M}$. -/
abbrev val (M : KripkeModel P C) : P → M.World → Prop := M.2.val

/-- Child index type $N_\mathcal{M}$. -/
abbrev Child (M : KripkeModel P C) : Type w := M.2.Child

/-- World carrier of child `i : M.Child`. -/
abbrev childWorld (M : KripkeModel P C) : M.Child → Type w := M.2.childWorld

/-- Underlying `GenealogicalKripkeModel` of child `i : M.Child`. -/
abbrev child (M : KripkeModel P C) :
    ∀ i : M.Child, GenealogicalKripkeModel P C (M.childWorld i) := M.2.child

/-- Bundled child `KripkeModel` indexed by `i : M.Child`. -/
abbrev childModel (M : KripkeModel P C) (i : M.Child) : KripkeModel P C :=
  ⟨M.childWorld i, M.child i⟩

/-- Partial local-constant assignment $I_\mathcal{M}$. -/
abbrev assign (M : KripkeModel P C) : M.World → C → Option M.Child := M.2.assign

/-- State-tracking function $T_\mathcal{M}$. -/
abbrev trans (M : KripkeModel P C) : M.World → ∀ i : M.Child, M.childWorld i := M.2.trans

/-- Default one-world genealogical Kripke model. -/
instance instInhabited : Inhabited (KripkeModel.{u, v, w} P C) :=
  ⟨mk' ⟨PUnit.unit⟩ (fun _ _ ↦ False) (fun _ _ ↦ False) PEmpty.{w + 1} PEmpty.elim
    (fun i ↦ PEmpty.elim i) (fun _ _ ↦ none) (fun _ i ↦ PEmpty.elim i)⟩

/-- Nontriviality of `KripkeModel`: two one-world models differing on their propositional
valuation are distinct. -/
instance instNontrivial : Nontrivial (KripkeModel.{u, v, w} P C) := by
  refine ⟨⟨mk' ⟨PUnit.unit⟩ (fun _ _ ↦ False) (fun _ _ ↦ False) PEmpty.{w + 1} PEmpty.elim
      (fun i ↦ PEmpty.elim i) (fun _ _ ↦ none) (fun _ i ↦ PEmpty.elim i),
    mk' ⟨PUnit.unit⟩ (fun _ _ ↦ False) (fun _ _ ↦ False) PUnit.{w + 1} (fun _ ↦ PUnit.{w + 1})
      (fun _ ↦ .mk ⟨PUnit.unit⟩ (fun _ _ ↦ False) (fun _ _ ↦ False) PEmpty.{w + 1} PEmpty.elim
        (fun i ↦ PEmpty.elim i) (fun _ _ ↦ none) (fun _ i ↦ PEmpty.elim i))
      (fun _ _ ↦ none) (fun _ _ ↦ PUnit.unit), fun h ↦ ?_⟩⟩
  injection h with _ hm
  injection hm with _ _ _ hchild
  exact PEmpty.elim (cast hchild.symm PUnit.unit)

/-- Lift a bundled `KripkeModel P C` along `Sum.inl : C → C ⊕ A`. -/
abbrev liftConst (M : KripkeModel.{u, v, w} P C) (A : Type w') :
    KripkeModel.{u, max v w', w} P (C ⊕ A) :=
  ⟨M.World, M.2.liftConst A⟩

@[simp]
theorem rel_liftConst (M : KripkeModel.{u, v, w} P C) (A : Type w') :
    (M.liftConst A).rel = M.rel :=
  M.2.rel_liftConst A

@[simp]
theorem val_liftConst (M : KripkeModel.{u, v, w} P C) (A : Type w') :
    (M.liftConst A).val = M.val :=
  M.2.val_liftConst A

@[simp]
theorem assign_liftConst_inl (M : KripkeModel.{u, v, w} P C) (A : Type w')
    (s : M.World) (c : C) :
    (M.liftConst A).assign s (.inl c) = (M.assign s c).map (M.2.liftChild A) :=
  M.2.assign_liftConst_inl A s c

@[simp]
theorem assign_liftConst_inr (M : KripkeModel.{u, v, w} P C) (A : Type w')
    (s : M.World) (a : A) :
    (M.liftConst A).assign s (.inr a) = none :=
  M.2.assign_liftConst_inr A s a

end KripkeModel

section WellFoundedness

variable {P : Type u} {C : Type v}

/-- Direct vertical child relation `ChildRel N M` ($\mathcal{N} \in N_\mathcal{M}$). -/
def ChildRel (N M : KripkeModel.{u, v, w} P C) : Prop :=
  ∃ i : M.Child, M.childModel i = N

/-- Unfolding characterization of `ChildRel`. -/
@[simp, grind =]
theorem childRel_iff {N M : KripkeModel.{u, v, w} P C} :
    ChildRel N M ↔ ∃ i : M.Child, M.childModel i = N := Iff.rfl

/-- Every child model `M.childModel i` stands in `ChildRel` to `M`. -/
theorem childRel_childModel (M : KripkeModel.{u, v, w} P C) (i : M.Child) :
    ChildRel (M.childModel i) M :=
  ⟨i, rfl⟩

/-- `ChildRel` is well-founded. -/
theorem wellFounded_childRel : WellFounded (ChildRel (P := P) (C := C)) := by
  refine ⟨fun ⟨W, m⟩ ↦ ?_⟩
  induction m with
  | mk nonempty rel val Child childWorld child assign trans ih =>
    refine Acc.intro _ fun N hN ↦ ?_
    rcases hN with ⟨i, rfl⟩
    exact ih i

/-- No genealogical Kripke model is a child of itself ($\mathcal{M} \notin N_\mathcal{M}$). -/
theorem no_self_child (M : KripkeModel.{u, v, w} P C) (i : M.Child) :
    M.childModel i ≠ M :=
  fun h ↦ wellFounded_childRel.irrefl.irrefl M ⟨i, h⟩

/-- There is no infinite downward chain $\mathcal{M}_0, \mathcal{M}_1, \dots$ with
$\mathcal{M}_{n+1} \in N_{\mathcal{M}_n}$ for all $n \in \mathbb{N}$. -/
theorem no_infinite_descending_chain :
    ¬ ∃ M : ℕ → KripkeModel.{u, v, w} P C, ∀ n : ℕ, ChildRel (M (n + 1)) (M n) := by
  rintro ⟨M, hstep⟩
  have aux : ∀ (x : KripkeModel.{u, v, w} P C), Acc ChildRel x →
      ∀ (seq : ℕ → KripkeModel.{u, v, w} P C), seq 0 = x →
        (∀ n : ℕ, ChildRel (seq (n + 1)) (seq n)) → False := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro seq h0 hs
      exact ih (seq 1) (h0 ▸ hs 0) (fun n ↦ seq (n + 1)) rfl (fun n ↦ hs (n + 1))
  exact aux (M 0) (wellFounded_childRel.apply (M 0)) M rfl hstep

end WellFoundedness

section Semantics

variable {P : Type u} {C : Type v}

/-- Partial interpretation mapping model variables $x \in \mathbb{N}$ to children of `M`. -/
abbrev ModelEnv (M : KripkeModel.{u, v, w} P C) := ℕ → Option M.Child

/-- Empty model-variable interpretation $\emptyset$. -/
def emptyModelEnv (M : KripkeModel.{u, v, w} P C) : ModelEnv M := fun _ ↦ none

@[simp]
theorem emptyModelEnv_apply (M : KripkeModel.{u, v, w} P C) (x : ℕ) :
    emptyModelEnv M x = none := rfl

/-- Update a model-variable interpretation `i[x := idx]`. -/
def updateModelEnv {M : KripkeModel.{u, v, w} P C} (i : ModelEnv M) (x : ℕ)
    (idx : M.Child) : ModelEnv M :=
  fun y ↦ if y = x then some idx else i y

@[simp]
theorem updateModelEnv_self {M : KripkeModel.{u, v, w} P C} (i : ModelEnv M) (x : ℕ)
    (idx : M.Child) :
    updateModelEnv i x idx x = some idx := by
  simp [updateModelEnv]

@[simp]
theorem updateModelEnv_of_ne {M : KripkeModel.{u, v, w} P C} (i : ModelEnv M) {x y : ℕ}
    (hyx : y ≠ x) (idx : M.Child) :
    updateModelEnv i x idx y = i y := by
  simp [updateModelEnv, hyx]

/-- Override a model-variable environment on a list of variables `xs` using
`σ : {y : ℕ // y ∈ xs} → M.Child`. -/
def overrideModelEnv {M : KripkeModel.{u, v, w} P C} (i : ModelEnv M)
    (xs : List ℕ) (σ : {y : ℕ // y ∈ xs} → M.Child) : ModelEnv M :=
  fun y ↦ if h : y ∈ xs then some (σ ⟨y, h⟩) else i y

/-- Definitional expansion of `overrideModelEnv`. -/
lemma overrideModelEnv_def {M : KripkeModel.{u, v, w} P C} (i : ModelEnv M)
    (xs : List ℕ) (σ : {y : ℕ // y ∈ xs} → M.Child) :
    overrideModelEnv i xs σ = fun y ↦ if h : y ∈ xs then some (σ ⟨y, h⟩) else i y := rfl

@[simp]
theorem overrideModelEnv_of_mem {M : KripkeModel.{u, v, w} P C} (i : ModelEnv M)
    {xs : List ℕ} (σ : {y : ℕ // y ∈ xs} → M.Child) {y : ℕ} (hy : y ∈ xs) :
    overrideModelEnv i xs σ y = some (σ ⟨y, hy⟩) := by
  simp [overrideModelEnv, hy]

@[simp]
theorem overrideModelEnv_of_notMem {M : KripkeModel.{u, v, w} P C} (i : ModelEnv M)
    {xs : List ℕ} (σ : {y : ℕ // y ∈ xs} → M.Child) {y : ℕ} (hy : y ∉ xs) :
    overrideModelEnv i xs σ y = i y := by
  simp [overrideModelEnv, hy]

@[simp]
theorem overrideModelEnv_nil {M : KripkeModel.{u, v, w} P C} (i : ModelEnv M)
    (σ : {y : ℕ // y ∈ []} → M.Child) :
    overrideModelEnv i [] σ = i := by
  ext y
  simp [overrideModelEnv]

/-- Cons decomposition of `overrideModelEnv` as updating `x` after overriding `xs`. -/
theorem overrideModelEnv_cons_tail {M : KripkeModel.{u, v, w} P C} (i : ModelEnv M)
    (x : ℕ) (xs : List ℕ) (σ : {y : ℕ // y ∈ x :: xs} → M.Child) :
    overrideModelEnv i (x :: xs) σ =
      updateModelEnv
        (overrideModelEnv i xs fun ⟨y, hy⟩ ↦ σ ⟨y, List.mem_cons_of_mem x hy⟩)
        x (σ ⟨x, List.mem_cons_self⟩) := by
  ext y
  by_cases hyx : y = x
  · subst hyx
    simp [overrideModelEnv]
  · by_cases hy : y ∈ xs
    · simp [overrideModelEnv, hyx, hy]
    · simp [overrideModelEnv, hyx, hy]

/-- Expresses `overrideModelEnv` after `updateModelEnv` as an override on `x :: xs`. -/
theorem overrideModelEnv_cons_update {M : KripkeModel.{u, v, w} P C} (i : ModelEnv M)
    (x : ℕ) (xs : List ℕ) (idx : M.Child) (σ : {y : ℕ // y ∈ xs} → M.Child) :
    overrideModelEnv (updateModelEnv i x idx) xs σ =
      overrideModelEnv i (x :: xs) fun ⟨y, _⟩ ↦
        if hy : y ∈ xs then σ ⟨y, hy⟩ else idx := by
  ext y
  by_cases hy : y ∈ xs
  · have hy' : y ∈ x :: xs := List.mem_cons_of_mem x hy
    simp [overrideModelEnv, hy, hy']
  · by_cases hyx : y = x
    · subst hyx
      simp [overrideModelEnv, hy]
    · simp [overrideModelEnv, hy, hyx]

/-- Specializes `overrideModelEnv_cons_update` to `idx = σ ⟨x, _⟩` on `x :: xs`. -/
theorem overrideModelEnv_cons_eq {M : KripkeModel.{u, v, w} P C} (i : ModelEnv M)
    (x : ℕ) (xs : List ℕ) (σ : {y : ℕ // y ∈ x :: xs} → M.Child) :
    overrideModelEnv (updateModelEnv i x (σ ⟨x, List.mem_cons_self⟩)) xs
      (fun ⟨y, hy⟩ ↦ σ ⟨y, List.mem_cons_of_mem x hy⟩) =
      overrideModelEnv i (x :: xs) σ := by
  rw [overrideModelEnv_cons_update]
  congr 1
  ext ⟨y, hy⟩
  dsimp only
  split_ifs with hy'
  · rfl
  · rcases List.mem_cons.mp hy with rfl | h
    · rfl
    · exact False.elim (hy' h)

/-- Partial interpretation mapping formula variables $X \in \mathbb{N}$ to
$\mathrm{FOMC}$-formulas. -/
abbrev FormulaEnv (P : Type u) (C : Type v) := ℕ → Option (Formula P C)

/-- Empty formula-variable interpretation $\emptyset$. -/
def emptyFormulaEnv (P : Type u) (C : Type v) : FormulaEnv P C := fun _ ↦ none

@[simp]
theorem emptyFormulaEnv_apply (P : Type u) (C : Type v) (X : ℕ) :
    emptyFormulaEnv P C X = none := rfl

/-- Update a formula-variable interpretation `j[X := φ]`. -/
def updateFormulaEnv {P : Type u} {C : Type v} (j : FormulaEnv P C) (X : ℕ)
    (φ : Formula P C) : FormulaEnv P C :=
  fun Y ↦ if Y = X then some φ else j Y

@[simp]
theorem updateFormulaEnv_self {P : Type u} {C : Type v} (j : FormulaEnv P C) (X : ℕ)
    (φ : Formula P C) :
    updateFormulaEnv j X φ X = some φ := by
  simp [updateFormulaEnv]

@[simp]
theorem updateFormulaEnv_of_ne {P : Type u} {C : Type v} (j : FormulaEnv P C) {X Y : ℕ}
    (hYX : Y ≠ X) (φ : Formula P C) :
    updateFormulaEnv j X φ Y = j Y := by
  simp [updateFormulaEnv, hYX]

/-- Lexicographic helper for `Prod.Lex (· < ·) (· < ·)`. -/
theorem prodLex_of_le_of_lt {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ < b₂) :
    Prod.Lex (· < ·) (· < ·) (a₁, b₁) (a₂, b₂) := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · exact Prod.Lex.right _ hb
  · exact Prod.Lex.left _ _ hlt

/-- Termination key `(M, (φ.unguardedFVarCount, φ.size))` for well-founded recursion over
genealogical Kripke models and $\mathrm{FOMC}$-formulas. -/
abbrev EvalKey (P : Type u) (C : Type v) :=
  PSigma (fun _ : KripkeModel.{u, v, w} P C ↦ ℕ × ℕ)

/-- Well-founded lexicographic order on `EvalKey`. -/
def EvalKeyRel : EvalKey.{u, v, w} P C → EvalKey.{u, v, w} P C → Prop :=
  PSigma.Lex ChildRel (fun _ ↦ Prod.Lex (· < ·) (· < ·))

/-- `EvalKeyRel` is well-founded. -/
theorem wellFounded_evalKeyRel : WellFounded (EvalKeyRel (P := P) (C := C)) :=
  WellFounded.psigma_lex wellFounded_childRel
    (fun _ ↦ WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

/-- Decreasing `EvalKeyRel` step when unfolding a formula variable `fvar X` to a guarded `ψ`. -/
theorem evalKeyRel_fvar (M : KripkeModel.{u, v, w} P C) (X : ℕ) {ψ : Formula P C}
    (hlt : ψ.unguardedFVarCount < 1) :
    EvalKeyRel ⟨M, ψ.unguardedFVarCount, ψ.size⟩
      ⟨M, (Formula.fvar X : Formula P C).unguardedFVarCount,
        (Formula.fvar X : Formula P C).size⟩ :=
  PSigma.Lex.right M (Prod.Lex.left _ _ hlt)

/-- Decreasing `EvalKeyRel` step when descending into child `idx` under `queryVar ψ x`. -/
theorem evalKeyRel_queryVar (M : KripkeModel.{u, v, w} P C) (idx : M.Child)
    (ψ : Formula P C) (x : ℕ) :
    EvalKeyRel ⟨M.childModel idx, ψ.unguardedFVarCount, ψ.size⟩
      ⟨M, (ψ.queryVar x).unguardedFVarCount, (ψ.queryVar x).size⟩ :=
  PSigma.Lex.left (r := ChildRel) (s := fun _ ↦ Prod.Lex (· < ·) (· < ·))
    (ψ.unguardedFVarCount, ψ.size)
    ((ψ.queryVar x).unguardedFVarCount, (ψ.queryVar x).size)
    (childRel_childModel M idx)

/-- Decreasing `EvalKeyRel` step when descending into child `idx` under `queryConst ψ c`. -/
theorem evalKeyRel_queryConst (M : KripkeModel.{u, v, w} P C) (idx : M.Child)
    (ψ : Formula P C) (c : C) :
    EvalKeyRel ⟨M.childModel idx, ψ.unguardedFVarCount, ψ.size⟩
      ⟨M, (ψ.queryConst c).unguardedFVarCount, (ψ.queryConst c).size⟩ :=
  PSigma.Lex.left (r := ChildRel) (s := fun _ ↦ Prod.Lex (· < ·) (· < ·))
    (ψ.unguardedFVarCount, ψ.size)
    ((ψ.queryConst c).unguardedFVarCount, (ψ.queryConst c).size)
    (childRel_childModel M idx)

/-- Decreasing `EvalKeyRel` step under negation. -/
theorem evalKeyRel_neg (M : KripkeModel.{u, v, w} P C) (ψ : Formula P C) :
    EvalKeyRel ⟨M, ψ.unguardedFVarCount, ψ.size⟩
      ⟨M, ψ.neg.unguardedFVarCount, ψ.neg.size⟩ :=
  PSigma.Lex.right M (prodLex_of_le_of_lt le_rfl (by simp))

/-- Decreasing `EvalKeyRel` step into the left conjunct of `ψ.and χ`. -/
theorem evalKeyRel_and_left (M : KripkeModel.{u, v, w} P C) (ψ χ : Formula P C) :
    EvalKeyRel ⟨M, ψ.unguardedFVarCount, ψ.size⟩
      ⟨M, (ψ.and χ).unguardedFVarCount, (ψ.and χ).size⟩ :=
  PSigma.Lex.right M (prodLex_of_le_of_lt (by simp) (by simp; omega))

/-- Decreasing `EvalKeyRel` step into the right conjunct of `ψ.and χ`. -/
theorem evalKeyRel_and_right (M : KripkeModel.{u, v, w} P C) (ψ χ : Formula P C) :
    EvalKeyRel ⟨M, χ.unguardedFVarCount, χ.size⟩
      ⟨M, (ψ.and χ).unguardedFVarCount, (ψ.and χ).size⟩ :=
  PSigma.Lex.right M (prodLex_of_le_of_lt (by simp) (by simp; omega))

/-- Decreasing `EvalKeyRel` step under modal box. -/
theorem evalKeyRel_box (M : KripkeModel.{u, v, w} P C) (ψ : Formula P C) :
    EvalKeyRel ⟨M, ψ.unguardedFVarCount, ψ.size⟩
      ⟨M, ψ.box.unguardedFVarCount, ψ.box.size⟩ :=
  PSigma.Lex.right M (prodLex_of_le_of_lt le_rfl (by simp))

/-- Decreasing `EvalKeyRel` step under universal model quantification. -/
theorem evalKeyRel_all (M : KripkeModel.{u, v, w} P C) (x : ℕ) (ψ : Formula P C) :
    EvalKeyRel ⟨M, ψ.unguardedFVarCount, ψ.size⟩
      ⟨M, (Formula.all x ψ).unguardedFVarCount, (Formula.all x ψ).size⟩ :=
  PSigma.Lex.right M (prodLex_of_le_of_lt le_rfl (by simp))

/-- Decreasing `EvalKeyRel` step under $\xi X.\psi$. -/
theorem evalKeyRel_xi (M : KripkeModel.{u, v, w} P C) (X : ℕ) (ψ : Formula P C) :
    EvalKeyRel ⟨M, ψ.unguardedFVarCount, ψ.size⟩
      ⟨M, (Formula.xi X ψ).unguardedFVarCount, (Formula.xi X ψ).size⟩ :=
  PSigma.Lex.right M (prodLex_of_le_of_lt le_rfl (by simp))

/-- Well-founded recursion worker for `eval`. -/
def evalFix :
    ∀ (k : EvalKey.{u, v, w} P C) (M : KripkeModel.{u, v, w} P C) (φ : Formula P C),
      k = ⟨M, φ.unguardedFVarCount, φ.size⟩ →
      ModelEnv M → FormulaEnv P C → Set M.World :=
  @WellFounded.fix (EvalKey.{u, v, w} P C)
    (fun k ↦ ∀ (M : KripkeModel.{u, v, w} P C) (φ : Formula P C),
      k = ⟨M, φ.unguardedFVarCount, φ.size⟩ → ModelEnv M → FormulaEnv P C → Set M.World)
    EvalKeyRel wellFounded_evalKeyRel fun _k rec M φ hk i j ↦
    match φ with
    | Formula.fvar X =>
      match j X with
      | none => ∅
      | some ψ =>
        if hlt : ψ.unguardedFVarCount < 1 then
          rec ⟨M, ψ.unguardedFVarCount, ψ.size⟩
            (hk ▸ evalKeyRel_fvar M X hlt) M ψ rfl i j
        else ∅
    | Formula.top => Set.univ
    | Formula.prop p => {s | M.val p s}
    | Formula.queryVar ψ x =>
      match i x with
      | none => ∅
      | some idx =>
        {s | M.trans s idx ∈
          rec ⟨M.childModel idx, ψ.unguardedFVarCount, ψ.size⟩
            (hk ▸ evalKeyRel_queryVar M idx ψ x)
            (M.childModel idx) ψ rfl (emptyModelEnv _) j}
    | Formula.queryConst ψ c =>
      {s | ∃ idx, M.assign s c = some idx ∧
        M.trans s idx ∈
          rec ⟨M.childModel idx, ψ.unguardedFVarCount, ψ.size⟩
            (hk ▸ evalKeyRel_queryConst M idx ψ c)
            (M.childModel idx) ψ rfl (emptyModelEnv _) j}
    | Formula.neg ψ =>
      (rec ⟨M, ψ.unguardedFVarCount, ψ.size⟩
        (hk ▸ evalKeyRel_neg M ψ) M ψ rfl i j)ᶜ
    | Formula.and ψ χ =>
      rec ⟨M, ψ.unguardedFVarCount, ψ.size⟩
        (hk ▸ evalKeyRel_and_left M ψ χ) M ψ rfl i j ∩
      rec ⟨M, χ.unguardedFVarCount, χ.size⟩
        (hk ▸ evalKeyRel_and_right M ψ χ) M χ rfl i j
    | Formula.box ψ =>
      {s | ∀ t, M.rel s t →
        t ∈ rec ⟨M, ψ.unguardedFVarCount, ψ.size⟩
          (hk ▸ evalKeyRel_box M ψ) M ψ rfl i j}
    | Formula.all x ψ =>
      {s | ∀ idx : M.Child,
        s ∈ rec ⟨M, ψ.unguardedFVarCount, ψ.size⟩
          (hk ▸ evalKeyRel_all M x ψ) M ψ rfl (updateModelEnv i x idx) j}
    | Formula.xi X ψ =>
      rec ⟨M, ψ.unguardedFVarCount, ψ.size⟩
        (hk ▸ evalKeyRel_xi M X ψ) M ψ rfl i (updateFormulaEnv j X ψ)

/-- Denotational semantics
$\llbracket \varphi \rrbracket^\mathcal{M}_{i, j} \subseteq S_\mathcal{M}$. -/
def eval (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (φ : Formula P C) : Set M.World :=
  evalFix ⟨M, φ.unguardedFVarCount, φ.size⟩ M φ rfl i j

/-- Satisfaction relation $\mathcal{M}, s \vDash \varphi$: world `s` belongs to
$\llbracket \varphi \rrbracket^\mathcal{M}_{\emptyset, \emptyset}$. -/
def Models (M : KripkeModel.{u, v, w} P C) (s : M.World) (φ : Formula P C) : Prop :=
  s ∈ eval M (emptyModelEnv M) (emptyFormulaEnv P C) φ

/-- Definitional expansion of `Models`. -/
lemma models_def (M : KripkeModel.{u, v, w} P C) (s : M.World) (φ : Formula P C) :
    Models M s φ = (s ∈ eval M (emptyModelEnv M) (emptyFormulaEnv P C) φ) := rfl

@[simp]
theorem eval_fvar_of_lt (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M)
    (j : FormulaEnv P C) {X : ℕ} {ψ : Formula P C}
    (hj : j X = some ψ) (hlt : ψ.unguardedFVarCount < 1) :
    eval M i j (.fvar X) = eval M i j ψ := by
  dsimp only [eval, evalFix]
  rw [WellFounded.fix_eq]
  simp [hj, hlt]

/-- Formula-variable evaluation step when `ψ` has zero unguarded formula variables. -/
theorem eval_fvar_of_eq (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    {X : ℕ} {ψ : Formula P C} (hj : j X = some ψ) (h0 : ψ.unguardedFVarCount = 0) :
    eval M i j (.fvar X) = eval M i j ψ :=
  eval_fvar_of_lt M i j hj (by omega)

@[simp]
theorem eval_top (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C) :
    eval M i j .top = Set.univ := by
  dsimp only [eval, evalFix]
  rw [WellFounded.fix_eq]

@[simp]
theorem eval_prop (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (p : P) :
    eval M i j (.prop p) = {s | M.val p s} := by
  dsimp only [eval, evalFix]
  rw [WellFounded.fix_eq]

@[simp]
theorem eval_queryVar_of_eq (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (ψ : Formula P C) {x : ℕ} {idx : M.Child} (hi : i x = some idx) :
    eval M i j (.queryVar ψ x) =
      {s | M.trans s idx ∈ eval (M.childModel idx) (emptyModelEnv _) j ψ} := by
  dsimp only [eval, evalFix]
  rw [WellFounded.fix_eq]
  simp [hi]

@[simp]
theorem eval_queryVar_of_none (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (ψ : Formula P C) {x : ℕ} (hi : i x = none) :
    eval M i j (.queryVar ψ x) = ∅ := by
  dsimp only [eval, evalFix]
  rw [WellFounded.fix_eq]
  simp [hi]

@[simp]
theorem eval_queryConst (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (ψ : Formula P C) (c : C) :
    eval M i j (.queryConst ψ c) =
      {s | ∃ idx, M.assign s c = some idx ∧
        M.trans s idx ∈ eval (M.childModel idx) (emptyModelEnv _) j ψ} := by
  dsimp only [eval, evalFix]
  rw [WellFounded.fix_eq]

@[simp]
theorem eval_neg (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (ψ : Formula P C) :
    eval M i j (.neg ψ) = (eval M i j ψ)ᶜ := by
  dsimp only [eval, evalFix]
  rw [WellFounded.fix_eq]

/-- Dual constant query $\neg\text{?`}\neg\psi\text{?}c$ holds at `s` iff either `M.assign s c`
is undefined or the assigned child model satisfies $\psi$ at `M.trans s idx`. -/
theorem eval_neg_queryConst_neg (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M)
    (j : FormulaEnv P C) (ψ : Formula P C) (c : C) :
    eval M i j (.neg (.queryConst (.neg ψ) c)) =
      {s | M.assign s c = none ∨
        ∃ idx, M.assign s c = some idx ∧
          M.trans s idx ∈ eval (M.childModel idx) (emptyModelEnv _) j ψ} := by
  ext s
  simp only [eval_neg, eval_queryConst, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists,
    not_and]
  cases h : M.assign s c with
  | none => simp
  | some idx => simp

@[simp]
theorem eval_and (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (ψ χ : Formula P C) :
    eval M i j (.and ψ χ) = eval M i j ψ ∩ eval M i j χ := by
  dsimp only [eval, evalFix]
  rw [WellFounded.fix_eq]

@[simp]
theorem eval_box (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (ψ : Formula P C) :
    eval M i j (.box ψ) = {s | ∀ t, M.rel s t → t ∈ eval M i j ψ} := by
  dsimp only [eval, evalFix]
  rw [WellFounded.fix_eq]

@[simp]
theorem eval_all (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (x : ℕ) (ψ : Formula P C) :
    eval M i j (.all x ψ) = {s | ∀ idx : M.Child, s ∈ eval M (updateModelEnv i x idx) j ψ} := by
  dsimp only [eval, evalFix]
  rw [WellFounded.fix_eq]

@[simp]
theorem eval_xi (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (X : ℕ) (ψ : Formula P C) :
    eval M i j (.xi X ψ) = eval M i (updateFormulaEnv j X ψ) ψ := by
  dsimp only [eval, evalFix]
  rw [WellFounded.fix_eq]

@[simp]
theorem eval_bot (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C) :
    eval M i j Formula.bot = ∅ := by
  rw [Formula.bot_def, eval_neg, eval_top, Set.compl_univ]

@[simp]
theorem eval_or (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (ψ χ : Formula P C) :
    eval M i j (ψ.or χ) = eval M i j ψ ∪ eval M i j χ := by
  rw [Formula.or_def, eval_neg, eval_and, eval_neg, eval_neg, Set.compl_inter,
    compl_compl, compl_compl]

@[simp]
theorem eval_imp (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (ψ χ : Formula P C) :
    eval M i j (ψ.imp χ) = (eval M i j ψ)ᶜ ∪ eval M i j χ := by
  rw [Formula.imp_def, eval_neg, eval_and, eval_neg, Set.compl_inter, compl_compl]

@[simp]
theorem eval_dia (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (ψ : Formula P C) :
    eval M i j ψ.dia = {s | ∃ t, M.rel s t ∧ t ∈ eval M i j ψ} := by
  ext s
  simp [Formula.dia_def]

@[simp]
theorem eval_ex (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (x : ℕ) (ψ : Formula P C) :
    eval M i j (Formula.ex x ψ) =
      {s | ∃ idx : M.Child, s ∈ eval M (updateModelEnv i x idx) j ψ} := by
  ext s
  simp [Formula.ex_def]

@[simp]
theorem eval_conjList (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (l : List (Formula P C)) :
    eval M i j (Formula.conjList l) = {s | ∀ φ ∈ l, s ∈ eval M i j φ} := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    ext s
    simp [ih]

@[simp]
theorem eval_disjList (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (l : List (Formula P C)) :
    eval M i j (Formula.disjList l) = {s | ∃ φ ∈ l, s ∈ eval M i j φ} := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    ext s
    simp [ih]

/-- Evaluation of iterated universal quantification `Formula.forallList xs φ`. -/
@[simp]
theorem eval_forallList (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (xs : List ℕ) (φ : Formula P C) :
    eval M i j (Formula.forallList xs φ) =
      {s | ∀ σ : {y : ℕ // y ∈ xs} → M.Child,
        s ∈ eval M (overrideModelEnv i xs σ) j φ} := by
  induction xs generalizing i with
  | nil =>
    ext s
    constructor
    · intro hs σ
      simpa using hs
    · intro hs
      simpa using hs (fun ⟨_, h⟩ ↦ False.elim (List.not_mem_nil h))
  | cons x xs ih =>
    ext s
    simp only [Formula.forallList_cons, eval_all, ih, Set.mem_ofPred_eq]
    constructor
    · intro hs σ
      rw [← overrideModelEnv_cons_eq]
      exact hs (σ ⟨x, List.mem_cons_self⟩)
        (fun ⟨y, hy⟩ ↦ σ ⟨y, List.mem_cons_of_mem x hy⟩)
    · intro hs idx σ
      rw [overrideModelEnv_cons_update]
      exact hs fun ⟨y, _⟩ ↦ if hy : y ∈ xs then σ ⟨y, hy⟩ else idx

/-- Evaluation of iterated existential quantification `Formula.existsList xs φ`. -/
@[simp]
theorem eval_existsList (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (xs : List ℕ) (φ : Formula P C) :
    eval M i j (Formula.existsList xs φ) =
      {s | ∃ σ : {y : ℕ // y ∈ xs} → M.Child,
        s ∈ eval M (overrideModelEnv i xs σ) j φ} := by
  induction xs generalizing i with
  | nil =>
    ext s
    constructor
    · intro hs
      exact ⟨fun ⟨_, h⟩ ↦ False.elim (List.not_mem_nil h), by simpa using hs⟩
    · rintro ⟨σ, hs⟩
      simpa using hs
  | cons x xs ih =>
    ext s
    simp only [Formula.existsList_cons, eval_ex, ih, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨idx, σ, hs⟩
      exact ⟨fun ⟨y, _⟩ ↦ if hy : y ∈ xs then σ ⟨y, hy⟩ else idx,
        (overrideModelEnv_cons_update i x xs idx σ).symm ▸ hs⟩
    · rintro ⟨σ, hs⟩
      rw [← overrideModelEnv_cons_eq] at hs
      exact ⟨σ ⟨x, List.mem_cons_self⟩,
        fun ⟨y, hy⟩ ↦ σ ⟨y, List.mem_cons_of_mem x hy⟩, hs⟩

/-- Invariant on formula-variable environments `j`: every bound formula `ψ = j X` is evaluable,
has no free model variables, has zero unguarded formula variables, and has at most `X` free. -/
def FormulaEnvOK (j : FormulaEnv P C) : Prop :=
  ∀ X ψ, j X = some ψ →
    ψ.IsEvaluable ∧ ψ.freeModelVars = ∅ ∧ ψ.unguardedFVarCount = 0 ∧
      ∀ Y ∈ ψ.freeFormulaVars, Y = X

/-- Empty formula environment satisfies `FormulaEnvOK`. -/
theorem formulaEnvOK_empty : FormulaEnvOK (emptyFormulaEnv P C) := by
  intro X ψ h
  simp at h

/-- Reachable evaluation-state invariant: `φ` is evaluable, all free model and
formula variables of `φ` are defined in `(i, j)`, and `j` satisfies `FormulaEnvOK`. -/
structure EvalOK (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (φ : Formula P C) : Prop where
  /-- Subformula well-formedness of `φ`. -/
  evaluable : φ.IsEvaluable
  /-- Every free model variable of `φ` has a defined child in `i`. -/
  modelVars_defined : ∀ x ∈ φ.freeModelVars, (i x).isSome
  /-- Every free formula variable of `φ` has a defined formula in `j`. -/
  formulaVars_defined : ∀ X ∈ φ.freeFormulaVars, (j X).isSome
  /-- Structural environment invariant on `j`. -/
  formulaEnv_ok : FormulaEnvOK j

/-- Every $\mathrm{FOMC}$-sentence satisfies `EvalOK` under empty environments. -/
theorem Formula.IsSentence.evalOK {M : KripkeModel.{u, v, w} P C} {φ : Formula P C}
    (h : φ.IsSentence) : EvalOK M (emptyModelEnv M) (emptyFormulaEnv P C) φ where
  evaluable := h.isEvaluable
  modelVars_defined x hx := by simp [h.no_freeModelVars] at hx
  formulaVars_defined X hX := by simp [h.no_freeFormulaVars] at hX
  formulaEnv_ok := formulaEnvOK_empty

/-- Unfolding `EvalOK` at a formula variable `.fvar X` produces a valid lookup `j X = some ψ`. -/
theorem EvalOK.fvar {M : KripkeModel.{u, v, w} P C} {i : ModelEnv M} {j : FormulaEnv P C}
    {X : ℕ} (h : EvalOK M i j (.fvar X)) :
    ∃ ψ, j X = some ψ ∧ ψ.unguardedFVarCount = 0 ∧ EvalOK M i j ψ := by
  have hsome : (j X).isSome := h.formulaVars_defined X (by change X ∈ ({X} : Finset ℕ); simp)
  rcases Option.isSome_iff_exists.mp hsome with ⟨ψ, hψ⟩
  obtain ⟨hev, hfm, h0, hsub⟩ := h.formulaEnv_ok X ψ hψ
  refine ⟨ψ, hψ, h0, hev, fun x hx ↦ ?_, fun Y hY ↦ ?_, h.formulaEnv_ok⟩
  · simp [hfm] at hx
  · rw [hsub Y hY]; exact hsome

/-- Unfolding `EvalOK` at `.queryVar ψ x` produces a valid child lookup `i x = some idx`. -/
theorem EvalOK.queryVar {M : KripkeModel.{u, v, w} P C} {i : ModelEnv M} {j : FormulaEnv P C}
    {ψ : Formula P C} {x : ℕ} (h : EvalOK M i j (.queryVar ψ x)) :
    ∃ idx, i x = some idx ∧ EvalOK (M.childModel idx) (emptyModelEnv _) j ψ := by
  have hsome : (i x).isSome := h.modelVars_defined x (by simp)
  rcases Option.isSome_iff_exists.mp hsome with ⟨idx, hidx⟩
  have hfm : ψ.freeModelVars = ∅ := h.evaluable.queryVar_closed ψ x (.refl _)
  refine ⟨idx, hidx, h.evaluable.of_isSubformula (.queryVar x (.refl _)),
    fun y hy ↦ by simp [hfm] at hy, fun X hX ↦ h.formulaVars_defined X hX, h.formulaEnv_ok⟩

/-- Descending to a child model at `.queryConst ψ c` preserves `EvalOK`. -/
theorem EvalOK.queryConst {M : KripkeModel.{u, v, w} P C} {i : ModelEnv M} {j : FormulaEnv P C}
    {ψ : Formula P C} {c : C} (h : EvalOK M i j (.queryConst ψ c)) (idx : M.Child) :
    EvalOK (M.childModel idx) (emptyModelEnv _) j ψ := by
  have hfm : ψ.freeModelVars = ∅ := h.evaluable.queryConst_closed ψ c (.refl _)
  refine ⟨h.evaluable.of_isSubformula (.queryConst c (.refl _)),
    fun y hy ↦ by simp [hfm] at hy, fun X hX ↦ h.formulaVars_defined X hX, h.formulaEnv_ok⟩

/-- Negation preserves `EvalOK`. -/
theorem EvalOK.neg {M : KripkeModel.{u, v, w} P C} {i : ModelEnv M} {j : FormulaEnv P C}
    {ψ : Formula P C} (h : EvalOK M i j (.neg ψ)) : EvalOK M i j ψ where
  evaluable := h.evaluable.of_isSubformula (.neg (.refl _))
  modelVars_defined x hx := h.modelVars_defined x (by simpa using hx)
  formulaVars_defined X hX := h.formulaVars_defined X hX
  formulaEnv_ok := h.formulaEnv_ok

/-- Left conjunction preserves `EvalOK`. -/
theorem EvalOK.and_left {M : KripkeModel.{u, v, w} P C} {i : ModelEnv M} {j : FormulaEnv P C}
    {ψ χ : Formula P C} (h : EvalOK M i j (.and ψ χ)) : EvalOK M i j ψ where
  evaluable := h.evaluable.of_isSubformula (.and_left (.refl _))
  modelVars_defined x hx := h.modelVars_defined x (by simp [hx])
  formulaVars_defined X hX := h.formulaVars_defined X (Finset.mem_union_left _ hX)
  formulaEnv_ok := h.formulaEnv_ok

/-- Right conjunction preserves `EvalOK`. -/
theorem EvalOK.and_right {M : KripkeModel.{u, v, w} P C} {i : ModelEnv M} {j : FormulaEnv P C}
    {ψ χ : Formula P C} (h : EvalOK M i j (.and ψ χ)) : EvalOK M i j χ where
  evaluable := h.evaluable.of_isSubformula (.and_right (.refl _))
  modelVars_defined x hx := h.modelVars_defined x (by simp [hx])
  formulaVars_defined X hX := h.formulaVars_defined X (Finset.mem_union_right _ hX)
  formulaEnv_ok := h.formulaEnv_ok

/-- Modal necessity preserves `EvalOK`. -/
theorem EvalOK.box {M : KripkeModel.{u, v, w} P C} {i : ModelEnv M} {j : FormulaEnv P C}
    {ψ : Formula P C} (h : EvalOK M i j (.box ψ)) : EvalOK M i j ψ where
  evaluable := h.evaluable.of_isSubformula (.box (.refl _))
  modelVars_defined x hx := h.modelVars_defined x (by simpa using hx)
  formulaVars_defined X hX := h.formulaVars_defined X hX
  formulaEnv_ok := h.formulaEnv_ok

/-- Universal model quantification preserves `EvalOK` when updating `i` with `idx`. -/
theorem EvalOK.all {M : KripkeModel.{u, v, w} P C} {i : ModelEnv M} {j : FormulaEnv P C}
    {x : ℕ} {ψ : Formula P C} (h : EvalOK M i j (.all x ψ)) (idx : M.Child) :
    EvalOK M (updateModelEnv i x idx) j ψ where
  evaluable := h.evaluable.of_isSubformula (.all x (.refl _))
  modelVars_defined y hy := by
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [updateModelEnv_of_ne i hyx]
      exact h.modelVars_defined y (by simp [hy, hyx])
  formulaVars_defined X hX := h.formulaVars_defined X hX
  formulaEnv_ok := h.formulaEnv_ok

/-- Fixed-point binding $\xi X.\psi$ preserves `EvalOK` when updating `j` with `X := ψ`. -/
theorem EvalOK.xi {M : KripkeModel.{u, v, w} P C} {i : ModelEnv M} {j : FormulaEnv P C}
    {X : ℕ} {ψ : Formula P C} (h : EvalOK M i j (.xi X ψ)) :
    EvalOK M i (updateFormulaEnv j X ψ) ψ := by
  obtain ⟨hfm, hff⟩ := h.evaluable.xi_closed X ψ (.refl _)
  have hevψ : ψ.IsEvaluable := h.evaluable.of_isSubformula (.xi X (.refl _))
  have hfmψ : ψ.freeModelVars = ∅ := hfm
  have h0 : ψ.unguardedFVarCount = 0 :=
    Formula.unguardedFVarCount_eq_zero_of_freeFormulaVarsAux_empty hff
  have hsub : ∀ Y ∈ ψ.freeFormulaVars, Y = X := fun Y hY ↦
    Finset.mem_singleton.mp (Formula.freeFormulaVars_subset_singleton_of_xi hff hY)
  refine ⟨hevψ, fun y hy ↦ by simp [hfmψ] at hy, fun Y hY ↦ by rw [hsub Y hY]; simp,
    fun Y χ hY ↦ ?_⟩
  by_cases hYX : Y = X
  · subst hYX; simp only [updateFormulaEnv_self, Option.some.injEq] at hY; subst hY
    exact ⟨hevψ, hfmψ, h0, hsub⟩
  · rw [updateFormulaEnv_of_ne j hYX] at hY; exact h.formulaEnv_ok Y χ hY

/-- Specification of a semantic valuation satisfying all recursive clauses of
$\mathrm{FOMC}$-semantics on reachable `EvalOK` states. -/
structure IsSemanticValuation
    (sem : ∀ (M : KripkeModel.{u, v, w} P C),
      ModelEnv M → FormulaEnv P C → Formula P C → Set M.World) : Prop where
  /-- Evaluation of a bound formula variable $X$ unfolds `j X = some ψ`. -/
  sem_fvar : ∀ M i j X ψ, EvalOK M i j (.fvar X) → j X = some ψ →
    sem M i j (.fvar X) = sem M i j ψ
  /-- Evaluation of $\top$ is `Set.univ`. -/
  sem_top : ∀ M i j, EvalOK M i j .top → sem M i j .top = Set.univ
  /-- Evaluation of a propositional letter $p$ is `{s | M.val p s}`. -/
  sem_prop : ∀ M i j p, EvalOK M i j (.prop p) → sem M i j (.prop p) = {s | M.val p s}
  /-- Evaluation of a variable query $\text{?`}\psi\text{?}x$ at `i x = some idx`. -/
  sem_queryVar : ∀ M i j ψ x idx, EvalOK M i j (.queryVar ψ x) → i x = some idx →
    sem M i j (.queryVar ψ x) =
      {s | M.trans s idx ∈ sem (M.childModel idx) (emptyModelEnv _) j ψ}
  /-- Evaluation of a constant query $\text{?`}\psi\text{?}c$. -/
  sem_queryConst : ∀ M i j ψ c, EvalOK M i j (.queryConst ψ c) →
    sem M i j (.queryConst ψ c) =
      {s | ∃ idx, M.assign s c = some idx ∧
        M.trans s idx ∈ sem (M.childModel idx) (emptyModelEnv _) j ψ}
  /-- Evaluation of negation $\neg\psi$ is complementation. -/
  sem_neg : ∀ M i j ψ, EvalOK M i j (.neg ψ) → sem M i j (.neg ψ) = (sem M i j ψ)ᶜ
  /-- Evaluation of conjunction $\psi \land \chi$ is intersection. -/
  sem_and : ∀ M i j ψ χ, EvalOK M i j (.and ψ χ) →
    sem M i j (.and ψ χ) = sem M i j ψ ∩ sem M i j χ
  /-- Evaluation of modal necessity $\Box\psi$. -/
  sem_box : ∀ M i j ψ, EvalOK M i j (.box ψ) →
    sem M i j (.box ψ) = {s | ∀ t, M.rel s t → t ∈ sem M i j ψ}
  /-- Evaluation of universal model quantification $\forall x.\psi$. -/
  sem_all : ∀ M i j x ψ, EvalOK M i j (.all x ψ) →
    sem M i j (.all x ψ) = {s | ∀ idx : M.Child, s ∈ sem M (updateModelEnv i x idx) j ψ}
  /-- Evaluation of fixed-point binding $\xi X.\psi$. -/
  sem_xi : ∀ M i j X ψ, EvalOK M i j (.xi X ψ) →
    sem M i j (.xi X ψ) = sem M i (updateFormulaEnv j X ψ) ψ

/-- `eval` satisfies `IsSemanticValuation`. -/
theorem isSemanticValuation_eval : IsSemanticValuation (eval (P := P) (C := C)) where
  sem_fvar M i j X ψ h hj := eval_fvar_of_eq M i j hj (h.formulaEnv_ok X ψ hj).2.2.1
  sem_top M i j _ := eval_top M i j
  sem_prop M i j p _ := eval_prop M i j p
  sem_queryVar M i j ψ _ _idx _ hi := eval_queryVar_of_eq M i j ψ hi
  sem_queryConst M i j ψ c _ := eval_queryConst M i j ψ c
  sem_neg M i j ψ _ := eval_neg M i j ψ
  sem_and M i j ψ χ _ := eval_and M i j ψ χ
  sem_box M i j ψ _ := eval_box M i j ψ
  sem_all M i j x ψ _ := eval_all M i j x ψ
  sem_xi M i j X ψ _ := eval_xi M i j X ψ

/-- Uniqueness of semantic valuations on all `EvalOK` states. -/
theorem isSemanticValuation_unique
    {sem₁ sem₂ : ∀ (M : KripkeModel.{u, v, w} P C),
      ModelEnv M → FormulaEnv P C → Formula P C → Set M.World}
    (h₁ : IsSemanticValuation sem₁) (h₂ : IsSemanticValuation sem₂) :
    ∀ (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C) (φ : Formula P C),
      EvalOK M i j φ → sem₁ M i j φ = sem₂ M i j φ := by
  have hkey : ∀ (k : EvalKey.{u, v, w} P C)
      (M : KripkeModel.{u, v, w} P C) (φ : Formula P C),
      k = ⟨M, φ.unguardedFVarCount, φ.size⟩ →
      ∀ (i : ModelEnv M) (j : FormulaEnv P C),
        EvalOK M i j φ → sem₁ M i j φ = sem₂ M i j φ := by
    intro k
    induction k using wellFounded_evalKeyRel.induction with
    | h k ih =>
      rintro M φ rfl i j hok
      cases φ with
      | fvar X =>
        obtain ⟨ψ, hj, h0, hokψ⟩ := hok.fvar
        have hlt : ψ.unguardedFVarCount < 1 := by omega
        rw [h₁.sem_fvar M i j X ψ hok hj, h₂.sem_fvar M i j X ψ hok hj]
        exact ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩
          (evalKeyRel_fvar M X hlt) M ψ rfl i j hokψ
      | top =>
        rw [h₁.sem_top M i j hok, h₂.sem_top M i j hok]
      | prop p =>
        rw [h₁.sem_prop M i j p hok, h₂.sem_prop M i j p hok]
      | queryVar ψ x =>
        obtain ⟨idx, hi, hokψ⟩ := hok.queryVar
        rw [h₁.sem_queryVar M i j ψ x idx hok hi, h₂.sem_queryVar M i j ψ x idx hok hi]
        have heq := ih ⟨M.childModel idx, ψ.unguardedFVarCount, ψ.size⟩
          (evalKeyRel_queryVar M idx ψ x)
          (M.childModel idx) ψ rfl (emptyModelEnv _) j hokψ
        rw [heq]
      | queryConst ψ c =>
        rw [h₁.sem_queryConst M i j ψ c hok, h₂.sem_queryConst M i j ψ c hok]
        ext s
        refine exists_congr fun idx ↦ and_congr_right fun _ ↦ ?_
        have heq := ih ⟨M.childModel idx, ψ.unguardedFVarCount, ψ.size⟩
          (evalKeyRel_queryConst M idx ψ c)
          (M.childModel idx) ψ rfl (emptyModelEnv _) j (hok.queryConst idx)
        rw [heq]
      | neg ψ =>
        rw [h₁.sem_neg M i j ψ hok, h₂.sem_neg M i j ψ hok]
        have heq := ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩
          (evalKeyRel_neg M ψ) M ψ rfl i j hok.neg
        rw [heq]
      | and ψ χ =>
        rw [h₁.sem_and M i j ψ χ hok, h₂.sem_and M i j ψ χ hok]
        have heq₁ := ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩
          (evalKeyRel_and_left M ψ χ) M ψ rfl i j hok.and_left
        have heq₂ := ih ⟨M, χ.unguardedFVarCount, χ.size⟩
          (evalKeyRel_and_right M ψ χ) M χ rfl i j hok.and_right
        rw [heq₁, heq₂]
      | box ψ =>
        rw [h₁.sem_box M i j ψ hok, h₂.sem_box M i j ψ hok]
        have heq := ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩
          (evalKeyRel_box M ψ) M ψ rfl i j hok.box
        rw [heq]
      | all x ψ =>
        rw [h₁.sem_all M i j x ψ hok, h₂.sem_all M i j x ψ hok]
        ext s
        refine forall_congr' fun idx ↦ ?_
        have heq := ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩
          (evalKeyRel_all M x ψ) M ψ rfl (updateModelEnv i x idx) j (hok.all idx)
        rw [heq]
      | xi X ψ =>
        rw [h₁.sem_xi M i j X ψ hok, h₂.sem_xi M i j X ψ hok]
        exact ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩
          (evalKeyRel_xi M X ψ) M ψ rfl i (updateFormulaEnv j X ψ) hok.xi
  exact fun M i j φ hok ↦ hkey ⟨M, φ.unguardedFVarCount, φ.size⟩ M φ rfl i j hok

/-- Well-definedness of semantics: there exists a semantic valuation satisfying all recursive
clauses of $\mathrm{FOMC}$-semantics, and any two such valuations assign the exact same truth set
to every $\mathrm{FOMC}$-sentence. -/
theorem semantics_wellDefined :
    ∃ sem : ∀ (M : KripkeModel.{u, v, w} P C),
      ModelEnv M → FormulaEnv P C → Formula P C → Set M.World,
      IsSemanticValuation sem ∧
      ∀ sem', IsSemanticValuation sem' →
        ∀ (M : KripkeModel.{u, v, w} P C) (φ : Formula P C),
          φ.IsSentence →
          sem' M (emptyModelEnv M) (emptyFormulaEnv P C) φ =
            sem M (emptyModelEnv M) (emptyFormulaEnv P C) φ :=
  ⟨eval, isSemanticValuation_eval, fun _ hsem M φ hφ ↦
    isSemanticValuation_unique hsem isSemanticValuation_eval M
      (emptyModelEnv M) (emptyFormulaEnv P C) φ hφ.evalOK⟩

/-- Coincidence lemma for `eval`: evaluating an evaluable formula `φ` depends only on the
values of `i` on `φ.freeModelVars` when `j` satisfies `FormulaEnvOK`. -/
theorem eval_congr_modelEnv (M : KripkeModel.{u, v, w} P C) (φ : Formula P C)
    (hφ : φ.IsEvaluable) (i₁ i₂ : ModelEnv M) (j : FormulaEnv P C) (hj : FormulaEnvOK j)
    (hi : ∀ x ∈ φ.freeModelVars, i₁ x = i₂ x) :
    eval M i₁ j φ = eval M i₂ j φ := by
  have hkey : ∀ (k : EvalKey.{u, v, w} P C)
      (M : KripkeModel.{u, v, w} P C) (φ : Formula P C),
      k = ⟨M, φ.unguardedFVarCount, φ.size⟩ →
      φ.IsEvaluable → ∀ (i₁ i₂ : ModelEnv M) (j : FormulaEnv P C),
        FormulaEnvOK j → (∀ x ∈ φ.freeModelVars, i₁ x = i₂ x) →
        eval M i₁ j φ = eval M i₂ j φ := by
    intro k
    induction k using wellFounded_evalKeyRel.induction with
    | h k ih =>
      rintro M φ rfl hev i₁ i₂ j hj hi
      cases φ with
      | fvar X =>
        cases hX : j X with
        | none =>
          dsimp only [eval, evalFix]
          rw [WellFounded.fix_eq]
          simp [hX]
        | some ψ =>
          obtain ⟨hevψ, hfmψ, h0, _⟩ := hj X ψ hX
          rw [eval_fvar_of_eq M i₁ j hX h0, eval_fvar_of_eq M i₂ j hX h0]
          have hlt : ψ.unguardedFVarCount < 1 := by omega
          exact ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩
            (evalKeyRel_fvar M X hlt)
            M ψ rfl hevψ i₁ i₂ j hj (fun x hx ↦ by simp [hfmψ] at hx)
      | top => simp
      | prop p => simp
      | queryVar ψ x =>
        have hix : i₁ x = i₂ x := hi x (by simp)
        cases hx : i₁ x with
        | none =>
          rw [eval_queryVar_of_none M i₁ j ψ hx,
            eval_queryVar_of_none M i₂ j ψ (hix ▸ hx)]
        | some idx =>
          rw [eval_queryVar_of_eq M i₁ j ψ hx,
            eval_queryVar_of_eq M i₂ j ψ (hix ▸ hx)]
      | queryConst ψ c => simp
      | neg ψ =>
        simp only [eval_neg]
        rw [ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_neg M ψ)
          M ψ rfl (hev.of_isSubformula (.neg (.refl _))) i₁ i₂ j hj
          (fun x hx ↦ hi x (by simpa using hx))]
      | and ψ χ =>
        simp only [eval_and]
        rw [ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_and_left M ψ χ)
            M ψ rfl (hev.of_isSubformula (.and_left (.refl _))) i₁ i₂ j hj
            (fun x hx ↦ hi x (by simp [hx])),
          ih ⟨M, χ.unguardedFVarCount, χ.size⟩ (evalKeyRel_and_right M ψ χ)
            M χ rfl (hev.of_isSubformula (.and_right (.refl _))) i₁ i₂ j hj
            (fun x hx ↦ hi x (by simp [hx]))]
      | box ψ =>
        simp only [eval_box]
        rw [ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_box M ψ)
          M ψ rfl (hev.of_isSubformula (.box (.refl _))) i₁ i₂ j hj
          (fun x hx ↦ hi x (by simpa using hx))]
      | all x ψ =>
        simp only [eval_all]
        ext s
        refine forall_congr' fun idx ↦ ?_
        have hsub : eval M (updateModelEnv i₁ x idx) j ψ =
            eval M (updateModelEnv i₂ x idx) j ψ := by
          refine ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_all M x ψ)
            M ψ rfl (hev.of_isSubformula (.all x (.refl _)))
            (updateModelEnv i₁ x idx) (updateModelEnv i₂ x idx) j hj fun y hy ↦ ?_
          by_cases hyx : y = x
          · subst hyx; simp
          · simp only [updateModelEnv_of_ne _ hyx]
            exact hi y (by simp [hy, hyx])
        rw [hsub]
      | xi X ψ =>
        simp only [eval_xi]
        obtain ⟨hfm, hff⟩ := hev.xi_closed X ψ (.refl _)
        have hevψ : ψ.IsEvaluable := hev.of_isSubformula (.xi X (.refl _))
        have h0 : ψ.unguardedFVarCount = 0 :=
          Formula.unguardedFVarCount_eq_zero_of_freeFormulaVarsAux_empty hff
        have hsub : ∀ Y ∈ ψ.freeFormulaVars, Y = X := fun Y hY ↦
          Finset.mem_singleton.mp (Formula.freeFormulaVars_subset_singleton_of_xi hff hY)
        refine ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_xi M X ψ)
          M ψ rfl hevψ i₁ i₂ (updateFormulaEnv j X ψ) (fun Y χ hY ↦ ?_)
          (fun x hx ↦ hi x (by simpa using hx))
        by_cases hYX : Y = X
        · subst hYX
          simp only [updateFormulaEnv_self, Option.some.injEq] at hY
          subst hY
          exact ⟨hevψ, hfm, h0, hsub⟩
        · rw [updateFormulaEnv_of_ne j hYX] at hY
          exact hj Y χ hY
  exact hkey ⟨M, φ.unguardedFVarCount, φ.size⟩ M φ rfl hφ i₁ i₂ j hj hi

/-- Lifting a formula via `Formula.mapConst Sum.inl` preserves `eval` on `M.liftConst A`. -/
theorem eval_mapConst_inl (M : KripkeModel.{u, v, w} P C) (A : Type w')
    (i : ModelEnv M) (j : FormulaEnv P C) (φ : Formula P C) :
    eval (M.liftConst A) (fun x ↦ (i x).map (M.2.liftChild A))
      (fun X ↦ (j X).map (Formula.mapConst Sum.inl))
      (φ.mapConst Sum.inl) = eval M i j φ := by
  have hkey : ∀ (k : EvalKey.{u, v, w} P C)
      (M : KripkeModel.{u, v, w} P C) (φ : Formula P C),
      k = ⟨M, φ.unguardedFVarCount, φ.size⟩ →
      ∀ (i : ModelEnv M) (j : FormulaEnv P C),
        eval (M.liftConst A) (fun x ↦ (i x).map (M.2.liftChild A))
          (fun X ↦ (j X).map (Formula.mapConst Sum.inl))
          (φ.mapConst Sum.inl) = eval M i j φ := by
    intro k
    induction k using wellFounded_evalKeyRel.induction with
    | h k ih =>
      rintro ⟨W, m⟩ φ rfl i j
      cases m with
      | mk nonempty rel val Child childWorld child assign trans =>
        cases φ with
        | fvar X =>
          cases hX : j X with
          | none =>
            dsimp only [eval, evalFix]
            rw [WellFounded.fix_eq, WellFounded.fix_eq]
            simp [hX]
          | some ψ =>
            by_cases hlt : ψ.unguardedFVarCount < 1
            · have hlt' : (ψ.mapConst (Sum.inl : C → C ⊕ A)).unguardedFVarCount < 1 := by
                simpa using hlt
              change eval (_ : KripkeModel P (C ⊕ A)) _ _ (.fvar X) = _
              rw [eval_fvar_of_lt _ _ _ (by simp [hX]) hlt',
                eval_fvar_of_lt _ i j hX hlt]
              exact ih _ (evalKeyRel_fvar _ X hlt) _ ψ rfl i j
            · dsimp only [eval, evalFix]
              rw [WellFounded.fix_eq, WellFounded.fix_eq]
              simp [hX, hlt]
        | top => simp
        | prop p => simp
        | queryVar ψ x =>
          cases hx : i x with
          | none =>
            have hx' : (fun y ↦ (i y).map
                ((GenealogicalKripkeModel.mk nonempty rel val Child childWorld child
                  assign trans).liftChild A)) x = none := by
              simp [hx]
            change eval (_ : KripkeModel P (C ⊕ A)) _ _ (.queryVar (ψ.mapConst Sum.inl) x) = _
            rw [eval_queryVar_of_none _ _ _ _ hx', eval_queryVar_of_none _ i j ψ hx]
          | some idx =>
            have hx' : (fun y ↦ (i y).map
                ((GenealogicalKripkeModel.mk nonempty rel val Child childWorld child
                  assign trans).liftChild A)) x = some idx := by
              simp only [hx, Option.map_some]
              rfl
            change eval (_ : KripkeModel P (C ⊕ A)) _ _ (.queryVar (ψ.mapConst Sum.inl) x) = _
            rw [eval_queryVar_of_eq _ _ _ _ hx', eval_queryVar_of_eq _ i j ψ hx]
            have heq := ih ⟨⟨childWorld idx, child idx⟩, ψ.unguardedFVarCount, ψ.size⟩
              (evalKeyRel_queryVar
                ⟨W, .mk nonempty rel val Child childWorld child assign trans⟩ idx ψ x)
              ⟨childWorld idx, child idx⟩ ψ rfl (emptyModelEnv ⟨childWorld idx, child idx⟩) j
            have hempty : (fun y ↦ (emptyModelEnv ⟨childWorld idx, child idx⟩ y).map
                ((child idx).liftChild A)) =
                emptyModelEnv ⟨childWorld idx, (child idx).liftConst A⟩ := by
              ext y; rfl
            rw [hempty] at heq
            exact congrArg (fun S ↦ {s | trans s idx ∈ S}) heq
        | queryConst ψ c =>
          change eval (_ : KripkeModel P (C ⊕ A)) _ _
            (.queryConst (ψ.mapConst Sum.inl) (.inl c)) = _
          rw [eval_queryConst, eval_queryConst]
          have heq : ∀ idx : Child,
              eval ⟨childWorld idx, (child idx).liftConst A⟩ (emptyModelEnv _)
                (fun X ↦ (j X).map (Formula.mapConst Sum.inl)) (ψ.mapConst Sum.inl) =
              eval ⟨childWorld idx, child idx⟩ (emptyModelEnv _) j ψ := by
            intro idx
            have h0 := ih ⟨⟨childWorld idx, child idx⟩, ψ.unguardedFVarCount, ψ.size⟩
              (evalKeyRel_queryConst
                ⟨W, .mk nonempty rel val Child childWorld child assign trans⟩ idx ψ c)
              ⟨childWorld idx, child idx⟩ ψ rfl (emptyModelEnv ⟨childWorld idx, child idx⟩) j
            have hempty : (fun y ↦ (emptyModelEnv ⟨childWorld idx, child idx⟩ y).map
                ((child idx).liftChild A)) =
                emptyModelEnv ⟨childWorld idx, (child idx).liftConst A⟩ := by
              ext y; rfl
            rw [hempty] at h0
            exact h0
          ext s
          refine exists_congr fun idx ↦ and_congr_right fun _ ↦ ?_
          change trans s idx ∈ eval ⟨childWorld idx, (child idx).liftConst A⟩ (emptyModelEnv _)
            (fun X ↦ (j X).map (Formula.mapConst Sum.inl)) (ψ.mapConst Sum.inl) ↔
            trans s idx ∈ eval ⟨childWorld idx, child idx⟩ (emptyModelEnv _) j ψ
          rw [heq idx]
        | neg ψ =>
          change eval (_ : KripkeModel P (C ⊕ A)) _ _ (ψ.mapConst Sum.inl).neg = _
          rw [eval_neg, eval_neg, ih _ (evalKeyRel_neg _ ψ) _ ψ rfl i j]
        | and ψ χ =>
          change eval (_ : KripkeModel P (C ⊕ A)) _ _
            ((ψ.mapConst Sum.inl).and (χ.mapConst Sum.inl)) = _
          rw [eval_and, eval_and,
            ih _ (evalKeyRel_and_left _ ψ χ) _ ψ rfl i j,
            ih _ (evalKeyRel_and_right _ ψ χ) _ χ rfl i j]
        | box ψ =>
          change eval (_ : KripkeModel P (C ⊕ A)) _ _ (ψ.mapConst Sum.inl).box = _
          simp only [eval_box, KripkeModel.rel_liftConst]
          rw [ih _ (evalKeyRel_box _ ψ) _ ψ rfl i j]
        | all x ψ =>
          change eval (_ : KripkeModel P (C ⊕ A)) _ _ (.all x (ψ.mapConst Sum.inl)) = _
          simp only [eval_all]
          ext s
          refine forall_congr' fun idx ↦ ?_
          have hupd : (fun y ↦ (updateModelEnv i x idx y).map
              ((GenealogicalKripkeModel.mk nonempty rel val Child childWorld child
                assign trans).liftChild A)) =
              updateModelEnv (fun y ↦ (i y).map
              ((GenealogicalKripkeModel.mk nonempty rel val Child childWorld child
                assign trans).liftChild A)) x idx := by
            ext y
            by_cases hyx : y = x
            · subst hyx
              simp only [updateModelEnv, ↓reduceIte]
              rfl
            · simp [updateModelEnv, hyx]
          rw [← hupd]
          have heq := ih _ (evalKeyRel_all _ x ψ) _ ψ rfl (updateModelEnv i x idx) j
          exact Eq.to_iff (congrArg (fun S ↦ s ∈ S) heq)
        | xi X ψ =>
          change eval (_ : KripkeModel P (C ⊕ A)) _ _ (.xi X (ψ.mapConst Sum.inl)) = _
          simp only [eval_xi]
          have hfun : updateFormulaEnv (fun Y ↦ (j Y).map (Formula.mapConst (Sum.inl : C → C ⊕ A)))
              X (ψ.mapConst Sum.inl) =
              fun Y ↦ (updateFormulaEnv j X ψ Y).map (Formula.mapConst Sum.inl) := by
            ext Y
            by_cases hYX : Y = X
            · subst hYX; simp
            · simp [hYX]
          rw [hfun]
          exact ih _ (evalKeyRel_xi _ X ψ) _ ψ rfl i (updateFormulaEnv j X ψ)
  exact hkey ⟨M, φ.unguardedFVarCount, φ.size⟩ M φ rfl i j

/-- Satisfaction of a lifted formula `φ.mapConst Sum.inl` on `M.liftConst A` coincides with
satisfaction of `φ` on `M`. -/
@[simp]
theorem models_liftConst_inl (M : KripkeModel.{u, v, w} P C) (A : Type w')
    (s : M.World) (φ : Formula P C) :
    Models (M.liftConst A) s (φ.mapConst Sum.inl) ↔ Models M s φ := by
  have heq := eval_mapConst_inl M A (emptyModelEnv M) (emptyFormulaEnv P C) φ
  have hmodel : (fun x ↦ (emptyModelEnv M x).map (M.2.liftChild A)) =
      emptyModelEnv (M.liftConst A) := by
    ext x; rfl
  have hfun : (fun X ↦ (emptyFormulaEnv P C X).map (Formula.mapConst (Sum.inl : C → C ⊕ A))) =
      emptyFormulaEnv P (C ⊕ A) := by
    ext X; rfl
  simp only [hmodel, hfun] at heq
  exact Eq.to_iff (congrArg (fun S ↦ s ∈ S) heq)

end Semantics

section ImageFiniteness

variable {P : Type u} {C : Type v}

/-- $n$-step relational reachability $s R^n u$. -/
def RelIter {W : Type w} (R : W → W → Prop) : ℕ → W → W → Prop
  | 0, s, u => s = u
  | n + 1, s, u => ∃ w, R s w ∧ RelIter R n w u

@[simp]
theorem relIter_zero {W : Type w} (R : W → W → Prop) (s u : W) :
    RelIter R 0 s u ↔ s = u := Iff.rfl

@[simp]
theorem relIter_succ {W : Type w} (R : W → W → Prop) (n : ℕ) (s u : W) :
    RelIter R (n + 1) s u ↔ ∃ w, R s w ∧ RelIter R n w u := Iff.rfl

/-- Evaluation of iterated possibility $\Diamond^n \varphi$ via `RelIter`. -/
@[simp]
theorem eval_diaPow (M : KripkeModel.{u, v, w} P C) (i : ModelEnv M) (j : FormulaEnv P C)
    (n : ℕ) (φ : Formula P C) :
    eval M i j (φ.diaPow n) = {s | ∃ u, RelIter M.rel n s u ∧ u ∈ eval M i j φ} := by
  induction n with
  | zero =>
    ext s
    simp
  | succ n ih =>
    ext s
    simp only [Formula.diaPow_succ, eval_dia, ih, Set.mem_ofPred_eq, relIter_succ]
    constructor
    · rintro ⟨w, hsw, u, hwu, hu⟩
      exact ⟨u, ⟨w, hsw, hwu⟩, hu⟩
    · rintro ⟨u, ⟨w, hsw, hwu⟩, hu⟩
      exact ⟨w, hsw, u, hwu, hu⟩

/-- If `R` has finite successor sets, then `RelIter R n s` is finite for all $n \in \mathbb{N}$. -/
theorem finite_relIter_of_rel_finite {W : Type w} {R : W → W → Prop}
    (hfin : ∀ s : W, Set.Finite {t : W | R s t}) (n : ℕ) (s : W) :
    Set.Finite {u : W | RelIter R n s u} := by
  induction n generalizing s with
  | zero =>
    simp [RelIter]
  | succ n ih =>
    have heq : {u : W | RelIter R (n + 1) s u} =
        ⋃ w ∈ {w : W | R s w}, {u : W | RelIter R n w u} := by
      ext u
      simp
    rw [heq]
    exact Set.Finite.biUnion (hfin s) fun w _ ↦ ih w

/-- Image-finite genealogical Kripke model: every world has finitely many
$R$-successors, the child set $N_\mathcal{M}$ is finite, and every child model is image-finite. -/
inductive IsImageFinite {P : Type u} {C : Type v} :
    {W : Type w} → GenealogicalKripkeModel P C W → Prop where
  /-- Construct an `IsImageFinite` witness from horizontal successor finiteness, child-set
  finiteness, and recursive image-finiteness of every child model. -/
  | mk {W : Type w}
      {nonempty : Nonempty W}
      {rel : W → W → Prop}
      {val : P → W → Prop}
      {Child : Type w}
      {childWorld : Child → Type w}
      {child : ∀ i : Child, GenealogicalKripkeModel P C (childWorld i)}
      {assign : W → C → Option Child}
      {trans : W → ∀ i : Child, childWorld i}
      (rel_finite : ∀ s : W, Set.Finite {t : W | rel s t})
      (child_finite : Finite Child)
      (child_imageFinite : ∀ i : Child, IsImageFinite (child i)) :
      IsImageFinite (.mk nonempty rel val Child childWorld child assign trans)

private theorem isImageFinite_rel_aux {W : Type w} (m : GenealogicalKripkeModel P C W)
    (h : IsImageFinite m) (s : W) : Set.Finite {t : W | m.rel s t} := by
  cases h with
  | mk hrel _ _ => exact hrel s

private theorem isImageFinite_child_aux {W : Type w} (m : GenealogicalKripkeModel P C W)
    (h : IsImageFinite m) : Finite m.Child := by
  cases h with
  | mk _ hch _ => exact hch

private theorem isImageFinite_child_model_aux {W : Type w} (m : GenealogicalKripkeModel P C W)
    (h : IsImageFinite m) (i : m.Child) : IsImageFinite (m.child i) := by
  cases h with
  | mk _ _ hci => exact hci i

/-- Extract horizontal successor finiteness from `IsImageFinite`. -/
theorem IsImageFinite.rel_finite {M : KripkeModel.{u, v, w} P C}
    (h : IsImageFinite M.model) (s : M.World) :
    Set.Finite {t : M.World | M.rel s t} :=
  isImageFinite_rel_aux M.model h s

/-- Extract child-index finiteness from `IsImageFinite`. -/
theorem IsImageFinite.child_finite {M : KripkeModel.{u, v, w} P C}
    (h : IsImageFinite M.model) :
    Finite M.Child :=
  isImageFinite_child_aux M.model h

/-- Extract recursive image-finiteness of child `i` from `IsImageFinite`. -/
theorem IsImageFinite.child_model {M : KripkeModel.{u, v, w} P C}
    (h : IsImageFinite M.model) (i : M.Child) :
    IsImageFinite (M.childModel i).model :=
  isImageFinite_child_model_aux M.model h i

/-- Every $n$-step reachable set `{u | RelIter M.rel n s u}` in an image-finite model is finite. -/
theorem IsImageFinite.relIter_finite {M : KripkeModel.{u, v, w} P C}
    (h : IsImageFinite M.model) (n : ℕ) (s : M.World) :
    Set.Finite {u : M.World | RelIter M.rel n s u} :=
  finite_relIter_of_rel_finite h.rel_finite n s

end ImageFiniteness

end Papers.arxiv_2110_07689
