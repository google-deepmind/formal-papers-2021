module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Kirst, Dominique Larchey-Wendling,
   "Trakhtenbrot's Theorem in Coq: Finite Model Theory through the Constructive Lens",
   arXiv:2104.14445 (v5), https://arxiv.org/abs/2104.14445, DOI:
   https://doi.org/10.46298/lmcs-18(2:17)2022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Basic

/-!
# Synthetic Computability, BPCP, and Constructive Finiteness

This module formalizes Sections 2.2 and 2.3 of Kirst and Larchey-Wendling (`arXiv:2104.14445v5`):
synthetic decidability, enumerability, many-one reductions, the Binary Post Correspondence Problem
(`BPCP`), list-based constructive finiteness (without assuming discreteness), the finite pigeonhole
principle for relations (`php_rel`), well-foundedness of strict orders on finite types
(`wf_strict_order_finite`), computable finite decidable quotients onto `Fin n`
(`decidable_equiv_fin_quotient`), finite discrete bijections (`finite_discrete_equiv_fin`), and the
weak powerset construction (`finite_weak_dec_powerset`).

## Main declarations

- `Papers.arxiv_2104_14445.SyntheticDecidable`, `OptEnum`, `TypeEnum`, `DataType`, `ManyOneRed`
- `Papers.arxiv_2104_14445.ManyOneRed.decidable`, `ManyOneRed.optEnum` (Fact 2.1)
- `Papers.arxiv_2104_14445.BPCPDeriv`, `BPCP`, `instDecidableBPCPDeriv` (Fact 2.4)
- `Papers.arxiv_2104_14445.ListFinite`, `WeakListFinite`, `PredListFinite`, `HasDup`
- `Papers.arxiv_2104_14445.php_rel` (Theorem 2.5, Finite PHP)
- `Papers.arxiv_2104_14445.wf_strict_order_finite` (Fact 2.6)
- `Papers.arxiv_2104_14445.FinQuotient`, `decidable_equiv_fin_quotient` (Theorem 2.7)
- `Papers.arxiv_2104_14445.finite_discrete_equiv_fin` (Corollary 2.8)
- `Papers.arxiv_2104_14445.finite_weak_dec_powerset` (Lemma 2.9)
-/

public section

namespace Papers.arxiv_2104_14445

universe u v w

/-! ### Section 2.2: Synthetic (Un-)decidability -/

/-- A predicate `p : X → Prop` is synthetically decidable if there is a Boolean decider
`dec : X → Bool` reflecting `p` (Definition 2.1). -/
structure SyntheticDecidable {X : Type u} (p : X → Prop) : Type u where
  /-- The Boolean decision function. -/
  dec : X → Bool
  /-- Soundness and completeness of `dec` with respect to `p`. -/
  spec : ∀ x, p x ↔ dec x = true

/-- A predicate `p : X → Prop` is synthetically enumerable if there is an enumeration
`enum : ℕ → Option X` whose range is `p` (Definition 2.1). -/
structure OptEnum {X : Type u} (p : X → Prop) : Type u where
  /-- The partial enumeration function. -/
  enum : ℕ → Option X
  /-- Correctness of the enumeration. -/
  spec : ∀ x, p x ↔ ∃ n, enum n = some x

/-- A type `X` is synthetically enumerable if there is `enum : ℕ → Option X` hitting every element
of `X` (Definition 2.1). -/
structure TypeEnum (X : Type u) : Type u where
  /-- The enumeration function. -/
  enum : ℕ → Option X
  /-- Every element of `X` appears in `enum`. -/
  complete : ∀ x : X, ∃ n, enum n = some x

/-- A type `X` is a data type if it is both enumerable and discrete (Definition 2.1). -/
structure DataType (X : Type u) : Type u where
  /-- Enumerability of `X`. -/
  toTypeEnum : TypeEnum X
  /-- Discreteness (decidable equality) of `X`. -/
  decEq : DecidableEq X

/-- Construct a `SyntheticDecidable p` from a `DecidablePred p`. -/
def SyntheticDecidable.ofDecidablePred {X : Type u} {p : X → Prop} (d : DecidablePred p) :
    SyntheticDecidable p where
  dec x := @decide (p x) (d x)
  spec x := by
    have := d x
    simp

/-- Construct a `DecidablePred p` from a `SyntheticDecidable p`. -/
@[instance_reducible]
def SyntheticDecidable.toDecidablePred {X : Type u} {p : X → Prop} (d : SyntheticDecidable p) :
    DecidablePred p :=
  fun x => decidable_of_iff (d.dec x = true) (d.spec x).symm

/-- Synthetic many-one reduction `p ⪯ q`: a computable function `toFun : X → Y` preserving and
reflecting truth (Definition 2.2). -/
structure ManyOneRed {X : Type u} {Y : Type v} (p : X → Prop) (q : Y → Prop) : Type (max u v) where
  /-- The reduction function. -/
  toFun : X → Y
  /-- Preservation and reflection of the predicates. -/
  spec : ∀ x, p x ↔ q (toFun x)

/-- Reflexivity of synthetic many-one reducibility. -/
def ManyOneRed.refl {X : Type u} (p : X → Prop) : ManyOneRed p p where
  toFun := id
  spec _ := Iff.rfl

/-- Transitivity of synthetic many-one reducibility. -/
def ManyOneRed.trans {X : Type u} {Y : Type v} {Z : Type w}
    {p : X → Prop} {q : Y → Prop} {r : Z → Prop}
    (h₁ : ManyOneRed p q) (h₂ : ManyOneRed q r) : ManyOneRed p r where
  toFun x := h₂.toFun (h₁.toFun x)
  spec x := (h₁.spec x).trans (h₂.spec (h₁.toFun x))

/-- Fact 2.1(1): Decidability transports backwards along a synthetic many-one reduction. -/
def ManyOneRed.decidable {X : Type u} {Y : Type v} {p : X → Prop} {q : Y → Prop}
    (r : ManyOneRed p q) (hq : SyntheticDecidable q) : SyntheticDecidable p where
  dec x := hq.dec (r.toFun x)
  spec x := (r.spec x).trans (hq.spec (r.toFun x))

/-- Fact 2.1(2): Enumerability transports backwards along a many-one reduction between data
types. -/
def ManyOneRed.optEnum {X : Type u} {Y : Type v} {p : X → Prop} {q : Y → Prop}
    (r : ManyOneRed p q) (hX : DataType X) (hY : DataType Y) (hq : OptEnum q) : OptEnum p where
  enum n :=
    let (i, j) := Nat.unpair n
    match hX.toTypeEnum.enum i, hq.enum j with
    | some x, some y =>
      @ite _ (r.toFun x = y) (hY.decEq (r.toFun x) y) (some x) none
    | _, _ => none
  spec x := by
    let : DecidableEq Y := hY.decEq
    constructor
    · intro hx
      have hqx : q (r.toFun x) := (r.spec x).mp hx
      obtain ⟨i, hi⟩ := hX.toTypeEnum.complete x
      obtain ⟨j, hj⟩ := (hq.spec (r.toFun x)).mp hqx
      refine ⟨Nat.pair i j, ?_⟩
      simp [Nat.unpair_pair, hi, hj]
    · rintro ⟨n, hn⟩
      rcases hpair : Nat.unpair n with ⟨i, j⟩
      rw [hpair] at hn
      cases hi : hX.toTypeEnum.enum i with
      | none => simp [hi] at hn
      | some x' =>
        cases hj : hq.enum j with
        | none => simp [hi, hj] at hn
        | some y =>
          simp only [hi, hj] at hn
          by_cases hxy : r.toFun x' = y
          · simp only [hxy, ↓reduceIte, Option.some.injEq] at hn
            subst hn
            apply (r.spec x').mpr
            apply (hq.spec (r.toFun x')).mpr
            exact ⟨j, by rw [← hxy] at hj; exact hj⟩
          · simp [hxy] at hn

/-- Complement reduction: `p ⪯ q` induces `(¬ p ·) ⪯ (¬ q ·)`. -/
def ManyOneRed.not {X : Type u} {Y : Type v} {p : X → Prop} {q : Y → Prop}
    (r : ManyOneRed p q) : ManyOneRed (fun x => ¬ p x) (fun y => ¬ q y) where
  toFun := r.toFun
  spec x := not_congr (r.spec x)

/-! ### Binary Post Correspondence Problem (BPCP) -/

/-- A BPCP instance is a finite list of pairs of Boolean strings. -/
abbrev BPCPInstance : Type := List (List Bool × List Bool)

/-- Inductive derivability `R ▷ s/t` of a pair of Boolean strings `(s, t)` from `R`
(Definition 2.3). -/
inductive BPCPDeriv (R : BPCPInstance) : List Bool → List Bool → Prop
  | base {s t : List Bool} : (s, t) ∈ R → BPCPDeriv R s t
  | step {s t u v : List Bool} : (s, t) ∈ R → BPCPDeriv R u v → BPCPDeriv R (s ++ u) (t ++ v)

/-- Solvability of a BPCP instance `R`: there exists a Boolean string `s` with `R ▷ s/s`
(Definition 2.3). -/
def BPCP (R : BPCPInstance) : Prop :=
  ∃ s : List Bool, BPCPDeriv R s s

/-- Filter out empty-empty pairs `([], [])` from a BPCP instance. -/
private def bpcpNonEmpty (R : BPCPInstance) : BPCPInstance :=
  R.filter (fun p => !(p.1.isEmpty && p.2.isEmpty))

private lemma mem_bpcpNonEmpty_iff {R : BPCPInstance} {a b : List Bool} :
    (a, b) ∈ bpcpNonEmpty R ↔ (a, b) ∈ R ∧ (a ≠ [] ∨ b ≠ []) := by
  simp only [bpcpNonEmpty, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff,
    List.isEmpty_eq_false_iff]

private lemma bpcpDeriv_iff_nonEmpty {R : BPCPInstance} {s t : List Bool} :
    BPCPDeriv R s t ↔ (s = [] ∧ t = [] ∧ ([], []) ∈ R) ∨ BPCPDeriv (bpcpNonEmpty R) s t := by
  constructor
  · intro h
    induction h with
    | @base a b hab =>
      by_cases hne : a ≠ [] ∨ b ≠ []
      · exact Or.inr (.base (mem_bpcpNonEmpty_iff.mpr ⟨hab, hne⟩))
      · have ha : a = [] := by
          cases a with | nil => rfl | cons _ _ => exact absurd (Or.inl (by simp)) hne
        have hb : b = [] := by
          cases b with | nil => rfl | cons _ _ => exact absurd (Or.inr (by simp)) hne
        subst ha; subst hb
        exact Or.inl ⟨rfl, rfl, hab⟩
    | @step a b u v hab huv ih =>
      by_cases hne : a ≠ [] ∨ b ≠ []
      · rcases ih with ⟨rfl, rfl, _⟩ | ih'
        · simp only [List.append_nil]
          exact Or.inr (.base (mem_bpcpNonEmpty_iff.mpr ⟨hab, hne⟩))
        · exact Or.inr (.step (mem_bpcpNonEmpty_iff.mpr ⟨hab, hne⟩) ih')
      · have ha : a = [] := by
          cases a with | nil => rfl | cons _ _ => exact absurd (Or.inl (by simp)) hne
        have hb : b = [] := by
          cases b with | nil => rfl | cons _ _ => exact absurd (Or.inr (by simp)) hne
        subst ha; subst hb
        simpa using ih
  · rintro (⟨rfl, rfl, h⟩ | h)
    · exact .base h
    · induction h with
      | base hab => exact .base (mem_bpcpNonEmpty_iff.mp hab).1
      | step hab _ ih => exact .step (mem_bpcpNonEmpty_iff.mp hab).1 ih

/-- Boolean decision procedure for `BPCPDeriv` when every pair in `R` has positive total length. -/
private def decideBPCPDerivPos (R : BPCPInstance)
    (hpos : ∀ a b, (a, b) ∈ R → 0 < a.length + b.length) (s t : List Bool) : Bool :=
  if (s, t) ∈ R then true
  else
    R.attach.any fun ⟨⟨a, b⟩, hab⟩ =>
      if hpre : a <+: s ∧ b <+: t then
        have : s.length - a.length + (t.length - b.length) < s.length + t.length := by
          have hp := hpos a b hab
          have ha := hpre.1.length_le
          have hb := hpre.2.length_le
          omega
        decideBPCPDerivPos R hpos (s.drop a.length) (t.drop b.length)
      else false
termination_by s.length + t.length

private lemma decideBPCPDerivPos_eq_true_iff (R : BPCPInstance)
    (hpos : ∀ a b, (a, b) ∈ R → 0 < a.length + b.length) (s t : List Bool) :
    decideBPCPDerivPos R hpos s t = true ↔ BPCPDeriv R s t := by
  induction hn : s.length + t.length using Nat.strong_induction_on generalizing s t with
  | ind k ih =>
    rw [decideBPCPDerivPos]
    by_cases hbase : (s, t) ∈ R
    · simp [hbase, BPCPDeriv.base hbase]
    · simp only [hbase, ↓reduceIte, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨⟨a, b⟩, hab, hdec⟩
        split_ifs at hdec with hpre
        · have hlt : (s.drop a.length).length + (t.drop b.length).length < k := by
            have hp : 0 < a.length + b.length := hpos a b hab
            have ha : a.length ≤ s.length := hpre.1.length_le
            have hb : b.length ≤ t.length := hpre.2.length_le
            simp only [List.length_drop]
            omega
          have hsub := (ih _ hlt (s.drop a.length) (t.drop b.length) rfl).mp hdec
          have hs : a ++ s.drop a.length = s := by
            rcases hpre.1 with ⟨u, rfl⟩
            simp
          have ht : b ++ t.drop b.length = t := by
            rcases hpre.2 with ⟨v, rfl⟩
            simp
          rw [← hs, ← ht]
          exact .step hab hsub
      · intro hderiv
        cases hderiv with
        | base hmem => exact absurd hmem hbase
        | @step a b u v hab huv =>
          refine ⟨(a, b), hab, ?_⟩
          have hpre : a <+: a ++ u ∧ b <+: b ++ v :=
            ⟨List.prefix_append a u, List.prefix_append b v⟩
          simp only [hpre, List.drop_left]
          have hlt : u.length + v.length < k := by
            have hp := hpos a b hab
            simp only [List.length_append] at hn
            omega
          exact (ih _ hlt u v rfl).mpr huv

/-- Constructive decision function for `BPCPDeriv R s t` (Fact 2.4). -/
@[instance_reducible]
def decidableBPCPDeriv (R : BPCPInstance) (s t : List Bool) :
    Decidable (BPCPDeriv R s t) := by
  have hpos : ∀ a b, (a, b) ∈ bpcpNonEmpty R → 0 < a.length + b.length := by
    intro a b hp
    have ⟨_, hne⟩ := mem_bpcpNonEmpty_iff.mp hp
    rcases hne with ha | hb
    · have := List.length_pos_of_ne_nil ha; omega
    · have := List.length_pos_of_ne_nil hb; omega
  have hdec : Decidable (BPCPDeriv (bpcpNonEmpty R) s t) :=
    decidable_of_iff (decideBPCPDerivPos (bpcpNonEmpty R) hpos s t = true)
      (decideBPCPDerivPos_eq_true_iff (bpcpNonEmpty R) hpos s t)
  exact decidable_of_iff _ bpcpDeriv_iff_nonEmpty.symm

/-- Fact 2.4 (decidability part): For any BPCP instance `R`, derivability `R ▷ s/t` is
constructively decidable. -/
scoped instance instDecidableBPCPDeriv (R : BPCPInstance) (s t : List Bool) :
    Decidable (BPCPDeriv R s t) :=
  decidableBPCPDeriv R s t

/-- Synthetic decidability witness for `BPCPDeriv R` (Fact 2.4). -/
def bpcpDerivDecidable (R : BPCPInstance) :
    SyntheticDecidable (fun p : List Bool × List Bool => BPCPDeriv R p.1 p.2) :=
  SyntheticDecidable.ofDecidablePred (fun p => instDecidableBPCPDeriv R p.1 p.2)

/-! ### Section 2.3: Constructive Finiteness -/

/-- Strong finiteness in `Type`: a type `X` equipped with an exhaustive list `elems`
(Definition 2.4, `finite_t`). Does not assume discreteness of `X`. -/
structure ListFinite (X : Type u) : Type u where
  /-- List containing every element of `X`. -/
  elems : List X
  /-- Completeness of `elems`. -/
  complete : ∀ x : X, x ∈ elems

/-- Weak finiteness in `Prop`: existence of an exhaustive list for `X` (Section 2.3). -/
def WeakListFinite (X : Type u) : Prop :=
  ∃ l : List X, ∀ x : X, x ∈ l

/-- Strong finiteness implies weak finiteness. -/
lemma ListFinite.toWeak {X : Type u} (h : ListFinite X) : WeakListFinite X :=
  ⟨h.elems, h.complete⟩

/-- Strong finiteness of a predicate `p : X → Prop` (Definition 2.4, `fin_t`). -/
structure PredListFinite {X : Type u} (p : X → Prop) : Type u where
  /-- List of elements satisfying `p`. -/
  elems : List X
  /-- Exact characterization of membership in `elems`. -/
  spec : ∀ x, p x ↔ x ∈ elems

/-- `Empty` is strongly list-finite. -/
def listFiniteEmpty : ListFinite Empty where
  elems := []
  complete x := x.elim

/-- `PEmpty` is strongly list-finite. -/
def listFinitePEmpty : ListFinite PEmpty.{u + 1} where
  elems := []
  complete x := x.elim

/-- `Unit` is strongly list-finite. -/
def listFiniteUnit : ListFinite Unit where
  elems := [()]
  complete x := by cases x; simp

/-- `PUnit` is strongly list-finite. -/
def listFinitePUnit : ListFinite PUnit.{u + 1} where
  elems := [PUnit.unit]
  complete x := by cases x; simp

/-- `Bool` is strongly list-finite. -/
def listFiniteBool : ListFinite Bool where
  elems := [false, true]
  complete x := by cases x <;> simp

/-- `Fin n` is strongly list-finite. -/
def listFiniteFin (n : ℕ) : ListFinite (Fin n) where
  elems := List.finRange n
  complete x := List.mem_finRange x

/-- `Option X` is strongly list-finite when `X` is. -/
def ListFinite.option {X : Type u} (hX : ListFinite X) : ListFinite (Option X) where
  elems := none :: hX.elems.map some
  complete x := by
    cases x with
    | none => simp
    | some a => simp [hX.complete a]

/-- `X × Y` is strongly list-finite when `X` and `Y` are. -/
def ListFinite.prod {X : Type u} {Y : Type v} (hX : ListFinite X) (hY : ListFinite Y) :
    ListFinite (X × Y) where
  elems := hX.elems.flatMap fun x => hY.elems.map fun y => (x, y)
  complete p := by
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨p.1, hX.complete p.1, p.2, hY.complete p.2, rfl⟩

/-- `X ⊕ Y` is strongly list-finite when `X` and `Y` are. -/
def ListFinite.sum {X : Type u} {Y : Type v} (hX : ListFinite X) (hY : ListFinite Y) :
    ListFinite (X ⊕ Y) where
  elems := hX.elems.map Sum.inl ++ hY.elems.map Sum.inr
  complete x := by
    cases x with
    | inl a => simp [hX.complete a]
    | inr b => simp [hY.complete b]

/-- Functions `Fin n → X` are strongly list-finite when `X` is. -/
def ListFinite.finFun {X : Type u} (hX : ListFinite X) : ∀ n : ℕ, ListFinite (Fin n → X)
  | 0 =>
    { elems := [Fin.elim0]
      complete f := by
        simp only [List.mem_singleton]
        funext i
        exact i.elim0 }
  | n + 1 =>
    let ih := hX.finFun n
    { elems := hX.elems.flatMap fun x => ih.elems.map fun f => Fin.cons x f
      complete f := by
        simp only [List.mem_flatMap, List.mem_map]
        refine ⟨f 0, hX.complete (f 0), fun i => f i.succ, ih.complete _, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i <;> simp }

/-- Surjective image of a strongly list-finite type is strongly list-finite. -/
def ListFinite.ofSurjective {X : Type u} {Y : Type v} (hX : ListFinite X)
    (f : X → Y) (hf : Function.Surjective f) : ListFinite Y where
  elems := hX.elems.map f
  complete y := by
    obtain ⟨x, rfl⟩ := hf y
    exact List.mem_map_of_mem (hX.complete x)

/-- Decidable subtype `{x : X // f x = true}` is strongly list-finite when `X` is. -/
def ListFinite.subtypeBool {X : Type u} (hX : ListFinite X) (f : X → Bool) :
    ListFinite {x : X // f x = true} where
  elems := hX.elems.filterMap fun x => if h : f x = true then some ⟨x, h⟩ else none
  complete := by
    rintro ⟨x, hx⟩
    simp only [List.mem_filterMap]
    exact ⟨x, hX.complete x, by simp [hx]⟩

/-- Universal quantification over a list-finite type preserves decidability. -/
def ListFinite.decidableForall {X : Type u} (hX : ListFinite X) {p : X → Prop}
    (dp : DecidablePred p) : Decidable (∀ x : X, p x) :=
  let _ := dp
  decidable_of_iff (∀ x ∈ hX.elems, p x) ⟨fun h x => h x (hX.complete x), fun h x _ => h x⟩

/-- Existential quantification over a list-finite type preserves decidability. -/
def ListFinite.decidableExists {X : Type u} (hX : ListFinite X) {p : X → Prop}
    (dp : DecidablePred p) : Decidable (∃ x : X, p x) :=
  let _ := dp
  decidable_of_iff (∃ x ∈ hX.elems, p x)
    ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hX.complete x, hx⟩⟩

/-- Convert a discrete `ListFinite X` into a Mathlib `Fintype X`. -/
@[instance_reducible]
def ListFinite.toFintype {X : Type u} [DecidableEq X] (hX : ListFinite X) : Fintype X where
  elems := hX.elems.toFinset
  complete x := List.mem_toFinset.mpr (hX.complete x)

/-! #### Finite Pigeonhole Principle (without discreteness) -/

/-- Constructive duplicate predicate on lists (does not require `DecidableEq`). -/
inductive HasDup {X : Type u} : List X → Prop
  | hd {x : X} {l : List X} : x ∈ l → HasDup (x :: l)
  | tl {x : X} {l : List X} : HasDup l → HasDup (x :: l)

/-- Equivalent splitting characterization of `HasDup`. -/
lemma hasDup_iff_exists_append {X : Type u} {l : List X} :
    HasDup l ↔ ∃ l₁ l₂ l₃ x, l = l₁ ++ x :: l₂ ++ x :: l₃ := by
  constructor
  · intro h
    induction h with
    | @hd x l hx =>
      obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hx
      exact ⟨[], l₂, l₃, x, rfl⟩
    | @tl x l _ ih =>
      obtain ⟨l₁, l₂, l₃, y, rfl⟩ := ih
      exact ⟨x :: l₁, l₂, l₃, y, rfl⟩
  · rintro ⟨l₁, l₂, l₃, x, rfl⟩
    induction l₁ with
    | nil =>
      exact .hd (by simp)
    | cons a l₁ ih =>
      exact .tl ih

private lemma hasDup_insert {X : Type u} {l₁ l₂ : List X} {y : X}
    (h : HasDup (l₁ ++ l₂)) : HasDup (l₁ ++ y :: l₂) := by
  induction l₁ with
  | nil => exact .tl h
  | cons a l₁ ih =>
    cases h with
    | hd hm =>
      apply HasDup.hd
      rcases List.mem_append.mp hm with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem y h2)
    | tl ht => exact .tl (ih ht)

private lemma list_split_incl {X : Type u} {y : X} {m' : List X} :
    ∀ l : List X, (∀ x ∈ l, x = y ∨ x ∈ m') →
      (∀ x ∈ l, x ∈ m') ∨ ∃ l₁ l₂, l = l₁ ++ y :: l₂
  | [], _ => Or.inl (fun _ h => nomatch h)
  | a :: l, h => by
    rcases h a (by simp) with rfl | ham'
    · exact Or.inr ⟨[], l, rfl⟩
    · rcases list_split_incl l (fun x hx => h x (by simp [hx])) with hall | ⟨l₁, l₂, rfl⟩
      · exact Or.inl fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ham'
          · exact hall x hx'
      · exact Or.inr ⟨a :: l₁, l₂, rfl⟩

/-- Generalized constructive finite pigeonhole lemma (Theorem 2.5 proof):
if `m.length ≤ l.length` and every element of `l` is in `m`, then either `l` contains a duplicate
or `l` is a permutation of `m`. Requires no discreteness on `X`. -/
theorem length_le_and_incl_implies_dup_or_perm {X : Type u} :
    ∀ {m l : List X}, m.length ≤ l.length → (∀ x ∈ l, x ∈ m) → HasDup l ∨ l.Perm m
  | [], l, _, hincl => by
    cases l with
    | nil => exact Or.inr List.Perm.nil
    | cons a _ => exact absurd (hincl a (by simp)) (by simp)
  | y :: m', l, hlen, hincl => by
    have hincl' : ∀ x ∈ l, x = y ∨ x ∈ m' := fun x hx => List.mem_cons.mp (hincl x hx)
    rcases list_split_incl l hincl' with hall | ⟨l₁, l₂, rfl⟩
    · have hlen' : m'.length ≤ l.length := by simp at hlen; omega
      rcases length_le_and_incl_implies_dup_or_perm hlen' hall with hdup | hperm
      · exact Or.inl hdup
      · exfalso
        have hpeq := hperm.length_eq
        simp at hlen
        omega
    · have hincl12 : ∀ x ∈ l₁ ++ l₂, x = y ∨ x ∈ m' := fun x hx => by
        apply hincl'
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      rcases list_split_incl (l₁ ++ l₂) hincl12 with hall | ⟨k₁, k₂, hk⟩
      · have hlen12 : m'.length ≤ (l₁ ++ l₂).length := by
          simp only [List.length_append, List.length_cons] at hlen ⊢
          omega
        rcases length_le_and_incl_implies_dup_or_perm hlen12 hall with hdup | hperm
        · exact Or.inl (hasDup_insert hdup)
        · exact Or.inr (List.perm_middle.trans (hperm.cons y))
      · left
        have hy : y ∈ l₁ ++ l₂ := by rw [hk]; simp
        simp only [List.mem_append] at hy
        rcases hy with hy1 | hy2
        · obtain ⟨a, b, rfl⟩ := List.append_of_mem hy1
          exact hasDup_iff_exists_append.mpr ⟨a, b, l₂, y, by simp [List.append_assoc]⟩
        · obtain ⟨a, b, rfl⟩ := List.append_of_mem hy2
          exact hasDup_iff_exists_append.mpr ⟨l₁, a, b, y, by simp [List.append_assoc]⟩

/-- Constructive finite pigeonhole principle for lists (without discreteness). -/
theorem finite_pigeon_hole {X : Type u} {m l : List X}
    (hlen : m.length < l.length) (hincl : ∀ x ∈ l, x ∈ m) : HasDup l := by
  rcases length_le_and_incl_implies_dup_or_perm (Nat.le_of_lt hlen) hincl with hdup | hperm
  · exact hdup
  · exfalso
    have := hperm.length_eq
    omega

/-- Theorem 2.5 (Finite PHP for relations, `PHP_rel`): If `R : X → Y → Prop` is total from `l` to
a shorter list `m`, then two distinct positions in `l` are related to the same `y ∈ m`. -/
theorem php_rel {X : Type u} {Y : Type v} (R : X → Y → Prop) {l : List X} {m : List Y}
    (hlen : m.length < l.length) (htot : ∀ x ∈ l, ∃ y ∈ m, R x y) :
    ∃ l₁ l₂ l₃ x₁ x₂ y, l = l₁ ++ x₁ :: l₂ ++ x₂ :: l₃ ∧ y ∈ m ∧ R x₁ y ∧ R x₂ y := by
  have hpairs : ∀ (xs : List X), (∀ x ∈ xs, ∃ y ∈ m, R x y) →
      ∃ k : List (X × Y), k.map Prod.fst = xs ∧ ∀ p ∈ k, p.2 ∈ m ∧ R p.1 p.2 := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], rfl, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro h
      obtain ⟨y, hym, hxy⟩ := h x (by simp)
      obtain ⟨k, hk1, hk2⟩ := ih (fun a ha => h a (by simp [ha]))
      refine ⟨(x, y) :: k, by simp [hk1], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hym, hxy⟩
      · exact hk2 p hp'
  obtain ⟨k, hkfst, hkrel⟩ := hpairs l htot
  have hlenk : m.length < (k.map Prod.snd).length := by
    have : k.length = l.length := by rw [← hkfst, List.length_map]
    simp [this, hlen]
  have hinclk : ∀ y ∈ k.map Prod.snd, y ∈ m := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact (hkrel p hp).1
  have hdup := hasDup_iff_exists_append.mp (finite_pigeon_hole hlenk hinclk)
  obtain ⟨a, b, c, y, hyk⟩ := hdup
  have hsplit : ∀ {α β : Type _} (f : α → β) {xs : List α} {u v w : List β} {z : β},
      xs.map f = u ++ z :: v ++ z :: w →
      ∃ (xs₁ xs₂ xs₃ : List α) (p₁ p₂ : α),
        xs = xs₁ ++ p₁ :: xs₂ ++ p₂ :: xs₃ ∧ f p₁ = z ∧ f p₂ = z := by
    intro α β f xs u v w z hmap
    have hmap' : xs.map f = u ++ (z :: (v ++ z :: w)) := by simpa [List.append_assoc] using hmap
    obtain ⟨xs₁, rest₁, hxs₁, _, hrest₁⟩ := List.map_eq_append_iff.mp hmap'
    cases rest₁ with
    | nil => simp at hrest₁
    | cons p₁ rest₁' =>
      simp only [List.map_cons, List.cons.injEq] at hrest₁
      obtain ⟨hp₁, hmap2⟩ := hrest₁
      obtain ⟨xs₂, rest₂, hxs₂, _, hrest₂⟩ := List.map_eq_append_iff.mp hmap2
      cases rest₂ with
      | nil => simp at hrest₂
      | cons p₂ xs₃ =>
        simp only [List.map_cons, List.cons.injEq] at hrest₂
        refine ⟨xs₁, xs₂, xs₃, p₁, p₂, ?_, hp₁, hrest₂.1⟩
        rw [hxs₁, hxs₂]
        simp [List.append_assoc]
  obtain ⟨k₁, k₂, k₃, p₁, p₂, rfl, hp₁, hp₂⟩ := hsplit Prod.snd hyk
  have hrel₁ := hkrel p₁ (by simp)
  have hrel₂ := hkrel p₂ (by simp)
  refine ⟨k₁.map Prod.fst, k₂.map Prod.fst, k₃.map Prod.fst, p₁.1, p₂.1, y, ?_, ?_, ?_, ?_⟩
  · rw [← hkfst]; simp [List.map_append, List.append_assoc]
  · rw [← hp₁]; exact hrel₁.1
  · rw [← hp₁]; exact hrel₁.2
  · rw [← hp₂]; exact hrel₂.2

/-! #### Well-foundedness of strict orders on finite types -/

/-- A strict descending chain `x₀ ≻ x₁ ≻ ...` (with `R` being the "less than" relation, so
`R next curr`). -/
private inductive DescChain {X : Type u} (R : X → X → Prop) : List X → Prop
  | nil : DescChain R []
  | single (x : X) : DescChain R [x]
  | cons {x y : X} {l : List X} : R y x → DescChain R (y :: l) → DescChain R (x :: y :: l)

private lemma descChain_rel_of_mem {X : Type u} {R : X → X → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {x : X} {l : List X}, DescChain R (x :: l) → ∀ z ∈ l, R z x
  | _, [], _, _, h => nomatch h
  | x, y :: l, .cons hyx hc, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hyx
    · exact htrans z y x (descChain_rel_of_mem htrans hc z hz') hyx

private lemma descChain_no_dup {X : Type u} {R : X → X → Prop}
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l : List X}, DescChain R l → ¬ HasDup l
  | [], _, h => nomatch h
  | [_], _, h => by
    cases h with
    | hd hm => exact nomatch hm
    | tl ht => exact nomatch ht
  | x :: y :: l, .cons hyx hc, hdup => by
    cases hdup with
    | hd hm =>
      exact hirr x (descChain_rel_of_mem htrans (.cons hyx hc) x hm)
    | tl ht =>
      exact descChain_no_dup hirr htrans hc ht

private lemma acc_of_bounded_chain {X : Type u} {R : X → X → Prop} :
    ∀ (n : ℕ) (x : X), (∀ l : List X, l.length = n → ¬ DescChain R (x :: l)) → Acc R x
  | 0, x, h => False.elim (h [] rfl (.single x))
  | n + 1, x, h =>
    Acc.intro x fun y hyx =>
      acc_of_bounded_chain n y fun l hl hchain =>
        h (y :: l) (by simp [hl]) (.cons hyx hchain)

/-- Fact 2.6 (`wf_strict_order_finite`): Every strict order (irreflexive and transitive binary
relation) on a weakly finite type is constructively well-founded. -/
theorem wf_strict_order_finite {X : Type u} {R : X → X → Prop}
    (hfin : WeakListFinite X) (hirr : ∀ x, ¬ R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c) : WellFounded R := by
  obtain ⟨m, hm⟩ := hfin
  refine ⟨fun x => acc_of_bounded_chain m.length x fun l hl hchain => ?_⟩
  have hlen : m.length < (x :: l).length := by simp [hl]
  have hincl : ∀ z ∈ x :: l, z ∈ m := fun z _ => hm z
  exact descChain_no_dup hirr htrans hchain (finite_pigeon_hole hlen hincl)

/-! #### Finite Decidable Quotients and Bijections -/

/-- The quotient of `X` by an equivalence relation `eqv` realized concretely onto `Fin n`
(Theorem 2.7). -/
structure FinQuotient {X : Type u} (eqv : X → X → Prop) : Type u where
  /-- Number of equivalence classes. -/
  card : ℕ
  /-- Projection to the class index. -/
  cls : X → Fin card
  /-- Canonical representative for each class. -/
  repr : Fin card → X
  /-- `repr` is a right inverse of `cls`. -/
  cls_repr : ∀ p : Fin card, cls (repr p) = p
  /-- Two elements have the same class iff they are equivalent. -/
  eqv_iff : ∀ x y : X, eqv x y ↔ cls x = cls y

/-- Deduplicate a list modulo a decidable equivalence relation. -/
private def dedupRel {X : Type u} (eqv : X → X → Prop) (dec : ∀ x y, Decidable (eqv x y)) :
    List X → List X
  | [] => []
  | x :: l =>
    let l' := dedupRel eqv dec l
    if l'.any (fun y => @decide (eqv x y) (dec x y)) then l' else x :: l'

private lemma dedupRel_cover {X : Type u} (eqv : X → X → Prop) (heqv : Equivalence eqv)
    (dec : ∀ x y, Decidable (eqv x y)) (l : List X) :
    ∀ x ∈ l, ∃ y ∈ dedupRel eqv dec l, eqv x y := by
  induction l with
  | nil => intro _ h; exact nomatch h
  | cons a l ih =>
    intro x hx
    simp only [dedupRel]
    by_cases hany : (dedupRel eqv dec l).any (fun y => @decide (eqv a y) (dec a y)) = true
    · simp only [hany, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hxl
      · rw [List.any_eq_true] at hany
        obtain ⟨y, hy, hdec⟩ := hany
        exact ⟨y, hy, @of_decide_eq_true (eqv x y) (dec x y) hdec⟩
      · exact ih x hxl
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hxl
      · exact ⟨x, by simp, heqv.refl x⟩
      · obtain ⟨y, hy, hxy⟩ := ih x hxl
        exact ⟨y, by simp [hy], hxy⟩

private lemma dedupRel_pairwise {X : Type u} (eqv : X → X → Prop)
    (dec : ∀ x y, Decidable (eqv x y)) (l : List X) :
    (dedupRel eqv dec l).Pairwise (fun x y => ¬ eqv x y) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    simp only [dedupRel]
    split_ifs with hany
    · exact ih
    · refine List.Pairwise.cons ?_ ih
      intro y hy hay
      apply hany
      rw [List.any_eq_true]
      exact ⟨y, hy, @decide_eq_true (eqv a y) (dec a y) hay⟩

/-- Find the first index in `l` whose element is `eqv`-equivalent to `x`. -/
private def findEquivIdx {X : Type u} (eqv : X → X → Prop) (dec : ∀ x y, Decidable (eqv x y))
    (x : X) : ∀ (l : List X), (∃ y ∈ l, eqv x y) → Fin l.length
  | [], hex => False.elim (by obtain ⟨_, hm, _⟩ := hex; exact nomatch hm)
  | a :: l', hex =>
    @dite _ (eqv x a) (dec x a)
      (fun _ => ⟨0, Nat.zero_lt_succ _⟩)
      (fun hna =>
        have hex' : ∃ y ∈ l', eqv x y := by
          obtain ⟨y, hy, hxy⟩ := hex
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd hxy hna
          · exact ⟨y, hy', hxy⟩
        let idx := findEquivIdx eqv dec x l' hex'
        ⟨idx.1 + 1, Nat.succ_lt_succ idx.2⟩)

private lemma findEquivIdx_spec {X : Type u} (eqv : X → X → Prop)
    (dec : ∀ x y, Decidable (eqv x y)) (x : X) :
    ∀ (l : List X) (hex : ∃ y ∈ l, eqv x y),
      eqv x (l[(findEquivIdx eqv dec x l hex).1]'(findEquivIdx eqv dec x l hex).2)
  | [], hex => False.elim (by obtain ⟨_, hm, _⟩ := hex; exact nomatch hm)
  | a :: l', hex => by
    simp only [findEquivIdx]
    split_ifs with hxa
    · exact hxa
    · exact findEquivIdx_spec eqv dec x l' _

private lemma eq_of_pairwise_not_rel {X : Type u} {R : X → X → Prop}
    (hsym : ∀ {a b}, R a b → R b a)
    {l : List X} (hpw : l.Pairwise (fun a b => ¬ R a b)) {i j : Fin l.length}
    (h : R l[i.1] l[j.1]) : i = j := by
  rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact absurd h (List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hlt)
  · exact Fin.ext heq
  · exact absurd (hsym h) (List.pairwise_iff_getElem.mp hpw j.1 i.1 j.2 i.2 hgt)

/-- Theorem 2.7 (Finite decidable quotient, `decidable_EQUIV_fin_quotient`):
Given a decidable equivalence `eqv` with a finite list of representatives covering `X`,
compute a concrete quotient `X / eqv ≃ Fin n`. -/
def decidable_equiv_fin_quotient {X : Type u} (eqv : X → X → Prop) (heqv : Equivalence eqv)
    (dec : ∀ x y, Decidable (eqv x y))
    (l_r : List X) (hcover : ∀ x : X, ∃ y ∈ l_r, eqv x y) : FinQuotient eqv :=
  let lr' := dedupRel eqv dec l_r
  have hcover' : ∀ x : X, ∃ y ∈ lr', eqv x y := fun x => by
    obtain ⟨y, hy, hxy⟩ := hcover x
    obtain ⟨z, hz, hyz⟩ := dedupRel_cover eqv heqv dec l_r y hy
    exact ⟨z, hz, heqv.trans hxy hyz⟩
  have hpw : lr'.Pairwise (fun a b => ¬ eqv a b) := dedupRel_pairwise eqv dec l_r
  let cls : X → Fin lr'.length := fun x => findEquivIdx eqv dec x lr' (hcover' x)
  let repr : Fin lr'.length → X := fun p => lr'[p.1]'p.2
  { card := lr'.length
    cls := cls
    repr := repr
    cls_repr := fun p => by
      have hspec : eqv (repr p) (repr (cls (repr p))) :=
        findEquivIdx_spec eqv dec (repr p) lr' (hcover' (repr p))
      exact (eq_of_pairwise_not_rel (fun h => heqv.symm h) hpw hspec).symm
    eqv_iff := fun x y => by
      have hx : eqv x (repr (cls x)) := findEquivIdx_spec eqv dec x lr' (hcover' x)
      have hy : eqv y (repr (cls y)) := findEquivIdx_spec eqv dec y lr' (hcover' y)
      constructor
      · intro hxy
        have hrepr : eqv (repr (cls x)) (repr (cls y)) :=
          heqv.trans (heqv.symm hx) (heqv.trans hxy hy)
        exact eq_of_pairwise_not_rel (fun h => heqv.symm h) hpw hrepr
      · intro hcls
        rw [← hcls] at hy
        exact heqv.trans hx (heqv.symm hy) }

/-- Corollary 2.8 (`finite_t_discrete_bij_t_pos`): Every strongly finite discrete type computes
a bijection with `Fin n` for some `n : ℕ`. -/
def finite_discrete_equiv_fin {X : Type u} (hfin : ListFinite X) [DecidableEq X] :
    Σ n : ℕ, X ≃ Fin n :=
  let q := decidable_equiv_fin_quotient (· = ·) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    (fun x y => inferInstance) hfin.elems (fun x => ⟨x, hfin.complete x, rfl⟩)
  ⟨q.card,
    { toFun := q.cls
      invFun := q.repr
      left_inv := fun x => by
        have h := q.cls_repr (q.cls x)
        exact ((q.eqv_iff (q.repr (q.cls x)) x).mpr h)
      right_inv := q.cls_repr }⟩

/-! #### Weak Powerset -/

/-- Inductive construction of the weak powerset over a list `l : List X` (Lemma 2.9). -/
def weakPowersetAux {X : Type u} : List X → List (X → Prop)
  | [] => [fun _ => True]
  | x :: l =>
    let ll := weakPowersetAux l
    ll.map (fun p z => x ≠ z ∧ p z) ++ ll.map (fun p z => x = z ∨ p z)

lemma weakPowersetAux_length {X : Type u} (l : List X) :
    (weakPowersetAux l).length = 2 ^ l.length := by
  induction l with
  | nil => simp [weakPowersetAux]
  | cons x l ih =>
    simp [weakPowersetAux, ih, Nat.pow_succ, Nat.mul_two]

private lemma weakPowersetAux_spec {X : Type u} (l : List X) :
    ∀ p : X → Prop, (∀ x ∈ l, p x ∨ ¬ p x) →
      ∃ q ∈ weakPowersetAux l, ∀ x ∈ l, p x ↔ q x := by
  induction l with
  | nil =>
    intro p _
    exact ⟨fun _ => True, by simp [weakPowersetAux], fun _ h => nomatch h⟩
  | cons a l ih =>
    intro p hp
    obtain ⟨q, hqmem, hqspec⟩ := ih p (fun x hx => hp x (by simp [hx]))
    rcases hp a (by simp) with hpa | hnpa
    · refine ⟨fun z => a = z ∨ q z, ?_, ?_⟩
      · simp only [weakPowersetAux, List.mem_append, List.mem_map]
        exact Or.inr ⟨q, hqmem, rfl⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact ⟨fun _ => Or.inl rfl, fun _ => hpa⟩
        · constructor
          · intro hpx; exact Or.inr ((hqspec x hxl).mp hpx)
          · rintro (rfl | hqx)
            · exact hpa
            · exact (hqspec x hxl).mpr hqx
    · refine ⟨fun z => a ≠ z ∧ q z, ?_, ?_⟩
      · simp only [weakPowersetAux, List.mem_append, List.mem_map]
        exact Or.inl ⟨q, hqmem, rfl⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact ⟨fun h => absurd h hnpa, fun ⟨hne, _⟩ => absurd rfl hne⟩
        · constructor
          · intro hpx
            exact ⟨fun hax => hnpa (hax ▸ hpx), (hqspec x hxl).mp hpx⟩
          · rintro ⟨_, hqx⟩
            exact (hqspec x hxl).mpr hqx

/-- Lemma 2.9 (Weak powerset, `finite_t_weak_dec_powerset`): For every strongly finite type `X`,
one can compute a list `ll : List (X → Prop)` of length `2 ^ hfin.elems.length` containing every
weakly decidable predicate on `X` up to extensional equivalence. -/
def finite_weak_dec_powerset {X : Type u} (hfin : ListFinite X) :
    { ll : List (X → Prop) //
      ll.length = 2 ^ hfin.elems.length ∧
      ∀ p : X → Prop, (∀ x, p x ∨ ¬ p x) → ∃ q ∈ ll, ∀ x, p x ↔ q x } :=
  ⟨weakPowersetAux hfin.elems,
   weakPowersetAux_length hfin.elems,
   fun p hp => by
     obtain ⟨q, hqm, hqs⟩ := weakPowersetAux_spec hfin.elems p (fun x _ => hp x)
     exact ⟨q, hqm, fun x => hqs x (hfin.complete x)⟩⟩

end Papers.arxiv_2104_14445
