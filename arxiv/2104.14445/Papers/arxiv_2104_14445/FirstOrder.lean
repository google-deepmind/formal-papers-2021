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

public import «Papers».arxiv_2104_14445.Defs

/-!
# Equality-Free Constructive First-Order Logic

This module formalizes Section 2.4 of Kirst and Larchey-Wendling (`arXiv:2104.14445v5`):
first-order signatures `S = (Funcs; Preds)`, unscoped de Bruijn terms and formulas with primitive
connectives (`⊥`, `→`, `∧`, `∨`) and quantifiers (`∀`, `∃`), free variables and symbol lists,
Tarski-style semantics, decidability of satisfaction in finite decidable models (Fact 2.11),
and the satisfiability predicates `SAT`, `FSAT`, `FSAT'`, `FSATEQ`, `FSATIn`, and `FSAT'c`.

## Main declarations

- `Papers.arxiv_2104_14445.FOSig`, `BinOp`, `Quant`, `FOTerm`, `FOForm`
- `Papers.arxiv_2104_14445.FOModel`, `FOModelDecidable`, `deBruijnExt`
- `Papers.arxiv_2104_14445.FOTerm.eval`, `FOForm.Sat`
- `Papers.arxiv_2104_14445.FOForm.decidableSat` (Fact 2.11, `fol_sem_dec`)
- `Papers.arxiv_2104_14445.SAT`, `FSATAt`, `FSAT`, `FSAT'`, `FSATEQ`, `FSATIn`, `FSAT'c`
-/

public section

namespace Papers.arxiv_2104_14445

universe u v w

/-! ### Signatures, Terms, and Formulas -/

/-- A first-order signature `S = (Funcs; Preds)` with arity functions (Section 2.4). -/
structure FOSig : Type (max (u + 1) (v + 1)) where
  /-- Type of function symbols. -/
  Funcs : Type u
  /-- Type of relation (predicate) symbols. -/
  Preds : Type v
  /-- Arity of each function symbol. -/
  arFuncs : Funcs → ℕ
  /-- Arity of each relation symbol. -/
  arPreds : Preds → ℕ

/-- Binary propositional connectives of constructive first-order logic. -/
inductive BinOp : Type
  | imp
  | conj
  | disj
deriving DecidableEq, Repr

/-- Meta-level semantics of a binary connective. -/
def BinOp.eval : BinOp → Prop → Prop → Prop
  | .imp, P, Q => P → Q
  | .conj, P, Q => P ∧ Q
  | .disj, P, Q => P ∨ Q

@[simp] lemma BinOp.eval_imp (P Q : Prop) : BinOp.imp.eval P Q = (P → Q) := by rfl
@[simp] lemma BinOp.eval_conj (P Q : Prop) : BinOp.conj.eval P Q = (P ∧ Q) := by rfl
@[simp] lemma BinOp.eval_disj (P Q : Prop) : BinOp.disj.eval P Q = (P ∨ Q) := by rfl

/-- Quantifiers of constructive first-order logic. -/
inductive Quant : Type
  | all
  | ex
deriving DecidableEq, Repr

/-- Meta-level semantics of a quantifier over domain `D`. -/
def Quant.eval {D : Type w} : Quant → (D → Prop) → Prop
  | .all, P => ∀ a : D, P a
  | .ex, P => ∃ a : D, P a

@[simp] lemma Quant.eval_all {D : Type w} (P : D → Prop) :
    Quant.eval .all P = (∀ a : D, P a) := by rfl

@[simp] lemma Quant.eval_ex {D : Type w} (P : D → Prop) :
    Quant.eval .ex P = (∃ a : D, P a) := by rfl

/-- First-order terms over a signature `S` in unscoped de Bruijn representation (Section 2.4). -/
inductive FOTerm (S : FOSig.{u, v}) : Type u
  | var : ℕ → FOTerm S
  | func : (f : S.Funcs) → (Fin (S.arFuncs f) → FOTerm S) → FOTerm S

/-- First-order formulas over a signature `S` in unscoped de Bruijn representation,
without built-in equality and with primitive connectives and quantifiers (Section 2.4). -/
inductive FOForm (S : FOSig.{u, v}) : Type (max u v)
  | bot : FOForm S
  | atom : (P : S.Preds) → (Fin (S.arPreds P) → FOTerm S) → FOForm S
  | bin : BinOp → FOForm S → FOForm S → FOForm S
  | quant : Quant → FOForm S → FOForm S

namespace FOForm

variable {S : FOSig.{u, v}}

/-- Implication `φ →̇ ψ`. -/
def imp (φ ψ : FOForm S) : FOForm S := .bin .imp φ ψ

/-- Conjunction `φ ∧̇ ψ`. -/
def conj (φ ψ : FOForm S) : FOForm S := .bin .conj φ ψ

/-- Disjunction `φ ∨̇ ψ`. -/
def disj (φ ψ : FOForm S) : FOForm S := .bin .disj φ ψ

/-- Negation `¬̇ φ := φ →̇ ⊥̇`. -/
def neg (φ : FOForm S) : FOForm S := imp φ .bot

/-- Truth `⊤̇ := ⊥̇ →̇ ⊥̇`. -/
def top : FOForm S := imp .bot .bot

/-- Bi-implication `φ ↔̇ ψ := (φ →̇ ψ) ∧̇ (ψ →̇ φ)`. -/
def iff (φ ψ : FOForm S) : FOForm S := conj (imp φ ψ) (imp ψ φ)

/-- Universal quantification `∀̇ φ`. -/
def all (φ : FOForm S) : FOForm S := .quant .all φ

/-- Existential quantification `∃̇ φ`. -/
def ex (φ : FOForm S) : FOForm S := .quant .ex φ

/-- Finite conjunction over a list of formulas. -/
def bigConj : List (FOForm S) → FOForm S
  | [] => top
  | φ :: l => conj φ (bigConj l)

/-- Finite disjunction over a list of formulas. -/
def bigDisj : List (FOForm S) → FOForm S
  | [] => .bot
  | φ :: l => disj φ (bigDisj l)

/-- Prefix `n` universal quantifiers `∀̇^n φ`. -/
def iterAll : ℕ → FOForm S → FOForm S
  | 0, φ => φ
  | n + 1, φ => all (iterAll n φ)

/-- Prefix `n` existential quantifiers `∃̇^n φ`. -/
def iterEx : ℕ → FOForm S → FOForm S
  | 0, φ => φ
  | n + 1, φ => ex (iterEx n φ)

end FOForm

/-! ### Helper vector constructors -/

/-- Build a 1-element vector `Fin n → α` given `n = 1`. -/
def vec1 {α : Type w} {n : ℕ} (_hn : n = 1) (x : α) : Fin n → α :=
  fun _ => x

/-- Build a 2-element vector `Fin n → α` given `n = 2`. -/
def vec2 {α : Type w} {n : ℕ} (hn : n = 2) (x y : α) : Fin n → α :=
  fun i => if (i.cast hn).1 = 0 then x else y

@[simp]
lemma vec1_apply {α : Type w} {n : ℕ} (hn : n = 1) (x : α) (i : Fin n) :
    vec1 hn x i = x := by rfl

lemma vec2_zero {α : Type w} {n : ℕ} (hn : n = 2) (x y : α) :
    vec2 hn x y ⟨0, by omega⟩ = x := by
  simp [vec2]

lemma vec2_one {α : Type w} {n : ℕ} (hn : n = 2) (x y : α) :
    vec2 hn x y ⟨1, by omega⟩ = y := by
  simp [vec2]

lemma vec2_comp {α : Type w} {β : Type _} {n : ℕ} (hn : n = 2) (f : α → β) (x y : α) :
    (fun i => f (vec2 hn x y i)) = vec2 hn (f x) (f y) := by
  funext i
  simp only [vec2]
  split_ifs <;> rfl

/-- Collect elements of `f : Fin n → α` into a list, recursively on `n`. -/
def finToList {α : Type w} : ∀ {n : ℕ}, (Fin n → α) → List α
  | 0, _ => []
  | _ + 1, f => f 0 :: finToList (fun i => f i.succ)

lemma mem_finToList_iff {α : Type w} :
    ∀ {n : ℕ} {f : Fin n → α} {a : α}, a ∈ finToList f ↔ ∃ i : Fin n, f i = a
  | 0, _, _ => by simp [finToList]
  | _ + 1, f, a => by
    simp only [finToList, List.mem_cons, mem_finToList_iff]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ ?_ i
      · exact Or.inl rfl
      · intro j; exact Or.inr ⟨j, rfl⟩

/-! ### Free Variables, Occurring Symbols, and Substitution -/

/-- List of variables occurring in a first-order term. -/
def FOTerm.vars {S : FOSig.{u, v}} : FOTerm S → List ℕ
  | .var x => [x]
  | .func _ ts => (finToList (fun i => (ts i).vars)).flatten

@[simp]
lemma FOTerm.vars_var {S : FOSig.{u, v}} (x : ℕ) :
    (FOTerm.var (S := S) x).vars = [x] := by rfl

@[simp]
lemma FOTerm.vars_func {S : FOSig.{u, v}} (f : S.Funcs) (ts : Fin (S.arFuncs f) → FOTerm S) :
    (FOTerm.func f ts).vars = (finToList (fun i => (ts i).vars)).flatten := by rfl

lemma FOTerm.mem_vars_func_iff {S : FOSig.{u, v}} {f : S.Funcs}
    {ts : Fin (S.arFuncs f) → FOTerm S} {x : ℕ} :
    x ∈ (FOTerm.func f ts).vars ↔ ∃ i : Fin (S.arFuncs f), x ∈ (ts i).vars := by
  simp [List.mem_flatten, mem_finToList_iff]

/-- List of function symbols occurring in a first-order term. -/
def FOTerm.funcs {S : FOSig.{u, v}} : FOTerm S → List S.Funcs
  | .var _ => []
  | .func f ts => f :: (finToList (fun i => (ts i).funcs)).flatten

@[simp]
lemma FOTerm.funcs_var {S : FOSig.{u, v}} (x : ℕ) :
    (FOTerm.var (S := S) x).funcs = [] := by rfl

@[simp]
lemma FOTerm.funcs_func {S : FOSig.{u, v}} (f : S.Funcs) (ts : Fin (S.arFuncs f) → FOTerm S) :
    (FOTerm.func f ts).funcs = f :: (finToList (fun i => (ts i).funcs)).flatten := by rfl

lemma FOTerm.mem_funcs_func_iff {S : FOSig.{u, v}} {f g : S.Funcs}
    {ts : Fin (S.arFuncs f) → FOTerm S} :
    g ∈ (FOTerm.func f ts).funcs ↔ g = f ∨ ∃ i : Fin (S.arFuncs f), g ∈ (ts i).funcs := by
  simp [List.mem_flatten, mem_finToList_iff]

/-- List of free variables occurring in a first-order formula (Section 2.4). -/
def FOForm.freeVars {S : FOSig.{u, v}} : FOForm S → List ℕ
  | .bot => []
  | .atom _ ts => (finToList (fun i => (ts i).vars)).flatten
  | .bin _ φ ψ => φ.freeVars ++ ψ.freeVars
  | .quant _ φ => φ.freeVars.filterMap fun x => match x with | 0 => none | n + 1 => some n

@[simp]
lemma FOForm.freeVars_bot {S : FOSig.{u, v}} :
    (FOForm.bot (S := S)).freeVars = [] := by rfl

@[simp]
lemma FOForm.freeVars_bin {S : FOSig.{u, v}} (op : BinOp) (φ ψ : FOForm S) :
    (FOForm.bin op φ ψ).freeVars = φ.freeVars ++ ψ.freeVars := by rfl

lemma FOForm.mem_freeVars_quant_iff {S : FOSig.{u, v}} {q : Quant} {φ : FOForm S} {x : ℕ} :
    x ∈ (FOForm.quant q φ).freeVars ↔ x + 1 ∈ φ.freeVars := by
  simp only [freeVars, List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, hsome⟩
    cases y with
    | zero => simp at hsome
    | succ n =>
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact hy
  · intro hx
    exact ⟨x + 1, hx, rfl⟩

lemma FOForm.mem_freeVars_iterEx_iff {S : FOSig.{u, v}} :
    ∀ {n : ℕ} {φ : FOForm S} {x : ℕ},
      x ∈ (FOForm.iterEx n φ).freeVars ↔ x + n ∈ φ.freeVars
  | 0, _, _ => by simp [iterEx]
  | n + 1, φ, x => by
    simp only [iterEx, ex, mem_freeVars_quant_iff, mem_freeVars_iterEx_iff]
    have : x + 1 + n = x + (n + 1) := by omega
    rw [this]

lemma FOForm.mem_freeVars_atom_iff {S : FOSig.{u, v}} {P : S.Preds}
    {ts : Fin (S.arPreds P) → FOTerm S} {x : ℕ} :
    x ∈ (FOForm.atom P ts).freeVars ↔ ∃ i, x ∈ (ts i).vars := by
  simp [freeVars, List.mem_flatten, mem_finToList_iff]

/-- A formula is closed if it has no free variables (Section 2.4). -/
def FOForm.IsClosed {S : FOSig.{u, v}} (φ : FOForm S) : Prop :=
  φ.freeVars = []

lemma FOForm.isClosed_iff {S : FOSig.{u, v}} {φ : FOForm S} :
    φ.IsClosed ↔ ∀ x, x ∉ φ.freeVars := by
  simp only [IsClosed, List.eq_nil_iff_forall_not_mem]

/-- List of function symbols occurring in a first-order formula (Section 2.4). -/
def FOForm.funcs {S : FOSig.{u, v}} : FOForm S → List S.Funcs
  | .bot => []
  | .atom _ ts => (finToList (fun i => (ts i).funcs)).flatten
  | .bin _ φ ψ => φ.funcs ++ ψ.funcs
  | .quant _ φ => φ.funcs

@[simp] lemma FOForm.funcs_bot {S : FOSig.{u, v}} : (FOForm.bot (S := S)).funcs = [] := by rfl
@[simp] lemma FOForm.funcs_bin {S : FOSig.{u, v}} (op : BinOp) (φ ψ : FOForm S) :
    (FOForm.bin op φ ψ).funcs = φ.funcs ++ ψ.funcs := by rfl
@[simp] lemma FOForm.funcs_quant {S : FOSig.{u, v}} (q : Quant) (φ : FOForm S) :
    (FOForm.quant q φ).funcs = φ.funcs := by rfl

lemma FOForm.mem_funcs_atom_iff {S : FOSig.{u, v}} {P : S.Preds}
    {ts : Fin (S.arPreds P) → FOTerm S} {f : S.Funcs} :
    f ∈ (FOForm.atom P ts).funcs ↔ ∃ i, f ∈ (ts i).funcs := by
  simp [funcs, List.mem_flatten, mem_finToList_iff]

/-- List of relation symbols occurring in a first-order formula (Section 2.4). -/
def FOForm.preds {S : FOSig.{u, v}} : FOForm S → List S.Preds
  | .bot => []
  | .atom P _ => [P]
  | .bin _ φ ψ => φ.preds ++ ψ.preds
  | .quant _ φ => φ.preds

@[simp] lemma FOForm.preds_bot {S : FOSig.{u, v}} : (FOForm.bot (S := S)).preds = [] := by rfl
@[simp] lemma FOForm.preds_atom {S : FOSig.{u, v}} (P : S.Preds)
    (ts : Fin (S.arPreds P) → FOTerm S) : (FOForm.atom P ts).preds = [P] := by rfl
@[simp] lemma FOForm.preds_bin {S : FOSig.{u, v}} (op : BinOp) (φ ψ : FOForm S) :
    (FOForm.bin op φ ψ).preds = φ.preds ++ ψ.preds := by rfl
@[simp] lemma FOForm.preds_quant {S : FOSig.{u, v}} (q : Quant) (φ : FOForm S) :
    (FOForm.quant q φ).preds = φ.preds := by rfl

/-- Strict upper bound on all free variables of `φ`. -/
def FOForm.maxFreeVar {S : FOSig.{u, v}} (φ : FOForm S) : ℕ :=
  φ.freeVars.foldr (fun x acc => max (x + 1) acc) 0

lemma FOForm.lt_maxFreeVar {S : FOSig.{u, v}} {φ : FOForm S} {x : ℕ} (hx : x ∈ φ.freeVars) :
    x < φ.maxFreeVar := by
  unfold maxFreeVar
  generalize φ.freeVars = l at hx ⊢
  induction l with
  | nil => exact nomatch hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hxl
    · omega
    · have := ih hxl; omega

/-- Parallel term substitution. -/
def FOTerm.subst {S : FOSig.{u, v}} (σ : ℕ → FOTerm S) : FOTerm S → FOTerm S
  | .var x => σ x
  | .func f ts => .func f (fun i => (ts i).subst σ)

@[simp]
lemma FOTerm.subst_var {S : FOSig.{u, v}} (σ : ℕ → FOTerm S) (x : ℕ) :
    (FOTerm.var x).subst σ = σ x := by rfl

@[simp]
lemma FOTerm.subst_func {S : FOSig.{u, v}} (σ : ℕ → FOTerm S) (f : S.Funcs)
    (ts : Fin (S.arFuncs f) → FOTerm S) :
    (FOTerm.func f ts).subst σ = .func f (fun i => (ts i).subst σ) := by rfl

lemma FOTerm.mem_funcs_subst_iff {S : FOSig.{u, v}} {σ : ℕ → FOTerm S} {t : FOTerm S}
    {g : S.Funcs} :
    g ∈ (t.subst σ).funcs ↔ g ∈ t.funcs ∨ ∃ x ∈ t.vars, g ∈ (σ x).funcs := by
  induction t with
  | var x => simp
  | func f ts ih =>
    simp only [subst_func, mem_funcs_func_iff, mem_vars_func_iff, ih]
    constructor
    · rintro (rfl | ⟨i, h1 | ⟨x, hx, hg⟩⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨i, h1⟩)
      · exact Or.inr ⟨x, ⟨i, hx⟩, hg⟩
    · rintro ((rfl | ⟨i, h1⟩) | ⟨x, ⟨i, hx⟩, hg⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, Or.inl h1⟩
      · exact Or.inr ⟨i, Or.inr ⟨x, hx, hg⟩⟩

/-- Lift a term substitution under a binder. -/
def deBruijnLift {S : FOSig.{u, v}} (σ : ℕ → FOTerm S) : ℕ → FOTerm S
  | 0 => .var 0
  | n + 1 => (σ n).subst (fun k => .var (k + 1))

@[simp] lemma deBruijnLift_zero {S : FOSig.{u, v}} (σ : ℕ → FOTerm S) :
    deBruijnLift σ 0 = .var 0 := by rfl

@[simp] lemma deBruijnLift_succ {S : FOSig.{u, v}} (σ : ℕ → FOTerm S) (n : ℕ) :
    deBruijnLift σ (n + 1) = (σ n).subst (fun k => .var (k + 1)) := by rfl

lemma mem_funcs_deBruijnLift {S : FOSig.{u, v}} {σ : ℕ → FOTerm S} {x : ℕ} {g : S.Funcs} :
    g ∈ (deBruijnLift σ x).funcs → ∃ y, g ∈ (σ y).funcs := by
  cases x with
  | zero => simp
  | succ n =>
    simp only [deBruijnLift_succ, FOTerm.mem_funcs_subst_iff, FOTerm.funcs_var,
      List.not_mem_nil]
    rintro (h | ⟨_, _, h⟩)
    · exact ⟨n, h⟩
    · exact False.elim h

/-- Parallel substitution on formulas. -/
def FOForm.subst {S : FOSig.{u, v}} (σ : ℕ → FOTerm S) : FOForm S → FOForm S
  | .bot => .bot
  | .atom P ts => .atom P (fun i => (ts i).subst σ)
  | .bin op φ ψ => .bin op (φ.subst σ) (ψ.subst σ)
  | .quant q φ => .quant q (φ.subst (deBruijnLift σ))

lemma FOForm.mem_funcs_subst {S : FOSig.{u, v}} :
    ∀ {φ : FOForm S} {σ : ℕ → FOTerm S} {g : S.Funcs},
      g ∈ (φ.subst σ).funcs → g ∈ φ.funcs ∨ ∃ x, g ∈ (σ x).funcs
  | .bot, _, _, h => nomatch h
  | .atom P ts, σ, g, h => by
    simp only [subst, mem_funcs_atom_iff] at h ⊢
    obtain ⟨i, hi⟩ := h
    rcases FOTerm.mem_funcs_subst_iff.mp hi with h1 | ⟨x, _, h2⟩
    · exact Or.inl ⟨i, h1⟩
    · exact Or.inr ⟨x, h2⟩
  | .bin _ φ ψ, σ, g, h => by
    simp only [subst, funcs_bin, List.mem_append] at h ⊢
    rcases h with h1 | h2
    · rcases mem_funcs_subst h1 with a | b
      · exact Or.inl (Or.inl a)
      · exact Or.inr b
    · rcases mem_funcs_subst h2 with a | b
      · exact Or.inl (Or.inr a)
      · exact Or.inr b
  | .quant _ φ, σ, g, h => by
    simp only [subst, funcs_quant] at h ⊢
    rcases mem_funcs_subst h with h1 | ⟨x, hx⟩
    · exact Or.inl h1
    · exact Or.inr (mem_funcs_deBruijnLift hx)

lemma FOForm.preds_subst {S : FOSig.{u, v}} :
    ∀ (φ : FOForm S) (σ : ℕ → FOTerm S), (φ.subst σ).preds = φ.preds
  | .bot, _ => rfl
  | .atom _ _, _ => rfl
  | .bin _ φ ψ, σ => by simp [subst, preds_subst φ σ, preds_subst ψ σ]
  | .quant _ φ, σ => by simp [subst, preds_subst φ (deBruijnLift σ)]

/-! ### Tarski Semantics -/

/-- A `S`-model `M` over domain `D` (Definition 2.10, `fo_model`). -/
structure FOModel (S : FOSig.{u, v}) (D : Type w) : Type (max u v w) where
  /-- Interpretation of function symbols `f^M : D^{|f|} → D`. -/
  evalFunc : (f : S.Funcs) → (Fin (S.arFuncs f) → D) → D
  /-- Interpretation of relation symbols `P^M ⊆ D^{|P|}`. -/
  evalPred : (P : S.Preds) → Set (Fin (S.arPreds P) → D)

/-- Constructive decidability of all relation interpretations in a `S`-model `M`. -/
abbrev FOModelDecidable {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) : Type (max v w) :=
  ∀ (P : S.Preds) (v : Fin (S.arPreds P) → D), Decidable (v ∈ M.evalPred P)

/-- De Bruijn extension `a · ρ` of an assignment `ρ : ℕ → D` (Definition 2.10). -/
def deBruijnExt {D : Type w} (a : D) (ρ : ℕ → D) : ℕ → D
  | 0 => a
  | n + 1 => ρ n

@[simp] lemma deBruijnExt_zero {D : Type w} (a : D) (ρ : ℕ → D) :
    deBruijnExt a ρ 0 = a := by rfl

@[simp] lemma deBruijnExt_succ {D : Type w} (a : D) (ρ : ℕ → D) (n : ℕ) :
    deBruijnExt a ρ (n + 1) = ρ n := by rfl

/-- Prepend a finite vector `v : Fin k → D` onto an assignment `ρ : ℕ → D`. -/
def prependVec {D : Type w} : ∀ {k : ℕ}, (Fin k → D) → (ℕ → D) → (ℕ → D)
  | 0, _, ρ => ρ
  | _ + 1, v, ρ => deBruijnExt (v 0) (prependVec (fun i => v i.succ) ρ)

lemma prependVec_lt {D : Type w} :
    ∀ {k : ℕ} (v : Fin k → D) (ρ : ℕ → D) (i : Fin k), prependVec v ρ i.1 = v i
  | 0, _, _, i => i.elim0
  | _ + 1, v, ρ, i =>
    Fin.cases rfl (fun j => prependVec_lt (fun m => v m.succ) ρ j) i

lemma prependVec_add {D : Type w} :
    ∀ {k : ℕ} (v : Fin k → D) (ρ : ℕ → D) (n : ℕ), prependVec v ρ (k + n) = ρ n
  | 0, _, ρ, n => by simp [prependVec]
  | k + 1, v, ρ, n => by
    have : k + 1 + n = (k + n) + 1 := by omega
    rw [this, prependVec, deBruijnExt_succ]
    exact prependVec_add (fun m => v m.succ) ρ n

lemma prependVec_snoc {D : Type w} :
    ∀ {k : ℕ} (v : Fin k → D) (a : D) (ρ : ℕ → D),
      prependVec (Fin.snoc (α := fun _ => D) v a) ρ = prependVec v (deBruijnExt a ρ) := by
  intro k v a ρ
  funext n
  by_cases hn : n < k
  · have h1 := prependVec_lt (Fin.snoc (α := fun _ => D) v a) ρ (Fin.castSucc ⟨n, hn⟩)
    have h2 := prependVec_lt v (deBruijnExt a ρ) ⟨n, hn⟩
    simp only [Fin.val_castSucc, Fin.snoc_castSucc] at h1
    exact h1.trans h2.symm
  · by_cases heq : n = k
    · rw [heq]
      have h1 := prependVec_lt (Fin.snoc (α := fun _ => D) v a) ρ (Fin.last k)
      have h2 := prependVec_add v (deBruijnExt a ρ) 0
      simp only [Fin.val_last, Fin.snoc_last] at h1
      simp only [Nat.add_zero, deBruijnExt_zero] at h2
      exact h1.trans h2.symm
    · have hgt : k + 1 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = (k + 1) + m := ⟨n - (k + 1), by omega⟩
      rw [prependVec_add]
      have : k + 1 + m = k + (m + 1) := by omega
      rw [this, prependVec_add, deBruijnExt_succ]

/-- Term evaluation `ρ̂ t` in a model `M` (Definition 2.10, `fo_term_sem`). -/
def FOTerm.eval {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D) :
    FOTerm S → D
  | .var x => ρ x
  | .func f ts => M.evalFunc f (fun i => (ts i).eval M ρ)

@[simp]
lemma FOTerm.eval_var {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D) (x : ℕ) :
    (FOTerm.var x).eval M ρ = ρ x := by rfl

@[simp]
lemma FOTerm.eval_func {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    (f : S.Funcs) (ts : Fin (S.arFuncs f) → FOTerm S) :
    (FOTerm.func f ts).eval M ρ = M.evalFunc f (fun i => (ts i).eval M ρ) := by rfl

/-- Tarski satisfaction `M ⊨[ρ] φ` (Definition 2.10, `fol_sem`). -/
def FOForm.Sat {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) :
    (ℕ → D) → FOForm S → Prop
  | _, .bot => False
  | ρ, .atom P ts => (fun i => (ts i).eval M ρ) ∈ M.evalPred P
  | ρ, .bin op φ ψ => op.eval (φ.Sat M ρ) (ψ.Sat M ρ)
  | ρ, .quant q φ => q.eval (fun a => φ.Sat M (deBruijnExt a ρ))

@[simp] lemma FOForm.sat_bot {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D) :
    (FOForm.bot (S := S)).Sat M ρ ↔ False := by rfl

@[simp] lemma FOForm.sat_atom {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    (P : S.Preds) (ts : Fin (S.arPreds P) → FOTerm S) :
    (FOForm.atom P ts).Sat M ρ ↔ (fun i => (ts i).eval M ρ) ∈ M.evalPred P := by rfl

@[simp] lemma FOForm.sat_imp {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    (φ ψ : FOForm S) : (FOForm.imp φ ψ).Sat M ρ ↔ (φ.Sat M ρ → ψ.Sat M ρ) := by rfl

@[simp] lemma FOForm.sat_conj {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    (φ ψ : FOForm S) : (FOForm.conj φ ψ).Sat M ρ ↔ (φ.Sat M ρ ∧ ψ.Sat M ρ) := by rfl

@[simp] lemma FOForm.sat_disj {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    (φ ψ : FOForm S) : (FOForm.disj φ ψ).Sat M ρ ↔ (φ.Sat M ρ ∨ ψ.Sat M ρ) := by rfl

@[simp] lemma FOForm.sat_neg {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    (φ : FOForm S) : (FOForm.neg φ).Sat M ρ ↔ ¬ φ.Sat M ρ := by rfl

@[simp] lemma FOForm.sat_top {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D) :
    (FOForm.top (S := S)).Sat M ρ ↔ True := by exact ⟨fun _ => trivial, fun _ h => h⟩

@[simp] lemma FOForm.sat_iff {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    (φ ψ : FOForm S) : (FOForm.iff φ ψ).Sat M ρ ↔ (φ.Sat M ρ ↔ ψ.Sat M ρ) := by
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

@[simp] lemma FOForm.sat_all {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    (φ : FOForm S) : (FOForm.all φ).Sat M ρ ↔ ∀ a : D, φ.Sat M (deBruijnExt a ρ) := by rfl

@[simp] lemma FOForm.sat_ex {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    (φ : FOForm S) : (FOForm.ex φ).Sat M ρ ↔ ∃ a : D, φ.Sat M (deBruijnExt a ρ) := by rfl

lemma FOForm.sat_bigConj {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    (l : List (FOForm S)) : (FOForm.bigConj l).Sat M ρ ↔ ∀ φ ∈ l, φ.Sat M ρ := by
  induction l with
  | nil => simp [bigConj]
  | cons φ l ih =>
    simp only [bigConj, sat_conj, ih, List.mem_cons]
    exact ⟨fun ⟨h1, h2⟩ ψ h => by rcases h with rfl | h' <;> [exact h1; exact h2 ψ h'],
           fun h => ⟨h φ (Or.inl rfl), fun ψ h' => h ψ (Or.inr h')⟩⟩

lemma FOForm.sat_bigDisj {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    (l : List (FOForm S)) : (FOForm.bigDisj l).Sat M ρ ↔ ∃ φ ∈ l, φ.Sat M ρ := by
  induction l with
  | nil => simp [bigDisj]
  | cons φ l ih =>
    simp only [bigDisj, sat_disj, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨ψ, hmem, hsat⟩)
      · exact ⟨φ, Or.inl rfl, h⟩
      · exact ⟨ψ, Or.inr hmem, hsat⟩
    · rintro ⟨ψ, rfl | hmem, hsat⟩
      · exact Or.inl hsat
      · exact Or.inr ⟨ψ, hmem, hsat⟩

lemma FOForm.sat_iterAll {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) :
    ∀ (k : ℕ) (ρ : ℕ → D) (φ : FOForm S),
      (FOForm.iterAll k φ).Sat M ρ ↔ ∀ v : Fin k → D, φ.Sat M (prependVec v ρ)
  | 0, ρ, φ => by
    simp only [iterAll, prependVec]
    exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | k + 1, ρ, φ => by
    simp only [iterAll, sat_all, sat_iterAll]
    constructor
    · intro h v
      have h' := h (v (Fin.last k)) (Fin.init v)
      rwa [← prependVec_snoc, Fin.snoc_init_self] at h'
    · intro h a w
      rw [← prependVec_snoc]
      exact h (Fin.snoc (α := fun _ => D) w a)

lemma FOForm.sat_iterEx {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) :
    ∀ (k : ℕ) (ρ : ℕ → D) (φ : FOForm S),
      (FOForm.iterEx k φ).Sat M ρ ↔ ∃ v : Fin k → D, φ.Sat M (prependVec v ρ)
  | 0, ρ, φ => by
    simp only [iterEx, prependVec]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | k + 1, ρ, φ => by
    simp only [iterEx, sat_ex, sat_iterEx]
    constructor
    · rintro ⟨a, w, h⟩
      exact ⟨Fin.snoc (α := fun _ => D) w a, by rwa [prependVec_snoc]⟩
    · rintro ⟨v, h⟩
      refine ⟨v (Fin.last k), Fin.init v, ?_⟩
      rwa [← prependVec_snoc, Fin.snoc_init_self]

/-- Evaluation of a substituted term. -/
lemma FOTerm.eval_subst {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    (σ : ℕ → FOTerm S) (t : FOTerm S) :
    (t.subst σ).eval M ρ = t.eval M (fun x => (σ x).eval M ρ) := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [subst_func, eval_func]
    congr 1
    funext i
    exact ih i

/-- Term evaluation depends only on variables occurring in the term. -/
lemma FOTerm.eval_eq_of_eq_on_vars {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    {ρ₁ ρ₂ : ℕ → D} {t : FOTerm S} (h : ∀ x ∈ t.vars, ρ₁ x = ρ₂ x) :
    t.eval M ρ₁ = t.eval M ρ₂ := by
  induction t with
  | var x => exact h x (by simp)
  | func f ts ih =>
    simp only [eval_func]
    congr 1
    funext i
    exact ih i (fun x hx => h x (mem_vars_func_iff.mpr ⟨i, hx⟩))

/-- Formula satisfaction depends only on free variables occurring in the formula. -/
lemma FOForm.sat_iff_of_eq_on_freeVars {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) :
    ∀ {φ : FOForm S} {ρ₁ ρ₂ : ℕ → D}, (∀ x ∈ φ.freeVars, ρ₁ x = ρ₂ x) →
      (φ.Sat M ρ₁ ↔ φ.Sat M ρ₂)
  | .bot, _, _, _ => Iff.rfl
  | .atom P ts, ρ₁, ρ₂, h => by
    simp only [sat_atom]
    have hts : (fun i => (ts i).eval M ρ₁) = (fun i => (ts i).eval M ρ₂) := by
      funext i
      exact FOTerm.eval_eq_of_eq_on_vars M (fun x hx => h x (mem_freeVars_atom_iff.mpr ⟨i, hx⟩))
    rw [hts]
  | .bin op φ ψ, ρ₁, ρ₂, h => by
    have hφ := sat_iff_of_eq_on_freeVars M (φ := φ)
      (fun x hx => h x (by simp [freeVars, hx]))
    have hψ := sat_iff_of_eq_on_freeVars M (φ := ψ)
      (fun x hx => h x (by simp [freeVars, hx]))
    cases op <;> simp [Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, ρ₁, ρ₂, h => by
    have hstep : ∀ a : D, φ.Sat M (deBruijnExt a ρ₁) ↔ φ.Sat M (deBruijnExt a ρ₂) := fun a =>
      sat_iff_of_eq_on_freeVars M fun x hx => by
        cases x with
        | zero => rfl
        | succ n => exact h n (mem_freeVars_quant_iff.mpr hx)
    cases q <;> simp [Sat, Quant.eval, hstep]

/-- Evaluation of a substituted formula. -/
lemma FOForm.sat_subst {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) :
    ∀ (φ : FOForm S) (ρ : ℕ → D) (σ : ℕ → FOTerm S),
      (φ.subst σ).Sat M ρ ↔ φ.Sat M (fun x => (σ x).eval M ρ)
  | .bot, _, _ => Iff.rfl
  | .atom P ts, ρ, σ => by
    simp only [subst, sat_atom]
    have : (fun i => ((ts i).subst σ).eval M ρ) =
        (fun i => (ts i).eval M (fun x => (σ x).eval M ρ)) := by
      funext i
      exact FOTerm.eval_subst M ρ σ (ts i)
    rw [this]
  | .bin op φ ψ, ρ, σ => by
    have hφ := sat_subst M φ ρ σ
    have hψ := sat_subst M ψ ρ σ
    cases op <;> simp [subst, Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, ρ, σ => by
    have hstep : ∀ a : D,
        (φ.subst (deBruijnLift σ)).Sat M (deBruijnExt a ρ) ↔
        φ.Sat M (deBruijnExt a (fun x => (σ x).eval M ρ)) := fun a => by
      rw [sat_subst M φ (deBruijnExt a ρ) (deBruijnLift σ)]
      apply sat_iff_of_eq_on_freeVars M
      intro x _
      cases x with
      | zero => rfl
      | succ n =>
        simp only [deBruijnLift_succ, deBruijnExt_succ, FOTerm.eval_subst]
        rfl
    cases q <;> simp [subst, Sat, Quant.eval, hstep]

/-- Satisfaction depends only on the interpretations of symbols occurring in `t`. -/
lemma FOTerm.eval_eq_of_eq_on_funcs {S : FOSig.{u, v}} {D : Type w}
    {M₁ M₂ : FOModel S D} (ρ : ℕ → D) {t : FOTerm S}
    (hf : ∀ f ∈ t.funcs, M₁.evalFunc f = M₂.evalFunc f) :
    t.eval M₁ ρ = t.eval M₂ ρ := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [eval_func]
    rw [hf f (mem_funcs_func_iff.mpr (Or.inl rfl))]
    congr 1
    funext i
    exact ih i (fun g hg => hf g (mem_funcs_func_iff.mpr (Or.inr ⟨i, hg⟩)))

/-- Formula satisfaction depends only on symbols occurring in `φ`. -/
lemma FOForm.sat_iff_of_eq_on_syms {S : FOSig.{u, v}} {D : Type w}
    {M₁ M₂ : FOModel S D} :
    ∀ {φ : FOForm S} (ρ : ℕ → D),
      (∀ f ∈ φ.funcs, M₁.evalFunc f = M₂.evalFunc f) →
      (∀ P ∈ φ.preds, ∀ v, v ∈ M₁.evalPred P ↔ v ∈ M₂.evalPred P) →
      (φ.Sat M₁ ρ ↔ φ.Sat M₂ ρ)
  | .bot, _, _, _ => Iff.rfl
  | .atom P ts, ρ, hf, hp => by
    simp only [sat_atom]
    have hts : (fun i => (ts i).eval M₁ ρ) = (fun i => (ts i).eval M₂ ρ) := by
      funext i
      exact FOTerm.eval_eq_of_eq_on_funcs ρ fun g hg =>
        hf g (mem_funcs_atom_iff.mpr ⟨i, hg⟩)
    rw [hts]
    exact hp P (by simp) _
  | .bin op φ ψ, ρ, hf, hp => by
    have hφ := sat_iff_of_eq_on_syms (φ := φ) ρ
      (fun f h => hf f (by simp [h])) (fun P h => hp P (by simp [h]))
    have hψ := sat_iff_of_eq_on_syms (φ := ψ) ρ
      (fun f h => hf f (by simp [h])) (fun P h => hp P (by simp [h]))
    cases op <;> simp [Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, ρ, hf, hp => by
    have hstep : ∀ a : D, φ.Sat M₁ (deBruijnExt a ρ) ↔ φ.Sat M₂ (deBruijnExt a ρ) := fun a =>
      sat_iff_of_eq_on_syms (φ := φ) (deBruijnExt a ρ) hf hp
    cases q <;> simp [Sat, Quant.eval, hstep]

/-! ### Fact 2.11: Decidability of Satisfaction in Finite Decidable Models -/

/-- Fact 2.11 (`fol_sem_dec`): Satisfaction `M ⊨[ρ] φ` is constructively decidable for any finite
decidable `S`-model `(D, M, ρ)`. -/
def FOForm.decidableSat {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (hfin : ListFinite D) (hdec : FOModelDecidable M) :
    ∀ (φ : FOForm S) (ρ : ℕ → D), Decidable (φ.Sat M ρ)
  | .bot, _ => isFalse id
  | .atom P ts, ρ => hdec P (fun i => (ts i).eval M ρ)
  | .bin .imp φ ψ, ρ =>
    let _ := decidableSat M hfin hdec φ ρ
    let _ := decidableSat M hfin hdec ψ ρ
    inferInstanceAs (Decidable (φ.Sat M ρ → ψ.Sat M ρ))
  | .bin .conj φ ψ, ρ =>
    let _ := decidableSat M hfin hdec φ ρ
    let _ := decidableSat M hfin hdec ψ ρ
    inferInstanceAs (Decidable (φ.Sat M ρ ∧ ψ.Sat M ρ))
  | .bin .disj φ ψ, ρ =>
    let _ := decidableSat M hfin hdec φ ρ
    let _ := decidableSat M hfin hdec ψ ρ
    inferInstanceAs (Decidable (φ.Sat M ρ ∨ ψ.Sat M ρ))
  | .quant .all φ, ρ =>
    hfin.decidableForall (fun a => decidableSat M hfin hdec φ (deBruijnExt a ρ))
  | .quant .ex φ, ρ =>
    hfin.decidableExists (fun a => decidableSat M hfin hdec φ (deBruijnExt a ρ))

/-! ### Satisfiability Predicates (Definition 2.12, Section 4.2, Section 5.1, Section 7) -/

/-- General satisfiability `SAT(S) φ` over domains in universe `w` (Definition 2.12). -/
def SAT (S : FOSig.{u, v}) (φ : FOForm S) : Prop :=
  ∃ (D : Type w) (M : FOModel S D) (ρ : ℕ → D), φ.Sat M ρ

/-- Finite satisfiability `FSAT` over domains in universe `w` with finite domain and decidable
model (Definition 2.12). -/
def FSATAt (S : FOSig.{u, v}) (φ : FOForm S) : Prop :=
  ∃ (D : Type w) (M : FOModel S D) (_ : ListFinite D) (_ : FOModelDecidable M) (ρ : ℕ → D),
    φ.Sat M ρ

/-- Finite satisfiability `FSAT(S) φ` (Definition 2.12, `fo_form_fin_dec_SAT`):
there exists a finite domain `D`, a decidable `S`-model `M`, and an assignment `ρ` satisfying `φ`.
(Shown universe-independent via Theorem 4.6.) -/
abbrev FSAT (S : FOSig.{u, v}) (φ : FOForm S) : Prop :=
  FSATAt.{u, v, 0} S φ

/-- Finite satisfiability on a discrete domain `FSAT'(S) φ` (Section 4.2,
`fo_form_fin_discr_dec_SAT`). -/
def FSAT' (S : FOSig.{u, v}) (φ : FOForm S) : Prop :=
  ∃ (D : Type) (_ : DecidableEq D) (M : FOModel S D) (_ : ListFinite D)
    (_ : FOModelDecidable M) (ρ : ℕ → D), φ.Sat M ρ

/-- Finite satisfiability with interpreted equality `FSATEQ(S; ≡) φ` (Definition 2.12,
`fo_form_fin_dec_eq_SAT`). -/
def FSATEQ (S : FOSig.{u, v}) (eqSym : S.Preds) (heq : S.arPreds eqSym = 2)
    (φ : FOForm S) : Prop :=
  ∃ (D : Type) (M : FOModel S D) (_ : ListFinite D) (_ : FOModelDecidable M) (ρ : ℕ → D),
    (∀ x y : D, vec2 heq x y ∈ M.evalPred eqSym ↔ x = y) ∧ φ.Sat M ρ

/-- Finite satisfiability over a fixed domain `D` (Section 5.1, `FSAT_in`). -/
def FSATIn (S : FOSig.{u, v}) (D : Type w) (φ : FOForm S) : Prop :=
  ∃ (M : FOModel S D) (_ : FOModelDecidable M) (ρ : ℕ → D), φ.Sat M ρ

/-- Finite discrete satisfiability restricted to closed formulas `FSAT'_c(S)` (Section 7). -/
def FSAT'c (S : FOSig.{u, v}) (φ : { ψ : FOForm S // ψ.IsClosed }) : Prop :=
  FSAT' S φ.1

/-- Canonical binary signature `(∅; {P^2})` used in Sections 4.4, 4.5, 6, and 7. -/
def binarySig : FOSig.{0, 0} where
  Funcs := Empty
  Preds := Unit
  arFuncs := Empty.elim
  arPreds := fun _ => 2

/-- Singleton `n`-ary relational signature `(∅; {P^n})`. -/
def relSig (n : ℕ) : FOSig.{0, 0} where
  Funcs := Empty
  Preds := Unit
  arFuncs := Empty.elim
  arPreds := fun _ => n

/-- Signature `({f^n}; {Q^1})` with one `n`-ary function and one unary relation. -/
def funRelSig (n : ℕ) : FOSig.{0, 0} where
  Funcs := Unit
  Preds := Unit
  arFuncs := fun _ => n
  arPreds := fun _ => 1

end Papers.arxiv_2104_14445
