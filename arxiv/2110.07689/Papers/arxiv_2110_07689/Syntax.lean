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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Max

/-!
# Syntax, Variable Binding, and Sentences of First-Order Modal $\xi$-Calculus ($\mathrm{FOMC}$)

This module formalizes the syntax, free and bound variable discipline, and closed sentence
conditions of First-Order Modal $\xi$-Calculus ($\mathrm{FOMC}$) from Section 2
of Xinyu Wang, *First-Order Modal $\xi$-Calculus: On the Aspects of Application and Bisimulation*
(`arXiv:2110.07689v4`):

- **Formulas (`Formula`)**: inductive BNF syntax over propositional letters `P`, constant symbols
  `C`, model variables (`ℕ`), and formula variables (`ℕ`), together with derived connectives
  (`bot`, `or`, `imp`, `dia`, `ex`, `conjList`, `disjList`, `boxPow`, `diaPow`, `forallList`,
  `existsList`).
- **Free and bound variables**: standard first-order binding of model variables by $\forall x.$
  (`freeModelVars`, `boundModelVars`), and the vertical-guard binding rule for formula variables
  (`freeFormulaVars`, `boundFormulaVars`) where an occurrence of $X$ is bound iff it lies within a
  nearest query pair $\text{?`}\cdots\text{?}$ that is itself enclosed by some $\xi X.$.
- **Sentences (`IsSentence`) and evaluability (`IsEvaluable`)**: closedness of the top-level
  formula, closedness of every $\xi X.\psi$ subformula in both model and formula variables, and
  absence of free model variables in the body of every vertical query $\text{?`}\psi\text{?}x$ or
  $\text{?`}\psi\text{?}c$, together with a decidable checker `checkSentence` proved equivalent to
  `IsSentence`.
- **Constant renaming and language expansion (`mapConst`, `IsRestrictedConst`,
  `eraseExpandedConsts`)**: syntactic machinery for expanding constant symbols by fresh model
  constants outside $\xi$-binders and vertical queries.

## Main declarations

- `Papers.arxiv_2110_07689.Formula`: well-formed $\mathrm{FOMC}$-formulas.
- `Papers.arxiv_2110_07689.Formula.freeModelVars`, `Formula.boundModelVars`,
  `Formula.freeFormulaVars`, `Formula.boundFormulaVars`: free and bound variable sets.
- `Papers.arxiv_2110_07689.Formula.IsSubformula`, `Formula.IsEvaluable`, `Formula.IsSentence`,
  `Formula.checkSentence`: subformula relation, evaluability, and $\mathrm{FOMC}$-sentences.
- `Papers.arxiv_2110_07689.Formula.IsRestrictedConst`, `Formula.IsExpandedSentence`,
  `Formula.eraseExpandedConsts`: expanded-language syntax for Hennessy–Milner completeness.

## Source correspondence

- `main.tex`: `Formula`, `Formula.bot`,
  `Formula.or`, `Formula.imp`, `Formula.dia`, `Formula.ex`.
- `main.tex`: `Formula.freeModelVars`,
  `Formula.boundModelVars`, `Formula.freeFormulaVarsAux`, `Formula.freeFormulaVars`,
  `Formula.boundFormulaVarsAux`, `Formula.boundFormulaVars`.
- `main.tex`:
  `Formula.example_bound_modelVar_bound`, `Formula.example_bound_modelVar_free`,
  `Formula.example_bound_formulaVar_bound`, `Formula.example_bound_formulaVar_free`.
- `main.tex`: `Formula.IsSubformula`,
  `Formula.IsSentence`, `Formula.checkSentence`, `Formula.checkSentence_eq_true_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_07689

universe u v w

/-- Well-formed formulas in the language $\mathrm{FOMC}$ over propositional letters `P` and
constant symbols `C`, with `ℕ`-indexed model variables $x$ and formula variables $X$. -/
inductive Formula (P : Type u) (C : Type v) : Type (max u v) where
  /-- Formula variable $X$. -/
  | fvar (X : ℕ) : Formula P C
  /-- Verum $\top$. -/
  | top : Formula P C
  /-- Propositional letter $p \in \mathbf{P}$. -/
  | prop (p : P) : Formula P C
  /-- Vertical query $\text{?`}\varphi\text{?}x$ at a model variable $x$. -/
  | queryVar (φ : Formula P C) (x : ℕ) : Formula P C
  /-- Vertical query $\text{?`}\varphi\text{?}c$ at a constant symbol $c \in \mathbf{C}$. -/
  | queryConst (φ : Formula P C) (c : C) : Formula P C
  /-- Negation $\neg \varphi$. -/
  | neg (φ : Formula P C) : Formula P C
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : Formula P C) : Formula P C
  /-- Modal necessity $\Box \varphi$. -/
  | box (φ : Formula P C) : Formula P C
  /-- Universal model quantification $\forall x.\varphi$. -/
  | all (x : ℕ) (φ : Formula P C) : Formula P C
  /-- Vertical fixed-point / recursion binder $\xi X.\varphi$. -/
  | xi (X : ℕ) (φ : Formula P C) : Formula P C
  deriving DecidableEq

namespace Formula

variable {P : Type u} {C : Type v} {C' : Type w}

/-- Default formula $\top$. -/
instance instInhabited : Inhabited (Formula P C) := ⟨.top⟩

/-- Nontriviality of $\mathrm{FOMC}$-formulas ($\top \ne \neg \top$). -/
instance instNontrivial : Nontrivial (Formula P C) :=
  ⟨⟨.top, .neg .top, by rintro ⟨⟩⟩⟩

/-- Falsum $\bot := \neg \top$. -/
def bot : Formula P C := .neg .top

/-- Definitional expansion of `Formula.bot`. -/
lemma bot_def : (bot : Formula P C) = .neg .top := rfl

/-- Disjunction $\varphi \lor \psi := \neg(\neg \varphi \land \neg \psi)$. -/
def or (φ ψ : Formula P C) : Formula P C := .neg (.and (.neg φ) (.neg ψ))

/-- Definitional expansion of `Formula.or`. -/
lemma or_def (φ ψ : Formula P C) : φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := rfl

/-- Implication $\varphi \to \psi := \neg(\varphi \land \neg \psi)$. -/
def imp (φ ψ : Formula P C) : Formula P C := .neg (.and φ (.neg ψ))

/-- Definitional expansion of `Formula.imp`. -/
lemma imp_def (φ ψ : Formula P C) : φ.imp ψ = .neg (.and φ (.neg ψ)) := rfl

/-- Modal possibility $\Diamond \varphi := \neg \Box \neg \varphi$. -/
def dia (φ : Formula P C) : Formula P C := .neg (.box (.neg φ))

/-- Definitional expansion of `Formula.dia`. -/
lemma dia_def (φ : Formula P C) : φ.dia = .neg (.box (.neg φ)) := rfl

/-- Existential model quantification $\exists x.\varphi := \neg \forall x.\neg \varphi$. -/
def ex (x : ℕ) (φ : Formula P C) : Formula P C := .neg (.all x (.neg φ))

/-- Definitional expansion of `Formula.ex`. -/
lemma ex_def (x : ℕ) (φ : Formula P C) : ex x φ = .neg (.all x (.neg φ)) := rfl

/-- Finite conjunction $\bigwedge_{\varphi \in l} \varphi$ of a list of formulas, defaulting to
$\top$ on `[]`. -/
def conjList : List (Formula P C) → Formula P C
  | [] => .top
  | φ :: l => .and φ (conjList l)

/-- Definitional expansion of `Formula.conjList`. -/
lemma conjList_def (l : List (Formula P C)) :
    conjList l = match l with | [] => .top | φ :: tl => .and φ (conjList tl) := by
  cases l <;> rfl

/-- Empty conjunction equals $\top$. -/
@[simp, grind =]
theorem conjList_nil : conjList ([] : List (Formula P C)) = .top := rfl

/-- Cons step for `Formula.conjList`. -/
@[simp, grind =]
theorem conjList_cons (φ : Formula P C) (l : List (Formula P C)) :
    conjList (φ :: l) = .and φ (conjList l) := rfl

/-- Finite disjunction $\bigvee_{\varphi \in l} \varphi$ of a list of formulas, defaulting to
$\bot$ on `[]`. -/
def disjList : List (Formula P C) → Formula P C
  | [] => bot
  | φ :: l => or φ (disjList l)

/-- Definitional expansion of `Formula.disjList`. -/
lemma disjList_def (l : List (Formula P C)) :
    disjList l = match l with | [] => bot | φ :: tl => or φ (disjList tl) := by
  cases l <;> rfl

/-- Empty disjunction equals $\bot$. -/
@[simp, grind =]
theorem disjList_nil : disjList ([] : List (Formula P C)) = bot := rfl

/-- Cons step for `Formula.disjList`. -/
@[simp, grind =]
theorem disjList_cons (φ : Formula P C) (l : List (Formula P C)) :
    disjList (φ :: l) = or φ (disjList l) := rfl

/-- Iterated modal necessity $\Box^n \varphi$. -/
def boxPow : ℕ → Formula P C → Formula P C
  | 0, φ => φ
  | n + 1, φ => .box (boxPow n φ)

/-- Base case $\Box^0 \varphi = \varphi$. -/
@[simp, grind =]
theorem boxPow_zero (φ : Formula P C) : boxPow 0 φ = φ := rfl

/-- Step case $\Box^{n+1} \varphi = \Box \Box^n \varphi$. -/
@[simp, grind =]
theorem boxPow_succ (n : ℕ) (φ : Formula P C) : boxPow (n + 1) φ = .box (boxPow n φ) := rfl

/-- Iterated modal possibility $\Diamond^n \varphi$. -/
def diaPow : ℕ → Formula P C → Formula P C
  | 0, φ => φ
  | n + 1, φ => dia (diaPow n φ)

/-- Base case $\Diamond^0 \varphi = \varphi$. -/
@[simp, grind =]
theorem diaPow_zero (φ : Formula P C) : diaPow 0 φ = φ := rfl

/-- Step case $\Diamond^{n+1} \varphi = \Diamond \Diamond^n \varphi$. -/
@[simp, grind =]
theorem diaPow_succ (n : ℕ) (φ : Formula P C) : diaPow (n + 1) φ = dia (diaPow n φ) := rfl

/-- Iterated universal quantification $\forall x_1 \dots x_k.\varphi$ over a list of model
variables. -/
def forallList : List ℕ → Formula P C → Formula P C
  | [], φ => φ
  | x :: xs, φ => .all x (forallList xs φ)

/-- Base case `forallList [] φ = φ`. -/
@[simp, grind =]
theorem forallList_nil (φ : Formula P C) : forallList [] φ = φ := rfl

/-- Cons step for `Formula.forallList`. -/
@[simp, grind =]
theorem forallList_cons (x : ℕ) (xs : List ℕ) (φ : Formula P C) :
    forallList (x :: xs) φ = .all x (forallList xs φ) := rfl

/-- Iterated existential quantification $\exists x_1 \dots x_k.\varphi$ over a list of model
variables. -/
def existsList : List ℕ → Formula P C → Formula P C
  | [], φ => φ
  | x :: xs, φ => ex x (existsList xs φ)

/-- Base case `existsList [] φ = φ`. -/
@[simp, grind =]
theorem existsList_nil (φ : Formula P C) : existsList [] φ = φ := rfl

/-- Cons step for `Formula.existsList`. -/
@[simp, grind =]
theorem existsList_cons (x : ℕ) (xs : List ℕ) (φ : Formula P C) :
    existsList (x :: xs) φ = ex x (existsList xs φ) := rfl

/-- Syntactic AST size of an $\mathrm{FOMC}$-formula, strictly positive on every constructor. -/
@[simp, grind =]
def size : Formula P C → ℕ
  | .fvar _ => 1
  | .top => 1
  | .prop _ => 1
  | .queryVar φ _ => φ.size + 1
  | .queryConst φ _ => φ.size + 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .box φ => φ.size + 1
  | .all _ φ => φ.size + 1
  | .xi _ φ => φ.size + 1

/-- Every formula has strictly positive syntactic size. -/
theorem size_pos (φ : Formula P C) : 0 < φ.size := by
  cases φ <;> simp

/-- Number of formula-variable occurrences in `φ` that do not lie inside any vertical query
$\text{?`}\cdots\text{?}$ pair. -/
@[simp, grind =]
def unguardedFVarCount : Formula P C → ℕ
  | .fvar _ => 1
  | .top => 0
  | .prop _ => 0
  | .queryVar _ _ => 0
  | .queryConst _ _ => 0
  | .neg φ => φ.unguardedFVarCount
  | .and φ ψ => φ.unguardedFVarCount + ψ.unguardedFVarCount
  | .box φ => φ.unguardedFVarCount
  | .all _ φ => φ.unguardedFVarCount
  | .xi _ φ => φ.unguardedFVarCount

/-- Finite set of all model variables occurring anywhere (free or bound) in `φ`. -/
@[simp, grind =]
def allModelVars : Formula P C → Finset ℕ
  | .fvar _ => ∅
  | .top => ∅
  | .prop _ => ∅
  | .queryVar φ x => insert x φ.allModelVars
  | .queryConst φ _ => φ.allModelVars
  | .neg φ => φ.allModelVars
  | .and φ ψ => φ.allModelVars ∪ ψ.allModelVars
  | .box φ => φ.allModelVars
  | .all x φ => insert x φ.allModelVars
  | .xi _ φ => φ.allModelVars

/-- Strict upper bound `φ.allModelVars.sup id + 1` on all model variables occurring in `φ`. -/
def freshModelVarBound (φ : Formula P C) : ℕ := φ.allModelVars.sup id + 1

/-- Definitional expansion of `Formula.freshModelVarBound`. -/
lemma freshModelVarBound_def (φ : Formula P C) :
    φ.freshModelVarBound = φ.allModelVars.sup id + 1 := rfl

/-- Every model variable occurring in `φ` is strictly below `φ.freshModelVarBound`. -/
theorem lt_freshModelVarBound {φ : Formula P C} {x : ℕ} (hx : x ∈ φ.allModelVars) :
    x < φ.freshModelVarBound := by
  have hle : x ≤ φ.allModelVars.sup id := Finset.le_sup (f := id) hx
  rw [freshModelVarBound_def]
  omega

/-- Free model variables of `φ`: occurrences of $x$ in $\text{?`}\psi\text{?}x$ not within any
enclosing $\forall x.$ binder. -/
@[simp, grind =]
def freeModelVars : Formula P C → Finset ℕ
  | .fvar _ => ∅
  | .top => ∅
  | .prop _ => ∅
  | .queryVar φ x => insert x φ.freeModelVars
  | .queryConst φ _ => φ.freeModelVars
  | .neg φ => φ.freeModelVars
  | .and φ ψ => φ.freeModelVars ∪ ψ.freeModelVars
  | .box φ => φ.freeModelVars
  | .all x φ => φ.freeModelVars.erase x
  | .xi _ φ => φ.freeModelVars

/-- Every free model variable of `φ` is in `φ.allModelVars`. -/
theorem freeModelVars_subset_allModelVars (φ : Formula P C) :
    φ.freeModelVars ⊆ φ.allModelVars := by
  induction φ with
  | fvar _ | top | prop _ => simp
  | queryVar φ x ih => exact Finset.insert_subset_insert x ih
  | queryConst φ _ ih | neg φ ih | box φ ih | xi _ φ ih => exact ih
  | and φ ψ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | all x φ ih =>
    intro y hy
    exact Finset.mem_insert_of_mem (ih (Finset.mem_of_mem_erase hy))

/-- Bound model variables of `φ`: model variables $x$ bound by some $\forall x.$ in `φ`. -/
@[simp, grind =]
def boundModelVars : Formula P C → Finset ℕ
  | .fvar _ => ∅
  | .top => ∅
  | .prop _ => ∅
  | .queryVar φ _ => φ.boundModelVars
  | .queryConst φ _ => φ.boundModelVars
  | .neg φ => φ.boundModelVars
  | .and φ ψ => φ.boundModelVars ∪ ψ.boundModelVars
  | .box φ => φ.boundModelVars
  | .all x φ =>
      if x ∈ φ.freeModelVars then insert x φ.boundModelVars else φ.boundModelVars
  | .xi _ φ => φ.boundModelVars

/-- Auxiliary computation of free formula variables under enclosing $\xi$-binders `enclosingXi`
and nearest-query $\xi$-binders `queryXi`. -/
@[simp, grind =]
def freeFormulaVarsAux (enclosingXi queryXi : Finset ℕ) : Formula P C → Finset ℕ
  | .fvar X => if X ∈ queryXi then ∅ else {X}
  | .top => ∅
  | .prop _ => ∅
  | .queryVar φ _ => freeFormulaVarsAux enclosingXi enclosingXi φ
  | .queryConst φ _ => freeFormulaVarsAux enclosingXi enclosingXi φ
  | .neg φ => freeFormulaVarsAux enclosingXi queryXi φ
  | .and φ ψ => freeFormulaVarsAux enclosingXi queryXi φ ∪ freeFormulaVarsAux enclosingXi queryXi ψ
  | .box φ => freeFormulaVarsAux enclosingXi queryXi φ
  | .all _ φ => freeFormulaVarsAux enclosingXi queryXi φ
  | .xi X φ => freeFormulaVarsAux (insert X enclosingXi) queryXi φ

/-- Free formula variables of `φ`: occurrences of $X$ that are not within a query pair
$\text{?`}\cdots\text{?}$ enclosed by some $\xi X.$. -/
def freeFormulaVars (φ : Formula P C) : Finset ℕ := freeFormulaVarsAux ∅ ∅ φ

/-- Definitional expansion of `Formula.freeFormulaVars`. -/
lemma freeFormulaVars_def (φ : Formula P C) :
    φ.freeFormulaVars = freeFormulaVarsAux ∅ ∅ φ := rfl

@[simp]
theorem freeFormulaVars_fvar (X : ℕ) :
    (fvar X : Formula P C).freeFormulaVars = {X} := by
  simp [freeFormulaVars_def]

@[simp]
theorem freeFormulaVars_top :
    (top : Formula P C).freeFormulaVars = ∅ := rfl

@[simp]
theorem freeFormulaVars_prop (p : P) :
    (prop p : Formula P C).freeFormulaVars = ∅ := rfl

/-- Auxiliary computation of bound formula variables under enclosing $\xi$-binders `enclosingXi`
and nearest-query $\xi$-binders `queryXi`. -/
@[simp, grind =]
def boundFormulaVarsAux (enclosingXi queryXi : Finset ℕ) : Formula P C → Finset ℕ
  | .fvar X => if X ∈ queryXi then {X} else ∅
  | .top => ∅
  | .prop _ => ∅
  | .queryVar φ _ => boundFormulaVarsAux enclosingXi enclosingXi φ
  | .queryConst φ _ => boundFormulaVarsAux enclosingXi enclosingXi φ
  | .neg φ => boundFormulaVarsAux enclosingXi queryXi φ
  | .and φ ψ =>
      boundFormulaVarsAux enclosingXi queryXi φ ∪ boundFormulaVarsAux enclosingXi queryXi ψ
  | .box φ => boundFormulaVarsAux enclosingXi queryXi φ
  | .all _ φ => boundFormulaVarsAux enclosingXi queryXi φ
  | .xi X φ => boundFormulaVarsAux (insert X enclosingXi) queryXi φ

/-- Bound formula variables of `φ`: occurrences of $X$ lying within a nearest query pair
$\text{?`}\cdots\text{?}$ that is enclosed by some $\xi X.$. -/
def boundFormulaVars (φ : Formula P C) : Finset ℕ := boundFormulaVarsAux ∅ ∅ φ

/-- Definitional expansion of `Formula.boundFormulaVars`. -/
lemma boundFormulaVars_def (φ : Formula P C) :
    φ.boundFormulaVars = boundFormulaVarsAux ∅ ∅ φ := rfl

/-- Predicate expressing that model variable `x` occurs free in `φ`. -/
def HasFreeModelVar (x : ℕ) (φ : Formula P C) : Prop := x ∈ φ.freeModelVars

/-- Predicate expressing that model variable `x` occurs bound in `φ`. -/
def HasBoundModelVar (x : ℕ) (φ : Formula P C) : Prop := x ∈ φ.boundModelVars

/-- Predicate expressing that formula variable `X` occurs free in `φ`. -/
def HasFreeFormulaVar (X : ℕ) (φ : Formula P C) : Prop := X ∈ φ.freeFormulaVars

/-- Predicate expressing that formula variable `X` occurs bound in `φ`. -/
def HasBoundFormulaVar (X : ℕ) (φ : Formula P C) : Prop := X ∈ φ.boundFormulaVars

/-- In $\forall x.\text{?`}p\text{?}x$, the model variable $x$ is bound and not free. -/
theorem example_bound_modelVar_bound (C : Type v) (x : ℕ) (p : P) :
    HasBoundModelVar x (all x (queryVar (.prop p : Formula P C) x)) ∧
      ¬ HasFreeModelVar x (all x (queryVar (.prop p : Formula P C) x)) := by
  simp [HasBoundModelVar, HasFreeModelVar]

/-- In $\text{?`}p\text{?}x$, the model variable $x$ is free and not bound. -/
theorem example_bound_modelVar_free (C : Type v) (x : ℕ) (p : P) :
    HasFreeModelVar x (queryVar (.prop p : Formula P C) x) ∧
      ¬ HasBoundModelVar x (queryVar (.prop p : Formula P C) x) := by
  simp [HasFreeModelVar, HasBoundModelVar]

/-- In $\xi X.\text{?`}X\text{?}c$, the formula variable $X$ is bound and not free because it lies
within a query pair enclosed by $\xi X.$. -/
theorem example_bound_formulaVar_bound (P : Type u) (X : ℕ) (c : C) :
    HasBoundFormulaVar X (xi X (queryConst (.fvar X : Formula P C) c)) ∧
      ¬ HasFreeFormulaVar X (xi X (queryConst (.fvar X : Formula P C) c)) := by
  simp [HasBoundFormulaVar, HasFreeFormulaVar, boundFormulaVars, freeFormulaVars]

/-- In $\xi X.X$, the formula variable $X$ is free and not bound because it is not within any
query pair. -/
theorem example_bound_formulaVar_free (P : Type u) (C : Type v) (X : ℕ) :
    HasFreeFormulaVar X (xi X (.fvar X : Formula P C)) ∧
      ¬ HasBoundFormulaVar X (xi X (.fvar X : Formula P C)) := by
  simp [HasFreeFormulaVar, HasBoundFormulaVar, freeFormulaVars, boundFormulaVars]

/-- If `freeFormulaVarsAux E ∅ φ = ∅`, then `φ` has no unguarded formula-variable occurrences. -/
theorem unguardedFVarCount_eq_zero_of_freeFormulaVarsAux_empty {E : Finset ℕ} {φ : Formula P C}
    (h : freeFormulaVarsAux E ∅ φ = ∅) : φ.unguardedFVarCount = 0 := by
  induction φ generalizing E with
  | fvar X => simp at h
  | top | prop _ | queryVar _ _ | queryConst _ _ => simp
  | neg φ ih | box φ ih | all _ φ ih => exact ih h
  | and φ ψ ih₁ ih₂ =>
    simp only [freeFormulaVarsAux, Finset.union_eq_empty] at h
    simp [ih₁ h.1, ih₂ h.2]
  | xi X φ ih => exact ih h

private lemma mem_freeFormulaVarsAux_congr_of_ne {X Z : ℕ} (hZX : Z ≠ X)
    {E₁ E₂ Q₁ Q₂ : Finset ℕ}
    (hE : ∀ W ≠ X, W ∈ E₁ ↔ W ∈ E₂) (hQ : ∀ W ≠ X, W ∈ Q₁ ↔ W ∈ Q₂)
    (φ : Formula P C) :
    Z ∈ freeFormulaVarsAux E₁ Q₁ φ ↔ Z ∈ freeFormulaVarsAux E₂ Q₂ φ := by
  induction φ generalizing E₁ E₂ Q₁ Q₂ with
  | fvar Y =>
    by_cases hY1 : Y ∈ Q₁ <;> by_cases hY2 : Y ∈ Q₂ <;>
      simp only [freeFormulaVarsAux, hY1, hY2, ↓reduceIte, Finset.notMem_empty,
        Finset.mem_singleton, false_iff, iff_false]
    · rintro rfl; exact hY2 ((hQ Z hZX).mp hY1)
    · rintro rfl; exact hY1 ((hQ Z hZX).mpr hY2)
  | top | prop _ => simp
  | queryVar ψ _ ih | queryConst ψ _ ih => exact ih hE hE
  | neg ψ ih | box ψ ih | all _ ψ ih => exact ih hE hQ
  | and ψ χ ih₁ ih₂ =>
    simp only [freeFormulaVarsAux, Finset.mem_union, ih₁ hE hQ, ih₂ hE hQ]
  | xi Y ψ ih =>
    refine ih (fun W hW ↦ ?_) hQ
    simp only [Finset.mem_insert, hE W hW]

/-- Comparing `freeFormulaVarsAux E Q φ` with `freeFormulaVarsAux (insert X E) Q φ`: any free
formula variable under `(E, Q)` either equals `X` or remains free under `(insert X E, Q)`. -/
theorem freeFormulaVarsAux_subset_insert (X : ℕ) (E Q : Finset ℕ) (φ : Formula P C) :
    freeFormulaVarsAux E Q φ ⊆ insert X (freeFormulaVarsAux (insert X E) Q φ) := by
  intro Z hZ
  by_cases hZX : Z = X
  · subst hZX; exact Finset.mem_insert_self Z _
  · refine Finset.mem_insert_of_mem
      ((mem_freeFormulaVarsAux_congr_of_ne hZX ?_ ?_ φ).mp hZ)
    · intro W hW
      simp [Finset.mem_insert, hW]
    · intro _ _
      rfl

/-- In particular, if $\xi X.\varphi$ has no free formula variables, then every free formula
variable of $\varphi$ equals $X$. -/
theorem freeFormulaVars_subset_singleton_of_xi {X : ℕ} {φ : Formula P C}
    (h : (xi X φ).freeFormulaVars = ∅) : φ.freeFormulaVars ⊆ {X} := by
  have hsub := freeFormulaVarsAux_subset_insert X ∅ ∅ φ
  rw [freeFormulaVars_def]
  change freeFormulaVarsAux (insert X ∅) ∅ φ = ∅ at h
  rw [h] at hsub
  exact hsub

/-- Subformula relation `IsSubformula ψ φ` ($\psi$ is a subformula of $\varphi$). -/
inductive IsSubformula : Formula P C → Formula P C → Prop where
  | refl (φ : Formula P C) : IsSubformula φ φ
  | queryVar {ψ φ : Formula P C} (x : ℕ) : IsSubformula ψ φ → IsSubformula ψ (.queryVar φ x)
  | queryConst {ψ φ : Formula P C} (c : C) : IsSubformula ψ φ → IsSubformula ψ (.queryConst φ c)
  | neg {ψ φ : Formula P C} : IsSubformula ψ φ → IsSubformula ψ (.neg φ)
  | and_left {ψ φ χ : Formula P C} : IsSubformula ψ φ → IsSubformula ψ (.and φ χ)
  | and_right {ψ φ χ : Formula P C} : IsSubformula ψ χ → IsSubformula ψ (.and φ χ)
  | box {ψ φ : Formula P C} : IsSubformula ψ φ → IsSubformula ψ (.box φ)
  | all {ψ : Formula P C} (x : ℕ) {φ : Formula P C} :
      IsSubformula ψ φ → IsSubformula ψ (.all x φ)
  | xi {ψ : Formula P C} (X : ℕ) {φ : Formula P C} :
      IsSubformula ψ φ → IsSubformula ψ (.xi X φ)

/-- Transitivity of `IsSubformula`. -/
theorem IsSubformula.trans {χ ψ φ : Formula P C}
    (h₁ : IsSubformula χ ψ) (h₂ : IsSubformula ψ φ) : IsSubformula χ φ := by
  induction h₂ with
  | refl => exact h₁
  | queryVar x _ ih => exact .queryVar x ih
  | queryConst c _ ih => exact .queryConst c ih
  | neg _ ih => exact .neg ih
  | and_left _ ih => exact .and_left ih
  | and_right _ ih => exact .and_right ih
  | box _ ih => exact .box ih
  | all x _ ih => exact .all x ih
  | xi X _ ih => exact .xi X ih

/-- Structural well-formedness (evaluability) of subformulas: every $\xi X.\psi$ subformula
contains neither free model variables nor free formula variables, and every query body
$\text{?`}\psi\text{?}x$ or $\text{?`}\psi\text{?}c$ contains no free model variables. -/
@[ext]
structure IsEvaluable (φ : Formula P C) : Prop where
  /-- Every $\xi X.\psi$ subformula of `φ` has neither free model nor free formula variables. -/
  xi_closed : ∀ X ψ, IsSubformula (xi X ψ) φ →
    (xi X ψ).freeModelVars = ∅ ∧ (xi X ψ).freeFormulaVars = ∅
  /-- Every variable-query subformula $\text{?`}\psi\text{?}x$ of `φ` has no free model
  variables in `ψ`. -/
  queryVar_closed : ∀ ψ x, IsSubformula (queryVar ψ x) φ → ψ.freeModelVars = ∅
  /-- Every constant-query subformula $\text{?`}\psi\text{?}c$ of `φ` has no free model
  variables in `ψ`. -/
  queryConst_closed : ∀ ψ c, IsSubformula (queryConst ψ c) φ → ψ.freeModelVars = ∅

/-- Subformulas of an evaluable formula are evaluable. -/
theorem IsEvaluable.of_isSubformula {ψ φ : Formula P C}
    (hφ : φ.IsEvaluable) (hsub : IsSubformula ψ φ) : ψ.IsEvaluable where
  xi_closed X χ h := hφ.xi_closed X χ (h.trans hsub)
  queryVar_closed χ x h := hφ.queryVar_closed χ x (h.trans hsub)
  queryConst_closed χ c h := hφ.queryConst_closed χ c (h.trans hsub)

/-- Computable subformula well-formedness checker matching `IsEvaluable`. -/
def checkSubformulas : Formula P C → Bool
  | .fvar _ => true
  | .top => true
  | .prop _ => true
  | .queryVar φ _ => decide (φ.freeModelVars = ∅) && φ.checkSubformulas
  | .queryConst φ _ => decide (φ.freeModelVars = ∅) && φ.checkSubformulas
  | .neg φ => φ.checkSubformulas
  | .and φ ψ => φ.checkSubformulas && ψ.checkSubformulas
  | .box φ => φ.checkSubformulas
  | .all _ φ => φ.checkSubformulas
  | .xi X φ =>
      decide ((xi X φ).freeModelVars = ∅) &&
      decide ((xi X φ).freeFormulaVars = ∅) &&
      φ.checkSubformulas

/-- Equivalence between `φ.checkSubformulas = true` and `φ.IsEvaluable`. -/
theorem checkSubformulas_eq_true_iff (φ : Formula P C) :
    φ.checkSubformulas = true ↔ φ.IsEvaluable := by
  induction φ with
  | fvar _ | top | prop _ =>
    simp only [checkSubformulas, true_iff]
    refine ⟨?_, ?_, ?_⟩ <;> intro _ _ h <;> cases h
  | queryVar φ x ih =>
    simp only [checkSubformulas, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hfm, hev⟩
      refine ⟨fun X ψ h ↦ ?_, fun ψ y h ↦ ?_, fun ψ c h ↦ ?_⟩
      · cases h with | queryVar _ h => exact hev.xi_closed X ψ h
      · cases h with
        | refl => exact hfm
        | queryVar _ h => exact hev.queryVar_closed ψ y h
      · cases h with | queryVar _ h => exact hev.queryConst_closed ψ c h
    · intro hev
      exact ⟨hev.queryVar_closed φ x (.refl _),
        hev.of_isSubformula (.queryVar x (.refl _))⟩
  | queryConst φ c ih =>
    simp only [checkSubformulas, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hfm, hev⟩
      refine ⟨fun X ψ h ↦ ?_, fun ψ y h ↦ ?_, fun ψ d h ↦ ?_⟩
      · cases h with | queryConst _ h => exact hev.xi_closed X ψ h
      · cases h with | queryConst _ h => exact hev.queryVar_closed ψ y h
      · cases h with
        | refl => exact hfm
        | queryConst _ h => exact hev.queryConst_closed ψ d h
    · intro hev
      exact ⟨hev.queryConst_closed φ c (.refl _),
        hev.of_isSubformula (.queryConst c (.refl _))⟩
  | neg φ ih =>
    simp only [checkSubformulas, ih]
    constructor
    · intro hev
      refine ⟨fun X ψ h ↦ ?_, fun ψ x h ↦ ?_, fun ψ c h ↦ ?_⟩
      · cases h with | neg h => exact hev.xi_closed X ψ h
      · cases h with | neg h => exact hev.queryVar_closed ψ x h
      · cases h with | neg h => exact hev.queryConst_closed ψ c h
    · intro hev
      exact hev.of_isSubformula (.neg (.refl _))
  | and φ ψ ih₁ ih₂ =>
    simp only [checkSubformulas, Bool.and_eq_true, ih₁, ih₂]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨fun X χ h ↦ ?_, fun χ x h ↦ ?_, fun χ c h ↦ ?_⟩
      · cases h with
        | and_left h => exact h₁.xi_closed X χ h
        | and_right h => exact h₂.xi_closed X χ h
      · cases h with
        | and_left h => exact h₁.queryVar_closed χ x h
        | and_right h => exact h₂.queryVar_closed χ x h
      · cases h with
        | and_left h => exact h₁.queryConst_closed χ c h
        | and_right h => exact h₂.queryConst_closed χ c h
    · intro hev
      exact ⟨hev.of_isSubformula (.and_left (.refl _)),
        hev.of_isSubformula (.and_right (.refl _))⟩
  | box φ ih =>
    simp only [checkSubformulas, ih]
    constructor
    · intro hev
      refine ⟨fun X ψ h ↦ ?_, fun ψ x h ↦ ?_, fun ψ c h ↦ ?_⟩
      · cases h with | box h => exact hev.xi_closed X ψ h
      · cases h with | box h => exact hev.queryVar_closed ψ x h
      · cases h with | box h => exact hev.queryConst_closed ψ c h
    · intro hev
      exact hev.of_isSubformula (.box (.refl _))
  | all x φ ih =>
    simp only [checkSubformulas, ih]
    constructor
    · intro hev
      refine ⟨fun X ψ h ↦ ?_, fun ψ y h ↦ ?_, fun ψ c h ↦ ?_⟩
      · cases h with | all _ h => exact hev.xi_closed X ψ h
      · cases h with | all _ h => exact hev.queryVar_closed ψ y h
      · cases h with | all _ h => exact hev.queryConst_closed ψ c h
    · intro hev
      exact hev.of_isSubformula (.all x (.refl _))
  | xi X φ ih =>
    simp only [checkSubformulas, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨⟨hfm, hff⟩, hev⟩
      refine ⟨fun Y ψ h ↦ ?_, fun ψ x h ↦ ?_, fun ψ c h ↦ ?_⟩
      · cases h with
        | refl => exact ⟨hfm, hff⟩
        | xi _ h => exact hev.xi_closed Y ψ h
      · cases h with | xi _ h => exact hev.queryVar_closed ψ x h
      · cases h with | xi _ h => exact hev.queryConst_closed ψ c h
    · intro hev
      exact ⟨hev.xi_closed X φ (.refl _), hev.of_isSubformula (.xi X (.refl _))⟩

/-- An $\mathrm{FOMC}$-sentence: a closed formula whose $\xi X.\psi$ subformulas have no free
model or formula variables and whose query bodies $\text{?`}\psi\text{?}x$ and
$\text{?`}\psi\text{?}c$ have no free model variables. -/
@[ext]
structure IsSentence (φ : Formula P C) : Prop where
  /-- Absence of free model variables in `φ`. -/
  no_freeModelVars : φ.freeModelVars = ∅
  /-- Absence of free formula variables in `φ`. -/
  no_freeFormulaVars : φ.freeFormulaVars = ∅
  /-- Every $\xi X.\psi$ subformula of `φ` has neither free model nor free formula variables. -/
  xi_closed : ∀ X ψ, IsSubformula (xi X ψ) φ →
    (xi X ψ).freeModelVars = ∅ ∧ (xi X ψ).freeFormulaVars = ∅
  /-- Every variable-query subformula $\text{?`}\psi\text{?}x$ has no free model variables. -/
  queryVar_closed : ∀ ψ x, IsSubformula (queryVar ψ x) φ → ψ.freeModelVars = ∅
  /-- Every constant-query subformula $\text{?`}\psi\text{?}c$ has no free model variables. -/
  queryConst_closed : ∀ ψ c, IsSubformula (queryConst ψ c) φ → ψ.freeModelVars = ∅

/-- Extract `IsEvaluable φ` from `IsSentence φ`. -/
theorem IsSentence.isEvaluable {φ : Formula P C} (h : φ.IsSentence) : φ.IsEvaluable :=
  ⟨h.xi_closed, h.queryVar_closed, h.queryConst_closed⟩

/-- Construct `IsSentence φ` from closedness and `IsEvaluable φ`. -/
theorem IsSentence.of_isEvaluable {φ : Formula P C}
    (hfm : φ.freeModelVars = ∅) (hff : φ.freeFormulaVars = ∅)
    (hev : φ.IsEvaluable) : φ.IsSentence :=
  ⟨hfm, hff, hev.xi_closed, hev.queryVar_closed, hev.queryConst_closed⟩

/-- Verum $\top$ is an $\mathrm{FOMC}$-sentence. -/
theorem isSentence_top : (top : Formula P C).IsSentence :=
  ⟨by simp, by simp, (by intro _ _ hs; cases hs),
    (by intro _ _ hs; cases hs), (by intro _ _ hs; cases hs)⟩

/-- Every propositional letter $p \in \mathbf{P}$ is an $\mathrm{FOMC}$-sentence. -/
theorem isSentence_prop (p : P) : (prop p : Formula P C).IsSentence :=
  ⟨by simp, by simp, (by intro _ _ hs; cases hs),
    (by intro _ _ hs; cases hs), (by intro _ _ hs; cases hs)⟩

/-- Decidable sentence checker matching `Formula.IsSentence`. -/
def checkSentence (φ : Formula P C) : Bool :=
  decide (φ.freeModelVars = ∅) && decide (φ.freeFormulaVars = ∅) && φ.checkSubformulas

/-- Equivalence between `φ.checkSentence = true` and `φ.IsSentence`. -/
theorem checkSentence_eq_true_iff (φ : Formula P C) :
    φ.checkSentence = true ↔ φ.IsSentence := by
  simp only [checkSentence, Bool.and_eq_true, decide_eq_true_eq,
    checkSubformulas_eq_true_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ .of_isEvaluable h1 h2 h3,
    fun h ↦ ⟨⟨h.no_freeModelVars, h.no_freeFormulaVars⟩, h.isEvaluable⟩⟩

/-- Decidability instance for `Formula.IsSentence`. -/
instance instDecidablePredIsSentence : DecidablePred (IsSentence : Formula P C → Prop) :=
  fun φ ↦ decidable_of_iff (φ.checkSentence = true) (checkSentence_eq_true_iff φ)

/-- Every $\xi X.\psi$ subformula of an evaluable formula is itself a sentence. -/
theorem IsEvaluable.xi_isSentence {φ : Formula P C} (hφ : φ.IsEvaluable)
    {X : ℕ} {ψ : Formula P C} (hsub : IsSubformula (xi X ψ) φ) :
    (xi X ψ).IsSentence := by
  obtain ⟨hfm, hff⟩ := hφ.xi_closed X ψ hsub
  exact .of_isEvaluable hfm hff (hφ.of_isSubformula hsub)

/-- Negation preserves sentences. -/
theorem IsSentence.neg {φ : Formula P C} (h : φ.IsSentence) : φ.neg.IsSentence :=
  .of_isEvaluable h.no_freeModelVars h.no_freeFormulaVars
    ((checkSubformulas_eq_true_iff _).mp ((checkSubformulas_eq_true_iff φ).mpr h.isEvaluable))

/-- Conjunction preserves sentences. -/
theorem IsSentence.and {φ ψ : Formula P C} (h₁ : φ.IsSentence) (h₂ : ψ.IsSentence) :
    (φ.and ψ).IsSentence := by
  refine .of_isEvaluable (by simp [h₁.no_freeModelVars, h₂.no_freeModelVars]) ?_ ?_
  · rw [freeFormulaVars_def, freeFormulaVarsAux, ← freeFormulaVars_def, ← freeFormulaVars_def,
      h₁.no_freeFormulaVars, h₂.no_freeFormulaVars, Finset.union_empty]
  · rw [← checkSubformulas_eq_true_iff]
    simp [checkSubformulas, (checkSubformulas_eq_true_iff φ).mpr h₁.isEvaluable,
      (checkSubformulas_eq_true_iff ψ).mpr h₂.isEvaluable]

/-- Disjunction preserves sentences. -/
theorem IsSentence.or {φ ψ : Formula P C} (h₁ : φ.IsSentence) (h₂ : ψ.IsSentence) :
    (φ.or ψ).IsSentence :=
  (h₁.neg.and h₂.neg).neg

/-- Modal box preserves sentences. -/
theorem IsSentence.box {φ : Formula P C} (h : φ.IsSentence) : φ.box.IsSentence :=
  .of_isEvaluable h.no_freeModelVars h.no_freeFormulaVars
    ((checkSubformulas_eq_true_iff _).mp ((checkSubformulas_eq_true_iff φ).mpr h.isEvaluable))

/-- Modal diamond preserves sentences. -/
theorem IsSentence.dia {φ : Formula P C} (h : φ.IsSentence) : φ.dia.IsSentence :=
  h.neg.box.neg

/-- Iterated modal diamond preserves sentences. -/
theorem IsSentence.diaPow {n : ℕ} {φ : Formula P C} (h : φ.IsSentence) :
    (diaPow n φ).IsSentence := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.dia

/-- List conjunction preserves sentences. -/
theorem IsSentence.conjList {l : List (Formula P C)} (h : ∀ φ ∈ l, φ.IsSentence) :
    (conjList l).IsSentence := by
  induction l with
  | nil =>
    exact ⟨by simp, by simp [freeFormulaVars], (by intro _ _ hs; cases hs),
      (by intro _ _ hs; cases hs), (by intro _ _ hs; cases hs)⟩
  | cons φ tl ih =>
    exact (h φ List.mem_cons_self).and (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

/-- List disjunction preserves sentences. -/
theorem IsSentence.disjList {l : List (Formula P C)} (h : ∀ φ ∈ l, φ.IsSentence) :
    (disjList l).IsSentence := by
  induction l with
  | nil =>
    exact IsSentence.neg ⟨by simp, by simp [freeFormulaVars], (by intro _ _ hs; cases hs),
      (by intro _ _ hs; cases hs), (by intro _ _ hs; cases hs)⟩
  | cons φ tl ih =>
    exact (h φ List.mem_cons_self).or (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

/-- Constant query preserves sentences. -/
theorem IsSentence.queryConst {φ : Formula P C} (c : C) (h : φ.IsSentence) :
    (φ.queryConst c).IsSentence := by
  refine .of_isEvaluable h.no_freeModelVars h.no_freeFormulaVars ?_
  rw [← checkSubformulas_eq_true_iff]
  simp [checkSubformulas, h.no_freeModelVars,
    (checkSubformulas_eq_true_iff φ).mpr h.isEvaluable]

/-- Universal quantification over a list preserves evaluability. -/
theorem IsEvaluable.forallList {xs : List ℕ} {φ : Formula P C} (h : φ.IsEvaluable) :
    (forallList xs φ).IsEvaluable := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [forallList_cons, ← checkSubformulas_eq_true_iff]
    exact (checkSubformulas_eq_true_iff (Formula.forallList xs φ)).mpr ih

/-- Existential quantification over a list preserves evaluability. -/
theorem IsEvaluable.existsList {xs : List ℕ} {φ : Formula P C} (h : φ.IsEvaluable) :
    (existsList xs φ).IsEvaluable := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [existsList_cons, ← checkSubformulas_eq_true_iff]
    exact (checkSubformulas_eq_true_iff (Formula.existsList xs φ)).mpr ih

/-- Membership in `(forallList xs φ).freeModelVars`. -/
@[simp]
theorem mem_freeModelVars_forallList {x : ℕ} {xs : List ℕ} {φ : Formula P C} :
    x ∈ (forallList xs φ).freeModelVars ↔ x ∈ φ.freeModelVars ∧ x ∉ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [forallList_cons, freeModelVars, Finset.mem_erase, List.mem_cons, not_or, ih]
    tauto

/-- Membership in `(existsList xs φ).freeModelVars`. -/
@[simp]
theorem mem_freeModelVars_existsList {x : ℕ} {xs : List ℕ} {φ : Formula P C} :
    x ∈ (existsList xs φ).freeModelVars ↔ x ∈ φ.freeModelVars ∧ x ∉ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [existsList_cons, ex_def, freeModelVars, Finset.mem_erase, List.mem_cons, not_or, ih]
    tauto

/-- `forallList` preserves `freeFormulaVars`. -/
@[simp]
theorem freeFormulaVars_forallList (xs : List ℕ) (φ : Formula P C) :
    (forallList xs φ).freeFormulaVars = φ.freeFormulaVars := by
  induction xs with
  | nil => rfl
  | cons y ys ih => exact ih

/-- `existsList` preserves `freeFormulaVars`. -/
@[simp]
theorem freeFormulaVars_existsList (xs : List ℕ) (φ : Formula P C) :
    (existsList xs φ).freeFormulaVars = φ.freeFormulaVars := by
  induction xs with
  | nil => rfl
  | cons y ys ih => exact ih

/-- Universal quantification over a list preserves sentences when all free model variables of `φ`
lie in `xs` and `φ` is evaluable with no free formula variables. -/
theorem IsSentence.forallList_of {xs : List ℕ} {φ : Formula P C}
    (hfm : ∀ x ∈ φ.freeModelVars, x ∈ xs) (hff : φ.freeFormulaVars = ∅)
    (hev : φ.IsEvaluable) : (forallList xs φ).IsSentence := by
  refine .of_isEvaluable ?_ (by simp [hff]) hev.forallList
  refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rw [mem_freeModelVars_forallList] at hx
  exact hx.2 (hfm x hx.1)

/-- Existential quantification over a list preserves sentences when all free model variables of `φ`
lie in `xs` and `φ` is evaluable with no free formula variables. -/
theorem IsSentence.existsList_of {xs : List ℕ} {φ : Formula P C}
    (hfm : ∀ x ∈ φ.freeModelVars, x ∈ xs) (hff : φ.freeFormulaVars = ∅)
    (hev : φ.IsEvaluable) : (existsList xs φ).IsSentence := by
  refine .of_isEvaluable ?_ (by simp [hff]) hev.existsList
  refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rw [mem_freeModelVars_existsList] at hx
  exact hx.2 (hfm x hx.1)

/-- Map constant symbols across an $\mathrm{FOMC}$-formula via `f : C → C'`. -/
def mapConst (f : C → C') : Formula P C → Formula P C'
  | .fvar X => .fvar X
  | .top => .top
  | .prop p => .prop p
  | .queryVar φ x => .queryVar (φ.mapConst f) x
  | .queryConst φ c => .queryConst (φ.mapConst f) (f c)
  | .neg φ => .neg (φ.mapConst f)
  | .and φ ψ => .and (φ.mapConst f) (ψ.mapConst f)
  | .box φ => .box (φ.mapConst f)
  | .all x φ => .all x (φ.mapConst f)
  | .xi X φ => .xi X (φ.mapConst f)

/-- Mapping constants leaves formula variables unchanged. -/
@[simp, grind =]
theorem mapConst_fvar (f : C → C') (X : ℕ) :
    (.fvar X : Formula P C).mapConst f = .fvar X := rfl

/-- Mapping constants leaves $\top$ unchanged. -/
@[simp, grind =]
theorem mapConst_top (f : C → C') :
    (.top : Formula P C).mapConst f = .top := rfl

/-- Mapping constants leaves propositional letters unchanged. -/
@[simp, grind =]
theorem mapConst_prop (f : C → C') (p : P) :
    (.prop p : Formula P C).mapConst f = .prop p := rfl

/-- Mapping constants distributes over variable queries. -/
@[simp, grind =]
theorem mapConst_queryVar (f : C → C') (φ : Formula P C) (x : ℕ) :
    (φ.queryVar x).mapConst f = (φ.mapConst f).queryVar x := rfl

/-- Mapping constants distributes over constant queries. -/
@[simp, grind =]
theorem mapConst_queryConst (f : C → C') (φ : Formula P C) (c : C) :
    (φ.queryConst c).mapConst f = (φ.mapConst f).queryConst (f c) := rfl

/-- Mapping constants distributes over negation. -/
@[simp, grind =]
theorem mapConst_neg (f : C → C') (φ : Formula P C) :
    φ.neg.mapConst f = (φ.mapConst f).neg := rfl

/-- Mapping constants distributes over conjunction. -/
@[simp, grind =]
theorem mapConst_and (f : C → C') (φ ψ : Formula P C) :
    (φ.and ψ).mapConst f = (φ.mapConst f).and (ψ.mapConst f) := rfl

/-- Mapping constants distributes over modal box. -/
@[simp, grind =]
theorem mapConst_box (f : C → C') (φ : Formula P C) :
    φ.box.mapConst f = (φ.mapConst f).box := rfl

/-- Mapping constants distributes over universal quantification. -/
@[simp, grind =]
theorem mapConst_all (f : C → C') (x : ℕ) (φ : Formula P C) :
    (all x φ).mapConst f = all x (φ.mapConst f) := rfl

/-- Mapping constants distributes over $\xi$-binders. -/
@[simp, grind =]
theorem mapConst_xi (f : C → C') (X : ℕ) (φ : Formula P C) :
    (xi X φ).mapConst f = xi X (φ.mapConst f) := rfl

/-- `mapConst` preserves formula size. -/
@[simp]
theorem size_mapConst (f : C → C') (φ : Formula P C) : (φ.mapConst f).size = φ.size := by
  induction φ <;> simp [*]

/-- `mapConst` preserves unguarded formula-variable count. -/
@[simp]
theorem unguardedFVarCount_mapConst (f : C → C') (φ : Formula P C) :
    (φ.mapConst f).unguardedFVarCount = φ.unguardedFVarCount := by
  induction φ <;> simp [*]

/-- `mapConst` preserves free model variables. -/
@[simp]
theorem freeModelVars_mapConst (f : C → C') (φ : Formula P C) :
    (φ.mapConst f).freeModelVars = φ.freeModelVars := by
  induction φ <;> simp [*]

/-- `mapConst` preserves `freeFormulaVarsAux`. -/
@[simp]
theorem freeFormulaVarsAux_mapConst (f : C → C') (E Q : Finset ℕ) (φ : Formula P C) :
    freeFormulaVarsAux E Q (φ.mapConst f) = freeFormulaVarsAux E Q φ := by
  induction φ generalizing E Q <;> simp [*]

/-- `mapConst` preserves `freeFormulaVars`. -/
@[simp]
theorem freeFormulaVars_mapConst (f : C → C') (φ : Formula P C) :
    (φ.mapConst f).freeFormulaVars = φ.freeFormulaVars :=
  freeFormulaVarsAux_mapConst f ∅ ∅ φ

/-- `mapConst` preserves `checkSubformulas`. -/
@[simp]
theorem checkSubformulas_mapConst (f : C → C') (φ : Formula P C) :
    (φ.mapConst f).checkSubformulas = φ.checkSubformulas := by
  induction φ with
  | xi X φ ih =>
    have hff : (xi X (mapConst f φ)).freeFormulaVars = (xi X φ).freeFormulaVars :=
      freeFormulaVars_mapConst f (xi X φ)
    simp only [mapConst_xi, checkSubformulas, freeModelVars, freeModelVars_mapConst, hff, ih]
    rfl
  | _ => simp [checkSubformulas, *]

/-- `mapConst` preserves `IsSentence`. -/
theorem IsSentence.mapConst {f : C → C'} {φ : Formula P C} (h : φ.IsSentence) :
    (φ.mapConst f).IsSentence := by
  rw [← checkSentence_eq_true_iff] at h ⊢
  simpa [checkSentence] using h

/-- Attempt to retract a formula over `C ⊕ A` back to base constants `C`, returning `none` if
any constant from `A` occurs in `φ`. -/
@[simp, grind =]
def toBaseFormula? {A : Type w} : Formula P (C ⊕ A) → Option (Formula P C)
  | .fvar X => some (.fvar X)
  | .top => some .top
  | .prop p => some (.prop p)
  | .queryVar φ x => φ.toBaseFormula?.map (fun ψ ↦ .queryVar ψ x)
  | .queryConst φ (.inl c) => φ.toBaseFormula?.map (fun ψ ↦ .queryConst ψ c)
  | .queryConst _ (.inr _) => none
  | .neg φ => φ.toBaseFormula?.map .neg
  | .and φ ψ =>
      Option.bind φ.toBaseFormula? fun φ₀ ↦ ψ.toBaseFormula?.map (fun ψ₀ ↦ .and φ₀ ψ₀)
  | .box φ => φ.toBaseFormula?.map .box
  | .all x φ => φ.toBaseFormula?.map (.all x)
  | .xi X φ => φ.toBaseFormula?.map (.xi X)

/-- `toBaseFormula?` is a left inverse to `mapConst Sum.inl`. -/
@[simp]
theorem toBaseFormula?_mapConst_inl {A : Type w} (φ : Formula P C) :
    (φ.mapConst (Sum.inl : C → C ⊕ A)).toBaseFormula? = some φ := by
  induction φ <;> simp [*]

/-- If `φ.toBaseFormula? = some φ₀`, then `φ = φ₀.mapConst Sum.inl`. -/
theorem eq_mapConst_inl_of_toBaseFormula?_eq_some {A : Type w}
    {φ : Formula P (C ⊕ A)} {φ₀ : Formula P C} (h : φ.toBaseFormula? = some φ₀) :
    φ = φ₀.mapConst Sum.inl := by
  induction φ generalizing φ₀ with
  | fvar X =>
    simp only [toBaseFormula?, Option.some.injEq] at h
    subst h; rfl
  | top =>
    simp only [toBaseFormula?, Option.some.injEq] at h
    subst h; rfl
  | prop p =>
    simp only [toBaseFormula?, Option.some.injEq] at h
    subst h; rfl
  | queryVar φ x ih =>
    simp only [toBaseFormula?, Option.map_eq_some_iff] at h
    rcases h with ⟨ψ, hψ, rfl⟩
    rw [ih hψ]; rfl
  | queryConst φ c ih =>
    rcases c with c | a
    · simp only [toBaseFormula?, Option.map_eq_some_iff] at h
      rcases h with ⟨ψ, hψ, rfl⟩
      rw [ih hψ]; rfl
    · simp at h
  | neg φ ih =>
    simp only [toBaseFormula?, Option.map_eq_some_iff] at h
    rcases h with ⟨ψ, hψ, rfl⟩
    rw [ih hψ]; rfl
  | and φ ψ ih₁ ih₂ =>
    simp only [toBaseFormula?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨φ₁, h1, ψ₁, h2, rfl⟩
    rw [ih₁ h1, ih₂ h2]; rfl
  | box φ ih =>
    simp only [toBaseFormula?, Option.map_eq_some_iff] at h
    rcases h with ⟨ψ, hψ, rfl⟩
    rw [ih hψ]; rfl
  | all x φ ih =>
    simp only [toBaseFormula?, Option.map_eq_some_iff] at h
    rcases h with ⟨ψ, hψ, rfl⟩
    rw [ih hψ]; rfl
  | xi X φ ih =>
    simp only [toBaseFormula?, Option.map_eq_some_iff] at h
    rcases h with ⟨ψ, hψ, rfl⟩
    rw [ih hψ]; rfl

/-- Expanded-language restriction: constants in `A` may appear at top level of
`.queryConst _ (.inr a)`, never inside the body of any vertical query or $\xi$-binder. -/
@[simp, grind =]
def IsRestrictedConst {A : Type w} : Formula P (C ⊕ A) → Prop
  | .fvar _ => True
  | .top => True
  | .prop _ => True
  | .queryVar φ _ => φ.toBaseFormula?.isSome
  | .queryConst φ _ => φ.toBaseFormula?.isSome
  | .neg φ => φ.IsRestrictedConst
  | .and φ ψ => φ.IsRestrictedConst ∧ ψ.IsRestrictedConst
  | .box φ => φ.IsRestrictedConst
  | .all _ φ => φ.IsRestrictedConst
  | .xi _ φ => φ.toBaseFormula?.isSome

/-- Base-constant formulas satisfy `IsRestrictedConst`. -/
theorem isRestrictedConst_mapConst_inl {A : Type w} (φ : Formula P C) :
    (φ.mapConst (Sum.inl : C → C ⊕ A)).IsRestrictedConst := by
  induction φ <;> simp [*]

/-- An expanded-language $\mathrm{FOMC}'$-sentence: a sentence over `C ⊕ A` satisfying
`IsRestrictedConst`. -/
def IsExpandedSentence {A : Type w} (φ : Formula P (C ⊕ A)) : Prop :=
  φ.IsSentence ∧ φ.IsRestrictedConst

/-- Unfolding characterization of `Formula.IsExpandedSentence`. -/
@[simp, grind =]
theorem isExpandedSentence_iff {A : Type w} {φ : Formula P (C ⊕ A)} :
    φ.IsExpandedSentence ↔ φ.IsSentence ∧ φ.IsRestrictedConst := Iff.rfl

/-- Closure of `IsExpandedSentence` under negation. -/
theorem IsExpandedSentence.neg {A : Type w} {φ : Formula P (C ⊕ A)}
    (h : φ.IsExpandedSentence) : φ.neg.IsExpandedSentence :=
  ⟨h.1.neg, h.2⟩

/-- Closure of `IsExpandedSentence` under conjunction. -/
theorem IsExpandedSentence.and {A : Type w} {φ ψ : Formula P (C ⊕ A)}
    (h₁ : φ.IsExpandedSentence) (h₂ : ψ.IsExpandedSentence) : (φ.and ψ).IsExpandedSentence :=
  ⟨h₁.1.and h₂.1, h₁.2, h₂.2⟩

/-- Closure of `IsExpandedSentence` under disjunction. -/
theorem IsExpandedSentence.or {A : Type w} {φ ψ : Formula P (C ⊕ A)}
    (h₁ : φ.IsExpandedSentence) (h₂ : ψ.IsExpandedSentence) : (φ.or ψ).IsExpandedSentence :=
  (h₁.neg.and h₂.neg).neg

/-- Closure of `IsExpandedSentence` under box. -/
theorem IsExpandedSentence.box {A : Type w} {φ : Formula P (C ⊕ A)}
    (h : φ.IsExpandedSentence) : φ.box.IsExpandedSentence :=
  ⟨h.1.box, h.2⟩

/-- Closure of `IsExpandedSentence` under diamond. -/
theorem IsExpandedSentence.dia {A : Type w} {φ : Formula P (C ⊕ A)}
    (h : φ.IsExpandedSentence) : φ.dia.IsExpandedSentence :=
  h.neg.box.neg

/-- Closure of `IsExpandedSentence` under iterated diamond. -/
theorem IsExpandedSentence.diaPow {A : Type w} {n : ℕ} {φ : Formula P (C ⊕ A)}
    (h : φ.IsExpandedSentence) : (diaPow n φ).IsExpandedSentence :=
  ⟨h.1.diaPow, by induction n with | zero => exact h.2 | succ n ih => exact ih⟩

/-- Closure of `IsExpandedSentence` under list conjunction. -/
theorem IsExpandedSentence.conjList {A : Type w} {l : List (Formula P (C ⊕ A))}
    (h : ∀ φ ∈ l, φ.IsExpandedSentence) : (conjList l).IsExpandedSentence :=
  ⟨IsSentence.conjList fun φ hφ ↦ (h φ hφ).1, by
    induction l with
    | nil => simp
    | cons φ tl ih =>
      exact ⟨(h φ List.mem_cons_self).2, ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)⟩⟩

/-- Closure of `IsExpandedSentence` under list disjunction. -/
theorem IsExpandedSentence.disjList {A : Type w} {l : List (Formula P (C ⊕ A))}
    (h : ∀ φ ∈ l, φ.IsExpandedSentence) : (disjList l).IsExpandedSentence :=
  ⟨IsSentence.disjList fun φ hφ ↦ (h φ hφ).1, by
    induction l with
    | nil => simp [bot]
    | cons φ tl ih =>
      exact ⟨(h φ List.mem_cons_self).2, ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)⟩⟩

/-- Lifting a base $\mathrm{FOMC}$-sentence to `C ⊕ A` yields an `IsExpandedSentence`. -/
theorem IsSentence.toExpanded {A : Type w} {φ : Formula P C} (h : φ.IsSentence) :
    (φ.mapConst (Sum.inl : C → C ⊕ A)).IsExpandedSentence :=
  ⟨h.mapConst, isRestrictedConst_mapConst_inl φ⟩

/-- Querying a fresh constant `.inr a` with a base $\mathrm{FOMC}$-sentence `φ` yields an
`IsExpandedSentence`. -/
theorem IsSentence.queryFreshConst {A : Type w} {φ : Formula P C} (h : φ.IsSentence) (a : A) :
    ((φ.mapConst (Sum.inl : C → C ⊕ A)).queryConst (Sum.inr a)).IsExpandedSentence :=
  ⟨h.mapConst.queryConst (Sum.inr a), by simp⟩

/-- Translate an expanded-language formula over `C ⊕ A₁ ⊕ A₂` back to `C` by replacing
expanded constants `a₁ : A₁` with model variables `xMap a₁` and `a₂ : A₂` with `yMap a₂`. -/
def eraseExpandedConsts {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ) :
    Formula P (C ⊕ A₁ ⊕ A₂) → Formula P C
  | .fvar X => .fvar X
  | .top => .top
  | .prop p => .prop p
  | .queryVar φ x =>
      match φ.toBaseFormula? with
      | some φ₀ => .queryVar φ₀ x
      | none => .top
  | .queryConst φ (.inl c) =>
      match φ.toBaseFormula? with
      | some φ₀ => .queryConst φ₀ c
      | none => .top
  | .queryConst φ (.inr (.inl a₁)) =>
      match φ.toBaseFormula? with
      | some φ₀ => .queryVar φ₀ (xMap a₁)
      | none => .top
  | .queryConst φ (.inr (.inr a₂)) =>
      match φ.toBaseFormula? with
      | some φ₀ => .queryVar φ₀ (yMap a₂)
      | none => .top
  | .neg φ => .neg (eraseExpandedConsts xMap yMap φ)
  | .and φ ψ => .and (eraseExpandedConsts xMap yMap φ) (eraseExpandedConsts xMap yMap ψ)
  | .box φ => .box (eraseExpandedConsts xMap yMap φ)
  | .all x φ => .all x (eraseExpandedConsts xMap yMap φ)
  | .xi X φ =>
      match φ.toBaseFormula? with
      | some φ₀ => .xi X φ₀
      | none => .top

/-- `eraseExpandedConsts` preserves formula variables. -/
@[simp]
theorem eraseExpandedConsts_fvar {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ) (X : ℕ) :
    (eraseExpandedConsts xMap yMap (.fvar X) : Formula P C) = .fvar X := rfl

/-- `eraseExpandedConsts` preserves $\top$. -/
@[simp]
theorem eraseExpandedConsts_top {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ) :
    (eraseExpandedConsts xMap yMap .top : Formula P C) = .top := rfl

/-- `eraseExpandedConsts` preserves propositional letters. -/
@[simp]
theorem eraseExpandedConsts_prop {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ) (p : P) :
    (eraseExpandedConsts xMap yMap (.prop p) : Formula P C) = .prop p := rfl

/-- `eraseExpandedConsts` on a base-constant variable query. -/
@[simp]
theorem eraseExpandedConsts_queryVar {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (φ : Formula P C) (x : ℕ) :
    eraseExpandedConsts xMap yMap (.queryVar (φ.mapConst Sum.inl) x) = .queryVar φ x := by
  simp [eraseExpandedConsts]

/-- `eraseExpandedConsts` on a base-constant constant query. -/
@[simp]
theorem eraseExpandedConsts_queryConst_inl {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (φ : Formula P C) (c : C) :
    eraseExpandedConsts xMap yMap (.queryConst (φ.mapConst Sum.inl) (.inl c)) =
      .queryConst φ c := by
  simp [eraseExpandedConsts]

/-- `eraseExpandedConsts` replaces a left expanded constant `a₁` by `xMap a₁`. -/
@[simp]
theorem eraseExpandedConsts_queryConst_inr_inl {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (φ : Formula P C) (a₁ : A₁) :
    eraseExpandedConsts xMap yMap (.queryConst (φ.mapConst Sum.inl) (.inr (.inl a₁))) =
      .queryVar φ (xMap a₁) := by
  simp [eraseExpandedConsts]

/-- `eraseExpandedConsts` replaces a right expanded constant `a₂` by `yMap a₂`. -/
@[simp]
theorem eraseExpandedConsts_queryConst_inr_inr {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (φ : Formula P C) (a₂ : A₂) :
    eraseExpandedConsts xMap yMap (.queryConst (φ.mapConst Sum.inl) (.inr (.inr a₂))) =
      .queryVar φ (yMap a₂) := by
  simp [eraseExpandedConsts]

/-- `eraseExpandedConsts` commutes with negation. -/
@[simp]
theorem eraseExpandedConsts_neg {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (φ : Formula P (C ⊕ A₁ ⊕ A₂)) :
    eraseExpandedConsts xMap yMap (.neg φ) = .neg (eraseExpandedConsts xMap yMap φ) := rfl

/-- `eraseExpandedConsts` commutes with conjunction. -/
@[simp]
theorem eraseExpandedConsts_and {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (φ ψ : Formula P (C ⊕ A₁ ⊕ A₂)) :
    eraseExpandedConsts xMap yMap (.and φ ψ) =
      .and (eraseExpandedConsts xMap yMap φ) (eraseExpandedConsts xMap yMap ψ) := rfl

/-- `eraseExpandedConsts` commutes with modal box. -/
@[simp]
theorem eraseExpandedConsts_box {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (φ : Formula P (C ⊕ A₁ ⊕ A₂)) :
    eraseExpandedConsts xMap yMap (.box φ) = .box (eraseExpandedConsts xMap yMap φ) := rfl

/-- `eraseExpandedConsts` commutes with universal quantification. -/
@[simp]
theorem eraseExpandedConsts_all {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (x : ℕ) (φ : Formula P (C ⊕ A₁ ⊕ A₂)) :
    eraseExpandedConsts xMap yMap (.all x φ) = .all x (eraseExpandedConsts xMap yMap φ) := rfl

/-- `eraseExpandedConsts` on a base-constant $\xi$-formula. -/
@[simp]
theorem eraseExpandedConsts_xi {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (X : ℕ) (φ : Formula P C) :
    eraseExpandedConsts xMap yMap (.xi X (φ.mapConst Sum.inl)) = .xi X φ := by
  simp [eraseExpandedConsts]

/-- Match expansion of `eraseExpandedConsts` on any variable query. -/
theorem eraseExpandedConsts_queryVar_eq {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (φ : Formula P (C ⊕ A₁ ⊕ A₂)) (x : ℕ) :
    eraseExpandedConsts xMap yMap (.queryVar φ x) =
      match φ.toBaseFormula? with
      | some φ₀ => .queryVar φ₀ x
      | none => .top := rfl

/-- Match expansion of `eraseExpandedConsts` on any base-constant query. -/
theorem eraseExpandedConsts_queryConst_inl_eq {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (φ : Formula P (C ⊕ A₁ ⊕ A₂)) (c : C) :
    eraseExpandedConsts xMap yMap (.queryConst φ (.inl c)) =
      match φ.toBaseFormula? with
      | some φ₀ => .queryConst φ₀ c
      | none => .top := rfl

/-- Match expansion of `eraseExpandedConsts` on any left-expanded constant query. -/
theorem eraseExpandedConsts_queryConst_inr_inl_eq {A₁ A₂ : Type*}
    (xMap : A₁ → ℕ) (yMap : A₂ → ℕ) (φ : Formula P (C ⊕ A₁ ⊕ A₂)) (a₁ : A₁) :
    eraseExpandedConsts xMap yMap (.queryConst φ (.inr (.inl a₁))) =
      match φ.toBaseFormula? with
      | some φ₀ => .queryVar φ₀ (xMap a₁)
      | none => .top := rfl

/-- Match expansion of `eraseExpandedConsts` on any right-expanded constant query. -/
theorem eraseExpandedConsts_queryConst_inr_inr_eq {A₁ A₂ : Type*}
    (xMap : A₁ → ℕ) (yMap : A₂ → ℕ) (φ : Formula P (C ⊕ A₁ ⊕ A₂)) (a₂ : A₂) :
    eraseExpandedConsts xMap yMap (.queryConst φ (.inr (.inr a₂))) =
      match φ.toBaseFormula? with
      | some φ₀ => .queryVar φ₀ (yMap a₂)
      | none => .top := rfl

/-- Match expansion of `eraseExpandedConsts` on any $\xi$-formula. -/
theorem eraseExpandedConsts_xi_eq {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (X : ℕ) (φ : Formula P (C ⊕ A₁ ⊕ A₂)) :
    eraseExpandedConsts xMap yMap (.xi X φ) =
      match φ.toBaseFormula? with
      | some φ₀ => .xi X φ₀
      | none => .top := rfl

/-- `eraseExpandedConsts` preserves `freeFormulaVarsAux` on restricted evaluable formulas. -/
theorem freeFormulaVarsAux_eraseExpandedConsts {A₁ A₂ : Type*}
    (xMap : A₁ → ℕ) (yMap : A₂ → ℕ) {φ : Formula P (C ⊕ A₁ ⊕ A₂)}
    (hres : φ.IsRestrictedConst) (hev : φ.IsEvaluable) (E Q : Finset ℕ) :
    freeFormulaVarsAux E Q (eraseExpandedConsts xMap yMap φ) = freeFormulaVarsAux E Q φ := by
  induction φ generalizing E Q with
  | fvar _ | top | prop _ => rfl
  | queryVar ψ x =>
    rcases Option.isSome_iff_exists.mp hres with ⟨ψ₀, hψ₀⟩
    rw [eq_mapConst_inl_of_toBaseFormula?_eq_some hψ₀]
    simp only [eraseExpandedConsts, toBaseFormula?_mapConst_inl, freeFormulaVarsAux,
      freeFormulaVarsAux_mapConst]
  | queryConst ψ c =>
    rcases Option.isSome_iff_exists.mp hres with ⟨ψ₀, hψ₀⟩
    rw [eq_mapConst_inl_of_toBaseFormula?_eq_some hψ₀]
    rcases c with c | a₁ | a₂ <;>
      simp only [eraseExpandedConsts, toBaseFormula?_mapConst_inl, freeFormulaVarsAux,
        freeFormulaVarsAux_mapConst]
  | neg ψ ih =>
    exact ih hres (hev.of_isSubformula (.neg (.refl _))) E Q
  | and ψ χ ih₁ ih₂ =>
    simp only [eraseExpandedConsts, freeFormulaVarsAux]
    rw [ih₁ hres.1 (hev.of_isSubformula (.and_left (.refl _))),
      ih₂ hres.2 (hev.of_isSubformula (.and_right (.refl _)))]
  | box ψ ih =>
    exact ih hres (hev.of_isSubformula (.box (.refl _))) E Q
  | all x ψ ih =>
    exact ih hres (hev.of_isSubformula (.all x (.refl _))) E Q
  | xi X ψ =>
    rcases Option.isSome_iff_exists.mp hres with ⟨ψ₀, hψ₀⟩
    rw [eq_mapConst_inl_of_toBaseFormula?_eq_some hψ₀]
    simp only [eraseExpandedConsts, toBaseFormula?_mapConst_inl, freeFormulaVarsAux,
      freeFormulaVarsAux_mapConst]

/-- `eraseExpandedConsts` preserves `IsEvaluable` on restricted evaluable formulas. -/
theorem isEvaluable_eraseExpandedConsts {A₁ A₂ : Type*}
    (xMap : A₁ → ℕ) (yMap : A₂ → ℕ) {φ : Formula P (C ⊕ A₁ ⊕ A₂)}
    (hres : φ.IsRestrictedConst) (hev : φ.IsEvaluable) :
    (eraseExpandedConsts xMap yMap φ).IsEvaluable := by
  rw [← checkSubformulas_eq_true_iff]
  induction φ with
  | fvar _ | top | prop _ => rfl
  | queryVar ψ x =>
    rcases Option.isSome_iff_exists.mp hres with ⟨ψ₀, hψ₀⟩
    have hfm : ψ.freeModelVars = ∅ := hev.queryVar_closed ψ x (.refl _)
    have hsub : ψ.checkSubformulas = true :=
      (checkSubformulas_eq_true_iff ψ).mpr (hev.of_isSubformula (.queryVar x (.refl _)))
    rw [eq_mapConst_inl_of_toBaseFormula?_eq_some hψ₀] at hfm hsub ⊢
    simp only [freeModelVars_mapConst] at hfm
    simp only [checkSubformulas_mapConst] at hsub
    simp only [eraseExpandedConsts, toBaseFormula?_mapConst_inl, checkSubformulas, hfm, decide_true,
      hsub, Bool.and_self]
  | queryConst ψ c =>
    rcases Option.isSome_iff_exists.mp hres with ⟨ψ₀, hψ₀⟩
    have hfm : ψ.freeModelVars = ∅ := hev.queryConst_closed ψ c (.refl _)
    have hsub : ψ.checkSubformulas = true :=
      (checkSubformulas_eq_true_iff ψ).mpr (hev.of_isSubformula (.queryConst c (.refl _)))
    rw [eq_mapConst_inl_of_toBaseFormula?_eq_some hψ₀] at hfm hsub ⊢
    simp only [freeModelVars_mapConst] at hfm
    simp only [checkSubformulas_mapConst] at hsub
    rcases c with c | a₁ | a₂ <;>
      simp only [eraseExpandedConsts, toBaseFormula?_mapConst_inl, checkSubformulas, hfm,
        decide_true, hsub, Bool.and_self]
  | neg ψ ih =>
    exact ih hres (hev.of_isSubformula (.neg (.refl _)))
  | and ψ χ ih₁ ih₂ =>
    simp [eraseExpandedConsts, checkSubformulas,
      ih₁ hres.1 (hev.of_isSubformula (.and_left (.refl _))),
      ih₂ hres.2 (hev.of_isSubformula (.and_right (.refl _)))]
  | box ψ ih =>
    exact ih hres (hev.of_isSubformula (.box (.refl _)))
  | all x ψ ih =>
    exact ih hres (hev.of_isSubformula (.all x (.refl _)))
  | xi X ψ =>
    rcases Option.isSome_iff_exists.mp hres with ⟨ψ₀, hψ₀⟩
    obtain ⟨hfm, hff⟩ := hev.xi_closed X ψ (.refl _)
    have hsub : ψ.checkSubformulas = true :=
      (checkSubformulas_eq_true_iff ψ).mpr (hev.of_isSubformula (.xi X (.refl _)))
    rw [eq_mapConst_inl_of_toBaseFormula?_eq_some hψ₀] at hfm hff hsub ⊢
    simp only [freeModelVars, freeModelVars_mapConst] at hfm
    simp only [freeFormulaVars_def, freeFormulaVarsAux, freeFormulaVarsAux_mapConst] at hff
    simp only [checkSubformulas_mapConst] at hsub
    have hff' : (xi X ψ₀).freeFormulaVars = ∅ := hff
    simp only [eraseExpandedConsts, toBaseFormula?_mapConst_inl, checkSubformulas, freeModelVars,
      hfm, hff', decide_true, hsub, Bool.and_self]

/-- Every free model variable of `eraseExpandedConsts xMap yMap φ` is either already free in `φ`
or in the range of `xMap` or `yMap`. -/
theorem mem_freeModelVars_eraseExpandedConsts {A₁ A₂ : Type*}
    (xMap : A₁ → ℕ) (yMap : A₂ → ℕ) {φ : Formula P (C ⊕ A₁ ⊕ A₂)}
    (hres : φ.IsRestrictedConst) (hev : φ.IsEvaluable) {z : ℕ}
    (hz : z ∈ (eraseExpandedConsts xMap yMap φ).freeModelVars) :
    z ∈ φ.freeModelVars ∨ (∃ a₁, z = xMap a₁) ∨ (∃ a₂, z = yMap a₂) := by
  induction φ with
  | fvar _ | top | prop _ => simp [eraseExpandedConsts] at hz
  | queryVar ψ x =>
    rcases Option.isSome_iff_exists.mp hres with ⟨ψ₀, hψ₀⟩
    have hfm : ψ.freeModelVars = ∅ := hev.queryVar_closed ψ x (.refl _)
    rw [eq_mapConst_inl_of_toBaseFormula?_eq_some hψ₀] at hfm hz ⊢
    simp only [freeModelVars_mapConst] at hfm
    simp only [eraseExpandedConsts, toBaseFormula?_mapConst_inl, freeModelVars, hfm,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hz
    subst hz
    exact Or.inl (Finset.mem_insert_self z _)
  | queryConst ψ c =>
    rcases Option.isSome_iff_exists.mp hres with ⟨ψ₀, hψ₀⟩
    have hfm : ψ.freeModelVars = ∅ := hev.queryConst_closed ψ c (.refl _)
    rw [eq_mapConst_inl_of_toBaseFormula?_eq_some hψ₀] at hfm hz ⊢
    simp only [freeModelVars_mapConst] at hfm
    rcases c with c | a₁ | a₂
    · simp [eraseExpandedConsts, hfm] at hz
    · simp only [eraseExpandedConsts, toBaseFormula?_mapConst_inl, freeModelVars, hfm,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz
      exact Or.inr (Or.inl ⟨a₁, hz⟩)
    · simp only [eraseExpandedConsts, toBaseFormula?_mapConst_inl, freeModelVars, hfm,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz
      exact Or.inr (Or.inr ⟨a₂, hz⟩)
  | neg ψ ih =>
    exact ih hres (hev.of_isSubformula (.neg (.refl _))) hz
  | and ψ χ ih₁ ih₂ =>
    simp only [eraseExpandedConsts, freeModelVars, Finset.mem_union] at hz
    rcases hz with hz | hz
    · rcases ih₁ hres.1 (hev.of_isSubformula (.and_left (.refl _))) hz with h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr h
    · rcases ih₂ hres.2 (hev.of_isSubformula (.and_right (.refl _))) hz with h | h
      · exact Or.inl (Finset.mem_union_right _ h)
      · exact Or.inr h
  | box ψ ih =>
    exact ih hres (hev.of_isSubformula (.box (.refl _))) hz
  | all x ψ ih =>
    simp only [eraseExpandedConsts, freeModelVars, Finset.mem_erase] at hz
    rcases ih hres (hev.of_isSubformula (.all x (.refl _))) hz.2 with h | h
    · exact Or.inl (Finset.mem_erase.mpr ⟨hz.1, h⟩)
    · exact Or.inr h
  | xi X ψ =>
    rcases Option.isSome_iff_exists.mp hres with ⟨ψ₀, hψ₀⟩
    obtain ⟨hfm, _⟩ := hev.xi_closed X ψ (.refl _)
    rw [eq_mapConst_inl_of_toBaseFormula?_eq_some hψ₀] at hfm hz ⊢
    simp only [freeModelVars, freeModelVars_mapConst] at hfm
    simp [eraseExpandedConsts, hfm] at hz

/-- Wrapping `eraseExpandedConsts xMap yMap φ` in `existsList` and `forallList` covering all
expanded constants yields a valid $\mathrm{FOMC}$-sentence whenever `φ` is an expanded sentence. -/
theorem isSentence_existsList_forallList_eraseExpandedConsts {A₁ A₂ : Type*}
    (xMap : A₁ → ℕ) (yMap : A₂ → ℕ) (l₁ : List A₁) (l₂ : List A₂)
    (hl₁ : ∀ a₁, a₁ ∈ l₁) (hl₂ : ∀ a₂, a₂ ∈ l₂)
    {φ : Formula P (C ⊕ A₁ ⊕ A₂)} (hφ : φ.IsExpandedSentence) :
    (existsList (l₁.map xMap)
      (forallList (l₂.map yMap) (eraseExpandedConsts xMap yMap φ))).IsSentence := by
  have hev := isEvaluable_eraseExpandedConsts xMap yMap hφ.2 hφ.1.isEvaluable
  have hff : (eraseExpandedConsts xMap yMap φ).freeFormulaVars = ∅ := by
    rw [freeFormulaVars_def, freeFormulaVarsAux_eraseExpandedConsts xMap yMap hφ.2 hφ.1.isEvaluable]
    exact hφ.1.no_freeFormulaVars
  have hfm : ∀ w ∈ (eraseExpandedConsts xMap yMap φ).freeModelVars,
      w ∈ l₁.map xMap ++ l₂.map yMap := by
    intro w hw
    rcases mem_freeModelVars_eraseExpandedConsts xMap yMap hφ.2 hφ.1.isEvaluable hw with
      hmem | ⟨a₁, rfl⟩ | ⟨a₂, rfl⟩
    · rw [hφ.1.no_freeModelVars] at hmem
      simp at hmem
    · exact List.mem_append_left _ (List.mem_map_of_mem (hl₁ a₁))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hl₂ a₂))
  refine IsSentence.existsList_of (fun z hz ↦ ?_) (by simp [hff]) hev.forallList
  rw [mem_freeModelVars_forallList] at hz
  rcases List.mem_append.mp (hfm z hz.1) with hm | hm
  · exact hm
  · exact False.elim (hz.2 hm)

end Formula

end Papers.arxiv_2110_07689
