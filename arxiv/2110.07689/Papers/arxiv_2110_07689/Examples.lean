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

public import Papers.arxiv_2110_07689.Semantics
public import Mathlib.Logic.Relation

/-!
# Application Examples and Validity Theorems for First-Order Modal $\xi$-Calculus

This module formalizes Section 3 of Xinyu Wang, *First-Order Modal $\xi$-Calculus: On the Aspects
of Application and Bisimulation* (`arXiv:2110.07689v4`), illustrating First-Order Modal
$\xi$-Calculus ($\mathrm{FOMC}$) on concurrent process hierarchies and general genealogical
Kripke models:

- **De dicto vs. de re running processes**: a two-child parent process model `deDictoDeReModel`
  satisfying $\Box \exists x.\text{?}r\text{?}x \land \neg \exists x.\Box \text{?}r\text{?}x \land
  \Box \text{?}r\text{?}c$.
- **Deadlock avoidance under parent supervision**: a supervised two-child resource-allocation
  model `deadlockModel` where each child can individually reach its waiting state, yet simultaneous
  deadlock is globally unreachable.
- **Multi-level process hierarchy with $\xi X$**: a three-level execution hierarchy
  `hierarchyModel` satisfying $\Box \xi X.(r \lor \exists x.\text{?}X\text{?}x)$.
- **General $\xi$-calculus validity and characterization theorems**:
  1. Universal validity of $\xi X.\forall x.\text{?}X\text{?}x$ across all genealogical Kripke
     models (`models_wellFoundedXi`).
  2. Exact equivalence between $\xi X.(\Box p \land \forall x.\text{?}\Diamond X\text{?}x)$ and
     the inductive downward-reachability predicate `Infects` (`models_spreadFormula_iff`).
  3. Exact equivalence between
     $\xi X.(\Diamond \forall y.\text{?}\xi Y.(p \land \forall z.\text{?}Y\text{?}z)\text{?}y \land
     \forall x.\text{?}X\text{?}x)$ and the inductive cleanup predicate
     `EventuallyAllChildDescendants` (`models_zombieCleanupFormula_iff`).

## Main declarations

- `Papers.arxiv_2110_07689.deDictoDeReModel`,
  `Papers.arxiv_2110_07689.deDictoDeReFormula`,
  `Papers.arxiv_2110_07689.models_deDictoDeRe`: de dicto vs. de re process example.
- `Papers.arxiv_2110_07689.deadlockModel`,
  `Papers.arxiv_2110_07689.deadlockFormula`,
  `Papers.arxiv_2110_07689.models_deadlock`: supervised deadlock-avoidance example.
- `Papers.arxiv_2110_07689.hierarchyModel`,
  `Papers.arxiv_2110_07689.hierarchyFormula`,
  `Papers.arxiv_2110_07689.models_hierarchy`: three-level process hierarchy example.
- `Papers.arxiv_2110_07689.wellFoundedXiFormula`,
  `Papers.arxiv_2110_07689.models_wellFoundedXi`: universal validity of
  $\xi X.\forall x.\text{?}X\text{?}x$.
- `Papers.arxiv_2110_07689.Infects`,
  `Papers.arxiv_2110_07689.spreadFormula`,
  `Papers.arxiv_2110_07689.models_spreadFormula_iff`: downward infection characterization.
- `Papers.arxiv_2110_07689.AllDescendants`,
  `Papers.arxiv_2110_07689.EventuallyAllChildDescendants`,
  `Papers.arxiv_2110_07689.zombieCleanupFormula`,
  `Papers.arxiv_2110_07689.models_zombieCleanupFormula_iff`: zombie cleanup characterization.

## Source correspondence

- `main.tex` (Section 3, first example): `deDictoChildModel`,
  `deDictoDeReModel`, `deDictoDeReFormula`, `deDictoDeReFormula_isSentence`, `models_deDictoDeRe`.
- `main.tex` (Section 3, second example): `deadlockChild₁`,
  `deadlockChild₂`, `deadlockModel`, `deadlockFormula`, `deadlockFormula_isSentence`,
  `models_deadlock`.
- `main.tex` (Section 3, third example): `hierarchyLeafModel`,
  `hierarchyChild₁`, `hierarchyModel`, `hierarchyFormula`, `hierarchyFormula_isSentence`,
  `models_hierarchy`.
- `main.tex` (Section 3, fourth example): `wellFoundedXiFormula`,
  `models_wellFoundedXi`, `Infects`, `spreadFormula`, `models_spreadFormula_iff`,
  `AllDescendants`, `EventuallyAllChildDescendants`, `allDescendantsFormula`,
  `zombieCleanupFormula`, `models_zombieCleanupFormula_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_07689

universe u v w

variable {P : Type u} {C : Type v}

/-! ### Private Evaluation and Evaluability Helpers -/

private theorem eval_queryVar_eq (M : KripkeModel.{u, v, w} P C)
    (i : ModelEnv M) (j : FormulaEnv P C) (ψ : Formula P C) (x : ℕ) :
    eval M i j (.queryVar ψ x) =
      {s | ∃ idx, i x = some idx ∧
        M.trans s idx ∈ eval (M.childModel idx) (emptyModelEnv _) j ψ} := by
  cases hx : i x with
  | none =>
    rw [eval_queryVar_of_none M i j ψ hx]
    simp
  | some idx =>
    rw [eval_queryVar_of_eq M i j ψ hx]
    simp

private theorem updateModelEnv_ne_zero_one {M : KripkeModel.{u, v, w} P C}
    (i : ModelEnv M) (idx₀ idx₁ : M.Child) :
    updateModelEnv (updateModelEnv i 0 idx₀) 1 idx₁ 0 = some idx₀ := by
  rw [updateModelEnv_of_ne _ Nat.zero_ne_one, updateModelEnv_self]

private theorem isEvaluable_fvar (X : ℕ) : (Formula.fvar X : Formula P C).IsEvaluable :=
  ⟨by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩

private theorem isEvaluable_prop (p : P) : (Formula.prop p : Formula P C).IsEvaluable :=
  ⟨by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩

private theorem isEvaluable_neg {φ : Formula P C} (h : φ.IsEvaluable) :
    φ.neg.IsEvaluable := by
  refine ⟨fun X ψ hsub ↦ ?_, fun ψ x hsub ↦ ?_, fun ψ c hsub ↦ ?_⟩
  · cases hsub with | neg h' => exact h.xi_closed X ψ h'
  · cases hsub with | neg h' => exact h.queryVar_closed ψ x h'
  · cases hsub with | neg h' => exact h.queryConst_closed ψ c h'

private theorem isEvaluable_and {φ ψ : Formula P C}
    (h₁ : φ.IsEvaluable) (h₂ : ψ.IsEvaluable) : (φ.and ψ).IsEvaluable := by
  refine ⟨fun X χ hsub ↦ ?_, fun χ x hsub ↦ ?_, fun χ c hsub ↦ ?_⟩
  · cases hsub with
    | and_left h' => exact h₁.xi_closed X χ h'
    | and_right h' => exact h₂.xi_closed X χ h'
  · cases hsub with
    | and_left h' => exact h₁.queryVar_closed χ x h'
    | and_right h' => exact h₂.queryVar_closed χ x h'
  · cases hsub with
    | and_left h' => exact h₁.queryConst_closed χ c h'
    | and_right h' => exact h₂.queryConst_closed χ c h'

private theorem isEvaluable_box {φ : Formula P C} (h : φ.IsEvaluable) :
    φ.box.IsEvaluable := by
  refine ⟨fun X ψ hsub ↦ ?_, fun ψ x hsub ↦ ?_, fun ψ c hsub ↦ ?_⟩
  · cases hsub with | box h' => exact h.xi_closed X ψ h'
  · cases hsub with | box h' => exact h.queryVar_closed ψ x h'
  · cases hsub with | box h' => exact h.queryConst_closed ψ c h'

private theorem isEvaluable_dia {φ : Formula P C} (h : φ.IsEvaluable) :
    φ.dia.IsEvaluable :=
  isEvaluable_neg (isEvaluable_box (isEvaluable_neg h))

private theorem isEvaluable_all (x : ℕ) {φ : Formula P C} (h : φ.IsEvaluable) :
    (Formula.all x φ).IsEvaluable :=
  h.forallList (xs := [x])

private theorem isEvaluable_queryVar {φ : Formula P C} (x : ℕ)
    (hfm : φ.freeModelVars = ∅) (h : φ.IsEvaluable) :
    (Formula.queryVar φ x).IsEvaluable := by
  refine ⟨fun X ψ hsub ↦ ?_, fun ψ y hsub ↦ ?_, fun ψ c hsub ↦ ?_⟩
  · cases hsub with | queryVar _ h' => exact h.xi_closed X ψ h'
  · cases hsub with
    | refl => exact hfm
    | queryVar _ h' => exact h.queryVar_closed ψ y h'
  · cases hsub with | queryVar _ h' => exact h.queryConst_closed ψ c h'

private theorem isSentence_xi_of {X : ℕ} {body : Formula P C}
    (hfm : body.freeModelVars = ∅)
    (hff : Formula.freeFormulaVarsAux {X} ∅ body = ∅)
    (hev : body.IsEvaluable) :
    (Formula.xi X body).IsSentence := by
  refine Formula.IsSentence.of_isEvaluable (by simp [hfm]) ?_ ⟨?_, ?_, ?_⟩
  · rw [Formula.freeFormulaVars_def]
    exact hff
  · intro Y ψ h
    cases h with
    | refl => exact ⟨by simp [hfm], by rw [Formula.freeFormulaVars_def]; exact hff⟩
    | xi _ h => exact hev.xi_closed Y ψ h
  · intro ψ x h
    cases h with
    | xi _ h => exact hev.queryVar_closed ψ x h
  · intro ψ c h
    cases h with
    | xi _ h => exact hev.queryConst_closed ψ c h

/-! ### De Dicto vs. De Re Running Processes -/

/-- Child process model over `Fin 3` (`0` = stopped, `1` = running, `2` = dead) with drawn edges
`0 → 1`, `1 → 0`, `1 → 2` and reflexive-transitive accessibility relation. -/
def deDictoChildModel : GenealogicalKripkeModel Unit Unit (Fin 3) :=
  .mk ⟨0⟩
    (Relation.ReflTransGen fun a b : Fin 3 ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2))
    (fun _ w ↦ w = 1)
    PEmpty
    PEmpty.elim
    (fun i ↦ PEmpty.elim i)
    (fun _ _ ↦ none)
    (fun _ i ↦ PEmpty.elim i)

/-- Parent genealogical Kripke model `deDictoDeReModel` with three worlds `0, 1, 2`, edges
`0 → 1 → 2`, two identical children (`false` and `true`), local constant `c` alternating
`false, true, false`, and child states `(1, 0), (0, 1), (1, 2)`. -/
@[reducible]
def deDictoDeReModel : KripkeModel Unit Unit :=
  KripkeModel.mk'
    (World := Fin 3)
    ⟨0⟩
    (Relation.ReflTransGen fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2))
    (fun _ _ ↦ False)
    Bool
    (fun _ ↦ Fin 3)
    (fun _ ↦ deDictoChildModel)
    (fun s _ ↦ match s with
      | 0 => some false
      | 1 => some true
      | 2 => some false)
    (fun s idx ↦ match s, idx with
      | 0, false => 1
      | 0, true => 0
      | 1, false => 0
      | 1, true => 1
      | 2, false => 1
      | 2, true => 2)

/-- Formula $\Box\exists x.\text{?}r\text{?}x \land \neg\exists x.\Box\text{?}r\text{?}x \land
\Box\text{?}r\text{?}c$ distinguishing de dicto from de re running processes. -/
def deDictoDeReFormula : Formula Unit Unit :=
  (Formula.ex 0 (Formula.queryVar (.prop ()) 0)).box.and
    ((Formula.neg (Formula.ex 0 (Formula.queryVar (.prop ()) 0).box)).and
      (Formula.queryConst (.prop ()) ()).box)

/-- `deDictoDeReFormula` is a well-formed $\mathrm{FOMC}$-sentence. -/
theorem deDictoDeReFormula_isSentence : deDictoDeReFormula.IsSentence :=
  (Formula.checkSentence_eq_true_iff deDictoDeReFormula).mp (by decide)

/-- World `0` of `deDictoDeReModel` satisfies `deDictoDeReFormula`. -/
theorem models_deDictoDeRe : Models deDictoDeReModel 0 deDictoDeReFormula := by
  rw [models_def]
  simp only [deDictoDeReFormula, eval_and, eval_box, eval_ex, eval_queryVar_eq,
    updateModelEnv_self, Option.some.injEq, exists_eq_left', eval_prop, eval_neg,
    eval_queryConst, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists,
    not_forall]
  refine ⟨fun t _ ↦ ?_, fun idx ↦ ?_, fun t _ ↦ ?_⟩
  · match t with
    | 0 => exact ⟨false, rfl⟩
    | 1 => exact ⟨true, rfl⟩
    | 2 => exact ⟨false, rfl⟩
  · match idx with
    | false =>
      refine ⟨1, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩), ?_⟩
      change ¬ ((0 : Fin 3) = 1)
      decide
    | true =>
      refine ⟨0, Relation.ReflTransGen.refl, ?_⟩
      change ¬ ((0 : Fin 3) = 1)
      decide
  · match t with
    | 0 => exact ⟨false, rfl, rfl⟩
    | 1 => exact ⟨true, rfl, rfl⟩
    | 2 => exact ⟨false, rfl, rfl⟩

/-! ### Deadlock Avoidance Under Parent Supervision -/

/-- First child process model (`N₁`) over `Fin 3` (`0` = stopped `¬a, ¬b`, `1` = waiting `a, ¬b`,
`2` = running `a, b`) with 3-cycle `0 → 1 → 2 → 0`. -/
def deadlockChild₁ : GenealogicalKripkeModel Bool Empty (Fin 3) :=
  .mk ⟨0⟩
    (Relation.ReflTransGen fun a b : Fin 3 ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0))
    (fun p w ↦ match p, w with
      | true, 1 => True
      | true, 2 => True
      | false, 2 => True
      | _, _ => False)
    PEmpty
    PEmpty.elim
    (fun i ↦ PEmpty.elim i)
    (fun _ c ↦ Empty.elim c)
    (fun _ i ↦ PEmpty.elim i)

/-- Second child process model (`N₂`) over `Fin 3` (`0` = stopped `¬a, ¬b`, `1` = waiting `¬a, b`,
`2` = running `a, b`) with 3-cycle `0 → 1 → 2 → 0`. -/
def deadlockChild₂ : GenealogicalKripkeModel Bool Empty (Fin 3) :=
  .mk ⟨0⟩
    (Relation.ReflTransGen fun a b : Fin 3 ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0))
    (fun p w ↦ match p, w with
      | false, 1 => True
      | true, 2 => True
      | false, 2 => True
      | _, _ => False)
    PEmpty
    PEmpty.elim
    (fun i ↦ PEmpty.elim i)
    (fun _ c ↦ Empty.elim c)
    (fun _ i ↦ PEmpty.elim i)

/-- Parent genealogical Kripke model `deadlockModel` over `Fin 5` (`0..4`) with edges
`0 → 1 → 2 → 0` and `0 → 3 → 4 → 0` and supervised child states `(0,0), (1,0), (2,0), (0,1),
(0,2)`. -/
@[reducible]
def deadlockModel : KripkeModel Bool Empty :=
  KripkeModel.mk'
    (World := Fin 5)
    ⟨0⟩
    (Relation.ReflTransGen fun a b : Fin 5 ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
      (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 0))
    (fun _ _ ↦ False)
    Bool
    (fun _ ↦ Fin 3)
    (fun idx ↦ match idx with
      | false => deadlockChild₁
      | true => deadlockChild₂)
    (fun _ c ↦ Empty.elim c)
    (fun s idx ↦ match s, idx with
      | 0, false => 0
      | 0, true => 0
      | 1, false => 1
      | 1, true => 0
      | 2, false => 2
      | 2, true => 0
      | 3, false => 0
      | 3, true => 1
      | 4, false => 0
      | 4, true => 2)

/-- Formula $\exists x.\exists y.(\text{?}\Diamond(a \land \neg b)\text{?}x \land
\text{?}\Diamond(\neg a \land b)\text{?}y) \land \neg\Diamond\exists x.\exists y.
(\text{?}a \land \neg b\text{?}x \land \text{?}\neg a \land b\text{?}y)$ expressing deadlock
avoidance under parent supervision. -/
def deadlockFormula : Formula Bool Empty :=
  let aAndNotB : Formula Bool Empty := (Formula.prop true).and (Formula.neg (Formula.prop false))
  let notAAndB : Formula Bool Empty := (Formula.neg (Formula.prop true)).and (Formula.prop false)
  (Formula.ex 0 (Formula.ex 1
    ((Formula.queryVar aAndNotB.dia 0).and (Formula.queryVar notAAndB.dia 1)))).and
    (Formula.neg (Formula.dia (Formula.ex 0 (Formula.ex 1
      ((Formula.queryVar aAndNotB 0).and (Formula.queryVar notAAndB 1))))))

/-- `deadlockFormula` is a well-formed $\mathrm{FOMC}$-sentence. -/
theorem deadlockFormula_isSentence : deadlockFormula.IsSentence := by
  have h1 : ((Formula.prop true).and (Formula.neg (Formula.prop false)) :
      Formula Bool Empty).IsEvaluable :=
    isEvaluable_and (isEvaluable_prop true) (isEvaluable_neg (isEvaluable_prop false))
  have h2 : ((Formula.neg (Formula.prop true)).and (Formula.prop false) :
      Formula Bool Empty).IsEvaluable :=
    isEvaluable_and (isEvaluable_neg (isEvaluable_prop true)) (isEvaluable_prop false)
  refine Formula.IsSentence.and ?_ (Formula.IsSentence.neg (Formula.IsSentence.dia ?_))
  · refine Formula.IsSentence.existsList_of (xs := [0, 1]) (fun x hx ↦ ?_) ?_
      (isEvaluable_and (isEvaluable_queryVar 0 (by simp [Formula.dia_def]) (isEvaluable_dia h1))
        (isEvaluable_queryVar 1 (by simp [Formula.dia_def]) (isEvaluable_dia h2)))
    · have hx' : x = 0 ∨ x = 1 := by
        simpa [Formula.dia_def] using hx
      rcases hx' with rfl | rfl <;> simp
    · rw [Formula.freeFormulaVars_def]
      simp [Formula.dia_def]
  · refine Formula.IsSentence.existsList_of (xs := [0, 1]) (fun x hx ↦ ?_) ?_
      (isEvaluable_and (isEvaluable_queryVar 0 (by simp) h1)
        (isEvaluable_queryVar 1 (by simp) h2))
    · have hx' : x = 0 ∨ x = 1 := by
        simpa using hx
      rcases hx' with rfl | rfl <;> simp
    · rw [Formula.freeFormulaVars_def]
      simp

/-- World `0` of `deadlockModel` satisfies `deadlockFormula`. -/
theorem models_deadlock : Models deadlockModel 0 deadlockFormula := by
  rw [models_def]
  simp only [deadlockFormula, eval_and, eval_ex, eval_queryVar_eq, updateModelEnv_self,
    updateModelEnv_ne_zero_one, Option.some.injEq, exists_eq_left', eval_dia, eval_prop, eval_neg,
    Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists]
  refine ⟨⟨false, true, ⟨1, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩), ⟨trivial, id⟩⟩,
    ⟨1, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩), ⟨id, trivial⟩⟩⟩, ?_⟩
  rintro t ⟨_, x, y, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  match t, x, y with
  | 0, false, _ => exact ha1
  | 1, false, false => exact hb2
  | 1, false, true => exact hb2
  | 2, false, _ => exact ha2 trivial
  | 3, false, _ => exact ha1
  | 4, false, _ => exact ha1
  | 0, true, _ => exact ha1
  | 1, true, _ => exact ha1
  | 2, true, _ => exact ha1
  | 3, true, _ => exact ha1
  | 4, true, _ => exact ha2 trivial

/-! ### Multi-Level Process Hierarchy with $\xi X$ -/

/-- Leaf child process model (`N₂` and `N₃`) over `Fin 3` (`0` = stopped `¬r`, `1` = running `r`,
`2` = dead `¬r`) with drawn edges `0 ↔ 1`, `1 → 2`. -/
def hierarchyLeafModel : GenealogicalKripkeModel Unit Empty (Fin 3) :=
  .mk ⟨0⟩
    (Relation.ReflTransGen fun a b : Fin 3 ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2))
    (fun _ w ↦ w = 1)
    PEmpty
    PEmpty.elim
    (fun i ↦ PEmpty.elim i)
    (fun _ c ↦ Empty.elim c)
    (fun _ i ↦ PEmpty.elim i)

/-- Intermediate child process model (`N₁`) over `Fin 5` (`0` = pending, `1` = waiting,
`2` = stopped, `3` = running, `4` = dead) with edges `0 ↔ 1`, `1 → 2`, `2 ↔ 3`, `3 → 4` and child
`N₃` tracked at `0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 2, 4 ↦ 2`. -/
def hierarchyChild₁ : GenealogicalKripkeModel Unit Empty (Fin 5) :=
  .mk ⟨0⟩
    (Relation.ReflTransGen fun a b : Fin 5 ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4))
    (fun _ w ↦ w = 3)
    Unit
    (fun _ ↦ Fin 3)
    (fun _ ↦ hierarchyLeafModel)
    (fun _ c ↦ Empty.elim c)
    (fun s _ ↦ match s with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 2
      | 4 => 2)

/-- Root genealogical Kripke model `hierarchyModel` over `Fin 4` (`0..3`) with edges
`0 → 1 → 2 → 3`, `val () 3 = True`, and children `N₁` (`false`) and `N₂` (`true`) tracked at
`0 ↦ (1,0)`, `1 ↦ (2,1)`, `2 ↦ (3,2)`, `3 ↦ (4,2)`. -/
@[reducible]
def hierarchyModel : KripkeModel Unit Empty :=
  KripkeModel.mk'
    (World := Fin 4)
    ⟨0⟩
    (Relation.ReflTransGen fun a b : Fin 4 ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3))
    (fun _ w ↦ w = 3)
    Bool
    (fun idx ↦ match idx with
      | false => Fin 5
      | true => Fin 3)
    (fun idx ↦ match idx with
      | false => hierarchyChild₁
      | true => hierarchyLeafModel)
    (fun _ c ↦ Empty.elim c)
    (fun s idx ↦ match s, idx with
      | 0, false => (1 : Fin 5)
      | 0, true => (0 : Fin 3)
      | 1, false => (2 : Fin 5)
      | 1, true => (1 : Fin 3)
      | 2, false => (3 : Fin 5)
      | 2, true => (2 : Fin 3)
      | 3, false => (4 : Fin 5)
      | 3, true => (2 : Fin 3))

/-- Formula $\Box\xi X.(r \lor \exists x.\text{?}X\text{?}x)$ stating that at every reachable
future state, some process in the hierarchy is currently running. -/
def hierarchyFormula : Formula Unit Empty :=
  (Formula.xi 0 ((Formula.prop ()).or (Formula.ex 0 (Formula.queryVar (.fvar 0) 0)))).box

/-- `hierarchyFormula` is a well-formed $\mathrm{FOMC}$-sentence. -/
theorem hierarchyFormula_isSentence : hierarchyFormula.IsSentence :=
  (Formula.checkSentence_eq_true_iff hierarchyFormula).mp (by decide)

/-- World `0` of `hierarchyModel` satisfies `hierarchyFormula`. -/
theorem models_hierarchy : Models hierarchyModel 0 hierarchyFormula := by
  rw [models_def]
  simp only [hierarchyFormula, eval_box, eval_xi, eval_or, eval_prop, eval_ex,
    eval_queryVar_eq, updateModelEnv_self, Option.some.injEq, exists_eq_left',
    Set.mem_ofPred_eq, Set.mem_union]
  intro t _
  match t with
  | 0 =>
    refine Or.inr ⟨false, ?_⟩
    rw [eval_fvar_of_eq _ _ _ (updateFormulaEnv_self _ 0 _) rfl]
    simp only [eval_or, eval_prop, eval_ex, eval_queryVar_eq, updateModelEnv_self,
      Option.some.injEq, exists_eq_left', Set.mem_union, Set.mem_ofPred_eq]
    refine Or.inr ⟨(), ?_⟩
    rw [eval_fvar_of_eq _ _ _ (updateFormulaEnv_self _ 0 _) rfl]
    simp only [eval_or, eval_prop, eval_ex, eval_queryVar_eq, updateModelEnv_self,
      Option.some.injEq, exists_eq_left', Set.mem_union, Set.mem_ofPred_eq]
    exact Or.inl rfl
  | 1 =>
    refine Or.inr ⟨true, ?_⟩
    rw [eval_fvar_of_eq _ _ _ (updateFormulaEnv_self _ 0 _) rfl]
    simp only [eval_or, eval_prop, eval_ex, eval_queryVar_eq, updateModelEnv_self,
      Option.some.injEq, exists_eq_left', Set.mem_union, Set.mem_ofPred_eq]
    exact Or.inl rfl
  | 2 =>
    refine Or.inr ⟨false, ?_⟩
    rw [eval_fvar_of_eq _ _ _ (updateFormulaEnv_self _ 0 _) rfl]
    simp only [eval_or, eval_prop, eval_ex, eval_queryVar_eq, updateModelEnv_self,
      Option.some.injEq, exists_eq_left', Set.mem_union, Set.mem_ofPred_eq]
    exact Or.inl rfl
  | 3 =>
    exact Or.inl rfl

/-! ### General $\xi$-Calculus Validity and Characterization Theorems -/

/-- Well-foundedness sentence $\xi X.\forall x.\text{?}X\text{?}x$. -/
def wellFoundedXiFormula : Formula P C :=
  Formula.xi 0 (Formula.all 0 (Formula.queryVar (Formula.fvar 0) 0))

/-- `wellFoundedXiFormula` is a well-formed $\mathrm{FOMC}$-sentence over any signature `(P, C)`. -/
theorem wellFoundedXiFormula_isSentence :
    (wellFoundedXiFormula (P := P) (C := C)).IsSentence :=
  isSentence_xi_of (by simp) (by simp)
    (isEvaluable_all 0 (isEvaluable_queryVar 0 (by simp) (isEvaluable_fvar 0)))

/-- Universal validity of $\xi X.\forall x.\text{?}X\text{?}x$ over all genealogical Kripke
models and all worlds. -/
theorem models_wellFoundedXi (M : KripkeModel.{u, v, w} P C) (s : M.World) :
    Models M s wellFoundedXiFormula := by
  rw [models_def, wellFoundedXiFormula, eval_xi]
  set body : Formula P C := Formula.all 0 (Formula.queryVar (Formula.fvar 0) 0)
  set j₀ : FormulaEnv P C := updateFormulaEnv (emptyFormulaEnv P C) 0 body
  have hj₀ : j₀ 0 = some body := updateFormulaEnv_self _ 0 body
  have h0 : body.unguardedFVarCount = 0 := by simp [body]
  induction M using wellFounded_childRel.induction with
  | h M ih =>
    simp only [body, eval_all, eval_queryVar_eq, updateModelEnv_self, Option.some.injEq,
      exists_eq_left', Set.mem_ofPred_eq]
    intro idx
    rw [eval_fvar_of_eq _ _ _ hj₀ h0]
    exact ih (M.childModel idx) (childRel_childModel M idx) (M.trans s idx)

mutual
  /-- Inductive downward-reachability ("viral infection") predicate: at `(M, s)`, property `p`
  holds at all $R_\mathcal{M}$-successors of `s` in `M`, and every child model has an
  $R$-successor of its tracked state satisfying `Infects p`. -/
  inductive Infects (p : P) : (M : KripkeModel.{u, v, w} P C) → M.World → Prop where
    /-- Construct an `Infects` witness from horizontal box-persistence in `M` and recursive
    reachability in every child model. -/
    | intro {M : KripkeModel.{u, v, w} P C} {s : M.World}
        (box_prop : ∀ t, M.rel s t → M.val p t)
        (child_dia : ∀ idx : M.Child, InfectsChild p (M.childModel idx) (M.trans s idx)) :
        Infects p M s

  /-- Auxiliary child-reachability predicate for `Infects`: there exists an $R$-successor `u` of
  `s` in `M` satisfying `Infects p M u`. -/
  inductive InfectsChild (p : P) : (M : KripkeModel.{u, v, w} P C) → M.World → Prop where
    /-- Construct an `InfectsChild` witness from an $R$-step `M.rel s u` and
    `Infects p M u`. -/
    | intro {M : KripkeModel.{u, v, w} P C} {s u : M.World}
        (rel_step : M.rel s u)
        (infects_target : Infects p M u) :
        InfectsChild p M s
end

/-- Unfolding characterization of `Infects`. -/
theorem infects_iff (p : P) (M : KripkeModel.{u, v, w} P C) (s : M.World) :
    Infects p M s ↔
      (∀ t, M.rel s t → M.val p t) ∧
      ∀ idx : M.Child, ∃ u, (M.childModel idx).rel (M.trans s idx) u ∧
        Infects p (M.childModel idx) u := by
  constructor
  · rintro ⟨hbox, hchild⟩
    refine ⟨hbox, fun idx ↦ ?_⟩
    cases hchild idx with
    | intro hrel hu => exact ⟨_, hrel, hu⟩
  · rintro ⟨hbox, hchild⟩
    refine ⟨hbox, fun idx ↦ ?_⟩
    rcases hchild idx with ⟨u, hrel, hu⟩
    exact ⟨hrel, hu⟩

/-- Downward-infection formula $\xi X.(\Box p \land \forall x.\text{?}\Diamond X\text{?}x)$. -/
def spreadFormula (p : P) : Formula P C :=
  Formula.xi 0
    ((Formula.prop p).box.and (Formula.all 0 (Formula.queryVar (Formula.fvar 0).dia 0)))

/-- `spreadFormula p` is a well-formed $\mathrm{FOMC}$-sentence for every propositional letter
`p`. -/
theorem spreadFormula_isSentence (p : P) :
    (spreadFormula (P := P) (C := C) p).IsSentence :=
  isSentence_xi_of (by simp [Formula.dia_def]) (by simp [Formula.dia_def])
    (isEvaluable_and (isEvaluable_box (isEvaluable_prop p))
      (isEvaluable_all 0 (isEvaluable_queryVar 0 (by simp [Formula.dia_def])
        (isEvaluable_dia (isEvaluable_fvar 0)))))

private theorem eval_spreadBody_iff (M : KripkeModel.{u, v, w} P C)
    (i : ModelEnv M) (j : FormulaEnv P C) (p : P) (s : M.World) :
    s ∈ eval M i (updateFormulaEnv j 0
        ((Formula.prop p).box.and (Formula.all 0 (Formula.queryVar (Formula.fvar 0).dia 0))))
        ((Formula.prop p).box.and (Formula.all 0 (Formula.queryVar (Formula.fvar 0).dia 0))) ↔
      (∀ t, M.rel s t → M.val p t) ∧
      ∀ idx : M.Child, ∃ u, (M.childModel idx).rel (M.trans s idx) u ∧
        u ∈ eval (M.childModel idx) (emptyModelEnv _)
          (updateFormulaEnv (emptyFormulaEnv P C) 0
            ((Formula.prop p).box.and (Formula.all 0 (Formula.queryVar (Formula.fvar 0).dia 0))))
          ((Formula.prop p).box.and (Formula.all 0 (Formula.queryVar (Formula.fvar 0).dia 0))) := by
  set body : Formula P C :=
    (Formula.prop p).box.and (Formula.all 0 (Formula.queryVar (Formula.fvar 0).dia 0))
  have h0 : body.unguardedFVarCount = 0 := rfl
  conv_lhs =>
    simp only [body, eval_and, eval_box, eval_prop, eval_all, eval_queryVar_eq,
      updateModelEnv_self, Option.some.injEq, exists_eq_left', eval_dia,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ forall_congr' fun idx ↦
    exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  change u ∈ eval (M.childModel idx) (emptyModelEnv _) (updateFormulaEnv j 0 body)
    (Formula.fvar 0) ↔ _
  rw [eval_fvar_of_eq _ _ _ (updateFormulaEnv_self _ 0 body) h0]
  have hcongr : ∀ (N : KripkeModel.{u, v, w} P C) (j₁ j₂ : FormulaEnv P C),
      j₁ 0 = some body → j₂ 0 = some body →
      eval N (emptyModelEnv N) j₁ body = eval N (emptyModelEnv N) j₂ body := by
    intro N j₁ j₂ hj₁ hj₂
    induction N using wellFounded_childRel.induction with
    | h N ihN =>
      simp only [body, eval_and, eval_box, eval_prop, eval_all, eval_queryVar_eq,
        updateModelEnv_self, Option.some.injEq, exists_eq_left', eval_dia]
      congr 1
      ext w
      simp only [Set.mem_ofPred_eq]
      refine forall_congr' fun idx' ↦ exists_congr fun u' ↦ and_congr_right fun _ ↦ ?_
      rw [eval_fvar_of_eq _ _ _ hj₁ h0, eval_fvar_of_eq _ _ _ hj₂ h0]
      rw [ihN (N.childModel idx') (childRel_childModel N idx')]
  rw [hcongr (M.childModel idx) (updateFormulaEnv j 0 body)
    (updateFormulaEnv (emptyFormulaEnv P C) 0 body)
    (updateFormulaEnv_self _ 0 body) (updateFormulaEnv_self _ 0 body)]

/-- Exact semantic characterization of `spreadFormula p`: a pointed genealogical Kripke model
`(M, s)` satisfies $\xi X.(\Box p \land \forall x.\text{?}\Diamond X\text{?}x)$ if and only if
`Infects p M s` holds. -/
theorem models_spreadFormula_iff (M : KripkeModel.{u, v, w} P C) (s : M.World) (p : P) :
    Models M s (spreadFormula p) ↔ Infects p M s := by
  rw [models_def, spreadFormula, eval_xi]
  constructor
  · intro hs
    induction M using wellFounded_childRel.induction with
    | h M ih =>
      rw [eval_spreadBody_iff] at hs
      refine ⟨hs.1, fun idx ↦ ?_⟩
      rcases hs.2 idx with ⟨u, hrel, hu⟩
      exact ⟨hrel, ih (M.childModel idx) (childRel_childModel M idx) u hu⟩
  · intro hinf
    induction M using wellFounded_childRel.induction with
    | h M ih =>
      cases hinf with
      | intro hbox hchild =>
        rw [eval_spreadBody_iff]
        refine ⟨hbox, fun idx ↦ ?_⟩
        cases hchild idx with
        | intro hrel hu =>
          exact ⟨_, hrel, ih (M.childModel idx) (childRel_childModel M idx) _ hu⟩

/-- Nontrivial three-level example model for `spreadFormula`: the root process satisfies `p`
globally, while its child and grandchild processes only satisfy `p` after a horizontal step
`0 → 1`. -/
@[reducible]
def spreadExampleModel : KripkeModel Unit Empty :=
  let grandchild : GenealogicalKripkeModel Unit Empty (Fin 2) :=
    .mk ⟨0⟩
      (Relation.ReflTransGen fun a b : Fin 2 ↦ a = 0 ∧ b = 1)
      (fun _ w ↦ w = 1)
      PEmpty PEmpty.elim (fun i ↦ PEmpty.elim i)
      (fun _ c ↦ Empty.elim c) (fun _ i ↦ PEmpty.elim i)
  let child : GenealogicalKripkeModel Unit Empty (Fin 2) :=
    .mk ⟨0⟩
      (Relation.ReflTransGen fun a b : Fin 2 ↦ a = 0 ∧ b = 1)
      (fun _ w ↦ w = 1)
      Unit (fun _ ↦ Fin 2) (fun _ ↦ grandchild)
      (fun _ c ↦ Empty.elim c) (fun _ _ ↦ 0)
  KripkeModel.mk'
    (World := Fin 2)
    ⟨0⟩
    (Relation.ReflTransGen fun a b : Fin 2 ↦ a = 0 ∧ b = 1)
    (fun _ _ ↦ True)
    Unit (fun _ ↦ Fin 2) (fun _ ↦ child)
    (fun _ c ↦ Empty.elim c) (fun _ _ ↦ 0)

/-- `spreadExampleModel` satisfies `Infects ()` at world `0`. -/
theorem infects_spreadExampleModel : Infects () spreadExampleModel 0 := by
  refine ⟨fun _ _ ↦ trivial, fun _ ↦ ⟨Relation.ReflTransGen.single ⟨rfl, rfl⟩, ?_⟩⟩
  refine ⟨fun t ht ↦ ?_, fun _ ↦ ⟨Relation.ReflTransGen.single ⟨rfl, rfl⟩, ?_⟩⟩
  · induction ht with
    | refl => rfl
    | tail _ h => exact h.2
  · refine ⟨fun t ht ↦ ?_, fun i ↦ PEmpty.elim i⟩
    induction ht with
    | refl => rfl
    | tail _ h => exact h.2

/-- World `0` of `spreadExampleModel` satisfies `spreadFormula ()`. -/
theorem models_spreadExampleModel : Models spreadExampleModel 0 (spreadFormula ()) :=
  (models_spreadFormula_iff spreadExampleModel 0 ()).mpr infects_spreadExampleModel

/-- Inductive downward-invariant predicate: property `p` holds at `(M, s)` and recursively at
`(M.childModel idx, M.trans s idx)` for all children `idx` of `M`. -/
inductive AllDescendants (p : P) : (M : KripkeModel.{u, v, w} P C) → M.World → Prop where
  /-- Construct an `AllDescendants` instance from truth of `p` at `(M, s)` and recursive
  satisfaction at every child's tracked state. -/
  | intro {M : KripkeModel.{u, v, w} P C} {s : M.World}
      (val_prop : M.val p s)
      (child_all : ∀ idx : M.Child, AllDescendants p (M.childModel idx) (M.trans s idx)) :
      AllDescendants p M s

/-- Unfolding characterization of `AllDescendants`. -/
theorem allDescendants_iff (p : P) (M : KripkeModel.{u, v, w} P C) (s : M.World) :
    AllDescendants p M s ↔
      M.val p s ∧ ∀ idx : M.Child, AllDescendants p (M.childModel idx) (M.trans s idx) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Inductive zombie-cleanup predicate: `(M, s)` can horizontally reach a state `t` where every
child's tracked state satisfies `AllDescendants p`, and every child's current tracked state
recursively satisfies `EventuallyAllChildDescendants p`. -/
inductive EventuallyAllChildDescendants (p : P) :
    (M : KripkeModel.{u, v, w} P C) → M.World → Prop where
  /-- Construct an `EventuallyAllChildDescendants` instance from an eventual all-children-clean
  state in `M` and recursive satisfaction in every child model. -/
  | intro {M : KripkeModel.{u, v, w} P C} {s : M.World}
      (dia_all_children :
        ∃ t, M.rel s t ∧ ∀ idx : M.Child, AllDescendants p (M.childModel idx) (M.trans t idx))
      (child_eventually :
        ∀ idx : M.Child, EventuallyAllChildDescendants p (M.childModel idx) (M.trans s idx)) :
      EventuallyAllChildDescendants p M s

/-- Unfolding characterization of `EventuallyAllChildDescendants`. -/
theorem eventuallyAllChildDescendants_iff (p : P) (M : KripkeModel.{u, v, w} P C)
    (s : M.World) :
    EventuallyAllChildDescendants p M s ↔
      (∃ t, M.rel s t ∧
        ∀ idx : M.Child, AllDescendants p (M.childModel idx) (M.trans t idx)) ∧
      ∀ idx : M.Child, EventuallyAllChildDescendants p (M.childModel idx) (M.trans s idx) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Subformula $\xi Y.(p \land \forall z.\text{?}Y\text{?}z)$ expressing that the current process
and all of its descendants satisfy `p`. -/
def allDescendantsFormula (p : P) : Formula P C :=
  Formula.xi 1 ((Formula.prop p).and (Formula.all 2 (Formula.queryVar (Formula.fvar 1) 2)))

/-- `allDescendantsFormula p` is a well-formed $\mathrm{FOMC}$-sentence for every propositional
letter `p`. -/
theorem allDescendantsFormula_isSentence (p : P) :
    (allDescendantsFormula (P := P) (C := C) p).IsSentence :=
  isSentence_xi_of (by simp) (by simp)
    (isEvaluable_and (isEvaluable_prop p)
      (isEvaluable_all 2 (isEvaluable_queryVar 2 (by simp) (isEvaluable_fvar 1))))

private theorem eval_allDescendantsFormula (M : KripkeModel.{u, v, w} P C)
    (i : ModelEnv M) (j : FormulaEnv P C) (p : P) :
    eval M i j (allDescendantsFormula p) = {s | AllDescendants p M s} := by
  have main : ∀ (N : KripkeModel.{u, v, w} P C) (iN : ModelEnv N) (jN : FormulaEnv P C),
      eval N iN jN (allDescendantsFormula p) = {s | AllDescendants p N s} := by
    intro N
    induction N using wellFounded_childRel.induction with
    | h N ih =>
      intro iN jN
      simp only [allDescendantsFormula, eval_xi]
      set body : Formula P C :=
        (Formula.prop p).and (Formula.all 2 (Formula.queryVar (Formula.fvar 1) 2))
      have h0 : body.unguardedFVarCount = 0 := rfl
      ext s
      simp only [body, eval_and, eval_prop, eval_all, eval_queryVar_eq, updateModelEnv_self,
        Option.some.injEq, exists_eq_left', Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hp, hch⟩
        refine ⟨hp, fun idx ↦ ?_⟩
        have hidx := hch idx
        rw [eval_fvar_of_eq _ _ _ (updateFormulaEnv_self _ 1 body) h0] at hidx
        have hsub := ih (N.childModel idx) (childRel_childModel N idx) (emptyModelEnv _) jN
        rw [allDescendantsFormula, eval_xi] at hsub
        exact (Set.ext_iff.mp hsub (N.trans s idx)).mp hidx
      · rintro ⟨hp, hch⟩
        refine ⟨hp, fun idx ↦ ?_⟩
        rw [eval_fvar_of_eq _ _ _ (updateFormulaEnv_self _ 1 body) h0]
        have hsub := ih (N.childModel idx) (childRel_childModel N idx) (emptyModelEnv _) jN
        rw [allDescendantsFormula, eval_xi] at hsub
        exact (Set.ext_iff.mp hsub (N.trans s idx)).mpr (hch idx)
  exact main M i j

/-- Exact semantic characterization of `allDescendantsFormula p`: `(M, s)` satisfies
$\xi Y.(p \land \forall z.\text{?}Y\text{?}z)$ if and only if `AllDescendants p M s` holds. -/
theorem models_allDescendantsFormula_iff (M : KripkeModel.{u, v, w} P C) (s : M.World) (p : P) :
    Models M s (allDescendantsFormula p) ↔ AllDescendants p M s := by
  rw [models_def, eval_allDescendantsFormula]
  rfl

/-- Zombie-cleanup formula
$\xi X.(\Diamond\forall y.\text{?}\xi Y.(p \land \forall z.\text{?}Y\text{?}z)\text{?}y \land
\forall x.\text{?}X\text{?}x)$. -/
def zombieCleanupFormula (p : P) : Formula P C :=
  Formula.xi 0
    ((Formula.all 1 (Formula.queryVar (allDescendantsFormula p) 1)).dia.and
      (Formula.all 0 (Formula.queryVar (Formula.fvar 0) 0)))

/-- `zombieCleanupFormula p` is a well-formed $\mathrm{FOMC}$-sentence for every propositional
letter `p`. -/
theorem zombieCleanupFormula_isSentence (p : P) :
    (zombieCleanupFormula (P := P) (C := C) p).IsSentence := by
  have had := allDescendantsFormula_isSentence (P := P) (C := C) p
  exact isSentence_xi_of (by simp [Formula.dia_def, had.no_freeModelVars])
    (by simp [Formula.dia_def, allDescendantsFormula])
    (isEvaluable_and
      (isEvaluable_dia (isEvaluable_all 1
        (isEvaluable_queryVar 1 had.no_freeModelVars had.isEvaluable)))
      (isEvaluable_all 0 (isEvaluable_queryVar 0 (by simp) (isEvaluable_fvar 0))))

private theorem eval_zombieBody_iff (M : KripkeModel.{u, v, w} P C)
    (i : ModelEnv M) (j : FormulaEnv P C) (p : P) (s : M.World) :
    s ∈ eval M i (updateFormulaEnv j 0
        ((Formula.all 1 (Formula.queryVar (allDescendantsFormula p) 1)).dia.and
          (Formula.all 0 (Formula.queryVar (Formula.fvar 0) 0))))
        ((Formula.all 1 (Formula.queryVar (allDescendantsFormula p) 1)).dia.and
          (Formula.all 0 (Formula.queryVar (Formula.fvar 0) 0))) ↔
      (∃ t, M.rel s t ∧ ∀ idx : M.Child, AllDescendants p (M.childModel idx) (M.trans t idx)) ∧
      ∀ idx : M.Child, M.trans s idx ∈ eval (M.childModel idx) (emptyModelEnv _)
        (updateFormulaEnv (emptyFormulaEnv P C) 0
          ((Formula.all 1 (Formula.queryVar (allDescendantsFormula p) 1)).dia.and
            (Formula.all 0 (Formula.queryVar (Formula.fvar 0) 0))))
        ((Formula.all 1 (Formula.queryVar (allDescendantsFormula p) 1)).dia.and
          (Formula.all 0 (Formula.queryVar (Formula.fvar 0) 0))) := by
  set body : Formula P C :=
    (Formula.all 1 (Formula.queryVar (allDescendantsFormula p) 1)).dia.and
      (Formula.all 0 (Formula.queryVar (Formula.fvar 0) 0))
  have h0 : body.unguardedFVarCount = 0 := rfl
  conv_lhs =>
    simp only [body, eval_and, eval_dia, eval_all, eval_queryVar_eq, updateModelEnv_self,
      Option.some.injEq, exists_eq_left', eval_allDescendantsFormula,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ forall_congr' fun idx ↦ ?_
  change M.trans s idx ∈ eval (M.childModel idx) (emptyModelEnv _)
    (updateFormulaEnv j 0 body) (Formula.fvar 0) ↔ _
  rw [eval_fvar_of_eq _ _ _ (updateFormulaEnv_self _ 0 body) h0]
  have hcongr : ∀ (N : KripkeModel.{u, v, w} P C) (j₁ j₂ : FormulaEnv P C),
      j₁ 0 = some body → j₂ 0 = some body →
      eval N (emptyModelEnv N) j₁ body = eval N (emptyModelEnv N) j₂ body := by
    intro N j₁ j₂ hj₁ hj₂
    induction N using wellFounded_childRel.induction with
    | h N ihN =>
      simp only [body, eval_and, eval_dia, eval_all, eval_queryVar_eq, updateModelEnv_self,
        Option.some.injEq, exists_eq_left', eval_allDescendantsFormula]
      congr 1
      ext w
      simp only [Set.mem_ofPred_eq]
      refine forall_congr' fun idx' ↦ ?_
      rw [eval_fvar_of_eq _ _ _ hj₁ h0, eval_fvar_of_eq _ _ _ hj₂ h0]
      rw [ihN (N.childModel idx') (childRel_childModel N idx')]
  rw [hcongr (M.childModel idx) (updateFormulaEnv j 0 body)
    (updateFormulaEnv (emptyFormulaEnv P C) 0 body)
    (updateFormulaEnv_self _ 0 body) (updateFormulaEnv_self _ 0 body)]

/-- Exact semantic characterization of `zombieCleanupFormula p`: `(M, s)` satisfies
$\xi X.(\Diamond\forall y.\text{?}\xi Y.(p \land \forall z.\text{?}Y\text{?}z)\text{?}y \land
\forall x.\text{?}X\text{?}x)$ if and only if `EventuallyAllChildDescendants p M s` holds. -/
theorem models_zombieCleanupFormula_iff (M : KripkeModel.{u, v, w} P C)
    (s : M.World) (p : P) :
    Models M s (zombieCleanupFormula p) ↔ EventuallyAllChildDescendants p M s := by
  rw [models_def, zombieCleanupFormula, eval_xi]
  constructor
  · intro hs
    induction M using wellFounded_childRel.induction with
    | h M ih =>
      rw [eval_zombieBody_iff] at hs
      exact ⟨hs.1, fun idx ↦ ih (M.childModel idx) (childRel_childModel M idx)
        (M.trans s idx) (hs.2 idx)⟩
  · intro hz
    induction hz with
    | @intro M s hdia hchild ih =>
      rw [eval_zombieBody_iff]
      exact ⟨hdia, ih⟩

/-- Nontrivial three-level example model for `zombieCleanupFormula`: at world `0`, neither the
parent, child, nor grandchild satisfies `p`, while advancing `0 → 1` brings all child and
grandchild processes into state `1` where `p` holds. -/
@[reducible]
def zombieExampleModel : KripkeModel Unit Empty :=
  let grandchild : GenealogicalKripkeModel Unit Empty (Fin 2) :=
    .mk ⟨0⟩
      (Relation.ReflTransGen fun a b : Fin 2 ↦ a = 0 ∧ b = 1)
      (fun _ w ↦ w = 1)
      PEmpty PEmpty.elim (fun i ↦ PEmpty.elim i)
      (fun _ c ↦ Empty.elim c) (fun _ i ↦ PEmpty.elim i)
  let child : GenealogicalKripkeModel Unit Empty (Fin 2) :=
    .mk ⟨0⟩
      (Relation.ReflTransGen fun a b : Fin 2 ↦ a = 0 ∧ b = 1)
      (fun _ w ↦ w = 1)
      Unit (fun _ ↦ Fin 2) (fun _ ↦ grandchild)
      (fun _ c ↦ Empty.elim c) (fun s _ ↦ s)
  KripkeModel.mk'
    (World := Fin 2)
    ⟨0⟩
    (Relation.ReflTransGen fun a b : Fin 2 ↦ a = 0 ∧ b = 1)
    (fun _ _ ↦ False)
    Unit (fun _ ↦ Fin 2) (fun _ ↦ child)
    (fun _ c ↦ Empty.elim c) (fun s _ ↦ s)

/-- `zombieExampleModel` satisfies `EventuallyAllChildDescendants ()` at world `0`. -/
theorem eventuallyAllChildDescendants_zombieExampleModel :
    EventuallyAllChildDescendants () zombieExampleModel 0 := by
  refine .intro ⟨1, Relation.ReflTransGen.single ⟨rfl, rfl⟩, fun _ ↦
    .intro rfl fun _ ↦ .intro rfl fun i ↦ PEmpty.elim i⟩ fun _ ↦ ?_
  refine .intro ⟨1, Relation.ReflTransGen.single ⟨rfl, rfl⟩, fun _ ↦
    .intro rfl fun i ↦ PEmpty.elim i⟩ fun _ ↦ ?_
  exact .intro ⟨0, Relation.ReflTransGen.refl, fun i ↦ PEmpty.elim i⟩ fun i ↦ PEmpty.elim i

/-- World `0` of `zombieExampleModel` satisfies `zombieCleanupFormula ()`. -/
theorem models_zombieExampleModel : Models zombieExampleModel 0 (zombieCleanupFormula ()) :=
  (models_zombieCleanupFormula_iff zombieExampleModel 0 ()).mpr
    eventuallyAllChildDescendants_zombieExampleModel

end Papers.arxiv_2110_07689
