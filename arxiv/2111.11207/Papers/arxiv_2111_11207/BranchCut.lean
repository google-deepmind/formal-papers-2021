module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria-Florina Balcan, Siddharth Prasad,
   Tuomas Sandholm, Ellen Vitercik, "Improved Sample Complexity Bounds for Branch-and-Cut",
   arXiv:2111.11207 (v2), https://arxiv.org/abs/2111.11207. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BranchCut
public import PaperLib.Optimization.IntegerProgramming.ChvatalGomory
public import Papers.arxiv_2111_11207.JeroslowBranching
public import Papers.arxiv_2111_11207.TreeSearch

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Branch-and-Cut Node Geometry and Branching Instantiations for Integer Programming

Formalization under standard Lean axioms of Sections 4.0, 4.1.1, and 4.1.2 (lines 190–220) of
Balcan, Prasad, Sandholm, and Vitercik, *Improved Sample Complexity Bounds for Branch-and-Cut*
(`arXiv:2111.11207v2`); Chvátal–Gomory cutting-plane waves (Section 4.2) and simultaneous
multi-action branch-and-cut (Section 4.3) continue in `CuttingPlanes.lean`:

- **Canonical integer-programming node geometry and fathoming (Section 4.0)**: `IPConstraint`,
  `BCNode`, `BCNode.halfspace`, `BCNode.polyhedron`, `BCNode.isRationalPolyhedron_polyhedron`,
  `BCNode.ofMatrix`, `BCNode.addConstraint`, `BCNode.addConstraints`, `BCNode.feasibleIntPoints`,
  `BCNode.feasibleMixedIntPoints`, `BCNode.cgClosure_halfspace_inter_intPoints`,
  `BCNode.isIntegerCutOperator_preserves_feasibleIntPoints`, `TreePath.curr`, `nodeLPOptimum`,
  `bcLPRelaxationFathom`, and `bcLPRelaxationFathom_eq_true_iff`.
- **Section 4.1.1 (Multivariable branching)**: `MultivarBranch`, `MultivarBranch.leftConstraint`,
  `MultivarBranch.rightConstraint`, `MultivarBranch.partition_intPoints`, `multivarBranchEngine`,
  `multivarBranchEngine_spec` (action-set bound `≤ 2 ^ n`), `jeroslowBCNode`, and
  `jeroslow_multivarEngine_three_nodes` linking to `jeroslow_theorem41_repaired`.
- **Section 4.1.2 (General and GMI split disjunctions)**: `IPDisjunction`,
  `IPDisjunction.partition_intPoints`, `boundedDisjunctions`, `card_boundedDisjunctions_le`
  (`≤ (2 * C + 1) ^ (n + 1)`), `disjunctionBranchEngine`, `disjunctionBranchEngine_spec`,
  `gmiSplitDisjunction`, `gmiSplitDisjunction_cuts_fractional`,
  `gmiCut_valid_on_gmiSplitDisjunction`, `gmiTableauDisjunctions`,
  `card_gmiTableauDisjunctions_le` (`≤ m`), `gmiBranchEngine`, and `gmiBranchEngine_spec`.

## Source correspondence

- `arxiv.tex`, Section 4 (lines 190–193): `BCNode`,
  `BCNode.polyhedron`, `BCNode.ofMatrix`, `nodeLPOptimum`, `bcLPRelaxationFathom`,
  `bcLPRelaxationFathom_eq_true_iff`.
- Section 4.1.1 (lines 200–213): `MultivarBranch`, `MultivarBranch.partition_intPoints`,
  `multivarBranchEngine`, `multivarBranchEngine_spec`, `jeroslowBCNode`,
  `jeroslow_multivarEngine_three_nodes`.
- Section 4.1.2 (lines 215–220): `IPDisjunction`, `IPDisjunction.partition_intPoints`,
  `boundedDisjunctions`, `card_boundedDisjunctions_le`, `disjunctionBranchEngine`,
  `disjunctionBranchEngine_spec`, `gmiSplitDisjunction`, `gmiSplitDisjunction_cuts_fractional`,
  `gmiCut_valid_on_gmiSplitDisjunction`, `gmiTableauDisjunctions`, `gmiBranchEngine`,
  `gmiBranchEngine_spec`.

## Formalization Notes

See `JeroslowBranching.lean` for the repaired statement and counterexample of Theorem 4.1
(Section 4.1.1). All definitions and results in Section 4.1.2 match the manuscript statements.
-/

public section

namespace Papers.arxiv_2111_11207

open Function ProbabilityTheory Set
open scoped BigOperators Matrix

/-! ### 1. Canonical Integer Programming Carriers and Node Geometry -/

/-- A single integer linear inequality constraint `normal ⬝ᵥ x ≤ rhs` in `ℝ^n`. -/
@[ext] structure IPConstraint (n : ℕ) where
  /-- Integer normal vector of the half-space constraint. -/ normal : Fin n → ℤ
  /-- Integer right-hand side bound. -/ rhs : ℤ
  deriving DecidableEq

namespace IPConstraint

/-- Flattens an `IPConstraint n` to `rhs :: List.ofFn normal` for lexicographic ordering. -/
def toList {n : ℕ} (c : IPConstraint n) : List ℤ := c.rhs :: List.ofFn c.normal

lemma toList_def {n : ℕ} (c : IPConstraint n) :
    c.toList = c.rhs :: List.ofFn c.normal := by cases c; rw [toList]

lemma toList_injective {n : ℕ} : Function.Injective (toList (n := n)) := by
  intro a b h
  simp only [toList_def, List.cons.injEq] at h
  exact IPConstraint.ext (List.ofFn_injective h.2) h.1

/-- Real closed half-space `{x : Fin n → ℝ | c.normal ⬝ᵥ x ≤ c.rhs}`. -/
def halfspace {n : ℕ} (c : IPConstraint n) : Set (Fin n → ℝ) :=
  {x | (fun j ↦ (c.normal j : ℝ)) ⬝ᵥ x ≤ (c.rhs : ℝ)}

lemma halfspace_def {n : ℕ} (c : IPConstraint n) :
    c.halfspace = {x | (fun j ↦ (c.normal j : ℝ)) ⬝ᵥ x ≤ (c.rhs : ℝ)} := by
  cases c; rw [halfspace]

@[simp, grind =] theorem mem_halfspace_iff {n : ℕ} {c : IPConstraint n} {x : Fin n → ℝ} :
    x ∈ c.halfspace ↔ (fun j ↦ (c.normal j : ℝ)) ⬝ᵥ x ≤ (c.rhs : ℝ) := by
  rw [halfspace_def]; rfl

/-- Lexicographic linear order on `IPConstraint n` induced by `toList`. -/
noncomputable instance instLinearOrder {n : ℕ} : LinearOrder (IPConstraint n) :=
  let inst := LinearOrder.lift' (toList (n := n)) toList_injective
  { inst with
    toDecidableEq := inferInstance
    compare := fun a b ↦
      @compareOfLessAndEq (IPConstraint n) a b inst.toLT (inst.toDecidableLT a b) inferInstance
    compare_eq_compareOfLessAndEq := fun _ _ ↦ rfl }

end IPConstraint

/-- A branch-and-cut node representing an integer program
`max { obj ⬝ᵥ x : A x ≤ b, x ≥ 0, x ∈ ℤ^n }` via its objective and constraint list. -/
@[ext] structure BCNode (n : ℕ) where
  /-- Linear objective vector `c ∈ ℝ^n`. -/ obj : Fin n → ℝ
  /-- Finite list of integer linear inequality constraints along the search path. -/
  constraints : List (IPConstraint n)

private lemma neg_cast_dotProduct {n : ℕ} (v : Fin n → ℤ) (x : Fin n → ℝ) :
    (fun j ↦ ((-v) j : ℝ)) ⬝ᵥ x = -((fun j ↦ (v j : ℝ)) ⬝ᵥ x) := by
  simp [dotProduct]

namespace BCNode

private lemma encodeConstraintReal_injective {n : ℕ} :
    Function.Injective (fun c : IPConstraint n ↦
      (c.rhs : ℝ) :: List.ofFn fun j ↦ (c.normal j : ℝ)) := by
  intro a b h
  simp only [List.cons.injEq] at h
  exact IPConstraint.ext
    (funext fun j ↦ Int.cast_injective (congrFun (List.ofFn_injective h.2) j))
    (Int.cast_injective h.1)

private lemma flatMap_encodeConstraintReal_injective {n : ℕ} :
    Function.Injective (fun cs : List (IPConstraint n) ↦
      cs.flatMap fun c ↦ (c.rhs : ℝ) :: List.ofFn fun j ↦ (c.normal j : ℝ)) := by
  intro cs₁
  induction cs₁ with
  | nil =>
    intro cs₂ h
    cases cs₂ with
    | nil => rfl
    | cons d ds =>
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      have hlen := congr_arg List.length h
      simp at hlen
  | cons c cs ih =>
    intro cs₂ h
    cases cs₂ with
    | nil =>
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      have hlen := congr_arg List.length h
      simp at hlen
    | cons d ds =>
      simp only [List.flatMap_cons] at h
      have hlen : ((c.rhs : ℝ) :: List.ofFn fun j ↦ (c.normal j : ℝ)).length =
          ((d.rhs : ℝ) :: List.ofFn fun j ↦ (d.normal j : ℝ)).length := by
        simp
      obtain ⟨hcd, htail⟩ := List.append_inj h hlen
      rw [encodeConstraintReal_injective hcd, ih htail]

/-- Canonical injective encoding of a `BCNode n` into `List ℝ`. -/
def toList {n : ℕ} (node : BCNode n) : List ℝ :=
  List.ofFn node.obj ++
    node.constraints.flatMap fun c ↦ (c.rhs : ℝ) :: List.ofFn fun j ↦ (c.normal j : ℝ)

lemma toList_def {n : ℕ} (node : BCNode n) :
    node.toList = List.ofFn node.obj ++
      node.constraints.flatMap fun c ↦ (c.rhs : ℝ) :: List.ofFn fun j ↦ (c.normal j : ℝ) := by
  cases node; rw [toList]

lemma toList_injective {n : ℕ} : Function.Injective (toList (n := n)) := by
  intro a b h
  simp only [toList_def] at h
  have hlen : (List.ofFn a.obj).length = (List.ofFn b.obj).length := by simp
  obtain ⟨hobj, hcs⟩ := List.append_inj h hlen
  exact BCNode.ext (List.ofFn_injective hobj) (flatMap_encodeConstraintReal_injective hcs)

/-- Lexicographic linear order on `BCNode n` induced by `toList`. -/
noncomputable instance instLinearOrder {n : ℕ} : LinearOrder (BCNode n) :=
  LinearOrder.lift' (toList (n := n)) toList_injective

/-- Integer constraint matrix `A : Matrix (Fin node.constraints.length) (Fin n) ℤ`. -/
def matrix {n : ℕ} (node : BCNode n) : Matrix (Fin node.constraints.length) (Fin n) ℤ :=
  Matrix.of fun i j ↦ (node.constraints[i]).normal j

lemma matrix_def {n : ℕ} (node : BCNode n) :
    node.matrix = Matrix.of fun i j ↦ (node.constraints[i]).normal j := by
  cases node; rw [matrix]

@[simp, grind =] theorem matrix_apply {n : ℕ} (node : BCNode n)
    (i : Fin node.constraints.length) (j : Fin n) :
    node.matrix i j = (node.constraints[i]).normal j := by rw [matrix_def, Matrix.of_apply]

/-- Integer right-hand side vector `b : Fin node.constraints.length → ℤ`. -/
def rhsVec {n : ℕ} (node : BCNode n) : Fin node.constraints.length → ℤ :=
  fun i ↦ (node.constraints[i]).rhs

lemma rhsVec_def {n : ℕ} (node : BCNode n) :
    node.rhsVec = fun i ↦ (node.constraints[i]).rhs := by
  cases node; unfold rhsVec; rfl

@[simp, grind =] theorem rhsVec_apply {n : ℕ} (node : BCNode n)
    (i : Fin node.constraints.length) :
    node.rhsVec i = (node.constraints[i]).rhs := by unfold rhsVec; rfl

/-- Half-space polyhedron `{x : Fin n → ℝ | A_ℝ *ᵥ x ≤ b_ℝ}` defined by `node.constraints`. -/
def halfspace {n : ℕ} (node : BCNode n) : Set (Fin n → ℝ) :=
  (node.matrix.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (node.rhsVec i : ℝ))

lemma halfspace_def {n : ℕ} (node : BCNode n) :
    node.halfspace =
      (node.matrix.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun i ↦ (node.rhsVec i : ℝ)) := by cases node; rw [halfspace]

theorem mem_halfspace_iff {n : ℕ} {node : BCNode n} {x : Fin n → ℝ} :
    x ∈ node.halfspace ↔
      ∀ c ∈ node.constraints, (fun j ↦ (c.normal j : ℝ)) ⬝ᵥ x ≤ (c.rhs : ℝ) := by
  rw [halfspace_def, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  constructor
  · intro h c hc
    obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp hc
    have hci := h ⟨i, hi.1⟩
    simpa [Matrix.mulVec, dotProduct, matrix_apply, rhsVec_apply, hi.2] using hci
  · intro h i
    have hci := h node.constraints[i] (List.getElem_mem _)
    simpa [Matrix.mulVec, dotProduct, matrix_apply, rhsVec_apply] using hci

/-- LP relaxation polyhedron `{x : Fin n → ℝ | A_ℝ *ᵥ x ≤ b_ℝ ∧ 0 ≤ x}` of `node`. -/
def polyhedron {n : ℕ} (node : BCNode n) : Set (Fin n → ℝ) :=
  node.halfspace ∩ {x | ∀ j, 0 ≤ x j}

lemma polyhedron_def {n : ℕ} (node : BCNode n) :
    node.polyhedron = node.halfspace ∩ {x | ∀ j, 0 ≤ x j} := by
  cases node; rw [polyhedron]

@[grind =] theorem mem_polyhedron_iff {n : ℕ} {node : BCNode n} {x : Fin n → ℝ} :
    x ∈ node.polyhedron ↔ x ∈ node.halfspace ∧ ∀ j, 0 ≤ x j := by rw [polyhedron_def]; rfl

/-- Every `node.halfspace` is a rational polyhedron for `Pi.isIntegralLatticeInt (Fin n)`. -/
theorem isRationalPolyhedron_halfspace {n : ℕ} (node : BCNode n) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) node.halfspace := by
  rw [halfspace_def]
  exact isRationalPolyhedron_int_halfspacePolyhedron node.matrix node.rhsVec

/-- Every `node.polyhedron` is a rational polyhedron for `Pi.isIntegralLatticeInt (Fin n)`. -/
theorem isRationalPolyhedron_polyhedron {n : ℕ} (node : BCNode n) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) node.polyhedron := by
  have hnonneg : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n))
      {x : Fin n → ℝ | ∀ j, 0 ≤ x j} := by
    have heq : {x : Fin n → ℝ | ∀ j, 0 ≤ x j} =
        ((-1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
          (fun _ ↦ ((0 : ℤ) : ℝ)) := by
      ext x
      simp [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct,
        Matrix.one_apply]
    rw [heq]
    exact isRationalPolyhedron_int_halfspacePolyhedron (-1) 0
  rw [polyhedron_def]
  exact node.isRationalPolyhedron_halfspace.inter hnonneg

/-- Constructs a `BCNode n` from an objective `c`, integer matrix `A`, and integer vector `b`. -/
def ofMatrix {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    BCNode n where
  obj := c
  constraints := List.ofFn fun i : Fin m ↦ ⟨A i, b i⟩

lemma ofMatrix_def {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    ofMatrix c A b = ⟨c, List.ofFn fun i : Fin m ↦ ⟨A i, b i⟩⟩ := by rw [ofMatrix]

@[simp, grind =] theorem ofMatrix_obj {m n : ℕ} (c : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : (ofMatrix c A b).obj = c := by
  rw [ofMatrix_def]

@[simp, grind =] theorem ofMatrix_constraints_length {m n : ℕ} (c : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    (ofMatrix c A b).constraints.length = m := by simp [ofMatrix_def]

theorem ofMatrix_halfspace {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) :
    (ofMatrix c A b).halfspace =
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) := by
  ext x
  rw [mem_halfspace_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  simp only [ofMatrix_def, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun i ↦ ?_
  simp [Matrix.mulVec, dotProduct]

/-- Appends a single integer linear constraint to `node`. -/
def addConstraint {n : ℕ} (node : BCNode n) (con : IPConstraint n) : BCNode n where
  obj := node.obj
  constraints := node.constraints ++ [con]

lemma addConstraint_def {n : ℕ} (node : BCNode n) (con : IPConstraint n) :
    node.addConstraint con = ⟨node.obj, node.constraints ++ [con]⟩ := by
  cases node; cases con; rw [addConstraint]

@[simp, grind =] theorem addConstraint_obj {n : ℕ} (node : BCNode n) (con : IPConstraint n) :
    (node.addConstraint con).obj = node.obj := by rw [addConstraint_def]

@[simp, grind =] theorem addConstraint_constraints {n : ℕ} (node : BCNode n)
    (con : IPConstraint n) :
    (node.addConstraint con).constraints = node.constraints ++ [con] := by rw [addConstraint_def]

theorem addConstraint_constraints_length {n : ℕ} (node : BCNode n)
    (con : IPConstraint n) :
    (node.addConstraint con).constraints.length = node.constraints.length + 1 := by
  simp [addConstraint_def node con]

@[simp, grind =] theorem halfspace_addConstraint {n : ℕ} (node : BCNode n)
    (con : IPConstraint n) :
    (node.addConstraint con).halfspace = node.halfspace ∩ con.halfspace := by
  ext x
  simp only [mem_halfspace_iff, addConstraint_def, List.mem_append, List.mem_singleton,
    Set.mem_inter_iff, IPConstraint.mem_halfspace_iff]
  exact ⟨fun h ↦ ⟨fun c hc ↦ h c (Or.inl hc), h con (Or.inr rfl)⟩,
    fun ⟨h1, h2⟩ c hc ↦ hc.elim (h1 c) (fun h ↦ h ▸ h2)⟩

@[simp, grind =] theorem polyhedron_addConstraint {n : ℕ} (node : BCNode n)
    (con : IPConstraint n) :
    (node.addConstraint con).polyhedron = node.polyhedron ∩ con.halfspace := by
  ext x
  simp only [polyhedron_def, halfspace_addConstraint, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- Appends a finite list of integer linear constraints to `node`. -/
def addConstraints {n : ℕ} (node : BCNode n) (cs : List (IPConstraint n)) : BCNode n where
  obj := node.obj
  constraints := node.constraints ++ cs

lemma addConstraints_def {n : ℕ} (node : BCNode n) (cs : List (IPConstraint n)) :
    node.addConstraints cs = ⟨node.obj, node.constraints ++ cs⟩ := by
  cases node; rw [addConstraints]

@[simp, grind =] theorem addConstraints_obj {n : ℕ} (node : BCNode n)
    (cs : List (IPConstraint n)) :
    (node.addConstraints cs).obj = node.obj := by rw [addConstraints_def]

@[simp, grind =] theorem addConstraints_constraints {n : ℕ} (node : BCNode n)
    (cs : List (IPConstraint n)) :
    (node.addConstraints cs).constraints = node.constraints ++ cs := by rw [addConstraints_def]

@[simp, grind =] theorem addConstraints_nil {n : ℕ} (node : BCNode n) :
    node.addConstraints [] = node := by
  ext <;> simp [addConstraints_def]

theorem addConstraints_cons {n : ℕ} (node : BCNode n) (c : IPConstraint n)
    (cs : List (IPConstraint n)) :
    node.addConstraints (c :: cs) = (node.addConstraint c).addConstraints cs := by
  ext <;> simp [addConstraints_def node, addConstraint_def node c, List.append_assoc]

theorem addConstraints_constraints_length {n : ℕ} (node : BCNode n)
    (cs : List (IPConstraint n)) :
    (node.addConstraints cs).constraints.length = node.constraints.length + cs.length := by
  simp [addConstraints_def node cs]

theorem polyhedron_addConstraints {n : ℕ} (node : BCNode n) (cs : List (IPConstraint n)) :
    (node.addConstraints cs).polyhedron =
      node.polyhedron ∩ ⋂ c ∈ cs, c.halfspace := by
  ext x
  simp only [polyhedron_def, mem_halfspace_iff, addConstraints_def, List.mem_append,
    Set.mem_inter_iff, Set.mem_iInter, IPConstraint.mem_halfspace_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun c hc ↦ h1 c (Or.inl hc), h2⟩, fun c hc ↦ h1 c (Or.inr hc)⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨fun c hc ↦ hc.elim (h1 c) (h3 c), h2⟩⟩

/-- Integer feasible set `node.polyhedron ∩ intPoints (Fin n)`. -/
def feasibleIntPoints {n : ℕ} (node : BCNode n) : Set (Fin n → ℝ) :=
  node.polyhedron ∩ intPoints (Fin n)

lemma feasibleIntPoints_def {n : ℕ} (node : BCNode n) :
    node.feasibleIntPoints = node.polyhedron ∩ intPoints (Fin n) := by
  cases node; rw [feasibleIntPoints]

@[grind =] theorem mem_feasibleIntPoints_iff {n : ℕ} {node : BCNode n} {x : Fin n → ℝ} :
    x ∈ node.feasibleIntPoints ↔ x ∈ node.polyhedron ∧ x ∈ intPoints (Fin n) := by
  rw [feasibleIntPoints_def]; rfl

theorem feasibleIntPoints_addConstraint {n : ℕ} (node : BCNode n) (con : IPConstraint n) :
    (node.addConstraint con).feasibleIntPoints = node.feasibleIntPoints ∩ con.halfspace := by
  ext x
  simp only [mem_feasibleIntPoints_iff, polyhedron_addConstraint node con, Set.mem_inter_iff]
  tauto

/-- Mixed-integer feasible set `node.polyhedron ∩ mixedIntPoints I`. -/
def feasibleMixedIntPoints {n : ℕ} (I : Set (Fin n)) (node : BCNode n) : Set (Fin n → ℝ) :=
  node.polyhedron ∩ mixedIntPoints I

lemma feasibleMixedIntPoints_def {n : ℕ} (I : Set (Fin n)) (node : BCNode n) :
    node.feasibleMixedIntPoints I = node.polyhedron ∩ mixedIntPoints I := by
  cases node; rw [feasibleMixedIntPoints]

/-- The Chvátal–Gomory closure `Matrix.cgClosure` of `node.halfspace` preserves the node's
integer feasible points. -/
theorem cgClosure_halfspace_inter_intPoints {n : ℕ} (node : BCNode n) :
    node.matrix.cgClosure node.rhsVec ∩ {x | ∀ j, 0 ≤ x j} ∩ intPoints (Fin n) =
      node.feasibleIntPoints := by
  rw [Matrix.cgClosure_eq_elemCGClosure, ← halfspace_def node, Set.inter_right_comm,
    elemCGClosure_inter_intPoints, feasibleIntPoints_def node, polyhedron_def node,
    Set.inter_right_comm]

/-- Any `IsIntegerCutOperator` applied to `node.polyhedron` preserves `node.feasibleIntPoints`. -/
theorem isIntegerCutOperator_preserves_feasibleIntPoints {n : ℕ}
    {cut : Set (Fin n → ℝ) → Set (Fin n → ℝ)} (hcut : IsIntegerCutOperator cut)
    (node : BCNode n) :
    cut node.polyhedron ∩ intPoints (Fin n) = node.feasibleIntPoints :=
  (hcut node.polyhedron node.isRationalPolyhedron_polyhedron).2.2

end BCNode

/-- The current node state stored at the end of a rooted path `u : TreePath Q`. -/
def TreePath.curr {Q : Type*} (u : TreePath Q) : Q := u.steps.getLastD u.root

lemma TreePath.curr_def {Q : Type*} (u : TreePath Q) :
    u.curr = u.steps.getLastD u.root := by cases u; rw [TreePath.curr]

@[simp, grind =] theorem TreePath.curr_rootOnly {Q : Type*} (q : Q) :
    (TreePath.rootOnly q).curr = q := by rw [TreePath.curr_def]; rfl

@[simp, grind =] theorem TreePath.curr_snoc {Q : Type*} (u : TreePath Q) (q : Q) :
    (u.snoc q).curr = q := by
  simp [TreePath.curr_def, TreePath.snoc_def, List.getLastD_eq_getLast?]

/-! ### 2. Section 4.1.1: Multivariable Branching and Jeroslow's Theorem 4.1 -/

/-- A multivariable branching action specified by a subset `vars ⊆ Fin n` (`2^[n]`). -/
@[ext] structure MultivarBranch (n : ℕ) where
  /-- Subset of integer variables branched on simultaneously. -/ vars : Finset (Fin n)
  deriving DecidableEq

namespace MultivarBranch

/-- Bijection between `MultivarBranch n` and Boolean indicator vectors `Fin n → Bool`. -/
def equivFunBool (n : ℕ) : MultivarBranch n ≃ (Fin n → Bool) where
  toFun S i := decide (i ∈ S.vars)
  invFun f := ⟨Finset.univ.filter fun i ↦ f i = true⟩
  left_inv S := by
    ext i
    simp
  right_inv f := by
    funext i
    cases h : f i <;> simp [h]

instance instFintype (n : ℕ) : Fintype (MultivarBranch n) :=
  Fintype.ofEquiv (Fin n → Bool) (equivFunBool n).symm

@[simp] theorem card_eq_two_pow (n : ℕ) : Fintype.card (MultivarBranch n) = 2 ^ n := by
  rw [Fintype.card_congr (equivFunBool n), Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Lexicographic linear order on `MultivarBranch n` via `List.ofFn (equivFunBool n S)`. -/
noncomputable instance instLinearOrder (n : ℕ) : LinearOrder (MultivarBranch n) :=
  let toBools : MultivarBranch n → List Bool := fun S ↦ List.ofFn (equivFunBool n S)
  have hinj : Function.Injective toBools := fun _ _ h ↦
    (equivFunBool n).injective (List.ofFn_injective h)
  let inst := LinearOrder.lift' toBools hinj
  { inst with
    toDecidableEq := inferInstance
    compare := fun a b ↦
      @compareOfLessAndEq (MultivarBranch n) a b inst.toLT (inst.toDecidableLT a b) inferInstance
    compare_eq_compareOfLessAndEq := fun _ _ ↦ rfl }

/-- Indicator vector `1_S : Fin n → ℤ` for a variable subset `S : MultivarBranch n`. -/
def indicatorInt {n : ℕ} (S : MultivarBranch n) : Fin n → ℤ :=
  fun i ↦ if i ∈ S.vars then 1 else 0

lemma indicatorInt_def {n : ℕ} (S : MultivarBranch n) :
    S.indicatorInt = fun i ↦ if i ∈ S.vars then 1 else 0 := by unfold indicatorInt; rfl

@[simp] theorem dotProduct_indicatorInt_real {n : ℕ} (S : MultivarBranch n) (x : Fin n → ℝ) :
    (fun j ↦ (S.indicatorInt j : ℝ)) ⬝ᵥ x = ∑ j ∈ S.vars, x j := by
  simp only [dotProduct, indicatorInt_def, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul,
    one_mul, zero_mul]
  rw [← Finset.sum_filter (p := fun j ↦ j ∈ S.vars)]
  congr 1
  ext j
  simp

/-- Left multivariable branching constraint `∑_{i ∈ S} x_i ≤ ⌊s⌋`. -/
noncomputable def leftConstraint {n : ℕ} (S : MultivarBranch n) (s : ℝ) : IPConstraint n where
  normal := S.indicatorInt
  rhs := ⌊s⌋

/-- Right multivariable branching constraint `∑_{i ∈ S} x_i ≥ ⌈s⌉` written as
`-∑_{i ∈ S} x_i ≤ -⌈s⌉`. -/
noncomputable def rightConstraint {n : ℕ} (S : MultivarBranch n) (s : ℝ) : IPConstraint n where
  normal := -S.indicatorInt
  rhs := -⌈s⌉

lemma leftConstraint_def {n : ℕ} (S : MultivarBranch n) (s : ℝ) :
    S.leftConstraint s = ⟨S.indicatorInt, ⌊s⌋⟩ := by rw [leftConstraint]

lemma rightConstraint_def {n : ℕ} (S : MultivarBranch n) (s : ℝ) :
    S.rightConstraint s = ⟨-S.indicatorInt, -⌈s⌉⟩ := by rw [rightConstraint]

/-- Valid partition of `P ∩ intPoints (Fin n)` under multivariable branching on `S` at `s`; the
two branches are disjoint on `intPoints (Fin n)` whenever `s ∉ ℤ`. -/
theorem partition_intPoints {n : ℕ} (P : Set (Fin n → ℝ)) (S : MultivarBranch n) (s : ℝ) :
    (P ∩ (S.leftConstraint s).halfspace ∩ intPoints (Fin n)) ∪
      (P ∩ (S.rightConstraint s).halfspace ∩ intPoints (Fin n)) = P ∩ intPoints (Fin n) ∧
    ((¬ ∃ z : ℤ, (z : ℝ) = s) →
      Disjoint (P ∩ (S.leftConstraint s).halfspace ∩ intPoints (Fin n))
        (P ∩ (S.rightConstraint s).halfspace ∩ intPoints (Fin n))) := by
  have hneg_dot : ∀ x : Fin n → ℝ,
      (fun j ↦ ((-S.indicatorInt) j : ℝ)) ⬝ᵥ x = -∑ j ∈ S.vars, x j := fun x ↦ by
    rw [neg_cast_dotProduct, dotProduct_indicatorInt_real]
  constructor
  · refine Set.Subset.antisymm (Set.union_subset
      (fun _ hx ↦ ⟨hx.1.1, hx.2⟩) (fun _ hx ↦ ⟨hx.1.1, hx.2⟩)) fun x ⟨hxP, hxInt⟩ ↦ ?_
    choose z hz using mem_intPoints_iff.mp hxInt
    have hsumZ : ∑ j ∈ S.vars, x j = ((∑ j ∈ S.vars, z j : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ (hz j).symm
    rcases le_or_gt (∑ j ∈ S.vars, z j) ⌊s⌋ with hle | hgt
    · left
      refine ⟨⟨hxP, ?_⟩, hxInt⟩
      rw [IPConstraint.mem_halfspace_iff, leftConstraint_def]
      dsimp only
      rw [dotProduct_indicatorInt_real, hsumZ]
      exact Int.cast_le.mpr hle
    · right
      refine ⟨⟨hxP, ?_⟩, hxInt⟩
      rw [IPConstraint.mem_halfspace_iff, rightConstraint_def]
      dsimp only
      rw [hneg_dot, hsumZ, Int.cast_neg]
      have hceil : ⌈s⌉ ≤ ⌊s⌋ + 1 := Int.ceil_le_floor_add_one s
      exact neg_le_neg (Int.cast_le.mpr (by omega))
  · intro hs
    rw [Set.disjoint_left]
    rintro x ⟨⟨_, hxL⟩, _⟩ ⟨⟨_, hxR⟩, _⟩
    rw [IPConstraint.mem_halfspace_iff, leftConstraint_def] at hxL
    dsimp only at hxL
    rw [dotProduct_indicatorInt_real] at hxL
    rw [IPConstraint.mem_halfspace_iff, rightConstraint_def] at hxR
    dsimp only at hxR
    rw [hneg_dot, Int.cast_neg, neg_le_neg_iff] at hxR
    have hceil : ⌈s⌉ = ⌊s⌋ + 1 := (Int.ceil_eq_floor_add_one_iff_notMem s).mpr
      fun ⟨z, hz⟩ ↦ hs ⟨z, hz⟩
    rw [hceil] at hxR
    push_cast at hxR
    linarith

end MultivarBranch

/-- Canonical LP relaxation maximizer of `node.obj ⬝ᵥ ·` on `node.polyhedron` (defaulting to
`0` when no maximizer exists). -/
noncomputable def nodeLPOptimum {n : ℕ} (node : BCNode n) : Fin n → ℝ :=
  let _ := Classical.propDecidable
  if h : ∃ x ∈ node.polyhedron, IsMaxOn (fun y ↦ node.obj ⬝ᵥ y) node.polyhedron x then
    Classical.choose h
  else 0

lemma nodeLPOptimum_def {n : ℕ} (node : BCNode n) :
    nodeLPOptimum node =
      let _ := Classical.propDecidable
      if h : ∃ x ∈ node.polyhedron, IsMaxOn (fun y ↦ node.obj ⬝ᵥ y) node.polyhedron x then
        Classical.choose h
      else 0 := by rw [nodeLPOptimum]

theorem nodeLPOptimum_spec {n : ℕ} {node : BCNode n}
    (h : ∃ x ∈ node.polyhedron, IsMaxOn (fun y ↦ node.obj ⬝ᵥ y) node.polyhedron x) :
    nodeLPOptimum node ∈ node.polyhedron ∧
      IsMaxOn (fun y ↦ node.obj ⬝ᵥ y) node.polyhedron (nodeLPOptimum node) := by
  rw [nodeLPOptimum_def, dite_eq_left_of_eq_true (h := eq_true h)]
  exact Classical.choose_spec h

/-- Standard branch-and-cut fathoming rule on `BCNode n` (`arxiv.tex` line 192): fathoms at `u`
when `u.curr.polyhedron` is empty, its LP optimum is integral, or its LP optimum is bounded above
by an integral LP-relaxation optimum already found at a fathomed node `v ∈ T.fathomed`. -/
noncomputable def bcLPRelaxationFathom {n : ℕ} {A : Type*} :
    PartialTree (BCNode n) → TreePath (BCNode n) → Option A → Bool :=
  let _ := Classical.propDecidable
  fun T u _ ↦
    decide (¬ u.curr.polyhedron.Nonempty ∨
      (∃ x ∈ u.curr.polyhedron, IsMaxOn (fun y ↦ u.curr.obj ⬝ᵥ y) u.curr.polyhedron x ∧
        x ∈ intPoints (Fin n)) ∨
      (∃ v ∈ T.fathomed, ∃ z ∈ v.curr.polyhedron,
        IsMaxOn (fun y ↦ v.curr.obj ⬝ᵥ y) v.curr.polyhedron z ∧ z ∈ intPoints (Fin n) ∧
        ∀ y ∈ u.curr.polyhedron, u.curr.obj ⬝ᵥ y ≤ v.curr.obj ⬝ᵥ z))

lemma bcLPRelaxationFathom_def {n : ℕ} {A : Type*}
    (T : PartialTree (BCNode n)) (u : TreePath (BCNode n)) (oa : Option A) :
    bcLPRelaxationFathom T u oa =
      let _ := Classical.propDecidable
      decide (¬ u.curr.polyhedron.Nonempty ∨
        (∃ x ∈ u.curr.polyhedron, IsMaxOn (fun y ↦ u.curr.obj ⬝ᵥ y) u.curr.polyhedron x ∧
          x ∈ intPoints (Fin n)) ∨
        (∃ v ∈ T.fathomed, ∃ z ∈ v.curr.polyhedron,
          IsMaxOn (fun y ↦ v.curr.obj ⬝ᵥ y) v.curr.polyhedron z ∧ z ∈ intPoints (Fin n) ∧
          ∀ y ∈ u.curr.polyhedron, u.curr.obj ⬝ᵥ y ≤ v.curr.obj ⬝ᵥ z)) := by
  rw [bcLPRelaxationFathom]

/-- Exact characterization of the three branch-and-cut fathoming conditions (`arxiv.tex` line 192):
LP infeasibility, LP integrality, or dominance by an integral LP-relaxation optimum found at a
fathomed node in `T.fathomed`. -/
@[grind =] theorem bcLPRelaxationFathom_eq_true_iff {n : ℕ} {A : Type*}
    (T : PartialTree (BCNode n)) (u : TreePath (BCNode n)) (oa : Option A) :
    bcLPRelaxationFathom T u oa = true ↔
      ¬ u.curr.polyhedron.Nonempty ∨
        (∃ x ∈ u.curr.polyhedron, IsMaxOn (fun y ↦ u.curr.obj ⬝ᵥ y) u.curr.polyhedron x ∧
          x ∈ intPoints (Fin n)) ∨
        (∃ v ∈ T.fathomed, ∃ z ∈ v.curr.polyhedron,
          IsMaxOn (fun y ↦ v.curr.obj ⬝ᵥ y) v.curr.polyhedron z ∧ z ∈ intPoints (Fin n) ∧
          ∀ y ∈ u.curr.polyhedron, u.curr.obj ⬝ᵥ y ≤ v.curr.obj ⬝ᵥ z) := by
  let _ := Classical.propDecidable
  rw [bcLPRelaxationFathom_def]
  dsimp only
  exact decide_eq_true_iff

/-- Single-action multivariable branching B&C engine (`actions ⊆ 2^[n]`, two children per branch).
-/
noncomputable def multivarBranchEngine (n : ℕ)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (MultivarBranch n) → Bool) :
    TreeSearchEngine (BCNode n) (MultivarBranch n) where
  actions _ u :=
    let _ := Classical.propDecidable
    Finset.univ.filter fun S : MultivarBranch n ↦
      ¬ ∃ z : ℤ, (z : ℝ) = ∑ j ∈ S.vars, nodeLPOptimum u.curr j
  children _ u S :=
    let s := ∑ j ∈ S.vars, nodeLPOptimum u.curr j
    [u.curr.addConstraint (S.leftConstraint s), u.curr.addConstraint (S.rightConstraint s)]
  fathom := fathomFn

lemma multivarBranchEngine_def (n : ℕ)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (MultivarBranch n) → Bool) :
    multivarBranchEngine n fathomFn =
      ⟨fun _ u ↦ let _ := Classical.propDecidable; Finset.univ.filter fun S : MultivarBranch n ↦
        ¬ ∃ z : ℤ, (z : ℝ) = ∑ j ∈ S.vars, nodeLPOptimum u.curr j,
       fun _ u S ↦
        let s := ∑ j ∈ S.vars, nodeLPOptimum u.curr j
        [u.curr.addConstraint (S.leftConstraint s), u.curr.addConstraint (S.rightConstraint s)],
       fathomFn⟩ := by rw [multivarBranchEngine]

/-- `multivarBranchEngine` is path-wise (`IsPathWiseEngine`), produces `≤ 2` children, and has
action sets of size at most `2 ^ n`. -/
theorem multivarBranchEngine_spec (n : ℕ)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (MultivarBranch n) → Bool) :
    IsPathWiseEngine (multivarBranchEngine n fathomFn) ∧
      (∀ T u, ((multivarBranchEngine n fathomFn).actions T u).card ≤ 2 ^ n) ∧
      (∀ T u S, ((multivarBranchEngine n fathomFn).children T u S).length ≤ 2) := by
  refine ⟨⟨fun _ _ _ ↦ by rw [multivarBranchEngine_def],
      fun _ _ _ _ ↦ by rw [multivarBranchEngine_def]⟩, fun _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩
  · let _ := Classical.propDecidable
    rw [multivarBranchEngine_def]
    dsimp only
    exact (Finset.card_filter_le _ _).trans
      (by rw [Finset.card_univ, MultivarBranch.card_eq_two_pow])
  · rw [multivarBranchEngine_def]
    simp

/-- `BCNode n` encoding Jeroslow's `n`-variable binary IP
`max { ∑ x_i : 2 ∑ x_i = n, 0 ≤ x_i ≤ 1 }`. -/
noncomputable def jeroslowBCNode (n : ℕ) : BCNode n where
  obj := fun _ ↦ (1 : ℝ)
  constraints :=
    [⟨fun _ ↦ 2, n⟩, ⟨fun _ ↦ -2, -(n : ℤ)⟩] ++
      List.ofFn fun i : Fin n ↦ ⟨Pi.single i 1, 1⟩

lemma jeroslowBCNode_polyhedron_eq (n : ℕ) :
    (jeroslowBCNode n).polyhedron = {x : Fin n → ℝ | jeroslowLPFeasible n x} := by
  ext x
  have hjf : jeroslowLPFeasible n x ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ 2 * (∑ i, x i) = n := Iff.rfl
  rw [BCNode.mem_polyhedron_iff, BCNode.mem_halfspace_iff, Set.mem_ofPred_eq, hjf]
  dsimp only [jeroslowBCNode]
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_ofFn]
  have hdot2 : (fun _ : Fin n ↦ ((2 : ℤ) : ℝ)) ⬝ᵥ x = 2 * ∑ i, x i := by
    simp [dotProduct, Finset.mul_sum]
  have hdotn2 : (fun _ : Fin n ↦ ((-2 : ℤ) : ℝ)) ⬝ᵥ x = -(2 * ∑ i, x i) := by
    simp [dotProduct, Finset.mul_sum]
  have hdotsing : ∀ i : Fin n,
      (fun j : Fin n ↦ (((Pi.single i 1 : Fin n → ℤ) j : ℤ) : ℝ)) ⬝ᵥ x = x i := fun i ↦ by
    have heq : (fun j : Fin n ↦ (((Pi.single i 1 : Fin n → ℤ) j : ℤ) : ℝ)) =
        (Pi.single i 1 : Fin n → ℝ) := by
      ext j; by_cases hji : j = i <;> simp [hji]
    rw [heq, single_one_dotProduct]
  constructor
  · rintro ⟨hc, hnonneg⟩
    refine ⟨fun i ↦ ⟨hnonneg i, ?_⟩, ?_⟩
    · have hi := hc ⟨Pi.single i 1, 1⟩ (Or.inr ⟨i, rfl⟩)
      simpa [hdotsing i] using hi
    · have hle := hc ⟨fun _ ↦ 2, n⟩ (Or.inl (Or.inl rfl))
      have hge := hc ⟨fun _ ↦ -2, -(n : ℤ)⟩ (Or.inl (Or.inr rfl))
      rw [hdot2] at hle
      rw [hdotn2] at hge
      push_cast at hle hge
      linarith
  · rintro ⟨h01, hsum⟩
    refine ⟨fun c hc ↦ ?_, fun j ↦ (h01 j).1⟩
    rcases hc with (rfl | rfl) | ⟨i, rfl⟩
    · rw [hdot2, hsum]; exact le_rfl
    · rw [hdotn2, hsum]; push_cast; linarith
    · simpa [hdotsing i] using (h01 i).2

private lemma jeroslowBCNode_sum_nodeLPOptimum (n : ℕ) :
    (jeroslowBCNode n).polyhedron.Nonempty ∧
      ∑ j ∈ (Finset.univ : Finset (Fin n)), nodeLPOptimum (jeroslowBCNode n) j = (n : ℝ) / 2 := by
  let root := jeroslowBCNode n
  obtain ⟨hxStar, _, hmax⟩ := jeroslowLP_optimum n
  have hstar_mem : (fun _ : Fin n ↦ (1 / 2 : ℝ)) ∈ root.polyhedron := by
    rw [jeroslowBCNode_polyhedron_eq]
    exact hxStar
  have hobj : ∀ z : Fin n → ℝ, root.obj ⬝ᵥ z = jeroslowObj z := fun z ↦ by
    change (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ z = ∑ i, z i
    simp [dotProduct]
  have hopt_ex : ∃ x ∈ root.polyhedron, IsMaxOn (fun y ↦ root.obj ⬝ᵥ y) root.polyhedron x := by
    refine ⟨fun _ ↦ 1 / 2, hstar_mem, fun y hy ↦ ?_⟩
    rw [jeroslowBCNode_polyhedron_eq, Set.mem_ofPred_eq] at hy
    change root.obj ⬝ᵥ y ≤ root.obj ⬝ᵥ (fun _ ↦ 1 / 2)
    rw [hobj y, hobj (fun _ ↦ 1 / 2)]
    exact hmax y hy
  have hopt_feas : jeroslowLPFeasible n (nodeLPOptimum root) := by
    have hmem := (nodeLPOptimum_spec hopt_ex).1
    rwa [jeroslowBCNode_polyhedron_eq] at hmem
  exact ⟨⟨_, hstar_mem⟩, hopt_feas.obj_eq⟩

private lemma jeroslowBCNode_odd_children_props (k : ℕ) :
    let root := jeroslowBCNode (2 * k + 1)
    let s := ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))), nodeLPOptimum root j
    let uBranch : MultivarBranch (2 * k + 1) := ⟨Finset.univ⟩
    (¬ ∃ z : ℤ, (z : ℝ) = s) ∧
      (root.addConstraint (uBranch.leftConstraint s)).polyhedron = ∅ ∧
      (root.addConstraint (uBranch.rightConstraint s)).polyhedron = ∅ ∧
      root.addConstraint (uBranch.leftConstraint s) ≠
        root.addConstraint (uBranch.rightConstraint s) := by
  intro root s uBranch
  have hsum : s = ((2 * k + 1 : ℕ) : ℝ) / 2 := (jeroslowBCNode_sum_nodeLPOptimum (2 * k + 1)).2
  obtain ⟨hfl_cast, hcl_cast, hL_infeas, hR_infeas⟩ := jeroslow_multivariable_branch_three_nodes k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    rw [hsum] at hz
    push_cast at hz
    have h2 : 2 * (z : ℝ) = 2 * (k : ℝ) + 1 := by linarith
    have hz2 : 2 * z = 2 * (k : ℤ) + 1 := by exact_mod_cast h2
    omega
  · rw [BCNode.polyhedron_addConstraint, Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxP, hxL⟩
    rw [jeroslowBCNode_polyhedron_eq] at hxP
    rw [IPConstraint.mem_halfspace_iff, MultivarBranch.leftConstraint_def] at hxL
    dsimp only at hxL
    rw [MultivarBranch.dotProduct_indicatorInt_real, hsum] at hxL
    exact hL_infeas ⟨x, hxP, hxL⟩
  · rw [BCNode.polyhedron_addConstraint, Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxP, hxR⟩
    rw [jeroslowBCNode_polyhedron_eq] at hxP
    rw [IPConstraint.mem_halfspace_iff, MultivarBranch.rightConstraint_def] at hxR
    dsimp only at hxR
    rw [neg_cast_dotProduct, MultivarBranch.dotProduct_indicatorInt_real, Int.cast_neg,
      neg_le_neg_iff, hsum] at hxR
    exact hR_infeas ⟨x, hxP, hxR⟩
  · intro heq
    have hcs : root.constraints ++ [uBranch.leftConstraint s] =
        root.constraints ++ [uBranch.rightConstraint s] := by
      simpa [BCNode.addConstraint_def] using congrArg BCNode.constraints heq
    have hcon : uBranch.leftConstraint s = uBranch.rightConstraint s :=
      List.singleton_inj.mp (List.append_cancel_left hcs)
    have hrhs : (uBranch.leftConstraint s).rhs = (uBranch.rightConstraint s).rhs :=
      congrArg IPConstraint.rhs hcon
    rw [MultivarBranch.leftConstraint_def, MultivarBranch.rightConstraint_def, hsum] at hrhs
    dsimp only at hrhs
    have hfl : ⌊((2 * k + 1 : ℕ) : ℝ) / 2⌋ = (k : ℤ) := Int.cast_injective hfl_cast
    have hcl_r : (⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉ : ℝ) = ((k + 1 : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one]
      exact hcl_cast
    have hcl : ⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉ = (k : ℤ) + 1 := Int.cast_injective hcl_r
    omega

private lemma expand_root_depth_one_card_three {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A)
    (score : PartialTree Q → TreePath Q → A → ℝ)
    (root cL cR : Q) (act : A)
    (hc_ne : cL ≠ cR)
    (hf0 : engine.fathom (PartialTree.singleton root) (TreePath.rootOnly root) none = false)
    (hact_mem : act ∈ engine.actions (PartialTree.singleton root) (TreePath.rootOnly root))
    (hact_max : ∀ a ∈ engine.actions (PartialTree.singleton root) (TreePath.rootOnly root),
      score (PartialTree.singleton root) (TreePath.rootOnly root) a ≤
        score (PartialTree.singleton root) (TreePath.rootOnly root) act ∧
      (score (PartialTree.singleton root) (TreePath.rootOnly root) act ≤
        score (PartialTree.singleton root) (TreePath.rootOnly root) a → act ≤ a))
    (hf1 : engine.fathom (PartialTree.singleton root) (TreePath.rootOnly root) (some act) = false)
    (hch : engine.children (PartialTree.singleton root) (TreePath.rootOnly root) act = [cL, cR]) :
    (runTreeSearch engine (fun _ _ ↦ 0) (fun _ _ ↦ 0) score score 0 1 root 1).nodes.card = 3 := by
  obtain ⟨step, hstep_eq⟩ : ∃ f, f = treeSearchStep engine (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      score score 0 1 1 := ⟨_, rfl⟩
  have hU₀ : (PartialTree.singleton root).unfathomedLeaves.Nonempty :=
    ⟨TreePath.rootOnly root, by simp⟩
  have hu₀ : selectLinearMax (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0)
      (PartialTree.singleton root).unfathomedLeaves hU₀ 0 = TreePath.rootOnly root :=
    Finset.mem_singleton.mp
      (PartialTree.unfathomedLeaves_singleton root ▸ selectLinearMax_mem _ _ _ hU₀ 0)
  have hA₀ : (engine.actions (PartialTree.singleton root) (TreePath.rootOnly root)).Nonempty :=
    ⟨act, hact_mem⟩
  have ha₀ : selectLinearMax
      (score (PartialTree.singleton root) (TreePath.rootOnly root))
      (score (PartialTree.singleton root) (TreePath.rootOnly root))
      (engine.actions (PartialTree.singleton root) (TreePath.rootOnly root)) hA₀ 1 = act := by
    refine (selectLinearMax_eq_iff _ _ _ hA₀ 1 hact_mem).mpr ⟨fun a ha ↦ ?_, fun a ha hle ↦ ?_⟩
    · simpa using (hact_max a ha).1
    · have heq : score (PartialTree.singleton root) (TreePath.rootOnly root) a =
          score (PartialTree.singleton root) (TreePath.rootOnly root) act := by
        simpa using hle
      exact (hact_max a ha).2 heq.ge
  have hstep1 : step (PartialTree.singleton root) =
      (PartialTree.singleton root).expandNode (TreePath.rootOnly root) [cL, cR] := by
    rw [hstep_eq]
    have hb1 : (decide ((TreePath.rootOnly root).depth = 1) ||
        engine.fathom (PartialTree.singleton root) (TreePath.rootOnly root) none) = false := by
      rw [hf0]
      simp
    have hb2 : (engine.fathom (PartialTree.singleton root) (TreePath.rootOnly root) (some act) ||
        (engine.children (PartialTree.singleton root) (TreePath.rootOnly root) act).isEmpty) =
        false := by
      rw [hf1, hch]
      rfl
    rw [treeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU₀)]
    dsimp only
    rw [hu₀, ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp hb1)),
      dite_eq_left_of_eq_true (h := eq_true hA₀), ha₀,
      ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp hb2)), hch]
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, step (PartialTree.singleton root) = T₁ := ⟨_, rfl⟩
  have hT₁_exp : T₁ = (PartialTree.singleton root).expandNode (TreePath.rootOnly root) [cL, cR] :=
    hT₁.symm.trans hstep1
  have hnodes1 : T₁.nodes =
      {TreePath.rootOnly root, (TreePath.rootOnly root).snoc cL,
        (TreePath.rootOnly root).snoc cR} := by
    rw [hT₁_exp]
    ext v
    simp only [PartialTree.mem_nodes_expandNode_iff, PartialTree.singleton_nodes,
      Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      true_and, exists_eq_or_imp, exists_eq_left]
  have hunf1 : T₁.unfathomedLeaves =
      {(TreePath.rootOnly root).snoc cL, (TreePath.rootOnly root).snoc cR} := by
    rw [hT₁_exp]
    ext v
    rw [PartialTree.mem_unfathomedLeaves_iff, PartialTree.mem_leaves_iff,
      PartialTree.isLeaf_iff_forall_not_snoc_mem, PartialTree.fathomed_expandNode]
    simp only [PartialTree.singleton_fathomed, Finset.notMem_empty, not_false_eq_true,
      and_true, PartialTree.mem_nodes_expandNode_iff, PartialTree.singleton_nodes,
      Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | ⟨_, c, hc, rfl⟩, hno⟩
      · exact False.elim (hno cL (Or.inr ⟨trivial, cL, Or.inl rfl, rfl⟩))
      · rcases hc with rfl | rfl <;> [left; right] <;> rfl
    · rintro (rfl | rfl)
      · refine ⟨Or.inr ⟨trivial, cL, Or.inl rfl, rfl⟩, fun q hq ↦ ?_⟩
        rcases hq with hq | ⟨_, _, _, hsn⟩
        · have hd := congr_arg TreePath.depth hq; simp at hd
        · have hlen := congr_arg TreePath.depth hsn; simp at hlen
      · refine ⟨Or.inr ⟨trivial, cR, Or.inr rfl, rfl⟩, fun q hq ↦ ?_⟩
        rcases hq with hq | ⟨_, _, _, hsn⟩
        · have hd := congr_arg TreePath.depth hq; simp at hd
        · have hlen := congr_arg TreePath.depth hsn; simp at hlen
  have hstep_fath : ∀ (S : PartialTree Q)
      (_hdep : ∀ u ∈ S.unfathomedLeaves, u.depth = 1) (hUS : S.unfathomedLeaves.Nonempty),
      (step S).nodes = S.nodes ∧
      (step S).unfathomedLeaves =
        S.unfathomedLeaves.erase
          (selectLinearMax (fun _ ↦ 0) (fun _ ↦ 0) S.unfathomedLeaves hUS 0) := by
    intro S hdep hUS
    set uSel := selectLinearMax (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) S.unfathomedLeaves hUS 0
    have huSel_dep : uSel.depth = 1 := hdep uSel (selectLinearMax_mem _ _ _ hUS 0)
    have hf : (decide (uSel.depth = 1) || engine.fathom S uSel none) = true := by simp [huSel_dep]
    have hstep' : step S = S.fathomNode uSel := by
      rw [hstep_eq, treeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hUS)]
      dsimp only
      rw [ite_eq_left_of_eq_true (h := eq_true hf)]
    refine ⟨by rw [hstep', PartialTree.nodes_fathomNode], ?_⟩
    rw [hstep']
    ext v
    rw [PartialTree.mem_unfathomedLeaves_fathomNode_iff, Finset.mem_erase, and_comm]
  have hU₁ : T₁.unfathomedLeaves.Nonempty := ⟨(TreePath.rootOnly root).snoc cL, by rw [hunf1]; simp⟩
  have hdep₁ : ∀ u ∈ T₁.unfathomedLeaves, u.depth = 1 := fun u hu ↦ by
    rw [hunf1, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp
  obtain ⟨hnodes2, hunf2⟩ := hstep_fath T₁ hdep₁ hU₁
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, step T₁ = T₂ := ⟨_, rfl⟩
  rw [hT₂] at hnodes2 hunf2
  have hcard_unf1 : T₁.unfathomedLeaves.card = 2 := by
    rw [hunf1, Finset.card_pair]
    exact fun heq ↦ hc_ne (TreePath.snoc_inj_iff.mp heq).2
  have hcard_unf2 : T₂.unfathomedLeaves.card = 1 := by
    rw [hunf2, Finset.card_erase_of_mem (selectLinearMax_mem _ _ _ hU₁ 0), hcard_unf1]
  have hU₂ : T₂.unfathomedLeaves.Nonempty := Finset.card_pos.mp (by omega)
  have hdep₂ : ∀ u ∈ T₂.unfathomedLeaves, u.depth = 1 := fun u hu ↦ by
    rw [hunf2] at hu
    exact hdep₁ u (Finset.erase_subset _ _ hu)
  obtain ⟨hnodes3, hunf3⟩ := hstep_fath T₂ hdep₂ hU₂
  obtain ⟨T₃, hT₃⟩ : ∃ T₃, step T₂ = T₃ := ⟨_, rfl⟩
  rw [hT₃] at hnodes3 hunf3
  have hcard_unf3 : T₃.unfathomedLeaves.card = 0 := by
    rw [hunf3, Finset.card_erase_of_mem (selectLinearMax_mem _ _ _ hU₂ 0), hcard_unf2]
  have hunf3_empty : T₃.unfathomedLeaves = ∅ := Finset.card_eq_zero.mp hcard_unf3
  have hiter3 : (treeSearchStep engine (fun _ _ ↦ 0) (fun _ _ ↦ 0) score score 0 1 1)^[3]
      (PartialTree.singleton root) = T₃ := by
    rw [← hstep_eq, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_zero_apply, hT₁, hT₂, hT₃]
  have hrun : runTreeSearch engine (fun _ _ ↦ 0) (fun _ _ ↦ 0) score score 0 1 root 1 = T₃ := by
    rw [runTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty
      engine (fun _ _ ↦ 0) (fun _ _ ↦ 0) score score 0 1 root 1 3
      (by rw [hiter3]; exact hunf3_empty)]
    exact hiter3
  rw [hrun, hnodes3, hnodes2, hnodes1]
  have hne1 : TreePath.rootOnly root ≠ (TreePath.rootOnly root).snoc cL :=
    fun h ↦ by have := congr_arg TreePath.depth h; simp at this
  have hne2 : TreePath.rootOnly root ≠ (TreePath.rootOnly root).snoc cR :=
    fun h ↦ by have := congr_arg TreePath.depth h; simp at this
  have hne3 : (TreePath.rootOnly root).snoc cL ≠ (TreePath.rootOnly root).snoc cR :=
    fun h ↦ hc_ne (TreePath.snoc_inj_iff.mp h).2
  rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]

/-- Direct link between Section 4.1.1 Theorem 4.1 (`jeroslow_theorem41_repaired`) and
`multivarBranchEngine`: for odd `n = 2 * k + 1`, Jeroslow's `jeroslowBCNode n` is
integer-infeasible (`feasibleIntPoints = ∅`), any single-variable tree explores strictly more than
`2 ^ ((n - 1) / 2)` nodes, while branching on `Finset.univ` in `multivarBranchEngine` produces two
LP-infeasible children that both fathom immediately, yielding a `3`-node search tree under
`runTreeSearch`. -/
theorem jeroslow_multivarEngine_three_nodes {n : ℕ} (hn : Odd n) :
    (jeroslowBCNode n).feasibleIntPoints = ∅ ∧
    (∀ T : SingleVarBBTree n, IsValidJeroslowSingleVarTree n ∅ ∅ T →
      2 ^ ((n - 1) / 2) < T.nodeCount) ∧
    (let scoreUniv : PartialTree (BCNode n) → TreePath (BCNode n) → MultivarBranch n → ℝ :=
      fun _ _ S ↦ if S = ⟨Finset.univ⟩ then 1 else 0
     let fathomEmpty : PartialTree (BCNode n) → TreePath (BCNode n) →
        Option (MultivarBranch n) → Bool :=
      let _ := Classical.propDecidable
      fun _ u _ ↦ decide (¬ u.curr.polyhedron.Nonempty)
     let engine := multivarBranchEngine n fathomEmpty
     let T := runTreeSearch engine (fun _ _ ↦ 0) (fun _ _ ↦ 0) scoreUniv scoreUniv 0 1
       (jeroslowBCNode n) 1
     T.nodes.card = 3 ∧
     ∀ c ∈ engine.children (PartialTree.singleton (jeroslowBCNode n))
       (TreePath.rootOnly (jeroslowBCNode n)) ⟨Finset.univ⟩, c.polyhedron = ∅) := by
  obtain ⟨hinf, _, ⟨_, hsingle_gt⟩, _⟩ := jeroslow_theorem41_repaired hn
  refine ⟨?_, fun T hT ↦ (hsingle_gt T hT).2.2, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxP, hxInt⟩
    rw [jeroslowBCNode_polyhedron_eq, Set.mem_ofPred_eq] at hxP
    choose z hz using mem_intPoints_iff.mp hxInt
    refine hinf ⟨x, fun i ↦ ?_, hxP.2⟩
    have h01 := hxP.1 i
    have hzi : (z i : ℝ) = x i := hz i
    have hz01 : z i = 0 ∨ z i = 1 := by
      have h0 : (0 : ℤ) ≤ z i := by exact_mod_cast (hzi.symm ▸ h01.1 : (0 : ℝ) ≤ (z i : ℝ))
      have h1 : z i ≤ 1 := by exact_mod_cast (hzi.symm ▸ h01.2 : (z i : ℝ) ≤ (1 : ℝ))
      omega
    rcases hz01 with h0 | h1
    · left; rw [← hzi, h0]; simp
    · right; rw [← hzi, h1]; simp
  · dsimp only
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨hroot_ne, _⟩ := jeroslowBCNode_sum_nodeLPOptimum (2 * k + 1)
    obtain ⟨hnot_int, hcL_empty, hcR_empty, hc_ne⟩ := jeroslowBCNode_odd_children_props k
    let root := jeroslowBCNode (2 * k + 1)
    let scoreUniv : PartialTree (BCNode (2 * k + 1)) → TreePath (BCNode (2 * k + 1)) →
        MultivarBranch (2 * k + 1) → ℝ := fun _ _ S ↦ if S = ⟨Finset.univ⟩ then 1 else 0
    let fathomEmpty : PartialTree (BCNode (2 * k + 1)) → TreePath (BCNode (2 * k + 1)) →
        Option (MultivarBranch (2 * k + 1)) → Bool :=
      let _ := Classical.propDecidable
      fun _ u _ ↦ decide (¬ u.curr.polyhedron.Nonempty)
    let engine := multivarBranchEngine (2 * k + 1) fathomEmpty
    refine ⟨expand_root_depth_one_card_three engine scoreUniv root
        (root.addConstraint ((⟨Finset.univ⟩ : MultivarBranch (2 * k + 1)).leftConstraint
          (∑ j ∈ Finset.univ, nodeLPOptimum root j)))
        (root.addConstraint ((⟨Finset.univ⟩ : MultivarBranch (2 * k + 1)).rightConstraint
          (∑ j ∈ Finset.univ, nodeLPOptimum root j)))
        ⟨Finset.univ⟩ hc_ne ?_ ?_ ?_ ?_ ?_, ?_⟩
    · dsimp only [engine]
      rw [multivarBranchEngine_def]
      let _ := Classical.propDecidable
      simp [fathomEmpty, root, hroot_ne]
    · dsimp only [engine]
      let _ := Classical.propDecidable
      rw [multivarBranchEngine_def]
      simpa [root] using hnot_int
    · intro a _
      refine ⟨by by_cases ha : a = ⟨Finset.univ⟩ <;> simp [scoreUniv, ha], fun hle ↦ ?_⟩
      by_cases ha : a = ⟨Finset.univ⟩
      · rw [ha]
      · exfalso
        simp only [scoreUniv, ha, ↓reduceIte] at hle
        norm_num at hle
    · dsimp only [engine]
      rw [multivarBranchEngine_def]
      let _ := Classical.propDecidable
      simp [fathomEmpty, root, hroot_ne]
    · dsimp only [engine]
      rw [multivarBranchEngine_def]
      simp [root]
    · intro c hc
      rw [multivarBranchEngine_def] at hc
      simp only [TreePath.curr_rootOnly, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hcL_empty
      · exact hcR_empty

/-! ### 3. Section 4.1.2: General Disjunctions and GMI Tableau Disjunctions -/

/-- A general integer split disjunction `(π, π₀) ∈ ℤ^n × ℤ`, representing `πᵀ x ≤ π₀` or
`πᵀ x ≥ π₀ + 1`. -/
abbrev IPDisjunction (n : ℕ) := IPConstraint n

namespace IPDisjunction

/-- Left branch constraint `πᵀ x ≤ π₀` of a disjunction `d`. -/
def leftConstraint {n : ℕ} (d : IPDisjunction n) : IPConstraint n := d

/-- Right branch constraint `πᵀ x ≥ π₀ + 1` encoded as `-πᵀ x ≤ -(π₀ + 1)`. -/
def rightConstraint {n : ℕ} (d : IPDisjunction n) : IPConstraint n where
  normal := -d.normal
  rhs := -(d.rhs + 1)

lemma leftConstraint_def {n : ℕ} (d : IPDisjunction n) :
    d.leftConstraint = d := by rw [leftConstraint]

lemma rightConstraint_def {n : ℕ} (d : IPDisjunction n) :
    d.rightConstraint = ⟨-d.normal, -(d.rhs + 1)⟩ := by rw [rightConstraint]

/-- Every disjunction `(π, π₀)` validly and disjointly partitions `P ∩ intPoints (Fin n)` into
`πᵀ x ≤ π₀` and `πᵀ x ≥ π₀ + 1`. -/
theorem partition_intPoints {n : ℕ} (P : Set (Fin n → ℝ)) (d : IPDisjunction n) :
    (P ∩ d.leftConstraint.halfspace ∩ intPoints (Fin n)) ∪
      (P ∩ d.rightConstraint.halfspace ∩ intPoints (Fin n)) = P ∩ intPoints (Fin n) ∧
    Disjoint (P ∩ d.leftConstraint.halfspace ∩ intPoints (Fin n))
      (P ∩ d.rightConstraint.halfspace ∩ intPoints (Fin n)) := by
  constructor
  · refine Set.Subset.antisymm (Set.union_subset
      (fun _ hx ↦ ⟨hx.1.1, hx.2⟩) (fun _ hx ↦ ⟨hx.1.1, hx.2⟩)) fun x ⟨hxP, hxInt⟩ ↦ ?_
    choose z hz using mem_intPoints_iff.mp hxInt
    have hdotZ : (fun j ↦ (d.normal j : ℝ)) ⬝ᵥ x = ((d.normal ⬝ᵥ z : ℤ) : ℝ) := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hz j]
    rcases le_or_gt (d.normal ⬝ᵥ z) d.rhs with hle | hgt
    · left
      refine ⟨⟨hxP, ?_⟩, hxInt⟩
      rw [IPConstraint.mem_halfspace_iff, leftConstraint_def, hdotZ]
      exact Int.cast_le.mpr hle
    · right
      refine ⟨⟨hxP, ?_⟩, hxInt⟩
      rw [IPConstraint.mem_halfspace_iff, rightConstraint_def]
      dsimp only
      rw [neg_cast_dotProduct, hdotZ, Int.cast_neg]
      exact neg_le_neg (Int.cast_le.mpr (by omega))
  · rw [Set.disjoint_left]
    rintro x ⟨⟨_, hxL⟩, _⟩ ⟨⟨_, hxR⟩, _⟩
    rw [IPConstraint.mem_halfspace_iff, leftConstraint_def] at hxL
    rw [IPConstraint.mem_halfspace_iff, rightConstraint_def] at hxR
    dsimp only at hxR
    rw [neg_cast_dotProduct, Int.cast_neg, neg_le_neg_iff] at hxR
    push_cast at hxR
    linarith

end IPDisjunction

/-- Finite set `{-C, ..., C}^{n + 1}` of general disjunctions with coefficient magnitude `≤ C`. -/
def boundedDisjunctions (n C : ℕ) : Finset (IPDisjunction n) :=
  (Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.Icc (-(C : ℤ)) (C : ℤ)).image fun v ↦
    ⟨fun i ↦ v i.castSucc, v (Fin.last n)⟩

lemma boundedDisjunctions_def (n C : ℕ) :
    boundedDisjunctions n C =
      (Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.Icc (-(C : ℤ)) (C : ℤ)).image fun v ↦
        ⟨fun i ↦ v i.castSucc, v (Fin.last n)⟩ := by rw [boundedDisjunctions]

theorem mem_boundedDisjunctions_iff {n C : ℕ} {d : IPDisjunction n} :
    d ∈ boundedDisjunctions n C ↔ (∀ i, |d.normal i| ≤ (C : ℤ)) ∧ |d.rhs| ≤ (C : ℤ) := by
  rw [boundedDisjunctions_def, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Fintype.mem_piFinset] at hv
    refine ⟨fun i ↦ abs_le.mpr (Finset.mem_Icc.mp (hv i.castSucc)),
      abs_le.mpr (Finset.mem_Icc.mp (hv (Fin.last n)))⟩
  · rintro ⟨hnorm, hrhs⟩
    refine ⟨Fin.snoc d.normal d.rhs, Fintype.mem_piFinset.mpr fun k ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_ k
      · simpa using Finset.mem_Icc.mpr (abs_le.mp hrhs)
      · intro i; simpa using Finset.mem_Icc.mpr (abs_le.mp (hnorm i))
    · ext i <;> simp

theorem card_boundedDisjunctions_le (n C : ℕ) :
    (boundedDisjunctions n C).card ≤ (2 * C + 1) ^ (n + 1) := by
  rw [boundedDisjunctions_def]
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  have hcast : ((C : ℤ) + 1 - (-(C : ℤ))).toNat = 2 * C + 1 := by omega
  rw [hcast]

/-- Single-action bounded general-disjunction B&C engine (`actions = {-C, ..., C}^{n + 1}`). -/
noncomputable def disjunctionBranchEngine (n C : ℕ)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (IPDisjunction n) → Bool) :
    TreeSearchEngine (BCNode n) (IPDisjunction n) where
  actions _ _ := boundedDisjunctions n C
  children _ u d :=
    [u.curr.addConstraint d.leftConstraint, u.curr.addConstraint d.rightConstraint]
  fathom := fathomFn

lemma disjunctionBranchEngine_def (n C : ℕ)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (IPDisjunction n) → Bool) :
    disjunctionBranchEngine n C fathomFn =
      ⟨fun _ _ ↦ boundedDisjunctions n C,
       fun _ u d ↦
         [u.curr.addConstraint d.leftConstraint, u.curr.addConstraint d.rightConstraint],
       fathomFn⟩ := by
  show disjunctionBranchEngine n C fathomFn = _; rw [disjunctionBranchEngine]

/-- `disjunctionBranchEngine` is path-wise, produces `≤ 2` children, and has at most
`(2 * C + 1) ^ (n + 1)` actions per node. -/
theorem disjunctionBranchEngine_spec (n C : ℕ)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (IPDisjunction n) → Bool) :
    IsPathWiseEngine (disjunctionBranchEngine n C fathomFn) ∧
      (∀ T u,
        ((disjunctionBranchEngine n C fathomFn).actions T u).card ≤ (2 * C + 1) ^ (n + 1)) ∧
      (∀ T u d, ((disjunctionBranchEngine n C fathomFn).children T u d).length ≤ 2) := by
  refine ⟨⟨fun _ _ _ ↦ by rw [disjunctionBranchEngine_def],
      fun _ _ _ _ ↦ by rw [disjunctionBranchEngine_def]⟩, fun _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩
  · rw [disjunctionBranchEngine_def]; exact card_boundedDisjunctions_le n C
  · rw [disjunctionBranchEngine_def]; simp

/-- Split disjunction derived from a simplex tableau row `∑_j a_j x_j = rhs`:
`π_j = ⌊a_j⌋` if `Int.fract (a_j) ≤ Int.fract rhs`, else `⌈a_j⌉`, and `π₀ = ⌊rhs⌋`. -/
noncomputable def gmiSplitDisjunction {n : ℕ} (row : Fin n → ℝ) (rhs : ℝ) : IPDisjunction n where
  normal := fun j ↦ if Int.fract (row j) ≤ Int.fract rhs then ⌊row j⌋ else ⌈row j⌉
  rhs := ⌊rhs⌋

lemma gmiSplitDisjunction_def {n : ℕ} (row : Fin n → ℝ) (rhs : ℝ) :
    gmiSplitDisjunction row rhs =
      ⟨fun j ↦ if Int.fract (row j) ≤ Int.fract rhs then ⌊row j⌋ else ⌈row j⌉, ⌊rhs⌋⟩ := by
  rw [gmiSplitDisjunction]

/-- At any fractional simplex basic solution `x` for a tableau row `row ⬝ᵥ x = rhs` with basic
variable `bIdx` (`row bIdx = 1`, and for all `j ≠ bIdx`, either `row j = 0` or `x j = 0`), if
`rhs` is non-integral, then `x` is strictly cut off by both branches of
`gmiSplitDisjunction row rhs`. -/
theorem gmiSplitDisjunction_cuts_fractional {n : ℕ} {row x : Fin n → ℝ} {rhs : ℝ}
    {bIdx : Fin n} (hb : row bIdx = 1)
    (hbasic : ∀ j, j ≠ bIdx → row j = 0 ∨ x j = 0)
    (hx_eq : row ⬝ᵥ x = rhs) (hfrac : ¬ ∃ z : ℤ, (z : ℝ) = rhs) :
    x ∉ (gmiSplitDisjunction row rhs).leftConstraint.halfspace ∧
      x ∉ (gmiSplitDisjunction row rhs).rightConstraint.halfspace := by
  have hx_b : x bIdx = rhs := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ row j * x j)
      (Finset.mem_univ bIdx)
    have hrest : ∑ j ∈ Finset.univ.erase bIdx, row j * x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rcases hbasic j (Finset.ne_of_mem_erase hj) with hr0 | hx0
      · simp [hr0]
      · simp [hx0]
    rw [dotProduct] at hx_eq
    have hsum := hsplit.trans hx_eq
    rw [hb, hrest] at hsum
    linarith
  have hdot : (fun j ↦ ((gmiSplitDisjunction row rhs).normal j : ℝ)) ⬝ᵥ x = rhs := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ bIdx)]
    have hb_term : ((gmiSplitDisjunction row rhs).normal bIdx : ℝ) * x bIdx = rhs := by
      rw [gmiSplitDisjunction_def]
      dsimp only
      rw [hb, hx_b]
      simp [Int.fract_nonneg rhs]
    have hrest : ∑ j ∈ Finset.univ.erase bIdx,
        ((gmiSplitDisjunction row rhs).normal j : ℝ) * x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rcases hbasic j (Finset.ne_of_mem_erase hj) with hr0 | hx0
      · rw [gmiSplitDisjunction_def]
        dsimp only
        rw [hr0]
        simp [Int.fract_nonneg rhs]
      · simp [hx0]
    linarith
  constructor
  · intro hxL
    rw [IPConstraint.mem_halfspace_iff, IPDisjunction.leftConstraint_def, hdot,
      gmiSplitDisjunction_def] at hxL
    dsimp only at hxL
    exact hfrac ⟨⌊rhs⌋, le_antisymm (Int.floor_le rhs) hxL⟩
  · intro hxR
    rw [IPConstraint.mem_halfspace_iff, IPDisjunction.rightConstraint_def] at hxR
    dsimp only at hxR
    rw [neg_cast_dotProduct, hdot, gmiSplitDisjunction_def] at hxR
    dsimp only at hxR
    push_cast at hxR
    linarith [Int.lt_floor_add_one rhs]

/-- Every nonnegative vector `y ≥ 0` satisfying a fractional simplex tableau row `row ⬝ᵥ y = rhs`
(`rhs ∉ ℤ`) and either branch of `gmiSplitDisjunction row rhs` satisfies the Gomory mixed-integer
cut `1 ≤ ∑ j, gmiCoeff j * y j`. -/
theorem gmiCut_valid_on_gmiSplitDisjunction {n : ℕ} {row y : Fin n → ℝ} {rhs : ℝ}
    (hy_nonneg : ∀ j, 0 ≤ y j) (hy_eq : row ⬝ᵥ y = rhs)
    (hfrac : ¬ ∃ z : ℤ, (z : ℝ) = rhs)
    (hbranch : y ∈ (gmiSplitDisjunction row rhs).leftConstraint.halfspace ∨
      y ∈ (gmiSplitDisjunction row rhs).rightConstraint.halfspace) :
    1 ≤ ∑ j : Fin n,
      (if Int.fract (row j) ≤ Int.fract rhs then
        Int.fract (row j) / Int.fract rhs
      else
        (1 - Int.fract (row j)) / (1 - Int.fract rhs)) * y j := by
  let f₀ := Int.fract rhs
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    exact hfrac ⟨⌊rhs⌋, by have := Int.floor_add_fract rhs; linarith⟩
  have hf₀_pos : 0 < f₀ := lt_of_le_of_ne (Int.fract_nonneg rhs) hf₀_ne.symm
  have h1f₀_pos : 0 < 1 - f₀ := sub_pos.mpr (Int.fract_lt_one rhs)
  let d := gmiSplitDisjunction row rhs
  let g : Fin n → ℝ := fun j ↦
    if Int.fract (row j) ≤ f₀ then Int.fract (row j) / f₀
    else (1 - Int.fract (row j)) / (1 - f₀)
  have hg_nonneg : ∀ j, 0 ≤ g j := fun j ↦ by
    dsimp only [g]
    split_ifs
    · exact div_nonneg (Int.fract_nonneg _) hf₀_pos.le
    · exact div_nonneg (sub_nonneg.mpr (Int.fract_lt_one _).le) h1f₀_pos.le
  have hdiff : ∀ j, (Int.fract (row j) ≤ f₀ ∧ row j - (d.normal j : ℝ) = Int.fract (row j)) ∨
      (¬ Int.fract (row j) ≤ f₀ ∧ row j - (d.normal j : ℝ) = -(1 - Int.fract (row j))) := by
    intro j
    by_cases hj : Int.fract (row j) ≤ f₀
    · left
      refine ⟨hj, ?_⟩
      have hn : d.normal j = ⌊row j⌋ := by simp [d, gmiSplitDisjunction_def, f₀, hj]
      rw [hn]; exact Int.self_sub_floor (row j)
    · right
      refine ⟨hj, ?_⟩
      have hnotZ : ¬ ∃ z : ℤ, (z : ℝ) = row j := by
        rintro ⟨z, hz⟩
        rw [← hz, Int.fract_intCast] at hj
        exact hj (Int.fract_nonneg rhs)
      have hceil : ⌈row j⌉ = ⌊row j⌋ + 1 :=
        (Int.ceil_eq_floor_add_one_iff_notMem (row j)).mpr fun ⟨z, hz⟩ ↦ hnotZ ⟨z, hz⟩
      have hn : d.normal j = ⌊row j⌋ + 1 := by
        simp [d, gmiSplitDisjunction_def, f₀, hj, hceil]
      rw [hn]
      push_cast
      have hfr := Int.self_sub_floor (row j)
      linarith
  rcases hbranch with hxL | hxR
  · rw [IPConstraint.mem_halfspace_iff, IPDisjunction.leftConstraint_def] at hxL
    have hdrhs : d.rhs = ⌊rhs⌋ := by simp [d, gmiSplitDisjunction_def]
    have hf₀_le : f₀ ≤ ∑ j : Fin n, (row j - (d.normal j : ℝ)) * y j := by
      have hsum : ∑ j : Fin n, (row j - (d.normal j : ℝ)) * y j =
          row ⬝ᵥ y - (fun j ↦ (d.normal j : ℝ)) ⬝ᵥ y := by
        simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
      have hfr : f₀ = rhs - (⌊rhs⌋ : ℝ) := (Int.self_sub_floor rhs).symm
      change (fun j ↦ (d.normal j : ℝ)) ⬝ᵥ y ≤ (d.rhs : ℝ) at hxL
      rw [hdrhs] at hxL
      linarith
    have h1 : 1 ≤ ∑ j : Fin n, ((row j - (d.normal j : ℝ)) / f₀) * y j := by
      have hdiv : 1 ≤ (∑ j : Fin n, (row j - (d.normal j : ℝ)) * y j) / f₀ :=
        (one_le_div hf₀_pos).mpr hf₀_le
      refine hdiv.trans_eq ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    refine h1.trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hy_nonneg j))
    rcases hdiff j with ⟨hj, heq⟩ | ⟨hj, heq⟩
    · rw [heq]
      simp [f₀, hj]
    · rw [heq]
      have hneg : -(1 - Int.fract (row j)) / f₀ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [Int.fract_lt_one (row j)]) hf₀_pos.le
      exact hneg.trans (hg_nonneg j)
  · rw [IPConstraint.mem_halfspace_iff, IPDisjunction.rightConstraint_def] at hxR
    dsimp only at hxR
    rw [neg_cast_dotProduct] at hxR
    change -((fun j ↦ (d.normal j : ℝ)) ⬝ᵥ y) ≤ ((-(d.rhs + 1) : ℤ) : ℝ) at hxR
    have hdrhs : d.rhs = ⌊rhs⌋ := by simp [d, gmiSplitDisjunction_def]
    rw [hdrhs] at hxR
    push_cast at hxR
    have h1f₀_le : 1 - f₀ ≤ ∑ j : Fin n, ((d.normal j : ℝ) - row j) * y j := by
      have hsum : ∑ j : Fin n, ((d.normal j : ℝ) - row j) * y j =
          (fun j ↦ (d.normal j : ℝ)) ⬝ᵥ y - row ⬝ᵥ y := by
        simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
      have hfr : f₀ = rhs - (⌊rhs⌋ : ℝ) := (Int.self_sub_floor rhs).symm
      linarith
    have h1 : 1 ≤ ∑ j : Fin n, (((d.normal j : ℝ) - row j) / (1 - f₀)) * y j := by
      have hdiv : 1 ≤ (∑ j : Fin n, ((d.normal j : ℝ) - row j) * y j) / (1 - f₀) :=
        (one_le_div h1f₀_pos).mpr h1f₀_le
      refine hdiv.trans_eq ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    refine h1.trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hy_nonneg j))
    rcases hdiff j with ⟨hj, heq⟩ | ⟨hj, heq⟩
    · have hsub : (d.normal j : ℝ) - row j = -Int.fract (row j) := by linarith
      rw [hsub]
      have hneg : -Int.fract (row j) / (1 - f₀) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.fract_nonneg _)) h1f₀_pos.le
      exact hneg.trans (hg_nonneg j)
    · have hsub : (d.normal j : ℝ) - row j = 1 - Int.fract (row j) := by linarith
      rw [hsub]
      simp [f₀, hj]

/-- Set of at most `m` GMI split disjunctions derived from a node's simplex tableau rows. -/
noncomputable def gmiTableauDisjunctions {m n : ℕ}
    (tableauRows : BCNode n → Fin m → Option ((Fin n → ℝ) × ℝ)) (node : BCNode n) :
    Finset (IPDisjunction n) :=
  (Finset.univ : Finset (Fin m)).biUnion fun i ↦
    match tableauRows node i with
    | none => ∅
    | some r => {gmiSplitDisjunction r.1 r.2}

lemma gmiTableauDisjunctions_def {m n : ℕ}
    (tableauRows : BCNode n → Fin m → Option ((Fin n → ℝ) × ℝ)) (node : BCNode n) :
    gmiTableauDisjunctions tableauRows node =
      (Finset.univ : Finset (Fin m)).biUnion fun i ↦
        match tableauRows node i with
        | none => ∅
        | some r => {gmiSplitDisjunction r.1 r.2} := by
  cases node; show gmiTableauDisjunctions tableauRows _ = _
  rw [gmiTableauDisjunctions]; rfl

theorem card_gmiTableauDisjunctions_le {m n : ℕ}
    (tableauRows : BCNode n → Fin m → Option ((Fin n → ℝ) × ℝ)) (node : BCNode n) :
    (gmiTableauDisjunctions tableauRows node).card ≤ m := by
  let rowSet : Fin m → Finset (IPDisjunction n) := fun i ↦
    match tableauRows node i with
    | none => ∅
    | some r => {gmiSplitDisjunction r.1 r.2}
  have hdef : gmiTableauDisjunctions tableauRows node =
      (Finset.univ : Finset (Fin m)).biUnion rowSet := gmiTableauDisjunctions_def tableauRows node
  have hcard : ∀ i : Fin m, (rowSet i).card ≤ 1 := fun i ↦ by
    dsimp only [rowSet]
    cases tableauRows node i with
    | none => exact Nat.zero_le 1
    | some r => rw [Finset.card_singleton]
  calc (gmiTableauDisjunctions tableauRows node).card
      = ((Finset.univ : Finset (Fin m)).biUnion rowSet).card := congr_arg Finset.card hdef
    _ ≤ ∑ i : Fin m, (rowSet i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ hcard i
    _ = m := by simp

/-- GMI tableau disjunction B&C engine with at most `m` disjunctions at each node. -/
noncomputable def gmiBranchEngine (m n : ℕ)
    (tableauRows : BCNode n → Fin m → Option ((Fin n → ℝ) × ℝ))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (IPDisjunction n) → Bool) :
    TreeSearchEngine (BCNode n) (IPDisjunction n) where
  actions _ u := gmiTableauDisjunctions tableauRows u.curr
  children _ u d :=
    [u.curr.addConstraint d.leftConstraint, u.curr.addConstraint d.rightConstraint]
  fathom := fathomFn

lemma gmiBranchEngine_def (m n : ℕ)
    (tableauRows : BCNode n → Fin m → Option ((Fin n → ℝ) × ℝ))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (IPDisjunction n) → Bool) :
    gmiBranchEngine m n tableauRows fathomFn =
      ⟨fun _ u ↦ gmiTableauDisjunctions tableauRows u.curr,
       fun _ u d ↦
         [u.curr.addConstraint d.leftConstraint, u.curr.addConstraint d.rightConstraint],
       fathomFn⟩ := by
  show gmiBranchEngine m n tableauRows fathomFn = _; rw [gmiBranchEngine]

/-- `gmiBranchEngine` is path-wise, produces `≤ 2` children, and has at most `m` actions. -/
theorem gmiBranchEngine_spec (m n : ℕ)
    (tableauRows : BCNode n → Fin m → Option ((Fin n → ℝ) × ℝ))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (IPDisjunction n) → Bool) :
    IsPathWiseEngine (gmiBranchEngine m n tableauRows fathomFn) ∧
      (∀ T u, ((gmiBranchEngine m n tableauRows fathomFn).actions T u).card ≤ m) ∧
      (∀ T u d, ((gmiBranchEngine m n tableauRows fathomFn).children T u d).length ≤ 2) := by
  refine ⟨⟨fun _ _ _ ↦ by rw [gmiBranchEngine_def],
      fun _ _ _ _ ↦ by rw [gmiBranchEngine_def]⟩, fun _ u ↦ ?_, fun _ _ _ ↦ ?_⟩
  · rw [gmiBranchEngine_def]; exact card_gmiTableauDisjunctions_le tableauRows u.curr
  · rw [gmiBranchEngine_def]; simp

end Papers.arxiv_2111_11207
