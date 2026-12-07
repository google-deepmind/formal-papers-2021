module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amélie Lambert, "A tight compact
   quadratically constrained convex relaxation of the Optimal Power Flow problem",
   arXiv:2105.00453v1, https://arxiv.org/abs/2105.00453. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Conic.SymmetricSDP
public import PaperLib.Optimization.Convex.TrigEnvelope.QuadraticMcCormick
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for Compact Quadratically Constrained OPF Relaxations

Core definitions and equational APIs for Amélie Lambert, *A tight compact quadratically
constrained convex relaxation of the Optimal Power Flow problem* (`arXiv:2105.00453v1`), placed in
`namespace Papers.arxiv_2105_00453`:

1. **Problem data & `(OPF)` (Eqs. (1)–(8))**: `OPFProblem`, `diagR`, `diagI`, `activeFlow`,
   `reactiveFlow`, `opfObjective`, `IsOPFFeasible`, `opfOptVal`.
2. **Compact representation & Section 2–3 formulations (Eqs. (28)–(31))**: `quadMat`, `linVec`,
   `rhsVal`, `lambdaMinPos`, `lambdaMinNeg`, `compactIneqOne`, `compactIneqTwo`, `paramObj`,
   `IsOPFFamilyFeasible`, `opfFamilyOptVal`, `InOPFMcCormick`, `IsRelaxedOPFFeasible`,
   `relaxedOPFOptVal`.
3. **Best relaxation, rank SDP & dual (`(P)`, `(SDP)`, `(D)`)**: `IsBestRelaxParamFeasible`,
   `bestRelaxOptVal`, `liftYBlock`, `sdpObjective`, `IsSDPFeasible`, `sdpOptVal`,
   `HasSDPPrimalSlater`, `OPFDualVars`, `dualBlockMatrix`, `IsSDPDualFeasible`,
   `sdpDualObjective`, `sdpDualOptVal`.

## Source correspondence

- Section 1 (`CompactRelaxationsOfOPF.tex:191-215`): `OPFProblem`, `diagR`, `diagI`,
  `activeFlow`, `reactiveFlow`, `opfObjective`, `IsOPFFeasible`, `opfOptVal`.
- Section 2–3 (`CompactRelaxationsOfOPF.tex:241-356`): `quadMat`, `linVec`, `rhsVal`,
  `lambdaMinPos`, `lambdaMinNeg`, `compactIneqOne`, `compactIneqTwo`, `paramObj`,
  `IsOPFFamilyFeasible`, `opfFamilyOptVal`, `InOPFMcCormick`, `IsRelaxedOPFFeasible`,
  `relaxedOPFOptVal`.
- Section 4 (`CompactRelaxationsOfOPF.tex:365-475`): `IsBestRelaxParamFeasible`,
  `bestRelaxOptVal`, `liftYBlock`, `sdpObjective`, `IsSDPFeasible`, `sdpOptVal`,
  `HasSDPPrimalSlater`, `OPFDualVars`, `dualBlockMatrix`, `IsSDPDualFeasible`,
  `sdpDualObjective`, `sdpDualOptVal`.

## Formalization Notes

In `(D)` (`CompactRelaxationsOfOPF.tex:470-471`), `c` has length `2 |N_g|` (not `|N_g| + 2n`) and
all six inequality multipliers (`\overline{\gamma}, \underline{\gamma}, \overline{\theta}^p,
\underline{\theta}^p, \overline{\theta}^q, \underline{\theta}^q`) are nonnegative as used in the
proof at lines 483 and 486; both are formalized faithfully here (`IsSDPDualFeasible`).
-/

public section

open Matrix PaperLib

namespace Papers.arxiv_2105_00453

/-- Bus index type `N_g ⊔ N_d` partitioning generator buses (`inl`) and load-only buses (`inr`). -/
abbrev Bus (Ng Nd : Type*) := Ng ⊕ Nd

/-- Rectangular voltage variable index `(e, f) ∈ ℝ^{2n}`. -/
abbrev XVar (Ng Nd : Type*) := Bus Ng Nd ⊕ Bus Ng Nd

/-- Power generation variable index `(p, q) ∈ ℝ^{2|N_g|}`. -/
abbrev YVar (Ng : Type*) := Ng ⊕ Ng

/-- Compact constraint index `(N_g ⊕ N_d) ⊕ (N_g ⊕ N_d)` for active (`inl`) and reactive (`inr`)
power balance constraints at every bus. -/
abbrev Constr (Ng Nd : Type*) := Bus Ng Nd ⊕ Bus Ng Nd

/-- Optimal Power Flow problem instance over generator buses `Ng` and load-only buses `Nd`. -/
@[ext]
structure OPFProblem (Ng Nd : Type*) where
  /-- Electrical transmission graph `G = (N, E)` on `N = N_g ⊔ N_d`. -/
  graph : SimpleGraph (Bus Ng Nd)
  /-- Shunt conductance `r_{i,i}` at each bus. -/
  shuntG : Bus Ng Nd → ℝ
  /-- Shunt susceptance `i_{i,i}` at each bus. -/
  shuntB : Bus Ng Nd → ℝ
  /-- Line conductance `R_{i,k}` for adjacent buses. -/
  lineG : Bus Ng Nd → Bus Ng Nd → ℝ
  /-- Line susceptance `I_{i,k}` for adjacent buses. -/
  lineB : Bus Ng Nd → Bus Ng Nd → ℝ
  /-- Active power load demand `p_i` at each bus. -/
  pLoad : Bus Ng Nd → ℝ
  /-- Reactive power load demand `q_i` at each bus. -/
  qLoad : Bus Ng Nd → ℝ
  /-- Diagonal quadratic generation cost coefficients `C_{i,i}`. -/
  costQuad : Ng → ℝ
  /-- Linear generation cost coefficients `c_i`. -/
  costLin : Ng → ℝ
  /-- Lower voltage magnitude squared bounds `v̲_i`. -/
  vMin : Bus Ng Nd → ℝ
  /-- Upper voltage magnitude squared bounds `v̄_i`. -/
  vMax : Bus Ng Nd → ℝ
  /-- Lower active generation bounds `p̲_i`. -/
  pMin : Ng → ℝ
  /-- Upper active generation bounds `p̄_i`. -/
  pMax : Ng → ℝ
  /-- Lower reactive generation bounds `q̲_i`. -/
  qMin : Ng → ℝ
  /-- Upper reactive generation bounds `q̄_i`. -/
  qMax : Ng → ℝ

/-- Map an `XVar` index `(e_b or f_b)` back to its underlying bus `b`. -/
abbrev busOfXVar {Ng Nd : Type*} : XVar Ng Nd → Bus Ng Nd
  | Sum.inl b => b
  | Sum.inr b => b

/-- Classical diagonal matrix wrapper avoiding unnecessary `[DecidableEq]` arguments in
signatures. -/
noncomputable def diagMatrix {ι : Type*} (d : ι → ℝ) : Matrix ι ι ℝ :=
  let _ := Classical.decEq ι
  Matrix.diagonal d

@[simp, grind =] lemma diagMatrix_eq_diagonal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    diagMatrix d = Matrix.diagonal d := by
  ext i j
  unfold diagMatrix
  simp only [Matrix.diagonal, Matrix.of_apply]
  split_ifs <;> rfl

lemma diagMatrix_apply_same {ι : Type*} (d : ι → ℝ) (i : ι) :
    diagMatrix d i i = d i := by
  classical
  simp

lemma diagMatrix_apply_ne {ι : Type*} (d : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    diagMatrix d i j = 0 := by
  classical
  simp [hij]

private lemma sum_xvar_eq {Ng Nd : Type*} [Fintype Ng] [Fintype Nd] (g : XVar Ng Nd → ℝ) :
    ∑ x : XVar Ng Nd, g x = ∑ b : Bus Ng Nd, (g (Sum.inl b) + g (Sum.inr b)) := by
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib]

section CoreFormulation

section BusSums

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

/-- Diagonal real admittance `R_{i,i} = r_{i,i} - ∑_{k ∈ δ(i)} R_{i,k}`. -/
noncomputable def OPFProblem.diagR (P : OPFProblem Ng Nd) (b : Bus Ng Nd) : ℝ :=
  let _ := Classical.decRel P.graph.Adj
  P.shuntG b - ∑ k ∈ P.graph.neighborFinset b, P.lineG b k

lemma OPFProblem.diagR_eq (P : OPFProblem Ng Nd) (b : Bus Ng Nd) [DecidableRel P.graph.Adj] :
    P.diagR b = P.shuntG b - ∑ k ∈ P.graph.neighborFinset b, P.lineG b k := by
  classical
  unfold OPFProblem.diagR
  exact congrArg (fun S ↦ P.shuntG b - ∑ k ∈ S, P.lineG b k)
    (Finset.ext fun k ↦ by simp [SimpleGraph.mem_neighborFinset])

/-- Diagonal imaginary admittance `I_{i,i} = i_{i,i} - ∑_{k ∈ δ(i)} I_{i,k}`. -/
noncomputable def OPFProblem.diagI (P : OPFProblem Ng Nd) (b : Bus Ng Nd) : ℝ :=
  let _ := Classical.decRel P.graph.Adj
  P.shuntB b - ∑ k ∈ P.graph.neighborFinset b, P.lineB b k

lemma OPFProblem.diagI_eq (P : OPFProblem Ng Nd) (b : Bus Ng Nd) [DecidableRel P.graph.Adj] :
    P.diagI b = P.shuntB b - ∑ k ∈ P.graph.neighborFinset b, P.lineB b k := by
  classical
  unfold OPFProblem.diagI
  exact congrArg (fun S ↦ P.shuntB b - ∑ k ∈ S, P.lineB b k)
    (Finset.ext fun k ↦ by simp [SimpleGraph.mem_neighborFinset])

/-- Active power flow quadratic form at bus `b` from the right-hand side of Eqs. (1)–(2). -/
noncomputable def OPFProblem.activeFlow (P : OPFProblem Ng Nd) (b : Bus Ng Nd)
    (e f : Bus Ng Nd → ℝ) : ℝ :=
  let _ := Classical.decRel P.graph.Adj
  P.diagR b * (e b ^ 2 + f b ^ 2) +
    ∑ k ∈ P.graph.neighborFinset b,
      (P.lineG b k * (e b * e k + f b * f k) - P.lineB b k * (e b * f k - e k * f b))

lemma OPFProblem.activeFlow_eq (P : OPFProblem Ng Nd) (b : Bus Ng Nd) [DecidableRel P.graph.Adj]
    (e f : Bus Ng Nd → ℝ) :
    P.activeFlow b e f = P.diagR b * (e b ^ 2 + f b ^ 2) +
      ∑ k ∈ P.graph.neighborFinset b,
        (P.lineG b k * (e b * e k + f b * f k) - P.lineB b k * (e b * f k - e k * f b)) := by
  classical
  unfold OPFProblem.activeFlow
  exact congrArg
    (fun S ↦ P.diagR b * (e b ^ 2 + f b ^ 2) +
      ∑ k ∈ S, (P.lineG b k * (e b * e k + f b * f k) - P.lineB b k * (e b * f k - e k * f b)))
    (Finset.ext fun k ↦ by simp [SimpleGraph.mem_neighborFinset])

/-- Reactive power flow quadratic form at bus `b` from the right-hand side of Eqs. (3)–(4). -/
noncomputable def OPFProblem.reactiveFlow (P : OPFProblem Ng Nd) (b : Bus Ng Nd)
    (e f : Bus Ng Nd → ℝ) : ℝ :=
  let _ := Classical.decRel P.graph.Adj;
  -P.diagI b * (e b ^ 2 + f b ^ 2) +
    ∑ k ∈ P.graph.neighborFinset b,
      (-P.lineB b k * (e b * e k + f b * f k) - P.lineG b k * (e b * f k - e k * f b))

lemma OPFProblem.reactiveFlow_eq (P : OPFProblem Ng Nd) (b : Bus Ng Nd)
    [DecidableRel P.graph.Adj] (e f : Bus Ng Nd → ℝ) :
    P.reactiveFlow b e f = -P.diagI b * (e b ^ 2 + f b ^ 2) +
      ∑ k ∈ P.graph.neighborFinset b,
        (-P.lineB b k * (e b * e k + f b * f k) - P.lineG b k * (e b * f k - e k * f b)) := by
  classical
  unfold OPFProblem.reactiveFlow
  exact congrArg
    (fun S ↦ -P.diagI b * (e b ^ 2 + f b ^ 2) +
      ∑ k ∈ S, (-P.lineB b k * (e b * e k + f b * f k) - P.lineG b k * (e b * f k - e k * f b)))
    (Finset.ext fun k ↦ by simp [SimpleGraph.mem_neighborFinset])

end BusSums

section ObjOnly

variable {Ng Nd : Type*} [Fintype Ng]

/-- Quadratic separable generation cost objective `h(p) = ∑_{i ∈ N_g} (C_{i,i} p_i^2 + c_i p_i)`.
-/
def OPFProblem.opfObjective (P : OPFProblem Ng Nd) (p : Ng → ℝ) : ℝ :=
  ∑ i : Ng, (P.costQuad i * p i ^ 2 + P.costLin i * p i)

lemma OPFProblem.opfObjective_def (P : OPFProblem Ng Nd) (p : Ng → ℝ) :
    P.opfObjective p = ∑ i : Ng, (P.costQuad i * p i ^ 2 + P.costLin i * p i) := by rfl

@[simp, grind =] lemma OPFProblem.opfObjective_apply (P : OPFProblem Ng Nd) (p : Ng → ℝ) :
    P.opfObjective p = ∑ i : Ng, (P.costQuad i * p i ^ 2 + P.costLin i * p i) := by rfl

end ObjOnly

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

/-- Feasibility predicate for the rectangular OPF formulation `(OPF)` (Constraints (1)–(8)). -/
def OPFProblem.IsOPFFeasible (P : OPFProblem Ng Nd) (e f : Bus Ng Nd → ℝ)
    (p q : Ng → ℝ) : Prop :=
  (∀ i : Ng, p i - P.pLoad (Sum.inl i) = P.activeFlow (Sum.inl i) e f) ∧
  (∀ j : Nd, -P.pLoad (Sum.inr j) = P.activeFlow (Sum.inr j) e f) ∧
  (∀ i : Ng, q i - P.qLoad (Sum.inl i) = P.reactiveFlow (Sum.inl i) e f) ∧
  (∀ j : Nd, -P.qLoad (Sum.inr j) = P.reactiveFlow (Sum.inr j) e f) ∧
  (∀ b : Bus Ng Nd, P.vMin b ≤ e b ^ 2 + f b ^ 2 ∧ e b ^ 2 + f b ^ 2 ≤ P.vMax b) ∧
  (∀ i : Ng, P.pMin i ≤ p i ∧ p i ≤ P.pMax i) ∧
  (∀ i : Ng, P.qMin i ≤ q i ∧ q i ≤ P.qMax i)

lemma OPFProblem.isOPFFeasible_def (P : OPFProblem Ng Nd) (e f : Bus Ng Nd → ℝ)
    (p q : Ng → ℝ) :
    P.IsOPFFeasible e f p q =
      ((∀ i : Ng, p i - P.pLoad (Sum.inl i) = P.activeFlow (Sum.inl i) e f) ∧
       (∀ j : Nd, -P.pLoad (Sum.inr j) = P.activeFlow (Sum.inr j) e f) ∧
       (∀ i : Ng, q i - P.qLoad (Sum.inl i) = P.reactiveFlow (Sum.inl i) e f) ∧
       (∀ j : Nd, -P.qLoad (Sum.inr j) = P.reactiveFlow (Sum.inr j) e f) ∧
       (∀ b : Bus Ng Nd, P.vMin b ≤ e b ^ 2 + f b ^ 2 ∧ e b ^ 2 + f b ^ 2 ≤ P.vMax b) ∧
       (∀ i : Ng, P.pMin i ≤ p i ∧ p i ≤ P.pMax i) ∧
       (∀ i : Ng, P.qMin i ≤ q i ∧ q i ≤ P.qMax i)) := by rfl

@[simp, grind =] lemma OPFProblem.isOPFFeasible_iff (P : OPFProblem Ng Nd)
    (e f : Bus Ng Nd → ℝ) (p q : Ng → ℝ) :
    P.IsOPFFeasible e f p q ↔
      (∀ i : Ng, p i - P.pLoad (Sum.inl i) = P.activeFlow (Sum.inl i) e f) ∧
      (∀ j : Nd, -P.pLoad (Sum.inr j) = P.activeFlow (Sum.inr j) e f) ∧
      (∀ i : Ng, q i - P.qLoad (Sum.inl i) = P.reactiveFlow (Sum.inl i) e f) ∧
      (∀ j : Nd, -P.qLoad (Sum.inr j) = P.reactiveFlow (Sum.inr j) e f) ∧
      (∀ b : Bus Ng Nd, P.vMin b ≤ e b ^ 2 + f b ^ 2 ∧ e b ^ 2 + f b ^ 2 ≤ P.vMax b) ∧
      (∀ i : Ng, P.pMin i ≤ p i ∧ p i ≤ P.pMax i) ∧
      (∀ i : Ng, P.qMin i ≤ q i ∧ q i ≤ P.qMax i) := by rfl

/-- Extended-real optimal value `v(OPF)` (`⊤` when infeasible). -/
noncomputable def OPFProblem.opfOptVal (P : OPFProblem Ng Nd) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) ''
    {r | ∃ e f p q, P.IsOPFFeasible e f p q ∧ P.opfObjective p = r})

lemma OPFProblem.opfOptVal_def (P : OPFProblem Ng Nd) :
    P.opfOptVal = sInf ((fun r : ℝ ↦ (r : EReal)) ''
      {r | ∃ e f p q, P.IsOPFFeasible e f p q ∧ P.opfObjective p = r}) := by rfl

theorem OPFProblem.opfOptVal_le_of_feasible {P : OPFProblem Ng Nd} {e f : Bus Ng Nd → ℝ}
    {p q : Ng → ℝ} (h : P.IsOPFFeasible e f p q) :
    P.opfOptVal ≤ (P.opfObjective p : EReal) :=
  sInf_le ⟨P.opfObjective p, ⟨e, f, p, q, h, rfl⟩, rfl⟩

theorem OPFProblem.le_opfOptVal_iff {P : OPFProblem Ng Nd} {v : EReal} :
    v ≤ P.opfOptVal ↔
      ∀ e f p q, P.IsOPFFeasible e f p q → v ≤ (P.opfObjective p : EReal) := by
  rw [OPFProblem.opfOptVal_def, le_sInf_iff, Set.forall_mem_image]
  refine ⟨fun h e f p q hf ↦ h ⟨e, f, p, q, hf, rfl⟩, ?_⟩
  rintro h _ ⟨e, f, p, q, hf, rfl⟩
  exact h e f p q hf

end CoreFormulation

section CompactMatrices

section CompactFull

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

private noncomputable def rawActiveMat (P : OPFProblem Ng Nd) (b : Bus Ng Nd) :
    Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ :=
  let _ := Classical.decEq (Bus Ng Nd)
  let _ := Classical.decRel P.graph.Adj
  Matrix.of fun u v ↦ match u, v with
    | Sum.inl i, Sum.inl j =>
      (if i = b ∧ j = b then -P.diagR b else 0) +
        (if i = b ∧ P.graph.Adj b j then -P.lineG b j else 0)
    | Sum.inr i, Sum.inr j =>
      (if i = b ∧ j = b then -P.diagR b else 0) +
        (if i = b ∧ P.graph.Adj b j then -P.lineG b j else 0)
    | Sum.inl i, Sum.inr j =>
      if i = b ∧ P.graph.Adj b j then P.lineB b j else 0
    | Sum.inr i, Sum.inl j =>
      if i = b ∧ P.graph.Adj b j then -P.lineB b j else 0

private noncomputable def rawReactiveMat (P : OPFProblem Ng Nd) (b : Bus Ng Nd) :
    Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ :=
  let _ := Classical.decEq (Bus Ng Nd)
  let _ := Classical.decRel P.graph.Adj
  Matrix.of fun u v ↦ match u, v with
    | Sum.inl i, Sum.inl j =>
      (if i = b ∧ j = b then P.diagI b else 0) +
        (if i = b ∧ P.graph.Adj b j then P.lineB b j else 0)
    | Sum.inr i, Sum.inr j =>
      (if i = b ∧ j = b then P.diagI b else 0) +
        (if i = b ∧ P.graph.Adj b j then P.lineB b j else 0)
    | Sum.inl i, Sum.inr j =>
      if i = b ∧ P.graph.Adj b j then P.lineG b j else 0
    | Sum.inr i, Sum.inl j =>
      if i = b ∧ P.graph.Adj b j then -P.lineG b j else 0

private noncomputable def rawQuadMat (P : OPFProblem Ng Nd) :
    Constr Ng Nd → Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ
  | Sum.inl b => rawActiveMat P b
  | Sum.inr b => rawReactiveMat P b

/-- Symmetric quadratic-form matrix `A_r ∈ S_{2n}` of compact constraint `r ∈ C`. -/
noncomputable def OPFProblem.quadMat (P : OPFProblem Ng Nd) (r : Constr Ng Nd) :
    Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ :=
  (1 / 2 : ℝ) • (rawQuadMat P r + (rawQuadMat P r)ᵀ)

private lemma OPFProblem.quadMat_def (P : OPFProblem Ng Nd) (r : Constr Ng Nd) :
    P.quadMat r = (1 / 2 : ℝ) • (rawQuadMat P r + (rawQuadMat P r)ᵀ) := by rfl

/-- Symmetry of `P.quadMat r`. -/
theorem OPFProblem.isSymm_quadMat (P : OPFProblem Ng Nd) (r : Constr Ng Nd) :
    (P.quadMat r).IsSymm := by
  rw [P.quadMat_def r, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

/-- Hermitianness of `P.quadMat r`. -/
theorem OPFProblem.isHermitian_quadMat (P : OPFProblem Ng Nd) (r : Constr Ng Nd) :
    (P.quadMat r).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (P.isSymm_quadMat r)

end CompactFull

section LinAndRhs

variable {Ng Nd : Type*}

/-- Linear coefficient vector `a_r ∈ ℝ^{2|N_g|}` of compact constraint `r ∈ C`. -/
noncomputable def OPFProblem.linVec (_P : OPFProblem Ng Nd) : Constr Ng Nd → YVar Ng → ℝ
  | Sum.inl (Sum.inl i) =>
    let _ := Classical.decEq Ng
    fun y ↦ match y with | Sum.inl j => if j = i then 1 else 0 | Sum.inr _ => 0
  | Sum.inl (Sum.inr _) => fun _ ↦ 0
  | Sum.inr (Sum.inl i) =>
    let _ := Classical.decEq Ng
    fun y ↦ match y with | Sum.inl _ => 0 | Sum.inr j => if j = i then 1 else 0
  | Sum.inr (Sum.inr _) => fun _ ↦ 0

lemma OPFProblem.linVec_dotProduct [Fintype Ng] (P : OPFProblem Ng Nd) (p q : Ng → ℝ) :
    (∀ i : Ng, P.linVec (Sum.inl (Sum.inl i)) ⬝ᵥ Sum.elim p q = p i) ∧
    (∀ j : Nd, P.linVec (Sum.inl (Sum.inr j)) ⬝ᵥ Sum.elim p q = 0) ∧
    (∀ i : Ng, P.linVec (Sum.inr (Sum.inl i)) ⬝ᵥ Sum.elim p q = q i) ∧
    (∀ j : Nd, P.linVec (Sum.inr (Sum.inr j)) ⬝ᵥ Sum.elim p q = 0) := by
  classical
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [OPFProblem.linVec, dotProduct, Fintype.sum_sum_type]
  · simp [OPFProblem.linVec, dotProduct]
  · simp [OPFProblem.linVec, dotProduct, Fintype.sum_sum_type]
  · simp [OPFProblem.linVec, dotProduct]

/-- Right-hand side scalar `b_r ∈ ℝ` of compact constraint `r ∈ C`. -/
def OPFProblem.rhsVal (P : OPFProblem Ng Nd) : Constr Ng Nd → ℝ
  | Sum.inl b => P.pLoad b
  | Sum.inr b => P.qLoad b

@[simp, grind =] lemma OPFProblem.rhsVal_inl (P : OPFProblem Ng Nd) (b : Bus Ng Nd) :
    P.rhsVal (Sum.inl b) = P.pLoad b := by rfl

@[simp, grind =] lemma OPFProblem.rhsVal_inr (P : OPFProblem Ng Nd) (b : Bus Ng Nd) :
    P.rhsVal (Sum.inr b) = P.qLoad b := by rfl

end LinAndRhs

section QuadFormLemmas

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

private lemma sum_ite_adj_eq_neighborFinset (G : SimpleGraph (Bus Ng Nd)) (b : Bus Ng Nd)
    [DecidableRel G.Adj] (g : Bus Ng Nd → ℝ) :
    ∑ k : Bus Ng Nd, (if G.Adj b k then g k else 0) = ∑ k ∈ G.neighborFinset b, g k := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp [SimpleGraph.mem_neighborFinset]

private lemma rawActiveMat_quad (P : OPFProblem Ng Nd) (b : Bus Ng Nd) (e f : Bus Ng Nd → ℝ) :
    Sum.elim e f ⬝ᵥ (rawActiveMat P b *ᵥ Sum.elim e f) = -P.activeFlow b e f := by
  classical
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_xvar_eq]
  have he : ∑ x : Bus Ng Nd, e x * ∑ y : XVar Ng Nd,
      rawActiveMat P b (Sum.inl x) y * Sum.elim e f y =
      -P.diagR b * e b ^ 2 +
        ∑ y ∈ P.graph.neighborFinset b,
          (-P.lineG b y * (e b * e y) + P.lineB b y * (e b * f y)) := by
    rw [Finset.sum_eq_single b]
    · rw [sum_xvar_eq]
      simp only [rawActiveMat, Matrix.of_apply, true_and, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_add_distrib, ite_mul, zero_mul, add_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [sum_ite_adj_eq_neighborFinset P.graph b (fun y ↦ -P.lineG b y * e y),
        sum_ite_adj_eq_neighborFinset P.graph b (fun y ↦ P.lineB b y * f y)]
      have h1 : e b * ((-P.diagR b * e b + ∑ x ∈ P.graph.neighborFinset b, -P.lineG b x * e x) +
          ∑ x ∈ P.graph.neighborFinset b, P.lineB b x * f x) =
          -P.diagR b * e b ^ 2 +
            (e b * ∑ x ∈ P.graph.neighborFinset b, -P.lineG b x * e x +
             e b * ∑ x ∈ P.graph.neighborFinset b, P.lineB b x * f x) := by ring
      rw [h1, Finset.mul_sum, Finset.mul_sum]
      refine congrArg (-P.diagR b * e b ^ 2 + ·)
        (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
          (Finset.sum_congr rfl fun k _ ↦ by ring))
    · intro x _ hxb
      simp [rawActiveMat, hxb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  have hf : ∑ x : Bus Ng Nd, f x * ∑ y : XVar Ng Nd,
      rawActiveMat P b (Sum.inr x) y * Sum.elim e f y =
      -P.diagR b * f b ^ 2 +
        ∑ y ∈ P.graph.neighborFinset b,
          (-P.lineB b y * (f b * e y) - P.lineG b y * (f b * f y)) := by
    rw [Finset.sum_eq_single b]
    · rw [sum_xvar_eq]
      simp only [rawActiveMat, Matrix.of_apply, true_and, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_add_distrib, ite_mul, zero_mul, add_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [sum_ite_adj_eq_neighborFinset P.graph b (fun y ↦ -P.lineB b y * e y),
        sum_ite_adj_eq_neighborFinset P.graph b (fun y ↦ -P.lineG b y * f y)]
      have h1 : f b * (∑ x ∈ P.graph.neighborFinset b, -P.lineB b x * e x +
          (-P.diagR b * f b + ∑ x ∈ P.graph.neighborFinset b, -P.lineG b x * f x)) =
          -P.diagR b * f b ^ 2 +
            (f b * ∑ x ∈ P.graph.neighborFinset b, -P.lineB b x * e x +
             f b * ∑ x ∈ P.graph.neighborFinset b, -P.lineG b x * f x) := by ring
      rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine congrArg (-P.diagR b * f b ^ 2 + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
    · intro x _ hxb
      simp [rawActiveMat, hxb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  rw [he, hf, P.activeFlow_eq]
  have hcomb : (∑ y ∈ P.graph.neighborFinset b,
        (-P.lineG b y * (e b * e y) + P.lineB b y * (e b * f y))) +
      (∑ y ∈ P.graph.neighborFinset b,
        (-P.lineB b y * (f b * e y) - P.lineG b y * (f b * f y))) =
      -∑ y ∈ P.graph.neighborFinset b,
        (P.lineG b y * (e b * e y + f b * f y) - P.lineB b y * (e b * f y - e y * f b)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

private lemma rawReactiveMat_quad (P : OPFProblem Ng Nd) (b : Bus Ng Nd) (e f : Bus Ng Nd → ℝ) :
    Sum.elim e f ⬝ᵥ (rawReactiveMat P b *ᵥ Sum.elim e f) = -P.reactiveFlow b e f := by
  classical
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_xvar_eq]
  have he : ∑ x : Bus Ng Nd, e x * ∑ y : XVar Ng Nd,
      rawReactiveMat P b (Sum.inl x) y * Sum.elim e f y =
      P.diagI b * e b ^ 2 +
        ∑ y ∈ P.graph.neighborFinset b,
          (P.lineB b y * (e b * e y) + P.lineG b y * (e b * f y)) := by
    rw [Finset.sum_eq_single b]
    · rw [sum_xvar_eq]
      simp only [rawReactiveMat, Matrix.of_apply, true_and, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_add_distrib, ite_mul, zero_mul, add_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [sum_ite_adj_eq_neighborFinset P.graph b (fun y ↦ P.lineB b y * e y),
        sum_ite_adj_eq_neighborFinset P.graph b (fun y ↦ P.lineG b y * f y)]
      have h1 : e b * ((P.diagI b * e b + ∑ x ∈ P.graph.neighborFinset b, P.lineB b x * e x) +
          ∑ x ∈ P.graph.neighborFinset b, P.lineG b x * f x) =
          P.diagI b * e b ^ 2 +
            (e b * ∑ x ∈ P.graph.neighborFinset b, P.lineB b x * e x +
             e b * ∑ x ∈ P.graph.neighborFinset b, P.lineG b x * f x) := by ring
      rw [h1, Finset.mul_sum, Finset.mul_sum]
      refine congrArg (P.diagI b * e b ^ 2 + ·)
        (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
          (Finset.sum_congr rfl fun k _ ↦ by ring))
    · intro x _ hxb
      simp [rawReactiveMat, hxb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  have hf : ∑ x : Bus Ng Nd, f x * ∑ y : XVar Ng Nd,
      rawReactiveMat P b (Sum.inr x) y * Sum.elim e f y =
      P.diagI b * f b ^ 2 +
        ∑ y ∈ P.graph.neighborFinset b,
          (-P.lineG b y * (f b * e y) + P.lineB b y * (f b * f y)) := by
    rw [Finset.sum_eq_single b]
    · rw [sum_xvar_eq]
      simp only [rawReactiveMat, Matrix.of_apply, true_and, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_add_distrib, ite_mul, zero_mul, add_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [sum_ite_adj_eq_neighborFinset P.graph b (fun y ↦ -P.lineG b y * e y),
        sum_ite_adj_eq_neighborFinset P.graph b (fun y ↦ P.lineB b y * f y)]
      have h1 : f b * (∑ x ∈ P.graph.neighborFinset b, -P.lineG b x * e x +
          (P.diagI b * f b + ∑ x ∈ P.graph.neighborFinset b, P.lineB b x * f x)) =
          P.diagI b * f b ^ 2 +
            (f b * ∑ x ∈ P.graph.neighborFinset b, -P.lineG b x * e x +
             f b * ∑ x ∈ P.graph.neighborFinset b, P.lineB b x * f x) := by ring
      rw [h1, Finset.mul_sum, Finset.mul_sum]
      refine congrArg (P.diagI b * f b ^ 2 + ·)
        (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
          (Finset.sum_congr rfl fun k _ ↦ by ring))
    · intro x _ hxb
      simp [rawReactiveMat, hxb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  rw [he, hf, P.reactiveFlow_eq]
  have hcomb : (∑ y ∈ P.graph.neighborFinset b,
        (P.lineB b y * (e b * e y) + P.lineG b y * (e b * f y))) +
      (∑ y ∈ P.graph.neighborFinset b,
        (-P.lineG b y * (f b * e y) + P.lineB b y * (f b * f y))) =
      -∑ y ∈ P.graph.neighborFinset b,
        (-P.lineB b y * (e b * e y + f b * f y) - P.lineG b y * (e b * f y - e y * f b)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Exact trace-rank-one identity `⟨A, x xᵀ⟩ = x ⬝ᵥ (A *ᵥ x)` for symmetric `A`. -/
theorem symmTraceInner_vecMulVec {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x : ι → ℝ) :
    Matrix.symmTraceInner A (Matrix.vecMulVec x x) = x ⬝ᵥ (A *ᵥ x) := by
  simp only [Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply j i]
  ring

/-- Quadratic-form identity for `P.quadMat r` at `x = (e, f)`. -/
theorem OPFProblem.quadMat_dotProduct_mulVec (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    (e f : Bus Ng Nd → ℝ) :
    Sum.elim e f ⬝ᵥ (P.quadMat r *ᵥ Sum.elim e f) =
      match r with
      | Sum.inl b => -P.activeFlow b e f
      | Sum.inr b => -P.reactiveFlow b e f := by
  rw [OPFProblem.quadMat_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.add_mulVec, dotProduct_add]
  have hcomm : Sum.elim e f ⬝ᵥ ((rawQuadMat P r)ᵀ *ᵥ Sum.elim e f) =
      Sum.elim e f ⬝ᵥ (rawQuadMat P r *ᵥ Sum.elim e f) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  rw [hcomm, ← two_mul]
  have hhalf : (1 / 2 : ℝ) * (2 * (Sum.elim e f ⬝ᵥ (rawQuadMat P r *ᵥ Sum.elim e f))) =
      Sum.elim e f ⬝ᵥ (rawQuadMat P r *ᵥ Sum.elim e f) := by ring
  rw [hhalf]
  cases r with
  | inl b => exact rawActiveMat_quad P b e f
  | inr b => exact rawReactiveMat_quad P b e f

/-- Rank-one trace identity `⟨A_r, x xᵀ⟩` at `x = (e, f)`. -/
theorem OPFProblem.symmTraceInner_quadMat_vecMulVec (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    (e f : Bus Ng Nd → ℝ) :
    Matrix.symmTraceInner (P.quadMat r) (Matrix.vecMulVec (Sum.elim e f) (Sum.elim e f)) =
      match r with
      | Sum.inl b => -P.activeFlow b e f
      | Sum.inr b => -P.reactiveFlow b e f := by
  rw [symmTraceInner_vecMulVec (P.isSymm_quadMat r), P.quadMat_dotProduct_mulVec]

private lemma symmTraceInner_quadMat_of_isSymm_classical (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    {X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ} (hX : X.IsSymm) :
    let _ := Classical.decRel P.graph.Adj
    Matrix.symmTraceInner (P.quadMat r) X =
      match r with
      | Sum.inl b =>
        -P.diagR b * (X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b)) -
          ∑ k ∈ P.graph.neighborFinset b,
            (P.lineG b k * (X (Sum.inl b) (Sum.inl k) + X (Sum.inr b) (Sum.inr k)) -
             P.lineB b k * (X (Sum.inl b) (Sum.inr k) - X (Sum.inl k) (Sum.inr b)))
      | Sum.inr b =>
        P.diagI b * (X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b)) +
          ∑ k ∈ P.graph.neighborFinset b,
            (P.lineB b k * (X (Sum.inl b) (Sum.inl k) + X (Sum.inr b) (Sum.inr k)) +
             P.lineG b k * (X (Sum.inl b) (Sum.inr k) - X (Sum.inl k) (Sum.inr b))) := by
  classical
  have hhalf : Matrix.symmTraceInner (P.quadMat r) X =
      Matrix.symmTraceInner (rawQuadMat P r) X := by
    rw [OPFProblem.quadMat_def, Matrix.symmTraceInner_smul_left, Matrix.symmTraceInner_add_left]
    have htr : Matrix.symmTraceInner (rawQuadMat P r)ᵀ X =
        Matrix.symmTraceInner (rawQuadMat P r) X := by
      simp only [Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hX.apply v u]
    rw [htr, ← two_mul]; ring
  rw [hhalf]
  cases r with
  | inl b =>
    simp only [rawQuadMat, Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply]
    rw [sum_xvar_eq]
    have h1 :
        ∑ x : Bus Ng Nd, ∑ v : XVar Ng Nd, rawActiveMat P b (Sum.inl x) v * X v (Sum.inl x) =
        -P.diagR b * X (Sum.inl b) (Sum.inl b) +
          ∑ k ∈ P.graph.neighborFinset b,
            (-P.lineG b k * X (Sum.inl b) (Sum.inl k) +
              P.lineB b k * X (Sum.inl b) (Sum.inr k)) := by
      rw [Finset.sum_eq_single b]
      · rw [sum_xvar_eq]
        simp only [rawActiveMat, Matrix.of_apply, true_and, ite_mul, zero_mul, add_mul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [sum_ite_adj_eq_neighborFinset P.graph b
            (fun y ↦ -P.lineG b y * X (Sum.inl y) (Sum.inl b)),
          sum_ite_adj_eq_neighborFinset P.graph b
            (fun y ↦ P.lineB b y * X (Sum.inr y) (Sum.inl b))]
        have hs1 : ∑ k ∈ P.graph.neighborFinset b, -P.lineG b k * X (Sum.inl k) (Sum.inl b) =
            ∑ k ∈ P.graph.neighborFinset b, -P.lineG b k * X (Sum.inl b) (Sum.inl k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hX.apply (Sum.inl k) (Sum.inl b)]
        have hs2 : ∑ k ∈ P.graph.neighborFinset b, P.lineB b k * X (Sum.inr k) (Sum.inl b) =
            ∑ k ∈ P.graph.neighborFinset b, P.lineB b k * X (Sum.inl b) (Sum.inr k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hX.apply (Sum.inr k) (Sum.inl b)]
        rw [hs1, hs2, add_assoc, ← Finset.sum_add_distrib]
      · intro x _ hxb; simp [rawActiveMat, hxb]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    have h2 :
        ∑ x : Bus Ng Nd, ∑ v : XVar Ng Nd, rawActiveMat P b (Sum.inr x) v * X v (Sum.inr x) =
        -P.diagR b * X (Sum.inr b) (Sum.inr b) +
          ∑ k ∈ P.graph.neighborFinset b,
            (-P.lineB b k * X (Sum.inl k) (Sum.inr b) -
              P.lineG b k * X (Sum.inr b) (Sum.inr k)) := by
      rw [Finset.sum_eq_single b]
      · rw [sum_xvar_eq]
        simp only [rawActiveMat, Matrix.of_apply, true_and, ite_mul, zero_mul, add_mul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [sum_ite_adj_eq_neighborFinset P.graph b
            (fun y ↦ -P.lineB b y * X (Sum.inl y) (Sum.inr b)),
          sum_ite_adj_eq_neighborFinset P.graph b
            (fun y ↦ -P.lineG b y * X (Sum.inr y) (Sum.inr b))]
        have hs2 : ∑ k ∈ P.graph.neighborFinset b, -P.lineG b k * X (Sum.inr k) (Sum.inr b) =
            ∑ k ∈ P.graph.neighborFinset b, -P.lineG b k * X (Sum.inr b) (Sum.inr k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hX.apply (Sum.inr k) (Sum.inr b)]
        rw [hs2, add_left_comm, ← Finset.sum_add_distrib]
        exact congrArg (-P.diagR b * X (Sum.inr b) (Sum.inr b) + ·)
          (Finset.sum_congr rfl fun k _ ↦ by ring)
      · intro x _ hxb; simp [rawActiveMat, hxb]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    rw [Finset.sum_add_distrib, h1, h2]
    have hcomb : (∑ k ∈ P.graph.neighborFinset b,
          (-P.lineG b k * X (Sum.inl b) (Sum.inl k) +
            P.lineB b k * X (Sum.inl b) (Sum.inr k))) +
        (∑ k ∈ P.graph.neighborFinset b,
          (-P.lineB b k * X (Sum.inl k) (Sum.inr b) -
            P.lineG b k * X (Sum.inr b) (Sum.inr k))) =
        -∑ k ∈ P.graph.neighborFinset b,
          (P.lineG b k * (X (Sum.inl b) (Sum.inl k) + X (Sum.inr b) (Sum.inr k)) -
           P.lineB b k * (X (Sum.inl b) (Sum.inr k) - X (Sum.inl k) (Sum.inr b))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  | inr b =>
    simp only [rawQuadMat, Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply]
    rw [sum_xvar_eq]
    have h1 :
        ∑ x : Bus Ng Nd, ∑ v : XVar Ng Nd, rawReactiveMat P b (Sum.inl x) v * X v (Sum.inl x) =
        P.diagI b * X (Sum.inl b) (Sum.inl b) +
          ∑ k ∈ P.graph.neighborFinset b,
            (P.lineB b k * X (Sum.inl b) (Sum.inl k) +
              P.lineG b k * X (Sum.inl b) (Sum.inr k)) := by
      rw [Finset.sum_eq_single b]
      · rw [sum_xvar_eq]
        simp only [rawReactiveMat, Matrix.of_apply, true_and, ite_mul, zero_mul, add_mul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [sum_ite_adj_eq_neighborFinset P.graph b
            (fun y ↦ P.lineB b y * X (Sum.inl y) (Sum.inl b)),
          sum_ite_adj_eq_neighborFinset P.graph b
            (fun y ↦ P.lineG b y * X (Sum.inr y) (Sum.inl b))]
        have hs1 : ∑ k ∈ P.graph.neighborFinset b, P.lineB b k * X (Sum.inl k) (Sum.inl b) =
            ∑ k ∈ P.graph.neighborFinset b, P.lineB b k * X (Sum.inl b) (Sum.inl k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hX.apply (Sum.inl k) (Sum.inl b)]
        have hs2 : ∑ k ∈ P.graph.neighborFinset b, P.lineG b k * X (Sum.inr k) (Sum.inl b) =
            ∑ k ∈ P.graph.neighborFinset b, P.lineG b k * X (Sum.inl b) (Sum.inr k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hX.apply (Sum.inr k) (Sum.inl b)]
        rw [hs1, hs2, add_assoc, ← Finset.sum_add_distrib]
      · intro x _ hxb; simp [rawReactiveMat, hxb]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    have h2 :
        ∑ x : Bus Ng Nd, ∑ v : XVar Ng Nd, rawReactiveMat P b (Sum.inr x) v * X v (Sum.inr x) =
        P.diagI b * X (Sum.inr b) (Sum.inr b) +
          ∑ k ∈ P.graph.neighborFinset b,
            (-P.lineG b k * X (Sum.inl k) (Sum.inr b) +
              P.lineB b k * X (Sum.inr b) (Sum.inr k)) := by
      rw [Finset.sum_eq_single b]
      · rw [sum_xvar_eq]
        simp only [rawReactiveMat, Matrix.of_apply, true_and, ite_mul, zero_mul, add_mul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [sum_ite_adj_eq_neighborFinset P.graph b
            (fun y ↦ -P.lineG b y * X (Sum.inl y) (Sum.inr b)),
          sum_ite_adj_eq_neighborFinset P.graph b
            (fun y ↦ P.lineB b y * X (Sum.inr y) (Sum.inr b))]
        have hs2 : ∑ k ∈ P.graph.neighborFinset b, P.lineB b k * X (Sum.inr k) (Sum.inr b) =
            ∑ k ∈ P.graph.neighborFinset b, P.lineB b k * X (Sum.inr b) (Sum.inr k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hX.apply (Sum.inr k) (Sum.inr b)]
        rw [hs2, add_left_comm, ← Finset.sum_add_distrib]
      · intro x _ hxb; simp [rawReactiveMat, hxb]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    rw [Finset.sum_add_distrib, h1, h2]
    have hcomb : (∑ k ∈ P.graph.neighborFinset b,
          (P.lineB b k * X (Sum.inl b) (Sum.inl k) +
            P.lineG b k * X (Sum.inl b) (Sum.inr k))) +
        (∑ k ∈ P.graph.neighborFinset b,
          (-P.lineG b k * X (Sum.inl k) (Sum.inr b) +
            P.lineB b k * X (Sum.inr b) (Sum.inr k))) =
        ∑ k ∈ P.graph.neighborFinset b,
          (P.lineB b k * (X (Sum.inl b) (Sum.inl k) + X (Sum.inr b) (Sum.inr k)) +
           P.lineG b k * (X (Sum.inl b) (Sum.inr k) - X (Sum.inl k) (Sum.inr b))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith

/-- Expanded trace identity for `⟨A_r, X⟩` on any symmetric matrix `X`. -/
theorem OPFProblem.symmTraceInner_quadMat_of_isSymm (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    {X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ} (hX : X.IsSymm) [DecidableRel P.graph.Adj] :
    Matrix.symmTraceInner (P.quadMat r) X =
      match r with
      | Sum.inl b =>
        -P.diagR b * (X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b)) -
          ∑ k ∈ P.graph.neighborFinset b,
            (P.lineG b k * (X (Sum.inl b) (Sum.inl k) + X (Sum.inr b) (Sum.inr k)) -
             P.lineB b k * (X (Sum.inl b) (Sum.inr k) - X (Sum.inl k) (Sum.inr b)))
      | Sum.inr b =>
        P.diagI b * (X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b)) +
          ∑ k ∈ P.graph.neighborFinset b,
            (P.lineB b k * (X (Sum.inl b) (Sum.inl k) + X (Sum.inr b) (Sum.inr k)) +
             P.lineG b k * (X (Sum.inl b) (Sum.inr k) - X (Sum.inl k) (Sum.inr b))) := by
  classical
  rw [symmTraceInner_quadMat_of_isSymm_classical P r hX]
  cases r with
  | inl b =>
    exact congrArg
      (fun S ↦ -P.diagR b * (X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b)) -
        ∑ k ∈ S, (P.lineG b k * (X (Sum.inl b) (Sum.inl k) + X (Sum.inr b) (Sum.inr k)) -
          P.lineB b k * (X (Sum.inl b) (Sum.inr k) - X (Sum.inl k) (Sum.inr b))))
      (Finset.ext fun k ↦ by simp [SimpleGraph.mem_neighborFinset])
  | inr b =>
    exact congrArg
      (fun S ↦ P.diagI b * (X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b)) +
        ∑ k ∈ S, (P.lineB b k * (X (Sum.inl b) (Sum.inl k) + X (Sum.inr b) (Sum.inr k)) +
          P.lineG b k * (X (Sum.inl b) (Sum.inr k) - X (Sum.inl k) (Sum.inr b))))
      (Finset.ext fun k ↦ by simp [SimpleGraph.mem_neighborFinset])

/-- Compact constraints `⟨A_r, x xᵀ⟩ + a_rᵀ y = b_r` match Eqs. (1)–(4) identically. -/
theorem OPFProblem.compactEq_iff_powerBalance (P : OPFProblem Ng Nd) (e f : Bus Ng Nd → ℝ)
    (p q : Ng → ℝ) :
    (∀ r : Constr Ng Nd,
      Matrix.symmTraceInner (P.quadMat r) (Matrix.vecMulVec (Sum.elim e f) (Sum.elim e f)) +
        P.linVec r ⬝ᵥ Sum.elim p q = P.rhsVal r) ↔
      (∀ i : Ng, p i - P.pLoad (Sum.inl i) = P.activeFlow (Sum.inl i) e f) ∧
      (∀ j : Nd, -P.pLoad (Sum.inr j) = P.activeFlow (Sum.inr j) e f) ∧
      (∀ i : Ng, q i - P.qLoad (Sum.inl i) = P.reactiveFlow (Sum.inl i) e f) ∧
      (∀ j : Nd, -P.qLoad (Sum.inr j) = P.reactiveFlow (Sum.inr j) e f) := by
  obtain ⟨hp, hpd, hq, hqd⟩ := P.linVec_dotProduct p q
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := h (Sum.inl (Sum.inl i))
      rw [P.symmTraceInner_quadMat_vecMulVec, hp i, P.rhsVal_inl] at hi; linarith
    · have hj := h (Sum.inl (Sum.inr j))
      rw [P.symmTraceInner_quadMat_vecMulVec, hpd j, P.rhsVal_inl] at hj; linarith
    · have hi := h (Sum.inr (Sum.inl i))
      rw [P.symmTraceInner_quadMat_vecMulVec, hq i, P.rhsVal_inr] at hi; linarith
    · have hj := h (Sum.inr (Sum.inr j))
      rw [P.symmTraceInner_quadMat_vecMulVec, hqd j, P.rhsVal_inr] at hj; linarith
  · rintro ⟨h1, h2, h3, h4⟩ ((i | j) | (i | j)) <;>
      rw [P.symmTraceInner_quadMat_vecMulVec]
    · rw [hp i, P.rhsVal_inl]; linarith [h1 i]
    · rw [hpd j, P.rhsVal_inl]; linarith [h2 j]
    · rw [hq i, P.rhsVal_inr]; linarith [h3 i]
    · rw [hqd j, P.rhsVal_inr]; linarith [h4 j]

end QuadFormLemmas

end CompactMatrices

section FamilyAndRelaxation

section QuadPairDiff

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

/-- Sum of squared discrepancies `∑_{k} (x_k^2 - z_k)` used in Hammer–Rubin convexification. -/
def quadPairDiff (x z : XVar Ng Nd → ℝ) : ℝ :=
  ∑ k : XVar Ng Nd, (x k ^ 2 - z k)

lemma quadPairDiff_def (x z : XVar Ng Nd → ℝ) :
    quadPairDiff x z = ∑ k : XVar Ng Nd, (x k ^ 2 - z k) := by rfl

@[simp, grind =] lemma quadPairDiff_zero_left (z : XVar Ng Nd → ℝ) :
    quadPairDiff (0 : XVar Ng Nd → ℝ) z = -∑ k : XVar Ng Nd, z k := by
  simp [quadPairDiff_def]

lemma quadPairDiff_self_sq (x : XVar Ng Nd → ℝ) :
    quadPairDiff x (fun k ↦ x k ^ 2) = 0 := by
  simp [quadPairDiff_def]

end QuadPairDiff

section WithNonemptyBus

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd] [Nonempty (Bus Ng Nd)]

/-- Smallest eigenvalue `λ_r = λ_{min}(A_r)` of compact constraint matrix `A_r`. -/
noncomputable def OPFProblem.lambdaMinPos (P : OPFProblem Ng Nd) (r : Constr Ng Nd) : ℝ :=
  let _ := Classical.decEq (XVar Ng Nd)
  (P.isHermitian_quadMat r).minEigenvalue

lemma OPFProblem.lambdaMinPos_eq [inst : DecidableEq (XVar Ng Nd)] (P : OPFProblem Ng Nd)
    (r : Constr Ng Nd) :
    P.lambdaMinPos r = (P.isHermitian_quadMat r).minEigenvalue := by
  unfold OPFProblem.lambdaMinPos
  have hsub : ∀ d₁ d₂ : DecidableEq (XVar Ng Nd),
      (let _ := d₁; (P.isHermitian_quadMat r).minEigenvalue) =
      (let _ := d₂; (P.isHermitian_quadMat r).minEigenvalue) := by
    intro d₁ d₂; cases Subsingleton.elim d₁ d₂; rfl
  exact hsub _ inst

/-- Smallest eigenvalue `λ'_r = λ_{min}(-A_r)` of negated compact constraint matrix `-A_r`. -/
noncomputable def OPFProblem.lambdaMinNeg (P : OPFProblem Ng Nd) (r : Constr Ng Nd) : ℝ :=
  let _ := Classical.decEq (XVar Ng Nd)
  (P.isHermitian_quadMat r).neg.minEigenvalue

lemma OPFProblem.lambdaMinNeg_eq [inst : DecidableEq (XVar Ng Nd)] (P : OPFProblem Ng Nd)
    (r : Constr Ng Nd) :
    P.lambdaMinNeg r = (P.isHermitian_quadMat r).neg.minEigenvalue := by
  unfold OPFProblem.lambdaMinNeg
  have hsub : ∀ d₁ d₂ : DecidableEq (XVar Ng Nd),
      (let _ := d₁; (P.isHermitian_quadMat r).neg.minEigenvalue) =
      (let _ := d₂; (P.isHermitian_quadMat r).neg.minEigenvalue) := by
    intro d₁ d₂; cases Subsingleton.elim d₁ d₂; rfl
  exact hsub _ inst

/-- First convexified constraint LHS (Eq. (28) / Eqs. (20),(22),(24),(26)):
`⟨A_r, x xᵀ⟩ + a_rᵀ y - λ_r ∑ (x_k^2 - z_k) - b_r`. -/
noncomputable def OPFProblem.compactIneqOne (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) : ℝ :=
  Matrix.symmTraceInner (P.quadMat r) (Matrix.vecMulVec x x) + P.linVec r ⬝ᵥ y -
    P.lambdaMinPos r * quadPairDiff x z - P.rhsVal r

lemma OPFProblem.compactIneqOne_def (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.compactIneqOne r x y z =
      Matrix.symmTraceInner (P.quadMat r) (Matrix.vecMulVec x x) + P.linVec r ⬝ᵥ y -
        P.lambdaMinPos r * quadPairDiff x z - P.rhsVal r := by rfl

/-- Second convexified constraint LHS (Eq. (29) / Eqs. (21),(23),(25),(27)):
`⟨-A_r, x xᵀ⟩ - a_rᵀ y - λ'_r ∑ (x_k^2 - z_k) + b_r`. -/
noncomputable def OPFProblem.compactIneqTwo (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) : ℝ :=
  Matrix.symmTraceInner (-P.quadMat r) (Matrix.vecMulVec x x) - P.linVec r ⬝ᵥ y -
    P.lambdaMinNeg r * quadPairDiff x z + P.rhsVal r

lemma OPFProblem.compactIneqTwo_def (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.compactIneqTwo r x y z =
      Matrix.symmTraceInner (-P.quadMat r) (Matrix.vecMulVec x x) - P.linVec r ⬝ᵥ y -
        P.lambdaMinNeg r * quadPairDiff x z + P.rhsVal r := by rfl

end WithNonemptyBus

section ParamObjSec

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

/-- Parameterized objective function `h_{φ,γ'}(x, y, z)` (`CompactRelaxationsOfOPF.tex:366`). -/
noncomputable def OPFProblem.paramObj (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ' : XVar Ng Nd → ℝ) (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ)
    (z : XVar Ng Nd → ℝ) : ℝ :=
  P.opfObjective (y ∘ Sum.inl) +
    Matrix.symmTraceInner (∑ r : Constr Ng Nd, φ r • P.quadMat r + diagMatrix γ')
      (Matrix.vecMulVec x x) +
    ∑ r : Constr Ng Nd, φ r * (P.linVec r ⬝ᵥ y - P.rhsVal r) - γ' ⬝ᵥ z

lemma OPFProblem.paramObj_def (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ' : XVar Ng Nd → ℝ) (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ)
    (z : XVar Ng Nd → ℝ) :
    P.paramObj φ γ' x y z =
      P.opfObjective (y ∘ Sum.inl) +
        Matrix.symmTraceInner (∑ r : Constr Ng Nd, φ r • P.quadMat r + diagMatrix γ')
          (Matrix.vecMulVec x x) +
        ∑ r : Constr Ng Nd, φ r * (P.linVec r ⬝ᵥ y - P.rhsVal r) - γ' ⬝ᵥ z := by rfl

/-- Exact equality between the two forms of `h_{φ,γ}` (`L314` and `L366`) when `γ' = (γ, γ)`. -/
theorem OPFProblem.paramObj_symm_eq (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ : Bus Ng Nd → ℝ) (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.paramObj φ (Sum.elim γ γ) x y z =
      P.opfObjective (y ∘ Sum.inl) +
        ∑ r : Constr Ng Nd, φ r *
          (Matrix.symmTraceInner (P.quadMat r) (Matrix.vecMulVec x x) +
            P.linVec r ⬝ᵥ y - P.rhsVal r) +
        ∑ b : Bus Ng Nd, γ b * (x (Sum.inl b) ^ 2 + x (Sum.inr b) ^ 2 -
          z (Sum.inl b) - z (Sum.inr b)) := by
  classical
  rw [P.paramObj_def, diagMatrix_eq_diagonal, Matrix.symmTraceInner_add_left,
    Matrix.symmTraceInner_sum_left, symmTraceInner_vecMulVec (Matrix.isSymm_diagonal _)]
  simp only [Matrix.symmTraceInner_smul_left]
  have hdiag : x ⬝ᵥ (Matrix.diagonal (Sum.elim γ γ) *ᵥ x) =
      ∑ b : Bus Ng Nd, γ b * (x (Sum.inl b) ^ 2 + x (Sum.inr b) ^ 2) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [sum_xvar_eq]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [Sum.elim_inl, Sum.elim_inr]; ring
  have hdz : Sum.elim γ γ ⬝ᵥ z = ∑ b : Bus Ng Nd, γ b * (z (Sum.inl b) + z (Sum.inr b)) := by
    simp only [dotProduct]
    rw [sum_xvar_eq]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [Sum.elim_inl, Sum.elim_inr]; ring
  rw [hdiag, hdz]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end ParamObjSec

section WithNonemptyBusFam

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd] [Nonempty (Bus Ng Nd)]

/-- Feasibility predicate for `(OPF_{φ,γ})` (`CompactRelaxationsOfOPF.tex:322-329`). -/
def OPFProblem.IsOPFFamilyFeasible (P : OPFProblem Ng Nd) (x : XVar Ng Nd → ℝ)
    (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) : Prop :=
  (∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
  (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
  (∀ k : XVar Ng Nd, z k = x k ^ 2) ∧
  (∀ b : Bus Ng Nd, P.vMin b ≤ z (Sum.inl b) + z (Sum.inr b) ∧
    z (Sum.inl b) + z (Sum.inr b) ≤ P.vMax b) ∧
  (∀ r : Constr Ng Nd, P.compactIneqOne r x y z ≤ 0 ∧ P.compactIneqTwo r x y z ≤ 0)

lemma OPFProblem.isOPFFamilyFeasible_def (P : OPFProblem Ng Nd) (x : XVar Ng Nd → ℝ)
    (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.IsOPFFamilyFeasible x y z =
      ((∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
       (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
       (∀ k : XVar Ng Nd, z k = x k ^ 2) ∧
       (∀ b : Bus Ng Nd, P.vMin b ≤ z (Sum.inl b) + z (Sum.inr b) ∧
         z (Sum.inl b) + z (Sum.inr b) ≤ P.vMax b) ∧
       (∀ r : Constr Ng Nd, P.compactIneqOne r x y z ≤ 0 ∧ P.compactIneqTwo r x y z ≤ 0)) := by rfl

@[simp, grind =] lemma OPFProblem.isOPFFamilyFeasible_iff (P : OPFProblem Ng Nd)
    (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.IsOPFFamilyFeasible x y z ↔
      (∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
      (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
      (∀ k : XVar Ng Nd, z k = x k ^ 2) ∧
      (∀ b : Bus Ng Nd, P.vMin b ≤ z (Sum.inl b) + z (Sum.inr b) ∧
        z (Sum.inl b) + z (Sum.inr b) ≤ P.vMax b) ∧
      (∀ r : Constr Ng Nd, P.compactIneqOne r x y z ≤ 0 ∧ P.compactIneqTwo r x y z ≤ 0) := by
  rfl

/-- Extended-real optimal value `v(OPF_{φ,γ})`. -/
noncomputable def OPFProblem.opfFamilyOptVal (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ' : XVar Ng Nd → ℝ) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) ''
    {r | ∃ x y z, P.IsOPFFamilyFeasible x y z ∧ P.paramObj φ γ' x y z = r})

lemma OPFProblem.opfFamilyOptVal_def (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ' : XVar Ng Nd → ℝ) :
    P.opfFamilyOptVal φ γ' = sInf ((fun r : ℝ ↦ (r : EReal)) ''
      {r | ∃ x y z, P.IsOPFFamilyFeasible x y z ∧ P.paramObj φ γ' x y z = r}) := by rfl

end WithNonemptyBusFam

section McCormickNoFintype

variable {Ng Nd : Type*}

/-- Lower McCormick variable bound `ℓ_k = -√(v̄_{bus(k)})` (`CompactRelaxationsOfOPF.tex:342`). -/
noncomputable def OPFProblem.mcLower (P : OPFProblem Ng Nd) (k : XVar Ng Nd) : ℝ :=
  -Real.sqrt (P.vMax (busOfXVar k))

/-- Upper McCormick variable bound `u_k = √(v̄_{bus(k)})` (`CompactRelaxationsOfOPF.tex:342`). -/
noncomputable def OPFProblem.mcUpper (P : OPFProblem Ng Nd) (k : XVar Ng Nd) : ℝ :=
  Real.sqrt (P.vMax (busOfXVar k))

lemma OPFProblem.mcLower_def (P : OPFProblem Ng Nd) (k : XVar Ng Nd) :
    P.mcLower k = -Real.sqrt (P.vMax (busOfXVar k)) := by rfl

lemma OPFProblem.mcUpper_def (P : OPFProblem Ng Nd) (k : XVar Ng Nd) :
    P.mcUpper k = Real.sqrt (P.vMax (busOfXVar k)) := by rfl

@[simp, grind =] lemma OPFProblem.mcLower_add_mcUpper (P : OPFProblem Ng Nd) (k : XVar Ng Nd) :
    P.mcLower k + P.mcUpper k = 0 := by
  simp [OPFProblem.mcLower_def, OPFProblem.mcUpper_def]

lemma OPFProblem.mcLower_mul_mcUpper (P : OPFProblem Ng Nd) (k : XVar Ng Nd)
    (hv : 0 ≤ P.vMax (busOfXVar k)) :
    -(P.mcLower k * P.mcUpper k) = P.vMax (busOfXVar k) := by
  rw [P.mcLower_def, P.mcUpper_def, neg_mul, neg_neg, Real.mul_self_sqrt hv]

/-- McCormick convex envelope set `D` (`CompactRelaxationsOfOPF.tex:343-346`) defined via
`Optimization.IsQuadEnvelope`. -/
def OPFProblem.InOPFMcCormick (P : OPFProblem Ng Nd) (x z : XVar Ng Nd → ℝ) : Prop :=
  ∀ k : XVar Ng Nd, Optimization.IsQuadEnvelope (P.mcLower k) (P.mcUpper k) (x k) (z k)

lemma OPFProblem.inOPFMcCormick_def (P : OPFProblem Ng Nd) (x z : XVar Ng Nd → ℝ) :
    P.InOPFMcCormick x z =
      (∀ k : XVar Ng Nd,
        Optimization.IsQuadEnvelope (P.mcLower k) (P.mcUpper k) (x k) (z k)) := by rfl

@[simp, grind =] lemma OPFProblem.inOPFMcCormick_iff (P : OPFProblem Ng Nd)
    (x z : XVar Ng Nd → ℝ) :
    P.InOPFMcCormick x z ↔
      ∀ k : XVar Ng Nd,
        Optimization.IsQuadEnvelope (P.mcLower k) (P.mcUpper k) (x k) (z k) := by rfl

end McCormickNoFintype

section BestParamSec

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

/-- Parameter feasibility for `(P)`: `∑_{r ∈ C} φ_r A_r + diag(γ') ⪰ 0` (`L371`). -/
def OPFProblem.IsBestRelaxParamFeasible (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ' : XVar Ng Nd → ℝ) : Prop :=
  (∑ r : Constr Ng Nd, φ r • P.quadMat r + diagMatrix γ').PosSemidef

lemma OPFProblem.isBestRelaxParamFeasible_def (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ' : XVar Ng Nd → ℝ) :
    P.IsBestRelaxParamFeasible φ γ' =
      (∑ r : Constr Ng Nd, φ r • P.quadMat r + diagMatrix γ').PosSemidef := by rfl

@[simp, grind =] lemma OPFProblem.isBestRelaxParamFeasible_iff (P : OPFProblem Ng Nd)
    (φ : Constr Ng Nd → ℝ) (γ' : XVar Ng Nd → ℝ) :
    P.IsBestRelaxParamFeasible φ γ' ↔
      (∑ r : Constr Ng Nd, φ r • P.quadMat r + diagMatrix γ').PosSemidef := by rfl

end BestParamSec

section RelaxedAndBest

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd] [Nonempty (Bus Ng Nd)]

/-- Feasibility predicate for the compact relaxation `(overline{OPF}_{φ,γ'})`
(`CompactRelaxationsOfOPF.tex:350-356`). -/
def OPFProblem.IsRelaxedOPFFeasible (P : OPFProblem Ng Nd) (x : XVar Ng Nd → ℝ)
    (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) : Prop :=
  (∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
  (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
  (∀ b : Bus Ng Nd, P.vMin b ≤ z (Sum.inl b) + z (Sum.inr b) ∧
    z (Sum.inl b) + z (Sum.inr b) ≤ P.vMax b) ∧
  (∀ r : Constr Ng Nd, P.compactIneqOne r x y z ≤ 0 ∧ P.compactIneqTwo r x y z ≤ 0) ∧
  P.InOPFMcCormick x z

lemma OPFProblem.isRelaxedOPFFeasible_def (P : OPFProblem Ng Nd) (x : XVar Ng Nd → ℝ)
    (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.IsRelaxedOPFFeasible x y z =
      ((∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
       (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
       (∀ b : Bus Ng Nd, P.vMin b ≤ z (Sum.inl b) + z (Sum.inr b) ∧
         z (Sum.inl b) + z (Sum.inr b) ≤ P.vMax b) ∧
       (∀ r : Constr Ng Nd, P.compactIneqOne r x y z ≤ 0 ∧ P.compactIneqTwo r x y z ≤ 0) ∧
       P.InOPFMcCormick x z) := by rfl

@[simp, grind =] lemma OPFProblem.isRelaxedOPFFeasible_iff (P : OPFProblem Ng Nd)
    (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.IsRelaxedOPFFeasible x y z ↔
      (∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
      (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
      (∀ b : Bus Ng Nd, P.vMin b ≤ z (Sum.inl b) + z (Sum.inr b) ∧
        z (Sum.inl b) + z (Sum.inr b) ≤ P.vMax b) ∧
      (∀ r : Constr Ng Nd, P.compactIneqOne r x y z ≤ 0 ∧ P.compactIneqTwo r x y z ≤ 0) ∧
      P.InOPFMcCormick x z := by rfl

/-- Extended-real optimal value `v(overline{OPF}_{φ,γ'})`. -/
noncomputable def OPFProblem.relaxedOPFOptVal (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ' : XVar Ng Nd → ℝ) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) ''
    {r | ∃ x y z, P.IsRelaxedOPFFeasible x y z ∧ P.paramObj φ γ' x y z = r})

lemma OPFProblem.relaxedOPFOptVal_def (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ' : XVar Ng Nd → ℝ) :
    P.relaxedOPFOptVal φ γ' = sInf ((fun r : ℝ ↦ (r : EReal)) ''
      {r | ∃ x y z, P.IsRelaxedOPFFeasible x y z ∧ P.paramObj φ γ' x y z = r}) := by rfl

theorem OPFProblem.relaxedOPFOptVal_le_of_feasible {P : OPFProblem Ng Nd}
    {φ : Constr Ng Nd → ℝ} {γ' : XVar Ng Nd → ℝ} {x : XVar Ng Nd → ℝ}
    {y : YVar Ng → ℝ} {z : XVar Ng Nd → ℝ} (h : P.IsRelaxedOPFFeasible x y z) :
    P.relaxedOPFOptVal φ γ' ≤ (P.paramObj φ γ' x y z : EReal) :=
  sInf_le ⟨P.paramObj φ γ' x y z, ⟨x, y, z, h, rfl⟩, rfl⟩

theorem OPFProblem.le_relaxedOPFOptVal_iff {P : OPFProblem Ng Nd}
    {φ : Constr Ng Nd → ℝ} {γ' : XVar Ng Nd → ℝ} {v : EReal} :
    v ≤ P.relaxedOPFOptVal φ γ' ↔
      ∀ x y z, P.IsRelaxedOPFFeasible x y z → v ≤ (P.paramObj φ γ' x y z : EReal) := by
  rw [OPFProblem.relaxedOPFOptVal_def, le_sInf_iff, Set.forall_mem_image]
  refine ⟨fun h x y z hf ↦ h ⟨x, y, z, hf, rfl⟩, ?_⟩
  rintro h _ ⟨x, y, z, hf, rfl⟩
  exact h x y z hf

/-- Extended-real optimal value `v(P)` of finding the sharpest convex relaxation (`L370-372`). -/
noncomputable def OPFProblem.bestRelaxOptVal (P : OPFProblem Ng Nd) : EReal :=
  sSup {v : EReal | ∃ φ γ', P.IsBestRelaxParamFeasible φ γ' ∧ P.relaxedOPFOptVal φ γ' = v}

lemma OPFProblem.bestRelaxOptVal_def (P : OPFProblem Ng Nd) :
    P.bestRelaxOptVal = sSup {v : EReal |
      ∃ φ γ', P.IsBestRelaxParamFeasible φ γ' ∧ P.relaxedOPFOptVal φ γ' = v} := by rfl

theorem OPFProblem.relaxedOPFOptVal_le_bestRelaxOptVal {P : OPFProblem Ng Nd}
    {φ : Constr Ng Nd → ℝ} {γ' : XVar Ng Nd → ℝ} (h : P.IsBestRelaxParamFeasible φ γ') :
    P.relaxedOPFOptVal φ γ' ≤ P.bestRelaxOptVal :=
  le_sSup ⟨φ, γ', h, rfl⟩

theorem OPFProblem.bestRelaxOptVal_le_iff {P : OPFProblem Ng Nd} {w : EReal} :
    P.bestRelaxOptVal ≤ w ↔
      ∀ φ γ', P.IsBestRelaxParamFeasible φ γ' → P.relaxedOPFOptVal φ γ' ≤ w := by
  rw [OPFProblem.bestRelaxOptVal_def, sSup_le_iff]
  refine ⟨fun h φ γ' hf ↦ h _ ⟨φ, γ', hf, rfl⟩, ?_⟩
  rintro h _ ⟨φ, γ', hf, rfl⟩
  exact h φ γ' hf

end RelaxedAndBest

end FamilyAndRelaxation

section RankSDPAndDual

section LiftBlockSec

variable {Ng : Type*}

/-- Block matrix `[[1, yᵀ], [y, Y]]` for Constraint (37) in `(SDP)`. -/
def liftYBlock (y : YVar Ng → ℝ) (Y : Matrix (YVar Ng) (YVar Ng) ℝ) :
    Matrix (Unit ⊕ YVar Ng) (Unit ⊕ YVar Ng) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl _, Sum.inl _ => 1
    | Sum.inl _, Sum.inr j => y j
    | Sum.inr i, Sum.inl _ => y i
    | Sum.inr i, Sum.inr j => Y i j

@[simp, grind =] lemma liftYBlock_inl_inl (y : YVar Ng → ℝ) (Y : Matrix (YVar Ng) (YVar Ng) ℝ)
    (u v : Unit) : liftYBlock y Y (Sum.inl u) (Sum.inl v) = 1 := by rfl

@[simp, grind =] lemma liftYBlock_inl_inr (y : YVar Ng → ℝ) (Y : Matrix (YVar Ng) (YVar Ng) ℝ)
    (u : Unit) (j : YVar Ng) : liftYBlock y Y (Sum.inl u) (Sum.inr j) = y j := by rfl

@[simp, grind =] lemma liftYBlock_inr_inl (y : YVar Ng → ℝ) (Y : Matrix (YVar Ng) (YVar Ng) ℝ)
    (i : YVar Ng) (v : Unit) : liftYBlock y Y (Sum.inr i) (Sum.inl v) = y i := by rfl

@[simp, grind =] lemma liftYBlock_inr_inr (y : YVar Ng → ℝ) (Y : Matrix (YVar Ng) (YVar Ng) ℝ)
    (i j : YVar Ng) : liftYBlock y Y (Sum.inr i) (Sum.inr j) = Y i j := by rfl

end LiftBlockSec

section SDPObjSec

variable {Ng Nd : Type*} [Fintype Ng]

/-- Objective function `h(Y, p) = ∑_{i ∈ N_g} (C_{i,i} Y_{i,i} + c_i p_i)` of `(SDP)` (`L381`). -/
def OPFProblem.sdpObjective (P : OPFProblem Ng Nd) (Y : Matrix (YVar Ng) (YVar Ng) ℝ)
    (y : YVar Ng → ℝ) : ℝ :=
  ∑ i : Ng, (P.costQuad i * Y (Sum.inl i) (Sum.inl i) + P.costLin i * y (Sum.inl i))

lemma OPFProblem.sdpObjective_def (P : OPFProblem Ng Nd) (Y : Matrix (YVar Ng) (YVar Ng) ℝ)
    (y : YVar Ng → ℝ) :
    P.sdpObjective Y y =
      ∑ i : Ng, (P.costQuad i * Y (Sum.inl i) (Sum.inl i) + P.costLin i * y (Sum.inl i)) := by rfl

@[simp, grind =] lemma OPFProblem.sdpObjective_apply (P : OPFProblem Ng Nd)
    (Y : Matrix (YVar Ng) (YVar Ng) ℝ) (y : YVar Ng → ℝ) :
    P.sdpObjective Y y =
      ∑ i : Ng, (P.costQuad i * Y (Sum.inl i) (Sum.inl i) + P.costLin i * y (Sum.inl i)) := by rfl

end SDPObjSec

section SDPFeasSec

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

/-- Primal feasibility predicate for the rank relaxation `(SDP)` (`L383-392`). -/
def OPFProblem.IsSDPFeasible (P : OPFProblem Ng Nd) (y : YVar Ng → ℝ)
    (Y : Matrix (YVar Ng) (YVar Ng) ℝ) (X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ) : Prop :=
  (∀ r : Constr Ng Nd, Matrix.symmTraceInner (P.quadMat r) X + P.linVec r ⬝ᵥ y = P.rhsVal r) ∧
  (∀ b : Bus Ng Nd, P.vMin b ≤ X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ∧
    X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ≤ P.vMax b) ∧
  (∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
  (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
  (liftYBlock y Y).PosSemidef ∧
  X.PosSemidef

lemma OPFProblem.isSDPFeasible_def (P : OPFProblem Ng Nd) (y : YVar Ng → ℝ)
    (Y : Matrix (YVar Ng) (YVar Ng) ℝ) (X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ) :
    P.IsSDPFeasible y Y X =
      ((∀ r : Constr Ng Nd, Matrix.symmTraceInner (P.quadMat r) X + P.linVec r ⬝ᵥ y =
          P.rhsVal r) ∧
       (∀ b : Bus Ng Nd, P.vMin b ≤ X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ∧
         X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ≤ P.vMax b) ∧
       (∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
       (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
       (liftYBlock y Y).PosSemidef ∧
       X.PosSemidef) := by rfl

@[simp, grind =] lemma OPFProblem.isSDPFeasible_iff (P : OPFProblem Ng Nd) (y : YVar Ng → ℝ)
    (Y : Matrix (YVar Ng) (YVar Ng) ℝ) (X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ) :
    P.IsSDPFeasible y Y X ↔
      (∀ r : Constr Ng Nd, Matrix.symmTraceInner (P.quadMat r) X + P.linVec r ⬝ᵥ y =
        P.rhsVal r) ∧
      (∀ b : Bus Ng Nd, P.vMin b ≤ X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ∧
        X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ≤ P.vMax b) ∧
      (∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
      (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
      (liftYBlock y Y).PosSemidef ∧
      X.PosSemidef := by rfl

/-- Extended-real optimal value `v(SDP)` of the rank relaxation `(SDP)`. -/
noncomputable def OPFProblem.sdpOptVal (P : OPFProblem Ng Nd) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) ''
    {r | ∃ y Y X, P.IsSDPFeasible y Y X ∧ P.sdpObjective Y y = r})

lemma OPFProblem.sdpOptVal_def (P : OPFProblem Ng Nd) :
    P.sdpOptVal = sInf ((fun r : ℝ ↦ (r : EReal)) ''
      {r | ∃ y Y X, P.IsSDPFeasible y Y X ∧ P.sdpObjective Y y = r}) := by rfl

theorem OPFProblem.sdpOptVal_le_of_feasible {P : OPFProblem Ng Nd} {y : YVar Ng → ℝ}
    {Y : Matrix (YVar Ng) (YVar Ng) ℝ} {X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ}
    (h : P.IsSDPFeasible y Y X) :
    P.sdpOptVal ≤ (P.sdpObjective Y y : EReal) :=
  sInf_le ⟨P.sdpObjective Y y, ⟨y, Y, X, h, rfl⟩, rfl⟩

theorem OPFProblem.le_sdpOptVal_iff {P : OPFProblem Ng Nd} {v : EReal} :
    v ≤ P.sdpOptVal ↔ ∀ y Y X, P.IsSDPFeasible y Y X → v ≤ (P.sdpObjective Y y : EReal) := by
  rw [OPFProblem.sdpOptVal_def, le_sInf_iff, Set.forall_mem_image]
  refine ⟨fun h y Y X hf ↦ h ⟨y, Y, X, hf, rfl⟩, ?_⟩
  rintro h _ ⟨y, Y, X, hf, rfl⟩
  exact h y Y X hf

/-- Strict primal Slater condition for `(SDP)` guaranteeing dual attainment in Corollary 1. -/
def OPFProblem.HasSDPPrimalSlater (P : OPFProblem Ng Nd) : Prop :=
  ∃ (y : YVar Ng → ℝ) (X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ),
    (∀ r : Constr Ng Nd, Matrix.symmTraceInner (P.quadMat r) X + P.linVec r ⬝ᵥ y = P.rhsVal r) ∧
    (∀ b : Bus Ng Nd, P.vMin b < X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ∧
      X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) < P.vMax b) ∧
    (∀ i : Ng, P.pMin i < y (Sum.inl i) ∧ y (Sum.inl i) < P.pMax i) ∧
    (∀ i : Ng, P.qMin i < y (Sum.inr i) ∧ y (Sum.inr i) < P.qMax i) ∧
    X.PosDef

lemma OPFProblem.hasSDPPrimalSlater_def (P : OPFProblem Ng Nd) :
    P.HasSDPPrimalSlater =
      (∃ (y : YVar Ng → ℝ) (X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ),
        (∀ r : Constr Ng Nd, Matrix.symmTraceInner (P.quadMat r) X + P.linVec r ⬝ᵥ y =
          P.rhsVal r) ∧
        (∀ b : Bus Ng Nd, P.vMin b < X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ∧
          X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) < P.vMax b) ∧
        (∀ i : Ng, P.pMin i < y (Sum.inl i) ∧ y (Sum.inl i) < P.pMax i) ∧
        (∀ i : Ng, P.qMin i < y (Sum.inr i) ∧ y (Sum.inr i) < P.qMax i) ∧
        X.PosDef) := by rfl

@[simp, grind =] lemma OPFProblem.hasSDPPrimalSlater_iff (P : OPFProblem Ng Nd) :
    P.HasSDPPrimalSlater ↔
      ∃ (y : YVar Ng → ℝ) (X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ),
        (∀ r : Constr Ng Nd, Matrix.symmTraceInner (P.quadMat r) X + P.linVec r ⬝ᵥ y =
          P.rhsVal r) ∧
        (∀ b : Bus Ng Nd, P.vMin b < X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ∧
          X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) < P.vMax b) ∧
        (∀ i : Ng, P.pMin i < y (Sum.inl i) ∧ y (Sum.inl i) < P.pMax i) ∧
        (∀ i : Ng, P.qMin i < y (Sum.inr i) ∧ y (Sum.inr i) < P.qMax i) ∧
        X.PosDef := by rfl

end SDPFeasSec

section DualVarsOnly

/-- Dual variables `(φ, γ̄, γ̲, θ̄^p, θ̲^p, θ̄^q, θ̲^q, ρ)` of problem `(D)` (`L458-475`). -/
@[ext]
structure OPFDualVars (Ng Nd : Type*) where
  /-- Equality multipliers `φ ∈ ℝ^{2n}` for Constraints (32). -/
  phi : Constr Ng Nd → ℝ
  /-- Nonnegative multipliers `γ̄ ∈ ℝ^n` for upper voltage bounds (33). -/
  gammaBar : Bus Ng Nd → ℝ
  /-- Nonnegative multipliers `γ̲ ∈ ℝ^n` for lower voltage bounds (34). -/
  gammaUnderline : Bus Ng Nd → ℝ
  /-- Nonnegative multipliers `θ̄^p ∈ ℝ^{|N_g|}` for upper active generation bounds (35). -/
  thetaBarP : Ng → ℝ
  /-- Nonnegative multipliers `θ̲^p ∈ ℝ^{|N_g|}` for lower active generation bounds (35). -/
  thetaUnderlineP : Ng → ℝ
  /-- Nonnegative multipliers `θ̄^q ∈ ℝ^{|N_g|}` for upper reactive generation bounds (36). -/
  thetaBarQ : Ng → ℝ
  /-- Nonnegative multipliers `θ̲^q ∈ ℝ^{|N_g|}` for lower reactive generation bounds (36). -/
  thetaUnderlineQ : Ng → ℝ
  /-- Scalar dual variable `ρ` for Constraint (37). -/
  rho : ℝ

/-- Combined vector `θ̄ = (θ̄^p, θ̄^q) ∈ ℝ^{2|N_g|}`. -/
def OPFDualVars.thetaBar {Ng Nd : Type*} (d : OPFDualVars Ng Nd) : YVar Ng → ℝ :=
  Sum.elim d.thetaBarP d.thetaBarQ

/-- Combined vector `θ̲ = (θ̲^p, θ̲^q) ∈ ℝ^{2|N_g|}`. -/
def OPFDualVars.thetaUnderline {Ng Nd : Type*} (d : OPFDualVars Ng Nd) : YVar Ng → ℝ :=
  Sum.elim d.thetaUnderlineP d.thetaUnderlineQ

/-- Derived vector `γ' = (γ̄ - γ̲, γ̄ - γ̲) ∈ ℝ^{2n}` (`CompactRelaxationsOfOPF.tex:466`). -/
def OPFDualVars.gammaPrime {Ng Nd : Type*} (d : OPFDualVars Ng Nd) : XVar Ng Nd → ℝ :=
  Sum.elim (d.gammaBar - d.gammaUnderline) (d.gammaBar - d.gammaUnderline)

@[simp, grind =] lemma OPFDualVars.thetaBar_inl {Ng Nd : Type*} (d : OPFDualVars Ng Nd)
    (i : Ng) : d.thetaBar (Sum.inl i) = d.thetaBarP i := by rfl

@[simp, grind =] lemma OPFDualVars.thetaBar_inr {Ng Nd : Type*} (d : OPFDualVars Ng Nd)
    (i : Ng) : d.thetaBar (Sum.inr i) = d.thetaBarQ i := by rfl

@[simp, grind =] lemma OPFDualVars.thetaUnderline_inl {Ng Nd : Type*} (d : OPFDualVars Ng Nd)
    (i : Ng) : d.thetaUnderline (Sum.inl i) = d.thetaUnderlineP i := by rfl

@[simp, grind =] lemma OPFDualVars.thetaUnderline_inr {Ng Nd : Type*} (d : OPFDualVars Ng Nd)
    (i : Ng) : d.thetaUnderline (Sum.inr i) = d.thetaUnderlineQ i := by rfl

@[simp, grind =] lemma OPFDualVars.gammaPrime_inl {Ng Nd : Type*} (d : OPFDualVars Ng Nd)
    (b : Bus Ng Nd) : d.gammaPrime (Sum.inl b) = d.gammaBar b - d.gammaUnderline b := by rfl

@[simp, grind =] lemma OPFDualVars.gammaPrime_inr {Ng Nd : Type*} (d : OPFDualVars Ng Nd)
    (b : Bus Ng Nd) : d.gammaPrime (Sum.inr b) = d.gammaBar b - d.gammaUnderline b := by rfl

/-- Linear cost vector `c = (c, 0) ∈ ℝ^{2|N_g|}` appearing in `W` (`L462, L470`). -/
def OPFProblem.costVec {Ng Nd : Type*} (P : OPFProblem Ng Nd) : YVar Ng → ℝ :=
  Sum.elim P.costLin 0

@[simp, grind =] lemma OPFProblem.costVec_inl {Ng Nd : Type*} (P : OPFProblem Ng Nd) (i : Ng) :
    P.costVec (Sum.inl i) = P.costLin i := by rfl

@[simp, grind =] lemma OPFProblem.costVec_inr {Ng Nd : Type*} (P : OPFProblem Ng Nd) (i : Ng) :
    P.costVec (Sum.inr i) = 0 := by rfl

/-- Diagonal quadratic cost matrix `C_block = diag(C, 0)` appearing in `W` (`L463, L467-469`). -/
noncomputable def OPFProblem.costBlock {Ng Nd : Type*} (P : OPFProblem Ng Nd) :
    Matrix (YVar Ng) (YVar Ng) ℝ :=
  diagMatrix (Sum.elim P.costQuad 0)

lemma OPFProblem.costBlock_def {Ng Nd : Type*} (P : OPFProblem Ng Nd) :
    P.costBlock = diagMatrix (Sum.elim P.costQuad 0) := by rfl

end DualVarsOnly

section DualFull

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

/-- Off-diagonal dual linear vector `c + θ̄ - θ̲ + ∑_{r ∈ C} φ_r a_r` in `(D)` (`L462-463`). -/
noncomputable def OPFProblem.dualLinSlack (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) :
    YVar Ng → ℝ :=
  P.costVec + d.thetaBar - d.thetaUnderline + ∑ r : Constr Ng Nd, d.phi r • P.linVec r

lemma OPFProblem.dualLinSlack_def (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) :
    P.dualLinSlack d =
      P.costVec + d.thetaBar - d.thetaUnderline + ∑ r : Constr Ng Nd, d.phi r • P.linVec r := by rfl

@[simp, grind =] lemma OPFProblem.dualLinSlack_apply (P : OPFProblem Ng Nd)
    (d : OPFDualVars Ng Nd) (k : YVar Ng) :
    P.dualLinSlack d k =
      P.costVec k + d.thetaBar k - d.thetaUnderline k +
        ∑ r : Constr Ng Nd, d.phi r * P.linVec r k := by
  simp [OPFProblem.dualLinSlack_def]

/-- Top-left `(1 + 2|N_g|) × (1 + 2|N_g|)` block of `W` in `(D)`. -/
noncomputable def OPFProblem.dualTopBlock (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) :
    Matrix (Unit ⊕ YVar Ng) (Unit ⊕ YVar Ng) ℝ :=
  let v := P.dualLinSlack d
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl _, Sum.inl _ => d.rho
    | Sum.inl _, Sum.inr j => (1 / 2 : ℝ) * v j
    | Sum.inr i, Sum.inl _ => (1 / 2 : ℝ) * v i
    | Sum.inr i, Sum.inr j => P.costBlock i j

@[simp, grind =] lemma OPFProblem.dualTopBlock_inl_inl (P : OPFProblem Ng Nd)
    (d : OPFDualVars Ng Nd) (u v : Unit) :
    P.dualTopBlock d (Sum.inl u) (Sum.inl v) = d.rho := by rfl

@[simp, grind =] lemma OPFProblem.dualTopBlock_inl_inr (P : OPFProblem Ng Nd)
    (d : OPFDualVars Ng Nd) (u : Unit) (j : YVar Ng) :
    P.dualTopBlock d (Sum.inl u) (Sum.inr j) = (1 / 2 : ℝ) * P.dualLinSlack d j := by rfl

@[simp, grind =] lemma OPFProblem.dualTopBlock_inr_inl (P : OPFProblem Ng Nd)
    (d : OPFDualVars Ng Nd) (i : YVar Ng) (v : Unit) :
    P.dualTopBlock d (Sum.inr i) (Sum.inl v) = (1 / 2 : ℝ) * P.dualLinSlack d i := by rfl

@[simp, grind =] lemma OPFProblem.dualTopBlock_inr_inr (P : OPFProblem Ng Nd)
    (d : OPFDualVars Ng Nd) (i j : YVar Ng) :
    P.dualTopBlock d (Sum.inr i) (Sum.inr j) = P.costBlock i j := by rfl

/-- Bottom-right `2n × 2n` block `∑ φ_r A_r + diag(γ')` of `W` in `(D)` (`L464`). -/
noncomputable def OPFProblem.dualBotBlock (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) :
    Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ :=
  ∑ r : Constr Ng Nd, d.phi r • P.quadMat r + diagMatrix d.gammaPrime

lemma OPFProblem.dualBotBlock_def (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) :
    P.dualBotBlock d = ∑ r : Constr Ng Nd, d.phi r • P.quadMat r + diagMatrix d.gammaPrime := by rfl

/-- Full symmetric LMI block matrix `W` of dual `(D)` (`CompactRelaxationsOfOPF.tex:461-465`). -/
noncomputable def OPFProblem.dualBlockMatrix (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) :
    Matrix ((Unit ⊕ YVar Ng) ⊕ XVar Ng Nd) ((Unit ⊕ YVar Ng) ⊕ XVar Ng Nd) ℝ :=
  Matrix.fromBlocks (P.dualTopBlock d) 0 0 (P.dualBotBlock d)

lemma OPFProblem.dualBlockMatrix_def (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) :
    P.dualBlockMatrix d = Matrix.fromBlocks (P.dualTopBlock d) 0 0 (P.dualBotBlock d) := by rfl

/-- Dual feasibility predicate for `(D)` (`CompactRelaxationsOfOPF.tex:461-472`, including
nonnegativity of the inequality multipliers from lines 483 and 486). -/
def OPFProblem.IsSDPDualFeasible (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) : Prop :=
  (P.dualBlockMatrix d).PosSemidef ∧
  (∀ b : Bus Ng Nd, 0 ≤ d.gammaBar b ∧ 0 ≤ d.gammaUnderline b) ∧
  (∀ i : Ng, 0 ≤ d.thetaBarP i ∧ 0 ≤ d.thetaUnderlineP i ∧
    0 ≤ d.thetaBarQ i ∧ 0 ≤ d.thetaUnderlineQ i)

lemma OPFProblem.isSDPDualFeasible_def (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) :
    P.IsSDPDualFeasible d =
      ((P.dualBlockMatrix d).PosSemidef ∧
       (∀ b : Bus Ng Nd, 0 ≤ d.gammaBar b ∧ 0 ≤ d.gammaUnderline b) ∧
       (∀ i : Ng, 0 ≤ d.thetaBarP i ∧ 0 ≤ d.thetaUnderlineP i ∧
         0 ≤ d.thetaBarQ i ∧ 0 ≤ d.thetaUnderlineQ i)) := by rfl

@[simp, grind =] lemma OPFProblem.isSDPDualFeasible_iff (P : OPFProblem Ng Nd)
    (d : OPFDualVars Ng Nd) :
    P.IsSDPDualFeasible d ↔
      (P.dualBlockMatrix d).PosSemidef ∧
      (∀ b : Bus Ng Nd, 0 ≤ d.gammaBar b ∧ 0 ≤ d.gammaUnderline b) ∧
      (∀ i : Ng, 0 ≤ d.thetaBarP i ∧ 0 ≤ d.thetaUnderlineP i ∧
        0 ≤ d.thetaBarQ i ∧ 0 ≤ d.thetaUnderlineQ i) := by rfl

/-- Objective function of dual SDP `(D)` (`CompactRelaxationsOfOPF.tex:459`). -/
def OPFProblem.sdpDualObjective (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) : ℝ :=
  ∑ i : Ng, (d.thetaUnderlineP i * P.pMin i + d.thetaUnderlineQ i * P.qMin i -
      d.thetaBarP i * P.pMax i - d.thetaBarQ i * P.qMax i) +
    ∑ b : Bus Ng Nd, (d.gammaUnderline b * P.vMin b - d.gammaBar b * P.vMax b) -
    ∑ r : Constr Ng Nd, d.phi r * P.rhsVal r - d.rho

lemma OPFProblem.sdpDualObjective_def (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) :
    P.sdpDualObjective d =
      ∑ i : Ng, (d.thetaUnderlineP i * P.pMin i + d.thetaUnderlineQ i * P.qMin i -
          d.thetaBarP i * P.pMax i - d.thetaBarQ i * P.qMax i) +
        ∑ b : Bus Ng Nd, (d.gammaUnderline b * P.vMin b - d.gammaBar b * P.vMax b) -
        ∑ r : Constr Ng Nd, d.phi r * P.rhsVal r - d.rho := by rfl

/-- Extended-real optimal value `v(D)` of dual `(D)`. -/
noncomputable def OPFProblem.sdpDualOptVal (P : OPFProblem Ng Nd) : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) '' {r | ∃ d, P.IsSDPDualFeasible d ∧ P.sdpDualObjective d = r})

lemma OPFProblem.sdpDualOptVal_def (P : OPFProblem Ng Nd) :
    P.sdpDualOptVal = sSup ((fun r : ℝ ↦ (r : EReal)) ''
      {r | ∃ d, P.IsSDPDualFeasible d ∧ P.sdpDualObjective d = r}) := by rfl

theorem OPFProblem.le_sdpDualOptVal_of_feasible {P : OPFProblem Ng Nd} {d : OPFDualVars Ng Nd}
    (h : P.IsSDPDualFeasible d) :
    (P.sdpDualObjective d : EReal) ≤ P.sdpDualOptVal :=
  le_sSup ⟨P.sdpDualObjective d, ⟨d, h, rfl⟩, rfl⟩

theorem OPFProblem.sdpDualOptVal_le_iff {P : OPFProblem Ng Nd} {v : EReal} :
    P.sdpDualOptVal ≤ v ↔ ∀ d, P.IsSDPDualFeasible d → (P.sdpDualObjective d : EReal) ≤ v := by
  rw [OPFProblem.sdpDualOptVal_def, sSup_le_iff, Set.forall_mem_image]
  refine ⟨fun h d hd ↦ h ⟨d, hd, rfl⟩, ?_⟩
  rintro h _ ⟨d, hd, rfl⟩
  exact h d hd

end DualFull

end RankSDPAndDual

end Papers.arxiv_2105_00453
