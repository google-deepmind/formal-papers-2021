module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahed Shahmoradi, Taewoo Lee,
   "Optimality-Based Clustering: An Inverse Optimization Approach", arXiv:2107.05351 (v3),
   https://arxiv.org/abs/2107.05351, DOI: https://doi.org/10.1016/j.orl.2021.12.012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.FreeVariableDuality

/-!
# Optimality-Based Clustering: Core Definitions and Structural Preliminaries

This module defines the foundational data structures, linear-programming decision problems,
well-posedness assumptions, $\ell^p$ distances, $L^1$ normalization sphere, conic hulls, cluster
partitions, cluster centroids, and binary $L^1$ unit-sphere decompositions for optimality-based
clustering (Shahmoradi & Lee, `arXiv:2107.05351v3`).

## Main declarations

All declarations live in `Papers.arxiv_2107_05351.OptimalityClustering`:
- `DecisionProblem`, `ClusteringProblem`: free-variable linear-programming decision-making
  problems and multi-decision-maker clustering instances.
- `DecisionProblem.feasibleSet`, `DecisionProblem.optSet`, `DecisionProblem.IsFeasible`,
  `DecisionProblem.IsOptimal`, `DecisionProblem.IsDualFeasible`, `DecisionProblem.IsDualOptimal`:
  primal and dual feasibility/optimality predicates and solution sets, with `_def`, `_iff`, and
  duality/complementarity bridge lemmas.
- `DecisionProblem.IsWellPosed`, `ClusteringProblem.IsWellPosed`: boundedness, irredundancy, and
  row-$L^1$ unit-normalization conditions, with nonemptiness, interior nonemptiness, compact
  polyhedrality, optimal-set attainment, and constraint-count lower bound
  `Fintype.card n + 1 ≤ Fintype.card m`.
- `lpDist`, `unitSphereL1`, `norm_toLp_one_eq_sum_abs`: $\ell^p$ distance on `n → ℝ` (metric
  axioms, $L^1$/$L^2$ formulas, continuity, and convexity) and the $L^1$ unit sphere (nonemptiness,
  closedness, boundedness, and compactness).
- `conicHull`, `IsClusterPartition`, `assignOfPartition`, `partitionOfAssign`,
  `clusterCentroid`, `boolToReal`, `IsL1Decomp`: finitely generated conic hulls and equality with
  `PointedCone.hull`, cluster partitions and assignment maps, cluster centroids, and exact binary
  $L^1$ unit-sphere linearization.
- `exists_wellPosed_decisionProblem_fin2`, `exists_not_wellPosed_decisionProblem_fin2`,
  `exists_wellPosed_clusteringProblem_fin2`: concrete `Fin 2 → ℝ` unit-box witnesses certifying
  non-vacuity of `DecisionProblem.IsWellPosed` and `ClusteringProblem.IsWellPosed`.

## Source correspondence

Corresponds to Shahmoradi & Lee (`arXiv:2107.05351v3`):
- `DMP_k(c)` (Section 2.2): `DecisionProblem`, `DecisionProblem.feasibleSet`,
  `DecisionProblem.optSet`,
  `DecisionProblem.IsFeasible`, `DecisionProblem.IsOptimal`, `DecisionProblem.IsDualFeasible`,
  `DecisionProblem.IsDualOptimal`, `DecisionProblem.IsWellPosed`.
- Eq. (1): `ClusteringProblem`, `ClusteringProblem.IsWellPosed`, `lpDist`,
  `unitSphereL1`, `IsClusterPartition`, `assignOfPartition`, `partitionOfAssign`, `clusterCentroid`.
- Eq. (7): `conicHull`, `boolToReal`, `IsL1Decomp`,
  `mem_unitSphereL1_of_isL1Decomp`, `exists_isL1Decomp_of_mem_unitSphereL1`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2107_05351

namespace OptimalityClustering

/-! ### Decision-making problems and clustering problems -/

/-- A free-variable inequality linear-programming decision-making problem
$\min \{c^\top x \mid A x \ge b\}$ with constraint matrix `constraints : Matrix m n ℝ` and
right-hand side `rhs : m → ℝ`. -/
@[ext]
structure DecisionProblem (m n : Type*) where
  /-- Constraint matrix `A` with rows indexed by `m` and columns by `n`. -/
  constraints : Matrix m n ℝ
  /-- Right-hand side vector `b` indexed by `m`. -/
  rhs : m → ℝ

/-- An optimality-based clustering instance with decision-maker index type `K`, cluster index type
`L`, per-decision-maker constraint index types `m : K → Type*`, decision space dimension index `n`,
decision-making problems `dm`, and observed decisions `observed`. -/
@[ext]
structure ClusteringProblem (K L : Type*) (m : K → Type*) (n : Type*) where
  /-- Underlying decision-making problem for each decision maker `k : K`. -/
  dm : (k : K) → DecisionProblem (m k) n
  /-- Observed decision vector for each decision maker `k : K`. -/
  observed : K → (n → ℝ)

/-! ### LP feasibility, optimality, and well-posedness API -/

namespace DecisionProblem

section Primal
variable {m n : Type*} [Fintype n]

/-- The primal feasible polyhedron `{x : n → ℝ | dm.rhs ≤ dm.constraints *ᵥ x}`. -/
def feasibleSet (dm : DecisionProblem m n) : Set (n → ℝ) :=
  LinearProgramming.freeIneqFeasibleSet dm.constraints dm.rhs

lemma feasibleSet_def (dm : DecisionProblem m n) :
    dm.feasibleSet = LinearProgramming.freeIneqFeasibleSet dm.constraints dm.rhs := rfl

/-- The primal optimal solution set `argmin {c ⬝ᵥ x | dm.constraints *ᵥ x ≥ dm.rhs}`. -/
def optSet (dm : DecisionProblem m n) (c : n → ℝ) : Set (n → ℝ) :=
  LinearProgramming.freeIneqOptSet dm.constraints dm.rhs c

lemma optSet_def (dm : DecisionProblem m n) (c : n → ℝ) :
    dm.optSet c = LinearProgramming.freeIneqOptSet dm.constraints dm.rhs c := rfl

/-- Primal feasibility of `x` for `dm`: `dm.rhs i ≤ (dm.constraints *ᵥ x) i` for all `i`. -/
def IsFeasible (dm : DecisionProblem m n) (x : n → ℝ) : Prop :=
  LinearProgramming.IsFreeIneqPrimalFeasible dm.constraints dm.rhs x

lemma isFeasible_def (dm : DecisionProblem m n) (x : n → ℝ) :
    dm.IsFeasible x = LinearProgramming.IsFreeIneqPrimalFeasible dm.constraints dm.rhs x := rfl

variable {dm : DecisionProblem m n} {c x x' : n → ℝ}

@[simp, grind =]
lemma isFeasible_iff :
    dm.IsFeasible x ↔ ∀ i, dm.rhs i ≤ (dm.constraints *ᵥ x) i :=
  LinearProgramming.isFreeIneqPrimalFeasible_iff

/-- Componentwise constraint satisfaction for a feasible vector of `dm`. -/
theorem IsFeasible.le_mulVec (hx : dm.IsFeasible x) (i : m) :
    dm.rhs i ≤ (dm.constraints *ᵥ x) i :=
  LinearProgramming.IsFreeIneqPrimalFeasible.le_mulVec hx i

@[simp, grind =]
lemma mem_feasibleSet_iff : x ∈ dm.feasibleSet ↔ dm.IsFeasible x :=
  LinearProgramming.mem_freeIneqFeasibleSet_iff

/-- Primal optimality of `x` for `dm` with cost vector `c`: `x` is feasible and minimizes
`c ⬝ᵥ x` over all feasible vectors of `dm`. -/
def IsOptimal (dm : DecisionProblem m n) (c x : n → ℝ) : Prop :=
  LinearProgramming.IsFreeIneqPrimalOptimal dm.constraints dm.rhs c x

lemma isOptimal_def (dm : DecisionProblem m n) (c x : n → ℝ) :
    dm.IsOptimal c x = LinearProgramming.IsFreeIneqPrimalOptimal dm.constraints dm.rhs c x := rfl

@[simp, grind =]
lemma isOptimal_iff :
    dm.IsOptimal c x ↔ dm.IsFeasible x ∧ ∀ x', dm.IsFeasible x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' :=
  LinearProgramming.isFreeIneqPrimalOptimal_iff

/-- An optimal vector for `dm` is feasible. -/
theorem IsOptimal.isFeasible (hx : dm.IsOptimal c x) : dm.IsFeasible x :=
  hx.isFreeIneqPrimalFeasible

/-- An optimal vector for `dm` achieves the minimum objective value over all feasible vectors. -/
theorem IsOptimal.le_dotProduct (hx : dm.IsOptimal c x) (hx' : dm.IsFeasible x') :
    c ⬝ᵥ x ≤ c ⬝ᵥ x' :=
  LinearProgramming.IsFreeIneqPrimalOptimal.le_dotProduct hx hx'

@[simp, grind =]
lemma mem_optSet_iff : x ∈ dm.optSet c ↔ dm.IsOptimal c x :=
  LinearProgramming.mem_freeIneqOptSet_iff

/-- Every optimal solution lies in the feasible set of `dm`. -/
theorem optSet_subset_feasibleSet (dm : DecisionProblem m n) (c : n → ℝ) :
    dm.optSet c ⊆ dm.feasibleSet :=
  LinearProgramming.freeIneqOptSet_subset_freeIneqFeasibleSet dm.constraints dm.rhs c

/-- The feasible set of a decision problem is convex. -/
theorem convex_feasibleSet (dm : DecisionProblem m n) : Convex ℝ dm.feasibleSet :=
  LinearProgramming.convex_freeIneqFeasibleSet dm.constraints dm.rhs

/-- The feasible set of a decision problem is closed. -/
theorem isClosed_feasibleSet (dm : DecisionProblem m n) : IsClosed dm.feasibleSet :=
  LinearProgramming.isClosed_freeIneqFeasibleSet dm.constraints dm.rhs

/-- The optimal solution set of a decision problem is convex. -/
theorem convex_optSet (dm : DecisionProblem m n) (c : n → ℝ) : Convex ℝ (dm.optSet c) :=
  LinearProgramming.convex_freeIneqOptSet dm.constraints dm.rhs c

/-- The optimal solution set of a decision problem is closed. -/
theorem isClosed_optSet (dm : DecisionProblem m n) (c : n → ℝ) : IsClosed (dm.optSet c) :=
  LinearProgramming.isClosed_freeIneqOptSet dm.constraints dm.rhs c

end Primal

section Dual
variable {m n : Type*} [Fintype m]

/-- Dual feasibility of `y` for `dm` with cost vector `c`: `dm.constraintsᵀ *ᵥ y = c` and
`0 ≤ y i` for all `i`. -/
def IsDualFeasible (dm : DecisionProblem m n) (c : n → ℝ) (y : m → ℝ) : Prop :=
  LinearProgramming.IsFreeIneqDualFeasible dm.constraints c y

lemma isDualFeasible_def (dm : DecisionProblem m n) (c : n → ℝ) (y : m → ℝ) :
    dm.IsDualFeasible c y = LinearProgramming.IsFreeIneqDualFeasible dm.constraints c y := rfl

variable {dm : DecisionProblem m n} {c : n → ℝ} {y y' : m → ℝ}

@[simp, grind =]
lemma isDualFeasible_iff :
    dm.IsDualFeasible c y ↔ dm.constraintsᵀ *ᵥ y = c ∧ ∀ i, 0 ≤ y i :=
  LinearProgramming.isFreeIneqDualFeasible_iff

/-- Dual equality constraint `dm.constraintsᵀ *ᵥ y = c`. -/
theorem IsDualFeasible.transpose_mulVec_eq (hy : dm.IsDualFeasible c y) :
    dm.constraintsᵀ *ᵥ y = c :=
  LinearProgramming.IsFreeIneqDualFeasible.transpose_mulVec_eq hy

/-- Coordinatewise nonnegativity of dual variables `0 ≤ y i`. -/
theorem IsDualFeasible.nonneg (hy : dm.IsDualFeasible c y) (i : m) : 0 ≤ y i :=
  LinearProgramming.IsFreeIneqDualFeasible.nonneg hy i

/-- Dual optimality of `y` for `dm` with cost vector `c`: `y` is dual feasible and maximizes
`dm.rhs ⬝ᵥ y` over all dual feasible vectors. -/
def IsDualOptimal (dm : DecisionProblem m n) (c : n → ℝ) (y : m → ℝ) : Prop :=
  LinearProgramming.IsFreeIneqDualOptimal dm.constraints dm.rhs c y

lemma isDualOptimal_def (dm : DecisionProblem m n) (c : n → ℝ) (y : m → ℝ) :
    dm.IsDualOptimal c y =
      LinearProgramming.IsFreeIneqDualOptimal dm.constraints dm.rhs c y := rfl

@[simp, grind =]
lemma isDualOptimal_iff :
    dm.IsDualOptimal c y ↔
      dm.IsDualFeasible c y ∧ ∀ y', dm.IsDualFeasible c y' → dm.rhs ⬝ᵥ y' ≤ dm.rhs ⬝ᵥ y :=
  LinearProgramming.isFreeIneqDualOptimal_iff

/-- A dual optimal vector for `dm` is dual feasible. -/
theorem IsDualOptimal.isDualFeasible (hy : dm.IsDualOptimal c y) : dm.IsDualFeasible c y :=
  hy.isFreeIneqDualFeasible

/-- A dual optimal vector for `dm` maximizes `dm.rhs ⬝ᵥ y` over dual feasible vectors. -/
theorem IsDualOptimal.dotProduct_le (hy : dm.IsDualOptimal c y) (hy' : dm.IsDualFeasible c y') :
    dm.rhs ⬝ᵥ y' ≤ dm.rhs ⬝ᵥ y :=
  LinearProgramming.IsFreeIneqDualOptimal.dotProduct_le hy hy'

end Dual

section Duality
variable {m n : Type*} [Fintype m] [Fintype n] {dm : DecisionProblem m n} {c x : n → ℝ}
  {y : m → ℝ}

/-- Weak LP duality for a decision problem: `dm.rhs ⬝ᵥ y ≤ c ⬝ᵥ x` for feasible `x` and `y`. -/
theorem weak_duality (hx : dm.IsFeasible x) (hy : dm.IsDualFeasible c y) :
    dm.rhs ⬝ᵥ y ≤ c ⬝ᵥ x :=
  LinearProgramming.freeIneq_weak_duality hx hy

/-- Complementary slackness for a decision problem: zero duality gap is equivalent to vanishing of
`((dm.constraints *ᵥ x) i - dm.rhs i) * y i` for every constraint row `i`. -/
theorem complementary_slackness_iff (hx : dm.IsFeasible x) (hy : dm.IsDualFeasible c y) :
    c ⬝ᵥ x = dm.rhs ⬝ᵥ y ↔ ∀ i, ((dm.constraints *ᵥ x) i - dm.rhs i) * y i = 0 :=
  LinearProgramming.freeIneq_complementary_slackness_iff hx hy

/-- Strong LP optimality characterization for `DecisionProblem`: `x` is optimal for `c` iff `x` is
feasible and there exists a dual feasible multiplier `y` attaining `c ⬝ᵥ x = dm.rhs ⬝ᵥ y`. -/
theorem isOptimal_iff_exists_dualFeasible :
    dm.IsOptimal c x ↔
      dm.IsFeasible x ∧ ∃ y : m → ℝ, dm.IsDualFeasible c y ∧ c ⬝ᵥ x = dm.rhs ⬝ᵥ y :=
  LinearProgramming.isFreeIneqPrimalOptimal_iff_exists_isFreeIneqDualFeasible_eq

/-- Dual strong LP optimality characterization for `DecisionProblem`: `y` is dual optimal for `c`
iff `y` is dual feasible and there exists a primal feasible `x` attaining `c ⬝ᵥ x = dm.rhs ⬝ᵥ y`. -/
theorem isDualOptimal_iff_exists_isFeasible :
    dm.IsDualOptimal c y ↔
      dm.IsDualFeasible c y ∧ ∃ x : n → ℝ, dm.IsFeasible x ∧ c ⬝ᵥ x = dm.rhs ⬝ᵥ y :=
  LinearProgramming.isFreeIneqDualOptimal_iff_exists_isFreeIneqPrimalFeasible_eq

end Duality

section WellPosed
variable {m n : Type*} [Fintype n]

/-- A decision problem `dm` is **well-posed** if its feasible set is bounded, its half-space
representation is irredundant (nonzero normals, nonempty strict interior, and each constraint
uniquely active at some point), and every constraint row has $L^1$ norm `1`. -/
def IsWellPosed (dm : DecisionProblem m n) : Prop :=
  Bornology.IsBounded dm.feasibleSet ∧
    Optimization.LatticeFree.IsIrredundantHalfspaceRep (fun i ↦ -dm.constraints i) (-dm.rhs) ∧
    ∀ i, ‖WithLp.toLp 1 (dm.constraints i)‖ = 1

lemma isWellPosed_def (dm : DecisionProblem m n) :
    dm.IsWellPosed =
      (Bornology.IsBounded dm.feasibleSet ∧
        Optimization.LatticeFree.IsIrredundantHalfspaceRep
          (fun i ↦ -dm.constraints i) (-dm.rhs) ∧
        ∀ i, ‖WithLp.toLp 1 (dm.constraints i)‖ = 1) := rfl

@[simp]
lemma isWellPosed_iff {dm : DecisionProblem m n} :
    dm.IsWellPosed ↔
      Bornology.IsBounded dm.feasibleSet ∧
        Optimization.LatticeFree.IsIrredundantHalfspaceRep
          (fun i ↦ -dm.constraints i) (-dm.rhs) ∧
        ∀ i, ‖WithLp.toLp 1 (dm.constraints i)‖ = 1 := .rfl

variable {dm : DecisionProblem m n}

/-- A well-posed decision problem has bounded feasible set. -/
theorem IsWellPosed.isBounded (h : dm.IsWellPosed) : Bornology.IsBounded dm.feasibleSet :=
  h.1

/-- A well-posed decision problem has irredundant half-space representation. -/
theorem IsWellPosed.isIrredundant (h : dm.IsWellPosed) :
    Optimization.LatticeFree.IsIrredundantHalfspaceRep (fun i ↦ -dm.constraints i) (-dm.rhs) :=
  h.2.1

/-- Every constraint row of a well-posed decision problem has $L^1$ norm `1`. -/
theorem IsWellPosed.norm_row_eq_one (h : dm.IsWellPosed) (i : m) :
    ‖WithLp.toLp 1 (dm.constraints i)‖ = 1 :=
  h.2.2 i

/-- The feasible set of a well-posed decision problem is nonempty. -/
theorem IsWellPosed.nonempty (h : dm.IsWellPosed) : dm.feasibleSet.Nonempty := by
  rw [feasibleSet_def, LinearProgramming.freeIneqFeasibleSet_eq_halfspaceInter_neg]
  exact h.isIrredundant.nonempty

/-- The feasible set of a well-posed decision problem is full-dimensional (has nonempty
interior). -/
theorem IsWellPosed.interior_nonempty [Finite m] (h : dm.IsWellPosed) :
    (interior dm.feasibleSet).Nonempty := by
  rw [feasibleSet_def, LinearProgramming.freeIneqFeasibleSet_eq_halfspaceInter_neg]
  exact h.isIrredundant.interior_nonempty

/-- The feasible set of a well-posed decision problem is a compact convex polyhedron. -/
theorem IsWellPosed.isCompactPolyhedron [Finite m] (h : dm.IsWellPosed) :
    Convex.IsCompactPolyhedron dm.feasibleSet :=
  LinearProgramming.isCompactPolyhedron_freeIneqFeasibleSet h.nonempty h.isBounded

/-- For every cost vector `c`, the optimal solution set of a well-posed decision problem is
nonempty. -/
theorem IsWellPosed.optSet_nonempty [Finite m] (h : dm.IsWellPosed) (c : n → ℝ) :
    (dm.optSet c).Nonempty :=
  LinearProgramming.nonempty_freeIneqOptSet_of_nonempty_isBounded c h.nonempty h.isBounded

/-- For every cost vector `c`, the optimal solution set of a well-posed decision problem is a
compact convex polyhedron. -/
theorem IsWellPosed.isCompactPolyhedron_optSet [Finite m] (h : dm.IsWellPosed) (c : n → ℝ) :
    Convex.IsCompactPolyhedron (dm.optSet c) :=
  LinearProgramming.isCompactPolyhedron_freeIneqOptSet (h.optSet_nonempty c) h.isBounded

/-- Every well-posed decision problem on a nonempty dimension `n` has at least `Fintype.card n + 1`
constraint rows. -/
theorem IsWellPosed.card_add_one_le_rows [Fintype m] [Nonempty n] (h : dm.IsWellPosed) :
    Fintype.card n + 1 ≤ Fintype.card m :=
  LinearProgramming.card_add_one_le_rows_of_nonempty_isBounded h.nonempty h.isBounded

end WellPosed

end DecisionProblem

namespace ClusteringProblem

/-- A clustering problem `P` is **well-posed** when every decision-making problem `P.dm k` is
well-posed. -/
def IsWellPosed {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) : Prop :=
  ∀ k, (P.dm k).IsWellPosed

lemma isWellPosed_def {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    (P : ClusteringProblem K L m n) :
    P.IsWellPosed = (∀ k, (P.dm k).IsWellPosed) := rfl

@[simp, grind =]
lemma isWellPosed_iff {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} :
    P.IsWellPosed ↔ ∀ k, (P.dm k).IsWellPosed := .rfl

/-- Well-posedness of a clustering problem yields well-posedness of each individual `P.dm k`. -/
theorem IsWellPosed.dm_isWellPosed {K L : Type*} {m : K → Type*} {n : Type*} [Fintype n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (k : K) : (P.dm k).IsWellPosed :=
  hP k

end ClusteringProblem

/-! ### $\ell^p$ distance and the $L^1$ unit sphere -/

section LpDist

/-- The $\ell^p$ distance `‖x - y‖_p` on `n → ℝ` for any exponent `p : ℝ≥0∞`, defined via
`PiLp p (fun _ : n ↦ ℝ)`. -/
noncomputable def lpDist (p : ℝ≥0∞) {n : Type*} [Fintype n] (x y : n → ℝ) : ℝ :=
  dist (WithLp.toLp p x) (WithLp.toLp p y)

lemma lpDist_def (p : ℝ≥0∞) {n : Type*} [Fintype n] (x y : n → ℝ) :
    lpDist p x y = dist (WithLp.toLp p x) (WithLp.toLp p y) := rfl

/-- The $\ell^p$ distance is always nonnegative. -/
theorem lpDist_nonneg (p : ℝ≥0∞) {n : Type*} [Fintype n] (x y : n → ℝ) :
    0 ≤ lpDist p x y := by
  rw [lpDist_def]
  rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.dist_eq_card]
    exact Nat.cast_nonneg _
  · rw [PiLp.dist_eq_iSup]
    exact Real.iSup_nonneg fun _ ↦ dist_nonneg
  · rw [PiLp.dist_eq_sum hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) _

/-- The $\ell^p$ distance from a point to itself vanishes. -/
@[simp]
theorem lpDist_self (p : ℝ≥0∞) {n : Type*} [Fintype n] (x : n → ℝ) :
    lpDist p x x = 0 := by
  rw [lpDist_def]
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.dist_eq_card]
  · rw [PiLp.dist_eq_iSup]
    simp
  · rw [PiLp.dist_eq_sum hp]
    simp [hp.ne', (inv_pos.mpr hp).ne']

/-- Symmetry of the $\ell^p$ distance. -/
theorem lpDist_comm (p : ℝ≥0∞) {n : Type*} [Fintype n] (x y : n → ℝ) :
    lpDist p x y = lpDist p y x := by
  rw [lpDist_def, lpDist_def]
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.dist_eq_card, dist_comm]
  · simp [PiLp.dist_eq_iSup, dist_comm]
  · simp [PiLp.dist_eq_sum hp, dist_comm]

/-- Triangle inequality for the $\ell^p$ distance when `1 ≤ p`. -/
theorem lpDist_triangle (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : Type*} [Fintype n] (x y z : n → ℝ) :
    lpDist p x z ≤ lpDist p x y + lpDist p y z :=
  dist_triangle (WithLp.toLp p x) (WithLp.toLp p y) (WithLp.toLp p z)

/-- Expressing `lpDist p x y` as the $\ell^p$ norm of `x - y`. -/
theorem lpDist_eq_norm_sub (p : ℝ≥0∞) {n : Type*} [Fintype n] (x y : n → ℝ) :
    lpDist p x y = ‖WithLp.toLp p (x - y)‖ := by
  rw [lpDist_def]
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.dist_eq_card, PiLp.norm_eq_card, Real.dist_eq]
  · simp [PiLp.dist_eq_iSup, PiLp.norm_eq_ciSup, Real.dist_eq]
  · simp [PiLp.dist_eq_sum hp, PiLp.norm_eq_sum hp, Real.dist_eq]

/-- For `1 ≤ p`, `lpDist p x y = 0` iff `x = y`. -/
@[simp]
theorem lpDist_eq_zero_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : Type*} [Fintype n] {x y : n → ℝ} :
    lpDist p x y = 0 ↔ x = y := by
  rw [lpDist_def, dist_eq_zero, (WithLp.toLp_injective p).eq_iff]

/-- Explicit coordinate-sum formula for the $L^1$ distance `lpDist 1 x y`. -/
theorem lpDist_one_eq {n : Type*} [Fintype n] (x y : n → ℝ) :
    lpDist 1 x y = ∑ j, |x j - y j| := by
  rw [lpDist_def, PiLp.dist_eq_of_L1]
  simp [Real.dist_eq]

/-- Explicit Euclidean square-root formula for the $L^2$ distance `lpDist 2 x y`. -/
theorem lpDist_two_eq {n : Type*} [Fintype n] (x y : n → ℝ) :
    lpDist 2 x y = √(∑ j, (x j - y j) ^ 2) := by
  rw [lpDist_def, PiLp.dist_eq_of_L2]
  simp [Real.dist_eq, sq_abs]

/-- Joint continuity of `lpDist p` on `(n → ℝ) × (n → ℝ)` for `1 ≤ p`. -/
theorem continuous_lpDist (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : Type*} [Fintype n] :
    Continuous (fun q : (n → ℝ) × (n → ℝ) ↦ lpDist p q.1 q.2) :=
  continuous_dist.comp
    (((PiLp.continuous_toLp p (fun _ : n ↦ ℝ)).comp continuous_fst).prodMk
      ((PiLp.continuous_toLp p (fun _ : n ↦ ℝ)).comp continuous_snd))

/-- Convexity of `x ↦ lpDist p x₀ x` on `Set.univ` for `1 ≤ p`. -/
theorem convexOn_lpDist (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : Type*} [Fintype n] (x₀ : n → ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ lpDist p x₀ x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hsub : x₀ - (a • x + b • y) = a • (x₀ - x) + b • (x₀ - y) := by
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      x₀ j - (a * x j + b * y j) = (a + b) * x₀ j - (a * x j + b * y j) := by
        rw [hab, one_mul]
      _ = a * (x₀ j - x j) + b * (x₀ j - y j) := by ring
  rw [lpDist_eq_norm_sub, hsub, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  calc
    ‖a • WithLp.toLp p (x₀ - x) + b • WithLp.toLp p (x₀ - y)‖
        ≤ ‖a • WithLp.toLp p (x₀ - x)‖ + ‖b • WithLp.toLp p (x₀ - y)‖ := norm_add_le _ _
    _ = a * ‖WithLp.toLp p (x₀ - x)‖ + b * ‖WithLp.toLp p (x₀ - y)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ = a * lpDist p x₀ x + b * lpDist p x₀ y := by
        rw [← lpDist_eq_norm_sub, ← lpDist_eq_norm_sub]

end LpDist

section UnitSphereL1

/-- The $L^1$ unit sphere `{c : n → ℝ | ‖c‖₁ = 1}`. -/
def unitSphereL1 (n : Type*) [Fintype n] : Set (n → ℝ) :=
  {c | ‖WithLp.toLp 1 c‖ = 1}

lemma unitSphereL1_def (n : Type*) [Fintype n] :
    unitSphereL1 n = {c | ‖WithLp.toLp 1 c‖ = 1} := rfl

@[simp, grind =]
lemma mem_unitSphereL1_iff {n : Type*} [Fintype n] {c : n → ℝ} :
    c ∈ unitSphereL1 n ↔ ‖WithLp.toLp 1 c‖ = 1 := .rfl

/-- Explicit coordinate-sum formula for the $L^1$ norm `‖WithLp.toLp 1 c‖`. -/
theorem norm_toLp_one_eq_sum_abs {n : Type*} [Fintype n] (c : n → ℝ) :
    ‖WithLp.toLp 1 c‖ = ∑ j, |c j| := by
  simpa [PiLp.toLp_apply, Real.norm_eq_abs] using PiLp.norm_eq_of_L1 (WithLp.toLp 1 c)

/-- In any nonempty dimension `n`, the $L^1$ unit sphere is nonempty. -/
theorem nonempty_unitSphereL1 (n : Type*) [Fintype n] [Nonempty n] :
    (unitSphereL1 n).Nonempty := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty n›
  refine ⟨Pi.single j₀ (1 : ℝ), ?_⟩
  rw [mem_unitSphereL1_iff, PiLp.toLp_single, PiLp.norm_single, norm_one]

/-- Every vector on the $L^1$ unit sphere is nonzero. -/
theorem ne_zero_of_mem_unitSphereL1 {n : Type*} [Fintype n] {c : n → ℝ}
    (hc : c ∈ unitSphereL1 n) : c ≠ 0 := by
  intro h0
  rw [mem_unitSphereL1_iff, h0, norm_toLp_one_eq_sum_abs] at hc
  simp at hc

/-- The $L^1$ unit sphere is closed in `n → ℝ`. -/
theorem isClosed_unitSphereL1 (n : Type*) [Fintype n] : IsClosed (unitSphereL1 n) :=
  isClosed_eq (continuous_norm.comp (PiLp.continuous_toLp 1 (fun _ : n ↦ ℝ))) continuous_const

/-- The $L^1$ unit sphere is bounded in `n → ℝ`. -/
theorem isBounded_unitSphereL1 (n : Type*) [Fintype n] : Bornology.IsBounded (unitSphereL1 n) := by
  rw [Metric.isBounded_iff_subset_closedBall (c := (0 : n → ℝ))]
  refine ⟨1, fun c hc ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have hsum : ∑ i, |c i| = 1 := (norm_toLp_one_eq_sum_abs c).symm.trans hc
  calc
    ‖c j‖ = |c j| := Real.norm_eq_abs _
    _ ≤ ∑ i, |c i| :=
      Finset.single_le_sum (f := fun i ↦ |c i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    _ = 1 := hsum

/-- The $L^1$ unit sphere is compact in `n → ℝ`. -/
theorem isCompact_unitSphereL1 (n : Type*) [Fintype n] : IsCompact (unitSphereL1 n) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_unitSphereL1 n) (isBounded_unitSphereL1 n)

end UnitSphereL1

/-! ### Conic hulls, cluster partitions, centroids, and $L^1$ linearization -/

section ConicHull

/-- The conic hull `cone({g i})` of a finite family `g : ι → E`: vectors expressible as
`∑ i, lam i • g i` with nonnegative weights `0 ≤ lam i` for every `i`. -/
def conicHull (K : Type*) {ι E : Type*} [CommSemiring K] [PartialOrder K]
    [Fintype ι] [AddCommMonoid E] [Module K E] (g : ι → E) : Set E :=
  {z | ∃ lam : ι → K, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i • g i = z}

lemma conicHull_def (K : Type*) {ι E : Type*} [CommSemiring K] [PartialOrder K]
    [Fintype ι] [AddCommMonoid E] [Module K E] (g : ι → E) :
    conicHull K g = {z | ∃ lam : ι → K, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i • g i = z} := rfl

@[simp, grind =]
lemma mem_conicHull_iff {K ι E : Type*} [CommSemiring K] [PartialOrder K]
    [Fintype ι] [AddCommMonoid E] [Module K E] {g : ι → E} {z : E} :
    z ∈ conicHull K g ↔ ∃ lam : ι → K, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i • g i = z := .rfl

/-- Every strict conic combination belongs to the conic hull. -/
theorem strictConicHull_subset_conicHull (K : Type*) {ι E : Type*}
    [CommSemiring K] [PartialOrder K] [Fintype ι] [AddCommMonoid E] [Module K E]
    (g : ι → E) :
    LinearProgramming.strictConicHull K g ⊆ conicHull K g := by
  rintro z hz
  rw [LinearProgramming.mem_strictConicHull_iff] at hz
  obtain ⟨lam, hpos, rfl⟩ := hz
  exact ⟨lam, fun i ↦ (hpos i).le, rfl⟩

/-- The finite-family conic hull `conicHull K g` coincides with `PointedCone.hull K (Set.range g)`.
-/
theorem conicHull_eq_pointedCone_hull (K : Type*) {ι E : Type*}
    [CommSemiring K] [PartialOrder K] [IsOrderedRing K]
    [Fintype ι] [AddCommMonoid E] [Module K E] (g : ι → E) :
    conicHull K g = (PointedCone.hull K (Set.range g) : Set E) := by
  classical
  ext z
  rw [mem_conicHull_iff, SetLike.mem_coe, PointedCone.mem_hull_set]
  constructor
  · rintro ⟨lam, hnn, rfl⟩
    have hmem : ∑ i, lam i • g i ∈ PointedCone.hull K (Set.range g) :=
      (PointedCone.hull K (Set.range g)).sum_mem fun i _ ↦
        PointedCone.smul_mem _ (hnn i) (PointedCone.subset_hull (Set.mem_range_self i))
    exact PointedCone.mem_hull_set.mp hmem
  · rintro ⟨c, hsupp, hc₀, rfl⟩
    let lam : ι → K := fun i ↦
      ∑ y ∈ c.support.attach,
        if Classical.choose (hsupp (Finset.mem_coe.mpr y.2)) = i then c y.1 else 0
    refine ⟨lam, fun i ↦ Finset.sum_nonneg fun y _ ↦ ?_, ?_⟩
    · split_ifs
      · exact hc₀ y.1
      · exact le_rfl
    · have hterm (i : ι) :
          lam i • g i =
            ∑ y ∈ c.support.attach,
              if Classical.choose (hsupp (Finset.mem_coe.mpr y.2)) = i then c y.1 • g i else 0 := by
        simp only [lam, Finset.sum_smul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      calc
        ∑ y ∈ c.support.attach, ∑ i : ι,
            (if Classical.choose (hsupp (Finset.mem_coe.mpr y.2)) = i then c y.1 • g i else 0)
            = ∑ y ∈ c.support.attach,
                c y.1 • g (Classical.choose (hsupp (Finset.mem_coe.mpr y.2))) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_ite_eq Finset.univ (Classical.choose (hsupp (Finset.mem_coe.mpr y.2)))]
          simp
        _ = ∑ y ∈ c.support.attach, c y.1 • y.1 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Classical.choose_spec (hsupp (Finset.mem_coe.mpr y.2))]
        _ = ∑ y ∈ c.support, c y • y := Finset.sum_attach c.support (fun y ↦ c y • y)
        _ = c.sum (fun m r ↦ r • m) := rfl

end ConicHull

section PartitionsAndCentroids

/-- A family `G : L → Finset K` is a **cluster partition** of `K` if every element `k : K`
belongs to a unique cluster `G ℓ`. -/
def IsClusterPartition {K L : Type*} (G : L → Finset K) : Prop :=
  ∀ k, ∃! ℓ, k ∈ G ℓ

lemma isClusterPartition_def {K L : Type*} (G : L → Finset K) :
    IsClusterPartition G = (∀ k, ∃! ℓ, k ∈ G ℓ) := rfl

@[simp, grind =]
lemma isClusterPartition_iff {K L : Type*} {G : L → Finset K} :
    IsClusterPartition G ↔ ∀ k, ∃! ℓ, k ∈ G ℓ := .rfl

/-- The unique cluster index assigned to `k` by a cluster partition `G`. -/
noncomputable def assignOfPartition {K L : Type*} {G : L → Finset K}
    (hG : IsClusterPartition G) (k : K) : L :=
  (hG k).choose

/-- Every element `k` belongs to the cluster `G (assignOfPartition hG k)`. -/
theorem assignOfPartition_spec {K L : Type*} {G : L → Finset K}
    (hG : IsClusterPartition G) (k : K) :
    k ∈ G (assignOfPartition hG k) :=
  (hG k).choose_spec.1

/-- If `k ∈ G ℓ`, then `assignOfPartition hG k = ℓ`. -/
theorem assignOfPartition_eq_of_mem {K L : Type*} {G : L → Finset K}
    (hG : IsClusterPartition G) {k : K} {ℓ : L} (hk : k ∈ G ℓ) :
    assignOfPartition hG k = ℓ :=
  ((hG k).choose_spec.2 ℓ hk).symm

/-- Membership in `G ℓ` is equivalent to `assignOfPartition hG k = ℓ`. -/
theorem mem_iff_assignOfPartition_eq {K L : Type*} {G : L → Finset K}
    (hG : IsClusterPartition G) {k : K} {ℓ : L} :
    k ∈ G ℓ ↔ assignOfPartition hG k = ℓ :=
  ⟨assignOfPartition_eq_of_mem hG, fun h ↦ h ▸ assignOfPartition_spec hG k⟩

/-- The cluster partition induced by an assignment map `a : K → L`. -/
def partitionOfAssign {K L : Type*} [Fintype K] [DecidableEq L]
    (a : K → L) (ℓ : L) : Finset K :=
  Finset.univ.filter fun k ↦ a k = ℓ

lemma partitionOfAssign_def {K L : Type*} [Fintype K] [DecidableEq L]
    (a : K → L) (ℓ : L) :
    partitionOfAssign a ℓ = Finset.univ.filter fun k ↦ a k = ℓ := rfl

@[simp, grind =]
lemma mem_partitionOfAssign_iff {K L : Type*} [Fintype K] [DecidableEq L]
    {a : K → L} {ℓ : L} {k : K} :
    k ∈ partitionOfAssign a ℓ ↔ a k = ℓ := by
  simp [partitionOfAssign]

/-- Every assignment map `a : K → L` induces a cluster partition `partitionOfAssign a`. -/
theorem isClusterPartition_partitionOfAssign {K L : Type*} [Fintype K] [DecidableEq L]
    (a : K → L) : IsClusterPartition (partitionOfAssign a) := fun k ↦
  ⟨a k, mem_partitionOfAssign_iff.mpr rfl, fun _ h ↦ (mem_partitionOfAssign_iff.mp h).symm⟩

/-- Recovering the assignment map from `partitionOfAssign a`. -/
@[simp]
theorem assignOfPartition_partitionOfAssign {K L : Type*} [Fintype K] [DecidableEq L]
    (a : K → L) :
    assignOfPartition (isClusterPartition_partitionOfAssign a) = a :=
  funext fun _ ↦ assignOfPartition_eq_of_mem _ (mem_partitionOfAssign_iff.mpr rfl)

/-- Recovering the cluster partition from `assignOfPartition hG`. -/
theorem partitionOfAssign_assignOfPartition {K L : Type*} [Fintype K] [DecidableEq L]
    {G : L → Finset K} (hG : IsClusterPartition G) :
    partitionOfAssign (assignOfPartition hG) = G := by
  ext ℓ k
  simp [mem_iff_assignOfPartition_eq hG]

/-- When `K` and `L` are finite, there are finitely many cluster partitions `L → Finset K`. -/
theorem finite_isClusterPartition {K L : Type*} [Finite K] [Finite L] :
    {G : L → Finset K | IsClusterPartition G}.Finite :=
  Set.toFinite _

/-- Every finite index set `K` admits at least one cluster partition into a nonempty cluster index
type `L`. -/
theorem exists_isClusterPartition {K L : Type*} [Finite K] [Nonempty L] :
    ∃ G : L → Finset K, IsClusterPartition G := by
  classical
  let _ := Fintype.ofFinite K
  obtain ⟨ℓ₀⟩ := ‹Nonempty L›
  exact ⟨partitionOfAssign fun _ ↦ ℓ₀, isClusterPartition_partitionOfAssign _⟩

/-- The empirical centroid `(G.card)⁻¹ • ∑ k ∈ G, f k` of a finite cluster `G : Finset K`. -/
noncomputable def clusterCentroid {K n : Type*} (G : Finset K) (f : K → (n → ℝ)) : n → ℝ :=
  ((G.card : ℝ)⁻¹) • ∑ k ∈ G, f k

lemma clusterCentroid_def {K n : Type*} (G : Finset K) (f : K → (n → ℝ)) :
    clusterCentroid G f = ((G.card : ℝ)⁻¹) • ∑ k ∈ G, f k := rfl

@[simp, grind =]
lemma clusterCentroid_apply {K n : Type*} (G : Finset K) (f : K → (n → ℝ)) (j : n) :
    clusterCentroid G f j = (G.card : ℝ)⁻¹ * ∑ k ∈ G, f k j := by
  simp [clusterCentroid, Finset.sum_apply, smul_eq_mul]

end PartitionsAndCentroids

section BoolAndL1Decomp

/-- Real indicator embedding of a Boolean variable (`true ↦ 1`, `false ↦ 0`). -/
def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

lemma boolToReal_def (b : Bool) : boolToReal b = if b then 1 else 0 := rfl

@[simp]
lemma boolToReal_true : boolToReal true = 1 := rfl

@[simp]
lemma boolToReal_false : boolToReal false = 0 := rfl

/-- `boolToReal b` is always nonnegative. -/
theorem boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> norm_num

/-- `boolToReal b` is always at most `1`. -/
theorem boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> norm_num

/-- A finite sum of `boolToReal (u ℓ)` equals `1` iff `u ℓ = true` for a unique `ℓ`. -/
theorem sum_boolToReal_eq_one_iff {L : Type*} [Fintype L] (u : L → Bool) :
    ∑ ℓ : L, boolToReal (u ℓ) = 1 ↔ ∃! ℓ, u ℓ = true := by
  classical
  have hsum :
      ∑ ℓ : L, boolToReal (u ℓ) = ((Finset.univ.filter fun ℓ ↦ u ℓ = true).card : ℝ) := by
    calc
      ∑ ℓ : L, boolToReal (u ℓ) = ∑ ℓ : L, (if u ℓ = true then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun ℓ _ ↦ by cases u ℓ <;> simp
      _ = ((Finset.univ.filter fun ℓ ↦ u ℓ = true).card : ℝ) := by simp [Finset.sum_boole]
  rw [hsum, Nat.cast_eq_one, Finset.card_eq_one]
  constructor
  · rintro ⟨ℓ₀, hflt⟩
    have hmem : ℓ₀ ∈ Finset.univ.filter fun ℓ ↦ u ℓ = true := hflt ▸ Finset.mem_singleton_self ℓ₀
    refine ⟨ℓ₀, (Finset.mem_filter.mp hmem).2, fun ℓ hℓ ↦ ?_⟩
    have hℓ_mem : ℓ ∈ Finset.univ.filter fun ℓ ↦ u ℓ = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ⟩
    rw [hflt, Finset.mem_singleton] at hℓ_mem
    exact hℓ_mem
  · rintro ⟨ℓ₀, hℓ₀, huniq⟩
    refine ⟨ℓ₀, Finset.ext fun ℓ ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ huniq ℓ h, fun h ↦ h ▸ hℓ₀⟩

/-- Mixed-integer linearization of the $L^1$ unit-sphere constraint `‖c‖₁ = 1` via positive and
negative parts `cPos`, `cNeg` and binary sign selectors `z`. -/
def IsL1Decomp {n : Type*} [Fintype n] (c cPos cNeg : n → ℝ) (z : n → Bool) : Prop :=
  c = cPos - cNeg ∧ (∀ j, cPos j ≤ boolToReal (z j)) ∧
    (∀ j, cNeg j ≤ 1 - boolToReal (z j)) ∧ (∑ j, (cPos j + cNeg j) = 1) ∧
    (∀ j, 0 ≤ cPos j) ∧ (∀ j, 0 ≤ cNeg j)

lemma isL1Decomp_def {n : Type*} [Fintype n] (c cPos cNeg : n → ℝ) (z : n → Bool) :
    IsL1Decomp c cPos cNeg z =
      (c = cPos - cNeg ∧ (∀ j, cPos j ≤ boolToReal (z j)) ∧
        (∀ j, cNeg j ≤ 1 - boolToReal (z j)) ∧ (∑ j, (cPos j + cNeg j) = 1) ∧
        (∀ j, 0 ≤ cPos j) ∧ (∀ j, 0 ≤ cNeg j)) := rfl

@[simp, grind =]
lemma isL1Decomp_iff {n : Type*} [Fintype n] {c cPos cNeg : n → ℝ} {z : n → Bool} :
    IsL1Decomp c cPos cNeg z ↔
      c = cPos - cNeg ∧ (∀ j, cPos j ≤ boolToReal (z j)) ∧
        (∀ j, cNeg j ≤ 1 - boolToReal (z j)) ∧ (∑ j, (cPos j + cNeg j) = 1) ∧
        (∀ j, 0 ≤ cPos j) ∧ (∀ j, 0 ≤ cNeg j) := .rfl

/-- Any vector `c` admitting an `IsL1Decomp` witness belongs to the $L^1$ unit sphere. -/
theorem mem_unitSphereL1_of_isL1Decomp {n : Type*} [Fintype n]
    {c cPos cNeg : n → ℝ} {z : n → Bool} (h : IsL1Decomp c cPos cNeg z) :
    c ∈ unitSphereL1 n := by
  obtain ⟨rfl, hzPos, hzNeg, hsum, hPos0, hNeg0⟩ := h
  rw [mem_unitSphereL1_iff, norm_toLp_one_eq_sum_abs]
  have hcoord : ∀ j, |(cPos - cNeg) j| = cPos j + cNeg j := fun j ↦ by
    cases hz : z j
    · have hcp : cPos j = 0 := le_antisymm (by simpa [hz] using hzPos j) (hPos0 j)
      simp only [Pi.sub_apply, hcp, zero_sub, abs_neg, zero_add]
      exact abs_of_nonneg (hNeg0 j)
    · have hcn : cNeg j = 0 := le_antisymm (by simpa [hz] using hzNeg j) (hNeg0 j)
      simp only [Pi.sub_apply, hcn, sub_zero, add_zero]
      exact abs_of_nonneg (hPos0 j)
  simp_rw [hcoord]
  exact hsum

/-- Every vector on the $L^1$ unit sphere admits an `IsL1Decomp` witness. -/
theorem exists_isL1Decomp_of_mem_unitSphereL1 {n : Type*} [Fintype n] {c : n → ℝ}
    (hc : c ∈ unitSphereL1 n) :
    ∃ (cPos cNeg : n → ℝ) (z : n → Bool), IsL1Decomp c cPos cNeg z := by
  classical
  let cPos : n → ℝ := fun j ↦ if 0 ≤ c j then c j else 0
  let cNeg : n → ℝ := fun j ↦ if 0 ≤ c j then 0 else -c j
  let z : n → Bool := fun j ↦ decide (0 ≤ c j)
  have hsum_abs : ∑ j, |c j| = 1 := (norm_toLp_one_eq_sum_abs c).symm.trans hc
  have hle_one : ∀ j, |c j| ≤ 1 := fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans_eq hsum_abs
  refine ⟨cPos, cNeg, z, ?_, fun j ↦ ?_, fun j ↦ ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · ext j
    dsimp [cPos, cNeg]
    split_ifs <;> ring
  · dsimp [cPos, z]
    by_cases hj : 0 ≤ c j
    · simp only [hj, ↓reduceIte, decide_true, boolToReal_true]
      exact (abs_of_nonneg hj).symm.trans_le (hle_one j)
    · simp [hj]
  · dsimp [cNeg, z]
    by_cases hj : 0 ≤ c j
    · simp [hj]
    · simp only [hj, ↓reduceIte, decide_false, boolToReal_false, sub_zero]
      exact (abs_of_neg (not_le.mp hj)).symm.trans_le (hle_one j)
  · have hcoord : ∀ j, cPos j + cNeg j = |c j| := fun j ↦ by
      dsimp [cPos, cNeg]
      split_ifs with hj
      · simp [abs_of_nonneg hj]
      · simp [abs_of_neg (not_le.mp hj)]
    simp_rw [hcoord]
    exact hsum_abs
  · dsimp [cPos]
    split_ifs with hj <;> [exact hj; exact le_rfl]
  · dsimp [cNeg]
    split_ifs with hj
    · exact le_rfl
    · exact neg_nonneg.mpr (not_le.mp hj).le

end BoolAndL1Decomp

/-! ### Concrete `Fin 2 → ℝ` well-posedness witnesses -/

section Witnesses

private def unitBoxRowsFin2 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, 0 => -1
    | 2, 1 => 0
    | 3, 0 => 0
    | 3, 1 => -1

private def unitBoxRhsFin2 : Fin 4 → ℝ := ![0, 0, -1, -1]

private def unitBoxFin2 : DecisionProblem (Fin 4) (Fin 2) :=
  ⟨unitBoxRowsFin2, unitBoxRhsFin2⟩

private lemma mem_feasibleSet_unitBoxFin2_iff {x : Fin 2 → ℝ} :
    x ∈ unitBoxFin2.feasibleSet ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ 1 ∧ x 1 ≤ 1 := by
  rw [DecisionProblem.mem_feasibleSet_iff, DecisionProblem.isFeasible_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
  norm_num [unitBoxFin2, unitBoxRowsFin2, unitBoxRhsFin2, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

private lemma unitBoxFin2_isWellPosed : unitBoxFin2.IsWellPosed := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ))]
    refine ⟨1, fun x hx ↦ ?_⟩
    obtain ⟨h0, h1, h01, h11⟩ := mem_feasibleSet_unitBoxFin2_iff.mp hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    fin_cases j <;> dsimp
    · rw [abs_of_nonneg h0]; exact h01
    · rw [abs_of_nonneg h1]; exact h11
  · rw [Optimization.LatticeFree.isIrredundantHalfspaceRep_iff]
    refine ⟨fun i h0 ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i
      · have := congrFun h0 0; norm_num [unitBoxFin2, unitBoxRowsFin2] at this
      · have := congrFun h0 1; norm_num [unitBoxFin2, unitBoxRowsFin2] at this
      · have := congrFun h0 0; norm_num [unitBoxFin2, unitBoxRowsFin2] at this
      · have := congrFun h0 1; norm_num [unitBoxFin2, unitBoxRowsFin2] at this
    · refine ⟨fun _ ↦ (1 / 2 : ℝ), fun i ↦ ?_⟩
      fin_cases i <;> norm_num [unitBoxFin2, unitBoxRowsFin2, unitBoxRhsFin2, dotProduct,
        Fin.sum_univ_two]
    · fin_cases i
      · refine ⟨![0, 1 / 2],
          by norm_num [unitBoxFin2, unitBoxRowsFin2, unitBoxRhsFin2, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ ?_⟩
        fin_cases j <;> first | exact absurd rfl hj |
          norm_num [unitBoxFin2, unitBoxRowsFin2, unitBoxRhsFin2, dotProduct, Fin.sum_univ_two]
      · refine ⟨![1 / 2, 0],
          by norm_num [unitBoxFin2, unitBoxRowsFin2, unitBoxRhsFin2, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ ?_⟩
        fin_cases j <;> first | exact absurd rfl hj |
          norm_num [unitBoxFin2, unitBoxRowsFin2, unitBoxRhsFin2, dotProduct, Fin.sum_univ_two]
      · refine ⟨![1, 1 / 2],
          by norm_num [unitBoxFin2, unitBoxRowsFin2, unitBoxRhsFin2, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ ?_⟩
        fin_cases j <;> first | exact absurd rfl hj |
          norm_num [unitBoxFin2, unitBoxRowsFin2, unitBoxRhsFin2, dotProduct, Fin.sum_univ_two]
      · refine ⟨![1 / 2, 1],
          by norm_num [unitBoxFin2, unitBoxRowsFin2, unitBoxRhsFin2, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ ?_⟩
        fin_cases j <;> first | exact absurd rfl hj |
          norm_num [unitBoxFin2, unitBoxRowsFin2, unitBoxRhsFin2, dotProduct, Fin.sum_univ_two]
  · intro i
    rw [norm_toLp_one_eq_sum_abs]
    fin_cases i <;> norm_num [unitBoxFin2, unitBoxRowsFin2, Fin.sum_univ_two]

/-- Positive intended-domain witness on `Fin 2 → ℝ`: the unit square `[0, 1]^2` gives a
well-posed `DecisionProblem (Fin 4) (Fin 2)`. -/
theorem exists_wellPosed_decisionProblem_fin2 :
    ∃ dm : DecisionProblem (Fin 4) (Fin 2), dm.IsWellPosed :=
  ⟨unitBoxFin2, unitBoxFin2_isWellPosed⟩

/-- Negative witness on `Fin 2 → ℝ`: an unnormalized zero-row problem fails
`DecisionProblem.IsWellPosed`. -/
theorem exists_not_wellPosed_decisionProblem_fin2 :
    ∃ dm : DecisionProblem (Fin 4) (Fin 2), ¬ dm.IsWellPosed := by
  refine ⟨⟨0, 0⟩, fun h ↦ ?_⟩
  have hnorm := h.norm_row_eq_one 0
  rw [norm_toLp_one_eq_sum_abs] at hnorm
  simp at hnorm

/-- Positive intended-domain witness for `ClusteringProblem.IsWellPosed` on `Fin 2 → ℝ`. -/
theorem exists_wellPosed_clusteringProblem_fin2 :
    ∃ P : ClusteringProblem (Fin 2) (Fin 2) (fun _ ↦ Fin 4) (Fin 2), P.IsWellPosed :=
  ⟨⟨fun _ ↦ unitBoxFin2, fun k ↦ if k = 0 then ![1, 0] else ![0, 1]⟩,
    fun _ ↦ unitBoxFin2_isWellPosed⟩

end Witnesses

end OptimalityClustering

end Papers.arxiv_2107_05351
