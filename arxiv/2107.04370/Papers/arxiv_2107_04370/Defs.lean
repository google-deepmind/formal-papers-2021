module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Lingying Huang, Lidong He,
   Subhrakanti Dey, Ling Shi, "A Differential Private Method for Distributed Optimization in
   Directed Networks via State Decomposition", arXiv:2107.04370 (v2),
   https://arxiv.org/abs/2107.04370. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Core Definitions and Algebraic Identities for SD-Push-Pull

Formalizes the directed network model, strongly convex smooth distributed optimization problem,
state-decomposition Push-Pull (`SD-Push-Pull`) algorithm, induced matrix norms, and exact
gradient-tracking error recurrences from Sections II–IV of Chen, Huang, He, Dey, and Shi
(`arXiv:2107.04370v2`).

## Main declarations

* `Papers.arxiv_2107_04370.induceDigraph`, `inNeighbors`, `outNeighbors`,
  `HasSpanningTreeAt`, `CommonSpanningRoot`: directed communication graphs induced by nonnegative
  weight matrices and spanning-tree root conditions.
* `Papers.arxiv_2107_04370.globalObj`, `globalGrad`, `IsStrongConvexSmoothCost`,
  `optimalPoint`: distributed convex optimization objective, smoothness/strong-convexity
  assumptions, and unique global minimizer.
* `Papers.arxiv_2107_04370.stateDecompMatrix`, `stateProjMatrix`, `IsValidWeightMatrices`,
  `sdPushPullTraj`, `gradDiffTraj`: matrix and agent-wise formulations of SD-Push-Pull.
* `Papers.arxiv_2107_04370.inducedMatNorm`, `l2VecNorm`, `matAct`: induced matrix norms on
  `ι → EuclideanSpace ℝ (Fin p)` and row-wise linear matrix action.
* `Papers.arxiv_2107_04370.avgGradTrack_eq`, `weightedAvgX_step_decomp`,
  `consensusErrorX_step_eq`, `gradTrackErrorY_step_eq`: exact algebraic identities for the
  average gradient tracking `(7)`, weighted-average decomposition `(9)`, consensus error `(10)`,
  and gradient tracking error dynamics `(11)`.
-/

@[expose] public section

open PaperLib.Optimization.FirstOrder
open scoped BigOperators Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2107_04370

/-! ### 1. Directed Network Model (Section II.A) -/

section NetworkModel

/-- The directed graph `𝒢_M` induced by a matrix `M : Matrix (Fin n) (Fin n) ℝ`, with a directed
edge from agent `j` to agent `i` whenever `0 < M i j` (matching `N_{M, i}^{in}` at line 109,
Algorithm 1 `(3a)`–`(4)`, and Section V line 718; line 108 swaps `(j, i)` in prose). -/
def induceDigraph {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Digraph (Fin n) where
  Adj j i := 0 < M i j

theorem induceDigraph_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    induceDigraph M = ⟨fun j i ↦ 0 < M i j⟩ := rfl

@[simp, grind =]
theorem induceDigraph_adj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    (induceDigraph M).Adj j i ↔ 0 < M i j := Iff.rfl

/-- In-neighbors `N_{M, i}^{in}` of agent `i` in `𝒢_M`. -/
noncomputable def inNeighbors {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun j ↦ 0 < M i j

theorem inNeighbors_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    inNeighbors M i = Finset.univ.filter fun j ↦ 0 < M i j := rfl

@[simp, grind =]
theorem mem_inNeighbors_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    j ∈ inNeighbors M i ↔ 0 < M i j := by
  simp [inNeighbors]

/-- Out-neighbors `N_{M, i}^{out}` of agent `i` in `𝒢_M`. -/
noncomputable def outNeighbors {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun j ↦ 0 < M j i

theorem outNeighbors_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    outNeighbors M i = Finset.univ.filter fun j ↦ 0 < M j i := rfl

@[simp, grind =]
theorem mem_outNeighbors_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    j ∈ outNeighbors M i ↔ 0 < M j i := by
  simp [outNeighbors]

/-- Vertex `r` is a root of a directed spanning tree in `G` if every vertex is reachable from `r`
along directed paths in `G`. -/
def HasSpanningTreeAt {n : ℕ} (G : Digraph (Fin n)) (r : Fin n) : Prop :=
  ∀ j : Fin n, Relation.ReflTransGen G.Adj r j

theorem hasSpanningTreeAt_def {n : ℕ} (G : Digraph (Fin n)) (r : Fin n) :
    HasSpanningTreeAt G r = ∀ j : Fin n, Relation.ReflTransGen G.Adj r j := rfl

@[simp, grind =]
theorem hasSpanningTreeAt_iff {n : ℕ} (G : Digraph (Fin n)) (r : Fin n) :
    HasSpanningTreeAt G r ↔ ∀ j : Fin n, Relation.ReflTransGen G.Adj r j := Iff.rfl

/-- Assumption 3: `𝒢_R` and `𝒢_{Cᵀ}` each contain a spanning tree sharing a common root agent
`r ∈ Fin n`. -/
def CommonSpanningRoot {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  ∃ r : Fin n,
    (∀ j : Fin n, Relation.ReflTransGen (induceDigraph R).Adj r j) ∧
    (∀ j : Fin n ⊕ Fin n, Relation.ReflTransGen (fun a b ↦ 0 < C a b) (Sum.inl r) j)

theorem commonSpanningRoot_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    CommonSpanningRoot R C =
      (∃ r : Fin n,
        (∀ j : Fin n, Relation.ReflTransGen (induceDigraph R).Adj r j) ∧
        (∀ j : Fin n ⊕ Fin n, Relation.ReflTransGen (fun a b ↦ 0 < C a b) (Sum.inl r) j)) := rfl

@[simp, grind =]
theorem commonSpanningRoot_iff {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    CommonSpanningRoot R C ↔
      ∃ r : Fin n,
        (∀ j : Fin n, Relation.ReflTransGen (induceDigraph R).Adj r j) ∧
        (∀ j : Fin n ⊕ Fin n, Relation.ReflTransGen (fun a b ↦ 0 < C a b) (Sum.inl r) j) :=
  Iff.rfl

end NetworkModel

/-! ### 2. Distributed Optimization Objective & Assumption 1 (Section II.C) -/

section OptimizationProblem

/-- Global aggregate objective function `∑ i, f i x` on `EuclideanSpace ℝ (Fin p)`. -/
def globalObj {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin n, f i x

theorem globalObj_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    globalObj f x = ∑ i : Fin n, f i x := rfl

@[simp, grind =]
theorem globalObj_apply {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    globalObj f x = ∑ i : Fin n, f i x := rfl

/-- Sum of local gradients `∑ i, g i x` on `EuclideanSpace ℝ (Fin p)`. -/
def globalGrad {n p : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  ∑ i : Fin n, g i x

theorem globalGrad_def {n p : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) :
    globalGrad g x = ∑ i : Fin n, g i x := rfl

@[simp, grind =]
theorem globalGrad_apply {n p : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) :
    globalGrad g x = ∑ i : Fin n, g i x := rfl

/-- Assumption 1: Each local objective `f i` is `μ`-strongly convex on `Set.univ` (`0 < μ`) and
everywhere differentiable with `L`-Lipschitz continuous gradient `g i` (`0 < L`). -/
def IsStrongConvexSmoothCost {n p : ℕ} (μ L : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) : Prop :=
  0 < μ ∧ 0 < L ∧ ∀ i : Fin n,
    StrongConvexOn Set.univ μ (f i) ∧
    (∀ x : EuclideanSpace ℝ (Fin p), HasGradientAt (f i) (g i x) x) ∧
    LipschitzWith (Real.toNNReal L) (g i)

theorem isStrongConvexSmoothCost_def {n p : ℕ} (μ L : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    IsStrongConvexSmoothCost μ L f g =
      (0 < μ ∧ 0 < L ∧ ∀ i : Fin n,
        StrongConvexOn Set.univ μ (f i) ∧
        (∀ x : EuclideanSpace ℝ (Fin p), HasGradientAt (f i) (g i x) x) ∧
        LipschitzWith (Real.toNNReal L) (g i)) := rfl

/-- Strong monotonicity of each local gradient under `IsStrongConvexSmoothCost`. -/
theorem IsStrongConvexSmoothCost.inner_grad_sub_ge {n p : ℕ} {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : IsStrongConvexSmoothCost μ L f g) (i : Fin n) (x y : EuclideanSpace ℝ (Fin p)) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪g i x - g i y, x - y⟫_ℝ := by
  obtain ⟨_, _, hi⟩ := h
  obtain ⟨hsc, hg, _⟩ := hi i
  exact TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hsc
    (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg z)) x y

/-- Lipschitz bound on each local gradient under `IsStrongConvexSmoothCost`. -/
theorem IsStrongConvexSmoothCost.norm_grad_sub_le {n p : ℕ} {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : IsStrongConvexSmoothCost μ L f g) (i : Fin n) (x y : EuclideanSpace ℝ (Fin p)) :
    ‖g i x - g i y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨_, hL, hi⟩ := h
  obtain ⟨_, _, hlip⟩ := hi i
  have hd := hlip.dist_le_mul x y
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le] at hd

/-- Under `IsStrongConvexSmoothCost` with `n ≥ 1` and `p ≥ 1`, `μ ≤ L` holds automatically. -/
theorem IsStrongConvexSmoothCost.mu_le_L {n p : ℕ} [NeZero n] [NeZero p] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : IsStrongConvexSmoothCost μ L f g) : μ ≤ L := by
  obtain ⟨_, hL, hi⟩ := h
  obtain ⟨hsc, hg, hlip⟩ := hi 0
  have hsmooth : TauCeti.HasLipschitzGrad L (f 0) (g 0) := by
    refine ⟨hL.le, fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg z), fun x y ↦ ?_⟩
    have hd := hlip.dist_le_mul x y
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le] at hd
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin p)) := by
    refine ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun heq ↦ ?_⟩⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v 0) heq
    simp at h0
  exact hsc.le_of_hasLipschitzGrad hsmooth

/-- Global objective is `(n * μ)`-strongly convex on `Set.univ`. -/
theorem IsStrongConvexSmoothCost.strongConvexOn_globalObj {n p : ℕ} {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : IsStrongConvexSmoothCost μ L f g) :
    StrongConvexOn Set.univ ((n : ℝ) * μ) (globalObj f) := by
  obtain ⟨_, _, hi⟩ := h
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsum : ∑ i : Fin n, (a * f i x + b * f i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) =
      (∑ i : Fin n, (a * f i x + b * f i y)) - a * b * ((n : ℝ) * μ / 2 * ‖x - y‖ ^ 2) := by
    simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  simp only [globalObj_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← hsum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [smul_eq_mul] using (hi i).1.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-- Global objective has gradient `globalGrad g x` at every `x`. -/
theorem IsStrongConvexSmoothCost.hasGradientAt_globalObj {n p : ℕ} {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : IsStrongConvexSmoothCost μ L f g) (x : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (globalObj f) (globalGrad g x) x := by
  obtain ⟨_, _, hi⟩ := h
  suffices ∀ s : Finset (Fin n),
      HasGradientAt (fun z ↦ ∑ i ∈ s, f i z) (∑ i ∈ s, g i x) x from this Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGradientAt_const x (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 := hasGradientAt_iff_hasFDerivAt_innerSL.mp ((hi a).2.1 x)
    have h2 := hasGradientAt_iff_hasFDerivAt_innerSL.mp ih
    have h12 := HasFDerivAt.add h1 h2
    rw [← map_add (innerSL ℝ)] at h12
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr h12

/-- Existence and uniqueness of the global minimizer `x⋆ ∈ ℝ^p` under Assumption 1 (`n ≥ 1`). -/
theorem IsStrongConvexSmoothCost.existsUnique_optimalPoint {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : IsStrongConvexSmoothCost μ L f g) :
    ∃! xstar : EuclideanSpace ℝ (Fin p), IsMinOn (globalObj f) Set.univ xstar := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  exact existsUnique_isMinOn_of_strongConvexOn (mul_pos hn h.1) h.strongConvexOn_globalObj

/-- The unique global minimizer `x⋆` of `∑ i, f i x` under Assumption 1. -/
noncomputable def optimalPoint {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : IsStrongConvexSmoothCost μ L f g) : EuclideanSpace ℝ (Fin p) :=
  Classical.choose h.existsUnique_optimalPoint

theorem optimalPoint_isMinOn {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : IsStrongConvexSmoothCost μ L f g) :
    IsMinOn (globalObj f) Set.univ (optimalPoint h) :=
  (Classical.choose_spec h.existsUnique_optimalPoint).1

theorem optimalPoint_unique {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : IsStrongConvexSmoothCost μ L f g) {y : EuclideanSpace ℝ (Fin p)}
    (hy : IsMinOn (globalObj f) Set.univ y) : y = optimalPoint h :=
  (Classical.choose_spec h.existsUnique_optimalPoint).2 y hy

/-- First-order optimality condition `∑ i, g i x⋆ = 0` at `optimalPoint h`. -/
theorem globalGrad_optimalPoint_eq_zero {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h : IsStrongConvexSmoothCost μ L f g) :
    globalGrad g (optimalPoint h) = 0 :=
  (isMinOn_iff_gradient_eq_zero_of_convexOn
    (h.strongConvexOn_globalObj.convexOn
      (fun r ↦ mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg n) h.1.le) zero_le_two)
        (sq_nonneg r)))
    h.hasGradientAt_globalObj (optimalPoint h)).mp (optimalPoint_isMinOn h)

end OptimizationProblem

/-! ### 3. Matrix Action, Induced Matrix Norms, and SD-Push-Pull Dynamics (Sections III–IV) -/

section Dynamics

/-- Left multiplication of a state array `X : κ → EuclideanSpace ℝ (Fin p)` by a matrix
`M : Matrix ι κ ℝ`. -/
def matAct {ι κ : Type*} [Fintype κ] {p : ℕ} (M : Matrix ι κ ℝ)
    (X : κ → EuclideanSpace ℝ (Fin p)) : ι → EuclideanSpace ℝ (Fin p) :=
  fun i ↦ ∑ j : κ, M i j • X j

theorem matAct_def {ι κ : Type*} [Fintype κ] {p : ℕ} (M : Matrix ι κ ℝ)
    (X : κ → EuclideanSpace ℝ (Fin p)) :
    matAct M X = fun i ↦ ∑ j : κ, M i j • X j := rfl

@[simp, grind =]
theorem matAct_apply {ι κ : Type*} [Fintype κ] {p : ℕ} (M : Matrix ι κ ℝ)
    (X : κ → EuclideanSpace ℝ (Fin p)) (i : ι) :
    matAct M X i = ∑ j : κ, M i j • X j := rfl

@[simp]
theorem matAct_one {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (X : ι → EuclideanSpace ℝ (Fin p)) :
    matAct (1 : Matrix ι ι ℝ) X = X := by
  ext i r
  simp [Matrix.one_apply]

@[simp]
theorem matAct_zero {ι κ : Type*} [Fintype κ] {p : ℕ} (X : κ → EuclideanSpace ℝ (Fin p)) :
    matAct (0 : Matrix ι κ ℝ) X = 0 := by
  ext i r
  simp

@[simp]
theorem matAct_apply_zero {ι κ : Type*} [Fintype κ] {p : ℕ} (M : Matrix ι κ ℝ) :
    matAct M (0 : κ → EuclideanSpace ℝ (Fin p)) = 0 := by
  ext i r
  simp

theorem matAct_add {ι κ : Type*} [Fintype κ] {p : ℕ} (M : Matrix ι κ ℝ)
    (X Y : κ → EuclideanSpace ℝ (Fin p)) :
    matAct M (X + Y) = matAct M X + matAct M Y := by
  ext i r
  simp [Finset.sum_add_distrib]

theorem matAct_sub {ι κ : Type*} [Fintype κ] {p : ℕ} (M : Matrix ι κ ℝ)
    (X Y : κ → EuclideanSpace ℝ (Fin p)) :
    matAct M (X - Y) = matAct M X - matAct M Y := by
  ext i r
  simp [Finset.sum_sub_distrib, mul_sub]

theorem matAct_smul {ι κ : Type*} [Fintype κ] {p : ℕ} (M : Matrix ι κ ℝ) (c : ℝ)
    (X : κ → EuclideanSpace ℝ (Fin p)) :
    matAct M (c • X) = c • matAct M X := by
  ext i r
  simp only [matAct_apply, Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Fintype.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem add_matAct {ι κ : Type*} [Fintype κ] {p : ℕ} (M₁ M₂ : Matrix ι κ ℝ)
    (X : κ → EuclideanSpace ℝ (Fin p)) :
    matAct (M₁ + M₂) X = matAct M₁ X + matAct M₂ X := by
  ext i r
  simp [Finset.sum_add_distrib, add_mul]

theorem sub_matAct {ι κ : Type*} [Fintype κ] {p : ℕ} (M₁ M₂ : Matrix ι κ ℝ)
    (X : κ → EuclideanSpace ℝ (Fin p)) :
    matAct (M₁ - M₂) X = matAct M₁ X - matAct M₂ X := by
  ext i r
  simp [Finset.sum_sub_distrib, sub_mul]

theorem smul_matAct {ι κ : Type*} [Fintype κ] {p : ℕ} (c : ℝ) (M : Matrix ι κ ℝ)
    (X : κ → EuclideanSpace ℝ (Fin p)) :
    matAct (c • M) X = c • matAct M X := by
  ext i r
  simp only [matAct_apply, Matrix.smul_apply, Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Fintype.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem matAct_mul {ι κ μ : Type*} [Fintype κ] [Fintype μ] {p : ℕ}
    (M₁ : Matrix ι κ ℝ) (M₂ : Matrix κ μ ℝ) (X : μ → EuclideanSpace ℝ (Fin p)) :
    matAct (M₁ * M₂) X = matAct M₁ (matAct M₂ X) := by
  ext i r
  simp only [matAct_apply, Matrix.mul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Fintype.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

theorem matAct_vecMulVec {ι κ : Type*} [Fintype κ] {p : ℕ} (u : ι → ℝ) (w : κ → ℝ)
    (X : κ → EuclideanSpace ℝ (Fin p)) :
    matAct (Matrix.vecMulVec u w) X = fun i ↦ u i • (∑ j : κ, w j • X j) := by
  ext i r
  simp only [matAct_apply, Matrix.vecMulVec_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Fintype.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Standard Euclidean `ℓ₂` norm on finite-dimensional coordinate vectors `ι → ℝ`. -/
noncomputable def l2VecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (v i) ^ 2)

theorem l2VecNorm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    l2VecNorm v = Real.sqrt (∑ i : ι, (v i) ^ 2) := rfl

theorem l2VecNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ l2VecNorm v :=
  Real.sqrt_nonneg _

theorem l2VecNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (l2VecNorm v) ^ 2 = ∑ i : ι, (v i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Definition 3: Matrix norm on `ι → EuclideanSpace ℝ (Fin p)` induced by a vector norm `ν`
via `‖X‖ = ‖[ν(X^{(1)}), …, ν(X^{(p)})]‖₂`. -/
noncomputable def inducedMatNorm {ι : Type*} {p : ℕ} (ν : (ι → ℝ) → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.sqrt (∑ r : Fin p, (ν (fun i : ι ↦ X i r)) ^ 2)

theorem inducedMatNorm_def {ι : Type*} {p : ℕ} (ν : (ι → ℝ) → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin p)) :
    inducedMatNorm ν X = Real.sqrt (∑ r : Fin p, (ν (fun i : ι ↦ X i r)) ^ 2) := rfl

theorem inducedMatNorm_nonneg {ι : Type*} {p : ℕ} (ν : (ι → ℝ) → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin p)) : 0 ≤ inducedMatNorm ν X :=
  Real.sqrt_nonneg _

theorem inducedMatNorm_sq {ι : Type*} {p : ℕ} (ν : (ι → ℝ) → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin p)) :
    (inducedMatNorm ν X) ^ 2 = ∑ r : Fin p, (ν (fun i : ι ↦ X i r)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `ν = l2VecNorm`, `(inducedMatNorm l2VecNorm X)^2 = ∑ i, ‖X i‖^2`. -/
theorem inducedMatNorm_l2_sq {ι : Type*} [Fintype ι] {p : ℕ}
    (X : ι → EuclideanSpace ℝ (Fin p)) :
    (inducedMatNorm l2VecNorm X) ^ 2 = ∑ i : ι, ‖X i‖ ^ 2 := by
  rw [inducedMatNorm_sq]
  simp only [l2VecNorm_sq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_comm

/-- State-decomposition column-stochastic block matrix
`C = [[C̃, I_n - Λ_β], [Λ_α, Λ_β]]` on `Fin n ⊕ Fin n`. -/
def stateDecompMatrix {n : ℕ} (Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks Ctilde (Matrix.diagonal fun i ↦ 1 - β i)
    (Matrix.diagonal α) (Matrix.diagonal β)

theorem stateDecompMatrix_def {n : ℕ} (Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) :
    stateDecompMatrix Ctilde α β =
      Matrix.fromBlocks Ctilde (Matrix.diagonal fun i ↦ 1 - β i)
        (Matrix.diagonal α) (Matrix.diagonal β) := rfl

@[simp]
theorem stateDecompMatrix_inl_inl {n : ℕ} (Ctilde : Matrix (Fin n) (Fin n) ℝ)
    (α β : Fin n → ℝ) (i j : Fin n) :
    stateDecompMatrix Ctilde α β (Sum.inl i) (Sum.inl j) = Ctilde i j := rfl

@[simp]
theorem stateDecompMatrix_inl_inr {n : ℕ} (Ctilde : Matrix (Fin n) (Fin n) ℝ)
    (α β : Fin n → ℝ) (i j : Fin n) :
    stateDecompMatrix Ctilde α β (Sum.inl i) (Sum.inr j) =
      Matrix.diagonal (fun k ↦ 1 - β k) i j := rfl

@[simp]
theorem stateDecompMatrix_inr_inl {n : ℕ} (Ctilde : Matrix (Fin n) (Fin n) ℝ)
    (α β : Fin n → ℝ) (i j : Fin n) :
    stateDecompMatrix Ctilde α β (Sum.inr i) (Sum.inl j) = Matrix.diagonal α i j := rfl

@[simp]
theorem stateDecompMatrix_inr_inr {n : ℕ} (Ctilde : Matrix (Fin n) (Fin n) ℝ)
    (α β : Fin n → ℝ) (i j : Fin n) :
    stateDecompMatrix Ctilde α β (Sum.inr i) (Sum.inr j) = Matrix.diagonal β i j := rfl

/-- Projection matrix `T = [I_n  0_n] : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ`. -/
def stateProjMatrix (n : ℕ) : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun i b ↦ match b with
    | Sum.inl j => (1 : Matrix (Fin n) (Fin n) ℝ) i j
    | Sum.inr _ => 0

theorem stateProjMatrix_def (n : ℕ) :
    stateProjMatrix n = Matrix.of fun i b ↦ match b with
      | Sum.inl j => (1 : Matrix (Fin n) (Fin n) ℝ) i j
      | Sum.inr _ => 0 := rfl

@[simp]
theorem stateProjMatrix_inl {n : ℕ} (i j : Fin n) :
    stateProjMatrix n i (Sum.inl j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := rfl

@[simp]
theorem stateProjMatrix_inr {n : ℕ} (i j : Fin n) :
    stateProjMatrix n i (Sum.inr j) = 0 := rfl

theorem matAct_stateProjMatrix {n p : ℕ}
    (Y : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    matAct (stateProjMatrix n) Y i = Y (Sum.inl i) := by
  ext r
  simp [matAct_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Assumption 2: `R` is nonnegative row-stochastic with positive diagonal, `C̃ ≥ 0` has
positive diagonal, `α_i, β_i ∈ (0, 1)`, and `C` is nonnegative column-stochastic. -/
def IsValidWeightMatrices {n : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ)
    (α β : Fin n → ℝ) : Prop :=
  R ∈ Matrix.rowStochastic ℝ (Fin n) ∧
  (∀ i : Fin n, 0 < R i i) ∧
  (∀ i j : Fin n, 0 ≤ Ctilde i j) ∧
  (∀ i : Fin n, 0 < Ctilde i i) ∧
  (∀ i : Fin n, 0 < α i ∧ α i < 1) ∧
  (∀ i : Fin n, 0 < β i ∧ β i < 1) ∧
  (∀ i : Fin n, (∑ l : Fin n, Ctilde l i) + α i = 1)

theorem isValidWeightMatrices_def {n : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ)
    (α β : Fin n → ℝ) :
    IsValidWeightMatrices R Ctilde α β =
      (R ∈ Matrix.rowStochastic ℝ (Fin n) ∧
      (∀ i : Fin n, 0 < R i i) ∧
      (∀ i j : Fin n, 0 ≤ Ctilde i j) ∧
      (∀ i : Fin n, 0 < Ctilde i i) ∧
      (∀ i : Fin n, 0 < α i ∧ α i < 1) ∧
      (∀ i : Fin n, 0 < β i ∧ β i < 1) ∧
      (∀ i : Fin n, (∑ l : Fin n, Ctilde l i) + α i = 1)) := rfl

/-- Under `IsValidWeightMatrices`, `stateDecompMatrix Ctilde α β` is column-stochastic with
strictly positive diagonal entries. -/
theorem IsValidWeightMatrices.stateDecompMatrix_mem_colStochastic {n : ℕ}
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (h : IsValidWeightMatrices R Ctilde α β) :
    stateDecompMatrix Ctilde α β ∈ Matrix.colStochastic ℝ (Fin n ⊕ Fin n) := by
  obtain ⟨_, _, hC_nn, _, hα, hβ, hcol⟩ := h
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun a b ↦ ?_, fun b ↦ ?_⟩
  · cases a with
    | inl i =>
      cases b with
      | inl j => exact hC_nn i j
      | inr j =>
        simp only [stateDecompMatrix_inl_inr, Matrix.diagonal_apply]
        split_ifs
        · linarith [(hβ i).2]
        · exact le_rfl
    | inr i =>
      cases b with
      | inl j =>
        simp only [stateDecompMatrix_inr_inl, Matrix.diagonal_apply]
        split_ifs
        · exact (hα i).1.le
        · exact le_rfl
      | inr j =>
        simp only [stateDecompMatrix_inr_inr, Matrix.diagonal_apply]
        split_ifs
        · exact (hβ i).1.le
        · exact le_rfl
  · cases b with
    | inl j =>
      simp only [Fintype.sum_sum_type, stateDecompMatrix_inl_inl, stateDecompMatrix_inr_inl,
        Matrix.diagonal_apply]
      rw [Finset.sum_ite_eq' Finset.univ j (fun k ↦ α k)]
      simp [hcol j]
    | inr j =>
      simp only [Fintype.sum_sum_type, stateDecompMatrix_inl_inr, stateDecompMatrix_inr_inr,
        Matrix.diagonal_apply]
      rw [Finset.sum_ite_eq' Finset.univ j (fun k ↦ 1 - β k),
        Finset.sum_ite_eq' Finset.univ j (fun k ↦ β k)]
      simp

theorem IsValidWeightMatrices.stateDecompMatrix_diag_pos {n : ℕ}
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (h : IsValidWeightMatrices R Ctilde α β) (a : Fin n ⊕ Fin n) :
    0 < stateDecompMatrix Ctilde α β a a := by
  obtain ⟨_, _, _, hC_diag, _, hβ, _⟩ := h
  cases a with
  | inl i => exact hC_diag i
  | inr i => simpa [stateDecompMatrix_inr_inr] using (hβ i).1

/-- One step of Algorithm 1 (`SD-Push-Pull`, `(3a)`–`(4)`) on `(x, y^α, y^β)`. -/
def sdPushPullStep {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin p))
    (s : (Fin n → EuclideanSpace ℝ (Fin p)) ×
         (Fin n → EuclideanSpace ℝ (Fin p)) ×
         (Fin n → EuclideanSpace ℝ (Fin p))) :
    (Fin n → EuclideanSpace ℝ (Fin p)) ×
    (Fin n → EuclideanSpace ℝ (Fin p)) ×
    (Fin n → EuclideanSpace ℝ (Fin p)) :=
  let yαNext : Fin n → EuclideanSpace ℝ (Fin p) :=
    fun i ↦ (∑ j : Fin n, Ctilde i j • s.2.1 j) + (1 - β i) • s.2.2 i + ξ i
  let yβNext : Fin n → EuclideanSpace ℝ (Fin p) :=
    fun i ↦ α i • s.2.1 i + β i • s.2.2 i + g i (s.1 i)
  let xNext : Fin n → EuclideanSpace ℝ (Fin p) :=
    fun i ↦ ∑ j : Fin n, R i j • (s.1 j - η • (yαNext j - s.2.1 j))
  (xNext, yαNext, yβNext)

theorem sdPushPullStep_def {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin p))
    (s : (Fin n → EuclideanSpace ℝ (Fin p)) ×
         (Fin n → EuclideanSpace ℝ (Fin p)) ×
         (Fin n → EuclideanSpace ℝ (Fin p))) :
    sdPushPullStep R Ctilde α β g η ξ s =
      (fun i ↦ ∑ j : Fin n, R i j • (s.1 j - η •
          (((∑ l : Fin n, Ctilde j l • s.2.1 l) + (1 - β j) • s.2.2 j + ξ j) - s.2.1 j)),
       fun i ↦ (∑ j : Fin n, Ctilde i j • s.2.1 j) + (1 - β i) • s.2.2 i + ξ i,
       fun i ↦ α i • s.2.1 i + β i • s.2.2 i + g i (s.1 i)) := rfl

/-- Full trajectory `k ↦ (x_k, y_k^α, y_k^β)` generated by Algorithm 1 from `(x₀, y₀^α, y₀^β)`
and noise sequence `ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)`. -/
def sdPushPullTraj {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) :
    ℕ → (Fin n → EuclideanSpace ℝ (Fin p)) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) ×
        (Fin n → EuclideanSpace ℝ (Fin p))
  | 0 => (x₀, y₀α, y₀β)
  | k + 1 => sdPushPullStep R Ctilde α β g η (ξ k)
      (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k)

theorem sdPushPullTraj_def {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) :
    sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ = fun
      | 0 => (x₀, y₀α, y₀β)
      | k + 1 => sdPushPullStep R Ctilde α β g η (ξ k)
          (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k) := by
  funext k; cases k <;> rfl

@[simp]
theorem sdPushPullTraj_zero {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) :
    sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ 0 = (x₀, y₀α, y₀β) := rfl

@[simp]
theorem sdPushPullTraj_succ {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1) =
      sdPushPullStep R Ctilde α β g η (ξ k)
        (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k) := rfl

/-- Stacked direction vector `y_k = [y_k^α; y_k^β] : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin p)`. -/
def stackedY {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin p) :=
  let s := sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k
  Sum.elim s.2.1 s.2.2

theorem stackedY_def {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    stackedY R Ctilde α β g η x₀ y₀α y₀β ξ k =
      Sum.elim (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).2.1
        (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).2.2 := rfl

/-- Stacked perturbed gradient `∇F̃(x_k) = [ξ_k; ∇F(x_k)]`. -/
def stackedPerturbedGrad {n p : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x ξ : Fin n → EuclideanSpace ℝ (Fin p)) :
    Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin p) :=
  Sum.elim ξ (fun i ↦ g i (x i))

theorem stackedPerturbedGrad_def {n p : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x ξ : Fin n → EuclideanSpace ℝ (Fin p)) :
    stackedPerturbedGrad g x ξ = Sum.elim ξ (fun i ↦ g i (x i)) := rfl

/-- Matrix form `(5a)` (`\label{eqalg1}`) of Algorithm 1: `y_{k+1} = C y_k + ∇F̃(x_k)`. -/
theorem stackedY_succ {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    stackedY R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1) =
      matAct (stateDecompMatrix Ctilde α β) (stackedY R Ctilde α β g η x₀ y₀α y₀β ξ k) +
        stackedPerturbedGrad g (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1 (ξ k) := by
  ext a r
  cases a with
  | inl i =>
    simp [stackedY, stackedPerturbedGrad, sdPushPullStep, matAct_apply, Fintype.sum_sum_type,
      Matrix.diagonal_apply, add_assoc]
  | inr i =>
    simp [stackedY, stackedPerturbedGrad, sdPushPullStep, matAct_apply, Fintype.sum_sum_type,
      Matrix.diagonal_apply, add_assoc]

/-- Matrix form `(5b)` (`\label{eqalg1}`) of Algorithm 1:
`x_{k+1} = R (x_k - η T (y_{k+1} - y_k))`. -/
theorem trajX_succ {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1)).1 =
      matAct R ((sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1 -
        η • matAct (stateProjMatrix n)
          (stackedY R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1) -
           stackedY R Ctilde α β g η x₀ y₀α y₀β ξ k)) := by
  ext i r
  simp [stackedY, sdPushPullStep, matAct_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Gradient-tracking difference variable `ỹ_k := y_{k+1} - y_k`. -/
def gradDiffTraj {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin p) :=
  stackedY R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1) -
    stackedY R Ctilde α β g η x₀ y₀α y₀β ξ k

theorem gradDiffTraj_def {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k =
      stackedY R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1) -
        stackedY R Ctilde α β g η x₀ y₀α y₀β ξ k := rfl

/-- Difference system `(6a)` (`\label{xstate}`): `x_{k+1} = R (x_k - η T ỹ_k)`. -/
theorem trajX_succ_gradDiff {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1)).1 =
      matAct R ((sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1 -
        η • matAct (stateProjMatrix n) (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k)) :=
  trajX_succ R Ctilde α β g η x₀ y₀α y₀β ξ k

/-- Difference system `(6b)` (`\label{eqalg}`): `ỹ_{k+1} = C ỹ_k + ∇F̃(x_{k+1}) - ∇F̃(x_k)`. -/
theorem gradDiffTraj_succ {n p : ℕ} (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1) =
      matAct (stateDecompMatrix Ctilde α β) (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k) +
        (stackedPerturbedGrad g
            (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1)).1 (ξ (k + 1)) -
         stackedPerturbedGrad g
            (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1 (ξ k)) := by
  simp only [gradDiffTraj, stackedY_succ, matAct_sub]
  abel

/-- Gradient-tracking conservation `(7)` (`\label{sumy}`):
`(1/n) 1_{2n}ᵀ ỹ_k = (1/n) ∑ i, ∇f_i(x_{i,k}) + (1/n) ∑ i, ξ_{i,k}`. -/
theorem avgGradTrack_eq {n p : ℕ} {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hC : stateDecompMatrix Ctilde α β ∈ Matrix.colStochastic ℝ (Fin n ⊕ Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    (1 / (n : ℝ)) • (∑ a : Fin n ⊕ Fin n, gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k a) =
      (1 / (n : ℝ)) •
        (∑ i : Fin n, g i ((sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1 i)) +
      (1 / (n : ℝ)) • (∑ i : Fin n, ξ k i) := by
  have hsum : ∀ (Z : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin p)),
      (∑ a : Fin n ⊕ Fin n, matAct (stateDecompMatrix Ctilde α β) Z a) =
        ∑ b : Fin n ⊕ Fin n, Z b := by
    intro Z
    ext r
    simp only [WithLp.ofLp_sum, Fintype.sum_apply, matAct_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, (Matrix.mem_colStochastic_iff_sum.mp hC).2 b, one_mul]
  have hraw : ∀ m : ℕ,
      (∑ a : Fin n ⊕ Fin n, gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ m a) =
        (∑ i : Fin n, g i ((sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).1 i)) +
        (∑ i : Fin n, ξ m i) := by
    intro m
    induction m with
    | zero =>
      simp only [gradDiffTraj, stackedY_succ, Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, hsum, add_sub_cancel_left, stackedPerturbedGrad,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      exact add_comm _ _
    | succ m ih =>
      rw [gradDiffTraj_succ]
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        hsum, ih, stackedPerturbedGrad, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      abel
  rw [hraw k, smul_add]

/-- Weighted state average `x̄_k = (1/n) ∑ i, u_i x_{i,k}`. -/
noncomputable def weightedAvgX {n p : ℕ} (u : Fin n → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (1 / (n : ℝ)) • ∑ i : Fin n, u i • X i

theorem weightedAvgX_def {n p : ℕ} (u : Fin n → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    weightedAvgX u X = (1 / (n : ℝ)) • ∑ i : Fin n, u i • X i := rfl

/-- Average gradient tracker `ȳ_k = (1/n) ∑ a, ỹ_{k,a}`. -/
noncomputable def avgGradTrack {n p : ℕ} (Y : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (1 / (n : ℝ)) • ∑ a : Fin n ⊕ Fin n, Y a

theorem avgGradTrack_def {n p : ℕ} (Y : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin p)) :
    avgGradTrack Y = (1 / (n : ℝ)) • ∑ a : Fin n ⊕ Fin n, Y a := rfl

/-- Effective step size `η' = (η / n) uᵀ T v`. -/
noncomputable def effStepSize {n : ℕ} (η : ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  (η / (n : ℝ)) * (∑ i : Fin n, u i * v (Sum.inl i))

theorem effStepSize_def {n : ℕ} (η : ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    effStepSize η u v = (η / (n : ℝ)) * (∑ i : Fin n, u i * v (Sum.inl i)) := rfl

/-- Exact decomposition `(9)` (`\label{m1}`) of `x̄_{k+1}` when `uᵀ R = uᵀ` and `C` is
column-stochastic. -/
theorem weightedAvgX_step_decomp {n p : ℕ} [NeZero n]
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hC : stateDecompMatrix Ctilde α β ∈ Matrix.colStochastic ℝ (Fin n ⊕ Fin n))
    {u : Fin n → ℝ} (huR : ∀ j : Fin n, ∑ i : Fin n, u i * R i j = u j)
    (v : Fin n ⊕ Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1
    let xk1 := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1)).1
    let ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k
    let xbar := weightedAvgX u xk
    let xbar1 := weightedAvgX u xk1
    let ybar := avgGradTrack ytk
    let gk := (1 / (n : ℝ)) • ∑ i : Fin n, g i xbar
    let hk := (1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i)
    let η' := effStepSize η u v
    xbar1 = xbar - η' • gk - η' • (hk - gk) -
      (η / (n : ℝ)) • ∑ i : Fin n, u i • (ytk (Sum.inl i) - v (Sum.inl i) • ybar) -
      (η' / (n : ℝ)) • ∑ i : Fin n, ξ k i := by
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have huR_act : ∀ Z : Fin n → EuclideanSpace ℝ (Fin p),
      (∑ i : Fin n, u i • matAct R Z i) = ∑ j : Fin n, u j • Z j := by
    intro Z
    ext r
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Fintype.sum_apply, Pi.smul_apply, matAct_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      ∑ i : Fin n, u i * (R i j * Z j r) = (∑ i : Fin n, u i * R i j) * Z j r := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = u j * Z j r := by rw [huR j]
  have hp1 : weightedAvgX u (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1)).1 =
      weightedAvgX u (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1 -
        (η / (n : ℝ)) • ∑ i : Fin n,
          u i • gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k (Sum.inl i) := by
    rw [trajX_succ_gradDiff, matAct_sub, matAct_smul, weightedAvgX, weightedAvgX]
    ext r
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_sub, Fintype.sum_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin p) ↦ (1 / (n : ℝ)) * v r)
        (huR_act (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1)
      simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, Fintype.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum] using h1
    · have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin p) ↦ ((1 / (n : ℝ)) * η) * v r)
        (huR_act (matAct (stateProjMatrix n) (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k)))
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Fintype.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, matAct_stateProjMatrix] at h2
      simp only [mul_left_comm (u _), ← mul_assoc] at *
      rw [h2]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hybar : avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k) =
      (1 / (n : ℝ)) • ∑ i : Fin n, g i ((sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1 i) +
      (1 / (n : ℝ)) • ∑ i : Fin n, ξ k i :=
    avgGradTrack_eq hC g η x₀ y₀α y₀β ξ k
  rw [hp1, hybar]
  set xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1
  set ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k
  ext r
  simp only [effStepSize, weightedAvgX, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_sub,
    WithLp.ofLp_add, Fintype.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    smul_eq_mul]
  set Gsum := ∑ j : Fin n, g j (xk j) r
  set Xsum := ∑ j : Fin n, ξ k j r
  have hsplit : (∑ i : Fin n, u i * ytk (Sum.inl i) r) =
      (∑ i : Fin n, u i * (ytk (Sum.inl i) r -
        v (Sum.inl i) * ((1 / (n : ℝ)) * Gsum + (1 / (n : ℝ)) * Xsum))) +
      (∑ i : Fin n, u i * v (Sum.inl i)) * ((1 / (n : ℝ)) * Gsum + (1 / (n : ℝ)) * Xsum) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  field_simp
  simp only [Finset.sum_mul, Finset.mul_sum, mul_sub, add_mul, mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact consensus error recurrence `(10)` (`\label{m2}`):
`x_{k+1} - 1_n x̄_{k+1} = (R - 1_n uᵀ / n)(x_k - 1_n x̄_k) - (R - 1_n uᵀ / n) η T ỹ_k`. -/
theorem consensusErrorX_step_eq {n p : ℕ} [NeZero n]
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hR : R ∈ Matrix.rowStochastic ℝ (Fin n))
    {u : Fin n → ℝ} (huR : ∀ j : Fin n, ∑ i : Fin n, u i * R i j = u j)
    (huSum : ∑ i : Fin n, u i = n)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1
    let xk1 := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1)).1
    let ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k
    let P_R := R - (1 / (n : ℝ)) • Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℝ)) u
    (fun i ↦ xk1 i - weightedAvgX u xk1) =
      matAct P_R (fun i ↦ xk i - weightedAvgX u xk) -
        matAct P_R (η • matAct (stateProjMatrix n) ytk) := by
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [trajX_succ_gradDiff]
  set xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1
  set Ty := matAct (stateProjMatrix n) (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k)
  ext i r
  simp only [weightedAvgX, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_sub,
    Fintype.sum_apply, Pi.sub_apply, Pi.smul_apply, matAct_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, sub_mul, mul_sub,
    Finset.sum_sub_distrib]
  have hRowSum : ∑ j : Fin n, R i j = 1 := Matrix.sum_row_of_mem_rowStochastic hR i
  have h1 : ∑ j : Fin n, R i j * ((1 / (n : ℝ)) * ∑ m : Fin n, u m * xk m r) =
      (1 / (n : ℝ)) * ∑ m : Fin n, u m * xk m r := by
    rw [← Finset.sum_mul, hRowSum, one_mul]
  have h2 : ∑ j : Fin n, (1 / (n : ℝ)) * (1 * u j) *
      ((1 / (n : ℝ)) * ∑ m : Fin n, u m * xk m r) =
      (1 / (n : ℝ)) * ∑ m : Fin n, u m * xk m r := by
    rw [← Finset.sum_mul]
    have hu1 : (∑ j : Fin n, (1 / (n : ℝ)) * (1 * u j)) = 1 := by
      rw [← Finset.mul_sum]
      simp [huSum, hn0]
    rw [hu1, one_mul]
  have h3 : (1 / (n : ℝ)) * ∑ m : Fin n, u m *
      ((∑ j : Fin n, R m j * xk j r) - ∑ j : Fin n, R m j * (η * Ty j r)) =
      (1 / (n : ℝ)) * ∑ j : Fin n, u j * (xk j r - η * Ty j r) := by
    congr 1
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      ∑ m : Fin n, u m * (R m j * xk j r - R m j * (η * Ty j r)) =
          (∑ m : Fin n, u m * R m j) * (xk j r - η * Ty j r) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = u j * (xk j r - η * Ty j r) := by rw [huR j]
  simp only [mul_sub, Finset.sum_sub_distrib] at h3
  rw [h1, h2, h3]
  simp only [one_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact gradient-tracking error recurrence `(11)` (`\label{m3}`):
`ỹ_{k+1} - v ȳ_{k+1} = (C - v 1_{2n}ᵀ / n)(ỹ_k - v ȳ_k) +
(I_{2n} - v 1_{2n}ᵀ / n)(∇F̃(x_{k+1}) - ∇F̃(x_k))`. -/
theorem gradTrackErrorY_step_eq {n p : ℕ} [NeZero n]
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hC : stateDecompMatrix Ctilde α β ∈ Matrix.colStochastic ℝ (Fin n ⊕ Fin n))
    {v : Fin n ⊕ Fin n → ℝ}
    (hvC : ∀ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n, stateDecompMatrix Ctilde α β a b * v b = v a)
    (hvSum : ∑ a : Fin n ⊕ Fin n, v a = n)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k
    let ytk1 := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1)
    let P_C := stateDecompMatrix Ctilde α β -
      (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ : Fin n ⊕ Fin n ↦ (1 : ℝ))
    let Q_C := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
      (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ : Fin n ⊕ Fin n ↦ (1 : ℝ))
    let ΔF :=
      stackedPerturbedGrad g
        (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1)).1 (ξ (k + 1)) -
      stackedPerturbedGrad g
        (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1 (ξ k)
    (fun a ↦ ytk1 a - v a • avgGradTrack ytk1) =
      matAct P_C (fun a ↦ ytk a - v a • avgGradTrack ytk) + matAct Q_C ΔF := by
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hColSum : ∀ b : Fin n ⊕ Fin n, ∑ a : Fin n ⊕ Fin n, stateDecompMatrix Ctilde α β a b = 1 :=
    (Matrix.mem_colStochastic_iff_sum.mp hC).2
  rw [gradDiffTraj_succ]
  set ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k
  set Fk := stackedPerturbedGrad g (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1 (ξ k)
  set Fk1 := stackedPerturbedGrad g
    (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (k + 1)).1 (ξ (k + 1))
  ext a r
  simp only [avgGradTrack, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_add,
    WithLp.ofLp_sub, Fintype.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, matAct_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hCv : ∑ b : Fin n ⊕ Fin n, stateDecompMatrix Ctilde α β a b *
      (v b * ((1 / (n : ℝ)) * ∑ c : Fin n ⊕ Fin n, ytk c r)) =
      v a * ((1 / (n : ℝ)) * ∑ c : Fin n ⊕ Fin n, ytk c r) := by
    calc
      ∑ b : Fin n ⊕ Fin n, stateDecompMatrix Ctilde α β a b *
          (v b * ((1 / (n : ℝ)) * ∑ c : Fin n ⊕ Fin n, ytk c r)) =
        (∑ b : Fin n ⊕ Fin n, stateDecompMatrix Ctilde α β a b * v b) *
          ((1 / (n : ℝ)) * ∑ c : Fin n ⊕ Fin n, ytk c r) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = v a * ((1 / (n : ℝ)) * ∑ c : Fin n ⊕ Fin n, ytk c r) := by rw [hvC a]
  have hv1 : ∑ b : Fin n ⊕ Fin n, (1 / (n : ℝ)) * (v a * 1) *
      (v b * ((1 / (n : ℝ)) * ∑ c : Fin n ⊕ Fin n, ytk c r)) =
      v a * ((1 / (n : ℝ)) * ∑ c : Fin n ⊕ Fin n, ytk c r) := by
    calc
      ∑ b : Fin n ⊕ Fin n, (1 / (n : ℝ)) * (v a * 1) *
          (v b * ((1 / (n : ℝ)) * ∑ c : Fin n ⊕ Fin n, ytk c r)) =
        ((1 / (n : ℝ)) * (v a * ((1 / (n : ℝ)) * ∑ c : Fin n ⊕ Fin n, ytk c r))) *
          ∑ b : Fin n ⊕ Fin n, v b := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      _ = v a * ((1 / (n : ℝ)) * ∑ c : Fin n ⊕ Fin n, ytk c r) := by
        rw [hvSum]; field_simp
  have hCY : ∑ c : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
      stateDecompMatrix Ctilde α β c b * ytk b r = ∑ b : Fin n ⊕ Fin n, ytk b r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, hColSum b, one_mul]
  rw [hCv, hv1, hCY]
  simp only [ite_mul, one_mul, zero_mul]
  have hFk1 : (∑ x : Fin n ⊕ Fin n, if a = x then (Fk1 x).ofLp r else 0) = (Fk1 a).ofLp r := by
    simp
  have hFk : (∑ x : Fin n ⊕ Fin n, if a = x then (Fk x).ofLp r else 0) = (Fk a).ofLp r := by
    simp
  rw [hFk1, hFk]
  simp only [one_div, ← Finset.mul_sum]
  ring

end Dynamics

end Papers.arxiv_2107_04370
