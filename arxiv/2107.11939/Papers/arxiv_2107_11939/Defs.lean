module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Relaxed Indexability and Index
   Policy for Partially Observable Restless Bandits", arXiv:2107.11939 (v4),
   https://arxiv.org/abs/2107.11939, DOI: https://doi.org/10.1287/mnsc.2022.02831. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.ENat.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Single-Armed Partially Observable Restless Bandit: Core Definitions

Core definitions for the partially observable restless multi-armed bandit (RMAB) belief-state
Markov decision process: belief-state transitions on `Convexity.StdSimplex ℝ (Fin K)`,
single-arm policies and their expected total discounted reward and passive time, the discounted
Bellman operator and its unique bounded continuous fixed point $V_{\beta, m}$, active/passive
and decision-boundary sets, classical indexability and Whittle index, and the linearized
first-crossing time $L(\omega_1, \omega)$.

## Main declarations
- `mkBelief`, `rowBelief`, `beliefUpdate`, `beliefUpdatePow`: belief-state constructors,
  post-observation reset beliefs $p_i$, and passive belief updates $\mathcal{T}^k(\omega)$.
- `immediateReward`: expected immediate active reward $r(\omega) = \omega B'$.
- `Policy`, `stepPassiveProb`, `stepActiveReward`, `policyPassiveTime`, `policyActiveReward`,
  `policyReward`: non-stationary single-arm belief policies and their exact expected discounted
  passive time and total reward.
- `finiteHorizonValue`, `bellmanStep`, `bellmanOp`, `contractingWith_bellmanOp`, `valueFn`,
  `activeValue`, `passiveValue`: finite-horizon and infinite-horizon single-arm value functions.
- `passiveSet`, `activeSet`, `decisionBoundary`: $P(m)$, $A(m)$, and $C(m)$.
- `IsIndexable`, `IsMultiArmIndexable`, `whittleIndex`: Definition 1 (classical indexability
  and Whittle index).
- `firstCrossing`, `betaPow`: linearized first-crossing time
  $L(\omega_1, \omega) \in \mathbb{N}_\infty$.

## Source correspondence
- `Liu22ArXiv_v2.tex` (`arXiv:2107.11939v4`), Section 2.1–2.3
  (eqs. `eq: state dist update`–`def:WI`, Definition 1) and Section 3.1 (`def:firstCrossingT`).

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2107_11939

open Convexity
open scoped Matrix NNReal

section BeliefDynamics

variable {K : ℕ}

/-- Construct a belief vector in `Convexity.StdSimplex ℝ (Fin K)` from a nonnegative coordinate
vector summing to `1`. -/
noncomputable def mkBelief (v : Fin K → ℝ) (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1) :
    StdSimplex ℝ (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm v
  nonneg i := by simpa using hv0 i
  total := by simpa [Finsupp.sum_fintype] using hv1

@[simp]
lemma mkBelief_weights (v : Fin K → ℝ) (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1) (i : Fin K) :
    (mkBelief v hv0 hv1).weights i = v i := rfl

lemma mkBelief_weights_fun (v : Fin K → ℝ) (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1) :
    ((mkBelief v hv0 hv1).weights : Fin K → ℝ) = v := rfl

/-- The $i$-th row of a row-stochastic transition matrix `P` viewed as a belief vector
$p_i \in \mathrm{StdSimplex}\ \mathbb{R}\ (\mathrm{Fin}\ K)$. -/
noncomputable def rowBelief (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (i : Fin K) : StdSimplex ℝ (Fin K) :=
  mkBelief (P i) (fun _ ↦ Matrix.nonneg_of_mem_rowStochastic hP)
    (Matrix.sum_row_of_mem_rowStochastic hP i)

@[simp]
lemma rowBelief_weights (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (i j : Fin K) :
    (rowBelief P hP i).weights j = P i j := rfl

lemma rowBelief_weights_fun (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (i : Fin K) :
    ((rowBelief P hP i).weights : Fin K → ℝ) = P i := rfl

/-- One-step passive belief update $\mathcal{T}^1(\omega) = \omega \mathbf{P}$ on the belief
simplex `StdSimplex ℝ (Fin K)`. -/
noncomputable def beliefUpdate (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω : StdSimplex ℝ (Fin K)) :
    StdSimplex ℝ (Fin K) :=
  mkBelief ((ω.weights : Fin K → ℝ) ᵥ* P)
    (Matrix.nonneg_vecMul_of_mem_rowStochastic hP ω.weights_nonneg)
    (by
      have h1 : (ω.weights : Fin K → ℝ) ⬝ᵥ (1 : Fin K → ℝ) = 1 := by
        simp [dotProduct]
      simpa [dotProduct] using Matrix.vecMul_dotProduct_one_eq_one_rowStochastic hP h1)

@[simp]
lemma beliefUpdate_weights (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω : StdSimplex ℝ (Fin K)) (j : Fin K) :
    (beliefUpdate P hP ω).weights j = ∑ i : Fin K, ω.weights i * P i j := rfl

lemma beliefUpdate_weights_fun (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω : StdSimplex ℝ (Fin K)) :
    ((beliefUpdate P hP ω).weights : Fin K → ℝ) = (ω.weights : Fin K → ℝ) ᵥ* P := rfl

/-- Updating a vertex belief `StdSimplex.single i` yields the $i$-th row belief `rowBelief P hP i`.
-/
@[simp]
lemma beliefUpdate_single (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (i : Fin K) :
    beliefUpdate P hP (StdSimplex.single i) = rowBelief P hP i := by
  ext j
  simp [Finsupp.single_apply]

/-- Continuity of the one-step passive belief update $\mathcal{T}^1$ on the belief simplex. -/
lemma continuous_beliefUpdate (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) : Continuous (beliefUpdate P hP) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).continuous_iff]
  refine continuous_pi fun j ↦ ?_
  change Continuous fun ω : StdSimplex ℝ (Fin K) ↦ ∑ i : Fin K, ω.weights i * P i j
  fun_prop

/-- The $k$-step passive belief update $\mathcal{T}^k(\omega) = \omega \mathbf{P}^k$ on the belief
simplex `StdSimplex ℝ (Fin K)`. -/
noncomputable def beliefUpdatePow (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (k : ℕ) (ω : StdSimplex ℝ (Fin K)) :
    StdSimplex ℝ (Fin K) :=
  mkBelief ((ω.weights : Fin K → ℝ) ᵥ* P ^ k)
    (Matrix.nonneg_vecMul_of_mem_rowStochastic (Submonoid.pow_mem _ hP k) ω.weights_nonneg)
    (by
      have h1 : (ω.weights : Fin K → ℝ) ⬝ᵥ (1 : Fin K → ℝ) = 1 := by
        simp [dotProduct]
      simpa [dotProduct] using
        Matrix.vecMul_dotProduct_one_eq_one_rowStochastic (Submonoid.pow_mem _ hP k) h1)

lemma beliefUpdatePow_weights_fun (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (k : ℕ) (ω : StdSimplex ℝ (Fin K)) :
    ((beliefUpdatePow P hP k ω).weights : Fin K → ℝ) = (ω.weights : Fin K → ℝ) ᵥ* P ^ k := rfl

@[simp]
lemma beliefUpdatePow_zero (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω : StdSimplex ℝ (Fin K)) :
    beliefUpdatePow P hP 0 ω = ω := by
  ext j
  change (((ω.weights : Fin K → ℝ) ᵥ* (P ^ 0)) j) = ω.weights j
  simp

@[simp]
lemma beliefUpdatePow_one (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω : StdSimplex ℝ (Fin K)) :
    beliefUpdatePow P hP 1 ω = beliefUpdate P hP ω := by
  ext j
  change (((ω.weights : Fin K → ℝ) ᵥ* (P ^ 1)) j) = ((ω.weights : Fin K → ℝ) ᵥ* P) j
  simp

lemma beliefUpdatePow_succ (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (k : ℕ) (ω : StdSimplex ℝ (Fin K)) :
    beliefUpdatePow P hP (k + 1) ω = beliefUpdate P hP (beliefUpdatePow P hP k ω) := by
  ext j
  change (((ω.weights : Fin K → ℝ) ᵥ* (P ^ (k + 1))) j) =
    ((((ω.weights : Fin K → ℝ) ᵥ* (P ^ k)) ᵥ* P) j)
  rw [pow_succ, Matrix.vecMul_vecMul]

lemma beliefUpdatePow_succ' (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (k : ℕ) (ω : StdSimplex ℝ (Fin K)) :
    beliefUpdatePow P hP (k + 1) ω = beliefUpdatePow P hP k (beliefUpdate P hP ω) := by
  ext j
  change (((ω.weights : Fin K → ℝ) ᵥ* (P ^ (k + 1))) j) =
    ((((ω.weights : Fin K → ℝ) ᵥ* P) ᵥ* (P ^ k)) j)
  rw [pow_succ', Matrix.vecMul_vecMul]

/-- The $\ell^1$ contraction property of the one-step passive belief update:
$\|\mathcal{T}^1(\omega_1) - \mathcal{T}^1(\omega_2)\|_1 \le \|\omega_1 - \omega_2\|_1$. -/
lemma l1_dist_beliefUpdate_le (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω₁ ω₂ : StdSimplex ℝ (Fin K)) :
    ∑ j : Fin K, |(beliefUpdate P hP ω₁).weights j - (beliefUpdate P hP ω₂).weights j| ≤
      ∑ i : Fin K, |ω₁.weights i - ω₂.weights i| := by
  calc
    ∑ j : Fin K, |(beliefUpdate P hP ω₁).weights j - (beliefUpdate P hP ω₂).weights j|
      = ∑ j : Fin K, |∑ i : Fin K, (ω₁.weights i - ω₂.weights i) * P i j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [beliefUpdate_weights, ← Finset.sum_sub_distrib, sub_mul]
    _ ≤ ∑ j : Fin K, ∑ i : Fin K, |(ω₁.weights i - ω₂.weights i) * P i j| :=
          Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin K, ∑ j : Fin K, |ω₁.weights i - ω₂.weights i| * P i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)]
    _ = ∑ i : Fin K, |ω₁.weights i - ω₂.weights i| * ∑ j : Fin K, P i j := by
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ i : Fin K, |ω₁.weights i - ω₂.weights i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.sum_row_of_mem_rowStochastic hP i, mul_one]

/-- Expected immediate reward $r(\omega) = \omega B'$ obtained by activating the arm at belief
state $\omega$. -/
noncomputable def immediateReward (B : Fin K → ℝ) (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  dotProduct (ω.weights : Fin K → ℝ) B

lemma immediateReward_def (B : Fin K → ℝ) (ω : StdSimplex ℝ (Fin K)) :
    immediateReward B ω = ∑ i : Fin K, ω.weights i * B i := rfl

@[simp]
lemma immediateReward_single (B : Fin K → ℝ) (i : Fin K) :
    immediateReward B (StdSimplex.single i) = B i := by
  simp [immediateReward_def, Finsupp.single_apply]

lemma abs_immediateReward_le (B : Fin K → ℝ) (ω : StdSimplex ℝ (Fin K)) :
    |immediateReward B ω| ≤ ‖B‖ := by
  calc
    |immediateReward B ω| = |∑ i : Fin K, ω.weights i * B i| := rfl
    _ ≤ ∑ i : Fin K, |ω.weights i * B i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin K, ω.weights i * ‖B‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (ω.weights_nonneg i)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm B i) (ω.weights_nonneg i)
    _ = ‖B‖ := by rw [← Finset.sum_mul, ω.total_of_fintype, one_mul]

lemma continuous_immediateReward (B : Fin K → ℝ) : Continuous (immediateReward B) := by
  change Continuous fun ω : StdSimplex ℝ (Fin K) ↦ ∑ i : Fin K, ω.weights i * B i
  fun_prop

end BeliefDynamics

section BellmanAndValue

variable {K : ℕ}

/-- The $n$-step finite-horizon value function $V_{\beta, m}^{(n)}(\omega)$ obtained by applying
$n$ iterations of the single-arm Bellman operator starting from $0$. -/
noncomputable def finiteHorizonValue (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β m : ℝ) :
    ℕ → StdSimplex ℝ (Fin K) → ℝ
  | 0, _ => 0
  | n + 1, ω =>
      max (immediateReward B ω + β * ∑ i : Fin K, ω.weights i * finiteHorizonValue P hP B β m n
            (rowBelief P hP i))
        (m + β * finiteHorizonValue P hP B β m n (beliefUpdate P hP ω))

@[simp]
lemma finiteHorizonValue_zero (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β m : ℝ)
    (ω : StdSimplex ℝ (Fin K)) : finiteHorizonValue P hP B β m 0 ω = 0 := rfl

lemma finiteHorizonValue_succ (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β m : ℝ)
    (n : ℕ) (ω : StdSimplex ℝ (Fin K)) :
    finiteHorizonValue P hP B β m (n + 1) ω =
      max (immediateReward B ω + β * ∑ i : Fin K, ω.weights i * finiteHorizonValue P hP B β m n
            (rowBelief P hP i))
        (m + β * finiteHorizonValue P hP B β m n (beliefUpdate P hP ω)) := rfl

/-- Raw single-arm Bellman operator on functions `StdSimplex ℝ (Fin K) → ℝ`. -/
noncomputable def bellmanStep (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β m : ℝ)
    (V : StdSimplex ℝ (Fin K) → ℝ) (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  max (immediateReward B ω + β * ∑ i : Fin K, ω.weights i * V (rowBelief P hP i))
    (m + β * V (beliefUpdate P hP ω))

lemma bellmanStep_def (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
    (B : Fin K → ℝ) (β m : ℝ) (V : StdSimplex ℝ (Fin K) → ℝ) (ω : StdSimplex ℝ (Fin K)) :
    bellmanStep P hP B β m V ω =
      max (immediateReward B ω + β * ∑ i : Fin K, ω.weights i * V (rowBelief P hP i))
        (m + β * V (beliefUpdate P hP ω)) := rfl

lemma bellmanStep_continuous (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β m : ℝ)
    {V : StdSimplex ℝ (Fin K) → ℝ} (hV : Continuous V) :
    Continuous (bellmanStep P hP B β m V) := by
  have h1 : Continuous fun ω : StdSimplex ℝ (Fin K) ↦
      immediateReward B ω + β * ∑ i : Fin K, ω.weights i * V (rowBelief P hP i) := by
    have hrew := continuous_immediateReward B
    fun_prop
  have h0 : Continuous fun ω : StdSimplex ℝ (Fin K) ↦ m + β * V (beliefUpdate P hP ω) :=
    continuous_const.add (continuous_const.mul (hV.comp (continuous_beliefUpdate P hP)))
  exact h1.max h0

/-- The single-arm Bellman operator acting on bounded continuous functions
`StdSimplex ℝ (Fin K) →ᵇ ℝ`. -/
noncomputable def bellmanOp (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β m : ℝ)
    (V : BoundedContinuousFunction (StdSimplex ℝ (Fin K)) ℝ) :
    BoundedContinuousFunction (StdSimplex ℝ (Fin K)) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨bellmanStep P hP B β m V, bellmanStep_continuous P hP B β m V.continuous⟩

@[simp]
lemma bellmanOp_apply (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
    (B : Fin K → ℝ) (β m : ℝ) (V : BoundedContinuousFunction (StdSimplex ℝ (Fin K)) ℝ)
    (ω : StdSimplex ℝ (Fin K)) :
    bellmanOp P hP B β m V ω =
      max (immediateReward B ω + β * ∑ i : Fin K, ω.weights i * V (rowBelief P hP i))
        (m + β * V (beliefUpdate P hP ω)) := rfl

lemma abs_max_sub_max_le (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_le]
  have h1 := le_max_left |a₁ - a₂| |b₁ - b₂|
  have h2 := le_max_right |a₁ - a₂| |b₁ - b₂|
  have ha := abs_le.mp (le_refl |a₁ - a₂|)
  have hb := abs_le.mp (le_refl |b₁ - b₂|)
  constructor
  · have : max a₂ b₂ ≤ max a₁ b₁ + max |a₁ - a₂| |b₁ - b₂| :=
      max_le (by linarith [le_max_left a₁ b₁]) (by linarith [le_max_right a₁ b₁])
    linarith
  · have : max a₁ b₁ ≤ max a₂ b₂ + max |a₁ - a₂| |b₁ - b₂| :=
      max_le (by linarith [le_max_left a₂ b₂]) (by linarith [le_max_right a₂ b₂])
    linarith

lemma bellmanStep_dist_le (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
    (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (m : ℝ)
    {V W : StdSimplex ℝ (Fin K) → ℝ} {C : ℝ} (hVW : ∀ ω, |V ω - W ω| ≤ C)
    (ω : StdSimplex ℝ (Fin K)) :
    |bellmanStep P hP B β m V ω - bellmanStep P hP B β m W ω| ≤ β * C := by
  refine le_trans (abs_max_sub_max_le _ _ _ _) (max_le ?_ ?_)
  · have hsum : |∑ i : Fin K, ω.weights i * (V (rowBelief P hP i) - W (rowBelief P hP i))| ≤ C := by
      calc
        |∑ i : Fin K, ω.weights i * (V (rowBelief P hP i) - W (rowBelief P hP i))|
          ≤ ∑ i : Fin K, |ω.weights i * (V (rowBelief P hP i) - W (rowBelief P hP i))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin K, ω.weights i * C := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (ω.weights_nonneg i)]
              exact mul_le_mul_of_nonneg_left (hVW _) (ω.weights_nonneg i)
        _ = (∑ i : Fin K, ω.weights i) * C := (Finset.sum_mul ..).symm
        _ = C := by rw [ω.total_of_fintype, one_mul]
    have hdiff :
        (immediateReward B ω + β * ∑ i : Fin K, ω.weights i * V (rowBelief P hP i)) -
        (immediateReward B ω + β * ∑ i : Fin K, ω.weights i * W (rowBelief P hP i)) =
          β * ∑ i : Fin K, ω.weights i * (V (rowBelief P hP i) - W (rowBelief P hP i)) := by
      simp only [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff, abs_mul, abs_of_nonneg hβ₀]
    exact mul_le_mul_of_nonneg_left hsum hβ₀
  · have hdiff : (m + β * V (beliefUpdate P hP ω)) - (m + β * W (beliefUpdate P hP ω)) =
        β * (V (beliefUpdate P hP ω) - W (beliefUpdate P hP ω)) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg hβ₀]
    exact mul_le_mul_of_nonneg_left (hVW _) hβ₀

/-- The Bellman operator `bellmanOp` is a contraction with factor `β` on
`StdSimplex ℝ (Fin K) →ᵇ ℝ`. -/
theorem contractingWith_bellmanOp (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (m : ℝ) :
    ContractingWith (⟨β, hβ₀⟩ : ℝ≥0) (bellmanOp P hP B β m) := by
  refine ⟨by exact_mod_cast hβ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (bellmanOp P hP B β m V) (bellmanOp P hP B β m W) ≤ β * dist V W
  rw [BoundedContinuousFunction.dist_le (mul_nonneg hβ₀ dist_nonneg)]
  intro ω
  rw [Real.dist_eq]
  exact bellmanStep_dist_le P hP B hβ₀ m
    (fun x ↦ by
      rw [← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist x) ω

/-- The unique bounded continuous fixed point of `bellmanOp`, as a `BoundedContinuousFunction`. -/
noncomputable def valueFnBCF (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) : BoundedContinuousFunction (StdSimplex ℝ (Fin K)) ℝ :=
  (contractingWith_bellmanOp P hP B hβ₀.le hβ₁ m).fixedPoint (bellmanOp P hP B β m)

/-- The infinite-horizon single-arm value function $V_{\beta, m}(\omega)$ evaluated at belief
state $\omega \in \mathrm{StdSimplex}\ \mathbb{R}\ (\mathrm{Fin}\ K)$. -/
noncomputable def valueFn (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  valueFnBCF P hP B hβ₀ hβ₁ m ω

lemma valueFn_continuous (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) : Continuous (valueFn P hP B hβ₀ hβ₁ m) :=
  (valueFnBCF P hP B hβ₀ hβ₁ m).continuous

/-- Value of taking the active action $u = 1$ at belief state $\omega$ followed by an optimal
policy: $V_{\beta, m}(\omega; u = 1) = \omega B' + \beta \sum_i \omega_i V_{\beta, m}(p_i)$. -/
noncomputable def activeValue (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  immediateReward B ω +
    β * ∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i)

/-- Value of taking the passive action $u = 0$ at belief state $\omega$ followed by an optimal
policy: $V_{\beta, m}(\omega; u = 0) = m + \beta V_{\beta, m}(\mathcal{T}^1(\omega))$. -/
noncomputable def passiveValue (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  m + β * valueFn P hP B hβ₀ hβ₁ m (beliefUpdate P hP ω)

lemma activeValue_def (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
    (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    activeValue P hP B hβ₀ hβ₁ m ω =
      immediateReward B ω +
        β * ∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i) := rfl

lemma passiveValue_def (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
    (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    passiveValue P hP B hβ₀ hβ₁ m ω =
      m + β * valueFn P hP B hβ₀ hβ₁ m (beliefUpdate P hP ω) := rfl

lemma continuous_activeValue (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) : Continuous (activeValue P hP B hβ₀ hβ₁ m) := by
  have hrew := continuous_immediateReward B
  change Continuous fun ω : StdSimplex ℝ (Fin K) ↦
    immediateReward B ω +
      β * ∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i)
  fun_prop

lemma continuous_passiveValue (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) : Continuous (passiveValue P hP B hβ₀ hβ₁ m) :=
  continuous_const.add
    (continuous_const.mul ((valueFn_continuous P hP B hβ₀ hβ₁ m).comp
      (continuous_beliefUpdate P hP)))

/-- The dynamic programming (Bellman) equation for $V_{\beta, m}$:
$V_{\beta, m}(\omega) = \max\{V_{\beta, m}(\omega; u = 1), V_{\beta, m}(\omega; u = 0)\}$. -/
theorem valueFn_eq_max (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
    (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    valueFn P hP B hβ₀ hβ₁ m ω =
      max (activeValue P hP B hβ₀ hβ₁ m ω) (passiveValue P hP B hβ₀ hβ₁ m ω) := by
  have hfix := (contractingWith_bellmanOp P hP B hβ₀.le hβ₁ m).fixedPoint_isFixedPt
  have hpt := congrArg (fun f : BoundedContinuousFunction (StdSimplex ℝ (Fin K)) ℝ ↦ f ω) hfix
  exact hpt.symm

/-- Uniqueness of the Bellman fixed point among continuous functions on `StdSimplex ℝ (Fin K)`. -/
theorem eq_valueFn_of_continuous_bellman (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) {V : StdSimplex ℝ (Fin K) → ℝ} (hV : Continuous V)
    (hfix : ∀ ω, bellmanStep P hP B β m V ω = V ω) :
    V = valueFn P hP B hβ₀ hβ₁ m := by
  let Vb : BoundedContinuousFunction (StdSimplex ℝ (Fin K)) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨V, hV⟩
  have hVb : Function.IsFixedPt (bellmanOp P hP B β m) Vb := by
    ext ω
    exact hfix ω
  have heq := (contractingWith_bellmanOp P hP B hβ₀.le hβ₁ m).fixedPoint_unique hVb
  funext ω
  exact congrArg (fun f : BoundedContinuousFunction (StdSimplex ℝ (Fin K)) ℝ ↦ f ω) heq

/-- Uniqueness of the Bellman fixed point among bounded functions on `StdSimplex ℝ (Fin K)`. -/
theorem eq_valueFn_of_bounded_bellman (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) {V : StdSimplex ℝ (Fin K) → ℝ}
    (hbound : ∃ C, ∀ ω, |V ω| ≤ C)
    (hfix : ∀ ω, bellmanStep P hP B β m V ω = V ω) :
    V = valueFn P hP B hβ₀ hβ₁ m := by
  obtain ⟨C₀, hC₀⟩ := hbound
  let C₁ := ‖valueFnBCF P hP B hβ₀ hβ₁ m‖
  have hstep : ∀ n : ℕ, ∀ ω, |V ω - valueFn P hP B hβ₀ hβ₁ m ω| ≤ β ^ n * (max C₀ 0 + C₁) := by
    intro n
    induction n with
    | zero =>
        intro ω
        simp only [pow_zero, one_mul]
        calc
          |V ω - valueFn P hP B hβ₀ hβ₁ m ω|
            ≤ |V ω| + |valueFn P hP B hβ₀ hβ₁ m ω| := abs_sub _ _
          _ ≤ max C₀ 0 + C₁ :=
              add_le_add ((hC₀ ω).trans (le_max_left _ _))
                (BoundedContinuousFunction.norm_coe_le_norm (valueFnBCF P hP B hβ₀ hβ₁ m) ω)
    | succ n ih =>
        intro ω
        have hVeq : bellmanStep P hP B β m V ω = V ω := hfix ω
        have hWeq : bellmanStep P hP B β m (valueFn P hP B hβ₀ hβ₁ m) ω =
            valueFn P hP B hβ₀ hβ₁ m ω := (valueFn_eq_max P hP B hβ₀ hβ₁ m ω).symm
        rw [← hVeq, ← hWeq, pow_succ', mul_assoc]
        exact bellmanStep_dist_le P hP B hβ₀.le m ih ω
  funext ω
  by_contra hne
  have hpos : 0 < |V ω - valueFn P hP B hβ₀ hβ₁ m ω| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have htend : Filter.Tendsto (fun n : ℕ ↦ β ^ n * (max C₀ 0 + C₁)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀.le hβ₁).mul_const (max C₀ 0 + C₁)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
  linarith [hstep n ω]

/-- At any vertex $e_k$ of the belief simplex, the active-minus-passive value gap equals
$B_k - m$, independent of future evolution. -/
theorem activeValue_sub_passiveValue_single (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (k : Fin K) :
    activeValue P hP B hβ₀ hβ₁ m (StdSimplex.single k) -
      passiveValue P hP B hβ₀ hβ₁ m (StdSimplex.single k) = B k - m := by
  rw [activeValue_def, passiveValue_def, immediateReward_single, beliefUpdate_single]
  have hsum : ∑ i : Fin K,
      (StdSimplex.single (R := ℝ) k).weights i * valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i) =
      valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP k) := by
    simp [Finsupp.single_apply]
  rw [hsum]
  ring

/-- The $n$-th iterate of `bellmanOp` starting from $0$ coincides pointwise with
`finiteHorizonValue`. -/
lemma bellmanOp_iterate_zero_apply (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β m : ℝ) (n : ℕ)
    (ω : StdSimplex ℝ (Fin K)) :
    ((bellmanOp P hP B β m)^[n] 0) ω = finiteHorizonValue P hP B β m n ω := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', bellmanOp_apply, finiteHorizonValue_succ]
      simp [ih]

end BellmanAndValue

section Policies

variable {K : ℕ}

/-- A (possibly non-stationary) single-arm belief-state policy $\pi : \mathbb{N} \times \mathbb{X}
\to \{\mathrm{passive}, \mathrm{active}\}$, where `true` denotes the active action $u = 1$
and `false` denotes the passive action $u = 0$. -/
abbrev Policy (K : ℕ) := ℕ → StdSimplex ℝ (Fin K) → Bool

/-- Probability under single-arm policy `π` that the arm is made passive ($u(t) = 0$) at time
slot `t`, starting from initial belief state `ω`. -/
noncomputable def stepPassiveProb (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) :
    Policy K → ℕ → StdSimplex ℝ (Fin K) → ℝ
  | π, 0, ω => if π 0 ω then 0 else 1
  | π, t + 1, ω =>
      if π 0 ω then
        ∑ i : Fin K, ω.weights i * stepPassiveProb P hP (fun s ↦ π (s + 1)) t (rowBelief P hP i)
      else
        stepPassiveProb P hP (fun s ↦ π (s + 1)) t (beliefUpdate P hP ω)

/-- Expected active-action reward $\mathbb{E}_\pi[B_{S(t)} \mathbf{1}(u(t) = 1) \mid \omega(0) =
\omega]$ obtained at time slot `t` under single-arm policy `π`. -/
noncomputable def stepActiveReward (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) :
    Policy K → ℕ → StdSimplex ℝ (Fin K) → ℝ
  | π, 0, ω => if π 0 ω then immediateReward B ω else 0
  | π, t + 1, ω =>
      if π 0 ω then
        ∑ i : Fin K, ω.weights i *
          stepActiveReward P hP B (fun s ↦ π (s + 1)) t (rowBelief P hP i)
      else
        stepActiveReward P hP B (fun s ↦ π (s + 1)) t (beliefUpdate P hP ω)

lemma stepPassiveProb_nonneg (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (π : Policy K) (t : ℕ)
    (ω : StdSimplex ℝ (Fin K)) : 0 ≤ stepPassiveProb P hP π t ω := by
  induction t generalizing π ω with
  | zero =>
      unfold stepPassiveProb
      split_ifs <;> norm_num
  | succ t ih =>
      unfold stepPassiveProb
      split_ifs
      · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ω.weights_nonneg i) (ih _ _)
      · exact ih _ _

lemma stepPassiveProb_le_one (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (π : Policy K) (t : ℕ)
    (ω : StdSimplex ℝ (Fin K)) : stepPassiveProb P hP π t ω ≤ 1 := by
  induction t generalizing π ω with
  | zero =>
      unfold stepPassiveProb
      split_ifs <;> norm_num
  | succ t ih =>
      unfold stepPassiveProb
      split_ifs
      · calc
          ∑ i : Fin K, ω.weights i *
              stepPassiveProb P hP (fun s ↦ π (s + 1)) t (rowBelief P hP i)
            ≤ ∑ i : Fin K, ω.weights i * 1 :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih _ _) (ω.weights_nonneg i)
          _ = 1 := by simp [ω.total_of_fintype]
      · exact ih _ _

lemma abs_stepActiveReward_le (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (π : Policy K) (t : ℕ)
    (ω : StdSimplex ℝ (Fin K)) : |stepActiveReward P hP B π t ω| ≤ ‖B‖ := by
  induction t generalizing π ω with
  | zero =>
      unfold stepActiveReward
      split_ifs
      · exact abs_immediateReward_le B ω
      · simp
  | succ t ih =>
      unfold stepActiveReward
      split_ifs
      · calc
          |∑ i : Fin K, ω.weights i *
              stepActiveReward P hP B (fun s ↦ π (s + 1)) t (rowBelief P hP i)|
            ≤ ∑ i : Fin K, |ω.weights i *
                stepActiveReward P hP B (fun s ↦ π (s + 1)) t (rowBelief P hP i)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin K, ω.weights i * ‖B‖ := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (ω.weights_nonneg i)]
                exact mul_le_mul_of_nonneg_left (ih _ _) (ω.weights_nonneg i)
          _ = ‖B‖ := by rw [← Finset.sum_mul, ω.total_of_fintype, one_mul]
      · exact ih _ _

lemma summable_stepPassiveProb (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (π : Policy K) (ω : StdSimplex ℝ (Fin K)) :
    Summable (fun t : ℕ ↦ β ^ t * stepPassiveProb P hP π t ω) := by
  refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hβ₀ t)
    (stepPassiveProb_nonneg P hP π t ω)) (fun t ↦ ?_) (summable_geometric_of_lt_one hβ₀ hβ₁)
  simpa using mul_le_mul_of_nonneg_left (stepPassiveProb_le_one P hP π t ω) (pow_nonneg hβ₀ t)

lemma summable_stepActiveReward (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (π : Policy K) (ω : StdSimplex ℝ (Fin K)) :
    Summable (fun t : ℕ ↦ β ^ t * stepActiveReward P hP B π t ω) := by
  refine Summable.of_norm_bounded (g := fun t : ℕ ↦ β ^ t * ‖B‖)
    ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_right ‖B‖) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t)]
  exact mul_le_mul_of_nonneg_left (abs_stepActiveReward_le P hP B π t ω) (pow_nonneg hβ₀ t)

/-- Expected total discounted passive time
$\mathbb{E}_\pi[\sum_{t=0}^\infty \beta^t \mathbf{1}(u(t) = 0) \mid \omega(0) = \omega]$
under single-arm policy `π`. -/
noncomputable def policyPassiveTime (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (β : ℝ) (π : Policy K)
    (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  ∑' t : ℕ, β ^ t * stepPassiveProb P hP π t ω

/-- Expected total discounted active-action reward
$\mathbb{E}_\pi[\sum_{t=0}^\infty \beta^t B_{S(t)} \mathbf{1}(u(t) = 1) \mid \omega(0) = \omega]$
under single-arm policy `π`. -/
noncomputable def policyActiveReward (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β : ℝ) (π : Policy K)
    (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  ∑' t : ℕ, β ^ t * stepActiveReward P hP B π t ω

/-- Expected total discounted reward
$\mathbb{E}_\pi[\sum_{t=0}^\infty \beta^t (B_{S(t)} \mathbf{1}(u(t) = 1) + m \mathbf{1}(u(t) = 0))
\mid \omega(0) = \omega]$ under single-arm policy `π` with subsidy `m`. -/
noncomputable def policyReward (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β m : ℝ) (π : Policy K)
    (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  policyActiveReward P hP B β π ω + m * policyPassiveTime P hP β π ω

lemma policyPassiveTime_nonneg (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) {β : ℝ} (hβ₀ : 0 ≤ β) (π : Policy K)
    (ω : StdSimplex ℝ (Fin K)) : 0 ≤ policyPassiveTime P hP β π ω :=
  tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hβ₀ t) (stepPassiveProb_nonneg P hP π t ω)

lemma policyPassiveTime_le (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (π : Policy K)
    (ω : StdSimplex ℝ (Fin K)) : policyPassiveTime P hP β π ω ≤ (1 - β)⁻¹ := by
  calc
    policyPassiveTime P hP β π ω = ∑' t : ℕ, β ^ t * stepPassiveProb P hP π t ω := rfl
    _ ≤ ∑' t : ℕ, β ^ t :=
        (summable_stepPassiveProb P hP hβ₀ hβ₁ π ω).tsum_le_tsum
          (fun t ↦ by
            simpa using mul_le_mul_of_nonneg_left (stepPassiveProb_le_one P hP π t ω)
              (pow_nonneg hβ₀ t))
          (summable_geometric_of_lt_one hβ₀ hβ₁)
    _ = (1 - β)⁻¹ := tsum_geometric_of_lt_one hβ₀ hβ₁

lemma policyPassiveTime_eq (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (π : Policy K)
    (ω : StdSimplex ℝ (Fin K)) :
    policyPassiveTime P hP β π ω =
      if π 0 ω then
        β * ∑ i : Fin K, ω.weights i *
          policyPassiveTime P hP β (fun s ↦ π (s + 1)) (rowBelief P hP i)
      else
        1 + β * policyPassiveTime P hP β (fun s ↦ π (s + 1)) (beliefUpdate P hP ω) := by
  unfold policyPassiveTime
  rw [(summable_stepPassiveProb P hP hβ₀ hβ₁ π ω).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, pow_succ']
  cases hact : π 0 ω
  · simp only [stepPassiveProb, hact, Bool.false_eq_true, ↓reduceIte, mul_assoc, tsum_mul_left]
  · simp only [stepPassiveProb, hact, ↓reduceIte, zero_add]
    have hterm :
        (fun n : ℕ ↦ β * β ^ n * ∑ i : Fin K, ω.weights i *
          stepPassiveProb P hP (fun s ↦ π (s + 1)) n (rowBelief P hP i)) =
        fun n : ℕ ↦ ∑ i : Fin K,
          (β * ω.weights i) * (β ^ n * stepPassiveProb P hP (fun s ↦ π (s + 1)) n
            (rowBelief P hP i)) := by
      funext n
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hterm, Summable.tsum_finsetSum (fun i _ ↦
      (summable_stepPassiveProb P hP hβ₀ hβ₁ _ _).mul_left _)]
    simp_rw [tsum_mul_left, mul_assoc, ← Finset.mul_sum]

lemma policyActiveReward_eq (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (π : Policy K) (ω : StdSimplex ℝ (Fin K)) :
    policyActiveReward P hP B β π ω =
      if π 0 ω then
        immediateReward B ω + β * ∑ i : Fin K, ω.weights i *
          policyActiveReward P hP B β (fun s ↦ π (s + 1)) (rowBelief P hP i)
      else
        β * policyActiveReward P hP B β (fun s ↦ π (s + 1)) (beliefUpdate P hP ω) := by
  unfold policyActiveReward
  rw [(summable_stepActiveReward P hP B hβ₀ hβ₁ π ω).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, pow_succ']
  cases hact : π 0 ω
  · simp only [stepActiveReward, hact, Bool.false_eq_true, ↓reduceIte, zero_add, mul_assoc,
      tsum_mul_left]
  · simp only [stepActiveReward, hact, ↓reduceIte]
    have hterm :
        (fun n : ℕ ↦ β * β ^ n * ∑ i : Fin K, ω.weights i *
          stepActiveReward P hP B (fun s ↦ π (s + 1)) n (rowBelief P hP i)) =
        fun n : ℕ ↦ ∑ i : Fin K,
          (β * ω.weights i) * (β ^ n * stepActiveReward P hP B (fun s ↦ π (s + 1)) n
            (rowBelief P hP i)) := by
      funext n
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hterm, Summable.tsum_finsetSum (fun i _ ↦
      (summable_stepActiveReward P hP B hβ₀ hβ₁ _ _).mul_left _)]
    simp_rw [tsum_mul_left, mul_assoc, ← Finset.mul_sum]

lemma policyReward_eq (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (m : ℝ) (π : Policy K) (ω : StdSimplex ℝ (Fin K)) :
    policyReward P hP B β m π ω =
      if π 0 ω then
        immediateReward B ω + β * ∑ i : Fin K, ω.weights i *
          policyReward P hP B β m (fun s ↦ π (s + 1)) (rowBelief P hP i)
      else
        m + β * policyReward P hP B β m (fun s ↦ π (s + 1)) (beliefUpdate P hP ω) := by
  unfold policyReward
  rw [policyActiveReward_eq P hP B hβ₀ hβ₁ π ω, policyPassiveTime_eq P hP hβ₀ hβ₁ π ω]
  cases π 0 ω
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [↓reduceIte, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hsum :
        ∑ i : Fin K, m * (β * (ω.weights i *
          policyPassiveTime P hP β (fun s ↦ π (s + 1)) (rowBelief P hP i))) =
        ∑ i : Fin K, β * (ω.weights i *
          (m * policyPassiveTime P hP β (fun s ↦ π (s + 1)) (rowBelief P hP i))) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring

end Policies

section SetsAndIndexability

variable {K : ℕ}

/-- The passive set
$P(m) = \{\omega : V_{\beta, m}(\omega; u = 1) \le V_{\beta, m}(\omega; u = 0)\}$. -/
def passiveSet (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
    (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (m : ℝ) :
    Set (StdSimplex ℝ (Fin K)) :=
  {ω | activeValue P hP B hβ₀ hβ₁ m ω ≤ passiveValue P hP B hβ₀ hβ₁ m ω}

/-- The active set $A(m) = \{\omega : V_{\beta, m}(\omega; u = 1) > V_{\beta, m}(\omega; u = 0)\}$.
-/
def activeSet (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
    (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (m : ℝ) :
    Set (StdSimplex ℝ (Fin K)) :=
  {ω | passiveValue P hP B hβ₀ hβ₁ m ω < activeValue P hP B hβ₀ hβ₁ m ω}

/-- The decision boundary
$C(m) = \{\omega : V_{\beta, m}(\omega; u = 1) = V_{\beta, m}(\omega; u = 0)\}$. -/
def decisionBoundary (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
    (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (m : ℝ) :
    Set (StdSimplex ℝ (Fin K)) :=
  {ω | activeValue P hP B hβ₀ hβ₁ m ω = passiveValue P hP B hβ₀ hβ₁ m ω}

@[simp]
lemma mem_passiveSet_iff {P : Matrix (Fin K) (Fin K) ℝ}
    {hP : P ∈ Matrix.rowStochastic ℝ (Fin K)} {B : Fin K → ℝ} {β : ℝ} {hβ₀ : 0 < β}
    {hβ₁ : β < 1} {m : ℝ} {ω : StdSimplex ℝ (Fin K)} :
    ω ∈ passiveSet P hP B hβ₀ hβ₁ m ↔
      activeValue P hP B hβ₀ hβ₁ m ω ≤ passiveValue P hP B hβ₀ hβ₁ m ω := Iff.rfl

@[simp]
lemma mem_activeSet_iff {P : Matrix (Fin K) (Fin K) ℝ}
    {hP : P ∈ Matrix.rowStochastic ℝ (Fin K)} {B : Fin K → ℝ} {β : ℝ} {hβ₀ : 0 < β}
    {hβ₁ : β < 1} {m : ℝ} {ω : StdSimplex ℝ (Fin K)} :
    ω ∈ activeSet P hP B hβ₀ hβ₁ m ↔
      passiveValue P hP B hβ₀ hβ₁ m ω < activeValue P hP B hβ₀ hβ₁ m ω := Iff.rfl

@[simp]
lemma mem_decisionBoundary_iff {P : Matrix (Fin K) (Fin K) ℝ}
    {hP : P ∈ Matrix.rowStochastic ℝ (Fin K)} {B : Fin K → ℝ} {β : ℝ} {hβ₀ : 0 < β}
    {hβ₁ : β < 1} {m : ℝ} {ω : StdSimplex ℝ (Fin K)} :
    ω ∈ decisionBoundary P hP B hβ₀ hβ₁ m ↔
      activeValue P hP B hβ₀ hβ₁ m ω = passiveValue P hP B hβ₀ hβ₁ m ω := Iff.rfl

lemma activeSet_eq_compl_passiveSet (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) :
    activeSet P hP B hβ₀ hβ₁ m = (passiveSet P hP B hβ₀ hβ₁ m)ᶜ := by
  ext ω
  simp [not_le]

lemma decisionBoundary_subset_passiveSet (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) :
    decisionBoundary P hP B hβ₀ hβ₁ m ⊆ passiveSet P hP B hβ₀ hβ₁ m :=
  fun _ h ↦ le_of_eq h

/-- A single-armed partially observable restless bandit is *indexable* if its passive set $P(m)$
increases monotonically with the subsidy $m$. (Boundary regimes showing $P(m) = \emptyset$ for
sufficiently small $m$ and $P(m) = \mathbb{X}$ for sufficiently large $m$ hold automatically for
every bounded reward vector $B$, as proved in `ValueFunction.lean`.) -/
def IsIndexable (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
    (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) : Prop :=
  Monotone (passiveSet P hP B hβ₀ hβ₁)

lemma isIndexable_iff (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
    (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    IsIndexable P hP B hβ₀ hβ₁ ↔
      ∀ m m', m ≤ m' → ∀ ω, ω ∈ passiveSet P hP B hβ₀ hβ₁ m →
        ω ∈ passiveSet P hP B hβ₀ hβ₁ m' := Iff.rfl

/-- A multi-armed restless bandit with $N$ independent arms is *indexable* (Definition 1) if each
single-armed bandit with subsidy is indexable. -/
def IsMultiArmIndexable {N : ℕ} (K : Fin N → ℕ)
    (P : ∀ n : Fin N, Matrix (Fin (K n)) (Fin (K n)) ℝ)
    (hP : ∀ n : Fin N, P n ∈ Matrix.rowStochastic ℝ (Fin (K n)))
    (B : ∀ n : Fin N, Fin (K n) → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) : Prop :=
  ∀ n : Fin N, IsIndexable (P n) (hP n) (B n) hβ₀ hβ₁

/-- The classical Whittle index $W(\omega) = \inf\{m : \omega \in P(m)\}$ of a belief state
$\omega$. -/
noncomputable def whittleIndex (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  sInf {m : ℝ | ω ∈ passiveSet P hP B hβ₀ hβ₁ m}

lemma whittleIndex_def (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) :
    whittleIndex P hP B hβ₀ hβ₁ ω = sInf {m : ℝ | ω ∈ passiveSet P hP B hβ₀ hβ₁ m} := rfl

end SetsAndIndexability

section FirstCrossing

variable {K : ℕ}

/-- The first-crossing time $L(\omega_1, \omega) = \min\{k \ge 0 : \omega_1 \mathbf{P}^k B' >
\omega B'\} \in \mathbb{N}_\infty$ under the linearized threshold function $r(\omega) = \omega B'$,
taking value $\top = +\infty$ when $\omega_1 \mathbf{P}^k B' \le \omega B'$ for all $k \ge 0$. -/
noncomputable def firstCrossing (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ)
    (ω₁ ω : Fin K → ℝ) : ℕ∞ := by
  classical
  exact if h : ∃ k : ℕ, dotProduct ω B < dotProduct (ω₁ ᵥ* P ^ k) B then
    (Nat.find h : ℕ∞)
  else
    (⊤ : ℕ∞)

lemma firstCrossing_eq_coe_iff (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ)
    (ω₁ ω : Fin K → ℝ) (n : ℕ) :
    firstCrossing P B ω₁ ω = (n : ℕ∞) ↔
      dotProduct ω B < dotProduct (ω₁ ᵥ* P ^ n) B ∧
        ∀ k < n, dotProduct (ω₁ ᵥ* P ^ k) B ≤ dotProduct ω B := by
  classical
  unfold firstCrossing
  split_ifs with h
  · constructor
    · intro heq
      have hn : Nat.find h = n := by exact_mod_cast heq
      subst hn
      exact ⟨Nat.find_spec h, fun k hk ↦ not_lt.mp (Nat.find_min h hk)⟩
    · rintro ⟨hgt, hle⟩
      have hn : Nat.find h = n :=
        le_antisymm (Nat.find_min' h hgt)
          (not_lt.mp fun hlt ↦ not_le.mpr (Nat.find_spec h) (hle _ hlt))
      exact_mod_cast hn
  · constructor
    · intro heq
      exact absurd heq (ENat.top_ne_natCast n)
    · rintro ⟨hgt, _⟩
      exact absurd ⟨n, hgt⟩ h

lemma firstCrossing_eq_top_iff (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ)
    (ω₁ ω : Fin K → ℝ) :
    firstCrossing P B ω₁ ω = (⊤ : ℕ∞) ↔
      ∀ k : ℕ, dotProduct (ω₁ ᵥ* P ^ k) B ≤ dotProduct ω B := by
  classical
  unfold firstCrossing
  split_ifs with h
  · constructor
    · intro heq
      exact absurd heq (ENat.natCast_ne_top _)
    · intro hall
      obtain ⟨k, hk⟩ := h
      exact absurd (hall k) (not_le.mpr hk)
  · constructor
    · intro _ k
      exact not_lt.mp fun hk ↦ h ⟨k, hk⟩
    · intro _
      rfl

/-- Discount factor raised to an extended natural number, with $\beta^{\top} = 0$. -/
def betaPow (β : ℝ) : ℕ∞ → ℝ
  | (n : ℕ) => β ^ n
  | ⊤ => 0

@[simp]
lemma betaPow_coe (β : ℝ) (n : ℕ) : betaPow β (n : ℕ∞) = β ^ n := rfl

@[simp]
lemma betaPow_top (β : ℝ) : betaPow β (⊤ : ℕ∞) = 0 := rfl

lemma betaPow_nonneg {β : ℝ} (hβ₀ : 0 ≤ β) (L : ℕ∞) : 0 ≤ betaPow β L := by
  cases L with
  | top => simp
  | coe n => exact pow_nonneg hβ₀ n

lemma betaPow_le_one {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (L : ℕ∞) : betaPow β L ≤ 1 := by
  cases L with
  | top => simp
  | coe n => exact pow_le_one₀ hβ₀ hβ₁

end FirstCrossing

end Papers.arxiv_2107_11939
