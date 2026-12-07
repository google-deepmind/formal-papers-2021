module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Nan Li, Robert A. E. Zidek,
   Ilya Kolmanovsky, "Continuous Optimization-Based Drift Counteraction Optimal Control: A
   Spacecraft Attitude Control Case Study", arXiv:2112.11611, https://arxiv.org/abs/2112.11611.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ExactPenalty
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Drift Counteraction Optimal Control and Continuous NLP Formulations

Formalizes Section 2 and the optimization problem definitions of Section 3 of Tang, Li, Zidek,
and Kolmanovsky (`arXiv:2112.11611v1`):

1. **Discrete-time dynamics and state constraint sets** (Eqs. (1)–(2), ):
   `stateTrajectory` and `stateConstraintSet`.
2. **Time-before-exit and DCOC problem** (Definition 1, , Eqs. (3)–(5),
   , , , Remark 1):
   `timeBeforeExit`, `maxTimeBeforeExit`, `IsAdmissibleControl`, `IsDCOCGlobalOptimizer`.
3. **Continuous NLP reformulation** (Eq. (6), ):
   `NLPDecision`, `nlpCost`, `IsNLPFeasible`, `nlpFeasibleSet`, `IsNLPGlobalMinimizer`,
   `IsNLPLocalMinimizer`.
4. **Auxiliary equality-constrained and exact-penalty programs** (Eqs. (7)–(8),
   , ):
   `phiCost`, `eqconsCost`, `etaCoord`, `IsEqconsFeasible`, `eqconsFeasibleSet`,
   `IsEqconsGlobalMinimizer`, `IsEqconsLocalMinimizer`, `exactOcpCost`, `IsExactOcpFeasible`,
   `exactOcpFeasibleSet`, `IsExactOcpGlobalMinimizer`, `IsExactOcpLocalMinimizer`, and the bridge
   to `Optimization.exactPenaltyMinObj`.

## Main declarations

- `Papers.arxiv_2112_11611.stateTrajectory`,
  `Papers.arxiv_2112_11611.stateConstraintSet`.
- `Papers.arxiv_2112_11611.timeBeforeExit`,
  `Papers.arxiv_2112_11611.maxTimeBeforeExit`,
  `Papers.arxiv_2112_11611.IsAdmissibleControl`,
  `Papers.arxiv_2112_11611.IsDCOCGlobalOptimizer`.
- `Papers.arxiv_2112_11611.NLPDecision`,
  `Papers.arxiv_2112_11611.nlpCost`,
  `Papers.arxiv_2112_11611.IsNLPFeasible`,
  `Papers.arxiv_2112_11611.nlpFeasibleSet`,
  `Papers.arxiv_2112_11611.IsNLPGlobalMinimizer`,
  `Papers.arxiv_2112_11611.IsNLPLocalMinimizer`.
- `Papers.arxiv_2112_11611.phiCost`,
  `Papers.arxiv_2112_11611.eqconsCost`,
  `Papers.arxiv_2112_11611.etaCoord`,
  `Papers.arxiv_2112_11611.IsEqconsFeasible`,
  `Papers.arxiv_2112_11611.eqconsFeasibleSet`,
  `Papers.arxiv_2112_11611.IsEqconsGlobalMinimizer`,
  `Papers.arxiv_2112_11611.IsEqconsLocalMinimizer`.
- `Papers.arxiv_2112_11611.exactOcpCost`,
  `Papers.arxiv_2112_11611.IsExactOcpFeasible`,
  `Papers.arxiv_2112_11611.exactOcpFeasibleSet`,
  `Papers.arxiv_2112_11611.IsExactOcpGlobalMinimizer`,
  `Papers.arxiv_2112_11611.IsExactOcpLocalMinimizer`.
-/

public section

open Set Filter Optimization
open scoped Topology BigOperators

namespace Papers.arxiv_2112_11611

variable {n_x n_u N : ℕ} {n_h : ℕ → ℕ}

/-! ### 1. Discrete-Time System and State Constraint Sets -/

/-- State trajectory $\{x_k\}_{k=0}^N$ generated from initial state $x_0$ and control input
sequence $\{u_k\}_{k=0}^{N-1}$ under the discrete-time model $x_{k+1} = f_d(x_k, u_k)$
(`main_v2.tex`, Eq. (1)). For $k \ge N$, the trajectory remains at $x_N$. -/
def stateTrajectory
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    ℕ → EuclideanSpace ℝ (Fin n_x)
  | 0 => x₀
  | k + 1 =>
      if hk : k < N then f_d (stateTrajectory f_d x₀ u k) (u ⟨k, hk⟩)
      else stateTrajectory f_d x₀ u k

@[simp, grind =]
theorem stateTrajectory_zero
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    stateTrajectory f_d x₀ u 0 = x₀ := by rfl

theorem stateTrajectory_succ
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : Fin N → EuclideanSpace ℝ (Fin n_u)) (k : ℕ) :
    stateTrajectory f_d x₀ u (k + 1) =
      if hk : k < N then f_d (stateTrajectory f_d x₀ u k) (u ⟨k, hk⟩)
      else stateTrajectory f_d x₀ u k := by rfl

@[simp]
theorem stateTrajectory_succ_of_lt
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : Fin N → EuclideanSpace ℝ (Fin n_u))
    {k : ℕ} (hk : k < N) :
    stateTrajectory f_d x₀ u (k + 1) = f_d (stateTrajectory f_d x₀ u k) (u ⟨k, hk⟩) := by
  simp [stateTrajectory_succ, hk]

/-- Time-dependent state constraint set
$X(k) = \{x_k \in \mathbb{R}^{n_x} : H_k(x_k) \le h_k\}$ (`main_v2.tex`, Eq. (2),
). -/
def stateConstraintSet
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n_x)) :=
  {x | ∀ j : Fin (n_h k), H k x j ≤ h k j}

theorem stateConstraintSet_def
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))) (k : ℕ) :
    stateConstraintSet H h k = {x | ∀ j : Fin (n_h k), H k x j ≤ h k j} := by rfl

@[simp, grind =]
theorem mem_stateConstraintSet_iff
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))) (k : ℕ) (x : EuclideanSpace ℝ (Fin n_x)) :
    x ∈ stateConstraintSet H h k ↔ ∀ j : Fin (n_h k), H k x j ≤ h k j := by rfl

/-! ### 2. Time-Before-Exit and the DCOC Problem (Definition 1 & Eq. (5)) -/

/-- **Time-before-exit** $\kappa(x_0, \{u_k\}_{k=0}^{N-1}) =
\max \{k \in \mathbb{Z}_{[1,N]} : x_i \in X(i), i = 0, 1, \dots, k\}$ (`main_v2.tex`,
Definition 1, Eq. (3), , ). -/
noncomputable def timeBeforeExit
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : Fin N → EuclideanSpace ℝ (Fin n_u)) : ℕ :=
  by classical exact
    ((Finset.Icc 1 N).filter fun k ↦
      ∀ i ≤ k, stateTrajectory f_d x₀ u i ∈ stateConstraintSet H h i).sup id

theorem timeBeforeExit_def
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    timeBeforeExit f_d H h x₀ u =
      by classical exact
        ((Finset.Icc 1 N).filter fun k ↦
          ∀ i ≤ k, stateTrajectory f_d x₀ u i ∈ stateConstraintSet H h i).sup id := by rfl

theorem timeBeforeExit_le_horizon
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    timeBeforeExit f_d H h x₀ u ≤ N := by
  classical
  rw [timeBeforeExit_def]
  exact Finset.sup_le fun k hk ↦ (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2

theorem le_timeBeforeExit_of_forall_mem
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : Fin N → EuclideanSpace ℝ (Fin n_u))
    {k : ℕ} (hk : k ≤ N)
    (hmem : ∀ i ≤ k, stateTrajectory f_d x₀ u i ∈ stateConstraintSet H h i) :
    k ≤ timeBeforeExit f_d H h x₀ u := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Nat.zero_le _
  · rw [timeBeforeExit_def]
    exact Finset.le_sup (f := id)
      (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hkpos, hk⟩, hmem⟩)

theorem mem_stateConstraintSet_of_le_timeBeforeExit
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    {x₀ : EuclideanSpace ℝ (Fin n_x)} (hx₀ : x₀ ∈ stateConstraintSet H h 0)
    (u : Fin N → EuclideanSpace ℝ (Fin n_u))
    {i : ℕ} (hi : i ≤ timeBeforeExit f_d H h x₀ u) :
    stateTrajectory f_d x₀ u i ∈ stateConstraintSet H h i := by
  classical
  let S := (Finset.Icc 1 N).filter fun k ↦
    ∀ j ≤ k, stateTrajectory f_d x₀ u j ∈ stateConstraintSet H h j
  by_cases hS : S.Nonempty
  · have hmax : S.sup id ∈ S := by
      rw [← Finset.sup'_eq_sup hS]
      obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup' hS id
      rw [hbeq]
      exact hb
    exact (Finset.mem_filter.1 hmax).2 i hi
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have h0 : timeBeforeExit f_d H h x₀ u = 0 := by
      change S.sup id = 0
      rw [hS, Finset.sup_empty]
      rfl
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hi)
    subst hi0
    simpa using hx₀

/-- Remark 1 (`main_v2.tex:138-140`): $\kappa(x_0, u) = N$ if and only if constraints are
satisfied over the entire horizon $i = 0, 1, \dots, N$. -/
theorem timeBeforeExit_eq_horizon_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    {x₀ : EuclideanSpace ℝ (Fin n_x)} (hx₀ : x₀ ∈ stateConstraintSet H h 0)
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    timeBeforeExit f_d H h x₀ u = N ↔
      ∀ i ≤ N, stateTrajectory f_d x₀ u i ∈ stateConstraintSet H h i := by
  constructor
  · intro hN i hi
    exact mem_stateConstraintSet_of_le_timeBeforeExit f_d H h hx₀ u (hN.symm ▸ hi)
  · intro hmem
    exact le_antisymm (timeBeforeExit_le_horizon f_d H h x₀ u)
      (le_timeBeforeExit_of_forall_mem f_d H h x₀ u le_rfl hmem)

/-- Admissibility of a control sequence $\{u_k\}_{k=0}^{N-1}$ with $u_k \in U$
(`main_v2.tex`, Eq. (5c)). -/
def IsAdmissibleControl (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) : Prop :=
  ∀ k : Fin N, u k ∈ U

theorem isAdmissibleControl_def (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    IsAdmissibleControl U u = (∀ k : Fin N, u k ∈ U) := by rfl

@[simp, grind =]
theorem isAdmissibleControl_iff (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    IsAdmissibleControl U u ↔ ∀ k : Fin N, u k ∈ U := by rfl

/-- **Maximum time-before-exit** $\kappa^*(x_0) = \max \{\kappa(x_0, \{u_k\}_{k=0}^{N-1}) :
u_k \in U, k = 0, 1, \dots, N-1\}$ (`main_v2.tex`, Definition 1, Eq. (4),
). -/
noncomputable def maxTimeBeforeExit (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) : ℕ :=
  sSup (timeBeforeExit (N := N) f_d H h x₀ ''
    {u : Fin N → EuclideanSpace ℝ (Fin n_u) | IsAdmissibleControl U u})

theorem maxTimeBeforeExit_def (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    maxTimeBeforeExit N f_d U H h x₀ =
      sSup (timeBeforeExit (N := N) f_d H h x₀ ''
        {u : Fin N → EuclideanSpace ℝ (Fin n_u) | IsAdmissibleControl U u}) := by rfl

theorem bddAbove_timeBeforeExit_image (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    BddAbove (timeBeforeExit (N := N) f_d H h x₀ ''
      {u : Fin N → EuclideanSpace ℝ (Fin n_u) | IsAdmissibleControl U u}) := by
  refine ⟨N, ?_⟩
  rintro _ ⟨u, _, rfl⟩
  exact timeBeforeExit_le_horizon f_d H h x₀ u

theorem timeBeforeExit_le_maxTimeBeforeExit
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x))
    {u : Fin N → EuclideanSpace ℝ (Fin n_u)} (hu : IsAdmissibleControl U u) :
    timeBeforeExit f_d H h x₀ u ≤ maxTimeBeforeExit N f_d U H h x₀ :=
  le_csSup (bddAbove_timeBeforeExit_image N f_d U H h x₀) ⟨u, hu, rfl⟩

theorem maxTimeBeforeExit_le_horizon (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    maxTimeBeforeExit N f_d U H h x₀ ≤ N := by
  rw [maxTimeBeforeExit_def]
  exact csSup_le' fun _ ⟨u, _, heq⟩ ↦ heq ▸ timeBeforeExit_le_horizon f_d H h x₀ u

/-- Global optimizer of the DCOC problem (`main_v2.tex`, Eq. (5), ). -/
def IsDCOCGlobalOptimizer
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) : Prop :=
  IsAdmissibleControl U u ∧
    ∀ u' : Fin N → EuclideanSpace ℝ (Fin n_u), IsAdmissibleControl U u' →
      timeBeforeExit f_d H h x₀ u' ≤ timeBeforeExit f_d H h x₀ u

theorem isDCOCGlobalOptimizer_def
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    IsDCOCGlobalOptimizer f_d U H h x₀ u =
      (IsAdmissibleControl U u ∧
        ∀ u' : Fin N → EuclideanSpace ℝ (Fin n_u), IsAdmissibleControl U u' →
          timeBeforeExit f_d H h x₀ u' ≤ timeBeforeExit f_d H h x₀ u) := by rfl

@[simp, grind =]
theorem isDCOCGlobalOptimizer_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    IsDCOCGlobalOptimizer f_d U H h x₀ u ↔
      IsAdmissibleControl U u ∧
        ∀ u' : Fin N → EuclideanSpace ℝ (Fin n_u), IsAdmissibleControl U u' →
          timeBeforeExit f_d H h x₀ u' ≤ timeBeforeExit f_d H h x₀ u := by rfl

theorem isDCOCGlobalOptimizer_iff_eq_maxTimeBeforeExit
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    IsDCOCGlobalOptimizer f_d U H h x₀ u ↔
      IsAdmissibleControl U u ∧
        timeBeforeExit f_d H h x₀ u = maxTimeBeforeExit N f_d U H h x₀ := by
  refine ⟨fun ⟨hu, hmax⟩ ↦ ⟨hu, le_antisymm
    (timeBeforeExit_le_maxTimeBeforeExit f_d U H h x₀ hu) ?_⟩,
    fun ⟨hu, heq⟩ ↦ ⟨hu, fun u' hu' ↦ heq ▸ timeBeforeExit_le_maxTimeBeforeExit f_d U H h x₀ hu'⟩⟩
  rw [maxTimeBeforeExit_def]
  exact csSup_le' fun _ ⟨u', hu', heq'⟩ ↦ heq' ▸ hmax u' hu'

/-- Well-definedness of the discrete-time DCOC problem (`main_v2.tex:150`): whenever the control
admissible set $U$ is nonempty, a global optimizer of (5) attaining $\kappa^*(x_0)$ exists. -/
theorem exists_isDCOCGlobalOptimizer (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (hU : U.Nonempty)
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    ∃ u : Fin N → EuclideanSpace ℝ (Fin n_u),
      IsDCOCGlobalOptimizer f_d U H h x₀ u ∧
        timeBeforeExit f_d H h x₀ u = maxTimeBeforeExit N f_d U H h x₀ := by
  obtain ⟨u₀, hu₀⟩ := hU
  have hne : (timeBeforeExit (N := N) f_d H h x₀ ''
      {u : Fin N → EuclideanSpace ℝ (Fin n_u) | IsAdmissibleControl U u}).Nonempty :=
    ⟨timeBeforeExit f_d H h x₀ (fun _ ↦ u₀), ⟨fun _ ↦ u₀, fun _ ↦ hu₀, rfl⟩⟩
  have hmem := Nat.sSup_mem hne (bddAbove_timeBeforeExit_image N f_d U H h x₀)
  rcases hmem with ⟨u, hu, heq⟩
  exact ⟨u, (isDCOCGlobalOptimizer_iff_eq_maxTimeBeforeExit f_d U H h x₀ u).2 ⟨hu, heq⟩, heq⟩

/-! ### 3. Continuous NLP Reformulation (Eq. (6)) -/

/-- Combined decision variable $z = (\{u_k\}_{k=0}^{N-1}, \{\epsilon_k\}_{k=0}^N)$ for the
continuous optimization problems (6), (7), and (8) (`main_v2.tex`, Eqs. (6)–(8)). -/
abbrev NLPDecision (n_u N : ℕ) : Type :=
  (Fin N → EuclideanSpace ℝ (Fin n_u)) × (Fin (N + 1) → ℝ)

/-- Exponentially weighted cost function $J_{(6)}(z) = \sum_{k=0}^N \theta^{N-k} \epsilon_k$
of the continuous NLP problem (`main_v2.tex`, Eq. (6a), ). -/
def nlpCost (θ : ℝ) (z : NLPDecision n_u N) : ℝ :=
  ∑ k : Fin (N + 1), θ ^ (N - (k : ℕ)) * z.2 k

theorem nlpCost_def (θ : ℝ) :
    nlpCost (n_u := n_u) (N := N) θ =
      fun z ↦ ∑ k : Fin (N + 1), θ ^ (N - (k : ℕ)) * z.2 k := by rfl

@[simp, grind =]
theorem nlpCost_apply (θ : ℝ) (z : NLPDecision n_u N) :
    nlpCost θ z = ∑ k : Fin (N + 1), θ ^ (N - (k : ℕ)) * z.2 k := by rfl

theorem nlpCost_add (θ : ℝ) (z₁ z₂ : NLPDecision n_u N) :
    nlpCost θ (z₁ + z₂) = nlpCost θ z₁ + nlpCost θ z₂ := by
  simp only [nlpCost_apply, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem nlpCost_smul (θ c : ℝ) (z : NLPDecision n_u N) :
    nlpCost θ (c • z) = c * nlpCost θ z := by
  simp only [nlpCost_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem nlpCost_affine_combination (θ r : ℝ) (z₁ z₂ : NLPDecision n_u N) :
    nlpCost θ (z₁ + r • (z₂ - z₁)) = (1 - r) * nlpCost θ z₁ + r * nlpCost θ z₂ := by
  have hsub : z₁ + r • (z₂ - z₁) = (1 - r) • z₁ + r • z₂ := by
    ext <;> simp [sub_smul, smul_sub] <;> ring
  rw [hsub, nlpCost_add, nlpCost_smul, nlpCost_smul]

/-- Feasibility predicate for the continuous NLP problem (`main_v2.tex`, Eqs. (6b)–(6e),
, , ). -/
def IsNLPFeasible
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (z : NLPDecision n_u N) : Prop :=
  IsAdmissibleControl U z.1 ∧
  (∀ k : Fin (N + 1), 0 ≤ z.2 k) ∧
  (∀ k₁ k₂ : Fin (N + 1), (k₁ : ℕ) ≤ (k₂ : ℕ) → z.2 k₁ ≤ z.2 k₂) ∧
  (∀ k : Fin (N + 1), ∀ j : Fin (n_h k),
    H k (stateTrajectory f_d x₀ z.1 k) j ≤ h k j + M * z.2 k)

theorem isNLPFeasible_def
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (z : NLPDecision n_u N) :
    IsNLPFeasible f_d U H h M x₀ z =
      (IsAdmissibleControl U z.1 ∧
        (∀ k : Fin (N + 1), 0 ≤ z.2 k) ∧
        (∀ k₁ k₂ : Fin (N + 1), (k₁ : ℕ) ≤ (k₂ : ℕ) → z.2 k₁ ≤ z.2 k₂) ∧
        (∀ k : Fin (N + 1), ∀ j : Fin (n_h k),
          H k (stateTrajectory f_d x₀ z.1 k) j ≤ h k j + M * z.2 k)) := by rfl

@[simp, grind =]
theorem isNLPFeasible_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (z : NLPDecision n_u N) :
    IsNLPFeasible f_d U H h M x₀ z ↔
      IsAdmissibleControl U z.1 ∧
        (∀ k : Fin (N + 1), 0 ≤ z.2 k) ∧
        (∀ k₁ k₂ : Fin (N + 1), (k₁ : ℕ) ≤ (k₂ : ℕ) → z.2 k₁ ≤ z.2 k₂) ∧
        (∀ k : Fin (N + 1), ∀ j : Fin (n_h k),
          H k (stateTrajectory f_d x₀ z.1 k) j ≤ h k j + M * z.2 k) := by rfl

/-- Feasible region $Z \subset \mathbb{R}^{n_z}$ of the continuous NLP problem (6)
(`main_v2.tex`, Eqs. (6b)–(6e), Assumption 3). -/
def nlpFeasibleSet (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) : Set (NLPDecision n_u N) :=
  {z | IsNLPFeasible f_d U H h M x₀ z}

theorem nlpFeasibleSet_def (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    nlpFeasibleSet N f_d U H h M x₀ = {z | IsNLPFeasible f_d U H h M x₀ z} := by rfl

@[simp, grind =]
theorem mem_nlpFeasibleSet_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (z : NLPDecision n_u N) :
    z ∈ nlpFeasibleSet N f_d U H h M x₀ ↔ IsNLPFeasible f_d U H h M x₀ z := by rfl

/-- Global minimizer of the continuous NLP problem (6) (`main_v2.tex`, Eq. (6)). -/
def IsNLPGlobalMinimizer
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (z : NLPDecision n_u N) : Prop :=
  z ∈ nlpFeasibleSet N f_d U H h M x₀ ∧
    IsMinOn (nlpCost θ) (nlpFeasibleSet N f_d U H h M x₀) z

theorem isNLPGlobalMinimizer_def
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (z : NLPDecision n_u N) :
    IsNLPGlobalMinimizer f_d U H h M θ x₀ z =
      (z ∈ nlpFeasibleSet N f_d U H h M x₀ ∧
        IsMinOn (nlpCost θ) (nlpFeasibleSet N f_d U H h M x₀) z) := by rfl

@[simp, grind =]
theorem isNLPGlobalMinimizer_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (z : NLPDecision n_u N) :
    IsNLPGlobalMinimizer f_d U H h M θ x₀ z ↔
      z ∈ nlpFeasibleSet N f_d U H h M x₀ ∧
        IsMinOn (nlpCost θ) (nlpFeasibleSet N f_d U H h M x₀) z := by rfl

/-- Local minimizer of the continuous NLP problem (6) (`main_v2.tex`, Eq. (6), Theorem 2). -/
def IsNLPLocalMinimizer
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (z : NLPDecision n_u N) : Prop :=
  z ∈ nlpFeasibleSet N f_d U H h M x₀ ∧
    IsLocalMinOn (nlpCost θ) (nlpFeasibleSet N f_d U H h M x₀) z

theorem isNLPLocalMinimizer_def
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (z : NLPDecision n_u N) :
    IsNLPLocalMinimizer f_d U H h M θ x₀ z =
      (z ∈ nlpFeasibleSet N f_d U H h M x₀ ∧
        IsLocalMinOn (nlpCost θ) (nlpFeasibleSet N f_d U H h M x₀) z) := by rfl

@[simp, grind =]
theorem isNLPLocalMinimizer_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (z : NLPDecision n_u N) :
    IsNLPLocalMinimizer f_d U H h M θ x₀ z ↔
      z ∈ nlpFeasibleSet N f_d U H h M x₀ ∧
        IsLocalMinOn (nlpCost θ) (nlpFeasibleSet N f_d U H h M x₀) z := by rfl

/-! ### 4. Parameter-Dependent Problem (7) and Exact-Penalty Problem (8) -/

/-- Post-exit cost function $\phi(\epsilon_{\kappa+1}, \dots, \epsilon_N) \triangleq
\sum_{k = \kappa+1}^N \theta^{N-k} \epsilon_k$ (`main_v2.tex:175`). -/
def phiCost (κ : ℕ) (θ : ℝ) (ε : Fin (N + 1) → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ κ < (k : ℕ)), θ ^ (N - (k : ℕ)) * ε k

theorem phiCost_def (κ : ℕ) (θ : ℝ) (ε : Fin (N + 1) → ℝ) :
    phiCost κ θ ε =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ κ < (k : ℕ)),
        θ ^ (N - (k : ℕ)) * ε k := by rfl

@[simp, grind =]
theorem phiCost_apply (κ : ℕ) (θ : ℝ) (ε : Fin (N + 1) → ℝ) :
    phiCost κ θ ε =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ κ < (k : ℕ)),
        θ ^ (N - (k : ℕ)) * ε k := by rfl

/-- Objective function of Problem (7) (`main_v2.tex`, Eq. (7a), ). -/
def eqconsCost (κ : ℕ) (θ : ℝ) (z : NLPDecision n_u N) : ℝ :=
  phiCost κ θ z.2

theorem eqconsCost_def (κ : ℕ) (θ : ℝ) :
    eqconsCost (n_u := n_u) (N := N) κ θ = fun z ↦ phiCost κ θ z.2 := by rfl

@[simp, grind =]
theorem eqconsCost_apply (κ : ℕ) (θ : ℝ) (z : NLPDecision n_u N) :
    eqconsCost κ θ z = phiCost κ θ z.2 := by rfl

/-- Coordinate perturbation vector $\eta^{(k)} = \eta_k e_k \in \mathbb{R}^{\kappa+1}$
(`main_v2.tex:187`). -/
def etaCoord {κ : ℕ} (k : Fin (κ + 1)) (s : ℝ) : Fin (κ + 1) → ℝ :=
  Pi.single k s

theorem etaCoord_def {κ : ℕ} (k : Fin (κ + 1)) (s : ℝ) :
    etaCoord k s = Pi.single k s := by rfl

@[simp, grind =]
theorem etaCoord_apply {κ : ℕ} (k j : Fin (κ + 1)) (s : ℝ) :
    etaCoord k s j = Pi.single (M := fun _ ↦ ℝ) k s j := by rfl

@[simp]
theorem etaCoord_zero {κ : ℕ} (k : Fin (κ + 1)) :
    etaCoord k 0 = 0 := by
  rw [etaCoord_def, Pi.single_zero]

/-- Feasibility predicate for the parameter-dependent equality-constrained Problem (7)
(`main_v2.tex`, Eqs. (7b)–(7e), ). -/
def IsEqconsFeasible
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ)
    (η : Fin (κ + 1) → ℝ) (z : NLPDecision n_u N) : Prop :=
  IsAdmissibleControl U z.1 ∧
  (∀ k₁ k₂ : Fin (N + 1), κ ≤ (k₁ : ℕ) → (k₁ : ℕ) ≤ (k₂ : ℕ) → z.2 k₁ ≤ z.2 k₂) ∧
  (∀ k : Fin (N + 1), ∀ j : Fin (n_h k),
    H k (stateTrajectory f_d x₀ z.1 k) j ≤ h k j + M * z.2 k) ∧
  (∀ k : Fin (N + 1), (hk : (k : ℕ) ≤ κ) → z.2 k = η ⟨(k : ℕ), Nat.lt_succ_of_le hk⟩)

theorem isEqconsFeasible_def
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ)
    (η : Fin (κ + 1) → ℝ) (z : NLPDecision n_u N) :
    IsEqconsFeasible f_d U H h M x₀ κ η z =
      (IsAdmissibleControl U z.1 ∧
        (∀ k₁ k₂ : Fin (N + 1), κ ≤ (k₁ : ℕ) → (k₁ : ℕ) ≤ (k₂ : ℕ) → z.2 k₁ ≤ z.2 k₂) ∧
        (∀ k : Fin (N + 1), ∀ j : Fin (n_h k),
          H k (stateTrajectory f_d x₀ z.1 k) j ≤ h k j + M * z.2 k) ∧
        (∀ k : Fin (N + 1), (hk : (k : ℕ) ≤ κ) →
          z.2 k = η ⟨(k : ℕ), Nat.lt_succ_of_le hk⟩)) := by rfl

@[simp, grind =]
theorem isEqconsFeasible_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ)
    (η : Fin (κ + 1) → ℝ) (z : NLPDecision n_u N) :
    IsEqconsFeasible f_d U H h M x₀ κ η z ↔
      IsAdmissibleControl U z.1 ∧
        (∀ k₁ k₂ : Fin (N + 1), κ ≤ (k₁ : ℕ) → (k₁ : ℕ) ≤ (k₂ : ℕ) → z.2 k₁ ≤ z.2 k₂) ∧
        (∀ k : Fin (N + 1), ∀ j : Fin (n_h k),
          H k (stateTrajectory f_d x₀ z.1 k) j ≤ h k j + M * z.2 k) ∧
        (∀ k : Fin (N + 1), (hk : (k : ℕ) ≤ κ) →
          z.2 k = η ⟨(k : ℕ), Nat.lt_succ_of_le hk⟩) := by rfl

/-- Feasible set of Problem (7) for parameter vector $\eta \in \mathbb{R}^{\kappa+1}$. -/
def eqconsFeasibleSet (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ)
    (η : Fin (κ + 1) → ℝ) : Set (NLPDecision n_u N) :=
  {z | IsEqconsFeasible f_d U H h M x₀ κ η z}

theorem eqconsFeasibleSet_def (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ)
    (η : Fin (κ + 1) → ℝ) :
    eqconsFeasibleSet N f_d U H h M x₀ κ η =
      {z | IsEqconsFeasible f_d U H h M x₀ κ η z} := by rfl

@[simp, grind =]
theorem mem_eqconsFeasibleSet_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ)
    (η : Fin (κ + 1) → ℝ) (z : NLPDecision n_u N) :
    z ∈ eqconsFeasibleSet N f_d U H h M x₀ κ η ↔
      IsEqconsFeasible f_d U H h M x₀ κ η z := by rfl

/-- Global minimizer of Problem (7) (`main_v2.tex`, Eq. (7)). -/
def IsEqconsGlobalMinimizer
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ)
    (η : Fin (κ + 1) → ℝ) (z : NLPDecision n_u N) : Prop :=
  z ∈ eqconsFeasibleSet N f_d U H h M x₀ κ η ∧
    IsMinOn (eqconsCost κ θ) (eqconsFeasibleSet N f_d U H h M x₀ κ η) z

theorem isEqconsGlobalMinimizer_def
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ)
    (η : Fin (κ + 1) → ℝ) (z : NLPDecision n_u N) :
    IsEqconsGlobalMinimizer f_d U H h M θ x₀ κ η z =
      (z ∈ eqconsFeasibleSet N f_d U H h M x₀ κ η ∧
        IsMinOn (eqconsCost κ θ) (eqconsFeasibleSet N f_d U H h M x₀ κ η) z) := by rfl

@[simp, grind =]
theorem isEqconsGlobalMinimizer_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ)
    (η : Fin (κ + 1) → ℝ) (z : NLPDecision n_u N) :
    IsEqconsGlobalMinimizer f_d U H h M θ x₀ κ η z ↔
      z ∈ eqconsFeasibleSet N f_d U H h M x₀ κ η ∧
        IsMinOn (eqconsCost κ θ) (eqconsFeasibleSet N f_d U H h M x₀ κ η) z := by rfl

/-- Local minimizer of Problem (7) (`main_v2.tex`, Eq. (7)). -/
def IsEqconsLocalMinimizer
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ)
    (η : Fin (κ + 1) → ℝ) (z : NLPDecision n_u N) : Prop :=
  z ∈ eqconsFeasibleSet N f_d U H h M x₀ κ η ∧
    IsLocalMinOn (eqconsCost κ θ) (eqconsFeasibleSet N f_d U H h M x₀ κ η) z

theorem isEqconsLocalMinimizer_def
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ)
    (η : Fin (κ + 1) → ℝ) (z : NLPDecision n_u N) :
    IsEqconsLocalMinimizer f_d U H h M θ x₀ κ η z =
      (z ∈ eqconsFeasibleSet N f_d U H h M x₀ κ η ∧
        IsLocalMinOn (eqconsCost κ θ) (eqconsFeasibleSet N f_d U H h M x₀ κ η) z) := by rfl

@[simp, grind =]
theorem isEqconsLocalMinimizer_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ)
    (η : Fin (κ + 1) → ℝ) (z : NLPDecision n_u N) :
    IsEqconsLocalMinimizer f_d U H h M θ x₀ κ η z ↔
      z ∈ eqconsFeasibleSet N f_d U H h M x₀ κ η ∧
        IsLocalMinOn (eqconsCost κ θ) (eqconsFeasibleSet N f_d U H h M x₀ κ η) z := by rfl

/-- Exact-penalty objective function $J_{(8)}(z) = \sum_{k=0}^\kappa \theta^{N-k} |\epsilon_k| +
\phi(\epsilon_{\kappa+1}, \dots, \epsilon_N)$ of Problem (8) (`main_v2.tex`, Eq. (8a),
). -/
def exactOcpCost (κ : ℕ) (θ : ℝ) (z : NLPDecision n_u N) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ (k : ℕ) ≤ κ),
    θ ^ (N - (k : ℕ)) * |z.2 k|) +
  phiCost κ θ z.2

theorem exactOcpCost_def (κ : ℕ) (θ : ℝ) :
    exactOcpCost (n_u := n_u) (N := N) κ θ =
      fun z ↦
        (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ (k : ℕ) ≤ κ),
          θ ^ (N - (k : ℕ)) * |z.2 k|) +
        phiCost κ θ z.2 := by rfl

@[simp, grind =]
theorem exactOcpCost_apply (κ : ℕ) (θ : ℝ) (z : NLPDecision n_u N) :
    exactOcpCost κ θ z =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ (k : ℕ) ≤ κ),
        θ ^ (N - (k : ℕ)) * |z.2 k|) +
      phiCost κ θ z.2 := by rfl

/-- Bridge from `exactOcpCost` to the shared `Optimization.exactPenaltyMinObj` carrier in
`PaperLib.Optimization.NonlinearProgramming.ExactPenalty`. -/
theorem exactOcpCost_eq_exactPenaltyMinObj {κ : ℕ} (hκ : κ ≤ N) (θ : ℝ)
    (z : NLPDecision n_u N) :
    exactOcpCost κ θ z =
      Optimization.exactPenaltyMinObj (eqconsCost κ θ)
        (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
          w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)
        (fun k : Fin (κ + 1) ↦ θ ^ (N - (k : ℕ)))
        Empty.elim z := by
  simp only [exactOcpCost_apply, Optimization.exactPenaltyMinObj_apply,
    Optimization.weightedL1Penalty_apply, Fintype.sum_empty, add_zero, eqconsCost_apply]
  rw [add_comm]
  congr 1
  refine Finset.sum_bij (fun (k : Fin (N + 1)) hk ↦
    (⟨(k : ℕ), Nat.lt_succ_of_le (Finset.mem_filter.1 hk).2⟩ : Fin (κ + 1))) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_univ _
  · intro k₁ _ k₂ _ heq
    exact Fin.ext (congr_arg (fun x : Fin (κ + 1) ↦ (x : ℕ)) heq)
  · intro j _
    refine ⟨⟨(j : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ j.2) hκ)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.2⟩, rfl⟩
  · intro k _
    rfl

/-- Feasibility predicate for the exact-penalty Problem (8) (`main_v2.tex`, Eqs. (8b)–(8e),
). -/
def IsExactOcpFeasible
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (z : NLPDecision n_u N) : Prop :=
  IsAdmissibleControl U z.1 ∧
  (∀ k₁ k₂ : Fin (N + 1), κ ≤ (k₁ : ℕ) → (k₁ : ℕ) ≤ (k₂ : ℕ) → z.2 k₁ ≤ z.2 k₂) ∧
  (∀ k : Fin (N + 1), ∀ j : Fin (n_h k),
    H k (stateTrajectory f_d x₀ z.1 k) j ≤ h k j + M * z.2 k)

theorem isExactOcpFeasible_def
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (z : NLPDecision n_u N) :
    IsExactOcpFeasible f_d U H h M x₀ κ z =
      (IsAdmissibleControl U z.1 ∧
        (∀ k₁ k₂ : Fin (N + 1), κ ≤ (k₁ : ℕ) → (k₁ : ℕ) ≤ (k₂ : ℕ) → z.2 k₁ ≤ z.2 k₂) ∧
        (∀ k : Fin (N + 1), ∀ j : Fin (n_h k),
          H k (stateTrajectory f_d x₀ z.1 k) j ≤ h k j + M * z.2 k)) := by rfl

@[simp, grind =]
theorem isExactOcpFeasible_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (z : NLPDecision n_u N) :
    IsExactOcpFeasible f_d U H h M x₀ κ z ↔
      IsAdmissibleControl U z.1 ∧
        (∀ k₁ k₂ : Fin (N + 1), κ ≤ (k₁ : ℕ) → (k₁ : ℕ) ≤ (k₂ : ℕ) → z.2 k₁ ≤ z.2 k₂) ∧
        (∀ k : Fin (N + 1), ∀ j : Fin (n_h k),
          H k (stateTrajectory f_d x₀ z.1 k) j ≤ h k j + M * z.2 k) := by rfl

/-- Feasible set of the exact-penalty Problem (8) (`main_v2.tex`, Eqs. (8b)–(8e)). -/
def exactOcpFeasibleSet (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) : Set (NLPDecision n_u N) :=
  {z | IsExactOcpFeasible f_d U H h M x₀ κ z}

theorem exactOcpFeasibleSet_def (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) :
    exactOcpFeasibleSet N f_d U H h M x₀ κ = {z | IsExactOcpFeasible f_d U H h M x₀ κ z} := by rfl

@[simp, grind =]
theorem mem_exactOcpFeasibleSet_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (z : NLPDecision n_u N) :
    z ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ ↔ IsExactOcpFeasible f_d U H h M x₀ κ z := by rfl

/-- Global minimizer of the exact-penalty Problem (8) (`main_v2.tex`, Eq. (8)). -/
def IsExactOcpGlobalMinimizer
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (z : NLPDecision n_u N) : Prop :=
  z ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ ∧
    IsMinOn (exactOcpCost κ θ) (exactOcpFeasibleSet N f_d U H h M x₀ κ) z

theorem isExactOcpGlobalMinimizer_def
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (z : NLPDecision n_u N) :
    IsExactOcpGlobalMinimizer f_d U H h M θ x₀ κ z =
      (z ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ ∧
        IsMinOn (exactOcpCost κ θ) (exactOcpFeasibleSet N f_d U H h M x₀ κ) z) := by rfl

@[simp, grind =]
theorem isExactOcpGlobalMinimizer_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (z : NLPDecision n_u N) :
    IsExactOcpGlobalMinimizer f_d U H h M θ x₀ κ z ↔
      z ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ ∧
        IsMinOn (exactOcpCost κ θ) (exactOcpFeasibleSet N f_d U H h M x₀ κ) z := by rfl

/-- Local minimizer of the exact-penalty Problem (8) (`main_v2.tex`, Eq. (8)). -/
def IsExactOcpLocalMinimizer
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (z : NLPDecision n_u N) : Prop :=
  z ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ ∧
    IsLocalMinOn (exactOcpCost κ θ) (exactOcpFeasibleSet N f_d U H h M x₀ κ) z

theorem isExactOcpLocalMinimizer_def
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (z : NLPDecision n_u N) :
    IsExactOcpLocalMinimizer f_d U H h M θ x₀ κ z =
      (z ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ ∧
        IsLocalMinOn (exactOcpCost κ θ) (exactOcpFeasibleSet N f_d U H h M x₀ κ) z) := by rfl

@[simp, grind =]
theorem isExactOcpLocalMinimizer_iff
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (z : NLPDecision n_u N) :
    IsExactOcpLocalMinimizer f_d U H h M θ x₀ κ z ↔
      z ∈ exactOcpFeasibleSet N f_d U H h M x₀ κ ∧
        IsLocalMinOn (exactOcpCost κ θ) (exactOcpFeasibleSet N f_d U H h M x₀ κ) z := by rfl

/-! ### 5. Structural Inclusions and Cost Identities Across Problems (6), (7), and (8) -/

theorem isExactOcpFeasible_of_isNLPFeasible
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {z : NLPDecision n_u N}
    (hz : IsNLPFeasible f_d U H h M x₀ z) (κ : ℕ) :
    IsExactOcpFeasible f_d U H h M x₀ κ z :=
  ⟨hz.1, fun k₁ k₂ _ hk₁₂ ↦ hz.2.2.1 k₁ k₂ hk₁₂, hz.2.2.2⟩

theorem nlpFeasibleSet_subset_exactOcpFeasibleSet (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) :
    nlpFeasibleSet N f_d U H h M x₀ ⊆ exactOcpFeasibleSet N f_d U H h M x₀ κ :=
  fun _ hz ↦ isExactOcpFeasible_of_isNLPFeasible hz κ

theorem isExactOcpFeasible_of_isEqconsFeasible
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {κ : ℕ} {η : Fin (κ + 1) → ℝ}
    {z : NLPDecision n_u N} (hz : IsEqconsFeasible f_d U H h M x₀ κ η z) :
    IsExactOcpFeasible f_d U H h M x₀ κ z :=
  ⟨hz.1, hz.2.1, hz.2.2.1⟩

theorem eqconsFeasibleSet_subset_exactOcpFeasibleSet (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (κ : ℕ) (η : Fin (κ + 1) → ℝ) :
    eqconsFeasibleSet N f_d U H h M x₀ κ η ⊆ exactOcpFeasibleSet N f_d U H h M x₀ κ :=
  fun _ hz ↦ isExactOcpFeasible_of_isEqconsFeasible hz

/-- Any feasible solution of Problem (7) at $\eta = \mathbf{0}$ (with $\kappa \le N$) satisfies
$0 \le \epsilon_k \le \epsilon_{k+1}$ for all $k$ and is therefore feasible for the continuous NLP
Problem (6) (`main_v2.tex:262`). -/
theorem isNLPFeasible_of_isEqconsFeasible_zero
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {κ : ℕ} (hκ : κ ≤ N)
    {z : NLPDecision n_u N} (hz : IsEqconsFeasible f_d U H h M x₀ κ 0 z) :
    IsNLPFeasible f_d U H h M x₀ z := by
  rcases hz with ⟨hadm, hmono, hH, heq0⟩
  have hnonneg : ∀ k : Fin (N + 1), 0 ≤ z.2 k := by
    intro k
    by_cases hk : (k : ℕ) ≤ κ
    · rw [heq0 k hk, Pi.zero_apply]
    · have hκlt : κ < (k : ℕ) := Nat.lt_of_not_ge hk
      let kκ : Fin (N + 1) := ⟨κ, Nat.lt_succ_of_le hκ⟩
      have hkκ0 : z.2 kκ = 0 := by
        simpa [kκ] using heq0 kκ le_rfl
      rw [← hkκ0]
      exact hmono kκ k le_rfl (le_of_lt hκlt)
  refine ⟨hadm, hnonneg, ?_, hH⟩
  intro k₁ k₂ hk₁₂
  by_cases hk₁ : (k₁ : ℕ) ≤ κ
  · rw [heq0 k₁ hk₁, Pi.zero_apply]
    exact hnonneg k₂
  · exact hmono k₁ k₂ (le_of_not_ge hk₁) hk₁₂

theorem eqconsFeasibleSet_zero_subset_nlpFeasibleSet (N : ℕ)
    (f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k)))
    (h : ∀ k, EuclideanSpace ℝ (Fin (n_h k)))
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) {κ : ℕ} (hκ : κ ≤ N) :
    eqconsFeasibleSet N f_d U H h M x₀ κ 0 ⊆ nlpFeasibleSet N f_d U H h M x₀ :=
  fun _ hz ↦ isNLPFeasible_of_isEqconsFeasible_zero hκ hz

/-- On the feasible set of Problem (6) (or whenever $\epsilon_k \ge 0$ for all $k \le \kappa$),
$J_{(6)}(z) = J_{(8)}(z)$ (`main_v2.tex`, Eqs. (6a), (8a), and lines 262–265). -/
theorem nlpCost_eq_exactOcpCost_of_nonneg (κ : ℕ) (θ : ℝ)
    {z : NLPDecision n_u N} (hnonneg : ∀ k : Fin (N + 1), (k : ℕ) ≤ κ → 0 ≤ z.2 k) :
    nlpCost θ z = exactOcpCost κ θ z := by
  rw [nlpCost_apply, exactOcpCost_apply, phiCost_apply]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (N + 1))))
    (p := fun k : Fin (N + 1) ↦ (k : ℕ) ≤ κ)
    (f := fun k : Fin (N + 1) ↦ θ ^ (N - (k : ℕ)) * z.2 k)).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [abs_of_nonneg (hnonneg k (Finset.mem_filter.1 hk).2)]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]

theorem nlpCost_eq_exactOcpCost_of_isNLPFeasible
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {z : NLPDecision n_u N}
    (hz : IsNLPFeasible f_d U H h M x₀ z) (κ : ℕ) (θ : ℝ) :
    nlpCost θ z = exactOcpCost κ θ z :=
  nlpCost_eq_exactOcpCost_of_nonneg κ θ fun k _ ↦ hz.2.1 k

theorem exactOcpCost_eq_eqconsCost_of_isEqconsFeasible_zero
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {κ : ℕ}
    {z : NLPDecision n_u N} (hz : IsEqconsFeasible f_d U H h M x₀ κ 0 z) (θ : ℝ) :
    exactOcpCost κ θ z = eqconsCost κ θ z := by
  rw [exactOcpCost_apply, eqconsCost_apply]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ (k : ℕ) ≤ κ),
      θ ^ (N - (k : ℕ)) * |z.2 k| = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hz.2.2.2 k (Finset.mem_filter.1 hk).2, Pi.zero_apply, abs_zero, mul_zero]
  rw [hzero, zero_add]

end Papers.arxiv_2112_11611
