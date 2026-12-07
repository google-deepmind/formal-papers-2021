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

public import Papers.arxiv_2112_11611.Defs
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Optimization.NonlinearProgramming.Sensitivity

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Lemma 1, Parametric Sensitivity (Eq. (9)), and Exact Penalty Optimality

Formalizes the first half of Section 3 (`main_v2.tex:171-241`) of Tang, Li,
Zidek, and Kolmanovsky (`arXiv:2112.11611v1`):

1. **Lemma 1 (`main_v2.tex:189-194`)**: Any feasible solution
   $z = (u, \epsilon)$ to the equality-constrained Problem (7) with
   $\eta = \mathbf{0}$ yields a global optimizer $u$ of the DCOC problem (5).
2. **Parametric KKT sensitivity (Büskens–Maurer Theorem 3 & Eq. (9), ,
   `main_v2.tex:218-222`)**: Under $C^2$ regularity, KKT stationarity, LICQ, strict
   complementarity, and SSOSC at $\eta = \mathbf{0}$, any continuous selection of local minimizers
   $z(\eta)$ of Problem (7) is Fréchet differentiable at $\eta = \mathbf{0}$ and satisfies the
   exact sensitivity identity
   $\frac{d}{ds}\big|_{s=0} \phi(\epsilon(\eta^{(k)}(s))) = \mu_k(\mathbf{0}) =
   -\lambda_k(\mathbf{0})$.
3. **Multiplier bounds and exact $\ell_1$-penalty optimality (`main_v2.tex:218-241`)**:
Geometric-series multiplier bound
   $|\mu_k(\mathbf{0})| \le \frac{\theta^{N-\kappa}-1}{\theta-1} L < \theta^{N-k}$ for
   $\theta \ge L + 1$, and strict local minimality of `exactOcpCost` via
   `PaperLib.Optimization.NonlinearProgramming.ExactPenalty` and `SecondOrder`.

## Main declarations

- `Papers.arxiv_2112_11611.mem_stateConstraintSet_of_isEqconsFeasible_zero`,
  `Papers.arxiv_2112_11611.timeBeforeExit_eq_maxTimeBeforeExit_of_isEqconsFeasible_zero`,
  `Papers.arxiv_2112_11611.lemma_dcoc_int`.
- `Papers.arxiv_2112_11611.extractEta`,
  `Papers.arxiv_2112_11611.exactOcpCost_eq_pen_add_eqconsCost`,
  `Papers.arxiv_2112_11611.exactOcpCost_affine_combination_le`.
- `Papers.arxiv_2112_11611.hasFDerivAt_zParam_of_ssosc_kkt`,
  `Papers.arxiv_2112_11611.hasDerivAt_phiCost_etaCoord_of_ssosc_kkt`.
- `Papers.arxiv_2112_11611.hasDerivWithinAt_phiCost_etaCoord`,
  `Papers.arxiv_2112_11611.sum_postExit_weights_eq_geom`,
  `Papers.arxiv_2112_11611.abs_lagrangeMultiplier_le_geom`,
  `Papers.arxiv_2112_11611.abs_lagrangeMultiplier_lt_pow`,
  `Papers.arxiv_2112_11611.isLocalMinOn_exactOcpCost_of_ssosc_kkt`,
  `Papers.arxiv_2112_11611.isStrictLocalMinOn_exactOcpCost_of_ssosc_kkt`.
-/

public section

open Set Filter Optimization
open scoped Topology BigOperators

namespace Papers.arxiv_2112_11611

variable {n_x n_u N : ℕ} {n_h : ℕ → ℕ}

/-! ### 1. Lemma 1: Feasibility at $\eta = \mathbf{0}$ Implies DCOC Global Optimality -/

/-- Any feasible solution $z = (u, \epsilon)$ to Problem (7) with $\eta = \mathbf{0}$ satisfies
$H_k(x_k) \le h_k$ (i.e., $x_k \in X(k)$) for all $k = 0, 1, \dots, \min(\kappa, N)$
(`main_v2.tex:193`). -/
theorem mem_stateConstraintSet_of_isEqconsFeasible_zero
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {κ : ℕ}
    {z : NLPDecision n_u N} (hz : IsEqconsFeasible f_d U H h M x₀ κ 0 z)
    {k : ℕ} (hkN : k ≤ N) (hkκ : k ≤ κ) :
    stateTrajectory f_d x₀ z.1 k ∈ stateConstraintSet H h k := by
  rw [mem_stateConstraintSet_iff]
  rw [isEqconsFeasible_iff] at hz
  intro j
  let kFin : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hkN⟩
  have hε0 : z.2 kFin = 0 := by
    simpa [kFin] using hz.2.2.2 kFin hkκ
  have hle := hz.2.2.1 kFin j
  simpa [kFin, hε0] using hle

/-- If $z = (u, \epsilon)$ is feasible for Problem (7) at $\eta = \mathbf{0}$ with
$\kappa = \kappa^*(x_0)$, then $\kappa(x_0, u) = \kappa^*(x_0)$ (`main_v2.tex:193-194`). -/
theorem timeBeforeExit_eq_maxTimeBeforeExit_of_isEqconsFeasible_zero
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {z : NLPDecision n_u N}
    (hz : IsEqconsFeasible f_d U H h M x₀ (maxTimeBeforeExit N f_d U H h x₀) 0 z) :
    timeBeforeExit f_d H h x₀ z.1 = maxTimeBeforeExit N f_d U H h x₀ := by
  have hκN : maxTimeBeforeExit N f_d U H h x₀ ≤ N :=
    maxTimeBeforeExit_le_horizon N f_d U H h x₀
  have hadm : IsAdmissibleControl U z.1 := by
    have hz' := hz
    rw [isEqconsFeasible_iff] at hz'
    exact hz'.1
  refine le_antisymm (timeBeforeExit_le_maxTimeBeforeExit f_d U H h x₀ hadm) ?_
  exact le_timeBeforeExit_of_forall_mem f_d H h x₀ z.1 hκN fun i hi ↦
    mem_stateConstraintSet_of_isEqconsFeasible_zero hz (Nat.le_trans hi hκN) hi

/-- **Lemma 1 (`main_v2.tex:189-194`)**: For $\eta = \mathbf{0}$, let
$z = (\{u_k\}_{k=0}^{N-1}, \{\epsilon_k\}_{k=0}^N)$ be a feasible solution to Problem (7). Then
$\{u_k\}_{k=0}^{N-1}$ is a global optimizer of the DCOC
problem (5). -/
theorem lemma_dcoc_int
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {z : NLPDecision n_u N}
    (hz : IsEqconsFeasible f_d U H h M x₀ (maxTimeBeforeExit N f_d U H h x₀) 0 z) :
    IsDCOCGlobalOptimizer f_d U H h x₀ z.1 := by
  have hadm : IsAdmissibleControl U z.1 := by
    have hz' := hz
    rw [isEqconsFeasible_iff] at hz'
    exact hz'.1
  exact (isDCOCGlobalOptimizer_iff_eq_maxTimeBeforeExit f_d U H h x₀ z.1).2
    ⟨hadm, timeBeforeExit_eq_maxTimeBeforeExit_of_isEqconsFeasible_zero hz⟩

/-! ### 2. Parameter Extraction and Exact-Penalty Convexity -/

/-- Parameter extraction map sending $z = (u, \epsilon)$ to
$\eta(z) = (\epsilon_0, \dots, \epsilon_\kappa) \in \mathbb{R}^{\kappa+1}$. -/
def extractEta {κ : ℕ} (hκ : κ ≤ N) (z : NLPDecision n_u N) : Fin (κ + 1) → ℝ :=
  fun k ↦ z.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩

theorem extractEta_def {κ : ℕ} (hκ : κ ≤ N) (z : NLPDecision n_u N) :
    extractEta hκ z =
      fun (k : Fin (κ + 1)) ↦
        z.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩ := by
  rfl

@[simp, grind =]
theorem extractEta_apply {κ : ℕ} (hκ : κ ≤ N) (z : NLPDecision n_u N) (k : Fin (κ + 1)) :
    extractEta hκ z k =
      z.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩ := by rfl

theorem isEqconsFeasible_extractEta_of_isExactOcpFeasible {κ : ℕ} (hκ : κ ≤ N)
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {z : NLPDecision n_u N}
    (hz : IsExactOcpFeasible f_d U H h M x₀ κ z) :
    IsEqconsFeasible f_d U H h M x₀ κ (extractEta hκ z) z := by
  rw [isExactOcpFeasible_iff] at hz
  rw [isEqconsFeasible_iff]
  exact ⟨hz.1, hz.2.1, hz.2.2, fun _ _ ↦ rfl⟩

theorem extractEta_eq_of_isEqconsFeasible {κ : ℕ} (hκ : κ ≤ N)
    {f_d : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {H : ∀ k, EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin (n_h k))}
    {h : ∀ k, EuclideanSpace ℝ (Fin (n_h k))}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {η : Fin (κ + 1) → ℝ}
    {z : NLPDecision n_u N} (hz : IsEqconsFeasible f_d U H h M x₀ κ η z) :
    extractEta hκ z = η := by
  rw [isEqconsFeasible_iff] at hz
  ext k
  exact hz.2.2.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩
    (Nat.le_of_lt_succ k.2)

theorem exactOcpCost_eq_pen_add_eqconsCost {κ : ℕ} (hκ : κ ≤ N) (θ : ℝ)
    (z : NLPDecision n_u N) :
    exactOcpCost κ θ z =
      (∑ k : Fin (κ + 1), θ ^ (N - (k : ℕ)) * |extractEta hκ z k|) + eqconsCost κ θ z := by
  rw [exactOcpCost_apply, eqconsCost_apply]
  congr 1
  refine Finset.sum_bij (fun (k : Fin (N + 1)) hk ↦
    (⟨(k : ℕ), Nat.lt_succ_of_le (Finset.mem_filter.1 hk).2⟩ : Fin (κ + 1))) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro _ _ _ _ heq
    exact Fin.ext (congr_arg (fun x : Fin (κ + 1) ↦ (x : ℕ)) heq)
  · intro j _
    refine ⟨⟨(j : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ j.2) hκ)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.2⟩, rfl⟩
  · intro _ _
    rfl

/-- Convexity of the exact-penalty objective `exactOcpCost κ θ` along affine combinations
$z_1 + r(z_2 - z_1) = (1 - r) z_1 + r z_2$ for $r \in [0, 1]$ and $\theta \ge 0$. -/
theorem exactOcpCost_affine_combination_le {κ : ℕ} {θ r : ℝ} (hθ : 0 ≤ θ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (z₁ z₂ : NLPDecision n_u N) :
    exactOcpCost κ θ (z₁ + r • (z₂ - z₁)) ≤
      (1 - r) * exactOcpCost κ θ z₁ + r * exactOcpCost κ θ z₂ := by
  have hcoord : ∀ k : Fin (N + 1),
      (z₁ + r • (z₂ - z₁)).2 k = (1 - r) * z₁.2 k + r * z₂.2 k := by
    intro k
    change z₁.2 k + r * (z₂.2 k - z₁.2 k) = (1 - r) * z₁.2 k + r * z₂.2 k
    ring
  rw [exactOcpCost_apply, exactOcpCost_apply, exactOcpCost_apply,
    phiCost_apply, phiCost_apply, phiCost_apply]
  have h1 :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ (k : ℕ) ≤ κ),
        θ ^ (N - (k : ℕ)) * |(z₁ + r • (z₂ - z₁)).2 k|) ≤
      (1 - r) * (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ (k : ℕ) ≤ κ),
        θ ^ (N - (k : ℕ)) * |z₁.2 k|) +
      r * (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ (k : ℕ) ≤ κ),
        θ ^ (N - (k : ℕ)) * |z₂.2 k|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hcoord k]
    have habs : |(1 - r) * z₁.2 k + r * z₂.2 k| ≤ (1 - r) * |z₁.2 k| + r * |z₂.2 k| := by
      calc
        |(1 - r) * z₁.2 k + r * z₂.2 k|
          ≤ |(1 - r) * z₁.2 k| + |r * z₂.2 k| := abs_add_le _ _
        _ = (1 - r) * |z₁.2 k| + r * |z₂.2 k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hr1), abs_of_nonneg hr0]
    have hmul := mul_le_mul_of_nonneg_left habs (pow_nonneg hθ (N - (k : ℕ)))
    linarith
  have h2 :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ κ < (k : ℕ)),
        θ ^ (N - (k : ℕ)) * (z₁ + r • (z₂ - z₁)).2 k) =
      (1 - r) * (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ κ < (k : ℕ)),
        θ ^ (N - (k : ℕ)) * z₁.2 k) +
      r * (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ κ < (k : ℕ)),
        θ ^ (N - (k : ℕ)) * z₂.2 k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoord k]
    ring
  linarith

/-! ### 3. Büskens–Maurer Parametric Sensitivity (Theorem 3 & Eq. (9)) -/

private lemma sum_active_eq_all {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιIneq] (Q : NonlinearProgram E ιEq ιIneq) (x : E)
    [Fintype {j : ιIneq // j ∈ Q.activeSet x}] (lam : ιIneq → ℝ)
    (v : ιIneq → StrongDual ℝ E) (hz : ∀ j, j ∉ Q.activeSet x → lam j = 0) :
    (∑ j : {j : ιIneq // j ∈ Q.activeSet x}, lam j.1 • v j.1) = ∑ j : ιIneq, lam j • v j := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j ↦ j ∈ Q.activeSet x)))]
  · refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩
    · intro j₁ _ j₂ _ h; exact Subtype.ext h
    · intro j hj; exact ⟨⟨j, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  · intro j _ hj
    rw [Finset.mem_filter] at hj
    rw [hz j (fun hm ↦ hj ⟨Finset.mem_univ _, hm⟩), zero_smul]

private lemma active_multipliers_zero_of_licq {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Finite ιIneq]
    (Q : NonlinearProgram E ιEq ιIneq) {x : E} [Fintype {j : ιIneq // j ∈ Q.activeSet x}]
    (hlicq : Q.HasLICQ x) (m₁ : ιEq → ℝ) (m₂ : {j : ιIneq // j ∈ Q.activeSet x} → ℝ)
    (hsum : (∑ i : ιEq, m₁ i • fderiv ℝ (Q.eqCon i) x) +
      (∑ j : {j : ιIneq // j ∈ Q.activeSet x}, m₂ j • fderiv ℝ (Q.ineqCon j.1) x) = 0) :
    m₁ = 0 ∧ m₂ = 0 := by
  classical
  have : Fintype ιIneq := Fintype.ofFinite ιIneq
  let lamFull : ιIneq → ℝ := fun j ↦ if hj : j ∈ Q.activeSet x then m₂ ⟨j, hj⟩ else 0
  have hzero : ∀ j, j ∉ Q.activeSet x → lamFull j = 0 := fun j hj ↦ by
    dsimp only [lamFull]
    exact dite_eq_right_iff.2 fun h ↦ absurd h hj
  have hsum' : (∑ i : ιEq, m₁ i • fderiv ℝ (Q.eqCon i) x) +
      (∑ j : ιIneq, lamFull j • fderiv ℝ (Q.ineqCon j) x) = 0 := by
    rw [← sum_active_eq_all Q x lamFull (fun j ↦ fderiv ℝ (Q.ineqCon j) x) hzero]
    convert hsum using 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hval : lamFull j.1 = m₂ j := by
      dsimp only [lamFull]
      split_ifs with h
      · rfl
      · exact absurd j.2 h
    rw [hval]
  obtain ⟨h1, h2⟩ := (Q.hasLICQ_iff_forall_sum_eq_zero x).1 hlicq m₁ lamFull hzero hsum'
  refine ⟨h1, funext fun j ↦ ?_⟩
  have h2j := congr_fun h2 j.1
  have hval : lamFull j.1 = m₂ j := by
    dsimp only [lamFull]
    split_ifs with h
    · rfl
    · exact absurd j.2 h
  rwa [hval] at h2j

private lemma fderiv_eqCon_shift_general {E ιEqH ιIneqH : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : ℕ}
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : Fin (κ + 1) → E → ℝ)
    (η : Fin (κ + 1) → ℝ) (i : ιEqH ⊕ Fin (κ + 1)) (w : E) :
    fderiv ℝ ((P.combine (fun k z ↦ hPen k z - η k) Empty.elim).eqCon i) w =
      fderiv ℝ ((P.combine hPen Empty.elim).eqCon i) w := by
  cases i with
  | inl iH =>
      simp only [NonlinearProgram.combine_eqCon, Sum.elim_inl]
  | inr k =>
      simp only [NonlinearProgram.combine_eqCon, Sum.elim_inr]
      exact fderiv_sub_const (η k)

private lemma tendsto_multipliers_rhs_pert {E ιEqH ιIneqH : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEqH] [Fintype ιIneqH] {κ : ℕ}
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : Fin (κ + 1) → E → ℝ)
    {z₀ : E} {μ₀ : ιEqH ⊕ Fin (κ + 1) → ℝ} {lam₀ : ιIneqH ⊕ Empty → ℝ}
    (hf : ContDiffAt ℝ 2 (P.combine hPen Empty.elim).obj z₀)
    (hEq : ∀ i, ContDiffAt ℝ 2 ((P.combine hPen Empty.elim).eqCon i) z₀)
    (hIneq : ∀ j, ContDiffAt ℝ 2 ((P.combine hPen Empty.elim).ineqCon j) z₀)
    (hlicq : (P.combine hPen Empty.elim).HasLICQ z₀)
    (hkkt : (P.combine hPen Empty.elim).IsKKTPoint z₀ μ₀ lam₀)
    {zParam : (Fin (κ + 1) → ℝ) → E}
    {μ' : (Fin (κ + 1) → ℝ) → ιEqH ⊕ Fin (κ + 1) → ℝ}
    {lam' : (Fin (κ + 1) → ℝ) → ιIneqH ⊕ Empty → ℝ}
    (hz_tend : Tendsto zParam (𝓝 0) (𝓝 z₀))
    (hkkt_pert : ∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ),
      (P.combine (fun k z ↦ hPen k z - η k) Empty.elim).IsKKTPoint
        (zParam η) (μ' η) (lam' η)) :
    Tendsto μ' (𝓝 0) (𝓝 μ₀) ∧ Tendsto lam' (𝓝 0) (𝓝 lam₀) := by
  classical
  let Q := P.combine hPen Empty.elim
  let ιEq := ιEqH ⊕ Fin (κ + 1)
  let ιIneq := ιIneqH ⊕ Empty
  let A := {j : ιIneq // j ∈ Q.activeSet z₀}
  let M := (ιEq → ℝ) × (A → ℝ)
  let T : E → M →ₗ[ℝ] StrongDual ℝ E := fun z ↦
    ((∑ i : ιEq, (LinearMap.proj i).smulRight (fderiv ℝ (Q.eqCon i) z)).comp
      (LinearMap.fst ℝ (ιEq → ℝ) (A → ℝ))) +
    ((∑ j : A, (LinearMap.proj j).smulRight (fderiv ℝ (Q.ineqCon j.1) z)).comp
      (LinearMap.snd ℝ (ιEq → ℝ) (A → ℝ)))
  have hT_apply : ∀ (z : E) (m : M), T z m =
      (∑ i : ιEq, m.1 i • fderiv ℝ (Q.eqCon i) z) +
      (∑ j : A, m.2 j • fderiv ℝ (Q.ineqCon j.1) z) := fun z m ↦ by ext v; simp [T]; rfl
  have hinj : Function.Injective (T z₀) :=
    LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun ⟨m₁, m₂⟩ hm ↦ by
      rw [LinearMap.mem_ker, hT_apply] at hm
      obtain ⟨h1, h2⟩ := active_multipliers_zero_of_licq Q hlicq m₁ m₂ hm
      exact Prod.ext h1 h2)
  obtain ⟨K, hKpos, hK⟩ :=
    LinearMap.exists_antilipschitzWith (T z₀) ((LinearMap.ker_eq_bot (f := T z₀)).2 hinj)
  have hKR : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.2 hKpos
  have hEqDeriv : ∀ i, ContinuousAt (fderiv ℝ (Q.eqCon i)) z₀ :=
    fun i ↦ (hEq i).continuousAt_fderiv (by norm_num)
  have hIneqDeriv : ∀ j, ContinuousAt (fderiv ℝ (Q.ineqCon j)) z₀ :=
    fun j ↦ (hIneq j).continuousAt_fderiv (by norm_num)
  have hIneqCont : ∀ j, ContinuousAt (Q.ineqCon j) z₀ := fun j ↦ (hIneq j).continuousAt
  let err : E → ℝ := fun z ↦
    (∑ i : ιEq, ‖fderiv ℝ (Q.eqCon i) z - fderiv ℝ (Q.eqCon i) z₀‖) +
      (∑ j : A, ‖fderiv ℝ (Q.ineqCon j.1) z - fderiv ℝ (Q.ineqCon j.1) z₀‖)
  have herr_tend : Tendsto err (𝓝 z₀) (𝓝 0) := by
    have h1 : Tendsto (fun z ↦ ∑ i : ιEq, ‖fderiv ℝ (Q.eqCon i) z - fderiv ℝ (Q.eqCon i) z₀‖)
        (𝓝 z₀) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun (i : ιEq) _ ↦
        ((hEqDeriv i).tendsto.sub (tendsto_const_nhds (x := fderiv ℝ (Q.eqCon i) z₀))).norm
    have h2 : Tendsto (fun z ↦ ∑ j : A, ‖fderiv ℝ (Q.ineqCon j.1) z - fderiv ℝ (Q.ineqCon j.1) z₀‖)
        (𝓝 z₀) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun (j : A) _ ↦
        ((hIneqDeriv j.1).tendsto.sub (tendsto_const_nhds (x := fderiv ℝ (Q.ineqCon j.1) z₀))).norm
    simpa using h1.add h2
  have hdiff_le : ∀ (z : E) (m : M), ‖T z m - T z₀ m‖ ≤ err z * ‖m‖ := fun z m ↦ by
    have hrew : T z m - T z₀ m =
        (∑ i : ιEq, m.1 i • (fderiv ℝ (Q.eqCon i) z - fderiv ℝ (Q.eqCon i) z₀)) +
        (∑ j : A, m.2 j • (fderiv ℝ (Q.ineqCon j.1) z - fderiv ℝ (Q.ineqCon j.1) z₀)) := by
      simp only [hT_apply, smul_sub, Finset.sum_sub_distrib]; abel
    rw [hrew]; refine (norm_add_le _ _).trans ?_
    have hb1 : ‖∑ i : ιEq, m.1 i • (fderiv ℝ (Q.eqCon i) z - fderiv ℝ (Q.eqCon i) z₀)‖ ≤
        (∑ i : ιEq, ‖fderiv ℝ (Q.eqCon i) z - fderiv ℝ (Q.eqCon i) z₀‖) * ‖m‖ := by
      rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm m.1 i).trans (le_max_left ‖m.1‖ ‖m.2‖)) (norm_nonneg _)
    have hb2 : ‖∑ j : A, m.2 j • (fderiv ℝ (Q.ineqCon j.1) z - fderiv ℝ (Q.ineqCon j.1) z₀)‖ ≤
        (∑ j : A, ‖fderiv ℝ (Q.ineqCon j.1) z - fderiv ℝ (Q.ineqCon j.1) z₀‖) * ‖m‖ := by
      rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm m.2 j).trans (le_max_right ‖m.1‖ ‖m.2‖)) (norm_nonneg _)
    linarith [hb1, hb2]
  let m₀ : M := (μ₀, fun j : A ↦ lam₀ j.1)
  let m : (Fin (κ + 1) → ℝ) → M := fun η ↦ (μ' η, fun j : A ↦ lam' η j.1)
  have hTz₀_m₀ : T z₀ m₀ = fderiv ℝ Q.obj z₀ := by
    have hst := hkkt.stationarity; rw [sub_sub] at hst
    have hs := sum_active_eq_all Q z₀ lam₀ (fun j ↦ fderiv ℝ (Q.ineqCon j) z₀)
      fun j hj ↦ hkkt.lam_eq_zero_of_not_mem_activeSet hj
    rw [hT_apply, hs]; exact (sub_eq_zero.1 hst).symm
  have hTz_m₀ : Tendsto (fun η ↦ T (zParam η) m₀) (𝓝 0) (𝓝 (fderiv ℝ Q.obj z₀)) := by
    rw [← hTz₀_m₀, hT_apply]
    have hsum_t := (tendsto_finsetSum Finset.univ fun (i : ιEq) _ ↦
        (((hEqDeriv i).tendsto.comp hz_tend).const_smul (m₀.1 i))).add
      (tendsto_finsetSum Finset.univ fun (j : A) _ ↦
        (((hIneqDeriv j.1).tendsto.comp hz_tend).const_smul (m₀.2 j)))
    exact hsum_t.congr fun η ↦ (hT_apply (zParam η) m₀).symm
  have hsub_ev : ∀ᶠ η in 𝓝 0, Q.activeSet (zParam η) ⊆ Q.activeSet z₀ :=
    hz_tend.eventually (Q.eventually_activeSet_subset hIneqCont)
  have hinact_zero : ∀ᶠ η in 𝓝 0, ∀ j, j ∉ Q.activeSet z₀ → lam' η j = 0 := by
    filter_upwards [hsub_ev, hkkt_pert] with η hsub hk j hj
    exact hk.lam_eq_zero_of_not_mem_activeSet fun hm ↦ hj (hsub (by
      simpa only [Q, NonlinearProgram.mem_activeSet_iff,
        NonlinearProgram.combine_ineqCon] using hm))
  have hTz_mu : ∀ᶠ η in 𝓝 0, T (zParam η) (m η) = fderiv ℝ Q.obj (zParam η) := by
    filter_upwards [hinact_zero, hkkt_pert] with η hz hk
    have hst := hk.stationarity; rw [sub_sub] at hst
    have hst' : fderiv ℝ Q.obj (zParam η) -
        ((∑ i : ιEq, μ' η i • fderiv ℝ (Q.eqCon i) (zParam η)) +
          ∑ j : ιIneq, lam' η j • fderiv ℝ (Q.ineqCon j) (zParam η)) = 0 := by
      have hobj_eq : (P.combine (fun k z ↦ hPen k z - η k) Empty.elim).obj = Q.obj := by
        simp only [Q, NonlinearProgram.combine_obj]
      have hineq_eq : (P.combine (fun k z ↦ hPen k z - η k) Empty.elim).ineqCon = Q.ineqCon := by
        simp only [Q, NonlinearProgram.combine_ineqCon]
      have heq_sum :
          (∑ i : ιEq, μ' η i • fderiv ℝ
            ((P.combine (fun k z ↦ hPen k z - η k) Empty.elim).eqCon i) (zParam η)) =
          ∑ i : ιEq, μ' η i • fderiv ℝ (Q.eqCon i) (zParam η) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [fderiv_eqCon_shift_general P hPen η i (zParam η)]
      rw [hobj_eq, hineq_eq, heq_sum] at hst
      exact hst
    have hs := sum_active_eq_all Q z₀ (lam' η) (fun j ↦ fderiv ℝ (Q.ineqCon j) (zParam η)) hz
    rw [hT_apply, hs]; exact (sub_eq_zero.1 hst').symm
  have hobj_deriv : Tendsto (fun η ↦ fderiv ℝ Q.obj (zParam η)) (𝓝 0) (𝓝 (fderiv ℝ Q.obj z₀)) :=
    (hf.continuousAt_fderiv (by norm_num)).tendsto.comp hz_tend
  have hres_tend : Tendsto (fun η ↦ ‖T (zParam η) (m η - m₀)‖) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun η ↦ ‖fderiv ℝ Q.obj (zParam η) - T (zParam η) m₀‖) (𝓝 0) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hobj_deriv.sub hTz_m₀).norm
    exact h1.congr' (by filter_upwards [hTz_mu] with η hη; rw [map_sub, hη])
  have herr_small : ∀ᶠ η in 𝓝 0, err (zParam η) ≤ (2 * (K : ℝ))⁻¹ :=
    (herr_tend.comp hz_tend).eventually (Iic_mem_nhds (inv_pos.2 (by positivity)))
  have hnorm_bound : ∀ᶠ η in 𝓝 0, ‖m η - m₀‖ ≤ 2 * (K : ℝ) * ‖T (zParam η) (m η - m₀)‖ := by
    filter_upwards [herr_small] with η herr
    let d := m η - m₀
    have hanti : (K : ℝ)⁻¹ * ‖d‖ ≤ ‖T z₀ d‖ := by
      have hd := hK.le_mul_dist d 0
      rw [dist_zero_right, map_zero, dist_zero_right] at hd
      exact (inv_mul_le_iff₀ hKR).2 hd
    have htri : ‖T z₀ d‖ ≤ ‖T (zParam η) d‖ + ‖T (zParam η) d - T z₀ d‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (T (zParam η) d) (T (zParam η) d - T z₀ d)
    have hd_err : ‖T (zParam η) d - T z₀ d‖ ≤ (2 * (K : ℝ))⁻¹ * ‖d‖ :=
      (hdiff_le (zParam η) d).trans (mul_le_mul_of_nonneg_right herr (norm_nonneg d))
    have hhalf : (2 * (K : ℝ))⁻¹ * ‖d‖ ≤ ‖T (zParam η) d‖ := by
      have hk_id : (K : ℝ)⁻¹ - (2 * (K : ℝ))⁻¹ = (2 * (K : ℝ))⁻¹ := by
        field_simp [hKR.ne']; ring
      nlinarith [hanti, htri, hd_err, hk_id, norm_nonneg d]
    have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
    have h2K : (2 * (K : ℝ)) * ((2 * (K : ℝ))⁻¹ * ‖d‖) = ‖d‖ := by field_simp [hKR.ne']
    linarith [hmul, h2K]
  have hm_tend : Tendsto m (𝓝 0) (𝓝 m₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_bound ?_
    simpa only [mul_zero] using hres_tend.const_mul (2 * (K : ℝ))
  refine ⟨continuous_fst.continuousAt.tendsto.comp hm_tend, tendsto_pi_nhds.2 fun j ↦ ?_⟩
  by_cases hj : j ∈ Q.activeSet z₀
  · exact ((continuous_apply (⟨j, hj⟩ : A)).comp continuous_snd).continuousAt.tendsto.comp hm_tend
  · rw [hkkt.lam_eq_zero_of_not_mem_activeSet hj]
    exact tendsto_const_nhds.congr' (hinact_zero.mono fun η hη ↦ (hη j hj).symm)

/-- **Büskens–Maurer Parametric Sensitivity (Theorem 3, `main_v2.tex:218-222`)**:
Under $C^2$ regularity, KKT stationarity, strict complementarity, LICQ, and SSOSC for
$Q = P.\mathrm{combine}\ h_{\mathrm{pen}}\ \mathrm{Empty.elim}$ at $z_0 = z(\mathbf{0})$, if
$\eta \mapsto z(\eta)$ is continuous at $\mathbf{0}$ and eventually a local minimizer of the
$\eta$-shifted equality-constrained program $P.\mathrm{combine}\ (h_{\mathrm{pen}} - \eta)\
\mathrm{Empty.elim}$, then $z(\eta)$ is Fréchet differentiable at $\eta = \mathbf{0}$ with
explicit KKT-inverse derivative. -/
theorem hasFDerivAt_zParam_of_ssosc_kkt {E ιEqH ιIneqH : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ιEqH] [Fintype ιIneqH] {κ : ℕ}
    (P : NonlinearProgram E ιEqH ιIneqH) (hPen : Fin (κ + 1) → E → ℝ)
    {z₀ : E} {μ₀ : ιEqH ⊕ Fin (κ + 1) → ℝ} {lam₀ : ιIneqH ⊕ Empty → ℝ}
    (hf : ContDiffAt ℝ 2 (P.combine hPen Empty.elim).obj z₀)
    (hEq : ∀ i, ContDiffAt ℝ 2 ((P.combine hPen Empty.elim).eqCon i) z₀)
    (hIneq : ∀ j, ContDiffAt ℝ 2 ((P.combine hPen Empty.elim).ineqCon j) z₀)
    (hkkt : (P.combine hPen Empty.elim).IsKKTPoint z₀ μ₀ lam₀)
    (hstrict : (P.combine hPen Empty.elim).HasStrictComplementarity z₀ lam₀)
    (hlicq : (P.combine hPen Empty.elim).HasLICQ z₀)
    (hssosc : (P.combine hPen Empty.elim).HasSSOSC z₀ μ₀ lam₀)
    {zParam : (Fin (κ + 1) → ℝ) → E}
    (hz₀ : zParam 0 = z₀)
    (hz_cont : ContinuousAt zParam 0)
    (hz_loc : ∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ),
      let Qη := P.combine (fun k z ↦ hPen k z - η k) Empty.elim
      Qη.IsFeasible (zParam η) ∧ IsLocalMinOn Qη.obj Qη.feasibleSet (zParam η)) :
    let Q := P.combine hPen Empty.elim
    let rhsMap : (Fin (κ + 1) → ℝ) →L[ℝ]
        StrongDual ℝ E × (ιEqH ⊕ Fin (κ + 1) → ℝ) ×
          ({j : ιIneqH ⊕ Empty // j ∈ Q.activeSet z₀} → ℝ) :=
      (ContinuousLinearMap.inr ℝ (StrongDual ℝ E)
        ((ιEqH ⊕ Fin (κ + 1) → ℝ) × ({j : ιIneqH ⊕ Empty // j ∈ Q.activeSet z₀} → ℝ))).comp
        ((ContinuousLinearMap.inl ℝ (ιEqH ⊕ Fin (κ + 1) → ℝ)
          ({j : ιIneqH ⊕ Empty // j ∈ Q.activeSet z₀} → ℝ)).comp
          (ContinuousLinearMap.pi fun i : ιEqH ⊕ Fin (κ + 1) ↦
            match i with
            | Sum.inl _ => (0 : (Fin (κ + 1) → ℝ) →L[ℝ] ℝ)
            | Sum.inr k => ContinuousLinearMap.proj k))
    HasFDerivAt zParam
      ((ContinuousLinearMap.fst ℝ E
        ((ιEqH ⊕ Fin (κ + 1) → ℝ) × ({j : ιIneqH ⊕ Empty // j ∈ Q.activeSet z₀} → ℝ))).comp
        ((Q.activeKKTEquiv hlicq hssosc).symm.toContinuousLinearMap.comp rhsMap)) 0 := by
  classical
  let Q := P.combine hPen Empty.elim
  let ιEq := ιEqH ⊕ Fin (κ + 1)
  let ιIneq := ιIneqH ⊕ Empty
  let A := {j : ιIneq // j ∈ Q.activeSet z₀}
  let Z := E × (ιEq → ℝ) × (A → ℝ)
  let W := StrongDual ℝ E × (ιEq → ℝ) × (A → ℝ)
  let rhsMap : (Fin (κ + 1) → ℝ) →L[ℝ] W :=
    (ContinuousLinearMap.inr ℝ (StrongDual ℝ E) ((ιEq → ℝ) × (A → ℝ))).comp
      ((ContinuousLinearMap.inl ℝ (ιEq → ℝ) (A → ℝ)).comp
        (ContinuousLinearMap.pi fun i : ιEq ↦
          match i with
          | Sum.inl _ => (0 : (Fin (κ + 1) → ℝ) →L[ℝ] ℝ)
          | Sum.inr k => ContinuousLinearMap.proj k))
  have hz_tend : Tendsto zParam (𝓝 0) (𝓝 z₀) := by
    simpa only [hz₀] using hz_cont.tendsto
  have hlicq_ev : ∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ), Q.HasLICQ (zParam η) :=
    hz_tend.eventually (hlicq.eventually_of_contDiffAt
      (fun i ↦ (hEq i).of_le (by norm_num)) (fun j ↦ (hIneq j).of_le (by norm_num)))
  have hf1 : ContDiffAt ℝ 1 Q.obj z₀ := hf.of_le (by norm_num)
  have hf_ev : ∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ), DifferentiableAt ℝ Q.obj (zParam η) :=
    hz_tend.eventually ((hf1.eventually (by simp)).mono fun w hw ↦
      hw.differentiableAt (by norm_num))
  have hEq_ev : ∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ), ∀ i, ContDiffAt ℝ 1 (Q.eqCon i) (zParam η) :=
    Filter.eventually_all.2 fun i ↦ by
      have hi1 : ContDiffAt ℝ 1 (Q.eqCon i) z₀ := (hEq i).of_le (by norm_num)
      exact hz_tend.eventually (hi1.eventually (by simp))
  have hIneq_ev : ∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ), ∀ j, ContDiffAt ℝ 1 (Q.ineqCon j) (zParam η) :=
    Filter.eventually_all.2 fun j ↦ by
      have hj1 : ContDiffAt ℝ 1 (Q.ineqCon j) z₀ := (hIneq j).of_le (by norm_num)
      exact hz_tend.eventually (hj1.eventually (by simp))
  have hkkt_ex : ∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ),
      ∃ μ lam, (P.combine (fun k z ↦ hPen k z - η k) Empty.elim).IsKKTPoint (zParam η) μ lam := by
    filter_upwards [hz_loc, hlicq_ev, hf_ev, hEq_ev, hIneq_ev] with η hloc hlicqη hfη hEqη hIneqη
    let Qη := P.combine (fun k z ↦ hPen k z - η k) Empty.elim
    have hlicq_Qη : Qη.HasLICQ (zParam η) := by
      rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero] at hlicqη ⊢
      intro μ lam hzero hsum
      have hzero' : ∀ j, j ∉ Q.activeSet (zParam η) → lam j = 0 := fun j hj ↦
        hzero j fun hm ↦ hj (by
          simpa only [Qη, Q, NonlinearProgram.mem_activeSet_iff,
            NonlinearProgram.combine_ineqCon] using hm)
      have hsum' : (∑ i, μ i • fderiv ℝ (Q.eqCon i) (zParam η)) +
          (∑ j, lam j • fderiv ℝ (Q.ineqCon j) (zParam η)) = 0 := by
        have h1 : (∑ i, μ i • fderiv ℝ (Qη.eqCon i) (zParam η)) =
            ∑ i, μ i • fderiv ℝ (Q.eqCon i) (zParam η) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [fderiv_eqCon_shift_general P hPen η i (zParam η)]
        have h2 : Qη.ineqCon = Q.ineqCon := by
          simp only [Qη, Q, NonlinearProgram.combine_ineqCon]
        rw [h1, h2] at hsum
        exact hsum
      exact hlicqη μ lam hzero' hsum'
    have hEq_Qη : ∀ i, ContDiffAt ℝ 1 (Qη.eqCon i) (zParam η) := fun i ↦ by
      cases i with
      | inl iH =>
          have h1 : Qη.eqCon (Sum.inl iH) = Q.eqCon (Sum.inl iH) := by
            simp only [Qη, Q, NonlinearProgram.combine_eqCon, Sum.elim_inl]
          rw [h1]; exact hEqη (Sum.inl iH)
      | inr k =>
          have h1 : Qη.eqCon (Sum.inr k) = fun w ↦ Q.eqCon (Sum.inr k) w - η k := by
            ext w; simp only [Qη, Q, NonlinearProgram.combine_eqCon, Sum.elim_inr]
          rw [h1]; exact (hEqη (Sum.inr k)).sub contDiffAt_const
    have hf_Qη : DifferentiableAt ℝ Qη.obj (zParam η) := by
      have h1 : Qη.obj = Q.obj := by simp only [Qη, Q, NonlinearProgram.combine_obj]
      rw [h1]; exact hfη
    have hIneq_Qη : ∀ j, ContDiffAt ℝ 1 (Qη.ineqCon j) (zParam η) := fun j ↦ by
      have h1 : Qη.ineqCon = Q.ineqCon := by simp only [Qη, Q, NonlinearProgram.combine_ineqCon]
      rw [h1]; exact hIneqη j
    exact Qη.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      hloc.1 hloc.2 hf_Qη hEq_Qη hIneq_Qη hlicq_Qη
  let μ' : (Fin (κ + 1) → ℝ) → ιEq → ℝ := fun η ↦
    if h : ∃ μ lam, (P.combine (fun k z ↦ hPen k z - η k) Empty.elim).IsKKTPoint (zParam η) μ lam
    then h.choose else μ₀
  let lam' : (Fin (κ + 1) → ℝ) → ιIneq → ℝ := fun η ↦
    if h : ∃ μ lam, (P.combine (fun k z ↦ hPen k z - η k) Empty.elim).IsKKTPoint (zParam η) μ lam
    then h.choose_spec.choose else lam₀
  have hkkt_pert : ∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ),
      (P.combine (fun k z ↦ hPen k z - η k) Empty.elim).IsKKTPoint
        (zParam η) (μ' η) (lam' η) := by
    filter_upwards [hkkt_ex] with η h
    have hμeq : μ' η = h.choose := by dsimp only [μ']; split_ifs; rfl
    have hlameq : lam' η = h.choose_spec.choose := by dsimp only [lam']; split_ifs; rfl
    rw [hμeq, hlameq]
    exact h.choose_spec.choose_spec
  obtain ⟨hμ_tend, hlam_tend⟩ := tendsto_multipliers_rhs_pert P hPen hf hEq hIneq hlicq hkkt
    hz_tend hkkt_pert
  have hsub_ev : ∀ᶠ η in 𝓝 0, Q.activeSet (zParam η) ⊆ Q.activeSet z₀ :=
    hz_tend.eventually (Q.eventually_activeSet_subset fun j ↦ (hIneq j).continuousAt)
  have hact_eq : ∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ), Q.activeSet (zParam η) = Q.activeSet z₀ := by
    have hsup : ∀ᶠ η in 𝓝 0, ∀ j : ιIneq, j ∈ Q.activeSet z₀ → j ∈ Q.activeSet (zParam η) :=
      Filter.eventually_all.2 fun j ↦ by
        by_cases hj : j ∈ Q.activeSet z₀
        · have hpos : ∀ᶠ η in 𝓝 0, 0 < lam' η j :=
            (tendsto_pi_nhds.1 hlam_tend j).eventually (Ioi_mem_nhds (hstrict.pos hj))
          filter_upwards [hpos, hkkt_pert] with η hlu hk _
          have hcs : lam' η j * Q.ineqCon j (zParam η) = 0 := by
            have h1 := hk.compl_slackness j
            simpa only [Q, NonlinearProgram.combine_ineqCon] using h1
          exact Q.mem_activeSet_iff.2 ((mul_eq_zero.1 hcs).resolve_left hlu.ne')
        · exact Eventually.of_forall fun _ hm ↦ absurd hm hj
    filter_upwards [hsub_ev, hsup] with η h₁ h₂
    exact Set.Subset.antisymm h₁ fun j hj ↦ h₂ j hj
  let y₀ : Z := (z₀, μ₀, fun j : A ↦ lam₀ j.1)
  let y : (Fin (κ + 1) → ℝ) → Z := fun η ↦ (zParam η, μ' η, fun j : A ↦ lam' η j.1)
  have hy_tend : Tendsto y (𝓝 0) (𝓝 y₀) :=
    hz_tend.prodMk_nhds (hμ_tend.prodMk_nhds (tendsto_pi_nhds.2 fun j ↦
      (tendsto_pi_nhds.1 hlam_tend j.1)))
  have hmap_ev : ∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ), Q.activeKKTMap z₀ (y η) = rhsMap η := by
    filter_upwards [hkkt_pert, hact_eq] with η hk hact
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Q.activeKKTMap_apply]
      have hst := hk.stationarity
      have hst' : fderiv ℝ Q.obj (zParam η) -
          (∑ i : ιEq, μ' η i • fderiv ℝ (Q.eqCon i) (zParam η)) -
          (∑ j : ιIneq, lam' η j • fderiv ℝ (Q.ineqCon j) (zParam η)) = 0 := by
        have hobj_eq : (P.combine (fun k z ↦ hPen k z - η k) Empty.elim).obj = Q.obj := by
          simp only [Q, NonlinearProgram.combine_obj]
        have hineq_eq : (P.combine (fun k z ↦ hPen k z - η k) Empty.elim).ineqCon = Q.ineqCon := by
          simp only [Q, NonlinearProgram.combine_ineqCon]
        have heq_sum :
            (∑ i : ιEq, μ' η i • fderiv ℝ
              ((P.combine (fun k z ↦ hPen k z - η k) Empty.elim).eqCon i) (zParam η)) =
            ∑ i : ιEq, μ' η i • fderiv ℝ (Q.eqCon i) (zParam η) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [fderiv_eqCon_shift_general P hPen η i (zParam η)]
        rw [hobj_eq, hineq_eq, heq_sum] at hst
        exact hst
      have hzero : ∀ j, j ∉ Q.activeSet z₀ → lam' η j = 0 := fun j hj ↦
        hk.lam_eq_zero_of_not_mem_activeSet fun hm ↦ hj (by
          have h1 : j ∈ Q.activeSet (zParam η) := by
            simpa only [Q, NonlinearProgram.mem_activeSet_iff,
              NonlinearProgram.combine_ineqCon] using hm
          rwa [hact] at h1)
      have hs := sum_active_eq_all Q z₀ (lam' η) (fun j ↦ fderiv ℝ (Q.ineqCon j) (zParam η)) hzero
      simp only [y, finsum_eq_sum_of_fintype, hs]
      exact hst'
    · ext i
      cases i with
      | inl iH =>
          have h0 := hk.1.1 (Sum.inl iH)
          simpa [Q, Q.activeKKTMap_apply, y, rhsMap, NonlinearProgram.combine_eqCon] using h0
      | inr k =>
          have h0 := hk.1.1 (Sum.inr k)
          have hsub : hPen k (zParam η) - η k = 0 := by
            simpa only [NonlinearProgram.combine_eqCon, Sum.elim_inr] using h0
          simpa [Q, Q.activeKKTMap_apply, y, rhsMap, NonlinearProgram.combine_eqCon] using
            sub_eq_zero.1 hsub
    · ext j
      have hj : j.1 ∈ Q.activeSet (zParam η) := hact.symm ▸ j.2
      simpa [Q.activeKKTMap_apply, y, rhsMap] using Q.mem_activeSet_iff.1 hj
  have hFderiv := Q.hasFDerivAt_activeKKTMap_equiv hf hEq hIneq hlicq hkkt hssosc
  let Eeq := Q.activeKKTEquiv hlicq hssosc
  have hmap0 : Q.activeKKTMap z₀ y₀ = 0 := Q.activeKKTMap_eq_zero_of_isKKTPoint hkkt
  have hlo_y : (fun η ↦ rhsMap η - Eeq (y η - y₀)) =o[𝓝 0] (fun η ↦ y η - y₀) := by
    have h1 := hFderiv.isLittleO.comp_tendsto hy_tend
    refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hmap_ev] with η hη
    change Q.activeKKTMap z₀ (y η) - Q.activeKKTMap z₀ y₀ - Eeq (y η - y₀) =
      rhsMap η - Eeq (y η - y₀)
    rw [hη, hmap0, sub_zero]
  have hlo_inv : (fun η ↦ y η - y₀ - Eeq.symm (rhsMap η)) =o[𝓝 0] (fun η ↦ y η - y₀) := by
    have h2 := Eeq.symm.toContinuousLinearMap.isBigO_comp (f := fun η ↦ rhsMap η - Eeq (y η - y₀))
      (l := 𝓝 0)
    have h3 : (fun η ↦ Eeq.symm (rhsMap η) - (y η - y₀)) =o[𝓝 0] (fun η ↦ y η - y₀) := by
      refine (h2.trans_isLittleO hlo_y).congr' (Eventually.of_forall fun η ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      simp only [ContinuousLinearEquiv.coe_coe, map_sub,
        ContinuousLinearEquiv.symm_apply_apply]
    simpa only [neg_sub] using h3.neg_left
  have hbigO : (fun η ↦ y η - y₀) =O[𝓝 0] (fun η ↦ η) := by
    have hhalf : ∀ᶠ η in 𝓝 0, ‖y η - y₀ - Eeq.symm (rhsMap η)‖ ≤ (1 / 2 : ℝ) * ‖y η - y₀‖ :=
      hlo_inv.bound (by norm_num)
    refine Asymptotics.IsBigO.of_bound (2 * ‖Eeq.symm.toContinuousLinearMap.comp rhsMap‖) ?_
    filter_upwards [hhalf] with η hη
    have htri : ‖y η - y₀‖ ≤ ‖Eeq.symm (rhsMap η)‖ + ‖y η - y₀ - Eeq.symm (rhsMap η)‖ := by
      simpa only [add_sub_cancel] using norm_add_le (Eeq.symm (rhsMap η))
        (y η - y₀ - Eeq.symm (rhsMap η))
    have hlin : ‖Eeq.symm (rhsMap η)‖ ≤ ‖Eeq.symm.toContinuousLinearMap.comp rhsMap‖ * ‖η‖ :=
      (Eeq.symm.toContinuousLinearMap.comp rhsMap).le_opNorm η
    linarith
  have hy_fderiv : HasFDerivAt y (Eeq.symm.toContinuousLinearMap.comp rhsMap) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hcomp := hlo_inv.trans_isBigO hbigO
    refine hcomp.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hkkt_pert] with η _
    have hy0_eq : y 0 = y₀ := by
      refine Prod.ext hz₀ ?_
      have huniq : μ' 0 = μ₀ ∧ lam' 0 = lam₀ := by
        have hk0 : Q.IsKKTPoint z₀ (μ' 0) (lam' 0) := by
          have hk0' := hkkt_pert.self_of_nhds
          have hQeq : Q = P.combine (fun k z ↦ hPen k z - (0 : Fin (κ + 1) → ℝ) k) Empty.elim := by
            simp only [Q, NonlinearProgram.combine_def, Pi.zero_apply, sub_zero]
          rw [hQeq, ← hz₀]
          exact hk0'
        exact hk0.unique_multipliers_of_hasLICQ hlicq hkkt
      exact Prod.ext huniq.1 (funext fun j ↦ congr_fun huniq.2 j.1)
    simp only [zero_add, hy0_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  exact ((ContinuousLinearMap.fst ℝ E ((ιEq → ℝ) × (A → ℝ))).hasFDerivAt.comp 0 hy_fderiv)

/-- **Sensitivity Equation (9) (`main_v2.tex:219-222`)**:
Under the hypotheses of `hasFDerivAt_zParam_of_ssosc_kkt`, for every pre-exit index
$k \in \{0, \dots, \kappa\}$, the directional derivative of the post-exit objective
$\phi(\epsilon(\eta^{(k)}(s)))$ at $s = 0$ equals the equality-constraint multiplier
$\mu_0(\mathrm{inr}\ k) = -\lambda_k(\mathbf{0})$. -/
theorem hasDerivAt_phiCost_etaCoord_of_ssosc_kkt {ιEqH ιIneqH : Type*}
    [Fintype ιEqH] [Fintype ιIneqH] {κ : ℕ} (hκ : κ ≤ N) {θ : ℝ}
    (P : NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH)
    (hPobj : P.obj = eqconsCost κ θ)
    {z₀ : NLPDecision n_u N}
    {μ₀ : ιEqH ⊕ Fin (κ + 1) → ℝ} {lam₀ : ιIneqH ⊕ Empty → ℝ}
    (hf : ContDiffAt ℝ 2
      (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        Empty.elim).obj z₀)
    (hEq : ∀ i, ContDiffAt ℝ 2
      ((P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        Empty.elim).eqCon i) z₀)
    (hIneq : ∀ j, ContDiffAt ℝ 2
      ((P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        Empty.elim).ineqCon j) z₀)
    (hkkt : (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        Empty.elim).IsKKTPoint z₀ μ₀ lam₀)
    (hstrict : (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        Empty.elim).HasStrictComplementarity z₀ lam₀)
    (hlicq : (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        Empty.elim).HasLICQ z₀)
    (hssosc : (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        Empty.elim).HasSSOSC z₀ μ₀ lam₀)
    {zParam : (Fin (κ + 1) → ℝ) → NLPDecision n_u N}
    (hz₀ : zParam 0 = z₀)
    (hz_cont : ContinuousAt zParam 0)
    (hz_loc : ∀ᶠ η in 𝓝 (0 : Fin (κ + 1) → ℝ),
      let Qη := P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩ - η k)
        Empty.elim
      Qη.IsFeasible (zParam η) ∧ IsLocalMinOn Qη.obj Qη.feasibleSet (zParam η))
    (k : Fin (κ + 1)) :
    HasDerivAt (fun s : ℝ ↦ phiCost κ θ (zParam (etaCoord k s)).2) (μ₀ (Sum.inr k)) 0 := by
  classical
  let hPen : Fin (κ + 1) → NLPDecision n_u N → ℝ :=
    fun m w ↦ w.2 ⟨(m : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ m.2) hκ)⟩
  let Q := P.combine hPen Empty.elim
  have hzf := hasFDerivAt_zParam_of_ssosc_kkt P hPen hf hEq hIneq hkkt hstrict hlicq hssosc
    hz₀ hz_cont hz_loc
  dsimp only at hzf
  let e_k : Fin (κ + 1) → ℝ := Pi.single k (1 : ℝ)
  let rayCLM : ℝ →L[ℝ] (Fin (κ + 1) → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e_k
  have heta_eq : (fun s : ℝ ↦ etaCoord k s) = rayCLM := by
    ext s m
    by_cases hm : m = k
    · subst hm; simp [rayCLM, e_k]
    · simp [rayCLM, e_k, hm]
  have heta_deriv : HasDerivAt (fun s : ℝ ↦ etaCoord k s) e_k 0 := by
    rw [heta_eq]
    simpa [rayCLM] using rayCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))
  have heta0 : etaCoord k 0 = 0 := by
    ext m
    simp
  rw [← heta0] at hzf
  have hz_curve := hzf.comp_hasDerivAt 0 heta_deriv
  have hobj_fderiv : HasFDerivAt Q.obj (fderiv ℝ Q.obj z₀) z₀ :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hobj_at : HasFDerivAt Q.obj (fderiv ℝ Q.obj z₀) (zParam (etaCoord k 0)) := by
    rwa [heta0, hz₀]
  have hcomp := hobj_at.comp_hasDerivAt 0 hz_curve
  let rhsVec : StrongDual ℝ (NLPDecision n_u N) × (ιEqH ⊕ Fin (κ + 1) → ℝ) ×
      ({j : ιIneqH ⊕ Empty // j ∈ Q.activeSet z₀} → ℝ) :=
    (0, fun i ↦ match i with | Sum.inl _ => 0 | Sum.inr m => e_k m, 0)
  let w := (Q.activeKKTEquiv hlicq hssosc).symm rhsVec
  have hEq_eval : Q.activeKKTDeriv z₀ μ₀ lam₀ w = rhsVec :=
    Q.activeKKTDeriv_activeKKTEquiv_symm hlicq hssosc rhsVec
  have hEq_2 : ∀ i, fderiv ℝ (Q.eqCon i) z₀ w.1 = rhsVec.2.1 i := fun i ↦ by
    have h2 := congr_fun (congr_arg (fun p ↦ p.2.1) hEq_eval) i
    simpa [Q.activeKKTDeriv_apply] using h2
  have hEq_3 : ∀ j : {j : ιIneqH ⊕ Empty // j ∈ Q.activeSet z₀},
      fderiv ℝ (Q.ineqCon j.1) z₀ w.1 = 0 := fun j ↦ by
    have h3 := congr_fun (congr_arg (fun p ↦ p.2.2) hEq_eval) j
    simpa [Q.activeKKTDeriv_apply, rhsVec] using h3
  have hval : fderiv ℝ Q.obj z₀ w.1 = μ₀ (Sum.inr k) := by
    have hst := hkkt.stationarity
    have hst_w := congr_arg (fun L : StrongDual ℝ (NLPDecision n_u N) ↦ L w.1) hst
    simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply] at hst_w
    have h1 : ∑ i : ιEqH ⊕ Fin (κ + 1), μ₀ i * fderiv ℝ (Q.eqCon i) z₀ w.1 = μ₀ (Sum.inr k) := by
      simp_rw [hEq_2]
      rw [Fintype.sum_sum_type]
      simp [rhsVec, e_k, Pi.single_apply]
    have h2 : ∑ j : ιIneqH ⊕ Empty, lam₀ j * fderiv ℝ (Q.ineqCon j) z₀ w.1 = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j ∈ Q.activeSet z₀
      · rw [hEq_3 ⟨j, hj⟩, mul_zero]
      · rw [hkkt.lam_eq_zero_of_not_mem_activeSet hj, zero_mul]
    linarith
  have hfun_eq : (fun s : ℝ ↦ Q.obj (zParam (etaCoord k s))) =
      fun s : ℝ ↦ phiCost κ θ (zParam (etaCoord k s)).2 := by
    ext s
    change P.obj (zParam (etaCoord k s)) = _
    rw [hPobj, eqconsCost_apply]
  have hderiv_eq : (fderiv ℝ Q.obj z₀)
      (((ContinuousLinearMap.fst ℝ (NLPDecision n_u N)
        ((ιEqH ⊕ Fin (κ + 1) → ℝ) × ({j : ιIneqH ⊕ Empty // j ∈ Q.activeSet z₀} → ℝ))).comp
        ((Q.activeKKTEquiv hlicq hssosc).symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.inr ℝ (StrongDual ℝ (NLPDecision n_u N))
            ((ιEqH ⊕ Fin (κ + 1) → ℝ) × ({j : ιIneqH ⊕ Empty // j ∈ Q.activeSet z₀} → ℝ))).comp
            ((ContinuousLinearMap.inl ℝ (ιEqH ⊕ Fin (κ + 1) → ℝ)
              ({j : ιIneqH ⊕ Empty // j ∈ Q.activeSet z₀} → ℝ)).comp
              (ContinuousLinearMap.pi fun i : ιEqH ⊕ Fin (κ + 1) ↦
                match i with
                | Sum.inl _ => (0 : (Fin (κ + 1) → ℝ) →L[ℝ] ℝ)
                | Sum.inr m => ContinuousLinearMap.proj m)))))
        (Pi.single (M := fun _ : Fin (κ + 1) ↦ ℝ) k (1 : ℝ))) = μ₀ (Sum.inr k) := by
    convert hval using 2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearEquiv.coe_coe]
    apply congr_arg Prod.fst
    apply congr_arg (Q.activeKKTEquiv hlicq hssosc).symm
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext i
    cases i with
    | inl _ => simp [rhsVec]
    | inr m => simp [rhsVec, e_k]
  rw [← hfun_eq, ← hderiv_eq]
  exact hcomp

/-! ### 4. Multiplier Bounds and Exact-Penalty Local Optimality -/

/-- Right-hand directional derivative of $\phi(\epsilon(\eta^{(k)}))$ along coordinate $k$ at
$\eta = \mathbf{0}$ in terms of the component derivatives (`main_v2.tex:219-230`, Eqs. (9)–(10)). -/
theorem hasDerivWithinAt_phiCost_etaCoord {κ : ℕ}
    (θ : ℝ) (zParam : (Fin (κ + 1) → ℝ) → NLPDecision n_u N)
    (k : Fin (κ + 1)) (d : Fin (N + 1) → ℝ)
    (hd : ∀ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
      HasDerivWithinAt (fun s : ℝ ↦ (zParam (etaCoord k s)).2 i) (d i) (Set.Ioi 0) 0) :
    HasDerivWithinAt (fun s : ℝ ↦ phiCost κ θ (zParam (etaCoord k s)).2)
      (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
        θ ^ (N - (i : ℕ)) * d i)
      (Set.Ioi 0) 0 := by
  simp only [phiCost_apply]
  exact HasDerivWithinAt.fun_sum fun i hi ↦ (hd i hi).const_mul (θ ^ (N - (i : ℕ)))

/-- Closed-form geometric series identity for the post-exit weights:
$\sum_{i=\kappa+1}^N \theta^{N-i} = \frac{\theta^{N-\kappa} - 1}{\theta - 1}$ for $\kappa \le N$
and $\theta \ne 1$ (`main_v2.tex:175, 236-241`). -/
theorem sum_postExit_weights_eq_geom {κ : ℕ} (hκ : κ ≤ N) {θ : ℝ} (hθ : θ ≠ 1) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
      θ ^ (N - (i : ℕ))) =
    (θ ^ (N - κ) - 1) / (θ - 1) := by
  have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
      θ ^ (N - (i : ℕ))) = ∑ j ∈ Finset.range (N - κ), θ ^ j := by
    refine Finset.sum_bij (fun (i : Fin (N + 1)) _ ↦ N - (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range]
      have hi1 := i.2
      have hi2 := (Finset.mem_filter.1 hi).2
      omega
    · intro i₁ _ i₂ _ heq
      apply Fin.ext
      have h1 := i₁.2
      have h2 := i₂.2
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨⟨N - j, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    · intro _ _
      rfl
  rw [hbij, geom_sum_eq hθ]

/-- Geometric-series bound on the sensitivity multiplier $\mu_k(\mathbf{0}) =
-\lambda_k(\mathbf{0})$ from combining Eq. (9) and Eq. (10)
(`main_v2.tex:219-241`). -/
theorem abs_lagrangeMultiplier_le_geom {κ : ℕ}
    (hκ : κ ≤ N) {θ L : ℝ} (hθ : 1 < θ)
    (zParam : (Fin (κ + 1) → ℝ) → NLPDecision n_u N)
    (μ0 : Fin (κ + 1) → ℝ) (k : Fin (κ + 1))
    (d : Fin (N + 1) → ℝ)
    (hsens : HasDerivWithinAt (fun s : ℝ ↦ phiCost κ θ (zParam (etaCoord k s)).2)
      (μ0 k) (Set.Ioi 0) 0)
    (hd : ∀ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
      HasDerivWithinAt (fun s : ℝ ↦ (zParam (etaCoord k s)).2 i) (d i) (Set.Ioi 0) 0 ∧
      |d i| ≤ L) :
    |μ0 k| ≤ (θ ^ (N - κ) - 1) / (θ - 1) * L := by
  have hsum_deriv := hasDerivWithinAt_phiCost_etaCoord θ zParam k d fun i hi ↦ (hd i hi).1
  have heq : μ0 k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
        θ ^ (N - (i : ℕ)) * d i :=
    (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hsens hsum_deriv
  rw [heq]
  have hθ0 : 0 ≤ θ := by linarith
  calc
    |∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
        θ ^ (N - (i : ℕ)) * d i|
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
          |θ ^ (N - (i : ℕ)) * d i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
          θ ^ (N - (i : ℕ)) * |d i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hθ0 _)]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
          θ ^ (N - (i : ℕ)) * L := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact mul_le_mul_of_nonneg_left (hd i hi).2 (pow_nonneg hθ0 _)
    _ = (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
          θ ^ (N - (i : ℕ))) * L := (Finset.sum_mul _ _ _).symm
    _ = (θ ^ (N - κ) - 1) / (θ - 1) * L := by
        rw [sum_postExit_weights_eq_geom hκ (by linarith)]

private lemma one_le_pow_sub_geom_mul {κ : ℕ} {θ L : ℝ} (hL : 0 < L) (hθ : L + 1 ≤ θ)
    {k : ℕ} (hk : k ≤ κ) :
    1 ≤ θ ^ (N - k) - (θ ^ (N - κ) - 1) / (θ - 1) * L := by
  have hθ1 : 1 < θ := by linarith
  have hθsub : 0 < θ - 1 := by linarith
  have hLdiv : L / (θ - 1) ≤ 1 := (div_le_one hθsub).2 (by linarith)
  have hpow_ge1 : (1 : ℝ) ≤ θ ^ (N - κ) := one_le_pow₀ (by linarith)
  have hpow_mono : θ ^ (N - κ) ≤ θ ^ (N - k) :=
    pow_le_pow_right₀ (by linarith) (Nat.sub_le_sub_left hk N)
  have hgeom_le : (θ ^ (N - κ) - 1) / (θ - 1) * L ≤ θ ^ (N - κ) - 1 := by
    calc
      (θ ^ (N - κ) - 1) / (θ - 1) * L
        = (θ ^ (N - κ) - 1) * (L / (θ - 1)) := by ring
      _ ≤ (θ ^ (N - κ) - 1) * 1 :=
          mul_le_mul_of_nonneg_left hLdiv (by linarith)
      _ = θ ^ (N - κ) - 1 := mul_one _
  linarith

/-- Strict exact-penalty threshold inequality $|\mu_k(\mathbf{0})| < \theta^{N-k}$ for all
$k = 0, 1, \dots, \kappa$ when $\theta \ge L + 1$ (`main_v2.tex:236-241`). -/
theorem abs_lagrangeMultiplier_lt_pow {κ : ℕ}
    (hκ : κ ≤ N) {θ L : ℝ} (hL : 0 < L) (hθ : L + 1 ≤ θ)
    (zParam : (Fin (κ + 1) → ℝ) → NLPDecision n_u N)
    (μ0 : Fin (κ + 1) → ℝ) (k : Fin (κ + 1))
    (d : Fin (N + 1) → ℝ)
    (hsens : HasDerivWithinAt (fun s : ℝ ↦ phiCost κ θ (zParam (etaCoord k s)).2)
      (μ0 k) (Set.Ioi 0) 0)
    (hd : ∀ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ κ < (i : ℕ)),
      HasDerivWithinAt (fun s : ℝ ↦ (zParam (etaCoord k s)).2 i) (d i) (Set.Ioi 0) 0 ∧
      |d i| ≤ L) :
    |μ0 k| < θ ^ (N - (k : ℕ)) := by
  have hle := abs_lagrangeMultiplier_le_geom hκ (by linarith) zParam μ0 k d hsens hd
  have hgap := one_le_pow_sub_geom_mul (N := N) hL hθ (Nat.le_of_lt_succ k.2)
  linarith

/-- Exact-penalty local minimizer bridge on `Optimization.NonlinearProgram`
(`PaperLib.Optimization.NonlinearProgramming.ExactPenalty` and `SecondOrder`): at a $C^2$ KKT
point `z₀` of `P.combine hPen Empty.elim` (Problem (7) at $\eta = \mathbf{0}$) satisfying LICQ,
strict complementarity, SSOSC (`HasSSOSC`), and $|\mu_k(\mathbf{0})| < \theta^{N-k}$, `z₀` is a
local minimizer of `exactOcpCost` on `P.feasibleSet` (`main_v2.tex:236-241`). -/
theorem isLocalMinOn_exactOcpCost_of_ssosc_kkt {ιEqH ιIneqH : Type*}
    [Fintype ιEqH] [Fintype ιIneqH] {κ : ℕ} (hκ : κ ≤ N) {θ : ℝ}
    (P : NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH)
    (hPobj : P.obj = eqconsCost κ θ)
    {z₀ : NLPDecision n_u N}
    {μKkt : ιEqH ⊕ Fin (κ + 1) → ℝ} {lamKkt : ιIneqH ⊕ Empty → ℝ}
    (hObjC2 : ContDiffAt ℝ 2
      (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).obj z₀)
    (hEqC2 : ∀ i, ContDiffAt ℝ 2
      ((P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).eqCon i) z₀)
    (hIneqC2 : ∀ j, ContDiffAt ℝ 2
      ((P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).ineqCon j) z₀)
    (hkkt : (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).IsKKTPoint z₀ μKkt lamKkt)
    (hstrict : (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).HasStrictComplementarity z₀ lamKkt)
    (hlicq : (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).HasLICQ z₀)
    (hssosc : (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).HasSSOSC z₀ μKkt lamKkt)
    (hμ : ∀ k : Fin (κ + 1), |μKkt (Sum.inr k)| < θ ^ (N - (k : ℕ))) :
    IsLocalMinOn (exactOcpCost κ θ) P.feasibleSet z₀ := by
  let hPen : Fin (κ + 1) → NLPDecision n_u N → ℝ :=
    fun k w ↦ w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩
  let gPen : Empty → NLPDecision n_u N → ℝ := Empty.elim
  have hminQ : IsLocalMinOn (P.combine hPen gPen).obj (P.combine hPen gPen).feasibleSet z₀ :=
    (P.combine hPen gPen).isLocalMinOn_of_ssosc hObjC2 hEqC2 hIneqC2 hkkt hstrict hssosc
  have hpen := Optimization.isLocalMinOn_exactPenaltyMinObj_of_isKKTPoint_hasLICQ
    (νPen := Empty.elim) P hPen gPen hkkt hminQ
    (hObjC2.hasStrictFDerivAt_fderiv (by norm_num))
    (fun i ↦ (hEqC2 i).hasStrictFDerivAt_fderiv (by norm_num))
    (fun j ↦ (hIneqC2 j).hasStrictFDerivAt_fderiv (by norm_num))
    hlicq hμ (fun j ↦ j.elim)
  have hfun : exactOcpCost (n_u := n_u) κ θ =
      Optimization.exactPenaltyMinObj P.obj hPen gPen
        (fun k : Fin (κ + 1) ↦ θ ^ (N - (k : ℕ))) Empty.elim := by
    ext w
    rw [hPobj]
    exact exactOcpCost_eq_exactPenaltyMinObj hκ θ w
  rwa [hfun]

/-- **Strict exact-penalty local minimality under SSOSC**: under the hypotheses of
`isLocalMinOn_exactOcpCost_of_ssosc_kkt`, `z₀` is in fact a *strict* local minimizer
(`Optimization.IsStrictLocalMinOn`) of `exactOcpCost κ θ` on `P.feasibleSet`, obtained by applying
`isLocalMinOn_exactPenaltyMinObj_of_isKKTPoint_hasLICQ` at the strictly smaller midpoint penalty
weights $\mu'_k = \frac{1}{2}(|\mu_k(\mathbf{0})| + \theta^{N-k})$ together with
`isStrictLocalMinOn_of_ssosc`. -/
theorem isStrictLocalMinOn_exactOcpCost_of_ssosc_kkt {ιEqH ιIneqH : Type*}
    [Fintype ιEqH] [Fintype ιIneqH] {κ : ℕ} (hκ : κ ≤ N) {θ : ℝ}
    (P : NonlinearProgram (NLPDecision n_u N) ιEqH ιIneqH)
    (hPobj : P.obj = eqconsCost κ θ)
    {z₀ : NLPDecision n_u N}
    {μKkt : ιEqH ⊕ Fin (κ + 1) → ℝ} {lamKkt : ιIneqH ⊕ Empty → ℝ}
    (hObjC2 : ContDiffAt ℝ 2
      (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).obj z₀)
    (hEqC2 : ∀ i, ContDiffAt ℝ 2
      ((P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).eqCon i) z₀)
    (hIneqC2 : ∀ j, ContDiffAt ℝ 2
      ((P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).ineqCon j) z₀)
    (hkkt : (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).IsKKTPoint z₀ μKkt lamKkt)
    (hstrict : (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).HasStrictComplementarity z₀ lamKkt)
    (hlicq : (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).HasLICQ z₀)
    (hssosc : (P.combine (fun k : Fin (κ + 1) ↦ fun w : NLPDecision n_u N ↦
        w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩)
        (Empty.elim : Empty → NLPDecision n_u N → ℝ)).HasSSOSC z₀ μKkt lamKkt)
    (hμ : ∀ k : Fin (κ + 1), |μKkt (Sum.inr k)| < θ ^ (N - (k : ℕ))) :
    Optimization.IsStrictLocalMinOn (exactOcpCost κ θ) P.feasibleSet z₀ := by
  let hPen : Fin (κ + 1) → NLPDecision n_u N → ℝ :=
    fun k w ↦ w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) hκ)⟩
  let gPen : Empty → NLPDecision n_u N → ℝ := Empty.elim
  let Q := P.combine hPen gPen
  have hz₀Q : Q.IsFeasible z₀ := hkkt.1
  have hz₀P : z₀ ∈ P.feasibleSet := ⟨fun i ↦ hz₀Q.1 (Sum.inl i), fun j ↦ hz₀Q.2 (Sum.inl j)⟩
  have hstrictQ : Optimization.IsStrictLocalMinOn Q.obj Q.feasibleSet z₀ :=
    Q.isStrictLocalMinOn_of_ssosc hObjC2 hEqC2 hIneqC2 hkkt hstrict hssosc
  let μMid : Fin (κ + 1) → ℝ := fun k ↦ (|μKkt (Sum.inr k)| + θ ^ (N - (k : ℕ))) / 2
  have hμMid_gt : ∀ k : Fin (κ + 1), |μKkt (Sum.inr k)| < μMid k := fun k ↦ by
    dsimp only [μMid]
    linarith [hμ k]
  have hμMid_lt : ∀ k : Fin (κ + 1), μMid k < θ ^ (N - (k : ℕ)) := fun k ↦ by
    dsimp only [μMid]
    linarith [hμ k]
  have hpenMid := Optimization.isLocalMinOn_exactPenaltyMinObj_of_isKKTPoint_hasLICQ
    (νPen := Empty.elim) P hPen gPen hkkt hstrictQ.isLocalMinOn
    (hObjC2.hasStrictFDerivAt_fderiv (by norm_num))
    (fun i ↦ (hEqC2 i).hasStrictFDerivAt_fderiv (by norm_num))
    (fun j ↦ (hIneqC2 j).hasStrictFDerivAt_fderiv (by norm_num))
    hlicq hμMid_gt (fun j ↦ j.elim)
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hpenMid
  rw [Optimization.isStrictLocalMinOn_iff] at hstrictQ ⊢
  refine ⟨hz₀P, ?_⟩
  filter_upwards [hpenMid, hstrictQ.2] with y hyMid hyQ hyP hne
  by_cases hpenZero : ∀ k : Fin (κ + 1), hPen k y = 0
  · have hyFeasQ : y ∈ Q.feasibleSet := by
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · cases i with
        | inl iH => exact hyP.1 iH
        | inr k => exact hpenZero k
      · cases j with
        | inl jH => exact hyP.2 jH
        | inr jE => exact jE.elim
    have hltQ : Q.obj z₀ < Q.obj y := hyQ hyFeasQ hne
    have hz₀_hPen : ∀ k : Fin (κ + 1), hPen k z₀ = 0 := fun k ↦ hz₀Q.1 (Sum.inr k)
    have h0_z₀ : exactOcpCost κ θ z₀ = Q.obj z₀ := by
      rw [exactOcpCost_eq_exactPenaltyMinObj hκ θ z₀, ← hPobj,
        Optimization.exactPenaltyMinObj_eq_of_feasible P.obj
          (fun k : Fin (κ + 1) ↦ θ ^ (N - (k : ℕ))) Empty.elim hz₀_hPen (fun j ↦ j.elim)]
      rfl
    have h0_y : exactOcpCost κ θ y = Q.obj y := by
      rw [exactOcpCost_eq_exactPenaltyMinObj hκ θ y, ← hPobj,
        Optimization.exactPenaltyMinObj_eq_of_feasible P.obj
          (fun k : Fin (κ + 1) ↦ θ ^ (N - (k : ℕ))) Empty.elim hpenZero (fun j ↦ j.elim)]
      rfl
    linarith
  · push Not at hpenZero
    rcases hpenZero with ⟨k₀, hk₀⟩
    have hz₀_hPen : ∀ k : Fin (κ + 1), hPen k z₀ = 0 := fun k ↦ hz₀Q.1 (Sum.inr k)
    have hleMid : Optimization.exactPenaltyMinObj P.obj hPen gPen μMid Empty.elim z₀ ≤
        Optimization.exactPenaltyMinObj P.obj hPen gPen μMid Empty.elim y := hyMid hyP
    have hval_z₀ :
        Optimization.exactPenaltyMinObj P.obj hPen gPen μMid Empty.elim z₀ =
          exactOcpCost κ θ z₀ := by
      rw [exactOcpCost_eq_exactPenaltyMinObj hκ θ z₀, ← hPobj,
        Optimization.exactPenaltyMinObj_eq_of_feasible P.obj μMid Empty.elim
          hz₀_hPen (fun j ↦ j.elim),
        Optimization.exactPenaltyMinObj_eq_of_feasible P.obj
          (fun k : Fin (κ + 1) ↦ θ ^ (N - (k : ℕ))) Empty.elim hz₀_hPen (fun j ↦ j.elim)]
    have hdiff_pos :
        0 < ∑ k : Fin (κ + 1), (θ ^ (N - (k : ℕ)) - μMid k) * |hPen k y| := by
      have hterm_pos : 0 < (θ ^ (N - (k₀ : ℕ)) - μMid k₀) * |hPen k₀ y| :=
        mul_pos (sub_pos.2 (hμMid_lt k₀)) (abs_pos.2 hk₀)
      have hterm_le : (θ ^ (N - (k₀ : ℕ)) - μMid k₀) * |hPen k₀ y| ≤
          ∑ k : Fin (κ + 1), (θ ^ (N - (k : ℕ)) - μMid k) * |hPen k y| :=
        Finset.single_le_sum (f := fun k : Fin (κ + 1) ↦ (θ ^ (N - (k : ℕ)) - μMid k) * |hPen k y|)
          (fun k _ ↦ mul_nonneg (sub_nonneg.2 (le_of_lt (hμMid_lt k))) (abs_nonneg _))
          (Finset.mem_univ k₀)
      exact lt_of_lt_of_le hterm_pos hterm_le
    have hdecomp :
        exactOcpCost κ θ y =
          Optimization.exactPenaltyMinObj P.obj hPen gPen μMid Empty.elim y +
            ∑ k : Fin (κ + 1), (θ ^ (N - (k : ℕ)) - μMid k) * |hPen k y| := by
      rw [exactOcpCost_eq_exactPenaltyMinObj hκ θ y, ← hPobj,
        Optimization.exactPenaltyMinObj_apply, Optimization.exactPenaltyMinObj_apply,
        Optimization.weightedL1Penalty_apply, Optimization.weightedL1Penalty_apply]
      simp only [Fintype.sum_empty, add_zero]
      have hsum :
          (∑ k : Fin (κ + 1), μMid k * |hPen k y|) +
            (∑ k : Fin (κ + 1), (θ ^ (N - (k : ℕ)) - μMid k) * |hPen k y|) =
          ∑ k : Fin (κ + 1), θ ^ (N - (k : ℕ)) * |hPen k y| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      linarith
    linarith

end Papers.arxiv_2112_11611
