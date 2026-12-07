module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v8), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_15154.Alg1Convergence
public import Papers.arxiv_2103_15154.Alg2FixedZeta
public import Papers.arxiv_2103_15154.ComplexityOps
public import Papers.arxiv_2103_15154.JointBeamforming
public import Papers.arxiv_2103_15154.SelfInterference

/-!
# Computational Complexity Analysis

Formalizes the step-by-step and overall computational complexity analysis for Algorithm 1 and
Algorithm 2:
1. structural dimension identities linking `(P_2)`, `(P_3)`, and Algorithm 2 normal-equation
   matrices to `K * M` and `N`;
2. stepwise operation-count formulas (`alg1RhoComplexity`, ..., `alg2StepComplexity`) and explicit
   `Asymptotics.IsBigO` reductions to `O(log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5}))` and
   `O(I_s K N^3)`;
3. an operational `TimeM ℕ` linear-algebra cost model deriving exact operation counts from explicit
   loops over `Fin K`, `Fin M`, `Fin N` (`alg1RhoUpdateM`, `alg1VarpiUpdateM`, `alg1BuildP2M`,
   `alg1BuildP3M`, `alg1SolveP2M`, `alg1SolveP3M`, `alg1IterM`, `alg1RunM`, `alg2PhiUpdateM`,
   `alg2PhiPrimeUpdateM`, `alg2RunM`), proving functional correctness (`.ret` matches the paper's
   update operators and `Alg1Trajectory` / `alg2Phi` iterates), pointwise dominance, and
   `Cslib.CostIsBigO` / `IsBigO` bounds on `.time`.

## Main declarations

* `algorithm_matrix_dimensions`
* `alg1RhoComplexity`, `alg1VarpiComplexity`, `alg1WComplexity`, `alg1PsiComplexity`,
  `alg1IterComplexity`, `alg1TotalComplexity`, `alg1TargetComplexity`
* `alg1WComplexity_le`, `alg1PsiComplexity_le`, `alg1TotalComplexity_le`,
  `alg1TotalComplexity_isBigO_principal`, `alg1TotalComplexity_isBigO_atTop`
* `alg2StepComplexity`, `alg2TotalComplexity`, `alg2TargetComplexity`, `alg2TotalComplexity_le`,
  `alg2TotalComplexity_isBigO_principal`, `alg2TotalComplexity_isBigO_atTop`
* `alg1RhoUpdateM`, `alg1VarpiUpdateM`, `alg1BuildP2M`, `alg1BuildP3M`, `alg1SolveP2M`,
  `alg1SolveP3M`, `alg1Step`, `alg1IterM`, `alg1IterM_ret`, `alg1RunM`, `alg1RunM_ret`,
  `alg1RunM_ret_eq_traj`, `alg1RunM_time_le`, `alg1RunM_time_isBigO_atTop`
* `alg2PhiUpdateM`, `alg2PhiPrimeUpdateM`, `alg2StepM`, `alg2RunM`, `alg2RunM_ret`,
  `alg2RunM_time_le`, `alg2RunM_costIsBigO`, `alg2RunM_time_isBigO_atTop`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section VI-B: computational complexity of Algorithm 1 via Eqs. (14),
  (15), (17), and (20), yielding `O(log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5}))`; and of
  Algorithm 2 via Eqs. (30)-(31), yielding `O(I_s K N^3)`.

## Formalization Notes

* **Section VI-B (QCQP IPM & matrix-inversion primitives, fixed-`ζ` `alg2RunM`)**: the closed-form
  updates (`alg1RhoUpdateM`, `alg1VarpiUpdateM`, `alg2PhiUpdateM`, `alg2PhiPrimeUpdateM`), the
  assembly of `(P_2)` and `(P_3)` (`alg1BuildP2M`, `alg1BuildP3M`), and the KKT linear-system
  solves (`alg1SolveP2M`, `alg1SolveP3M` given Lagrange multipliers `λ₁, λ₂, μ`) execute
  scalar/matrix loops in `TimeM ℕ` and are proved to return the exact mathematical definitions
  (`alg1IterM_ret`, `alg1RunM_ret`, `alg1RunM_ret_eq_traj`, `alg2RunM_ret`); dense `n × n` matrix
  inversion (`matInvM`) is modeled as an `O(n^3)` primitive (`2 * n^3` operations), and the
  outer barrier/multiplier search for `(P_2)` and `(P_3)` charges the paper's textbook QCQP
  interior-point iteration count (`qcqpIpmOpCount`). `alg2RunM` instantiates fixed-`ζ` iterations
  matching `Alg2FixedZeta.lean` (updating `ζ ← 2 * ζ` adds `O(1)` per iteration and leaves the
  `O(I_s K N^3)` bound unchanged).
-/

public section

noncomputable section

open Filter Asymptotics Cslib
open Cslib.Algorithms.Lean
open scoped Topology ComplexOrder Matrix Kronecker

namespace Papers.arxiv_2103_15154

/-- Structural matrix dimensions underlying the complexity of `(P_2)`, `(P_3)`, `φ`, and `φ'`:
`p2SystemMatrix` has dimension `K M × K M` while `p3SystemMatrix`, `siPhiMatrix`, and
`siPhiPrimeMatrix` have dimension `N × N`. -/
theorem algorithm_matrix_dimensions (sys : ActiveRISSystem) :
    Fintype.card (Fin sys.K × Fin sys.M) = sys.K * sys.M ∧
      Fintype.card (Fin sys.N) = sys.N :=
  ⟨by simp [Fintype.card_prod], Fintype.card_fin _⟩

/-- Complexity `KM` of updating `ρ` in Algorithm 1. -/
def alg1RhoComplexity (K M : ℕ) : ℝ :=
  (K : ℝ) * (M : ℝ)

lemma alg1RhoComplexity_def :
    alg1RhoComplexity = fun (K M : ℕ) ↦ (K : ℝ) * (M : ℝ) := by rfl

@[simp] lemma alg1RhoComplexity_apply (K M : ℕ) :
    alg1RhoComplexity K M = (K : ℝ) * (M : ℝ) := by rfl

/-- Complexity `K^2 M + K N` of updating `ϖ` in Algorithm 1. -/
def alg1VarpiComplexity (K M N : ℕ) : ℝ :=
  (K : ℝ) ^ 2 * (M : ℝ) + (K : ℝ) * (N : ℝ)

lemma alg1VarpiComplexity_def :
    alg1VarpiComplexity = fun (K M N : ℕ) ↦ (K : ℝ) ^ 2 * (M : ℝ) + (K : ℝ) * (N : ℝ) := by rfl

@[simp] lemma alg1VarpiComplexity_apply (K M N : ℕ) :
    alg1VarpiComplexity K M N = (K : ℝ) ^ 2 * (M : ℝ) + (K : ℝ) * (N : ℝ) := by rfl

/-- Complexity `log₂(1/ε) √(MK + 2) (1 + MK) M^3 K^3` of updating `w` via `(P_2)`. -/
def alg1WComplexity (M K : ℕ) (ε : ℝ) : ℝ :=
  Real.logb 2 (1 / ε) * Real.sqrt ((M : ℝ) * K + 2) * (1 + (M : ℝ) * K) *
    ((M : ℝ) ^ 3 * (K : ℝ) ^ 3)

lemma alg1WComplexity_def :
    alg1WComplexity = fun (M K : ℕ) (ε : ℝ) ↦
      Real.logb 2 (1 / ε) * Real.sqrt ((M : ℝ) * K + 2) * (1 + (M : ℝ) * K) *
        ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) := by rfl

@[simp] lemma alg1WComplexity_apply (M K : ℕ) (ε : ℝ) :
    alg1WComplexity M K ε =
      Real.logb 2 (1 / ε) * Real.sqrt ((M : ℝ) * K + 2) * (1 + (M : ℝ) * K) *
        ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) := by rfl

/-- Complexity `log₂(1/ε) √(N + 1) (1 + 2N) N^3` of updating `Ψ` via `(P_3)`. -/
def alg1PsiComplexity (N : ℕ) (ε : ℝ) : ℝ :=
  Real.logb 2 (1 / ε) * Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) * (N : ℝ) ^ 3

lemma alg1PsiComplexity_def :
    alg1PsiComplexity = fun (N : ℕ) (ε : ℝ) ↦
      Real.logb 2 (1 / ε) * Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) * (N : ℝ) ^ 3 := by rfl

@[simp] lemma alg1PsiComplexity_apply (N : ℕ) (ε : ℝ) :
    alg1PsiComplexity N ε =
      Real.logb 2 (1 / ε) * Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) * (N : ℝ) ^ 3 := by rfl

/-- Per-iteration combined complexity of Algorithm 1 summing all four subproblem steps. -/
def alg1IterComplexity (M N K : ℕ) (ε : ℝ) : ℝ :=
  alg1RhoComplexity K M + alg1VarpiComplexity K M N +
    alg1WComplexity M K ε + alg1PsiComplexity N ε

lemma alg1IterComplexity_def :
    alg1IterComplexity = fun (M N K : ℕ) (ε : ℝ) ↦
      alg1RhoComplexity K M + alg1VarpiComplexity K M N +
        alg1WComplexity M K ε + alg1PsiComplexity N ε := by rfl

@[simp] lemma alg1IterComplexity_apply (M N K : ℕ) (ε : ℝ) :
    alg1IterComplexity M N K ε =
      alg1RhoComplexity K M + alg1VarpiComplexity K M N +
        alg1WComplexity M K ε + alg1PsiComplexity N ε := by rfl

/-- Total `I_o`-iteration complexity of Algorithm 1. -/
def alg1TotalComplexity (Io M N K : ℕ) (ε : ℝ) : ℝ :=
  (Io : ℝ) * alg1IterComplexity M N K ε

lemma alg1TotalComplexity_def :
    alg1TotalComplexity = fun (Io M N K : ℕ) (ε : ℝ) ↦
      (Io : ℝ) * alg1IterComplexity M N K ε := by rfl

@[simp] lemma alg1TotalComplexity_apply (Io M N K : ℕ) (ε : ℝ) :
    alg1TotalComplexity Io M N K ε = (Io : ℝ) * alg1IterComplexity M N K ε := by rfl

/-- Target overall asymptotic complexity `log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5})` of
Algorithm 1. -/
def alg1TargetComplexity (Io M N K : ℕ) (ε : ℝ) : ℝ :=
  Real.logb 2 (1 / ε) * (Io : ℝ) *
    ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))

lemma alg1TargetComplexity_def :
    alg1TargetComplexity = fun (Io M N K : ℕ) (ε : ℝ) ↦
      Real.logb 2 (1 / ε) * (Io : ℝ) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)) := by rfl

@[simp] lemma alg1TargetComplexity_apply (Io M N K : ℕ) (ε : ℝ) :
    alg1TargetComplexity Io M N K ε =
      Real.logb 2 (1 / ε) * (Io : ℝ) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)) := by rfl

/-- Per-update complexity `(K + 1) N^3 + (K + 1) N^2` of updating `φ` or `φ'` in Algorithm 2. -/
def alg2StepComplexity (K N : ℕ) : ℝ :=
  ((K : ℝ) + 1) * (N : ℝ) ^ 3 + ((K : ℝ) + 1) * (N : ℝ) ^ 2

lemma alg2StepComplexity_def :
    alg2StepComplexity =
      fun (K N : ℕ) ↦ ((K : ℝ) + 1) * (N : ℝ) ^ 3 + ((K : ℝ) + 1) * (N : ℝ) ^ 2 := by rfl

@[simp] lemma alg2StepComplexity_apply (K N : ℕ) :
    alg2StepComplexity K N =
      ((K : ℝ) + 1) * (N : ℝ) ^ 3 + ((K : ℝ) + 1) * (N : ℝ) ^ 2 := by rfl

/-- Total `I_s`-iteration complexity of Algorithm 2 (two updates per iteration). -/
def alg2TotalComplexity (Is K N : ℕ) : ℝ :=
  (Is : ℝ) * (2 * alg2StepComplexity K N)

lemma alg2TotalComplexity_def :
    alg2TotalComplexity = fun (Is K N : ℕ) ↦ (Is : ℝ) * (2 * alg2StepComplexity K N) := by rfl

@[simp] lemma alg2TotalComplexity_apply (Is K N : ℕ) :
    alg2TotalComplexity Is K N = (Is : ℝ) * (2 * alg2StepComplexity K N) := by rfl

/-- Target overall asymptotic complexity `I_s K N^3` of Algorithm 2. -/
def alg2TargetComplexity (Is K N : ℕ) : ℝ :=
  (Is : ℝ) * (K : ℝ) * (N : ℝ) ^ 3

lemma alg2TargetComplexity_def :
    alg2TargetComplexity = fun (Is K N : ℕ) ↦ (Is : ℝ) * (K : ℝ) * (N : ℝ) ^ 3 := by rfl

@[simp] lemma alg2TargetComplexity_apply (Is K N : ℕ) :
    alg2TargetComplexity Is K N = (Is : ℝ) * (K : ℝ) * (N : ℝ) ^ 3 := by rfl

private lemma one_le_logb_two_one_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 ≤ Real.logb 2 (1 / ε) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2le : 2 ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  rw [Real.logb, one_le_div hlog2]
  exact Real.log_le_log zero_lt_two h2le

private lemma rpow_half_mul_self_mul_cube {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) * x * x ^ 3 = x ^ (4.5 : ℝ) := by
  have h1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
  have h3 : x ^ (3 : ℕ) = x ^ (3 : ℝ) := by rw [← Real.rpow_natCast x 3]; norm_num
  rw [h3]
  nth_rw 2 [h1]
  rw [← Real.rpow_add hx, ← Real.rpow_add hx]
  norm_num

/-- Explicit upper bound `alg1WComplexity ≤ 2 √3 · log₂(1/ε) M^{4.5} K^{4.5}` for `M, K ≥ 1`
and `0 < ε ≤ 1/2`. -/
theorem alg1WComplexity_le {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    alg1WComplexity M K ε ≤
      2 * Real.sqrt 3 * (Real.logb 2 (1 / ε) * ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ))) := by
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set x : ℝ := (M : ℝ) * K
  have hx_ge : 1 ≤ x := one_le_mul_of_one_le_of_one_le hM_ge hK_ge
  have hsqrt : Real.sqrt (x + 2) ≤ Real.sqrt 3 * x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : Real.sqrt (x + 2) * (1 + x) ≤ (Real.sqrt 3 * x ^ (1 / 2 : ℝ)) * (2 * x) :=
    mul_le_mul hsqrt (by linarith) (by positivity) (by positivity)
  have hprod : Real.sqrt (x + 2) * (1 + x) * x ^ 3 ≤
      (2 * Real.sqrt 3) * (x ^ (1 / 2 : ℝ) * x * x ^ 3) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ x ^ 3)]
  rw [rpow_half_mul_self_mul_cube (by linarith),
    show x ^ (4.5 : ℝ) = (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) from
      Real.mul_rpow (by positivity) (by positivity)] at hprod
  have hlog : 0 ≤ Real.logb 2 (1 / ε) := le_trans zero_le_one (one_le_logb_two_one_div hε0 hε1)
  rw [alg1WComplexity_apply, show (M : ℝ) ^ 3 * (K : ℝ) ^ 3 = x ^ 3 by simp only [x]; ring]
  nlinarith [mul_le_mul_of_nonneg_left hprod hlog]

/-- Explicit upper bound `alg1PsiComplexity ≤ 3 √2 · log₂(1/ε) N^{4.5}` for `N ≥ 1` and
`0 < ε ≤ 1/2`. -/
theorem alg1PsiComplexity_le {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    alg1PsiComplexity N ε ≤ 3 * Real.sqrt 2 * (Real.logb 2 (1 / ε) * (N : ℝ) ^ (4.5 : ℝ)) := by
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrt : Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) ≤
      (Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (3 * (N : ℝ)) :=
    mul_le_mul hsqrt (by linarith) (by positivity) (by positivity)
  have hprod : Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) * (N : ℝ) ^ 3 ≤
      (3 * Real.sqrt 2) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) * (N : ℝ) ^ 3) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (N : ℝ) ^ 3)]
  rw [rpow_half_mul_self_mul_cube (by linarith)] at hprod
  have hlog : 0 ≤ Real.logb 2 (1 / ε) := le_trans zero_le_one (one_le_logb_two_one_div hε0 hε1)
  rw [alg1PsiComplexity_apply]
  nlinarith [mul_le_mul_of_nonneg_left hprod hlog]

/-- Uniform pointwise dominance of Algorithm 1's total operation count by
`(3 + 2 √3 + 3 √2) · log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5})`. -/
theorem alg1TotalComplexity_le {Io M N K : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hK : 1 ≤ K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ‖alg1TotalComplexity Io M N K ε‖ ≤
      (3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2) * ‖alg1TargetComplexity Io M N K ε‖ := by
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog : 1 ≤ Real.logb 2 (1 / ε) := one_le_logb_two_one_div hε0 hε1
  have hM45 : (M : ℝ) ≤ (M : ℝ) ^ (4.5 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hM_ge (by norm_num : (1 : ℝ) ≤ 4.5)
  have hK45 : (K : ℝ) ≤ (K : ℝ) ^ (4.5 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hK_ge (by norm_num : (1 : ℝ) ≤ 4.5)
  have hK2_45 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ (4.5 : ℝ) := by
    rw [show (K : ℝ) ^ (2 : ℕ) = (K : ℝ) ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hK_ge (by norm_num : (2 : ℝ) ≤ 4.5)
  have hN2_45 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (4.5 : ℝ) := by
    rw [show (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge (by norm_num : (2 : ℝ) ≤ 4.5)
  have h1_M45 : (1 : ℝ) ≤ (M : ℝ) ^ (4.5 : ℝ) := le_trans hM_ge hM45
  have hKM : (K : ℝ) * M ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) :=
    calc
      (K : ℝ) * M = M * K := mul_comm _ _
      _ ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) :=
        mul_le_mul hM45 hK45 (by positivity) (by positivity)
  have hK2M : (K : ℝ) ^ 2 * M ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) :=
    calc
      (K : ℝ) ^ 2 * M = M * (K : ℝ) ^ 2 := mul_comm _ _
      _ ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) :=
        mul_le_mul hM45 hK2_45 (by positivity) (by positivity)
  have hKN : (K : ℝ) * N ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ) := by
    rcases le_total (K : ℝ) (N : ℝ) with hle | hle
    · have h1 : (K : ℝ) * N ≤ (N : ℝ) ^ 2 := by nlinarith
      linarith [h1, hN2_45, show (0 : ℝ) ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) by positivity]
    · have h1 : (K : ℝ) * N ≤ (K : ℝ) ^ 2 := by nlinarith
      have h2 : (K : ℝ) ^ 2 ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) := by
        calc
          (K : ℝ) ^ 2 = 1 * (K : ℝ) ^ 2 := (one_mul _).symm
          _ ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) :=
            mul_le_mul h1_M45 hK2_45 (by positivity) (by positivity)
      linarith [h1, h2, show (0 : ℝ) ≤ (N : ℝ) ^ (4.5 : ℝ) by positivity]
  have hS_pos : 0 ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ) := by positivity
  have hrho : alg1RhoComplexity K M ≤
      Real.logb 2 (1 / ε) * ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)) := by
    rw [alg1RhoComplexity_apply]
    have h1 : (K : ℝ) * M ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ) := by
      linarith [hKM, show (0 : ℝ) ≤ (N : ℝ) ^ (4.5 : ℝ) by positivity]
    nlinarith [mul_le_mul_of_nonneg_right hlog hS_pos]
  have hvarpi : alg1VarpiComplexity K M N ≤
      2 * (Real.logb 2 (1 / ε) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))) := by
    rw [alg1VarpiComplexity_apply]
    have hsum : (K : ℝ) ^ 2 * M + (K : ℝ) * N ≤
        2 * ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)) := by
      linarith [hK2M, hKN, show (0 : ℝ) ≤ (N : ℝ) ^ (4.5 : ℝ) by positivity]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog hS_pos) zero_le_two]
  have hw : alg1WComplexity M K ε ≤
      2 * Real.sqrt 3 * (Real.logb 2 (1 / ε) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))) := by
    refine (alg1WComplexity_le hM hK hε0 hε1).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by positivity)
    linarith [show (0 : ℝ) ≤ (N : ℝ) ^ (4.5 : ℝ) by positivity]
  have hpsi : alg1PsiComplexity N ε ≤
      3 * Real.sqrt 2 * (Real.logb 2 (1 / ε) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))) := by
    refine (alg1PsiComplexity_le hN hε0 hε1).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by positivity)
    linarith [show (0 : ℝ) ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) by positivity]
  have hiter : alg1IterComplexity M N K ε ≤ (3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2) *
      (Real.logb 2 (1 / ε) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))) := by
    rw [alg1IterComplexity_apply]; linarith [hrho, hvarpi, hw, hpsi]
  have htot : alg1TotalComplexity Io M N K ε ≤
      (3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2) * alg1TargetComplexity Io M N K ε := by
    rw [alg1TotalComplexity_apply, alg1TargetComplexity_apply]
    have hmul := mul_le_mul_of_nonneg_left hiter (Nat.cast_nonneg Io)
    linarith [hmul, show (Io : ℝ) * ((3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2) *
        (Real.logb 2 (1 / ε) * ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)))) =
      (3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2) * (Real.logb 2 (1 / ε) * (Io : ℝ) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))) by ring]
  have hlog_nn : 0 ≤ Real.logb 2 (1 / ε) := le_trans zero_le_one hlog
  have htot_nn : 0 ≤ alg1TotalComplexity Io M N K ε := by
    rw [alg1TotalComplexity_apply, alg1IterComplexity_apply, alg1RhoComplexity_apply,
      alg1VarpiComplexity_apply, alg1WComplexity_apply, alg1PsiComplexity_apply]
    positivity
  have htarg_nn : 0 ≤ alg1TargetComplexity Io M N K ε := by
    rw [alg1TargetComplexity_apply]; positivity
  rwa [Real.norm_of_nonneg htot_nn, Real.norm_of_nonneg htarg_nn]

/-- **Overall Algorithm 1 complexity (`IsBigO` over the full parameter domain)**:
`alg1TotalComplexity Io M N K ε = O(log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5}))` uniformly over all
`Io ≥ 0`, `M, N, K ≥ 1`, and `0 < ε ≤ 1/2`. -/
theorem alg1TotalComplexity_isBigO_principal :
    (fun p : (ℕ × ℕ × ℕ × ℕ) × ℝ ↦
        alg1TotalComplexity p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) =O[
      Filter.principal {p : (ℕ × ℕ × ℕ × ℕ) × ℝ |
        1 ≤ p.1.2.1 ∧ 1 ≤ p.1.2.2.1 ∧ 1 ≤ p.1.2.2.2 ∧ 0 < p.2 ∧ p.2 ≤ 1 / 2}]
      (fun p ↦ alg1TargetComplexity p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2, Filter.eventually_principal.mpr fun p hp ↦ ?_⟩
  exact alg1TotalComplexity_le hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2

private lemma eventually_alg1_params :
    ∀ᶠ p : (ℕ × ℕ × ℕ × ℕ) × ℝ in (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ),
      1 ≤ p.1.2.1 ∧ 1 ≤ p.1.2.2.1 ∧ 1 ≤ p.1.2.2.2 ∧ 0 < p.2 ∧ p.2 ≤ 1 / 2 := by
  have hM : ∀ᶠ p : (ℕ × ℕ × ℕ × ℕ) × ℝ in
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ), 1 ≤ p.1.2.1 :=
    (Filter.tendsto_fst.comp (Filter.tendsto_snd.comp Filter.tendsto_fst)).eventually
      (eventually_ge_atTop 1)
  have hN : ∀ᶠ p : (ℕ × ℕ × ℕ × ℕ) × ℝ in
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ), 1 ≤ p.1.2.2.1 :=
    (Filter.tendsto_fst.comp (Filter.tendsto_snd.comp (Filter.tendsto_snd.comp
      Filter.tendsto_fst))).eventually (eventually_ge_atTop 1)
  have hK : ∀ᶠ p : (ℕ × ℕ × ℕ × ℕ) × ℝ in
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ), 1 ≤ p.1.2.2.2 :=
    (Filter.tendsto_snd.comp (Filter.tendsto_snd.comp (Filter.tendsto_snd.comp
      Filter.tendsto_fst))).eventually (eventually_ge_atTop 1)
  have hε0 : ∀ᶠ p : (ℕ × ℕ × ℕ × ℕ) × ℝ in
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ), 0 < p.2 :=
    Filter.tendsto_snd.eventually eventually_mem_nhdsWithin
  have hε1 : ∀ᶠ p : (ℕ × ℕ × ℕ × ℕ) × ℝ in
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ), p.2 ≤ 1 / 2 :=
    Filter.tendsto_snd.eventually
      (((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
        nhdsWithin_le_nhds).mono fun _ h ↦ h.le)
  filter_upwards [hM, hN, hK, hε0, hε1] with p hm hn hk h0 h1
  exact ⟨hm, hn, hk, h0, h1⟩

/-- **Overall Algorithm 1 complexity (`IsBigO` along the asymptotic filter)**:
`alg1TotalComplexity = O(log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5}))` as `I_o, M, N, K → ∞` and
`ε → 0⁺`. -/
theorem alg1TotalComplexity_isBigO_atTop :
    (fun p : (ℕ × ℕ × ℕ × ℕ) × ℝ ↦
        alg1TotalComplexity p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) =O[
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ)]
      (fun p ↦ alg1TargetComplexity p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2, ?_⟩
  filter_upwards [eventually_alg1_params] with p ⟨hm, hn, hk, h0, h1⟩
  exact alg1TotalComplexity_le hm hn hk h0 h1

/-- Uniform pointwise dominance of Algorithm 2's total operation count by `8 I_s K N^3`. -/
theorem alg2TotalComplexity_le {Is K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) :
    ‖alg2TotalComplexity Is K N‖ ≤ 8 * ‖alg2TargetComplexity Is K N‖ := by
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hstep : alg2StepComplexity K N ≤ 4 * ((K : ℝ) * (N : ℝ) ^ 3) := by
    rw [alg2StepComplexity_apply]
    have hK1 : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by linarith
    have hN23 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith
    have h1 : ((K : ℝ) + 1) * (N : ℝ) ^ 3 ≤ 2 * (K : ℝ) * (N : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ (N : ℝ) ^ 3)
      linarith
    have h2 : ((K : ℝ) + 1) * (N : ℝ) ^ 2 ≤ 2 * (K : ℝ) * (N : ℝ) ^ 3 :=
      (mul_le_mul hK1 hN23 (by positivity) (by positivity)).trans_eq (by ring)
    linarith
  have htot : alg2TotalComplexity Is K N ≤ 8 * alg2TargetComplexity Is K N := by
    rw [alg2TotalComplexity_apply, alg2TargetComplexity_apply]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep zero_le_two)
      (Nat.cast_nonneg Is)
    linarith
  have htot_nn : 0 ≤ alg2TotalComplexity Is K N := by
    rw [alg2TotalComplexity_apply, alg2StepComplexity_apply]; positivity
  have htarg_nn : 0 ≤ alg2TargetComplexity Is K N := by
    rw [alg2TargetComplexity_apply]; positivity
  rwa [Real.norm_of_nonneg htot_nn, Real.norm_of_nonneg htarg_nn]

/-- **Overall Algorithm 2 complexity (`IsBigO` over the full parameter domain)**:
`alg2TotalComplexity Is K N = O(I_s K N^3)` uniformly over all `I_s ≥ 0` and `K, N ≥ 1`. -/
theorem alg2TotalComplexity_isBigO_principal :
    (fun p : ℕ × ℕ × ℕ ↦ alg2TotalComplexity p.1 p.2.1 p.2.2) =O[
      Filter.principal {p : ℕ × ℕ × ℕ | 1 ≤ p.2.1 ∧ 1 ≤ p.2.2}]
      (fun p ↦ alg2TargetComplexity p.1 p.2.1 p.2.2) := by
  rw [Asymptotics.isBigO_iff]
  exact ⟨8, Filter.eventually_principal.mpr fun p hp ↦ alg2TotalComplexity_le hp.1 hp.2⟩

/-- **Overall Algorithm 2 complexity (`IsBigO` along `atTop ×ˢ atTop ×ˢ atTop`)**:
`alg2TotalComplexity Is K N = O(I_s K N^3)` as `I_s, K, N → ∞`. -/
theorem alg2TotalComplexity_isBigO_atTop :
    (fun p : ℕ × ℕ × ℕ ↦ alg2TotalComplexity p.1 p.2.1 p.2.2) =O[
      atTop ×ˢ atTop ×ˢ atTop]
      (fun p ↦ alg2TargetComplexity p.1 p.2.1 p.2.2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, ?_⟩
  have hK : ∀ᶠ p : ℕ × ℕ × ℕ in atTop ×ˢ atTop ×ˢ atTop, 1 ≤ p.2.1 :=
    (Filter.tendsto_fst.comp Filter.tendsto_snd).eventually (eventually_ge_atTop 1)
  have hN : ∀ᶠ p : ℕ × ℕ × ℕ in atTop ×ˢ atTop ×ˢ atTop, 1 ≤ p.2.2 :=
    (Filter.tendsto_snd.comp Filter.tendsto_snd).eventually (eventually_ge_atTop 1)
  filter_upwards [hK, hN] with p hk hn
  exact alg2TotalComplexity_le hk hn

/-! ### 4. Operational `TimeM ℕ` Complexity Model and Functional Correctness -/

/-- Operational `TimeM ℕ` implementation of Algorithm 1's `ρ`-update (Eq. (14) clamped at `0`)
given precomputed equivalent channels `hBar k = equivChannel sys Ψ k`. -/
def alg1RhoUpdateM (sys : ActiveRISSystem) (hBar w : Fin sys.K → Fin sys.M → ℂ)
    (varpi : Fin sys.K → ℂ) : TimeM ℕ (Fin sys.K → ℝ) :=
  finTabulateM sys.K fun k ↦ do
    let ip ← vecStarDotM (hBar k) (w k)
    ✓[8] pure (Optimization.lagrangianDualRhoOpt (star (varpi k) * ip).re)

theorem alg1RhoUpdateM_ret (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) :
    (alg1RhoUpdateM sys (equivChannel sys Ψ) w varpi).ret =
      rhoUpdateSharp sys Ψ w varpi := by
  funext k
  simp [alg1RhoUpdateM, finTabulateM_ret, vecStarDotM_ret, rhoUpdateSharp_apply, fpXi_apply]

theorem alg1RhoUpdateM_time (sys : ActiveRISSystem) (hBar w : Fin sys.K → Fin sys.M → ℂ)
    (varpi : Fin sys.K → ℂ) :
    (alg1RhoUpdateM sys hBar w varpi).time = sys.K * (3 * sys.M + 8) := by
  simp [alg1RhoUpdateM, finTabulateM_time, vecStarDotM_time]

theorem alg1RhoUpdateM_time_le (sys : ActiveRISSystem) (hBar w : Fin sys.K → Fin sys.M → ℂ)
    (varpi : Fin sys.K → ℂ) (hM : 1 ≤ sys.M) :
    ((alg1RhoUpdateM sys hBar w varpi).time : ℝ) ≤ 11 * alg1RhoComplexity sys.K sys.M := by
  rw [alg1RhoUpdateM_time, alg1RhoComplexity_apply]
  have hMr : (1 : ℝ) ≤ sys.M := by exact_mod_cast hM
  have hKr : (0 : ℝ) ≤ sys.K := Nat.cast_nonneg _
  push_cast
  nlinarith

/-- Operational `TimeM ℕ` implementation of Algorithm 1's `ϖ`-update (Eq. (15)) given
precomputed equivalent channels `hBar` and diagonal RIS vector `ψ`. -/
def alg1VarpiUpdateM (sys : ActiveRISSystem) (hBar : Fin sys.K → Fin sys.M → ℂ)
    (psi : Fin sys.N → ℂ) (w : Fin sys.K → Fin sys.M → ℂ) (rho : Fin sys.K → ℝ) :
    TimeM ℕ (Fin sys.K → ℂ) :=
  finTabulateM sys.K fun k ↦ do
    let ips ← finTabulateM sys.K fun j ↦ vecStarDotM (hBar k) (w j)
    let denomSig ← finSumM (fun j ↦ do ✓[2] pure (‖ips j‖ ^ 2)) 1
    let psiHf ← finTabulateM sys.N fun n ↦ do ✓[2] pure (psi n * sys.f k n)
    let noiseSq ← vecNormSqM psiHf
    ✓[6] pure ((Real.sqrt (1 + rho k) : ℂ) * ips k /
      ((denomSig + noiseSq * sys.σvsq + sys.σsq : ℝ) : ℂ))

theorem alg1VarpiUpdateM_ret (sys : ActiveRISSystem) (psi : Fin sys.N → ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (rho : Fin sys.K → ℝ) :
    (alg1VarpiUpdateM sys (equivChannel sys (Matrix.diagonal (star psi))) psi w rho).ret =
      varpiUpdate sys (Matrix.diagonal (star psi)) w rho := by
  funext k
  have hvec : (fun n ↦ psi n * sys.f k n) = (Matrix.diagonal (star psi))ᴴ *ᵥ sys.f k := by
    ext n
    simp [Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]
  simp only [alg1VarpiUpdateM, finTabulateM_ret, TimeM.ret_bind, TimeM.ret_pure,
    vecStarDotM_ret, finSumM_ret, vecNormSqM_ret, varpiUpdate_apply]
  rw [hvec]

theorem alg1VarpiUpdateM_time (sys : ActiveRISSystem) (hBar : Fin sys.K → Fin sys.M → ℂ)
    (psi : Fin sys.N → ℂ) (w : Fin sys.K → Fin sys.M → ℂ) (rho : Fin sys.K → ℝ) :
    (alg1VarpiUpdateM sys hBar psi w rho).time =
      sys.K * (3 * sys.K * sys.M + 3 * sys.K + 5 * sys.N + 6) := by
  simp only [alg1VarpiUpdateM, finTabulateM_time, vecStarDotM_time, finSumM_time, vecNormSqM_time,
    TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, Finset.sum_const,
    Finset.card_fin, smul_eq_mul]
  ring

theorem alg1VarpiUpdateM_time_le (sys : ActiveRISSystem) (hBar : Fin sys.K → Fin sys.M → ℂ)
    (psi : Fin sys.N → ℂ) (w : Fin sys.K → Fin sys.M → ℂ) (rho : Fin sys.K → ℝ)
    (hM : 1 ≤ sys.M) (hN : 1 ≤ sys.N) :
    ((alg1VarpiUpdateM sys hBar psi w rho).time : ℝ) ≤
      11 * alg1VarpiComplexity sys.K sys.M sys.N := by
  rw [alg1VarpiUpdateM_time, alg1VarpiComplexity_apply]
  have hMr : (1 : ℝ) ≤ sys.M := by exact_mod_cast hM
  have hNr : (1 : ℝ) ≤ sys.N := by exact_mod_cast hN
  have hKr : (0 : ℝ) ≤ sys.K := Nat.cast_nonneg _
  push_cast
  nlinarith

/-- Operational `TimeM ℕ` assembly of equivalent channels `equivChannel sys Ψ`. -/
def alg1EquivChannelM (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) :
    TimeM ℕ (Fin sys.K → Fin sys.M → ℂ) := do
  let ΨH ← matConjTransposeM Ψ
  let GH ← matConjTransposeM sys.G
  finTabulateM sys.K fun k ↦ do
    let u ← matVecM ΨH (sys.f k)
    let v ← matVecM GH u
    vecAddM (sys.h k) v

theorem alg1EquivChannelM_ret (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) :
    (alg1EquivChannelM sys Ψ).ret = equivChannel sys Ψ := by
  funext k
  simp [alg1EquivChannelM, finTabulateM_ret, matConjTransposeM_ret, matVecM_ret, vecAddM_ret,
    equivChannel_apply]

theorem alg1EquivChannelM_time (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) :
    (alg1EquivChannelM sys Ψ).time =
      sys.N * sys.N + sys.N * sys.M + sys.K * (2 * sys.N * sys.N + 2 * sys.M * sys.N + sys.M) := by
  simp [alg1EquivChannelM, matConjTransposeM_time, finTabulateM_time, matVecM_time, vecAddM_time]
  ring

/-- Operational `TimeM ℕ` assembly of subproblem `(P_2)` data `(p2MatA, p2MatXi, p2VecB)`
from `hBar = equivChannel sys Ψ`. -/
def alg1BuildP2M (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (hBar : Fin sys.K → Fin sys.M → ℂ) (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    TimeM ℕ (Matrix (Fin sys.K × Fin sys.M) (Fin sys.K × Fin sys.M) ℂ ×
      Matrix (Fin sys.K × Fin sys.M) (Fin sys.K × Fin sys.M) ℂ ×
      (Fin sys.K × Fin sys.M → ℂ)) := do
  let sumA ← finSumM (fun k ↦ do
    let outer ← outerStarM (hBar k)
    matSmulM ((‖varpi k‖ ^ 2 : ℝ) : ℂ) outer) (sys.M * sys.M)
  let matA ← kronIdM (K := sys.K) sumA
  let ΨG ← matMulM Ψ sys.G
  let ΨH ← matConjTransposeM Ψ
  let GH ← matConjTransposeM sys.G
  let ΨHΨG ← matMulM ΨH ΨG
  let xiBlock ← matMulM GH ΨHΨG
  let matXi ← kronIdM (K := sys.K) xiBlock
  let bBlocks ← finTabulateM sys.K fun k ↦
    vecSmulM ((Real.sqrt (1 + rho k) : ℂ) * varpi k) (hBar k)
  pure (matA, matXi, stackVec bBlocks)

theorem alg1BuildP2M_ret (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    (alg1BuildP2M sys Ψ (equivChannel sys Ψ) rho varpi).ret =
      (p2MatA sys Ψ varpi, p2MatXi sys Ψ, p2VecB sys Ψ rho varpi) := by
  simp only [alg1BuildP2M, kronIdM_ret, TimeM.ret_bind, TimeM.ret_pure,
    finSumM_ret, outerStarM_ret, matSmulM_ret, matMulM_ret, matConjTransposeM_ret,
    finTabulateM_ret, vecSmulM_ret, p2MatA_apply, p2MatXi_apply, p2VecB_apply]
  simp only [Matrix.mul_assoc]

theorem alg1BuildP2M_time (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (hBar : Fin sys.K → Fin sys.M → ℂ) (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    (alg1BuildP2M sys Ψ hBar rho varpi).time =
      sys.K * (sys.M + 3 * sys.M * sys.M) + 2 * (sys.K * sys.K * (sys.M * sys.M)) +
        4 * sys.N * sys.M * sys.N + 2 * sys.M * sys.M * sys.N +
        sys.N * sys.N + sys.N * sys.M + sys.K * sys.M := by
  simp only [alg1BuildP2M, kronIdM_time, TimeM.time_bind, TimeM.time_pure,
    finSumM_time, outerStarM_time, matSmulM_time, matMulM_time, matConjTransposeM_time,
    finTabulateM_time, vecSmulM_time, add_zero]
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

/-- Operational `TimeM ℕ` assembly of subproblem `(P_3)` data
`(p3MatOmega, p3MatPi, p3VecUpsilon)`. -/
def alg1BuildP3M (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    TimeM ℕ (Matrix (Fin sys.N) (Fin sys.N) ℂ × Matrix (Fin sys.N) (Fin sys.N) ℂ ×
      (Fin sys.N → ℂ)) := do
  let gw ← finTabulateM sys.K fun j ↦ matVecM sys.G (w j)
  let omega1 ← finSumM (fun k ↦ do
    let d ← finTabulateM sys.N fun n ↦
      do ✓[3] pure (((‖varpi k‖ ^ 2 * sys.σvsq : ℝ) : ℂ) * (star (sys.f k n) * sys.f k n))
    pure (Matrix.diagonal d)) (sys.N * sys.N)
  let omega2 ← finSumM (fun k ↦ do
    let inner ← finSumM (fun j ↦ do
      let u ← finTabulateM sys.N fun n ↦ do ✓ pure (star (sys.f k n) * gw j n)
      outerStarM u) (sys.N * sys.N)
    matSmulM ((‖varpi k‖ ^ 2 : ℝ) : ℂ) inner) (sys.N * sys.N)
  let matOmega ← matAddM omega1 omega2
  let pi1 ← finSumM (fun k ↦ do
    let d ← finTabulateM sys.N fun n ↦ do ✓[2] pure (gw k n * star (gw k n))
    pure (Matrix.diagonal d)) (sys.N * sys.N)
  let pi2 ← matSmulM (sys.σvsq : ℂ) (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ)
  let matPi ← matAddM pi1 pi2
  let wSum ← finSumM (fun j ↦ outerStarM (w j)) (sys.M * sys.M)
  let ups1 ← finSumM (fun k ↦ do
    let v ← finTabulateM sys.N fun n ↦
      do ✓[2] pure (star (varpi k) * star (sys.f k n) * gw k n)
    vecSmulM (Real.sqrt (1 + rho k) : ℂ) v) sys.N
  let ups2 ← finSumM (fun k ↦ do
    let wh ← matVecM wSum (sys.h k)
    let gwh ← matVecM sys.G wh
    let fg ← finTabulateM sys.N fun n ↦ do ✓ pure (star (sys.f k n) * gwh n)
    vecSmulM ((‖varpi k‖ ^ 2 : ℝ) : ℂ) fg) sys.N
  let vecUps ← vecSubM ups1 ups2
  pure (matOmega, matPi, vecUps)

theorem alg1BuildP3M_ret (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    (alg1BuildP3M sys w rho varpi).ret =
      (p3MatOmega sys w varpi, p3MatPi sys w, p3VecUpsilon sys w rho varpi) := by
  have hom1 : (∑ k : Fin sys.K,
      Matrix.diagonal (fun n ↦ (((‖varpi k‖ ^ 2 * sys.σvsq : ℝ) : ℂ) *
        (star (sys.f k n) * sys.f k n)))) =
      ∑ k : Fin sys.K, ((‖varpi k‖ ^ 2 * sys.σvsq : ℝ) : ℂ) •
        (Matrix.diagonal (star (sys.f k)) * Matrix.diagonal (sys.f k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hom2 : (∑ k : Fin sys.K, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) • ∑ j : Fin sys.K,
      Matrix.vecMulVec (fun n ↦ star (sys.f k n) * (sys.G *ᵥ w j) n)
        (star fun n ↦ star (sys.f k n) * (sys.G *ᵥ w j) n)) =
      ∑ k : Fin sys.K, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) • ∑ j : Fin sys.K,
        Matrix.diagonal (star (sys.f k)) * sys.G *
          Matrix.vecMulVec (w j) (star (w j)) * sys.Gᴴ * Matrix.diagonal (sys.f k) := by
    refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    ext i l
    have hm_diag :
        (Matrix.diagonal (star (sys.f k)) * sys.G * Matrix.vecMulVec (w j) (star (w j)) *
          sys.Gᴴ * Matrix.diagonal (sys.f k)) i l =
        star (sys.f k i) *
          ((sys.G * Matrix.vecMulVec (w j) (star (w j)) * sys.Gᴴ) i l) * sys.f k l := by
      simp only [Matrix.mul_diagonal, Matrix.mul_assoc, Matrix.diagonal_mul, Pi.star_apply]
    rw [hm_diag]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul, Matrix.mulVec, dotProduct,
      star_sum, star_star, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hpi1 :
      (∑ k : Fin sys.K, Matrix.diagonal (fun n ↦ (sys.G *ᵥ w k) n * star ((sys.G *ᵥ w k) n))) =
      ∑ k : Fin sys.K, Matrix.diagonal (sys.G *ᵥ w k) * (Matrix.diagonal (sys.G *ᵥ w k))ᴴ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.diagonal_conjTranspose]
  have hup1 : (∑ k : Fin sys.K, (Real.sqrt (1 + rho k) : ℂ) •
      (fun n ↦ star (varpi k) * star (sys.f k n) * (sys.G *ᵥ w k) n)) =
      ∑ k : Fin sys.K, (Real.sqrt (1 + rho k) : ℂ) •
        (Matrix.diagonal (star (varpi k) • star (sys.f k)) *ᵥ (sys.G *ᵥ w k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (funext fun n ↦ ?_)
    rw [Matrix.mulVec_diagonal]
    simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul]
  have hup2 : (∑ k : Fin sys.K, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) • (fun n ↦
      star (sys.f k n) * (sys.G *ᵥ ((∑ j, Matrix.vecMulVec (w j) (star (w j))) *ᵥ sys.h k)) n)) =
      ∑ k : Fin sys.K, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) •
        (Matrix.diagonal (star (sys.f k)) *ᵥ
          (sys.G *ᵥ ((∑ j, Matrix.vecMulVec (w j) (star (w j))) *ᵥ sys.h k))) := by
    refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (funext fun n ↦ ?_)
    rw [Matrix.mulVec_diagonal]
    simp only [Pi.star_apply]
  simp only [alg1BuildP3M, TimeM.ret_bind, TimeM.ret_pure, finTabulateM_ret,
    matVecM_ret, finSumM_ret, outerStarM_ret, matSmulM_ret, matAddM_ret, vecSmulM_ret,
    vecSubM_ret, p3MatOmega_apply, p3MatPi_apply, p3VecUpsilon_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [hom1, hom2]
  · rw [hpi1]
  · rw [hup1, hup2]

theorem alg1BuildP3M_time (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    (alg1BuildP3M sys w rho varpi).time =
      sys.K * (2 * sys.N * sys.M) +
        (sys.K * (3 * sys.N + sys.N * sys.N) +
          (sys.K * (sys.K * (sys.N + (sys.N + sys.N * sys.N) + sys.N * sys.N) +
            sys.N * sys.N + sys.N * sys.N) +
          sys.N * sys.N)) +
        (sys.K * (2 * sys.N + sys.N * sys.N) + sys.N * sys.N + sys.N * sys.N) +
        sys.K * (sys.M + sys.M * sys.M + sys.M * sys.M) +
        sys.K * (2 * sys.N + sys.N + sys.N) +
        sys.K * (2 * sys.M * sys.M + 2 * sys.N * sys.M + sys.N + sys.N + sys.N) + sys.N := by
  simp only [alg1BuildP3M, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, finTabulateM_time,
    matVecM_time, finSumM_time, outerStarM_time, matSmulM_time, matAddM_time, vecSmulM_time,
    vecSubM_time, add_zero]
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

/-- Interior-point convex QCQP solver operation count (`Nat.ceil (log₂(1/ε)) * Nat.ceil √(d + m)
* stepFactor * d^3`) matching Section VI-B for dimension `d`, `m` quadratic constraints, and
accuracy tolerance `ε`. -/
def qcqpIpmOpCount (d m stepFactor : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (1 / ε)) * Nat.ceil (Real.sqrt (d + m)) * stepFactor * d ^ 3

lemma qcqpIpmOpCount_cast_le {d m stepFactor : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (qcqpIpmOpCount d m stepFactor ε : ℝ) ≤
      4 * (Real.logb 2 (1 / ε) * Real.sqrt (d + m) * stepFactor * (d : ℝ) ^ 3) := by
  have hlog : 1 ≤ Real.logb 2 (1 / ε) := one_le_logb_two_one_div hε0 hε1
  have hsq : 1 ≤ Real.sqrt (d + m) := by
    refine Real.one_le_sqrt.mpr ?_
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith [show (0 : ℝ) ≤ m by exact Nat.cast_nonneg m]
  have hc1 : (Nat.ceil (Real.logb 2 (1 / ε)) : ℝ) ≤ 2 * Real.logb 2 (1 / ε) := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.logb 2 (1 / ε))
    linarith
  have hc2 : (Nat.ceil (Real.sqrt (d + m)) : ℝ) ≤ 2 * Real.sqrt (d + m) := by
    have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((d : ℝ) + m))
    linarith
  rw [qcqpIpmOpCount]
  push_cast
  have h12 : (Nat.ceil (Real.logb 2 (1 / ε)) : ℝ) * Nat.ceil (Real.sqrt (d + m)) ≤
      (2 * Real.logb 2 (1 / ε)) * (2 * Real.sqrt (d + m)) :=
    mul_le_mul hc1 hc2 (by positivity) (by positivity)
  have h34 : 0 ≤ (stepFactor : ℝ) * (d : ℝ) ^ 3 := by positivity
  have hmul := mul_le_mul_of_nonneg_right h12 h34
  linarith [hmul, show (2 * Real.logb 2 (1 / ε)) * (2 * Real.sqrt (d + m)) *
      ((stepFactor : ℝ) * (d : ℝ) ^ 3) =
    4 * (Real.logb 2 (1 / ε) * Real.sqrt (d + m) * stepFactor * (d : ℝ) ^ 3) by ring]

private lemma reindex_inv_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℂ) :
    (Matrix.reindex e e A)⁻¹ = Matrix.reindex e e A⁻¹ := by
  by_cases hA : IsUnit A.det
  · have hAe : IsUnit (Matrix.reindex e e A).det := by
      simpa [Matrix.det_reindex_self] using hA
    refine Matrix.inv_eq_right_inv ?_
    calc
      Matrix.reindex e e A * Matrix.reindex e e A⁻¹ = Matrix.reindex e e (A * A⁻¹) := by
        ext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact e.symm.sum_comp fun k ↦ A (e.symm i) k * A⁻¹ k (e.symm j)
      _ = Matrix.reindex e e 1 := by rw [Matrix.mul_nonsing_inv _ hA]
      _ = 1 := by ext i j; simp [Matrix.one_apply]
  · have hAe : ¬ IsUnit (Matrix.reindex e e A).det := by
      simpa [Matrix.det_reindex_self] using hA
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hAe, Matrix.nonsing_inv_apply_not_isUnit _ hA]
    simp

/-- Operational `TimeM ℕ` KKT solve for `(P_2)` given `(matA, matXi, vecB)` and multipliers
`(λ₁, λ₂)`, charging `qcqpIpmOpCount` for the outer IPM multiplier search and using `matInvM` +
`matVecM` for `(A + λ₁ I_{KM} + λ₂ Ξ)^{-1} b`. -/
def alg1SolveP2M (sys : ActiveRISSystem) (ε : ℝ)
    (matA matXi : Matrix (Fin sys.K × Fin sys.M) (Fin sys.K × Fin sys.M) ℂ)
    (vecB : Fin sys.K × Fin sys.M → ℂ) (lam1 lam2 : ℝ) :
    TimeM ℕ (Fin sys.K → Fin sys.M → ℂ) := do
  let d := sys.K * sys.M
  let e := finProdFinEquiv (m := sys.K) (n := sys.M)
  let l1I ← matSmulM (lam1 : ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)
  let l2Xi ← matSmulM (lam2 : ℂ) (Matrix.reindex e e matXi)
  let s1 ← matAddM (Matrix.reindex e e matA) l1I
  let sMat ← matAddM s1 l2Xi
  let sInv ← matInvM sMat
  let v ← matVecM sInv (vecB ∘ e.symm)
  let _ ← TimeM.tick (qcqpIpmOpCount d 2 (1 + d) ε)
  pure (unstackVec (v ∘ e))

theorem alg1SolveP2M_ret (sys : ActiveRISSystem) (ε : ℝ)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ)
    (lam1 lam2 : ℝ) :
    (alg1SolveP2M sys ε (p2MatA sys Ψ varpi) (p2MatXi sys Ψ)
      (p2VecB sys Ψ rho varpi) lam1 lam2).ret =
      p2OptW sys Ψ rho varpi lam1 lam2 := by
  let e := finProdFinEquiv (m := sys.K) (n := sys.M)
  have hsMat :
      Matrix.reindex e e (p2MatA sys Ψ varpi) +
          (lam1 : ℂ) • (1 : Matrix (Fin (sys.K * sys.M)) (Fin (sys.K * sys.M)) ℂ) +
          (lam2 : ℂ) • Matrix.reindex e e (p2MatXi sys Ψ) =
        Matrix.reindex e e (p2SystemMatrix sys Ψ varpi lam1 lam2) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.one_apply, p2SystemMatrix_apply, smul_eq_mul, e.symm.injective.eq_iff]
  have hmul :
      ((Matrix.reindex e e (p2SystemMatrix sys Ψ varpi lam1 lam2))⁻¹ *ᵥ
          (p2VecB sys Ψ rho varpi ∘ e.symm)) ∘ e =
        (p2SystemMatrix sys Ψ varpi lam1 lam2)⁻¹ *ᵥ p2VecB sys Ψ rho varpi := by
    rw [reindex_inv_eq]
    funext p
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact e.symm.sum_comp fun q ↦
      (p2SystemMatrix sys Ψ varpi lam1 lam2)⁻¹ p q * p2VecB sys Ψ rho varpi q
  simp only [alg1SolveP2M, TimeM.ret_bind, TimeM.ret_pure, matSmulM_ret,
    matAddM_ret, matInvM_ret, matVecM_ret, p2OptW_apply]
  change unstackVec
      (((Matrix.reindex e e (p2MatA sys Ψ varpi) +
          (lam1 : ℂ) • (1 : Matrix (Fin (sys.K * sys.M)) (Fin (sys.K * sys.M)) ℂ) +
          (lam2 : ℂ) • Matrix.reindex e e (p2MatXi sys Ψ))⁻¹ *ᵥ
          (p2VecB sys Ψ rho varpi ∘ e.symm)) ∘ e) =
    unstackVec ((p2SystemMatrix sys Ψ varpi lam1 lam2)⁻¹ *ᵥ p2VecB sys Ψ rho varpi)
  rw [hsMat, hmul]

theorem alg1SolveP2M_time (sys : ActiveRISSystem) (ε : ℝ)
    (matA matXi : Matrix (Fin sys.K × Fin sys.M) (Fin sys.K × Fin sys.M) ℂ)
    (vecB : Fin sys.K × Fin sys.M → ℂ) (lam1 lam2 : ℝ) :
    (alg1SolveP2M sys ε matA matXi vecB lam1 lam2).time =
      2 * (sys.K * sys.M) ^ 3 + 6 * ((sys.K * sys.M) * (sys.K * sys.M)) +
        qcqpIpmOpCount (sys.K * sys.M) 2 (1 + sys.K * sys.M) ε := by
  simp only [alg1SolveP2M, TimeM.time_bind, TimeM.time_pure, TimeM.time_tick, matSmulM_time,
    matAddM_time, matInvM_time, matVecM_time, add_zero]
  ring

/-- Operational `TimeM ℕ` KKT solve for `(P_3)` given `(matOmega, matPi, vecUps)` and multiplier
`μ`, charging `qcqpIpmOpCount` for the outer IPM multiplier search and using `matInvM` + `matVecM`
for `(Ω + μ Π)^{-1} υ`. -/
def alg1SolveP3M (sys : ActiveRISSystem) (ε : ℝ)
    (matOmega matPi : Matrix (Fin sys.N) (Fin sys.N) ℂ) (vecUps : Fin sys.N → ℂ) (mu : ℝ) :
    TimeM ℕ (Fin sys.N → ℂ) := do
  let muPi ← matSmulM (mu : ℂ) matPi
  let sMat ← matAddM matOmega muPi
  let sInv ← matInvM sMat
  let psiNext ← matVecM sInv vecUps
  let _ ← TimeM.tick (qcqpIpmOpCount sys.N 1 (1 + 2 * sys.N) ε)
  pure psiNext

theorem alg1SolveP3M_ret (sys : ActiveRISSystem) (ε : ℝ) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) (mu : ℝ) :
    (alg1SolveP3M sys ε (p3MatOmega sys w varpi) (p3MatPi sys w)
      (p3VecUpsilon sys w rho varpi) mu).ret =
      p3OptPsi sys w rho varpi mu := by
  simp [alg1SolveP3M, matSmulM_ret, matAddM_ret, matInvM_ret, matVecM_ret,
    p3OptPsi_apply, p3SystemMatrix_apply]

theorem alg1SolveP3M_time (sys : ActiveRISSystem) (ε : ℝ)
    (matOmega matPi : Matrix (Fin sys.N) (Fin sys.N) ℂ) (vecUps : Fin sys.N → ℂ) (mu : ℝ) :
    (alg1SolveP3M sys ε matOmega matPi vecUps mu).time =
      2 * sys.N ^ 3 + 4 * (sys.N * sys.N) + qcqpIpmOpCount sys.N 1 (1 + 2 * sys.N) ε := by
  simp only [alg1SolveP3M, TimeM.time_bind, TimeM.time_pure, TimeM.time_tick, matSmulM_time,
    matAddM_time, matInvM_time, matVecM_time, add_zero]
  ring

/-- Pure mathematical one-iteration state transition `(ψ, w, ϖ) ↦ (ψ', w', ρ', ϖ')` of Algorithm 1
given multipliers `(λ₁, λ₂, μ)`. -/
def alg1Step (sys : ActiveRISSystem) (psi : Fin sys.N → ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) (lam1 lam2 mu : ℝ) :
    (Fin sys.N → ℂ) × (Fin sys.K → Fin sys.M → ℂ) × (Fin sys.K → ℝ) × (Fin sys.K → ℂ) :=
  let Ψ := Matrix.diagonal (star psi)
  let rhoNext := rhoUpdateSharp sys Ψ w varpi
  let varpiNext := varpiUpdate sys Ψ w rhoNext
  let wNext := p2OptW sys Ψ rhoNext varpiNext lam1 lam2
  let psiNext := p3OptPsi sys wNext rhoNext varpiNext mu
  (psiNext, wNext, rhoNext, varpiNext)

/-- Operational `TimeM ℕ` execution of one full iteration of Algorithm 1: executes
`alg1EquivChannelM`, `alg1RhoUpdateM`, `alg1VarpiUpdateM`, `alg1BuildP2M` + `alg1SolveP2M`, and
`alg1BuildP3M` + `alg1SolveP3M`, returning `(ψNext, wNext, ρNext, ϖNext)`. -/
def alg1IterM (sys : ActiveRISSystem) (ε : ℝ) (psi : Fin sys.N → ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) (lam1 lam2 mu : ℝ) :
    TimeM ℕ ((Fin sys.N → ℂ) × (Fin sys.K → Fin sys.M → ℂ) ×
      (Fin sys.K → ℝ) × (Fin sys.K → ℂ)) := do
  let Ψ := Matrix.diagonal (star psi)
  let hBar ← alg1EquivChannelM sys Ψ
  let rhoNext ← alg1RhoUpdateM sys hBar w varpi
  let varpiNext ← alg1VarpiUpdateM sys hBar psi w rhoNext
  let p2Data ← alg1BuildP2M sys Ψ hBar rhoNext varpiNext
  let wNext ← alg1SolveP2M sys ε p2Data.1 p2Data.2.1 p2Data.2.2 lam1 lam2
  let p3Data ← alg1BuildP3M sys wNext rhoNext varpiNext
  let psiNext ← alg1SolveP3M sys ε p3Data.1 p3Data.2.1 p3Data.2.2 mu
  pure (psiNext, wNext, rhoNext, varpiNext)

theorem alg1IterM_ret (sys : ActiveRISSystem) (ε : ℝ) (psi : Fin sys.N → ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) (lam1 lam2 mu : ℝ) :
    (alg1IterM sys ε psi w varpi lam1 lam2 mu).ret =
      alg1Step sys psi w varpi lam1 lam2 mu := by
  simp only [alg1IterM, alg1Step, TimeM.ret_bind, TimeM.ret_pure, alg1EquivChannelM_ret,
    alg1RhoUpdateM_ret, alg1VarpiUpdateM_ret, alg1BuildP2M_ret, alg1SolveP2M_ret,
    alg1BuildP3M_ret, alg1SolveP3M_ret]

private def alg1IterStepTime (sys : ActiveRISSystem) (ε : ℝ) : ℕ :=
  2 * (sys.K * sys.M) ^ 3 + 2 * sys.N ^ 3 +
    8 * (sys.M ^ 2 * sys.K ^ 2) + 2 * (sys.N ^ 2 * sys.K ^ 2) + 9 * sys.N ^ 2 +
    2 * (sys.M * sys.N) + 6 * (sys.N ^ 2 * sys.K) + 6 * (sys.M * sys.N * sys.K) +
    7 * (sys.M * sys.K) + 14 * sys.K + 3 * (sys.M * sys.K ^ 2) + 3 * sys.K ^ 2 +
    17 * (sys.N * sys.K) + 7 * (sys.M ^ 2 * sys.K) + 4 * (sys.M * sys.N ^ 2) +
    2 * (sys.M ^ 2 * sys.N) + 2 * (sys.N * sys.K ^ 2) + sys.N +
    qcqpIpmOpCount (sys.K * sys.M) 2 (1 + sys.K * sys.M) ε +
    qcqpIpmOpCount sys.N 1 (1 + 2 * sys.N) ε

private lemma alg1IterM_time (sys : ActiveRISSystem) (ε : ℝ) (psi : Fin sys.N → ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) (lam1 lam2 mu : ℝ) :
    (alg1IterM sys ε psi w varpi lam1 lam2 mu).time = alg1IterStepTime sys ε := by
  simp only [alg1IterM, alg1IterStepTime, TimeM.time_bind, TimeM.time_pure, alg1EquivChannelM_time,
    alg1RhoUpdateM_time, alg1VarpiUpdateM_time, alg1BuildP2M_time, alg1SolveP2M_time,
    alg1BuildP3M_time, alg1SolveP3M_time, add_zero]
  ring

/-- Operational `TimeM ℕ` execution of `I_o` threaded iterations of Algorithm 1 under multiplier
sequences `(λ₁, λ₂, μ)`. -/
def alg1RunM (sys : ActiveRISSystem) (ε : ℝ) (Io : ℕ) (lam1 lam2 mu : ℕ → ℝ)
    (psi₀ : Fin sys.N → ℂ) (w₀ : Fin sys.K → Fin sys.M → ℂ)
    (rho₀ : Fin sys.K → ℝ) (varpi₀ : Fin sys.K → ℂ) :
    TimeM ℕ ((Fin sys.N → ℂ) × (Fin sys.K → Fin sys.M → ℂ) ×
      (Fin sys.K → ℝ) × (Fin sys.K → ℂ)) :=
  match Io with
  | 0 => pure (psi₀, w₀, rho₀, varpi₀)
  | Io + 1 => do
    let st ← alg1RunM sys ε Io lam1 lam2 mu psi₀ w₀ rho₀ varpi₀
    alg1IterM sys ε st.1 st.2.1 st.2.2.2 (lam1 Io) (lam2 Io) (mu Io)

/-- Mathematical `I_o`-fold iterate of `alg1Step`. -/
def alg1RunSpec (sys : ActiveRISSystem) (Io : ℕ) (lam1 lam2 mu : ℕ → ℝ)
    (psi₀ : Fin sys.N → ℂ) (w₀ : Fin sys.K → Fin sys.M → ℂ)
    (rho₀ : Fin sys.K → ℝ) (varpi₀ : Fin sys.K → ℂ) :
    (Fin sys.N → ℂ) × (Fin sys.K → Fin sys.M → ℂ) × (Fin sys.K → ℝ) × (Fin sys.K → ℂ) :=
  match Io with
  | 0 => (psi₀, w₀, rho₀, varpi₀)
  | Io + 1 =>
    let st := alg1RunSpec sys Io lam1 lam2 mu psi₀ w₀ rho₀ varpi₀
    alg1Step sys st.1 st.2.1 st.2.2.2 (lam1 Io) (lam2 Io) (mu Io)

theorem alg1RunM_ret (sys : ActiveRISSystem) (ε : ℝ) (Io : ℕ) (lam1 lam2 mu : ℕ → ℝ)
    (psi₀ : Fin sys.N → ℂ) (w₀ : Fin sys.K → Fin sys.M → ℂ)
    (rho₀ : Fin sys.K → ℝ) (varpi₀ : Fin sys.K → ℂ) :
    (alg1RunM sys ε Io lam1 lam2 mu psi₀ w₀ rho₀ varpi₀).ret =
      alg1RunSpec sys Io lam1 lam2 mu psi₀ w₀ rho₀ varpi₀ := by
  induction Io with
  | zero => simp [alg1RunM, alg1RunSpec]
  | succ Io ih =>
    simp only [alg1RunM, alg1RunSpec, TimeM.ret_bind, ih, alg1IterM_ret]

theorem alg1RunM_ret_eq_traj (sys : ActiveRISSystem) (ε : ℝ) (Io : ℕ)
    (traj : Alg1Trajectory sys)
    (hp2 : ∀ t, (p2SystemMatrix sys (Matrix.diagonal (star (traj.psi t)))
      (traj.varpi (t + 1)) (traj.lam1 t) (traj.lam2 t)).PosDef)
    (hp3 : ∀ t, (p3SystemMatrix sys (traj.w (t + 1)) (traj.varpi (t + 1))
      (traj.mu t)).PosDef) :
    (alg1RunM sys ε Io traj.lam1 traj.lam2 traj.mu
      (traj.psi 0) (traj.w 0) (traj.rho 0) (traj.varpi 0)).ret =
      (traj.psi Io, traj.w Io, traj.rho Io, traj.varpi Io) := by
  rw [alg1RunM_ret]
  induction Io with
  | zero => rfl
  | succ t ih =>
    simp only [alg1RunSpec, ih, alg1Step]
    have hrho : rhoUpdateSharp sys (Matrix.diagonal (star (traj.psi t))) (traj.w t)
        (traj.varpi t) = traj.rho (t + 1) := (traj.hrho_step t).symm
    have hvarpi : varpiUpdate sys (Matrix.diagonal (star (traj.psi t))) (traj.w t)
        (traj.rho (t + 1)) = traj.varpi (t + 1) := (traj.hvarpi_step t).symm
    have hdet2 : IsUnit (p2SystemMatrix sys (Matrix.diagonal (star (traj.psi t)))
        (traj.varpi (t + 1)) (traj.lam1 t) (traj.lam2 t)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hp2 t).isUnit
    have hw : p2OptW sys (Matrix.diagonal (star (traj.psi t))) (traj.rho (t + 1))
        (traj.varpi (t + 1)) (traj.lam1 t) (traj.lam2 t) = traj.w (t + 1) := by
      have hst := congrArg
        ((p2SystemMatrix sys (Matrix.diagonal (star (traj.psi t))) (traj.varpi (t + 1))
          (traj.lam1 t) (traj.lam2 t))⁻¹ *ᵥ ·) (traj.hstat_w t)
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet2, Matrix.one_mulVec] at hst
      rw [p2OptW_apply, ← hst, unstackVec_stackVec]
    have hdet3 : IsUnit (p3SystemMatrix sys (traj.w (t + 1)) (traj.varpi (t + 1))
        (traj.mu t)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hp3 t).isUnit
    have hpsi : p3OptPsi sys (traj.w (t + 1)) (traj.rho (t + 1))
        (traj.varpi (t + 1)) (traj.mu t) = traj.psi (t + 1) := by
      have hst := congrArg
        ((p3SystemMatrix sys (traj.w (t + 1)) (traj.varpi (t + 1)) (traj.mu t))⁻¹ *ᵥ ·)
        (traj.hstat_psi t)
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet3, Matrix.one_mulVec] at hst
      rw [p3OptPsi_apply, ← hst]
    rw [hrho, hvarpi, hw, hpsi]

private lemma alg1RunM_time (sys : ActiveRISSystem) (ε : ℝ) (Io : ℕ) (lam1 lam2 mu : ℕ → ℝ)
    (psi₀ : Fin sys.N → ℂ) (w₀ : Fin sys.K → Fin sys.M → ℂ)
    (rho₀ : Fin sys.K → ℝ) (varpi₀ : Fin sys.K → ℂ) :
    (alg1RunM sys ε Io lam1 lam2 mu psi₀ w₀ rho₀ varpi₀).time =
      Io * alg1IterStepTime sys ε := by
  induction Io with
  | zero => simp [alg1RunM]
  | succ Io ih =>
    simp only [alg1RunM, TimeM.time_bind, ih, alg1IterM_time]
    ring

theorem alg1RunM_time_le (sys : ActiveRISSystem) (hM : 1 ≤ sys.M) (hN : 1 ≤ sys.N)
    (hK : 1 ≤ sys.K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (Io : ℕ)
    (lam1 lam2 mu : ℕ → ℝ) (psi₀ : Fin sys.N → ℂ) (w₀ : Fin sys.K → Fin sys.M → ℂ)
    (rho₀ : Fin sys.K → ℝ) (varpi₀ : Fin sys.K → ℂ) :
    ((alg1RunM sys ε Io lam1 lam2 mu psi₀ w₀ rho₀ varpi₀).time : ℝ) ≤
      (101 + 8 * Real.sqrt 3 + 12 * Real.sqrt 2) *
        alg1TargetComplexity Io sys.M sys.N sys.K ε := by
  have hM_ge : (1 : ℝ) ≤ sys.M := by exact_mod_cast hM
  have hN_ge : (1 : ℝ) ≤ sys.N := by exact_mod_cast hN
  have hK_ge : (1 : ℝ) ≤ sys.K := by exact_mod_cast hK
  have hlog : 1 ≤ Real.logb 2 (1 / ε) := one_le_logb_two_one_div hε0 hε1
  let S : ℝ := (sys.M : ℝ) ^ (4.5 : ℝ) * (sys.K : ℝ) ^ (4.5 : ℝ) + (sys.N : ℝ) ^ (4.5 : ℝ)
  have hS_pos : 0 ≤ S := by positivity
  have hMK4 : ((sys.M : ℝ) * sys.K) ^ 4 ≤ (sys.M : ℝ) ^ (4.5 : ℝ) * (sys.K : ℝ) ^ (4.5 : ℝ) := by
    have h1 : (sys.M : ℝ) ^ 4 ≤ (sys.M : ℝ) ^ (4.5 : ℝ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hM_ge (by norm_num)
    have h2 : (sys.K : ℝ) ^ 4 ≤ (sys.K : ℝ) ^ (4.5 : ℝ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hK_ge (by norm_num)
    nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
  have hN4 : (sys.N : ℝ) ^ 4 ≤ (sys.N : ℝ) ^ (4.5 : ℝ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN_ge (by norm_num)
  have hM2N2K2 : (sys.M : ℝ) ^ 2 * (sys.N : ℝ) ^ 2 * (sys.K : ℝ) ^ 2 ≤ S := by
    have h1 : ((sys.M : ℝ) * sys.K) ^ 2 * (sys.N : ℝ) ^ 2 ≤
        ((sys.M : ℝ) * sys.K) ^ 4 + (sys.N : ℝ) ^ 4 := by
      nlinarith [sq_nonneg (((sys.M : ℝ) * sys.K) ^ 2 - (sys.N : ℝ) ^ 2)]
    dsimp only [S]
    linarith [h1, hMK4, hN4, show (sys.M : ℝ) ^ 2 * (sys.N : ℝ) ^ 2 * (sys.K : ℝ) ^ 2 =
      ((sys.M : ℝ) * sys.K) ^ 2 * (sys.N : ℝ) ^ 2 by ring]
  have hle (a b c : ℕ) (ha : a ≤ 2 := by omega) (hb : b ≤ 2 := by omega)
      (hc : c ≤ 2 := by omega) : (sys.M : ℝ) ^ a * (sys.N : ℝ) ^ b * (sys.K : ℝ) ^ c ≤ S :=
    (mul_le_mul (mul_le_mul (pow_le_pow_right₀ hM_ge ha) (pow_le_pow_right₀ hN_ge hb)
      (by positivity) (by positivity)) (pow_le_pow_right₀ hK_ge hc)
      (by positivity) (by positivity)).trans hM2N2K2
  have hMK3 : ((sys.K : ℝ) * sys.M) ^ 3 ≤ S := by
    have hpow : ((sys.K : ℝ) * sys.M) ^ 3 ≤ ((sys.M : ℝ) * sys.K) ^ 4 := by
      rw [mul_comm (sys.K : ℝ) (sys.M : ℝ)]
      exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hM_ge hK_ge) (by omega)
    have hnn : (0 : ℝ) ≤ (sys.N : ℝ) ^ (4.5 : ℝ) := by positivity
    dsimp only [S]; linarith
  have hN3 : (sys.N : ℝ) ^ 3 ≤ S := by
    have hpow := pow_le_pow_right₀ hN_ge (by omega : 3 ≤ 4)
    have hnn : (0 : ℝ) ≤ (sys.M : ℝ) ^ (4.5 : ℝ) * (sys.K : ℝ) ^ (4.5 : ℝ) := by positivity
    dsimp only [S]; linarith
  have hIpmW : (qcqpIpmOpCount (sys.K * sys.M) 2 (1 + sys.K * sys.M) ε : ℝ) ≤
      8 * Real.sqrt 3 * (Real.logb 2 (1 / ε) * S) := by
    have h1 := qcqpIpmOpCount_cast_le (d := sys.K * sys.M) (m := 2)
      (stepFactor := 1 + sys.K * sys.M) (Nat.mul_pos hK hM) hε0 hε1
    have h2 : Real.logb 2 (1 / ε) * Real.sqrt (((sys.K * sys.M : ℕ) : ℝ) + 2) *
        ((1 + sys.K * sys.M : ℕ) : ℝ) * ((sys.K * sys.M : ℕ) : ℝ) ^ 3 =
        alg1WComplexity sys.M sys.K ε := by
      rw [alg1WComplexity_apply]
      push_cast
      rw [mul_comm (sys.K : ℝ) (sys.M : ℝ)]
      ring
    have h3 := (alg1WComplexity_le hM hK hε0 hε1).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ (sys.N : ℝ) ^ (4.5 : ℝ)))
        (by linarith)) (by positivity))
    dsimp only [S] at h3 ⊢; simp only [Nat.cast_ofNat] at h1; rw [h2] at h1; linarith
  have hIpmPsi : (qcqpIpmOpCount sys.N 1 (1 + 2 * sys.N) ε : ℝ) ≤
      12 * Real.sqrt 2 * (Real.logb 2 (1 / ε) * S) := by
    have h1 := qcqpIpmOpCount_cast_le (d := sys.N) (m := 1)
      (stepFactor := 1 + 2 * sys.N) hN hε0 hε1
    have h2 : Real.logb 2 (1 / ε) * Real.sqrt ((sys.N : ℝ) + 1) *
        ((1 + 2 * sys.N : ℕ) : ℝ) * (sys.N : ℝ) ^ 3 = alg1PsiComplexity sys.N ε := by
      rw [alg1PsiComplexity_apply]; push_cast; ring
    have h3 := (alg1PsiComplexity_le hN hε0 hε1).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ (sys.M : ℝ) ^ (4.5 : ℝ) *
          (sys.K : ℝ) ^ (4.5 : ℝ))) (by linarith)) (by positivity))
    dsimp only [S] at h3 ⊢; simp only [Nat.cast_one] at h1; rw [h2] at h1; linarith
  have hS_log : S ≤ Real.logb 2 (1 / ε) * S := by nlinarith
  have hpoly : (alg1IterStepTime sys ε : ℝ) -
      (qcqpIpmOpCount (sys.K * sys.M) 2 (1 + sys.K * sys.M) ε : ℝ) -
      (qcqpIpmOpCount sys.N 1 (1 + 2 * sys.N) ε : ℝ) ≤ 101 * S := by
    simp only [alg1IterStepTime]; push_cast
    have h220 := hle 2 0 2; have h022 := hle 0 2 2; have h020 := hle 0 2 0
    have h110 := hle 1 1 0; have h021 := hle 0 2 1; have h111 := hle 1 1 1
    have h101 := hle 1 0 1; have h001 := hle 0 0 1; have h102 := hle 1 0 2
    have h002 := hle 0 0 2; have h011 := hle 0 1 1; have h201 := hle 2 0 1
    have h120 := hle 1 2 0; have h210 := hle 2 1 0; have h012 := hle 0 1 2
    have h010 := hle 0 1 0
    simp only [pow_zero, pow_one, one_mul, mul_one] at h220 h022 h020 h110 h021 h111 h101 h001
    simp only [pow_zero, pow_one, one_mul, mul_one] at h102 h002 h011 h201 h120 h210 h012 h010
    linarith
  have hiter_raw : (alg1IterStepTime sys ε : ℝ) ≤
      (101 + 8 * Real.sqrt 3 + 12 * Real.sqrt 2) * (Real.logb 2 (1 / ε) * S) := by linarith
  rw [alg1RunM_time, Nat.cast_mul, alg1TargetComplexity_apply]
  have hmul := mul_le_mul_of_nonneg_left hiter_raw (Nat.cast_nonneg Io)
  dsimp only [S] at hmul
  linarith [hmul, show (Io : ℝ) * ((101 + 8 * Real.sqrt 3 + 12 * Real.sqrt 2) *
      (Real.logb 2 (1 / ε) * ((sys.M : ℝ) ^ (4.5 : ℝ) * (sys.K : ℝ) ^ (4.5 : ℝ) +
        (sys.N : ℝ) ^ (4.5 : ℝ)))) =
    (101 + 8 * Real.sqrt 3 + 12 * Real.sqrt 2) * (Real.logb 2 (1 / ε) * (Io : ℝ) *
      ((sys.M : ℝ) ^ (4.5 : ℝ) * (sys.K : ℝ) ^ (4.5 : ℝ) + (sys.N : ℝ) ^ (4.5 : ℝ))) by ring]

/-- **Operational Algorithm 1 complexity (`IsBigO` along the asymptotic filter)**:
for any family of systems, multiplier sequences, and initial iterates, `(alg1RunM ...).time` is
`O(log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5}))` as `I_o, M, N, K → ∞` and `ε → 0⁺`. -/
theorem alg1RunM_time_isBigO_atTop
    (sysOf : ℕ → ℕ → ℕ → ActiveRISSystem)
    (hdim : ∀ M N K, (sysOf M N K).M = M ∧ (sysOf M N K).N = N ∧ (sysOf M N K).K = K)
    (lam1 lam2 mu : ℕ → ℕ → ℕ → ℕ → ℝ)
    (psi₀ : ∀ M N K, Fin (sysOf M N K).N → ℂ)
    (w₀ : ∀ M N K, Fin (sysOf M N K).K → Fin (sysOf M N K).M → ℂ)
    (rho₀ : ∀ M N K, Fin (sysOf M N K).K → ℝ)
    (varpi₀ : ∀ M N K, Fin (sysOf M N K).K → ℂ) :
    (fun p : (ℕ × ℕ × ℕ × ℕ) × ℝ ↦
        ((alg1RunM (sysOf p.1.2.1 p.1.2.2.1 p.1.2.2.2) p.2 p.1.1
          (lam1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) (lam2 p.1.2.1 p.1.2.2.1 p.1.2.2.2)
          (mu p.1.2.1 p.1.2.2.1 p.1.2.2.2)
          (psi₀ p.1.2.1 p.1.2.2.1 p.1.2.2.2) (w₀ p.1.2.1 p.1.2.2.1 p.1.2.2.2)
          (rho₀ p.1.2.1 p.1.2.2.1 p.1.2.2.2) (varpi₀ p.1.2.1 p.1.2.2.1 p.1.2.2.2)).time : ℝ)) =O[
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ)]
      (fun p ↦ alg1TargetComplexity p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨101 + 8 * Real.sqrt 3 + 12 * Real.sqrt 2, ?_⟩
  filter_upwards [eventually_alg1_params] with p ⟨hm, hn, hk, h0, h1⟩
  obtain ⟨hdM, hdN, hdK⟩ := hdim p.1.2.1 p.1.2.2.1 p.1.2.2.2
  have hbd := alg1RunM_time_le (sysOf p.1.2.1 p.1.2.2.1 p.1.2.2.2)
    (hdM.symm ▸ hm) (hdN.symm ▸ hn) (hdK.symm ▸ hk) h0 h1 p.1.1
    (lam1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) (lam2 p.1.2.1 p.1.2.2.1 p.1.2.2.2)
    (mu p.1.2.1 p.1.2.2.1 p.1.2.2.2)
    (psi₀ p.1.2.1 p.1.2.2.1 p.1.2.2.2) (w₀ p.1.2.1 p.1.2.2.1 p.1.2.2.2)
    (rho₀ p.1.2.1 p.1.2.2.1 p.1.2.2.2) (varpi₀ p.1.2.1 p.1.2.2.1 p.1.2.2.2)
  have htarg_eq : alg1TargetComplexity p.1.1 (sysOf p.1.2.1 p.1.2.2.1 p.1.2.2.2).M
      (sysOf p.1.2.1 p.1.2.2.1 p.1.2.2.2).N (sysOf p.1.2.1 p.1.2.2.1 p.1.2.2.2).K p.2 =
      alg1TargetComplexity p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 := by
    rw [hdM, hdN, hdK]
  rw [htarg_eq] at hbd
  have htarg_nn : 0 ≤ alg1TargetComplexity p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 := by
    rw [alg1TargetComplexity_apply]
    have hlog_nn : 0 ≤ Real.logb 2 (1 / p.2) :=
      le_trans zero_le_one (one_le_logb_two_one_div h0 h1)
    positivity
  rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg htarg_nn]

/-- Operational `TimeM ℕ` precomputation of `(siMatrixHk sys H k)ᴴ` for `k : Fin sys.K`. -/
def siMatrixHkHPrecomputeM (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) :
    TimeM ℕ (Fin sys.K → Matrix (Fin sys.N) (Fin sys.N) ℂ) := do
  let HH ← matConjTransposeM H
  finTabulateM sys.K fun k ↦ do
    let fkInv ← finTabulateM sys.N fun n ↦ do ✓ pure (sys.f k n)⁻¹
    let leftScaled ← diagMulM fkInv HH
    mulDiagM leftScaled (sys.f k)

theorem siMatrixHkHPrecomputeM_ret (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) :
    (siMatrixHkHPrecomputeM sys H).ret = fun k ↦ (siMatrixHk sys H k)ᴴ := by
  funext k
  simp only [siMatrixHkHPrecomputeM, TimeM.ret_bind, TimeM.ret_pure, finTabulateM_ret,
    matConjTransposeM_ret, diagMulM_ret, mulDiagM_ret, siMatrixHk_conjTranspose]

theorem siMatrixHkHPrecomputeM_time (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) :
    (siMatrixHkHPrecomputeM sys H).time =
      sys.N * sys.N + sys.K * (sys.N + 2 * (sys.N * sys.N)) := by
  simp only [siMatrixHkHPrecomputeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    matConjTransposeM_time, finTabulateM_time, diagMulM_time, mulDiagM_time, add_zero,
    Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

/-- Operational `TimeM ℕ` implementation of Algorithm 2's `φ`-update (Eq. (30)) given
precomputed `HkH k = (siMatrixHk sys H k)ᴴ`. -/
def alg2PhiUpdateM (sys : ActiveRISSystem) (HkH : Fin sys.K → Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ' : Fin sys.N → ℂ) : TimeM ℕ (Fin sys.N → ℂ) := do
  let bs ← finTabulateM sys.K fun k ↦ do
    let dH ← diagMulM φ' (HkH k)
    matAddM 1 dH
  let bHs ← finTabulateM sys.K fun k ↦ matConjTransposeM (bs k)
  let gramSum ← finSumM (fun k ↦ matMulM (bHs k) (bs k)) (sys.N * sys.N)
  let gramAvg ← matSmulM (1 / (sys.K : ℂ)) gramSum
  let zetaEye ← matSmulM (ζ : ℂ) (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ)
  let phiMat ← matAddM gramAvg zetaEye
  let rhsSum ← finSumM (fun k ↦ matVecM (bHs k) ψOpt) sys.N
  let rhsAvg ← vecSmulM (1 / (sys.K : ℂ)) rhsSum
  let zetaPhiP ← vecSmulM (ζ : ℂ) φ'
  let phiRHS ← vecAddM zetaPhiP rhsAvg
  let phiMatInv ← matInvM phiMat
  matVecM phiMatInv phiRHS

theorem alg2PhiUpdateM_ret (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ' : Fin sys.N → ℂ) :
    (alg2PhiUpdateM sys (fun k ↦ (siMatrixHk sys H k)ᴴ) ψOpt ζ φ').ret =
      siPhiUpdate sys H ψOpt ζ φ' := by
  simp [alg2PhiUpdateM, finTabulateM_ret, diagMulM_ret, matAddM_ret, matConjTransposeM_ret,
    finSumM_ret, matMulM_ret, matSmulM_ret, matVecM_ret, vecSmulM_ret, vecAddM_ret, matInvM_ret,
    siPhiUpdate_apply, siPhiMatrix_apply, siPhiRHS_apply, siMatB_apply]

theorem alg2PhiUpdateM_time (sys : ActiveRISSystem)
    (HkH : Fin sys.K → Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    (ζ : ℝ) (φ' : Fin sys.N → ℂ) :
    (alg2PhiUpdateM sys HkH ψOpt ζ φ').time =
      2 * sys.K * sys.N ^ 3 + 2 * sys.N ^ 3 +
        (6 * sys.K * sys.N ^ 2 + 5 * sys.N ^ 2 + sys.K * sys.N + 3 * sys.N) := by
  simp only [alg2PhiUpdateM, TimeM.time_bind, finTabulateM_time, diagMulM_time, matAddM_time,
    matConjTransposeM_time, finSumM_time, matMulM_time, matSmulM_time, matVecM_time,
    vecSmulM_time, vecAddM_time, matInvM_time]
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

/-- Operational `TimeM ℕ` implementation of Algorithm 2's `φ'`-update (Eq. (31)) given
precomputed `HkH k = (siMatrixHk sys H k)ᴴ`. -/
def alg2PhiPrimeUpdateM (sys : ActiveRISSystem)
    (HkH : Fin sys.K → Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    (ζ : ℝ) (φ : Fin sys.N → ℂ) : TimeM ℕ (Fin sys.N → ℂ) := do
  let ds ← finTabulateM sys.K fun k ↦ matVecM (HkH k) φ
  let gramSum ← finSumM (fun k ↦ do
    let diagVec ← finTabulateM sys.N fun n ↦ do ✓[2] pure (star (ds k n) * ds k n)
    pure (Matrix.diagonal diagVec)) (sys.N * sys.N)
  let gramAvg ← matSmulM (1 / (sys.K : ℂ)) gramSum
  let zetaEye ← matSmulM (ζ : ℂ) (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ)
  let phiPrimeMat ← matAddM gramAvg zetaEye
  let diffVec ← vecSubM ψOpt φ
  let rhsSum ← finSumM (fun k ↦ do
    let dH ← finTabulateM sys.N fun n ↦ do ✓ pure (star (ds k n))
    finTabulateM sys.N fun n ↦ do ✓ pure (dH n * diffVec n)) sys.N
  let rhsAvg ← vecSmulM (1 / (sys.K : ℂ)) rhsSum
  let zetaPhi ← vecSmulM (ζ : ℂ) φ
  let phiPrimeRHS ← vecAddM zetaPhi rhsAvg
  let phiPrimeMatInv ← matInvM phiPrimeMat
  matVecM phiPrimeMatInv phiPrimeRHS

theorem alg2PhiPrimeUpdateM_ret (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ : Fin sys.N → ℂ) :
    (alg2PhiPrimeUpdateM sys (fun k ↦ (siMatrixHk sys H k)ᴴ) ψOpt ζ φ).ret =
      siPhiPrimeUpdate sys H ψOpt ζ φ := by
  have hgram : ∀ k : Fin sys.K,
      Matrix.diagonal (fun n ↦ star ((siMatrixHk sys H k)ᴴ *ᵥ φ) n *
        ((siMatrixHk sys H k)ᴴ *ᵥ φ) n) =
      (siMatD sys H φ k)ᴴ * siMatD sys H φ k := by
    intro k
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.diagonal_conjTranspose]
  have hrhs : ∀ k : Fin sys.K,
      (fun n ↦ star ((siMatrixHk sys H k)ᴴ *ᵥ φ) n * (ψOpt n - φ n)) =
      (siMatD sys H φ k)ᴴ *ᵥ (ψOpt - φ) := by
    intro k
    ext n
    simp [Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]
  simp only [alg2PhiPrimeUpdateM, TimeM.ret_bind, TimeM.ret_pure,
    finTabulateM_ret, matVecM_ret, finSumM_ret, matSmulM_ret, matAddM_ret, vecSubM_ret,
    vecSmulM_ret, vecAddM_ret, matInvM_ret, siPhiPrimeUpdate_apply, siPhiPrimeMatrix_apply,
    siPhiPrimeRHS_apply]
  congr 1
  · congr 1
    · congr 2
      exact Finset.sum_congr rfl fun k _ ↦ hgram k
  · congr 2
    exact Finset.sum_congr rfl fun k _ ↦ hrhs k

theorem alg2PhiPrimeUpdateM_time (sys : ActiveRISSystem)
    (HkH : Fin sys.K → Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    (ζ : ℝ) (φ : Fin sys.N → ℂ) :
    (alg2PhiPrimeUpdateM sys HkH ψOpt ζ φ).time =
      2 * sys.N ^ 3 + 3 * sys.K * sys.N ^ 2 + 5 * sys.N ^ 2 + 5 * sys.K * sys.N + 4 * sys.N := by
  simp only [alg2PhiPrimeUpdateM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    finTabulateM_time, matVecM_time, finSumM_time, matSmulM_time, matAddM_time, vecSubM_time,
    vecSmulM_time, vecAddM_time, matInvM_time, add_zero]
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

/-- Operational `TimeM ℕ` execution of one alternating Algorithm 2 iteration `(φ, φ') ↦
(φNext, φ'Next)`. -/
def alg2StepM (sys : ActiveRISSystem) (HkH : Fin sys.K → Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ)) :
    TimeM ℕ ((Fin sys.N → ℂ) × (Fin sys.N → ℂ)) := do
  let φNext ← alg2PhiUpdateM sys HkH ψOpt ζ p.2
  let φPrimeNext ← alg2PhiPrimeUpdateM sys HkH ψOpt ζ φNext
  pure (φNext, φPrimeNext)

lemma alg2StepM_ret (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ)) :
    (alg2StepM sys (fun k ↦ (siMatrixHk sys H k)ᴴ) ψOpt ζ p).ret =
      let φNext := siPhiUpdate sys H ψOpt ζ p.2
      (φNext, siPhiPrimeUpdate sys H ψOpt ζ φNext) := by
  simp only [alg2StepM, TimeM.ret_bind, TimeM.ret_pure, alg2PhiUpdateM_ret,
    alg2PhiPrimeUpdateM_ret]

lemma alg2StepM_time (sys : ActiveRISSystem)
    (HkH : Fin sys.K → Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    (ζ : ℝ) (p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ)) :
    (alg2StepM sys HkH ψOpt ζ p).time =
      2 * sys.K * sys.N ^ 3 + 4 * sys.N ^ 3 +
        (9 * sys.K * sys.N ^ 2 + 10 * sys.N ^ 2 + 6 * sys.K * sys.N + 7 * sys.N) := by
  simp [alg2StepM, alg2PhiUpdateM_time, alg2PhiPrimeUpdateM_time]; ring

private def alg2LoopM (sys : ActiveRISSystem)
    (HkH : Fin sys.K → Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) :
    ℕ → (Fin sys.N → ℂ) × (Fin sys.N → ℂ) → TimeM ℕ ((Fin sys.N → ℂ) × (Fin sys.N → ℂ))
  | 0, p => pure p
  | t + 1, p => do
    let pMid ← alg2LoopM sys HkH ψOpt ζ t p
    alg2StepM sys HkH ψOpt ζ pMid

private lemma alg2LoopM_ret (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (Is : ℕ) (φ₀ φ'₀ : Fin sys.N → ℂ) :
    (alg2LoopM sys (fun k ↦ (siMatrixHk sys H k)ᴴ) ψOpt ζ Is (φ₀, φ'₀)).ret =
      (alg2Phi sys H ψOpt ζ φ₀ φ'₀ Is, alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ Is) := by
  induction Is with
  | zero =>
    simp only [alg2LoopM, TimeM.ret_pure, alg2Phi_zero, alg2PhiPrime_zero]
  | succ Is ih =>
    simp only [alg2LoopM, TimeM.ret_bind, ih, alg2StepM_ret]
    refine Prod.ext (alg2Phi_succ sys H ψOpt ζ φ₀ φ'₀ Is).symm ?_
    rw [alg2PhiPrime_succ, alg2Phi_succ]

private lemma alg2LoopM_time (sys : ActiveRISSystem)
    (HkH : Fin sys.K → Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ) (ζ : ℝ)
    (Is : ℕ) (φ₀ φ'₀ : Fin sys.N → ℂ) :
    (alg2LoopM sys HkH ψOpt ζ Is (φ₀, φ'₀)).time =
      Is * (2 * sys.K * sys.N ^ 3 + 4 * sys.N ^ 3 +
        (9 * sys.K * sys.N ^ 2 + 10 * sys.N ^ 2 + 6 * sys.K * sys.N + 7 * sys.N)) := by
  induction Is with
  | zero => simp [alg2LoopM]
  | succ Is ih =>
    simp only [alg2LoopM, TimeM.time_bind, ih, alg2StepM_time]
    ring

/-- Operational `TimeM ℕ` execution of `I_s` iterations of Algorithm 2
`(alg2Phi, alg2PhiPrime)`. -/
def alg2RunM (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (Is : ℕ) (φ₀ φ'₀ : Fin sys.N → ℂ) :
    TimeM ℕ ((Fin sys.N → ℂ) × (Fin sys.N → ℂ)) :=
  match Is with
  | 0 => pure (φ₀, φ'₀)
  | Is + 1 => do
    let HkH ← siMatrixHkHPrecomputeM sys H
    alg2LoopM sys HkH ψOpt ζ (Is + 1) (φ₀, φ'₀)

theorem alg2RunM_ret (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (Is : ℕ) (φ₀ φ'₀ : Fin sys.N → ℂ) :
    (alg2RunM sys H ψOpt ζ Is φ₀ φ'₀).ret =
      (alg2Phi sys H ψOpt ζ φ₀ φ'₀ Is, alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ Is) := by
  cases Is with
  | zero =>
    simp only [alg2RunM, TimeM.ret_pure, alg2Phi_zero, alg2PhiPrime_zero]
  | succ Is =>
    simp only [alg2RunM, TimeM.ret_bind, siMatrixHkHPrecomputeM_ret, alg2LoopM_ret]

private lemma nat_le_sq (n : ℕ) : n ≤ n ^ 2 :=
  Nat.le_self_pow (by decide : 2 ≠ 0) n

private lemma nat_sq_le_cube (n : ℕ) : n ^ 2 ≤ n ^ 3 := by
  cases n with
  | zero => simp
  | succ m => exact Nat.pow_le_pow_right (Nat.succ_pos m) (by decide)

theorem alg2RunM_time_le_nat (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (Is : ℕ) (φ₀ φ'₀ : Fin sys.N → ℂ) :
    (alg2RunM sys H ψOpt ζ Is φ₀ φ'₀).time ≤ 25 * Is * (sys.K + 1) * sys.N ^ 3 := by
  cases Is with
  | zero => simp [alg2RunM]
  | succ Is =>
    have h1 : sys.N ≤ sys.N ^ 2 := nat_le_sq sys.N
    have h2 : sys.N ^ 2 ≤ sys.N ^ 3 := nat_sq_le_cube sys.N
    have hN : sys.N ≤ sys.N ^ 3 := h1.trans h2
    simp only [alg2RunM, TimeM.time_bind, siMatrixHkHPrecomputeM_time, alg2LoopM_time]
    have hpre : sys.N * sys.N + sys.K * (sys.N + 2 * (sys.N * sys.N)) ≤
        4 * (Is + 1) * (sys.K + 1) * sys.N ^ 3 := by
      have hp1 : sys.N * sys.N ≤ sys.N ^ 3 := by simpa only [sq] using h2
      have hp2 : sys.K * (sys.N + 2 * (sys.N * sys.N)) ≤ 3 * sys.K * sys.N ^ 3 := by
        nlinarith [hp1, hN]
      have hIs1 : 1 ≤ Is + 1 := Nat.succ_pos Is
      have hsub : sys.N * sys.N + sys.K * (sys.N + 2 * (sys.N * sys.N)) ≤
          4 * (sys.K + 1) * sys.N ^ 3 := by nlinarith
      calc
        sys.N * sys.N + sys.K * (sys.N + 2 * (sys.N * sys.N))
            ≤ 1 * (4 * (sys.K + 1) * sys.N ^ 3) := by simpa using hsub
        _ ≤ (Is + 1) * (4 * (sys.K + 1) * sys.N ^ 3) := Nat.mul_le_mul_right _ hIs1
        _ = 4 * (Is + 1) * (sys.K + 1) * sys.N ^ 3 := by ring
    have hloop : (Is + 1) * (2 * sys.K * sys.N ^ 3 + 4 * sys.N ^ 3 +
        (9 * sys.K * sys.N ^ 2 + 10 * sys.N ^ 2 + 6 * sys.K * sys.N + 7 * sys.N)) ≤
        21 * (Is + 1) * (sys.K + 1) * sys.N ^ 3 := by
      have hstep : 2 * sys.K * sys.N ^ 3 + 4 * sys.N ^ 3 +
          (9 * sys.K * sys.N ^ 2 + 10 * sys.N ^ 2 + 6 * sys.K * sys.N + 7 * sys.N) ≤
          21 * (sys.K + 1) * sys.N ^ 3 := by
        nlinarith [hN, h2]
      calc
        (Is + 1) * (2 * sys.K * sys.N ^ 3 + 4 * sys.N ^ 3 +
            (9 * sys.K * sys.N ^ 2 + 10 * sys.N ^ 2 + 6 * sys.K * sys.N + 7 * sys.N))
            ≤ (Is + 1) * (21 * (sys.K + 1) * sys.N ^ 3) := Nat.mul_le_mul_left _ hstep
        _ = 21 * (Is + 1) * (sys.K + 1) * sys.N ^ 3 := by ring
    linarith

theorem alg2RunM_time_le (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (Is : ℕ) (φ₀ φ'₀ : Fin sys.N → ℂ) :
    ((alg2RunM sys H ψOpt ζ Is φ₀ φ'₀).time : ℝ) ≤ 25 * alg2TotalComplexity Is sys.K sys.N := by
  have hnat : ((alg2RunM sys H ψOpt ζ Is φ₀ φ'₀).time : ℝ) ≤
      25 * (Is : ℝ) * ((sys.K : ℝ) + 1) * (sys.N : ℝ) ^ 3 := by
    exact_mod_cast alg2RunM_time_le_nat sys H ψOpt ζ Is φ₀ φ'₀
  rw [alg2TotalComplexity_apply, alg2StepComplexity_apply]
  have h1 : (Is : ℝ) * ((sys.K : ℝ) + 1) * (sys.N : ℝ) ^ 3 ≤
      (Is : ℝ) * (2 * (((sys.K : ℝ) + 1) * (sys.N : ℝ) ^ 3 +
        ((sys.K : ℝ) + 1) * (sys.N : ℝ) ^ 2)) := by
    have hnn : 0 ≤ (Is : ℝ) * (((sys.K : ℝ) + 1) * (sys.N : ℝ) ^ 2) := by positivity
    nlinarith
  linarith

/-- Input bundle for Algorithm 2 operational complexity bounds. -/
structure Alg2ExecInput where
  /-- Active RIS MU-MISO system parameters. -/
  sys : ActiveRISSystem
  /-- Self-interference matrix `H` on the active RIS elements. -/
  H : Matrix (Fin sys.N) (Fin sys.N) ℂ
  /-- Target unconstrained precoding vector `ψ^{opt}`. -/
  ψOpt : Fin sys.N → ℂ
  /-- Exterior penalty parameter `ζ`. -/
  ζ : ℝ
  /-- Iteration count `I_s` for Algorithm 2. -/
  Is : ℕ
  /-- Initial primal iterate `φ⁰`. -/
  φ₀ : Fin sys.N → ℂ
  /-- Initial splitting iterate `(φ')⁰`. -/
  φ'₀ : Fin sys.N → ℂ

/-- **Operational Algorithm 2 complexity (`Cslib.CostIsBigO`)**:
the runtime of `alg2RunM` is `CostIsBigO` of `I_s K N^3` along `atTop ×ˢ atTop ×ˢ atTop`. -/
theorem alg2RunM_costIsBigO :
    Cslib.CostIsBigO (atTop ×ˢ atTop ×ˢ atTop)
      (fun p : ℕ × ℕ × ℕ ↦ alg2TargetComplexity p.1 p.2.1 p.2.2)
      (fun a : Alg2ExecInput ↦ (a.Is, a.sys.K, a.sys.N))
      (fun a : Alg2ExecInput ↦ (alg2RunM a.sys a.H a.ψOpt a.ζ a.Is a.φ₀ a.φ'₀).time) := by
  let F : ℕ × ℕ × ℕ → ℕ := fun p ↦ 25 * p.1 * (p.2.1 + 1) * p.2.2 ^ 3
  refine Cslib.CostIsBigO.of_le_nat (F := F) ?_ ?_ ?_
  · intro p q hpq
    dsimp [F]
    rcases hpq with ⟨h1, h2, h3⟩
    have h2' : p.2.1 + 1 ≤ q.2.1 + 1 := Nat.add_le_add_right h2 1
    have h3' : p.2.2 ^ 3 ≤ q.2.2 ^ 3 := Nat.pow_le_pow_left h3 3
    gcongr
  · refine Asymptotics.IsBigO.of_bound 50 ?_
    have hK : ∀ᶠ p : ℕ × ℕ × ℕ in atTop ×ˢ atTop ×ˢ atTop, 1 ≤ p.2.1 :=
      (Filter.tendsto_fst.comp Filter.tendsto_snd).eventually (eventually_ge_atTop 1)
    filter_upwards [hK] with p hk
    have hK_ge : (1 : ℝ) ≤ p.2.1 := by exact_mod_cast hk
    dsimp [F]
    have htarg_nn : 0 ≤ alg2TargetComplexity p.1 p.2.1 p.2.2 := by
      rw [alg2TargetComplexity_apply]; positivity
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg htarg_nn,
      alg2TargetComplexity_apply]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (p.1 : ℝ) * (p.2.2 : ℝ) ^ 3 by positivity]
  · intro a
    exact alg2RunM_time_le_nat a.sys a.H a.ψOpt a.ζ a.Is a.φ₀ a.φ'₀

/-- **Operational Algorithm 2 complexity (`IsBigO` along `atTop ×ˢ atTop ×ˢ atTop`)**:
for any family of inputs, `(alg2RunM ...).time` is `O(I_s K N^3)` as `I_s, K, N → ∞`. -/
theorem alg2RunM_time_isBigO_atTop
    (sysOf : ℕ → ℕ → ActiveRISSystem)
    (hdim : ∀ K N, (sysOf K N).K = K ∧ (sysOf K N).N = N)
    (H : ∀ K N, Matrix (Fin (sysOf K N).N) (Fin (sysOf K N).N) ℂ)
    (ψOpt : ∀ K N, Fin (sysOf K N).N → ℂ)
    (ζ : ℝ)
    (φ₀ φ'₀ : ∀ K N, Fin (sysOf K N).N → ℂ) :
    (fun p : ℕ × ℕ × ℕ ↦
        ((alg2RunM (sysOf p.2.1 p.2.2) (H p.2.1 p.2.2) (ψOpt p.2.1 p.2.2)
          ζ p.1 (φ₀ p.2.1 p.2.2) (φ'₀ p.2.1 p.2.2)).time : ℝ)) =O[
      atTop ×ˢ atTop ×ˢ atTop]
      (fun p ↦ alg2TargetComplexity p.1 p.2.1 p.2.2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨200, ?_⟩
  have hK : ∀ᶠ p : ℕ × ℕ × ℕ in atTop ×ˢ atTop ×ˢ atTop, 1 ≤ p.2.1 :=
    (Filter.tendsto_fst.comp Filter.tendsto_snd).eventually (eventually_ge_atTop 1)
  have hN : ∀ᶠ p : ℕ × ℕ × ℕ in atTop ×ˢ atTop ×ˢ atTop, 1 ≤ p.2.2 :=
    (Filter.tendsto_snd.comp Filter.tendsto_snd).eventually (eventually_ge_atTop 1)
  filter_upwards [hK, hN] with p hk hn
  obtain ⟨hdK, hdN⟩ := hdim p.2.1 p.2.2
  have h1 := alg2RunM_time_le (sysOf p.2.1 p.2.2) (H p.2.1 p.2.2) (ψOpt p.2.1 p.2.2)
    ζ p.1 (φ₀ p.2.1 p.2.2) (φ'₀ p.2.1 p.2.2)
  have htot_eq : alg2TotalComplexity p.1 (sysOf p.2.1 p.2.2).K (sysOf p.2.1 p.2.2).N =
      alg2TotalComplexity p.1 p.2.1 p.2.2 := by rw [hdK, hdN]
  rw [htot_eq] at h1
  have h2 := alg2TotalComplexity_le (Is := p.1) hk hn
  have htarg_nn : 0 ≤ alg2TargetComplexity p.1 p.2.1 p.2.2 := by
    rw [alg2TargetComplexity_apply]; positivity
  have htot_nn : 0 ≤ alg2TotalComplexity p.1 p.2.1 p.2.2 := by
    rw [alg2TotalComplexity_apply, alg2StepComplexity_apply]; positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg htarg_nn]
  rw [Real.norm_of_nonneg htot_nn, Real.norm_of_nonneg htarg_nn] at h2
  linarith

end Papers.arxiv_2103_15154
