module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheyda Zarandi, Hina Tabassum, "Delay
   Minimization in Sliced Multi-Cell Mobile Edge Computing (MEC) Systems", arXiv:2101.03405
   (v1), https://arxiv.org/abs/2101.03405. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.ConvexSurrogates
public import Papers.arxiv_2101_03405.AugmentedLagrangian
public import Papers.arxiv_2101_03405.Convexification
public import Papers.arxiv_2101_03405.Decomposition
public import Papers.arxiv_2101_03405.Defs

import PaperLib.Optimization.Fractional.RatioQuadTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Complexity Analysis and Compiled-Source Discrepancy Witnesses

Formalization of Section V's interior-point and Augmented Lagrangian complexity bounds together with
machine-checked counterexample witnesses on well-formed `MECNetwork` instances for all documented
compiled-source statement discrepancies in Sheyda Zarandi and Hina Tabassum (*Delay Minimization
in Sliced Multi-Cell Mobile Edge Computing (MEC) Systems*, `arXiv:2101.03405v1`).

## Main declarations

- **Problem dimension and complexity bounds (Section V)**: `p1VarCount`, `p1IneqCount`,
  `p2VarCount`, `almMultiplierCount`, `p2TotalDim`, `p1VarCount_eq_card`, `p2VarCount_eq_card`,
  `ipm_barrier_steps_bound`, `p1_ipm_outer_steps_bound`, `p2VarCount_le_mul_kum`,
  `p2_alm_iter_cost_le_mul_kum_sq`, `p2TotalDim_sq_le_mul_kum_sq`, `almDualUpdateOps`,
  `almDualUpdateOps_eq_sum_blocks`, `almAuxUpdateOps`, `almIterOps`, `almIterOps_le_mul_kum_sq`,
  `exists_almIterOps_bigO`, and the unbounded-`N` witness `exists_p2VarCount_gt_mul_kum_sq`.
- **Literal vs. repaired formulation counterexamples**: `literalIpmBarrierSteps`,
  `literalC1Residual`, `literalC31AggResidual`, `literalLemma1CommTerm`, `literalLemma2Rate`,
  `exists_literal_ipm_bound_insufficient`, `exists_feasible_violating_literal_c1`,
  `exists_literal_c31_agg_nonpos_with_violation`, `exists_literal_am_zero_violating_c6`,
  `literalLemma1_lt_div_of_half_lt`, `exists_literal_lemma1_lt_true_commDelay`,
  `exists_literal_lemma2_ne_rateSurrogate`, and `exists_rateSurrogateArg_neg`.

## Source correspondence

Formalizes Section V (`Computation Complexity Analysis`) and documents compiled-source discrepancies
from Sections III–V (Eq. (7), Eq. (12), Eq. (14), Eq. (15), Eqs.
(18)–(20), and Section V) of `minor_revision_paper.tex`
(`arXiv:2101.03405v1`).

## Formalization notes

1. Section V states per-iteration ALM complexity `\mathcal{O}((K U M)^2)` without recording
   dependence on the subchannel count `N`; for fixed `N`, `(p2VarCount M N U)^2` and
   `(p2TotalDim M N K U)^2` are bounded by `C(N) * (K U M)^2`, whereas allowing `N` to grow makes
   `p2VarCount M N U` exceed any constant multiple of `(K U M)^2`
   (`exists_p2VarCount_gt_mul_kum_sq`), and the `P1` IPM centering bound
   `O(\log((C / (t_0 \xi)) / \epsilon))` puts `\xi` inside the ratio instead of dividing by
   `\log \xi` in `Real.log (C / (t_0 \epsilon)) / Real.log \xi`.
2. Machine-checked counterexamples confirm why Section IV requires the repairs formalized in
   `Convexification.lean` and `AugmentedLagrangian.lean`: literal `C_1` (`\sum_{u \in \mathcal{U}}`)
   rejects multi-cell frequency reuse, aggregated `C_{3,1}` permits positive power on unallocated
   subchannels with zero penalty, 5-term Eq. (15) omits `C_6`, literal Lemma 1 `(12)`
   underestimates `L / R` for `R > 1/2`, and literal Lemma 2 `(14)` omits bandwidth `B` and the
   positivity condition `0 < rateSurrogateArg` (`exists_rateSurrogateArg_neg`).
-/

public section

namespace Papers.arxiv_2101_03405

/-! ### Variable counts and Section V complexity bounds -/

section ComplexityBounds

/-- Number of scalar decision variables `y_{u,0}` and `y_{u,j}` in subproblem `P1`: `U * (M + 1)`.
-/
@[expose]
def p1VarCount (M U : ℕ) : ℕ := U * (M + 1)

/-- Definitional unfolding of `p1VarCount`. -/
lemma p1VarCount_def (M U : ℕ) : p1VarCount M U = U * (M + 1) := rfl

/-- Cardinality identification for the coordinate space `Fin U ⊕ (Fin U × Fin M)` of
`OffloadingPlan M U`. -/
theorem p1VarCount_eq_card (M U : ℕ) :
    Fintype.card (Fin U ⊕ (Fin U × Fin M)) = p1VarCount M U := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, p1VarCount_def]
  ring

/-- Scalar inequality constraint count `U + M + 2 * U * (M + 1)` for `P1` (`C_4`, `C_5`, and
two-sided `C_9`). -/
@[expose]
def p1IneqCount (M U : ℕ) : ℕ := U + M + 2 * U * (M + 1)

/-- Definitional unfolding of `p1IneqCount`. -/
lemma p1IneqCount_def (M U : ℕ) : p1IneqCount M U = U + M + 2 * U * (M + 1) := rfl

/-- Number of primal scalar variables `(x_{u,n}, p_{u,n}, f_{u,j})` in `RadioComputeAlloc M N U`:
`2 * U * N + U * M`. -/
@[expose]
def p2VarCount (M N U : ℕ) : ℕ := 2 * U * N + U * M

/-- Definitional unfolding of `p2VarCount`. -/
lemma p2VarCount_def (M N U : ℕ) : p2VarCount M N U = 2 * U * N + U * M := rfl

/-- Cardinality identification for the primal coordinate space of `RadioComputeAlloc M N U`. -/
theorem p2VarCount_eq_card (M N U : ℕ) :
    Fintype.card ((Fin U × Fin N) ⊕ (Fin U × Fin N) ⊕ (Fin U × Fin M)) = p2VarCount M N U := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, p2VarCount_def]
  ring

/-- Total number of dual multipliers in `AugLagMultipliers M N K U`:
`U + 2 * K + M * N + 2 * U * N`. -/
@[expose]
def almMultiplierCount (M N K U : ℕ) : ℕ := U + 2 * K + M * N + 2 * U * N

/-- Definitional unfolding of `almMultiplierCount`. -/
lemma almMultiplierCount_def (M N K U : ℕ) :
    almMultiplierCount M N K U = U + 2 * K + M * N + 2 * U * N := rfl

/-- Combined primal, dual, and auxiliary variable dimension for `P2` under ALM. -/
@[expose]
def p2TotalDim (M N K U : ℕ) : ℕ := p2VarCount M N U + almMultiplierCount M N K U + U + U * N

/-- Definitional unfolding of `p2TotalDim`. -/
lemma p2TotalDim_def (M N K U : ℕ) :
    p2TotalDim M N K U = p2VarCount M N U + almMultiplierCount M N K U + U + U * N := rfl

/-- Standard interior-point barrier outer iteration bound: for constraint count `C > 0`, initial
barrier parameter `t₀ > 0`, barrier growth factor `ξ > 1`, and tolerance `ε > 0`, any `k : ℕ`
with `Real.log (C / (t₀ * ε)) / Real.log ξ ≤ k` ensures duality gap `C / (t₀ * ξ ^ k) ≤ ε`. -/
theorem ipm_barrier_steps_bound {C t₀ ξ ε : ℝ} {k : ℕ}
    (hC : 0 < C) (ht₀ : 0 < t₀) (hξ : 1 < ξ) (hε : 0 < ε)
    (hk : Real.log (C / (t₀ * ε)) / Real.log ξ ≤ k) :
    C / (t₀ * ξ ^ k) ≤ ε := by
  have hlogξ : 0 < Real.log ξ := Real.log_pos hξ
  have hξ_pos : 0 < ξ := by linarith
  have hlog_le : Real.log (C / (t₀ * ε)) ≤ Real.log (ξ ^ k) := by
    calc
      Real.log (C / (t₀ * ε))
          = (Real.log (C / (t₀ * ε)) / Real.log ξ) * Real.log ξ :=
            (div_mul_cancel₀ _ hlogξ.ne').symm
      _ ≤ (k : ℝ) * Real.log ξ := mul_le_mul_of_nonneg_right hk hlogξ.le
      _ = Real.log (ξ ^ k) := (Real.log_pow ξ k).symm
  have harg_pos : 0 < C / (t₀ * ε) := by positivity
  have hpow_pos : 0 < ξ ^ k := pow_pos hξ_pos k
  have hratio_le : C / (t₀ * ε) ≤ ξ ^ k :=
    (Real.log_le_log_iff harg_pos hpow_pos).mp hlog_le
  have hmul : C ≤ ε * (t₀ * ξ ^ k) := by
    have hC_le : C ≤ ξ ^ k * (t₀ * ε) := (div_le_iff₀ (mul_pos ht₀ hε)).mp hratio_le
    linarith
  exact (div_le_iff₀ (mul_pos ht₀ hpow_pos)).mpr hmul

/-- Specialization of `ipm_barrier_steps_bound` to subproblem `P1` with `p1IneqCount M U`
inequality constraints when `1 ≤ M` and `1 ≤ U`. -/
theorem p1_ipm_outer_steps_bound {M U k : ℕ} (hM : 1 ≤ M) (hU : 1 ≤ U)
    {t₀ ξ ε : ℝ} (ht₀ : 0 < t₀) (hξ : 1 < ξ) (hε : 0 < ε)
    (hk : Real.log ((p1IneqCount M U : ℝ) / (t₀ * ε)) / Real.log ξ ≤ k) :
    (p1IneqCount M U : ℝ) / (t₀ * ξ ^ k) ≤ ε := by
  have hPos : 1 ≤ p1IneqCount M U := by
    rw [p1IneqCount_def]
    omega
  have hC : (0 : ℝ) < (p1IneqCount M U : ℝ) := by exact_mod_cast hPos
  exact ipm_barrier_steps_bound hC ht₀ hξ hε hk

/-- For fixed `N` and positive `K, M`, `p2VarCount M N U ≤ (2 * N + 1) * (K * U * M)`. -/
theorem p2VarCount_le_mul_kum {M N K U : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    p2VarCount M N U ≤ (2 * N + 1) * (K * U * M) := by
  rw [p2VarCount_def]
  have h1 : U * N ≤ K * U * M * N := by
    calc
      U * N = 1 * U * 1 * N := by ring
      _ ≤ K * U * M * N := by gcongr
  have h2 : U * M ≤ K * U * M := by
    calc
      U * M = 1 * U * M := by ring
      _ ≤ K * U * M := by gcongr
  calc
    2 * U * N + U * M = 2 * (U * N) + U * M := by ring
    _ ≤ 2 * (K * U * M * N) + K * U * M := by gcongr
    _ = (2 * N + 1) * (K * U * M) := by ring

/-- Fixed-`N` polynomial bound matching Section V: for any fixed `N` and `1 ≤ K, 1 ≤ M`, the
quadratic primal iteration cost `(p2VarCount M N U)^2` is `O((K U M)^2)`. -/
theorem p2_alm_iter_cost_le_mul_kum_sq {M N K U : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    (p2VarCount M N U : ℝ) ^ 2 ≤ (2 * (N : ℝ) + 1) ^ 2 * ((K : ℝ) * (U : ℝ) * (M : ℝ)) ^ 2 := by
  have hle : (p2VarCount M N U : ℝ) ≤ (2 * (N : ℝ) + 1) * ((K : ℝ) * (U : ℝ) * (M : ℝ)) := by
    exact_mod_cast p2VarCount_le_mul_kum hK hM
  have hnonneg : 0 ≤ (p2VarCount M N U : ℝ) := by positivity
  calc
    (p2VarCount M N U : ℝ) ^ 2
        ≤ ((2 * (N : ℝ) + 1) * ((K : ℝ) * (U : ℝ) * (M : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hnonneg hle 2
    _ = (2 * (N : ℝ) + 1) ^ 2 * ((K : ℝ) * (U : ℝ) * (M : ℝ)) ^ 2 := by ring

/-- Fixed-`N` quadratic dimension bound `(p2TotalDim M N K U)^2 ≤ (6 * N + 5)^2 * (K U M)^2`
including all primal, dual, and auxiliary variables when `1 ≤ K, 1 ≤ U, 1 ≤ M`. -/
theorem p2TotalDim_sq_le_mul_kum_sq {M N K U : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hM : 1 ≤ M) :
    (p2TotalDim M N K U : ℝ) ^ 2 ≤
      (6 * (N : ℝ) + 5) ^ 2 * ((K : ℝ) * (U : ℝ) * (M : ℝ)) ^ 2 := by
  have hUN : U * N ≤ K * U * M * N := by
    calc
      U * N = 1 * U * 1 * N := by ring
      _ ≤ K * U * M * N := by gcongr
  have hMN : M * N ≤ K * U * M * N := by
    calc
      M * N = 1 * 1 * M * N := by ring
      _ ≤ K * U * M * N := by gcongr
  have hU1 : U ≤ K * U * M := by
    calc
      U = 1 * U * 1 := by ring
      _ ≤ K * U * M := by gcongr
  have hK1 : K ≤ K * U * M := by
    calc
      K = K * 1 * 1 := by ring
      _ ≤ K * U * M := by gcongr
  have hUM : U * M ≤ K * U * M := by
    calc
      U * M = 1 * U * M := by ring
      _ ≤ K * U * M := by gcongr
  have hDim : p2TotalDim M N K U ≤ (6 * N + 5) * (K * U * M) := by
    rw [p2TotalDim_def, p2VarCount_def, almMultiplierCount_def]
    calc
      2 * U * N + U * M + (U + 2 * K + M * N + 2 * U * N) + U + U * N
          = 5 * (U * N) + (M * N) + U * M + 2 * U + 2 * K := by ring
      _ ≤ 5 * (K * U * M * N) + (K * U * M * N) + (K * U * M) + 2 * (K * U * M) +
            2 * (K * U * M) := by gcongr
      _ = (6 * N + 5) * (K * U * M) := by ring
  have hDimR : (p2TotalDim M N K U : ℝ) ≤
      (6 * (N : ℝ) + 5) * ((K : ℝ) * (U : ℝ) * (M : ℝ)) := by
    exact_mod_cast hDim
  have hnonneg : 0 ≤ (p2TotalDim M N K U : ℝ) := by positivity
  calc
    (p2TotalDim M N K U : ℝ) ^ 2
        ≤ ((6 * (N : ℝ) + 5) * ((K : ℝ) * (U : ℝ) * (M : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hnonneg hDimR 2
    _ = (6 * (N : ℝ) + 5) ^ 2 * ((K : ℝ) * (U : ℝ) * (M : ℝ)) ^ 2 := by ring

/-- Unbounded-`N` non-uniformity of Section V's `O((K U M)^2)` bound: for any `C : ℝ` and any
fixed `1 ≤ K, 1 ≤ U, 1 ≤ M`, choosing `N` sufficiently large makes `p2VarCount M N U` (and hence
`p2TotalDim M N K U`) strictly exceed `C * (K * U * M)^2`. -/
theorem exists_p2VarCount_gt_mul_kum_sq (C : ℝ) {K U M : ℕ}
    (_hK : 1 ≤ K) (hU : 1 ≤ U) (_hM : 1 ≤ M) :
    ∃ N : ℕ, C * ((K : ℝ) * (U : ℝ) * (M : ℝ)) ^ 2 < (p2VarCount M N U : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C * ((K : ℝ) * (U : ℝ) * (M : ℝ)) ^ 2)
  refine ⟨N, ?_⟩
  have hU_ge : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  have h2U : (N : ℝ) ≤ 2 * (U : ℝ) * (N : ℝ) + (U : ℝ) * (M : ℝ) := by
    have h1 : (N : ℝ) ≤ 2 * (U : ℝ) * (N : ℝ) := by nlinarith
    have h2 : (0 : ℝ) ≤ (U : ℝ) * (M : ℝ) := by positivity
    linarith
  rw [p2VarCount_def]
  push_cast
  exact hN.trans_le h2U

/-- Operational scalar operation count for evaluating all six constraint residual blocks
(`C_3, C_7, C_1, C_6, C_{2,2}, C_{3,1}`) and performing projected dual multiplier updates in
`MECNetwork.augLagMultiplierUpdate`. -/
@[expose]
def almDualUpdateOps (M N K U : ℕ) : ℕ :=
  5 * U * N + U * M + M * N + U + 2 * K

/-- Definitional unfolding of `almDualUpdateOps`. -/
lemma almDualUpdateOps_def (M N K U : ℕ) :
    almDualUpdateOps M N K U = 5 * U * N + U * M + M * N + U + 2 * K := rfl

/-- Exact blockwise accounting of `almDualUpdateOps` on any `net : MECNetwork M N K U`, summing
scalar residual-plus-update operations across all `U` users, `K` slice sets `net.sliceUsers k`,
`M` cell sets `net.cellUsers j`, and coordinatewise `C_{2,2}`, `C_{3,1}` terms. -/
theorem almDualUpdateOps_eq_sum_blocks {M N K U : ℕ} (net : MECNetwork M N K U) :
    almDualUpdateOps M N K U =
      (∑ _ : Fin U, (N + 1)) +
      (∑ k : Fin K, ((net.sliceUsers k).card * M + 1)) +
      (∑ j : Fin M, N * ((net.cellUsers j).card + 1)) +
      (∑ k : Fin K, ((net.sliceUsers k).card * N + 1)) +
      U * N + U * N := by
  have hSlice : ∑ k : Fin K, (net.sliceUsers k).card = U := by
    simpa using sum_sliceUsers_eq_sum net (fun _ ↦ (1 : ℕ))
  have hCell : ∑ j : Fin M, (net.cellUsers j).card = U := by
    simpa using sum_cellUsers_eq_sum net (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, mul_add, hSlice, hCell, almDualUpdateOps_def]
  ring

/-- Operational scalar update count for Step 3's closed-form auxiliary variables
`t_u = p2QuadAux P u` (`U` ops) and `z_{u,n} = rateSurrogateAux P u n` (`U * N` ops). -/
@[expose]
def almAuxUpdateOps (N U : ℕ) : ℕ := U + U * N

/-- Definitional unfolding of `almAuxUpdateOps`. -/
lemma almAuxUpdateOps_def (N U : ℕ) : almAuxUpdateOps N U = U + U * N := rfl

/-- Operational per-iteration step-count model for an ALM+MM iteration solving the smooth `P2`
subproblem with dense quadratic (`quadCoeff * p2TotalDim^2`) and linear (`linCoeff * p2TotalDim`)
work, plus `almDualUpdateOps` and `almAuxUpdateOps`. -/
@[expose]
def almIterOps (quadCoeff linCoeff M N K U : ℕ) : ℕ :=
  quadCoeff * (p2TotalDim M N K U) ^ 2 + linCoeff * p2TotalDim M N K U +
    almDualUpdateOps M N K U + almAuxUpdateOps N U

/-- Definitional unfolding of `almIterOps`. -/
lemma almIterOps_def (quadCoeff linCoeff M N K U : ℕ) :
    almIterOps quadCoeff linCoeff M N K U =
      quadCoeff * (p2TotalDim M N K U) ^ 2 + linCoeff * p2TotalDim M N K U +
        almDualUpdateOps M N K U + almAuxUpdateOps N U := rfl

/-- Explicit fixed-`N` `O((K U M)^2)` bound on the full operational ALM+MM iteration step count
`almIterOps` for all `1 ≤ K`, `1 ≤ U`, and `1 ≤ M`. -/
theorem almIterOps_le_mul_kum_sq {quadCoeff linCoeff M N K U : ℕ}
    (hK : 1 ≤ K) (hU : 1 ≤ U) (hM : 1 ≤ M) :
    (almIterOps quadCoeff linCoeff M N K U : ℝ) ≤
      ((quadCoeff : ℝ) * (6 * (N : ℝ) + 5) ^ 2 + (linCoeff : ℝ) * (6 * (N : ℝ) + 5) +
        (7 * (N : ℝ) + 5)) * ((K : ℝ) * (U : ℝ) * (M : ℝ)) ^ 2 := by
  have hUN : U * N ≤ K * U * M * N := by
    calc U * N = 1 * U * 1 * N := by ring
      _ ≤ K * U * M * N := by gcongr
  have hMN : M * N ≤ K * U * M * N := by
    calc M * N = 1 * 1 * M * N := by ring
      _ ≤ K * U * M * N := by gcongr
  have hU1 : U ≤ K * U * M := by
    calc U = 1 * U * 1 := by ring
      _ ≤ K * U * M := by gcongr
  have hK1 : K ≤ K * U * M := by
    calc K = K * 1 * 1 := by ring
      _ ≤ K * U * M := by gcongr
  have hUM : U * M ≤ K * U * M := by
    calc U * M = 1 * U * M := by ring
      _ ≤ K * U * M := by gcongr
  have hDim : p2TotalDim M N K U ≤ (6 * N + 5) * (K * U * M) := by
    rw [p2TotalDim_def, p2VarCount_def, almMultiplierCount_def]
    calc
      2 * U * N + U * M + (U + 2 * K + M * N + 2 * U * N) + U + U * N
          = 5 * (U * N) + (M * N) + U * M + 2 * U + 2 * K := by ring
      _ ≤ 5 * (K * U * M * N) + (K * U * M * N) + (K * U * M) + 2 * (K * U * M) +
            2 * (K * U * M) := by gcongr
      _ = (6 * N + 5) * (K * U * M) := by ring
  have hDualAux : almDualUpdateOps M N K U + almAuxUpdateOps N U ≤ (7 * N + 5) * (K * U * M) := by
    rw [almDualUpdateOps_def, almAuxUpdateOps_def]
    calc
      5 * U * N + U * M + M * N + U + 2 * K + (U + U * N)
          = 6 * (U * N) + (M * N) + U * M + 2 * U + 2 * K := by ring
      _ ≤ 6 * (K * U * M * N) + (K * U * M * N) + (K * U * M) + 2 * (K * U * M) +
            2 * (K * U * M) := by gcongr
      _ = (7 * N + 5) * (K * U * M) := by ring
  have hKUM : 1 ≤ K * U * M := by
    calc 1 = 1 * 1 * 1 := by ring
      _ ≤ K * U * M := by gcongr
  have hKUM_sq : K * U * M ≤ (K * U * M) ^ 2 := by
    calc K * U * M = (K * U * M) * 1 := by ring
      _ ≤ (K * U * M) * (K * U * M) := by gcongr
      _ = (K * U * M) ^ 2 := by ring
  have hNat : almIterOps quadCoeff linCoeff M N K U ≤
      (quadCoeff * (6 * N + 5) ^ 2 + linCoeff * (6 * N + 5) + (7 * N + 5)) *
        (K * U * M) ^ 2 := by
    rw [almIterOps_def]
    calc
      quadCoeff * (p2TotalDim M N K U) ^ 2 + linCoeff * p2TotalDim M N K U +
          almDualUpdateOps M N K U + almAuxUpdateOps N U
          = quadCoeff * (p2TotalDim M N K U) ^ 2 + linCoeff * p2TotalDim M N K U +
              (almDualUpdateOps M N K U + almAuxUpdateOps N U) := by ring
      _ ≤ quadCoeff * ((6 * N + 5) * (K * U * M)) ^ 2 +
              linCoeff * ((6 * N + 5) * (K * U * M)) + (7 * N + 5) * (K * U * M) := by
            gcongr
      _ ≤ quadCoeff * ((6 * N + 5) * (K * U * M)) ^ 2 +
              linCoeff * ((6 * N + 5) * (K * U * M) ^ 2) +
              (7 * N + 5) * (K * U * M) ^ 2 := by
            gcongr
      _ = (quadCoeff * (6 * N + 5) ^ 2 + linCoeff * (6 * N + 5) + (7 * N + 5)) *
            (K * U * M) ^ 2 := by ring
  exact_mod_cast hNat

/-- Fixed-`N` existential `O((K U M)^2)` complexity theorem for `almIterOps`. -/
theorem exists_almIterOps_bigO (quadCoeff linCoeff N : ℕ) :
    ∃ C : ℝ, ∀ {M K U : ℕ}, 1 ≤ K → 1 ≤ U → 1 ≤ M →
      (almIterOps quadCoeff linCoeff M N K U : ℝ) ≤
        C * ((K : ℝ) * (U : ℝ) * (M : ℝ)) ^ 2 :=
  ⟨(quadCoeff : ℝ) * (6 * (N : ℝ) + 5) ^ 2 + (linCoeff : ℝ) * (6 * (N : ℝ) + 5) +
      (7 * (N : ℝ) + 5),
    fun hK hU hM ↦ almIterOps_le_mul_kum_sq hK hU hM⟩

end ComplexityBounds

/-! ### Compiled-source discrepancy counterexamples -/

section ErrataCounterexamples

/-- Literal Section V IPM barrier formula `\log((C / (t_0 \xi)) / \epsilon)` placing `\xi` inside
the numerator ratio instead of dividing by `\log \xi`. -/
@[expose]
noncomputable def literalIpmBarrierSteps (C t₀ ξ ε : ℝ) : ℝ :=
  Real.log ((C / (t₀ * ξ)) / ε)

/-- Definitional unfolding of `literalIpmBarrierSteps`. -/
lemma literalIpmBarrierSteps_def (C t₀ ξ ε : ℝ) :
    literalIpmBarrierSteps C t₀ ξ ε = Real.log ((C / (t₀ * ξ)) / ε) := rfl

/-- Counterexample showing Section V's literal IPM centering formula `literalIpmBarrierSteps` is
insufficient to guarantee duality gap `C / (t₀ * ξ ^ k) ≤ ε`: at `C = 8, t₀ = 1, ξ = 2, ε = 1`
and `k = 2`, `literalIpmBarrierSteps 8 1 2 1 = Real.log 4 < 2` holds yet `8 / (1 * 2^2) = 2 > 1`.
-/
theorem exists_literal_ipm_bound_insufficient :
    ∃ (C t₀ ξ ε : ℝ) (k : ℕ),
      0 < C ∧ 0 < t₀ ∧ 1 < ξ ∧ 0 < ε ∧
      literalIpmBarrierSteps C t₀ ξ ε ≤ k ∧
      ε < C / (t₀ * ξ ^ k) := by
  refine ⟨8, 1, 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [literalIpmBarrierSteps]
  norm_num
  have hExp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hExp2 : (4 : ℝ) < Real.exp 2 := by
    have hpow : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    have hexp : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hExp2 |>.le

/-- Literal `C_1` residual from Eqs. (15) and (18): `\sum_{u \in \mathcal{U}} x_{u,n} - 1`
summing over all users across all cells rather than `net.cellUsers j`. -/
@[expose]
def literalC1Residual {U N : ℕ} (X : Fin U → Fin N → ℝ) (n : Fin N) : ℝ :=
  (∑ u : Fin U, X u n) - 1

/-- Definitional unfolding of `literalC1Residual`. -/
lemma literalC1Residual_def {U N : ℕ} (X : Fin U → Fin N → ℝ) (n : Fin N) :
    literalC1Residual X n = (∑ u : Fin U, X u n) - 1 := rfl

/-- Literal aggregated `C_{3,1}` residual from Eqs. (15) and (20):
`\sum_{u \in \mathcal{U}} \sum_{n \in \mathcal{N}} (p_{u,n} - x_{u,n} P_{\max,u})`. -/
@[expose]
def literalC31AggResidual {M N K U : ℕ} (net : MECNetwork M N K U)
    (X P : Fin U → Fin N → ℝ) : ℝ :=
  ∑ u : Fin U, ∑ n : Fin N, (P u n - X u n * net.maxPower u)

/-- Definitional unfolding of `literalC31AggResidual`. -/
lemma literalC31AggResidual_def {M N K U : ℕ} (net : MECNetwork M N K U)
    (X P : Fin U → Fin N → ℝ) :
    literalC31AggResidual net X P =
      ∑ u : Fin U, ∑ n : Fin N, (P u n - X u n * net.maxPower u) := rfl

/-- Literal Lemma 1 (Eq. (12)) communication delay expression `L / (2 * R^2)` omitting the
auxiliary variable `t_u` and `T_u^L`. -/
@[expose]
noncomputable def literalLemma1CommTerm (L R : ℝ) : ℝ := L / (2 * R ^ 2)

/-- Definitional unfolding of `literalLemma1CommTerm`. -/
lemma literalLemma1CommTerm_def (L R : ℝ) :
    literalLemma1CommTerm L R = L / (2 * R ^ 2) := rfl

/-- Literal Lemma 2 (Eq. (14)) rate surrogate omitting the bandwidth factor `B`. -/
@[expose]
noncomputable def literalLemma2Rate (s d z : ℝ) : ℝ :=
  Real.logb 2 (1 + Optimization.quadMaxSurrogate s d z)

/-- Definitional unfolding of `literalLemma2Rate`. -/
lemma literalLemma2Rate_def (s d z : ℝ) :
    literalLemma2Rate s d z = Real.logb 2 (1 + Optimization.quadMaxSurrogate s d z) := rfl

/-- Counterexample for literal Eqs. (15) and (18): a well-formed 2-cell network and feasible
frequency-reuse allocation `alloc ∈ net.radioComputeFeasibleSet` satisfy per-cell `c1Residual ≤ 0`
on every `(j, n)`, yet violate `literalC1Residual` (`0 < literalC1Residual alloc.subchannel 0`). -/
theorem exists_feasible_violating_literal_c1 :
    ∃ (net : MECNetwork 2 1 1 2) (alloc : RadioComputeAlloc 2 1 2),
      net.IsWellFormed ∧
      net.IsRadioComputeFeasible alloc ∧
      (∀ j n, net.c1Residual alloc.subchannel j n ≤ 0) ∧
      0 < literalC1Residual alloc.subchannel 0 := by
  let net : MECNetwork 2 1 1 2 := ⟨1, 1, fun u ↦ u, fun _ ↦ 0, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun m j ↦ if m = j then 0 else 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let alloc : RadioComputeAlloc 2 1 2 := ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1⟩
  have hNet : net.IsWellFormed := by
    refine ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun m j ↦ ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num⟩
    dsimp only [net]; split_ifs <;> norm_num
  have hFeas : net.IsRadioComputeFeasible alloc := by
    refine MECNetwork.IsRadioComputeFeasible.of_bounds ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j n
      have hEq : net.cellUsers j = {j} := by ext u; simp [mem_cellUsers_iff, net, eq_comm]
      rw [hEq, Finset.sum_singleton]
    · intro u n; simp [alloc]
    · intro u; simp [alloc, net]
    · intro u n; simp [alloc]
    · intro k; fin_cases k
      simp [net, alloc, sliceUsers_def]
    · intro k; fin_cases k
      simp [net, alloc, sliceUsers_def, totalEdgeCpu_def]
    · intro u j; simp [alloc]
  refine ⟨net, alloc, hNet, hFeas, fun j n ↦ sub_nonpos.mpr (hFeas.1 j n), ?_⟩
  simp [literalC1Residual, alloc]

/-- Counterexample for literal aggregated `C_{3,1}` in Eqs. (15) and (20): a well-formed 2-user
network admits an allocation satisfying all remaining non-`C_{3,1}` constraints of decoupled `P2`
and physical nonnegativity where `literalC31AggResidual net X P = 0` (so the aggregated penalty
at `Ξ = 0` vanishes), even though user `0` transmits `p_{0,0} = 1` on unallocated subchannel
`x_{0,0} = 0` (`0 < c31Residual` and repaired ALM penalty `> 0`). -/
theorem exists_literal_c31_agg_nonpos_with_violation :
    ∃ (net : MECNetwork 1 1 1 2) (alloc : RadioComputeAlloc 1 1 2),
      net.IsWellFormed ∧
      (∀ j n, net.c1Residual alloc.subchannel j n ≤ 0) ∧
      (∀ u n, Optimization.IsBinary (alloc.subchannel u n)) ∧
      (∀ u, 0 ≤ ∑ n, alloc.power u n ∧ ∑ n, alloc.power u n ≤ net.maxPower u) ∧
      (∀ u n, 0 ≤ alloc.power u n) ∧
      (∀ k, net.c6Residual alloc.subchannel k ≤ 0) ∧
      (∀ k, net.c7Residual alloc.cpuFreq k ≤ 0) ∧
      (∀ u j, 0 ≤ alloc.cpuFreq u j) ∧
      literalC31AggResidual net alloc.subchannel alloc.power = 0 ∧
      0 < net.c31Residual alloc.subchannel alloc.power 0 0 ∧
      0 < Optimization.ineqAugLagTerm 1 0 (net.c31Residual alloc.subchannel alloc.power 0 0) ∧
      alloc.subchannel 0 0 * alloc.power 0 0 ≠ alloc.power 0 0 := by
  let net : MECNetwork 1 1 1 2 := ⟨1, 1, fun _ ↦ 0, fun _ ↦ 0, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let alloc : RadioComputeAlloc 1 1 2 :=
    ⟨fun u _ ↦ if u = 0 then 0 else 1, fun u _ ↦ if u = 0 then 1 else 0, fun _ _ ↦ 1⟩
  have hNet : net.IsWellFormed := ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hc1 : ∀ j n, net.c1Residual alloc.subchannel j n ≤ 0 := fun j n ↦ by
    fin_cases j
    fin_cases n
    simp [c1Residual_apply, cellUsers_def, alloc, net, Fin.sum_univ_two]
  have hBin : ∀ u n, Optimization.IsBinary (alloc.subchannel u n) := fun u n ↦ by
    fin_cases u <;> simp [Optimization.isBinary_iff, alloc]
  have hPowSum : ∀ u, 0 ≤ ∑ n, alloc.power u n ∧ ∑ n, alloc.power u n ≤ net.maxPower u := fun u ↦ by
    fin_cases u <;> simp [alloc, net]
  have hPowNonneg : ∀ u n, 0 ≤ alloc.power u n := fun u n ↦ by
    fin_cases u <;> simp [alloc]
  have hc6 : ∀ k, net.c6Residual alloc.subchannel k ≤ 0 := fun k ↦ by
    fin_cases k
    simp [c6Residual_apply, sliceUsers_def, alloc, net, Fin.sum_univ_two]
  have hc7 : ∀ k, net.c7Residual alloc.cpuFreq k ≤ 0 := fun k ↦ by
    fin_cases k
    simp [c7Residual_apply, sliceUsers_def, totalEdgeCpu_def, alloc, net]
  have hCpuNonneg : ∀ u j, 0 ≤ alloc.cpuFreq u j := fun _ _ ↦ by simp [alloc]
  have hAgg : literalC31AggResidual net alloc.subchannel alloc.power = 0 := by
    simp [literalC31AggResidual, alloc, net, Fin.sum_univ_two]
  have hRes : net.c31Residual alloc.subchannel alloc.power 0 0 = 1 := by
    simp [c31Residual_apply, alloc, net]
  have hPen :
      0 < Optimization.ineqAugLagTerm 1 0 (net.c31Residual alloc.subchannel alloc.power 0 0) := by
    rw [hRes, Optimization.ineqAugLagTerm_def]
    norm_num
  have hNe : alloc.subchannel 0 0 * alloc.power 0 0 ≠ alloc.power 0 0 := by
    simp [alloc]
  exact ⟨net, alloc, hNet, hc1, hBin, hPowSum, hPowNonneg, hc6, hc7, hCpuNonneg,
    hAgg, by linarith, hPen, hNe⟩

/-- Counterexample for the omission of `C_6` in Eq. (15): a well-formed 1-cell,
2-subchannel network with `sliceBwQuota 0 = 1 / 4` admits an allocation satisfying all 5 penalty
terms in literal Eq. (15) (`C_3, C_7, C_1, C_{2,2}, C_{3,1}` all `≤ 0`), box bounds
`x_{u,n} ∈ [0, 1]`, and physical nonnegativity while strictly violating `C_6` (`0 < net.c6Residual`
and positive `c6` ALM penalty). -/
theorem exists_literal_am_zero_violating_c6 :
    ∃ (net : MECNetwork 1 2 1 1) (alloc : RadioComputeAlloc 1 2 1),
      net.IsWellFormed ∧
      (∀ u n, alloc.subchannel u n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ u n, 0 ≤ alloc.power u n) ∧
      (∀ u j, 0 ≤ alloc.cpuFreq u j) ∧
      (∀ u, net.c3Residual alloc.power u ≤ 0) ∧
      (∀ k, net.c7Residual alloc.cpuFreq k ≤ 0) ∧
      (∀ j n, net.c1Residual alloc.subchannel j n ≤ 0) ∧
      (∀ u n, c22Residual alloc.subchannel u n ≤ 0) ∧
      (∀ u n, net.c31Residual alloc.subchannel alloc.power u n ≤ 0) ∧
      0 < net.c6Residual alloc.subchannel 0 ∧
      0 < Optimization.ineqAugLagTerm 1 0 (net.c6Residual alloc.subchannel 0) ∧
      ¬ net.IsContinuousRelaxedFeasible alloc := by
  let net : MECNetwork 1 2 1 1 := ⟨1, 1, fun _ ↦ 0, fun _ ↦ 0, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1 / 4,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let alloc : RadioComputeAlloc 1 2 1 :=
    ⟨fun _ n ↦ if n = 0 then 1 else 0, fun _ _ ↦ 0, fun _ _ ↦ 1⟩
  have hNet : net.IsWellFormed := ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hBox : ∀ u n, alloc.subchannel u n ∈ Set.Icc (0 : ℝ) 1 := fun _ n ↦ by
    fin_cases n <;> simp [alloc]
  have hPowNonneg : ∀ u n, 0 ≤ alloc.power u n := fun _ _ ↦ by simp [alloc]
  have hCpuNonneg : ∀ u j, 0 ≤ alloc.cpuFreq u j := fun _ _ ↦ by simp [alloc]
  have hc3 : ∀ u, net.c3Residual alloc.power u ≤ 0 := fun u ↦ by
    simp [c3Residual_apply, alloc, net]
  have hc7 : ∀ k, net.c7Residual alloc.cpuFreq k ≤ 0 := fun k ↦ by
    fin_cases k
    simp [c7Residual_apply, sliceUsers_def, totalEdgeCpu_def, alloc, net]
  have hc1 : ∀ j n, net.c1Residual alloc.subchannel j n ≤ 0 := fun j n ↦ by
    fin_cases j
    fin_cases n <;> simp [c1Residual_apply, cellUsers_def, alloc, net]
  have hc22 : ∀ u n, c22Residual alloc.subchannel u n ≤ 0 := fun u n ↦ by
    fin_cases n <;> simp [c22Residual_apply, alloc]
  have hc31 : ∀ u n, net.c31Residual alloc.subchannel alloc.power u n ≤ 0 := fun u n ↦ by
    fin_cases n <;> simp [c31Residual_apply, alloc, net]
  have hc6 : net.c6Residual alloc.subchannel 0 = 1 / 2 := by
    simp [c6Residual_apply, sliceUsers_def, alloc, net]
    norm_num
  have hPen : 0 < Optimization.ineqAugLagTerm 1 0 (net.c6Residual alloc.subchannel 0) := by
    rw [hc6, Optimization.ineqAugLagTerm_def]
    norm_num
  have hNot : ¬ net.IsContinuousRelaxedFeasible alloc := by
    intro hFeas
    have h6 := hFeas.2.2.2.2.2.1 0
    have hc6' : net.c6Residual alloc.subchannel 0 ≤ 0 := sub_nonpos.mpr h6
    linarith
  exact ⟨net, alloc, hNet, hBox, hPowNonneg, hCpuNonneg, hc3, hc7, hc1, hc22, hc31,
    by linarith, hPen, hNot⟩

/-- Algebraic failure of literal Lemma 1 `(12)`: `L / (2 R^2) < L / R` whenever `0 < L` and
`1 / 2 < R`. -/
theorem literalLemma1_lt_div_of_half_lt {L R : ℝ} (hL : 0 < L) (hR : 1 / 2 < R) :
    literalLemma1CommTerm L R < L / R := by
  have hRpos : 0 < R := by linarith
  have hlt : R < 2 * R ^ 2 := by nlinarith
  rw [literalLemma1CommTerm, div_lt_div_iff₀ (by positivity) hRpos]
  exact mul_lt_mul_of_pos_left hlt hL

/-- Concrete well-formed network witness showing literal Lemma 1 `(12)` is strictly smaller than
`net.commDelay alloc y 0` (`1 / 2 < 1`). -/
theorem exists_literal_lemma1_lt_true_commDelay :
    ∃ (net : MECNetwork 1 1 1 1) (alloc : RadioComputeAlloc 1 1 1) (y : OffloadingPlan 1 1),
      net.IsWellFormed ∧
      net.IsProblemFeasible alloc y ∧
      net.userDataRate alloc 0 = 1 ∧
      literalLemma1CommTerm (net.taskSize 0) (net.userDataRate alloc 0) <
        net.commDelay alloc y 0 := by
  let net : MECNetwork 1 1 1 1 := ⟨1, 1, fun _ ↦ 0, fun _ ↦ 0, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let alloc : RadioComputeAlloc 1 1 1 := ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1⟩
  let y : OffloadingPlan 1 1 := ⟨fun _ ↦ 0, fun _ _ ↦ 1⟩
  have hNet : net.IsWellFormed := ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hAlloc : net.IsRadioComputeFeasible alloc := by
    refine MECNetwork.IsRadioComputeFeasible.of_bounds ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j n; fin_cases j; simp [cellUsers_def, alloc, net]
    · intro u n; simp [alloc]
    · intro u; simp [alloc, net]
    · intro u n; simp [alloc]
    · intro k; fin_cases k; simp [sliceUsers_def, alloc, net]
    · intro k; fin_cases k; simp [sliceUsers_def, totalEdgeCpu_def, alloc, net]
    · intro u j; simp [alloc]
  have hy : net.IsOffloadingFeasible y := ⟨fun _ ↦ by simp [net, y],
    fun _ ↦ by simp [net, y], fun _ ↦ by simp [y], fun _ ↦ by simp [y],
    fun _ _ ↦ by simp [y]⟩
  have hInt : net.interCellInterference alloc 0 0 = 0 := by
    rw [interCellInterference_apply, Finset.univ_unique,
      show net.assignedServer 0 = (0 : Fin 1) from rfl]
    simp
  have hRate : net.userDataRate alloc 0 = 1 := by
    rw [userDataRate_apply, Fin.sum_univ_one, subchannelRate_apply, hInt]
    simp [net, alloc]
    norm_num [Real.logb_self_eq_one one_lt_two]
  have hComm : net.commDelay alloc y 0 = 1 := by
    rw [commDelay_apply, hRate, offloadedBits_apply]
    simp [net, y]
  have hLit : literalLemma1CommTerm (net.taskSize 0) (net.userDataRate alloc 0) = 1 / 2 := by
    rw [literalLemma1CommTerm, hRate]
    simp [net]
  have hAct : net.IsActiveOffloadingPair alloc y := by
    refine ⟨fun u _ ↦ ?_, fun u j _ ↦ ?_⟩
    · fin_cases u
      simpa only [Fin.zero_eta] using (by linarith [hRate] : (0 : ℝ) < net.userDataRate alloc 0)
    · fin_cases u; fin_cases j; simp [alloc]
  refine ⟨net, alloc, y, hNet, ⟨hAlloc, hy, hAct⟩, hRate, ?_⟩
  linarith

/-- Witness showing that literal Lemma 2 `(14)` without `B` disagrees with both
`net.rateSurrogate` and `net.powerSubchannelRate` at bandwidth `B = 2`, on a power-feasible point
with the optimal auxiliary matrix `Z = net.rateSurrogateAux P` and positive surrogate argument. -/
theorem exists_literal_lemma2_ne_rateSurrogate :
    ∃ (net : MECNetwork 1 1 1 1) (P Z : Fin 1 → Fin 1 → ℝ),
      net.IsWellFormed ∧
      (∀ u n, 0 ≤ P u n ∧ P u n ≤ net.maxPower u) ∧
      Z = net.rateSurrogateAux P ∧
      0 < net.rateSurrogateArg P Z 0 0 ∧
      literalLemma2Rate
          (net.channelGain 0 (net.assignedServer 0) 0 * P 0 0)
          (net.powerInterference P 0 0 + net.noisePower) (Z 0 0) ≠
        net.rateSurrogate P Z 0 0 ∧
      literalLemma2Rate
          (net.channelGain 0 (net.assignedServer 0) 0 * P 0 0)
          (net.powerInterference P 0 0 + net.noisePower) (Z 0 0) ≠
        net.powerSubchannelRate P 0 0 := by
  let net : MECNetwork 1 1 1 1 := ⟨2, 1, fun _ ↦ 0, fun _ ↦ 0, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  have hNet : net.IsWellFormed := ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  let P : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let Z : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hPFeas : ∀ u n, 0 ≤ P u n ∧ P u n ≤ net.maxPower u := fun _ _ ↦
    ⟨by dsimp only [P]; norm_num, by dsimp only [P, net]; norm_num⟩
  have hInt : net.powerInterference P 0 0 = 0 := by
    rw [powerInterference_apply, Finset.univ_unique,
      show net.assignedServer 0 = (0 : Fin 1) from rfl]
    simp
  have hZ : Z = net.rateSurrogateAux P := by
    funext u n
    rw [Subsingleton.elim u 0, Subsingleton.elim n 0, rateSurrogateAux_apply,
      Optimization.quadMaxAux_def, hInt]
    simp [net, P, Z]
  have hArg : 1 + Optimization.quadMaxSurrogate
      (net.channelGain 0 (net.assignedServer 0) 0 * P 0 0)
      (net.powerInterference P 0 0 + net.noisePower) (Z 0 0) = 2 := by
    rw [Optimization.quadMaxSurrogate_def, hInt]
    simp [net, P, Z]
  have hArgPos : 0 < net.rateSurrogateArg P Z 0 0 := by
    rw [rateSurrogateArg_apply, hArg]
    norm_num
  have hLit : literalLemma2Rate
      (net.channelGain 0 (net.assignedServer 0) 0 * P 0 0)
      (net.powerInterference P 0 0 + net.noisePower) (Z 0 0) = 1 := by
    rw [literalLemma2Rate, hArg, Real.logb_self_eq_one one_lt_two]
  have hTrue : net.rateSurrogate P Z 0 0 = 2 := by
    rw [rateSurrogate_apply, Optimization.logSinrSurrogate_def, hArg, Real.logb_self_eq_one
      one_lt_two]
    simp [net]
  have hRate : net.powerSubchannelRate P 0 0 = 2 := by
    rw [powerSubchannelRate_apply, hInt]
    simp [net, P]
    norm_num [Real.logb_self_eq_one one_lt_two]
  exact ⟨net, P, Z, hNet, hPFeas, hZ, hArgPos, by linarith, by linarith⟩

/-- Witness showing that without an explicit positivity restriction on the logarithm argument,
`net.rateSurrogateArg P₁ (net.rateSurrogateAux P₀) 0 0` can become strictly negative (`-1 < 0`)
on a well-formed network with strictly positive, power-budget-feasible `P₀, P₁` and strictly
positive achieved rate `0 < net.powerUserRate P₁ 0`, leaving the real logarithm in literal Lemma 2
(Eq. (14)) undefined. -/
theorem exists_rateSurrogateArg_neg :
    ∃ (net : MECNetwork 1 1 1 1) (P₀ P₁ : Fin 1 → Fin 1 → ℝ),
      net.IsWellFormed ∧
      (∀ u n, 0 ≤ P₀ u n ∧ P₀ u n ≤ net.maxPower u) ∧
      (∀ u n, 0 ≤ P₁ u n ∧ P₁ u n ≤ net.maxPower u) ∧
      0 < P₀ 0 0 ∧
      0 < P₁ 0 0 ∧
      0 < net.powerUserRate P₁ 0 ∧
      net.rateSurrogateArg P₁ (net.rateSurrogateAux P₀) 0 0 < 0 := by
  let net : MECNetwork 1 1 1 1 := ⟨1, 1, fun _ ↦ 0, fun _ ↦ 0, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun _ _ ↦ 0, fun _ ↦ 4, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  have hNet : net.IsWellFormed := ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  let P₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 4
  let P₁ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 4
  have hInt₀ : net.powerInterference P₀ 0 0 = 0 := by
    rw [powerInterference_apply, Finset.univ_unique,
      show net.assignedServer 0 = (0 : Fin 1) from rfl]
    simp
  have hInt₁ : net.powerInterference P₁ 0 0 = 0 := by
    rw [powerInterference_apply, Finset.univ_unique,
      show net.assignedServer 0 = (0 : Fin 1) from rfl]
    simp
  have hSqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAux : net.rateSurrogateAux P₀ 0 0 = 2 := by
    rw [rateSurrogateAux_apply, Optimization.quadMaxAux_def, hInt₀]
    simp [net, P₀, hSqrt4]
  have hArg : net.rateSurrogateArg P₁ (net.rateSurrogateAux P₀) 0 0 = -1 := by
    rw [rateSurrogateArg_apply, Optimization.quadMaxSurrogate_def, hInt₁, hAux]
    simp [net, P₁, hSqrt4]
    norm_num
  have hP₁Nonneg : ∀ u n, 0 ≤ P₁ u n := fun _ _ ↦ by dsimp only [P₁]; norm_num
  have hP₁Sub : 0 < net.powerSubchannelRate P₁ 0 0 :=
    powerSubchannelRate_pos_of_pos hNet hP₁Nonneg
      (by dsimp only [P₁]; norm_num) (by dsimp only [net]; norm_num)
  have hP₁Rate : 0 < net.powerUserRate P₁ 0 :=
    powerUserRate_pos_of_subchannelRate_pos hNet hP₁Nonneg hP₁Sub
  refine ⟨net, P₀, P₁, hNet,
    fun _ _ ↦ ⟨by dsimp only [P₀]; norm_num, by dsimp only [P₀, net]; norm_num⟩,
    fun _ _ ↦ ⟨by dsimp only [P₁]; norm_num, by dsimp only [P₁, net]; norm_num⟩,
    by dsimp only [P₀]; norm_num, by dsimp only [P₁]; norm_num, hP₁Rate, ?_⟩
  linarith

end ErrataCounterexamples

end Papers.arxiv_2101_03405
