module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Mark F. Flanagan, Derrick
   Wing Kwan Ng, Le-Nam Tran, "On the Secrecy Rate under Statistical QoS Provisioning for
   RIS-Assisted MISO Wiretap Channel", arXiv:2105.14641 (v1), https://arxiv.org/abs/2105.14641.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2105_14641.BeamformingOpt
public import Papers.arxiv_2105_14641.PhaseShiftOpt

import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Block Coordinate Ascent Method: Convergence and Stationarity Analysis

This module formalizes Algorithm 1 (lines 520–548) and Section III.C
(Convergence Analysis, lines 551–572) of `Draft_Vaibhav_v5.tex`
(`arXiv:2105.14641v1`) under standard Lean axioms.

## Main declarations

- `phaseSweepAux`, `phaseSweep`, `bcamStep`, `bcamIterates`: sequential coordinate-ascent sweep
  over RIS elements `l \in \{0, \dots, N_{\mathrm{ris}} - 1\}` and full alternating-optimization
  iterates.
- `bcamIterates_mem_feasible`, `sinrRatio_bcamIterates_succ_step_le`,
  `monotone_sinrRatio_bcamIterates_succ`, `bcamIterates_tail_objective_converges`,
  `sinrRatio_bcamIterates_step_le_of_two_le`, `monotone_sinrRatio_bcamIterates`,
  `bcamIterates_objective_tendsto`, `bcamIterates_objective_converges`,
  `exists_fin_one_bcam_step_zero_drop_and_not_stationary`: feasibility preservation, unconditional
  tail convergence from `n = 1` for all `N \ge 1`, full monotonic convergence
  `f(\mathbf{w}_n, \boldsymbol{\theta}_n) \to f_\ast` for `N \ge 2`, and `N = 1` step-0
  counterexample.
- `sublevelFeasibleSet`, `isCompact_sublevelFeasibleSet`,
  `bcamIterates_exists_convergent_subsequence`: compactness of the sublevel feasible set
  `\mathcal{S}` and existence of a convergent subsequence
  `(\mathbf{w}_{n_j}, \boldsymbol{\theta}_{n_j}) \to (\mathbf{w}_\ast, \boldsymbol{\theta}_\ast)`
  with `f(\mathbf{w}_\ast, \boldsymbol{\theta}_\ast) = f_\ast`.
- `IsBlockCoordinateMaximizer`, `HasUniquePhaseCoordMax`, `hasUniquePhaseCoordMax_congr_update`,
  `isBlockCoordinateMaximizer_of_subseq_limit_fin_one`,
  `isBlockCoordinateMaximizer_of_unique_coord_max`,
  `directional_stationary_of_isBlockCoordinateMaximizer`: block-coordinate and first-order
  directional stationarity of limit points unconditionally for 2-block alternation
  (`N_{\mathrm{ris}} = 1`, `N \ge 2`) and under unique single-element maximizers
  (`HasUniquePhaseCoordMax`) for general `N_{\mathrm{ris}}` (Bertsekas, Section 2.7 /
  Proposition 2.7.1).

## Source correspondence

`Draft_Vaibhav_v5.tex`:
- Algorithm 1 (lines 520–548): Block Coordinate Ascent Method.
- Section III.C (lines 551–572): Convergence analysis of Algorithm 1.

## Formalization Notes

- Section III.C (lines 553–571): because Algorithm 1 updates `\mathbf{w}_n` via Eq. (8)
  (`\Vert\mathbf{w}_n\Vert^2 = P` for all `n \ge 1`), in the single-antenna boundary case `N = 1`
  when `\lvert z_b(\boldsymbol{\theta})\rvert < \lvert z_e(\boldsymbol{\theta})\rvert` and
  `\mathbf{w}_0 = \mathbf{0}`, step `0 \to 1` strictly decreases `f` and subsequential limit points
  satisfy `\Vert\mathbf{w}_\ast\Vert^2 = P` rather than `\mathbf{w}_\ast = \mathbf{0}`
  (`exists_fin_one_bcam_step_zero_drop_and_not_stationary`); tail monotonicity from `n = 1` holds
  for all `N \ge 1` (`bcamIterates_tail_objective_converges`), and full convergence holds for
  `N \ge 2`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2105_14641

/-! ### Algorithm 1: Block Coordinate Ascent Method -/

section AlgorithmOne

variable {N N_ris : ℕ}

/-- Sequential coordinate-ascent sweep over the first `k ≤ N_ris` RIS elements
(Algorithm 1, lines 4–7). -/
noncomputable def phaseSweepAux (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    (k : ℕ) → k ≤ N_ris → Fin N_ris → ℂ
  | 0, _ => θ
  | k + 1, hk =>
    let θ' := phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ k (Nat.le_of_succ_le hk)
    let l : Fin N_ris := ⟨k, hk⟩
    Function.update θ' l (optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ' l)

@[simp]
theorem phaseSweepAux_zero (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (hk : 0 ≤ N_ris) :
    phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ 0 hk = θ := by
  unfold phaseSweepAux
  rfl

theorem phaseSweepAux_succ (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (k : ℕ) (hk : k + 1 ≤ N_ris) :
    phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ (k + 1) hk =
      let θ' := phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ k (Nat.le_of_succ_le hk)
      let l : Fin N_ris := ⟨k, hk⟩
      Function.update θ' l (optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ' l) := by
  unfold phaseSweepAux
  cases k <;> rfl

/-- Full sequential RIS phase-shift sweep across all `N_ris` elements
(Algorithm 1, lines 4–7). -/
noncomputable def phaseSweep (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) : Fin N_ris → ℂ :=
  phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ N_ris le_rfl

theorem phaseSweep_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    phaseSweep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ =
      phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ N_ris le_rfl := by
  unfold phaseSweep; rfl

theorem phaseSweepAux_mem_feasiblePhaseShifts (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) {θ : Fin N_ris → ℂ}
    (hθ : θ ∈ feasiblePhaseShifts N_ris) :
    ∀ (k : ℕ) (hk : k ≤ N_ris),
      phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ k hk ∈
        feasiblePhaseShifts N_ris
  | 0, _ => hθ
  | k + 1, hk =>
    update_optimalPhaseShift_mem_feasiblePhaseShifts H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
      (phaseSweepAux_mem_feasiblePhaseShifts H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w hθ k
        (Nat.le_of_succ_le hk))
      ⟨k, hk⟩

/-- Feasibility preservation of a full RIS phase-shift sweep. -/
theorem phaseSweep_mem_feasiblePhaseShifts (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) {θ : Fin N_ris → ℂ}
    (hθ : θ ∈ feasiblePhaseShifts N_ris) :
    phaseSweep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ∈ feasiblePhaseShifts N_ris :=
  phaseSweepAux_mem_feasiblePhaseShifts H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w hθ N_ris le_rfl

theorem sinrRatio_le_phaseSweepAux (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) {θ : Fin N_ris → ℂ}
    (hθ : θ ∈ feasiblePhaseShifts N_ris) :
    ∀ (k : ℕ) (hk : k ≤ N_ris),
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ≤
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
          (phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ k hk)
  | 0, _ => le_rfl
  | k + 1, hk => by
    have hk' : k ≤ N_ris := Nat.le_of_succ_le hk
    set θ' := phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ k hk'
    set l : Fin N_ris := ⟨k, hk⟩
    have hθ' : θ' ∈ feasiblePhaseShifts N_ris :=
      phaseSweepAux_mem_feasiblePhaseShifts H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w hθ k hk'
    have hih := sinrRatio_le_phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w hθ k hk'
    have hstep : sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ' ≤
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
          (Function.update θ' l
            (optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ' l)) := by
      conv_lhs => rw [← Function.update_eq_self l θ']
      exact sinrRatio_update_le_optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ' l
        ((mem_feasiblePhaseShifts_iff.mp hθ') l)
    exact hih.trans hstep

/-- Monotonicity of the secrecy SINR ratio under a full RIS phase-shift sweep. -/
theorem sinrRatio_le_phaseSweep (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) {θ : Fin N_ris → ℂ}
    (hθ : θ ∈ feasiblePhaseShifts N_ris) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
        (phaseSweep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ) :=
  sinrRatio_le_phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w hθ N_ris le_rfl

/-- One outer iteration of Algorithm 1 (lines 3–8): given
`(\mathbf{w}, \boldsymbol{\theta})`, update
`\mathbf{w}' = \mathbf{w}_{\mathrm{opt}}(\boldsymbol{\theta})` via Eq. (8) and
sweep `\boldsymbol{\theta}'` element-by-element via Eq. (19). -/
noncomputable def bcamStep [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P)
    (state : EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ)) :
    EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ) :=
  let w' := optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP state.2
  (w', phaseSweep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' state.2)

theorem bcamStep_def [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P)
    (state : EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ)) :
    bcamStep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP state =
      let w' := optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP state.2
      (w', phaseSweep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' state.2) := by
  unfold bcamStep; rfl

/-- Sequence of iterates `(\mathbf{w}_n, \boldsymbol{\theta}_n)` generated by Algorithm 1
from initial feasible point `(\mathbf{w}_0, \boldsymbol{\theta}_0)`. -/
noncomputable def bcamIterates [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (w₀ : EuclideanSpace ℂ (Fin N)) (θ₀ : Fin N_ris → ℂ)
    (n : ℕ) : EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ) :=
  (bcamStep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP)^[n] (w₀, θ₀)

@[simp]
theorem bcamIterates_zero [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (w₀ : EuclideanSpace ℂ (Fin N)) (θ₀ : Fin N_ris → ℂ) :
    bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ 0 = (w₀, θ₀) := by
  unfold bcamIterates
  rfl

theorem bcamIterates_succ [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (w₀ : EuclideanSpace ℂ (Fin N)) (θ₀ : Fin N_ris → ℂ) (n : ℕ) :
    bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1) =
      bcamStep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n) :=
  Function.iterate_succ_apply' _ n _

end AlgorithmOne

/-! ### Section III.C: Monotonicity, Objective Convergence, and Stationarity -/

section ConvergenceAnalysis

variable {N N_ris : ℕ}

theorem bcamStep_mem_feasible [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {state : EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ)}
    (hθ : state.2 ∈ feasiblePhaseShifts N_ris) :
    bcamStep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP state ∈
      feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris := by
  rw [bcamStep_def]
  exact ⟨optimalBeamformer_mem_feasibleBeamformers H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP _,
    phaseSweep_mem_feasiblePhaseShifts H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat _ hθ⟩

/-- Every iterate `(\mathbf{w}_n, \boldsymbol{\theta}_n)` of Algorithm 1 remains in the joint
feasible set `\mathcal{S}_w \times \mathcal{S}_\theta`. -/
theorem bcamIterates_mem_feasible [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris) (n : ℕ) :
    bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n ∈
      feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris := by
  induction n with
  | zero => exact hInit
  | succ n ih =>
    rw [bcamIterates_succ]
    exact bcamStep_mem_feasible H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP ih.2

/-- After every beamforming update (`n \ge 1`), `\Vert\mathbf{w}_{n+1}\Vert^2 = P`. -/
theorem norm_sq_bcamIterates_succ_fst [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (w₀ : EuclideanSpace ℂ (Fin N)) (θ₀ : Fin N_ris → ℂ) (n : ℕ) :
    ‖(bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).1‖ ^ 2 = P := by
  rw [bcamIterates_succ, bcamStep_def]
  exact norm_sq_optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP _

/-- Second half-step monotonicity `f(\mathbf{w}_{n+1}, \boldsymbol{\theta}_n) \le
f(\mathbf{w}_{n+1}, \boldsymbol{\theta}_{n+1})` (Section III.C, line 555). -/
theorem sinrRatio_bcamIterates_mid_le_succ [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris) (n : ℕ) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2 ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).2 := by
  have hθn : (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2 ∈
      feasiblePhaseShifts N_ris :=
    (bcamIterates_mem_feasible H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit n).2
  rw [bcamIterates_succ, bcamStep_def]
  exact sinrRatio_le_phaseSweep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat _ hθn

/-- Unconditional step monotonicity from iteration `n + 1` to `n + 2` for any `[NeZero N]`:
`f(\mathbf{w}_{n+1}, \boldsymbol{\theta}_{n+1}) \le f(\mathbf{w}_{n+2}, \boldsymbol{\theta}_{n+1})
\le f(\mathbf{w}_{n+2}, \boldsymbol{\theta}_{n+2})`. -/
theorem sinrRatio_bcamIterates_succ_step_le [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris) (n : ℕ) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).2 ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 2)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).2 ∧
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 2)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).2 ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 2)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 2)).2 := by
  refine ⟨?_, sinrRatio_bcamIterates_mid_le_succ H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP hInit (n + 1)⟩
  have hnorm := norm_sq_bcamIterates_succ_fst H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n
  have hopt := sinrRatio_le_optimalBeamformer_of_norm_sq_eq H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).2 hnorm
  simpa only [bcamIterates_succ, bcamStep_def] using hopt

/-- Unconditional tail monotonicity `n \mapsto f(\mathbf{w}_{n+1}, \boldsymbol{\theta}_{n+1})`
from iteration `1` onward for all `N \ge 1`. -/
theorem monotone_sinrRatio_bcamIterates_succ [NeZero N]
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris) :
    Monotone (fun n ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).1
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).2) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  obtain ⟨h1, h2⟩ := sinrRatio_bcamIterates_succ_step_le H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP hInit n
  exact h1.trans h2

/-- Unconditional tail convergence of `n \mapsto f(\mathbf{w}_{n+1}, \boldsymbol{\theta}_{n+1})`
for all `N \ge 1`, including `N = 1`. -/
theorem bcamIterates_tail_objective_converges [NeZero N]
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris) :
    ∃ f_star : ℝ, Filter.Tendsto
      (fun n ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).2)
      Filter.atTop (nhds f_star) := by
  obtain ⟨M, hM⟩ := sinrRatio_bddAbove_on_feasible H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P
  have hbdd : BddAbove (Set.range (fun n ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).1
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).2)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hM ⟨bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1),
      bcamIterates_mem_feasible H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit (n + 1), rfl⟩
  exact ⟨_, tendsto_atTop_ciSup (monotone_sinrRatio_bcamIterates_succ H_ai h_ib_hat h_ie_hat
    h_ab_hat h_ae_hat P hP hInit) hbdd⟩

/-- Full two-half-step monotonicity
`f(\mathbf{w}_n, \boldsymbol{\theta}_n) \le f(\mathbf{w}_{n+1}, \boldsymbol{\theta}_n) \le
f(\mathbf{w}_{n+1}, \boldsymbol{\theta}_{n+1})` for all `n \ge 0` when `2 \le N`
(Section III.C, line 555). -/
theorem sinrRatio_bcamIterates_step_le_of_two_le (hN : 2 ≤ N)
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris) (n : ℕ) :
    have : NeZero N := ⟨by omega⟩
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2 ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2 ∧
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2 ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (n + 1)).2 := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨?_, sinrRatio_bcamIterates_mid_le_succ H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP hInit n⟩
  have hwn : (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1 ∈
      feasibleBeamformers N P :=
    (bcamIterates_mem_feasible H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit n).1
  have hOne := one_le_maxGeneralizedEigenvalue_of_two_le hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2
  have hopt := sinrRatio_le_optimalBeamformer_of_one_le H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP _ hOne hwn
  simpa only [bcamIterates_succ, bcamStep_def] using hopt

/-- Monotonicity of the objective sequence `n \mapsto f(\mathbf{w}_n, \boldsymbol{\theta}_n)`
generated by Algorithm 1 (Section III.C, line 556). -/
theorem monotone_sinrRatio_bcamIterates (hN : 2 ≤ N)
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris) :
    have : NeZero N := ⟨by omega⟩
    Monotone (fun n ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2) := by
  have : NeZero N := ⟨by omega⟩
  refine monotone_nat_of_le_succ fun n ↦ ?_
  obtain ⟨h1, h2⟩ := sinrRatio_bcamIterates_step_le_of_two_le hN H_ai h_ib_hat h_ie_hat
    h_ab_hat h_ae_hat P hP hInit n
  exact h1.trans h2

/-- Monotonicity of the achievable secrecy rate sequence
`n \mapsto R_s(\mathbf{w}_n, \boldsymbol{\theta}_n)` generated by Algorithm 1. -/
theorem monotone_achievableSecrecyRate_bcamIterates (hN : 2 ≤ N)
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris) :
    have : NeZero N := ⟨by omega⟩
    Monotone (fun n ↦ achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2) := by
  have : NeZero N := ⟨by omega⟩
  dsimp only
  intro m n hmn
  rw [achievableSecrecyRate_le_iff]
  exact monotone_sinrRatio_bcamIterates hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP hInit hmn

private lemma bcamIterates_objective_bddAbove [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris) :
    BddAbove (Set.range (fun n ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2)) := by
  obtain ⟨M, hM⟩ := sinrRatio_bddAbove_on_feasible H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hM ⟨bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n,
    bcamIterates_mem_feasible H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit n, rfl⟩

/-- Convergence of the objective sequence `f(\mathbf{w}_n, \boldsymbol{\theta}_n)` to its
supremum `f_\ast` (Section III.C, lines 559–560). -/
theorem bcamIterates_objective_tendsto (hN : 2 ≤ N)
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris) :
    have : NeZero N := ⟨by omega⟩
    Filter.Tendsto
      (fun n ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2)
      Filter.atTop
      (nhds (⨆ n, sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2)) := by
  have : NeZero N := ⟨by omega⟩
  exact tendsto_atTop_ciSup
    (monotone_sinrRatio_bcamIterates hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit)
    (bcamIterates_objective_bddAbove H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit)

/-- Existence of a finite limit
`f_\ast = \lim_{n \to \infty} f(\mathbf{w}_n, \boldsymbol{\theta}_n)` (Section III.C, line 560). -/
theorem bcamIterates_objective_converges (hN : 2 ≤ N)
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris) :
    have : NeZero N := ⟨by omega⟩
    ∃ f_star : ℝ, Filter.Tendsto
      (fun n ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2)
      Filter.atTop (nhds f_star) :=
  ⟨_, bcamIterates_objective_tendsto hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit⟩

/-- Sublevel feasible set
`\mathcal{S} = \{(\mathbf{w}, \boldsymbol{\theta}) \in \mathcal{S}_w \times \mathcal{S}_\theta
\mid f(\mathbf{w}, \boldsymbol{\theta}) \le f_\ast\}` (Section III.C, line 561). -/
def sublevelFeasibleSet (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P f_star : ℝ) : Set (EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ)) :=
  {p ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris |
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat p.1 p.2 ≤ f_star}

theorem sublevelFeasibleSet_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P f_star : ℝ) :
    sublevelFeasibleSet H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P f_star =
      {p ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris |
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat p.1 p.2 ≤ f_star} := by
  unfold sublevelFeasibleSet; rfl

/-- Compactness of `\mathcal{S}` by continuity of `f` and compactness of
`\mathcal{S}_w \times \mathcal{S}_\theta` (Section III.C, lines 562–564). -/
theorem isCompact_sublevelFeasibleSet (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P f_star : ℝ) :
    IsCompact (sublevelFeasibleSet H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P f_star) :=
  ((isCompact_feasibleBeamformers N P).prod (isCompact_feasiblePhaseShifts N_ris)).inter_right
    (isClosed_le (continuous_sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat) continuous_const)

/-- Existence of a convergent subsequence
`(\mathbf{w}_{n_j}, \boldsymbol{\theta}_{n_j}) \to (\mathbf{w}_\ast, \boldsymbol{\theta}_\ast)`
with `f(\mathbf{w}_\ast, \boldsymbol{\theta}_\ast) = f_\ast` (Section III.C, lines 564–567). -/
theorem bcamIterates_exists_convergent_subsequence (hN : 2 ≤ N)
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris) :
    have : NeZero N := ⟨by omega⟩
    let f_star := ⨆ n, sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2
    ∃ (w_star : EuclideanSpace ℂ (Fin N)) (θ_star : Fin N_ris → ℂ) (φ : ℕ → ℕ),
      (w_star, θ_star) ∈ sublevelFeasibleSet H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P f_star ∧
      StrictMono φ ∧
      Filter.Tendsto
        (fun j ↦ bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j))
        Filter.atTop (nhds (w_star, θ_star)) ∧
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star = f_star := by
  have : NeZero N := ⟨by omega⟩
  dsimp only
  set f_star := ⨆ n, sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1
    (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2
  have hmem : ∀ n : ℕ, bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n ∈
      sublevelFeasibleSet H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P f_star := fun n ↦
    ⟨bcamIterates_mem_feasible H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit n,
      le_ciSup
        (bcamIterates_objective_bddAbove H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit) n⟩
  obtain ⟨p_star, hp_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sublevelFeasibleSet H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P f_star).tendsto_subseq
      hmem
  have hlim1 : Filter.Tendsto
      (fun j ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).2)
      Filter.atTop (nhds (sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat p_star.1 p_star.2)) :=
    (continuous_sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat).continuousAt.tendsto.comp hφ_lim
  have hlim2 : Filter.Tendsto
      (fun j ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).2)
      Filter.atTop (nhds f_star) :=
    (bcamIterates_objective_tendsto hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit).comp
      hφ_mono.tendsto_atTop
  exact ⟨p_star.1, p_star.2, φ, hp_mem, hφ_mono, hφ_lim, tendsto_nhds_unique hlim1 hlim2⟩

/-- Block-coordinate stationarity (Bertsekas, Section 2.7) for Eq. (5):
`\mathbf{w}_\ast` globally maximizes `f(\cdot, \boldsymbol{\theta}_\ast)` over `\mathcal{S}_w`,
and each `\theta_{\ast,l}` globally maximizes `\theta_l \mapsto f(\mathbf{w}_\ast,
\mathrm{update}\ \boldsymbol{\theta}_\ast\ l\ \theta_l)` over the unit circle. -/
def IsBlockCoordinateMaximizer (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (w_star : EuclideanSpace ℂ (Fin N)) (θ_star : Fin N_ris → ℂ) : Prop :=
  (∀ w' ∈ feasibleBeamformers N P,
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' θ_star ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star) ∧
  (∀ (l : Fin N_ris) (θ_l : ℂ), ‖θ_l‖ = 1 →
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star (Function.update θ_star l θ_l) ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star)

theorem isBlockCoordinateMaximizer_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (w_star : EuclideanSpace ℂ (Fin N)) (θ_star : Fin N_ris → ℂ) :
    IsBlockCoordinateMaximizer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P w_star θ_star ↔
      (∀ w' ∈ feasibleBeamformers N P,
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' θ_star ≤
          sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star) ∧
      (∀ (l : Fin N_ris) (θ_l : ℂ), ‖θ_l‖ = 1 →
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star (Function.update θ_star l θ_l) ≤
          sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star) :=
  Iff.rfl

private lemma sinrRatio_subseq_limit_eq_iSup (hN : 2 ≤ N)
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris)
    {w_star : EuclideanSpace ℂ (Fin N)} {θ_star : Fin N_ris → ℂ}
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim :
      have : NeZero N := ⟨by omega⟩
      Filter.Tendsto
        (fun j ↦ bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j))
        Filter.atTop (nhds (w_star, θ_star))) :
    have : NeZero N := ⟨by omega⟩
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star =
      ⨆ n, sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2 := by
  have : NeZero N := ⟨by omega⟩
  have hlim1 :=
    (continuous_sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat).continuousAt.tendsto.comp hφ_lim
  have hlim2 :=
    (bcamIterates_objective_tendsto hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit).comp
      hφ_mono.tendsto_atTop
  exact tendsto_nhds_unique hlim1 hlim2

private lemma subseq_limit_beamformer_optimal (hN : 2 ≤ N)
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris)
    {w_star : EuclideanSpace ℂ (Fin N)} {θ_star : Fin N_ris → ℂ}
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim :
      have : NeZero N := ⟨by omega⟩
      Filter.Tendsto
        (fun j ↦ bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j))
        Filter.atTop (nhds (w_star, θ_star)))
    {w' : EuclideanSpace ℂ (Fin N)} (hw' : w' ∈ feasibleBeamformers N P) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' θ_star ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star := by
  have : NeZero N := ⟨by omega⟩
  set f_star := ⨆ n, sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1
    (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2
  have hf_star : sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star = f_star :=
    sinrRatio_subseq_limit_eq_iSup hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit
      hφ_mono hφ_lim
  rw [hf_star]
  have hcont_w' : Continuous (fun θ : Fin N_ris → ℂ ↦
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' θ) :=
    (continuous_sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat).comp
      (continuous_const.prodMk continuous_id)
  have hlim_w' : Filter.Tendsto
      (fun j ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w'
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).2)
      Filter.atTop (nhds (sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' θ_star)) :=
    hcont_w'.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hφ_lim)
  refine le_of_tendsto hlim_w' (Filter.Eventually.of_forall fun j ↦ ?_)
  have hOne := one_le_maxGeneralizedEigenvalue_of_two_le hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).2
  have h1 : sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w'
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).2 ≤
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j + 1)).1
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).2 := by
    have hopt := sinrRatio_le_optimalBeamformer_of_one_le H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      P hP _ hOne hw'
    simpa only [bcamIterates_succ, bcamStep_def] using hopt
  have h2 := sinrRatio_bcamIterates_mid_le_succ H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP hInit (φ j)
  have h3 := le_ciSup
    (bcamIterates_objective_bddAbove H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit) (φ j + 1)
  exact h1.trans (h2.trans h3)

private lemma continuous_sinrRatio_update (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (l : Fin N_ris) (θ_l : ℂ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ) ↦
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat p.1 (Function.update p.2 l θ_l)) := by
  have h1 := continuous_sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
  have h2 : Continuous (fun p : EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ) ↦
      (p.1, Function.update p.2 l θ_l)) := by
    refine continuous_fst.prodMk (continuous_pi fun m ↦ ?_)
    by_cases hm : m = l
    · subst hm; simpa only [Function.update_self] using continuous_const
    · have happly : Continuous (fun p : EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ) ↦ p.2 m) :=
        (continuous_apply m).comp continuous_snd
      simpa only [Function.update_of_ne hm] using happly
  exact h1.comp h2

/-- Unconditional 2-block stationarity (Bertsekas, Proposition 2.7.1 for `m = 2` blocks):
when `N_ris = 1` and `2 \le N`, every limit point `(\mathbf{w}_\ast, \boldsymbol{\theta}_\ast)`
of Algorithm 1 satisfies `IsBlockCoordinateMaximizer` without any uniqueness assumption. -/
theorem isBlockCoordinateMaximizer_of_subseq_limit_fin_one (hN : 2 ≤ N)
    (H_ai : Matrix (Fin 1) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin 1 → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin 1 → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts 1)
    {w_star : EuclideanSpace ℂ (Fin N)} {θ_star : Fin 1 → ℂ}
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim :
      have : NeZero N := ⟨by omega⟩
      Filter.Tendsto
        (fun j ↦ bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j))
        Filter.atTop (nhds (w_star, θ_star))) :
    IsBlockCoordinateMaximizer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P w_star θ_star := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨fun w' hw' ↦ subseq_limit_beamformer_optimal hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP hInit hφ_mono hφ_lim hw', ?_⟩
  intro l θ_l hθ_l
  have hl0 : l = 0 := Subsingleton.elim l 0
  subst hl0
  have hcont_upd :=
    continuous_sinrRatio_update H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 0 θ_l
  have hlim_lhs : Filter.Tendsto
      (fun j ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).1
        (Function.update
          (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).2 0 θ_l))
      Filter.atTop
      (nhds (sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star
        (Function.update θ_star 0 θ_l))) :=
    hcont_upd.continuousAt.tendsto.comp hφ_lim
  have hlim_rhs : Filter.Tendsto
      (fun j ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).2)
      Filter.atTop
      (nhds (sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star)) :=
    (continuous_sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat).continuousAt.tendsto.comp hφ_lim
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  have h0eq : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
  have hφ_pos : 1 ≤ φ j := hj.trans (hφ_mono.id_le j)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : φ j ≠ 0)
  rw [hm, bcamIterates_succ, bcamStep_def]
  dsimp only
  rw [phaseSweep_def, phaseSweepAux_succ, phaseSweepAux_zero]
  dsimp only
  rw [h0eq, Function.update_idem]
  exact sinrRatio_update_le_optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    _ _ 0 hθ_l

/-- Uniqueness of single-coordinate RIS phase maximizers at `(\mathbf{w}, \boldsymbol{\theta})`
(Bertsekas, Proposition 2.7.1 uniqueness condition): along each RIS element `l`, at most one
unit-modulus phase achieves the single-coordinate global maximum of
`u \mapsto f(\mathbf{w}, \mathrm{update}\ \boldsymbol{\theta}\ l\ u)`. -/
def HasUniquePhaseCoordMax (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) : Prop :=
  ∀ (l : Fin N_ris) (z₁ z₂ : ℂ), ‖z₁‖ = 1 → ‖z₂‖ = 1 →
    (∀ u : ℂ, ‖u‖ = 1 →
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l u) ≤
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l z₁)) →
    (∀ u : ℂ, ‖u‖ = 1 →
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l u) ≤
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l z₂)) →
    z₁ = z₂

theorem hasUniquePhaseCoordMax_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    HasUniquePhaseCoordMax H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ↔
      ∀ (l : Fin N_ris) (z₁ z₂ : ℂ), ‖z₁‖ = 1 → ‖z₂‖ = 1 →
        (∀ u : ℂ, ‖u‖ = 1 →
          sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l u) ≤
            sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l z₁)) →
        (∀ u : ℂ, ‖u‖ = 1 →
          sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l u) ≤
            sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l z₂)) →
        z₁ = z₂ :=
  Iff.rfl

/-- `HasUniquePhaseCoordMax` at coordinate `l` is invariant under replacing `θ l`, showing it
depends solely on `(\mathbf{w}, \{\theta_m\}_{m \ne l})` and never privileges `\theta_{\ast,l}`. -/
theorem hasUniquePhaseCoordMax_congr_update (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) (z₁ z₂ z : ℂ)
    (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1)
    (hU : HasUniquePhaseCoordMax H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
      (Function.update θ l z))
    (hmax₁ : ∀ u : ℂ, ‖u‖ = 1 →
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l u) ≤
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l z₁))
    (hmax₂ : ∀ u : ℂ, ‖u‖ = 1 →
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l u) ≤
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l z₂)) :
    z₁ = z₂ := by
  apply hU l z₁ z₂ hz₁ hz₂
  · intro u hu
    simpa only [Function.update_idem] using hmax₁ u hu
  · intro u hu
    simpa only [Function.update_idem] using hmax₂ u hu

/-- Multi-block stationarity (Bertsekas, Section 2.7 / Proposition 2.7.1) for general `N_ris`:
under unique single-coordinate maximizers at `(\mathbf{w}_\ast, \boldsymbol{\theta}_\ast)`, every
subsequential limit point of Algorithm 1 is a block-coordinate maximizer. -/
theorem isBlockCoordinateMaximizer_of_unique_coord_max (hN : 2 ≤ N)
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) {w₀ : EuclideanSpace ℂ (Fin N)} {θ₀ : Fin N_ris → ℂ}
    (hInit : (w₀, θ₀) ∈ feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris)
    {w_star : EuclideanSpace ℂ (Fin N)} {θ_star : Fin N_ris → ℂ}
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim :
      have : NeZero N := ⟨by omega⟩
      Filter.Tendsto
        (fun j ↦ bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j))
        Filter.atTop (nhds (w_star, θ_star)))
    (hUniq : HasUniquePhaseCoordMax H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star) :
    IsBlockCoordinateMaximizer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P w_star θ_star := by
  have : NeZero N := ⟨by omega⟩
  have hθ_star_mem : θ_star ∈ feasiblePhaseShifts N_ris :=
    (isCompact_feasiblePhaseShifts N_ris).isClosed.mem_of_tendsto
      (continuous_snd.continuousAt.tendsto.comp hφ_lim)
      (Filter.Eventually.of_forall fun j ↦
        (bcamIterates_mem_feasible H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit (φ j)).2)
  refine ⟨fun w' hw' ↦ subseq_limit_beamformer_optimal hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP hInit hφ_mono hφ_lim hw', ?_⟩
  have hw_lim : Filter.Tendsto
      (fun j ↦ (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).1)
      Filter.atTop (nhds w_star) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hf_star_eq : sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star =
      ⨆ n, sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ n).2 :=
    sinrRatio_subseq_limit_eq_iSup hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit
      hφ_mono hφ_lim
  let sweepState : ℕ → (k : ℕ) → k ≤ N_ris → Fin N_ris → ℂ := fun j k hk ↦
    if hj : φ j = 0 then θ₀
    else phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).1
      (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j - 1)).2 k hk
  have hsweep_mem : ∀ (j k : ℕ) (hk : k ≤ N_ris),
      sweepState j k hk ∈ feasiblePhaseShifts N_ris := by
    intro j k hk
    dsimp [sweepState]
    split_ifs with hj
    · exact hInit.2
    · exact phaseSweepAux_mem_feasiblePhaseShifts H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat _
        (bcamIterates_mem_feasible H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit
          (φ j - 1)).2 k hk
  have hsweep_top : ∀ j : ℕ, 1 ≤ j →
      sweepState j N_ris le_rfl =
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).2 := by
    intro j hj
    have hφ_pos : 1 ≤ φ j := hj.trans (hφ_mono.id_le j)
    have hφ_ne : φ j ≠ 0 := by omega
    dsimp [sweepState]
    split_ifs with h0
    · exact absurd h0 hφ_ne
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hφ_ne
      simp only [hm, Nat.succ_sub_one, bcamIterates_succ, bcamStep_def, phaseSweep_def]
  have hsweep_tendsto : ∀ (d : ℕ) (hd : d ≤ N_ris),
      Filter.Tendsto (fun j ↦ sweepState j (N_ris - d) (Nat.sub_le N_ris d))
        Filter.atTop (nhds θ_star) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hθ_lim : Filter.Tendsto
          (fun j ↦ (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).2)
          Filter.atTop (nhds θ_star) :=
        continuous_snd.continuousAt.tendsto.comp hφ_lim
      refine hθ_lim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with j hj
      exact (hsweep_top j hj).symm
    | succ d ih =>
      intro hd
      have hd' : d ≤ N_ris := Nat.le_of_succ_le hd
      have hk_lt : N_ris - (d + 1) < N_ris := by omega
      have hk_succ : N_ris - (d + 1) + 1 = N_ris - d := by omega
      set k := N_ris - (d + 1)
      let l : Fin N_ris := ⟨k, hk_lt⟩
      have hnext_lim : Filter.Tendsto (fun j ↦ sweepState j (k + 1) (by omega))
          Filter.atTop (nhds θ_star) := by
        convert ih hd' using 2 with j
        congr 1
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε_pos, hε_freq⟩ := hnot
      choose ψ₀ hψ₀_ge hψ₀_dist using hε_freq
      let ψ : ℕ → ℕ := Nat.rec (ψ₀ 0) fun i prev ↦ ψ₀ (prev + 1)
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun i ↦ by
        have hge := hψ₀_ge (ψ i + 1)
        change ψ i + 1 ≤ ψ (i + 1) at hge
        omega
      obtain ⟨θ', hθ'_mem, χ, hχ_mono, hχ_lim⟩ :=
        (isCompact_feasiblePhaseShifts N_ris).tendsto_subseq
          (fun i ↦ hsweep_mem (ψ i) k (by omega))
      set σ := ψ ∘ χ
      have hσ_mono : StrictMono σ := hψ_mono.comp hχ_mono
      have hσ_ge1 : ∀ i : ℕ, 1 ≤ σ (i + 1) := fun i ↦
        (Nat.le_add_left 1 i).trans (hσ_mono.id_le (i + 1))
      have hsucc_mono : StrictMono (fun i : ℕ ↦ i + 1) :=
        strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _
      have hnext_sub : Filter.Tendsto (fun i ↦ sweepState (σ (i + 1)) (k + 1) (by omega))
          Filter.atTop (nhds θ_star) :=
        hnext_lim.comp (hσ_mono.comp hsucc_mono).tendsto_atTop
      have hcurr_sub : Filter.Tendsto (fun i ↦ sweepState (σ (i + 1)) k (by omega))
          Filter.atTop (nhds θ') :=
        hχ_lim.comp hsucc_mono.tendsto_atTop
      have hw_sub : Filter.Tendsto
          (fun i ↦ (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀
            (φ (σ (i + 1)))).1)
          Filter.atTop (nhds w_star) :=
        hw_lim.comp (hσ_mono.comp hsucc_mono).tendsto_atTop
      have hstep_eq : ∀ i : ℕ,
          sweepState (σ (i + 1)) (k + 1) (by omega) =
            Function.update (sweepState (σ (i + 1)) k (by omega)) l
              (optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
                (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀
                  (φ (σ (i + 1)))).1
                (sweepState (σ (i + 1)) k (by omega)) l) := by
        intro i
        have hφ_pos : 1 ≤ φ (σ (i + 1)) := (hσ_ge1 i).trans (hφ_mono.id_le _)
        have hφ_ne : φ (σ (i + 1)) ≠ 0 := by omega
        dsimp [sweepState]
        split_ifs with h0
        · exact absurd h0 hφ_ne
        · rw [phaseSweepAux_succ]
      have hcoord_eq : ∀ m : Fin N_ris, m ≠ l → θ' m = θ_star m := by
        intro m hm
        have h1 : Filter.Tendsto (fun i ↦ sweepState (σ (i + 1)) (k + 1) (by omega) m)
            Filter.atTop (nhds (θ_star m)) :=
          (continuous_apply m).continuousAt.tendsto.comp hnext_sub
        have h2 : Filter.Tendsto (fun i ↦ sweepState (σ (i + 1)) k (by omega) m)
            Filter.atTop (nhds (θ' m)) :=
          (continuous_apply m).continuousAt.tendsto.comp hcurr_sub
        have heq : (fun i ↦ sweepState (σ (i + 1)) (k + 1) (by omega) m) =
            (fun i ↦ sweepState (σ (i + 1)) k (by omega) m) := by
          ext i
          rw [hstep_eq i, Function.update_of_ne hm]
        rw [heq] at h1
        exact tendsto_nhds_unique h2 h1
      have hupd_θ' : Function.update θ_star l (θ' l) = θ' := by
        ext m
        by_cases hm : m = l
        · subst hm; simp
        · simp [hm, (hcoord_eq m hm).symm]
      have hpair_curr : Filter.Tendsto
          (fun i ↦ ((bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀
            (φ (σ (i + 1)))).1, sweepState (σ (i + 1)) k (by omega)))
          Filter.atTop (nhds (w_star, θ')) := by
        rw [nhds_prod_eq]
        exact hw_sub.prodMk hcurr_sub
      have hpair_next : Filter.Tendsto
          (fun i ↦ ((bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀
            (φ (σ (i + 1)))).1, sweepState (σ (i + 1)) (k + 1) (by omega)))
          Filter.atTop (nhds (w_star, θ_star)) := by
        rw [nhds_prod_eq]
        exact hw_sub.prodMk hnext_sub
      have hle_star : ∀ u : ℂ, ‖u‖ = 1 →
          sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star (Function.update θ_star l u) ≤
            sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star := by
        intro u hu
        have hupd_star : Function.update θ_star l u = Function.update θ' l u := by
          ext m
          by_cases hm : m = l
          · subst hm; simp
          · simp [hm, hcoord_eq m hm]
        rw [hupd_star]
        have hlim_l := (continuous_sinrRatio_update H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
          l u).continuousAt.tendsto.comp hpair_curr
        have hlim_r :=
          (continuous_sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat
            h_ae_hat).continuousAt.tendsto.comp hpair_next
        refine le_of_tendsto_of_tendsto' hlim_l hlim_r fun i ↦ ?_
        dsimp only [Function.comp_apply]
        rw [hstep_eq i]
        exact sinrRatio_update_le_optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
          _ _ l hu
      have hstar_le_θ' :
          sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star ≤
            sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ' := by
        have hprev_tendsto : Filter.Tendsto
            (fun i ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
              (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀
                (φ (σ (i + 1)) - 1)).1
              (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀
                (φ (σ (i + 1)) - 1)).2)
            Filter.atTop
            (nhds (sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star)) := by
          rw [hf_star_eq]
          have hobj :=
            bcamIterates_objective_tendsto hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit
          have hsub_atTop : Filter.Tendsto (fun i ↦ φ (σ (i + 1)) - 1)
              Filter.atTop Filter.atTop := by
            rw [Filter.tendsto_atTop_atTop]
            intro b
            refine ⟨b, fun i hi ↦ ?_⟩
            have hle1 : b + 1 ≤ i + 1 := Nat.add_le_add_right hi 1
            have hle2 : i + 1 ≤ σ (i + 1) := hσ_mono.id_le (i + 1)
            have hle3 : σ (i + 1) ≤ φ (σ (i + 1)) := hφ_mono.id_le (σ (i + 1))
            omega
          exact hobj.comp hsub_atTop
        have hlim_r :=
          (continuous_sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat
            h_ae_hat).continuousAt.tendsto.comp hpair_curr
        refine le_of_tendsto_of_tendsto' hprev_tendsto hlim_r fun i ↦ ?_
        dsimp only [Function.comp_apply]
        have hφ_pos : 1 ≤ φ (σ (i + 1)) := (hσ_ge1 i).trans (hφ_mono.id_le _)
        have hφ_ne : φ (σ (i + 1)) ≠ 0 := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hφ_ne
        have h1 : sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
            (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ m).1
            (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ m).2 ≤
          sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
            (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (m + 1)).1
            (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ m).2 :=
          (sinrRatio_bcamIterates_step_le_of_two_le hN H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
            P hP hInit m).1
        have h2 : sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
            (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (m + 1)).1
            (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ m).2 ≤
          sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
            (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (m + 1)).1
            (phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
              (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (m + 1)).1
              (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ m).2
              k (by omega)) :=
          sinrRatio_le_phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat _
            (bcamIterates_mem_feasible H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP hInit m).2
            k (by omega)
        dsimp [sweepState]
        split_ifs with h0
        · exact absurd h0 hφ_ne
        · simpa only [hm, Nat.succ_sub_one] using h1.trans h2
      have hθ'_l_max : ∀ u : ℂ, ‖u‖ = 1 →
          sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star (Function.update θ_star l u) ≤
            sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star
              (Function.update θ_star l (θ' l)) := fun u hu ↦ by
        rw [hupd_θ']
        exact (hle_star u hu).trans hstar_le_θ'
      have hθ_star_l_max : ∀ u : ℂ, ‖u‖ = 1 →
          sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star (Function.update θ_star l u) ≤
            sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star
              (Function.update θ_star l (θ_star l)) := fun u hu ↦ by
        rw [Function.update_eq_self]
        exact hle_star u hu
      have hl_eq : θ' l = θ_star l :=
        hUniq l (θ' l) (θ_star l)
          ((mem_feasiblePhaseShifts_iff.mp hθ'_mem) l)
          ((mem_feasiblePhaseShifts_iff.mp hθ_star_mem) l)
          hθ'_l_max hθ_star_l_max
      have hθ'_eq : θ' = θ_star := by
        ext m
        by_cases hm : m = l
        · subst hm; exact hl_eq
        · exact hcoord_eq m hm
      rw [hθ'_eq] at hχ_lim
      have hev := Metric.tendsto_atTop.mp hχ_lim ε hε_pos
      obtain ⟨i, hi⟩ := hev
      have hdist_lt := hi i le_rfl
      dsimp only [Function.comp_apply] at hdist_lt
      have hdist_ge : ε ≤ dist (sweepState (ψ (χ i)) k (by omega)) θ_star := by
        cases hχ_i : χ i with
        | zero => exact hψ₀_dist 0
        | succ r => exact hψ₀_dist (ψ r + 1)
      linarith
  intro l θ_l hθ_l
  have hk_le : l.1 + 1 ≤ N_ris := l.2
  have hd_le : N_ris - l.1 ≤ N_ris := Nat.sub_le N_ris l.1
  have hd1_le : N_ris - (l.1 + 1) ≤ N_ris := Nat.sub_le N_ris (l.1 + 1)
  have hlim_k : Filter.Tendsto (fun j ↦ sweepState j l.1 (Nat.le_of_succ_le hk_le))
      Filter.atTop (nhds θ_star) := by
    convert hsweep_tendsto (N_ris - l.1) hd_le using 2 with j
    congr 1
    omega
  have hlim_k1 : Filter.Tendsto (fun j ↦ sweepState j (l.1 + 1) hk_le)
      Filter.atTop (nhds θ_star) := by
    convert hsweep_tendsto (N_ris - (l.1 + 1)) hd1_le using 2 with j
    congr 1
    omega
  have hpair_k : Filter.Tendsto
      (fun j ↦ ((bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).1,
        sweepState j l.1 (Nat.le_of_succ_le hk_le)))
      Filter.atTop (nhds (w_star, θ_star)) := by
    rw [nhds_prod_eq]
    exact hw_lim.prodMk hlim_k
  have hpair_k1 : Filter.Tendsto
      (fun j ↦ ((bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP w₀ θ₀ (φ j)).1,
        sweepState j (l.1 + 1) hk_le))
      Filter.atTop (nhds (w_star, θ_star)) := by
    rw [nhds_prod_eq]
    exact hw_lim.prodMk hlim_k1
  have hlim_l := (continuous_sinrRatio_update H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    l θ_l).continuousAt.tendsto.comp hpair_k
  have hlim_r :=
    (continuous_sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat).continuousAt.tendsto.comp
      hpair_k1
  refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  have hφ_pos : 1 ≤ φ j := hj.trans (hφ_mono.id_le j)
  have hφ_ne : φ j ≠ 0 := by omega
  dsimp [sweepState, Function.comp_apply]
  split_ifs with h0
  · exact absurd h0 hφ_ne
  · exact sinrRatio_update_le_optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      _ _ l hθ_l

/-- First-order directional and coordinate stationarity from `IsBlockCoordinateMaximizer`:
1. along every RIS coordinate `l`, the angular derivative of
   `\phi \mapsto f(\mathbf{w}_\ast, \mathrm{update}\ \boldsymbol{\theta}_\ast\ l\ e^{j\phi})`
   vanishes at `\phi_l = \arg(\theta_{\ast,l})`;
2. along every feasible segment `(1 - t)\mathbf{w}_\ast + t\mathbf{w}'` (`t \in [0, 1]`),
   the segment stays inside `\mathcal{S}_w` and `f((1 - t)\mathbf{w}_\ast + t\mathbf{w}',
   \boldsymbol{\theta}_\ast) \le f(\mathbf{w}_\ast, \boldsymbol{\theta}_\ast)`. -/
theorem directional_stationary_of_isBlockCoordinateMaximizer
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    {P : ℝ} (hP : 0 ≤ P) {w_star : EuclideanSpace ℂ (Fin N)} {θ_star : Fin N_ris → ℂ}
    (hw_star : w_star ∈ feasibleBeamformers N P) (hθ_star : θ_star ∈ feasiblePhaseShifts N_ris)
    (hMax : IsBlockCoordinateMaximizer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P w_star θ_star) :
    (∀ l : Fin N_ris,
      HasDerivAt
        (fun φ : ℝ ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star
          (Function.update θ_star l (Complex.exp (Complex.I * ↑φ))))
        0 (Complex.arg (θ_star l))) ∧
    (∀ w' ∈ feasibleBeamformers N P, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • w_star + t • w' ∈ feasibleBeamformers N P ∧
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat ((1 - t) • w_star + t • w') θ_star ≤
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w_star θ_star) := by
  refine ⟨fun l ↦ deriv_sinrRatio_update_exp_eq_zero_of_coord_max H_ai h_ib_hat h_ie_hat h_ab_hat
    h_ae_hat w_star hθ_star l (hMax.2 l), fun w' hw' t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hw_s : ‖w_star‖ ≤ Real.sqrt P := by
    rw [← Real.sqrt_sq (norm_nonneg w_star)]
    exact Real.sqrt_le_sqrt (mem_feasibleBeamformers_iff.mp hw_star)
  have hw_p : ‖w'‖ ≤ Real.sqrt P := by
    rw [← Real.sqrt_sq (norm_nonneg w')]
    exact Real.sqrt_le_sqrt (mem_feasibleBeamformers_iff.mp hw')
  have hnorm_seg : ‖(1 - t) • w_star + t • w'‖ ≤ Real.sqrt P := by
    calc ‖(1 - t) • w_star + t • w'‖
        ≤ ‖(1 - t) • w_star‖ + ‖t • w'‖ := norm_add_le _ _
      _ = (1 - t) * ‖w_star‖ + t * ‖w'‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * Real.sqrt P + t * Real.sqrt P := by gcongr
      _ = Real.sqrt P := by ring
  have hw_seg : (1 - t) • w_star + t • w' ∈ feasibleBeamformers N P := by
    rw [mem_feasibleBeamformers_iff]
    calc ‖(1 - t) • w_star + t • w'‖ ^ 2 ≤ Real.sqrt P ^ 2 := by gcongr
      _ = P := Real.sq_sqrt hP
  exact ⟨hw_seg, hMax.1 _ hw_seg⟩

/-- Concrete `N = 1` counterexample (`N_{\mathrm{ris}} = 1`, `P = 1`) showing that Section III.C's
monotonicity at step `0 \to 1` and block-coordinate stationarity of limit points fail for `N = 1`:
initializing Algorithm 1 at `(\mathbf{0}, [1])` strictly decreases `f` from `1` to `2/5` at step 1,
and every subsequential limit point `(\mathbf{w}_\ast, \boldsymbol{\theta}_\ast)` fails
`IsBlockCoordinateMaximizer` because `\Vert\mathbf{w}_n\Vert^2 = 1` forces
`\Vert\mathbf{w}_\ast\Vert^2 = 1` and hence `f(\mathbf{w}_\ast, \boldsymbol{\theta}_\ast) = 2/5
< 1 = f(\mathbf{0}, \boldsymbol{\theta}_\ast)`. -/
theorem exists_fin_one_bcam_step_zero_drop_and_not_stationary :
    ∃ (H_ai : Matrix (Fin 1) (Fin 1) ℂ) (h_ib_hat h_ie_hat : Fin 1 → ℂ)
      (h_ab_hat h_ae_hat : Fin 1 → ℂ) (w₀ : EuclideanSpace ℂ (Fin 1)) (θ₀ : Fin 1 → ℂ),
      (w₀, θ₀) ∈ feasibleBeamformers 1 1 ×ˢ feasiblePhaseShifts 1 ∧
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 zero_lt_one w₀ θ₀ 1).1
        (bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 zero_lt_one w₀ θ₀ 1).2 <
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w₀ θ₀ ∧
      ∀ (w_star : EuclideanSpace ℂ (Fin 1)) (θ_star : Fin 1 → ℂ) (φ : ℕ → ℕ),
        StrictMono φ →
        Filter.Tendsto
          (fun j ↦ bcamIterates H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 zero_lt_one w₀ θ₀ (φ j))
          Filter.atTop (nhds (w_star, θ_star)) →
        ¬ IsBlockCoordinateMaximizer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 w_star θ_star := by
  refine ⟨0, 0, 0, ![1], ![2], 0, ![1], ?_, ?_, ?_⟩
  · refine ⟨by rw [mem_feasibleBeamformers_iff]; norm_num, ?_⟩
    rw [mem_feasiblePhaseShifts_iff]
    intro l
    fin_cases l
    simp
  · set p1 := bcamIterates (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ![1] ![2] 1 zero_lt_one 0 ![1] 1
    have hnorm1 : ‖p1.1‖ ^ 2 = 1 :=
      norm_sq_bcamIterates_succ_fst 0 0 0 ![1] ![2] 1 zero_lt_one 0 ![1] 0
    have hw0_sq : ‖p1.1.ofLp 0‖ ^ 2 = 1 := by
      simpa [EuclideanSpace.norm_sq_eq] using hnorm1
    have hval1 : sinrRatio (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ![1] ![2] p1.1 p1.2 = 2 / 5 := by
      rw [sinrRatio_def]
      have hbob : ‖effectiveChannelBob (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ![1] p1.2 ⬝ᵥ
          p1.1.ofLp‖ ^ 2 = 1 := by
        have hdot : effectiveChannelBob (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ![1] p1.2 ⬝ᵥ p1.1.ofLp =
            p1.1.ofLp 0 := by
          simp [effectiveChannelBob_apply, dotProduct]
        rw [hdot, hw0_sq]
      have heve : ‖effectiveChannelEve (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ![2] p1.2 ⬝ᵥ
          p1.1.ofLp‖ ^ 2 = 4 := by
        have hdot : effectiveChannelEve (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ![2] p1.2 ⬝ᵥ p1.1.ofLp =
            2 * p1.1.ofLp 0 := by
          simp [effectiveChannelEve_apply, dotProduct]
        rw [hdot, norm_mul, mul_pow, hw0_sq]
        norm_num
      rw [hbob, heve]
      norm_num
    have hval0 : sinrRatio (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ![1] ![2] 0 ![1] = 1 := by
      rw [sinrRatio_def]
      simp
    rw [hval1, hval0]
    norm_num
  · intro w_star θ_star φ hφ_mono hφ_lim hMax
    have hw_lim : Filter.Tendsto
        (fun j ↦ (bcamIterates (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ![1] ![2]
          1 zero_lt_one 0 ![1] (φ j)).1)
        Filter.atTop (nhds w_star) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hnorm_lim : Filter.Tendsto
        (fun j ↦ ‖(bcamIterates (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ![1] ![2]
          1 zero_lt_one 0 ![1] (φ j)).1‖ ^ 2)
        Filter.atTop (nhds (‖w_star‖ ^ 2)) :=
      ((continuous_norm.pow 2).continuousAt.tendsto).comp hw_lim
    have hnorm_ev : ∀ᶠ j in Filter.atTop,
        ‖(bcamIterates (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ![1] ![2]
          1 zero_lt_one 0 ![1] (φ j)).1‖ ^ 2 = 1 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with j hj
      have hφ_pos : 1 ≤ φ j := hj.trans (hφ_mono.id_le j)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : φ j ≠ 0)
      rw [hm]
      exact norm_sq_bcamIterates_succ_fst 0 0 0 ![1] ![2] 1 zero_lt_one 0 ![1] m
    have hnorm_star : ‖w_star‖ ^ 2 = 1 :=
      tendsto_nhds_unique hnorm_lim (tendsto_const_nhds.congr' (hnorm_ev.mono fun _ h ↦ h.symm))
    have hw0_star : ‖w_star.ofLp 0‖ ^ 2 = 1 := by
      simpa [EuclideanSpace.norm_sq_eq] using hnorm_star
    have hval_star : sinrRatio (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ![1] ![2] w_star θ_star =
        2 / 5 := by
      rw [sinrRatio_def]
      have hbob : ‖effectiveChannelBob (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ![1] θ_star ⬝ᵥ
          w_star.ofLp‖ ^ 2 = 1 := by
        have hdot : effectiveChannelBob (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ![1] θ_star ⬝ᵥ
            w_star.ofLp = w_star.ofLp 0 := by
          simp [effectiveChannelBob_apply, dotProduct]
        rw [hdot, hw0_star]
      have heve : ‖effectiveChannelEve (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ![2] θ_star ⬝ᵥ
          w_star.ofLp‖ ^ 2 = 4 := by
        have hdot : effectiveChannelEve (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ![2] θ_star ⬝ᵥ
            w_star.ofLp = 2 * w_star.ofLp 0 := by
          simp [effectiveChannelEve_apply, dotProduct]
        rw [hdot, norm_mul, mul_pow, hw0_star]
        norm_num
      rw [hbob, heve]
      norm_num
    have hzero_mem : (0 : EuclideanSpace ℂ (Fin 1)) ∈ feasibleBeamformers 1 1 := by
      rw [mem_feasibleBeamformers_iff]; norm_num
    have hle := hMax.1 0 hzero_mem
    have hval_zero : sinrRatio (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ![1] ![2] 0 θ_star = 1 := by
      rw [sinrRatio_def]; simp
    rw [hval_star, hval_zero] at hle
    norm_num at hle

end ConvergenceAnalysis

end Papers.arxiv_2105_14641
