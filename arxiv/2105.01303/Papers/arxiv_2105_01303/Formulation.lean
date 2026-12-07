module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Guo, Felix Dietrich, Tom Bertalan,
   Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, Qianxiao Li, "Personalized
   Algorithm Generation: A Case Study in Learning ODE Integrators", arXiv:2105.01303 (v3),
   https://arxiv.org/abs/2105.01303, DOI: https://doi.org/10.1137/21M1418629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01303.AbstractSolvers

/-!
# Truncation Convergence, ERK Quadrature, and Population Risk (`arXiv:2105.01303v3`, §2)

Formalization under standard Lean axioms of local and global truncation errors, physical-horizon
convergence, explicit Runge–Kutta quadrature derivation, and the population risk minimization
learning problem from Section 2 (*Problem Formulation for Case Study*) of *Personalized Algorithm
Generation: A Case Study in Learning ODE Integrators* by Yue Guo, Felix Dietrich, Tom Bertalan,
Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, and Qianxiao Li
(`formulation.tex`, `arXiv:2105.01303v3`).

## Main declarations

- **Truncation errors and horizon convergence** (`namespace Papers.arxiv_2105_01303`):
  - `localTruncationError`, `IsConsistentIntegrator`,
    `isConsistentIntegrator_iff_localTruncationError`, `IsConsistentIntegrator.isLittleO_nhdsGT`,
    `globalTruncationError`, `maxStepTruncationError`, `IsConvergentOnHorizon`,
    `HasGlobalOrderOnHorizon`, `HasGlobalOrderOnHorizon.isConvergentOnHorizon`,
    `isConvergentOnHorizon_iff_tendsto_maxStepTruncationError`,
    `hasGlobalOrderOnHorizon_iff_isBigO_maxStepTruncationError`.
  - `isConvergentOnHorizon_of_uniform_consistent`, `hasGlobalOrderOnHorizon_of_local_order`,
    `isConvergentOnHorizon_of_local_order`, `flowOfLipschitz_const`,
    `tendsto_maxStepTruncationError_id_const`, `not_isConsistentIntegrator_id_const`,
    `not_isConvergentOnHorizon_id_const`, `exists_fixed_step_tendsto_and_not_horizon_convergent`.
- **Explicit Runge–Kutta derivation and consistency equivalence**:
  - `flowOfLipschitz_add_eq_add_integral`, `flowOfLipschitz_add_eq_add_smul_unit_integral`,
    `erkExactStageQuadrature`, `norm_explicitStep_sub_erkExactStageQuadrature_le`,
    `erk_explicitStages_zero_eq`, `erk_explicitStages_eq_sum_filter_lt`,
    `erk_explicitStep_eq_add_smul`, `erk_explicitRollout_const_eq_iterate`,
    `isConsistentIntegrator_explicitStep`,
    `isOrderOne_iff_forall_isConsistentIntegrator_explicitStep`.
- **Population risk minimization objective for learning integrators**:
  - `IsProperPointwiseLoss`, `isProperPointwiseLoss_norm_sub_pow`,
    `exists_isProperPointwiseLoss_and_not`, `populationIntegratorObjective`, `odeRolloutObjective`,
    `odeRollout_exact_eq_add_integral`, `populationIntegratorObjective_nonneg`,
    `populationIntegratorObjective_eq_zero_iff`, `populationIntegratorObjective_eq_zero_of_exact`,
    `isLeast_populationIntegratorObjective`, `populationIntegratorObjective_eq_iterated_integral`,
    `populationIntegratorObjective_eq_add`, `populationIntegratorObjective_const_reg_eq_add`,
    `populationIntegratorObjective_zero_loss_const_reg`.

## Source correspondence

- `formulation.tex` (Section 2):
  - Section 2.1 (`Ordinary Differential Equations and Integrators`, Eqs. (5)–(7)):
    `localTruncationError`, `IsConsistentIntegrator`, `globalTruncationError`,
    `maxStepTruncationError`, `IsConvergentOnHorizon`, `HasGlobalOrderOnHorizon`,
    `isConvergentOnHorizon_iff_tendsto_maxStepTruncationError`,
    `hasGlobalOrderOnHorizon_iff_isBigO_maxStepTruncationError`,
    `isConvergentOnHorizon_of_uniform_consistent`, `hasGlobalOrderOnHorizon_of_local_order`,
    `exists_fixed_step_tendsto_and_not_horizon_convergent`.
  - Section 2.2 (`Explicit Runge-Kutta Integrators`, Eqs. (10)–(11)):
    `flowOfLipschitz_add_eq_add_smul_unit_integral`, `erkExactStageQuadrature`,
    `norm_explicitStep_sub_erkExactStageQuadrature_le`, `erk_explicitStages_zero_eq`,
    `erk_explicitStages_eq_sum_filter_lt`, `erk_explicitStep_eq_add_smul`,
    `isOrderOne_iff_forall_isConsistentIntegrator_explicitStep`.
  - Section 2.3 (`Learning Integrators`, Eq. (14)): `IsProperPointwiseLoss`,
    `populationIntegratorObjective`, `odeRolloutObjective`, `isLeast_populationIntegratorObjective`,
    `populationIntegratorObjective_eq_iterated_integral`,
    `populationIntegratorObjective_const_reg_eq_add`,
    `populationIntegratorObjective_zero_loss_const_reg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01303

open Filter Set Topology MeasureTheory
open scoped NNReal

/-! ### Section 2.1: Truncation Errors and Physical-Horizon Convergence -/

section TruncationAndConvergence

section NormedGroup
variable {E : Type*} [NormedAddCommGroup E]

/-- One-step local truncation error `E_{h,1}(y₀) = ‖Φ h y₀ - φ h y₀‖` between an integrator `Φ`
and exact flow `φ`. -/
def localTruncationError (Φ φ : ℝ → E → E) (h : ℝ) (y₀ : E) : ℝ :=
  ‖localTruncationDefect Φ φ h y₀‖
/-- Definitional unfolding of `localTruncationError`. -/
lemma localTruncationError_def (Φ φ : ℝ → E → E) :
    localTruncationError Φ φ = fun h y₀ ↦ ‖localTruncationDefect Φ φ h y₀‖ := by rfl
/-- Evaluation formula for `localTruncationError`. -/
@[simp, grind =] lemma localTruncationError_apply (Φ φ : ℝ → E → E) (h : ℝ) (y₀ : E) :
    localTruncationError Φ φ h y₀ = ‖Φ h y₀ - φ h y₀‖ := by
  rw [localTruncationError, localTruncationDefect_apply]
/-- Non-negativity of `localTruncationError`. -/
theorem localTruncationError_nonneg (Φ φ : ℝ → E → E) (h : ℝ) (y₀ : E) :
    0 ≤ localTruncationError Φ φ h y₀ := norm_nonneg _

/-- A one-step integrator `Φ` is consistent with exact flow `φ` if the local truncation defect is
`o(h)` as `h → 0⁺` (`𝓝[>] 0`) for every initial state `y₀ : E`. -/
def IsConsistentIntegrator (Φ φ : ℝ → E → E) : Prop :=
  ∀ y₀ : E, (fun h ↦ localTruncationDefect Φ φ h y₀) =o[𝓝[>] (0 : ℝ)] id
/-- Definitional unfolding of `IsConsistentIntegrator`. -/
lemma isConsistentIntegrator_def (Φ φ : ℝ → E → E) :
    IsConsistentIntegrator Φ φ =
      ∀ y₀ : E, (fun h ↦ localTruncationDefect Φ φ h y₀) =o[𝓝[>] (0 : ℝ)] id := by
  rfl
/-- Characterization of `IsConsistentIntegrator`. -/
@[grind =] lemma isConsistentIntegrator_iff {Φ φ : ℝ → E → E} :
    IsConsistentIntegrator Φ φ ↔
      ∀ y₀ : E, (fun h ↦ localTruncationDefect Φ φ h y₀) =o[𝓝[>] (0 : ℝ)] id := Iff.rfl

/-- Scalar `localTruncationError` characterization of `IsConsistentIntegrator` (`E_{h,1}(y₀) =
o(h)` along `𝓝[>] 0`). -/
theorem isConsistentIntegrator_iff_localTruncationError {Φ φ : ℝ → E → E} :
    IsConsistentIntegrator Φ φ ↔
      ∀ y₀ : E, (fun h ↦ localTruncationError Φ φ h y₀) =o[𝓝[>] (0 : ℝ)] id := by
  simp_rw [isConsistentIntegrator_iff, localTruncationError_def, Asymptotics.isLittleO_norm_left]

/-- Every consistent integrator has positive-step local truncation error `o(h)` along `𝓝[>] 0`. -/
theorem IsConsistentIntegrator.isLittleO_nhdsGT {Φ φ : ℝ → E → E}
    (hΦ : IsConsistentIntegrator Φ φ) (y₀ : E) :
    (fun h ↦ localTruncationError Φ φ h y₀) =o[𝓝[>] 0] id :=
  isConsistentIntegrator_iff_localTruncationError.mp hΦ y₀

/-- Multi-step global truncation error `E_{h,n}(y₀) = ‖(Φ h)^[n] y₀ - y (n * h)‖` after `n` steps
of step size `h`. -/
def globalTruncationError (Φ : ℝ → E → E) (y : ℝ → E) (h : ℝ) (n : ℕ) (y₀ : E) : ℝ :=
  ‖(Φ h)^[n] y₀ - y (n * h)‖
/-- Definitional unfolding of `globalTruncationError`. -/
lemma globalTruncationError_def (Φ : ℝ → E → E) (y : ℝ → E) :
    globalTruncationError Φ y = fun h n y₀ ↦ ‖(Φ h)^[n] y₀ - y (n * h)‖ := by rfl
/-- Evaluation formula for `globalTruncationError`. -/
@[simp, grind =] lemma globalTruncationError_apply (Φ : ℝ → E → E) (y : ℝ → E) (h : ℝ) (n : ℕ)
    (y₀ : E) : globalTruncationError Φ y h n y₀ = ‖(Φ h)^[n] y₀ - y (n * h)‖ := by rfl
/-- At `n = 0` steps, `globalTruncationError Φ y h 0 y₀` equals `‖y₀ - y 0‖`. -/
lemma globalTruncationError_zero (Φ : ℝ → E → E) (y : ℝ → E) (h : ℝ) (y₀ : E) :
    globalTruncationError Φ y h 0 y₀ = ‖y₀ - y 0‖ := by simp [globalTruncationError_apply]

/-- At `n = 1` step along an orbit satisfying `y h = φ h y₀`, `globalTruncationError` coincides
with `localTruncationError`. -/
theorem globalTruncationError_one_eq_localTruncationError (Φ φ : ℝ → E → E) (y : ℝ → E) (h : ℝ)
    (y₀ : E) (hy : y h = φ h y₀) :
    globalTruncationError Φ y h 1 y₀ = localTruncationError Φ φ h y₀ := by
  simp [globalTruncationError_apply, localTruncationError_apply, hy]

/-- Maximum global truncation error `max_{0 ≤ m ≤ n} E_{h,m}(y₀)` up to step `n`. -/
noncomputable def maxStepTruncationError (Φ : ℝ → E → E) (y : ℝ → E) (h : ℝ) (n : ℕ) (y₀ : E) :
    ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun m ↦ globalTruncationError Φ y h m y₀)
/-- Definitional unfolding of `maxStepTruncationError`. -/
lemma maxStepTruncationError_def (Φ : ℝ → E → E) (y : ℝ → E) (h : ℝ) (n : ℕ) (y₀ : E) :
    maxStepTruncationError Φ y h n y₀ =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun m ↦ globalTruncationError Φ y h m y₀) := by rfl

/-- Every intermediate step `m ≤ n` is bounded by `maxStepTruncationError Φ y h n y₀`. -/
theorem le_maxStepTruncationError (Φ : ℝ → E → E) (y : ℝ → E) (h : ℝ) {m n : ℕ} (hmn : m ≤ n)
    (y₀ : E) :
    globalTruncationError Φ y h m y₀ ≤ maxStepTruncationError Φ y h n y₀ :=
  Finset.le_sup' (fun k ↦ globalTruncationError Φ y h k y₀)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))

/-- Upper-bound characterization of `maxStepTruncationError`. -/
@[grind =] lemma maxStepTruncationError_le_iff {Φ : ℝ → E → E} {y : ℝ → E} {h : ℝ} {n : ℕ}
    {y₀ : E} {B : ℝ} :
    maxStepTruncationError Φ y h n y₀ ≤ B ↔
      ∀ m ≤ n, globalTruncationError Φ y h m y₀ ≤ B := by
  rw [maxStepTruncationError_def, Finset.sup'_le_iff]
  simp

/-- Physical-horizon convergence on `[0, T]`: as `h → 0⁺`, `E_{h,m}(y₀)` converges to `0`
uniformly across all step indices `m : ℕ` with `m * h ≤ T`. -/
def IsConvergentOnHorizon (Φ : ℝ → E → E) (y : ℝ → E) (T : ℝ) (y₀ : E) : Prop :=
  ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ m : ℕ, (m : ℝ) * h ≤ T →
    globalTruncationError Φ y h m y₀ < ε
/-- Definitional unfolding of `IsConvergentOnHorizon`. -/
lemma isConvergentOnHorizon_def (Φ : ℝ → E → E) (y : ℝ → E) (T : ℝ) (y₀ : E) :
    IsConvergentOnHorizon Φ y T y₀ =
      (∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ m : ℕ, (m : ℝ) * h ≤ T →
        globalTruncationError Φ y h m y₀ < ε) := by rfl
/-- Characterization of `IsConvergentOnHorizon`. -/
@[grind =] lemma isConvergentOnHorizon_iff {Φ : ℝ → E → E} {y : ℝ → E} {T : ℝ} {y₀ : E} :
    IsConvergentOnHorizon Φ y T y₀ ↔
      ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ m : ℕ, (m : ℝ) * h ≤ T →
        globalTruncationError Φ y h m y₀ < ε := Iff.rfl

/-- Global convergence order `p` on `[0, T]`: there exists `C ≥ 0` such that eventually as
`h → 0⁺`, `E_{h,m}(y₀) ≤ C * h ^ p` for all `m : ℕ` satisfying `m * h ≤ T`. -/
def HasGlobalOrderOnHorizon (Φ : ℝ → E → E) (y : ℝ → E) (T p : ℝ) (y₀ : E) : Prop :=
  ∃ C ≥ 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ m : ℕ, (m : ℝ) * h ≤ T →
    globalTruncationError Φ y h m y₀ ≤ C * h ^ p
/-- Definitional unfolding of `HasGlobalOrderOnHorizon`. -/
lemma hasGlobalOrderOnHorizon_def (Φ : ℝ → E → E) (y : ℝ → E) (T p : ℝ) (y₀ : E) :
    HasGlobalOrderOnHorizon Φ y T p y₀ =
      (∃ C ≥ 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ m : ℕ, (m : ℝ) * h ≤ T →
        globalTruncationError Φ y h m y₀ ≤ C * h ^ p) := by rfl
/-- Characterization of `HasGlobalOrderOnHorizon`. -/
@[grind =] lemma hasGlobalOrderOnHorizon_iff {Φ : ℝ → E → E} {y : ℝ → E} {T p : ℝ}
    {y₀ : E} :
    HasGlobalOrderOnHorizon Φ y T p y₀ ↔
      ∃ C ≥ 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ m : ℕ, (m : ℝ) * h ≤ T →
        globalTruncationError Φ y h m y₀ ≤ C * h ^ p := Iff.rfl

/-- Every integrator of positive global order `p > 0` on `[0, T]` is convergent on `[0, T]`. -/
theorem HasGlobalOrderOnHorizon.isConvergentOnHorizon {Φ : ℝ → E → E} {y : ℝ → E} {T p : ℝ}
    {y₀ : E} (hp : 0 < p) (hord : HasGlobalOrderOnHorizon Φ y T p y₀) :
    IsConvergentOnHorizon Φ y T y₀ := by
  rcases hord with ⟨C, _, hbound⟩
  intro ε hε
  have htend : Tendsto (fun h : ℝ ↦ C * h ^ p) (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun h : ℝ ↦ h ^ p) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp.ne'] using (Real.continuousAt_rpow_const 0 p (.inr hp.le)).tendsto
    simpa using (hrpow.const_mul C).mono_left nhdsWithin_le_nhds
  filter_upwards [hbound, htend.eventually (gt_mem_nhds hε)] with h hh_le hh_lt m hmT
  exact (hh_le m hmT).trans_lt hh_lt

/-- Exact equivalence for `0 ≤ T` between `IsConvergentOnHorizon` and vanishing of the maximum
step truncation error `max_{m ≤ ⌊T / h⌋₊} E_{h,m}(y₀)` as `h → 0⁺`. -/
theorem isConvergentOnHorizon_iff_tendsto_maxStepTruncationError {Φ : ℝ → E → E} {y : ℝ → E}
    {T : ℝ} (hT : 0 ≤ T) {y₀ : E} :
    IsConvergentOnHorizon Φ y T y₀ ↔
      Tendsto (fun h : ℝ ↦ maxStepTruncationError Φ y h ⌊T / h⌋₊ y₀) (𝓝[>] 0) (𝓝 0) := by
  have hmem : ∀ h > (0 : ℝ), ∀ m : ℕ, (m : ℝ) * h ≤ T ↔ m ≤ ⌊T / h⌋₊ := fun h hh m ↦ by
    rw [Nat.le_floor_iff (div_nonneg hT hh.le), le_div_iff₀ hh]
  constructor
  · intro hconv
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hconv ε hε)
    refine ⟨δ, hδ, fun h hh_gt hh_dist ↦ ?_⟩
    have hh_pos : 0 < h := hh_gt
    have hlt := hball ⟨by simpa [Real.dist_eq] using hh_dist, hh_gt⟩
    have hmax_nonneg : 0 ≤ maxStepTruncationError Φ y h ⌊T / h⌋₊ y₀ :=
      (norm_nonneg _).trans (le_maxStepTruncationError Φ y h (Nat.zero_le _) y₀)
    have hmax_lt : maxStepTruncationError Φ y h ⌊T / h⌋₊ y₀ < ε := by
      rw [maxStepTruncationError_def, Finset.sup'_lt_iff]
      intro m hm
      exact hlt m ((hmem h hh_pos m).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hmax_nonneg]
    exact hmax_lt
  · intro htend ε hε
    filter_upwards [self_mem_nhdsWithin, htend.eventually (gt_mem_nhds hε)] with h hh_pos hlt
      m hmT
    exact (le_maxStepTruncationError Φ y h ((hmem h hh_pos m).mp hmT) y₀).trans_lt hlt

/-- Exact equivalence for `0 ≤ T` between `HasGlobalOrderOnHorizon` and `max_{m ≤ ⌊T / h⌋₊}
E_{h,m}(y₀) ≤ C * h ^ p` along `𝓝[>] 0`. -/
theorem hasGlobalOrderOnHorizon_iff_isBigO_maxStepTruncationError {Φ : ℝ → E → E} {y : ℝ → E}
    {T : ℝ} (hT : 0 ≤ T) {p : ℝ} {y₀ : E} :
    HasGlobalOrderOnHorizon Φ y T p y₀ ↔
      ∃ C ≥ 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
        maxStepTruncationError Φ y h ⌊T / h⌋₊ y₀ ≤ C * h ^ p := by
  have hmem : ∀ h > (0 : ℝ), ∀ m : ℕ, (m : ℝ) * h ≤ T ↔ m ≤ ⌊T / h⌋₊ := fun h hh m ↦ by
    rw [Nat.le_floor_iff (div_nonneg hT hh.le), le_div_iff₀ hh]
  constructor
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hbound] with h hh_pos hh_le
    rw [maxStepTruncationError_le_iff]
    intro m hm
    exact hh_le m ((hmem h hh_pos m).mpr hm)
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hbound] with h hh_pos hh_le m hmT
    exact (le_maxStepTruncationError Φ y h ((hmem h hh_pos m).mp hmT) y₀).trans hh_le

end NormedGroup

section HorizonConvergenceBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma gronwallEnvelope_mono_right {Λ t₁ t₂ : ℝ} (hΛ : 0 ≤ Λ) (ht : t₁ ≤ t₂) :
    gronwallEnvelope Λ t₁ ≤ gronwallEnvelope Λ t₂ := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simpa [gronwallEnvelope_zero_left] using ht
  · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hΛ_pos.le)) 1)
      hΛ_pos.le

/-- Uniform local consistency along the exact orbit on `[0, T]` combined with Lipschitz increment
regularity `HasLipschitzIncrement Φ h₀ Λ` (`0 < h₀`, `0 ≤ Λ`) implies physical-horizon convergence
`IsConvergentOnHorizon` along `TauCeti.flowOfLipschitz`. -/
theorem isConvergentOnHorizon_of_uniform_consistent {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) {Φ : ℝ → E → E} {h₀ Λ T : ℝ} (y₀ : E)
    (hh₀ : 0 < h₀) (hΛ : 0 ≤ Λ) (hΦ : HasLipschitzIncrement Φ h₀ Λ)
    (hcons : ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ Set.Icc 0 T,
      ‖localTruncationDefect Φ (TauCeti.flowOfLipschitz v hv) h
        (TauCeti.flowOfLipschitz v hv t y₀)‖ ≤ δ * h) :
    IsConvergentOnHorizon Φ (fun t ↦ TauCeti.flowOfLipschitz v hv t y₀) T y₀ := by
  intro ε hε
  let M : ℝ := gronwallEnvelope Λ (max T 0) + 1
  have hM_pos : 0 < M := by
    have hnn := gronwallEnvelope_nonneg hΛ (le_max_right T 0)
    dsimp only [M]; linarith
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := div_pos hε (mul_pos zero_lt_two hM_pos)
  filter_upwards [Ioc_mem_nhdsGT hh₀, hcons δ hδ_pos] with h hh hloc_h m hmT
  let φ : ℝ → E → E := fun τ z ↦ TauCeti.flowOfLipschitz v hv τ z
  let y : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz v hv t y₀
  have hy0 : y 0 = y₀ := Flow.map_zero_apply (TauCeti.flowOfLipschitz v hv) y₀
  have hgron := norm_iterate_sub_le_gronwallEnvelope (Φ := Φ) (φ := φ) (y := y) (Λ := Λ)
    (C_loc := δ) (p := 0) (n := m) y₀ hh.1.le hΛ hδ_pos.le (hΦ.norm_sub_le hh)
    (fun k _ ↦ by
      dsimp only [y, φ]
      rw [show ((k : ℝ) + 1) * h = h + k * h by ring, Flow.map_add])
    (fun k hk ↦ by
      have hk_le : (k : ℝ) * h ≤ T := by
        have hk_m : (k : ℝ) ≤ m := by exact_mod_cast hk.le
        exact (mul_le_mul_of_nonneg_right hk_m hh.1.le).trans hmT
      rw [pow_one]
      exact hloc_h (k * h) ⟨mul_nonneg (Nat.cast_nonneg k) hh.1.le, hk_le⟩)
  rw [hy0, sub_self, norm_zero, mul_zero, zero_add, pow_zero, mul_one] at hgron
  have henv_le : gronwallEnvelope Λ (m * h) ≤ gronwallEnvelope Λ (max T 0) :=
    gronwallEnvelope_mono_right hΛ (hmT.trans (le_max_left T 0))
  calc
    globalTruncationError Φ y h m y₀ ≤ δ * gronwallEnvelope Λ (m * h) := hgron
    _ ≤ δ * gronwallEnvelope Λ (max T 0) := mul_le_mul_of_nonneg_left henv_le hδ_pos.le
    _ < δ * M := mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) hδ_pos
    _ = ε / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

/-- Uniform local truncation order `p + 1` combined with `HasLipschitzIncrement Φ h₀ Λ`
(`0 < h₀`, `0 ≤ Λ`) implies global convergence order `p` on `[0, T]` along
`TauCeti.flowOfLipschitz`. -/
theorem hasGlobalOrderOnHorizon_of_local_order {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {Φ : ℝ → E → E} {h₀ Λ C_loc T : ℝ} {p : ℕ} (y₀ : E)
    (hh₀ : 0 < h₀) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc) (hΦ : HasLipschitzIncrement Φ h₀ Λ)
    (hloc : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (T - τ),
      ‖localTruncationDefect Φ (TauCeti.flowOfLipschitz v hv) τ
        (TauCeti.flowOfLipschitz v hv t y₀)‖ ≤ C_loc * τ ^ (p + 1)) :
    HasGlobalOrderOnHorizon Φ (fun t ↦ TauCeti.flowOfLipschitz v hv t y₀) T (p : ℝ) y₀ := by
  refine ⟨C_loc * gronwallEnvelope Λ (max T 0),
    mul_nonneg hC (gronwallEnvelope_nonneg hΛ (le_max_right T 0)), ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hh₀] with h hh m hmT
  have hbound := norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope hv y₀ y₀ hΦ hΛ hC hloc hh hmT
  rw [sub_self, norm_zero, mul_zero, zero_add] at hbound
  have henv_le : gronwallEnvelope Λ (m * h) ≤ gronwallEnvelope Λ (max T 0) :=
    gronwallEnvelope_mono_right hΛ (hmT.trans (le_max_left T 0))
  calc
    globalTruncationError Φ (fun t ↦ TauCeti.flowOfLipschitz v hv t y₀) h m y₀
        ≤ C_loc * h ^ p * gronwallEnvelope Λ (m * h) := hbound
    _ ≤ C_loc * h ^ p * gronwallEnvelope Λ (max T 0) :=
      mul_le_mul_of_nonneg_left henv_le (mul_nonneg hC (pow_nonneg hh.1.le p))
    _ = C_loc * gronwallEnvelope Λ (max T 0) * h ^ (p : ℝ) := by
      rw [Real.rpow_natCast]; ring

/-- Any one-step integrator with Lipschitz increment and local truncation order `p + 1` (`1 ≤ p`)
is convergent on `[0, T]` along `TauCeti.flowOfLipschitz`. -/
theorem isConvergentOnHorizon_of_local_order {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {Φ : ℝ → E → E} {h₀ Λ C_loc T : ℝ} {p : ℕ} (hp : 1 ≤ p) (y₀ : E)
    (hh₀ : 0 < h₀) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc) (hΦ : HasLipschitzIncrement Φ h₀ Λ)
    (hloc : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (T - τ),
      ‖localTruncationDefect Φ (TauCeti.flowOfLipschitz v hv) τ
        (TauCeti.flowOfLipschitz v hv t y₀)‖ ≤ C_loc * τ ^ (p + 1)) :
    IsConvergentOnHorizon Φ (fun t ↦ TauCeti.flowOfLipschitz v hv t y₀) T y₀ :=
  (hasGlobalOrderOnHorizon_of_local_order hv y₀ hh₀ hΛ hC hΦ hloc).isConvergentOnHorizon
    (by exact_mod_cast Nat.pos_of_ne_zero (by omega))

/-- Closed-form orbit `y₀ + t • v₀` of `TauCeti.flowOfLipschitz` for a constant vector field
`fun _ ↦ v₀`. -/
theorem flowOfLipschitz_const (v₀ : E) (t : ℝ) (y₀ : E) :
    TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀) t y₀ = y₀ + t • v₀ := by
  have hγ : ∀ s : ℝ, HasDerivAt (fun u ↦ y₀ + u • v₀) v₀ s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const v₀).const_add y₀
  simpa using (TauCeti.eq_flowOfLipschitz (LipschitzWith.const v₀) hγ t).symm

/-- For any fixed integer step count `n : ℕ`, the trivial identity map `Φ h y = y` still satisfies
`maxStepTruncationError Φ y h n y₀ → 0` as `h → 0` along a constant vector field. -/
theorem tendsto_maxStepTruncationError_id_const (v₀ y₀ : E) (n : ℕ) :
    Tendsto (fun h ↦ maxStepTruncationError (fun _ y ↦ y)
      (fun t ↦ TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀) t y₀) h n y₀)
      (𝓝 0) (𝓝 0) := by
  have hupper : Tendsto (fun h : ℝ ↦ (n : ℝ) * |h| * ‖v₀‖) (𝓝 0) (𝓝 0) := by
    have habs : Tendsto (fun h : ℝ ↦ |h|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
    simpa using (habs.const_mul (n : ℝ)).mul_const ‖v₀‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun h ↦ ?_)
    (fun h ↦ ?_)
  · exact (norm_nonneg _).trans
      (le_maxStepTruncationError (fun _ y ↦ y) _ h (Nat.zero_le n) y₀)
  · rw [maxStepTruncationError_le_iff]
    intro m hmn
    have hm_le : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hid_m : ((fun y : E ↦ y)^[m] y₀) = y₀ := Function.iterate_id m ▸ rfl
    rw [globalTruncationError_apply, hid_m, flowOfLipschitz_const, sub_add_cancel_left,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le (abs_nonneg h))
      (norm_nonneg v₀)

/-- For a nonzero constant vector field `v₀ ≠ 0`, the trivial identity step `Φ h y = y` is NOT
consistent (`localTruncationError = |h| ‖v₀‖` is not `o(h)`). -/
theorem not_isConsistentIntegrator_id_const {v₀ : E} (hv₀ : v₀ ≠ 0) :
    ¬ IsConsistentIntegrator (fun _ y ↦ y)
      (TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀)) := by
  intro hcons
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have ho := (hcons.isLittleO_nhdsGT 0).def (half_pos hv_pos)
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ‖localTruncationError (fun _ y ↦ y)
        (TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀)) h 0‖ ≤
        ‖v₀‖ / 2 * ‖(id h : ℝ)‖ ∧ h ∈ Set.Ioo 0 1 := by
    filter_upwards [ho, Ioo_mem_nhdsGT zero_lt_one] with h h1 h2 using ⟨h1, h2⟩
  rcases hev.exists with ⟨h, hh_le, hh_pos, _⟩
  rw [localTruncationError_apply, flowOfLipschitz_const, zero_add, zero_sub, norm_neg, norm_smul,
    id_eq] at hh_le
  simp only [Real.norm_eq_abs, abs_of_pos hh_pos,
    abs_of_nonneg (mul_nonneg hh_pos.le (norm_nonneg v₀))] at hh_le
  nlinarith

/-- For a nonzero constant vector field `v₀ ≠ 0`, the trivial identity step `Φ h y = y` fails
physical-horizon convergence `IsConvergentOnHorizon` on `[0, 1]`. -/
theorem not_isConvergentOnHorizon_id_const {v₀ : E} (hv₀ : v₀ ≠ 0) (y₀ : E) :
    ¬ IsConvergentOnHorizon (fun _ y ↦ y)
      (fun t ↦ TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀) t y₀) 1 y₀ := by
  intro hconv
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ m : ℕ, (m : ℝ) * h ≤ 1 →
        globalTruncationError (fun _ y ↦ y)
          (fun t ↦ TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀) t y₀) h m y₀ <
          ‖v₀‖ / 2) ∧ h ∈ Set.Ioo 0 (1 / 2) := by
    filter_upwards [hconv (‖v₀‖ / 2) (half_pos hv_pos),
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with h h1 h2 using ⟨h1, h2⟩
  rcases hev.exists with ⟨h, hh_err, hh_pos, hh_lt⟩
  let m : ℕ := ⌊1 / h⌋₊
  have hm_le : (m : ℝ) * h ≤ 1 := by
    have hfl : (m : ℝ) ≤ 1 / h := Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_right hfl hh_pos.le).trans_eq (div_mul_cancel₀ 1 hh_pos.ne')
  have hm_gt : 1 / 2 < (m : ℝ) * h := by
    have hfl : 1 / h - 1 < (m : ℝ) := Nat.sub_one_lt_floor (1 / h)
    have hmul : (1 / h - 1) * h < (m : ℝ) * h := mul_lt_mul_of_pos_right hfl hh_pos
    have hident : (1 / h - 1) * h = 1 - h := by field_simp [hh_pos.ne']
    linarith
  have herr := hh_err m hm_le
  have hid_m : ((fun y : E ↦ y)^[m] y₀) = y₀ := Function.iterate_id m ▸ rfl
  rw [globalTruncationError_apply, hid_m, flowOfLipschitz_const, sub_add_cancel_left, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hh_pos.le)] at herr
  have hlower : ‖v₀‖ / 2 < (m : ℝ) * h * ‖v₀‖ := by
    calc
      ‖v₀‖ / 2 = 1 / 2 * ‖v₀‖ := by ring
      _ < (m : ℝ) * h * ‖v₀‖ := mul_lt_mul_of_pos_right hm_gt hv_pos
  linarith

/-- Sharpness witness on any nontrivial Banach space `E`: there exist a globally Lipschitz vector
field and a one-step map whose fixed-step-count maximum error `max_{m ≤ n} E_{h,m}(y₀)` vanishes
as `h → 0` for every fixed `n : ℕ`, yet which is neither consistent nor horizon-convergent on
`[0, 1]`. -/
theorem exists_fixed_step_tendsto_and_not_horizon_convergent [Nontrivial E] (y₀ : E) :
    ∃ (v : E → E) (hv : LipschitzWith 0 v) (Φ : ℝ → E → E),
      (∀ n : ℕ, Tendsto (fun h ↦ maxStepTruncationError Φ
        (fun t ↦ TauCeti.flowOfLipschitz v hv t y₀) h n y₀) (𝓝 0) (𝓝 0)) ∧
      ¬ IsConsistentIntegrator Φ (TauCeti.flowOfLipschitz v hv) ∧
      ¬ IsConvergentOnHorizon Φ (fun t ↦ TauCeti.flowOfLipschitz v hv t y₀) 1 y₀ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ v₀, LipschitzWith.const v₀, fun _ y ↦ y,
    tendsto_maxStepTruncationError_id_const v₀ y₀,
    not_isConsistentIntegrator_id_const hv₀,
    not_isConvergentOnHorizon_id_const hv₀ y₀⟩

end HorizonConvergenceBanach
end TruncationAndConvergence

/-! ### Section 2.2: Explicit Runge–Kutta Integral Derivation and Consistency -/

section ExplicitRungeKuttaDerivation

section RescaledIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Step-interval integral equation for `TauCeti.flowOfLipschitz`:
`φ_{t + h}(y₀) = φ_t(y₀) + ∫ τ in t..(t + h), v(φ_τ(y₀))`. -/
theorem flowOfLipschitz_add_eq_add_integral {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (t h : ℝ) (y₀ : E) :
    TauCeti.flowOfLipschitz v hv (t + h) y₀ =
      TauCeti.flowOfLipschitz v hv t y₀ +
        ∫ τ in t..(t + h), v (TauCeti.flowOfLipschitz v hv τ y₀) := by
  have hshift : TauCeti.flowOfLipschitz v hv (t + h) y₀ =
      TauCeti.flowOfLipschitz v hv h (TauCeti.flowOfLipschitz v hv t y₀) := by
    rw [add_comm t h, Flow.map_add]
  rw [hshift, TauCeti.flowOfLipschitz_eq_add_integral hv _ h]
  congr 1
  have hcomp : (fun τ ↦ v (TauCeti.flowOfLipschitz v hv τ (TauCeti.flowOfLipschitz v hv t y₀))) =
      fun τ ↦ v (TauCeti.flowOfLipschitz v hv (t + τ) y₀) := by
    ext τ
    rw [add_comm t τ, Flow.map_add]
  rw [hcomp]
  have hint := intervalIntegral.integral_comp_add_left
    (fun τ ↦ v (TauCeti.flowOfLipschitz v hv τ y₀)) t (a := 0) (b := h)
  rw [add_zero] at hint
  exact hint

/-- Unit-interval rescaled integral equation for `TauCeti.flowOfLipschitz`:
`φ_{t + h}(y₀) = φ_t(y₀) + h • ∫ τ in 0..1, v(φ_{t + h * τ}(y₀))`. -/
theorem flowOfLipschitz_add_eq_add_smul_unit_integral {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (t h : ℝ) (y₀ : E) :
    TauCeti.flowOfLipschitz v hv (t + h) y₀ =
      TauCeti.flowOfLipschitz v hv t y₀ +
        h • ∫ τ in (0 : ℝ)..1, v (TauCeti.flowOfLipschitz v hv (t + h * τ) y₀) := by
  rw [flowOfLipschitz_add_eq_add_integral hv t h y₀]
  congr 1
  have hmul := intervalIntegral.smul_integral_comp_add_mul
    (fun s ↦ v (TauCeti.flowOfLipschitz v hv s y₀)) h t (a := 0) (b := 1)
  rw [mul_zero, add_zero, mul_one] at hmul
  exact hmul.symm

end RescaledIntegral

section QuadratureBridge
variable {s : ℕ} {E : Type*}

section Module
variable [AddCommMonoid E] [Module ℝ E]

/-- Ideal quadrature update `y t + h • ∑ i, b_i • f (y (t + c_i * h))` evaluating `f` along an
exact trajectory `y` at intermediate abscissae `t + c_i * h`. -/
def erkExactStageQuadrature (b c : Fin s → ℝ) (f : E → E) (y : ℝ → E) (t h : ℝ) : E :=
  y t + h • ∑ i : Fin s, b i • f (y (t + c i * h))
/-- Definitional unfolding of `erkExactStageQuadrature`. -/
lemma erkExactStageQuadrature_def (b c : Fin s → ℝ) (f : E → E) (y : ℝ → E) :
    erkExactStageQuadrature b c f y =
      fun t h ↦ y t + h • ∑ i : Fin s, b i • f (y (t + c i * h)) := by rfl
/-- Evaluation formula for `erkExactStageQuadrature`. -/
@[simp, grind =] lemma erkExactStageQuadrature_apply (b c : Fin s → ℝ) (f : E → E) (y : ℝ → E)
    (t h : ℝ) :
    erkExactStageQuadrature b c f y t h = y t + h • ∑ i : Fin s, b i • f (y (t + c i * h)) := by rfl

/-- First stage identity `ξ₀ = y_n` of an explicit Runge–Kutta tableau `T`. -/
theorem erk_explicitStages_zero_eq [NeZero s] (T : ButcherTableau s) (f : E → E) (h : ℝ)
    (y_n : E) : T.explicitStages f h y_n 0 = y_n :=
  T.explicitStages_zero f h y_n

/-- Strict lower-triangular stage recursion `ξ_i = y_n + h • ∑_{j < i} a_{i,j} • f(ξ_j)` over
`Finset.univ.filter (· < i)` for `ButcherTableau.explicitStages`. -/
theorem erk_explicitStages_eq_sum_filter_lt (T : ButcherTableau s) (f : E → E) (h : ℝ) (y_n : E)
    (i : Fin s) :
    T.explicitStages f h y_n i =
      y_n + h • ∑ j ∈ Finset.univ.filter (· < i),
        T.matrix i j • f (T.explicitStages f h y_n j) := by
  rw [T.explicitStages_apply, Finset.sum_filter]
  rfl

/-- Explicit Runge–Kutta readout formula `ŷ_{n+1} = y_n + h • ∑_i b_i • f(ξ_i)`. -/
theorem erk_explicitStep_eq_add_smul (T : ButcherTableau s) (f : E → E) (h : ℝ) (y_n : E) :
    T.explicitStep f h y_n = y_n + h • ∑ i : Fin s, T.weights i • f (T.explicitStages f h y_n i) :=
  T.explicitStep_eq_add_smul f h y_n

/-- Constant-step explicit Runge–Kutta rollout coincides with `n`-fold iteration of
`T.explicitStep f h`. -/
theorem erk_explicitRollout_const_eq_iterate (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E)
    (n : ℕ) : T.explicitRollout f (fun _ ↦ h) y₀ n = (T.explicitStep f h)^[n] y₀ :=
  T.explicitRollout_const_step f h y₀ n

end Module

section Normed
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Deviation bound between `T.explicitStep` and the exact-abscissa quadrature
`erkExactStageQuadrature` in terms of the stage approximation errors `‖ξ_i - y(t + c_i h)‖`. -/
theorem norm_explicitStep_sub_erkExactStageQuadrature_le (T : ButcherTableau s) {f : E → E}
    {L : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (y : ℝ → E) (t h : ℝ) :
    ‖T.explicitStep f h (y t) - erkExactStageQuadrature T.weights T.nodes f y t h‖ ≤
      |h| * ∑ i : Fin s, |T.weights i| *
        (L * ‖T.explicitStages f h (y t) i - y (t + T.nodes i * h)‖) := by
  rw [T.explicitStep_eq_add_smul, erkExactStageQuadrature_apply, add_sub_add_left_eq_sub,
    ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg h)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf _ _) (abs_nonneg (T.weights i))

section Complete
variable [CompleteSpace E]

/-- Every Butcher tableau `T` satisfying the order-1 weight condition `∑_i b_i = 1` generates a
consistent explicit Runge–Kutta integrator `T.explicitStep v` for every globally Lipschitz vector
field `v`. -/
theorem isConsistentIntegrator_explicitStep {T : ButcherTableau s} (hT : T.IsOrderOne)
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) :
    IsConsistentIntegrator (T.explicitStep v) (TauCeti.flowOfLipschitz v hv) := fun y₀ ↦
  (T.isLittleO_localTruncationDefect_flowOfLipschitz_of_isOrderOne hT hv y₀).mono
    nhdsWithin_le_nhds

/-- On any nontrivial Banach space `E`, `T.IsOrderOne` (`∑_i b_i = 1`) holds if and only if
`T.explicitStep v` is consistent for every globally Lipschitz vector field `v` on `E`. -/
theorem isOrderOne_iff_forall_isConsistentIntegrator_explicitStep [Nontrivial E]
    (T : ButcherTableau s) :
    T.IsOrderOne ↔ ∀ (v : E → E) (K : ℝ≥0) (hv : LipschitzWith K v),
      IsConsistentIntegrator (T.explicitStep v) (TauCeti.flowOfLipschitz v hv) := by
  refine ⟨fun hT v _ hv ↦ isConsistentIntegrator_explicitStep hT hv, fun hcons ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hconst := hcons (fun _ ↦ v₀) 0 (LipschitzWith.const v₀) 0
  rw [ButcherTableau.isOrderOne_iff]
  by_contra hne
  let c : ℝ := |∑ i : Fin s, T.weights i - 1| * ‖v₀‖ / 2
  have hc_pos : 0 < c := by
    have h1 : |∑ i : Fin s, T.weights i - 1| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    have h2 : 0 < |∑ i : Fin s, T.weights i - 1| := lt_of_le_of_ne (abs_nonneg _) h1.symm
    have h3 : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    positivity
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ‖localTruncationDefect (T.explicitStep (fun _ ↦ v₀))
        (TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀)) h 0‖ ≤
        c * ‖(id h : ℝ)‖ ∧ h ∈ Set.Ioo 0 1 := by
    filter_upwards [hconst.bound hc_pos, Ioo_mem_nhdsGT zero_lt_one] with h h1 h2 using ⟨h1, h2⟩
  rcases hev.exists with ⟨h, hle, hh_pos, _⟩
  have hdef : localTruncationDefect (T.explicitStep (fun _ ↦ v₀))
      (TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀)) h 0 =
      ((∑ i : Fin s, T.weights i - 1) * h) • v₀ := by
    rw [localTruncationDefect_apply, T.explicitStep_eq_add_smul, flowOfLipschitz_const, zero_add,
      zero_add, ← Finset.sum_smul, smul_smul, ← sub_smul]
    congr 1; ring
  rw [hdef, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh_pos, id_eq, Real.norm_eq_abs,
    abs_of_pos hh_pos] at hle
  have hprod : |∑ i : Fin s, T.weights i - 1| * h * ‖v₀‖ = (2 * c) * h := by
    dsimp only [c]; ring
  rw [hprod] at hle
  nlinarith

end Complete
end Normed
end QuadratureBridge
end ExplicitRungeKuttaDerivation

/-! ### Section 2.3: Population Risk Minimization Objective for Learning Integrators -/

section LearningFormulation

section PointwiseLoss
variable {E : Type*}

/-- A pointwise state loss `loss : E → E → ℝ` is proper if it is non-negative everywhere and
vanishes on the diagonal `loss y y = 0` (hence is globally minimized when its two arguments
coincide). -/
def IsProperPointwiseLoss (loss : E → E → ℝ) : Prop :=
  (∀ y yHat : E, 0 ≤ loss y yHat) ∧ ∀ y : E, loss y y = 0
/-- Definitional unfolding of `IsProperPointwiseLoss`. -/
lemma isProperPointwiseLoss_def (loss : E → E → ℝ) :
    IsProperPointwiseLoss loss = ((∀ y yHat : E, 0 ≤ loss y yHat) ∧ ∀ y : E, loss y y = 0) := by rfl
/-- Characterization of `IsProperPointwiseLoss`. -/
@[grind =] lemma isProperPointwiseLoss_iff {loss : E → E → ℝ} :
    IsProperPointwiseLoss loss ↔ (∀ y yHat : E, 0 ≤ loss y yHat) ∧ ∀ y : E, loss y y = 0 :=
  Iff.rfl
/-- Non-negativity projection of `IsProperPointwiseLoss`. -/
theorem IsProperPointwiseLoss.nonneg {loss : E → E → ℝ} (h : IsProperPointwiseLoss loss)
    (y yHat : E) : 0 ≤ loss y yHat := h.1 y yHat
/-- Diagonal vanishing projection of `IsProperPointwiseLoss`. -/
theorem IsProperPointwiseLoss.diag_eq_zero {loss : E → E → ℝ} (h : IsProperPointwiseLoss loss)
    (y : E) : loss y y = 0 := h.2 y

/-- If `IsProperPointwiseLoss loss` holds, then `loss y` attains its global minimum over `E` when
its second argument equals `y`. -/
theorem IsProperPointwiseLoss.isLeast_diag {loss : E → E → ℝ} (h : IsProperPointwiseLoss loss)
    (y : E) : IsLeast (Set.range (loss y)) (loss y y) := by
  refine ⟨Set.mem_range_self y, ?_⟩
  rintro _ ⟨yHat, rfl⟩
  rw [h.diag_eq_zero y]
  exact h.nonneg y yHat

/-- Every positive integer power `‖y - yHat‖ ^ p` (`p ≠ 0`) of the norm distance on a normed
group is a proper pointwise loss. -/
theorem isProperPointwiseLoss_norm_sub_pow [NormedAddCommGroup E] {p : ℕ} (hp : p ≠ 0) :
    IsProperPointwiseLoss (fun y yHat : E ↦ ‖y - yHat‖ ^ p) :=
  ⟨fun y yHat ↦ pow_nonneg (norm_nonneg (y - yHat)) p,
    fun y ↦ by dsimp only; rw [sub_self, norm_zero, zero_pow hp]⟩

/-- Separation witness for `IsProperPointwiseLoss` on any nontrivial normed group `E`: squared
norm distance is proper, whereas the non-negative functional `fun y _ ↦ ‖y‖` is not. -/
theorem exists_isProperPointwiseLoss_and_not [NormedAddCommGroup E] [Nontrivial E] :
    (∃ loss : E → E → ℝ, IsProperPointwiseLoss loss) ∧
      (∃ loss : E → E → ℝ, (∀ y yHat : E, 0 ≤ loss y yHat) ∧ ¬ IsProperPointwiseLoss loss) := by
  refine ⟨⟨fun y yHat ↦ ‖y - yHat‖ ^ 2, isProperPointwiseLoss_norm_sub_pow (by norm_num)⟩,
    ⟨fun y _ ↦ ‖y‖, fun y _ ↦ norm_nonneg y, fun h ↦ ?_⟩⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  exact hy (norm_eq_zero.mp (h.2 y))

end PointwiseLoss

section RolloutExactIntegral
variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integral representation `y_n = y_0 + ∫_0^{nh} f(y(s)) ds` of the exact `n`-step target inside
`odeRolloutObjective`. -/
theorem odeRollout_exact_eq_add_integral (field : P → E → E) {K : P → ℝ≥0}
    (hf : ∀ p : P, LipschitzWith (K p) (field p)) (init : P → E) (p : P) (n : ℕ) (h : ℝ) :
    TauCeti.flowOfLipschitz (field p) (hf p) ((n : ℝ) * h) (init p) =
      init p + ∫ s in (0 : ℝ)..((n : ℝ) * h),
        field p (TauCeti.flowOfLipschitz (field p) (hf p) s (init p)) :=
  TauCeti.flowOfLipschitz_eq_add_integral (hf p) (init p) ((n : ℝ) * h)

end RolloutExactIntegral

section PopulationObjective
variable {P Θ E : Type*} [MeasurableSpace P]

/-- Population risk objective `𝔼_{(p, h) ∼ μ ⊗ ν}[loss(y_p(h), ŷ_{θ,p}(h)) + reg(θ, p, h)]` for
learning a parameterized solver over task distribution `μ` and step-size distribution `ν`. -/
noncomputable def populationIntegratorObjective (μ : Measure P) (ν : Measure ℝ)
    (loss : E → E → ℝ) (exactSol : P → ℝ → E) (approxSol : Θ → P → ℝ → E)
    (reg : Θ → P → ℝ → ℝ) (θ : Θ) : ℝ :=
  ∫ q : P × ℝ, (loss (exactSol q.1 q.2) (approxSol θ q.1 q.2) + reg θ q.1 q.2) ∂(μ.prod ν)
/-- Definitional unfolding of `populationIntegratorObjective`. -/
lemma populationIntegratorObjective_def (μ : Measure P) (ν : Measure ℝ) (loss : E → E → ℝ)
    (exactSol : P → ℝ → E) (approxSol : Θ → P → ℝ → E) (reg : Θ → P → ℝ → ℝ) :
    populationIntegratorObjective μ ν loss exactSol approxSol reg = fun θ ↦
      ∫ q : P × ℝ, (loss (exactSol q.1 q.2) (approxSol θ q.1 q.2) + reg θ q.1 q.2)
        ∂(μ.prod ν) := by rfl
/-- Evaluation formula for `populationIntegratorObjective`. -/
@[simp, grind =] lemma populationIntegratorObjective_apply (μ : Measure P) (ν : Measure ℝ)
    (loss : E → E → ℝ) (exactSol : P → ℝ → E) (approxSol : Θ → P → ℝ → E)
    (reg : Θ → P → ℝ → ℝ) (θ : Θ) :
    populationIntegratorObjective μ ν loss exactSol approxSol reg θ =
      ∫ q : P × ℝ, (loss (exactSol q.1 q.2) (approxSol θ q.1 q.2) + reg θ q.1 q.2)
        ∂(μ.prod ν) := by rfl

/-- Concrete `n`-step ODE rollout population risk objective comparing `TauCeti.flowOfLipschitz` at
horizon `n * h` against the `n`-step iterator `(step θ (field p) h)^[n] (init p)`. -/
noncomputable def odeRolloutObjective [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure P) (ν : Measure ℝ) (loss : E → E → ℝ) (field : P → E → E) {K : P → ℝ≥0}
    (hf : ∀ p : P, LipschitzWith (K p) (field p)) (init : P → E)
    (step : Θ → (E → E) → ℝ → E → E) (reg : Θ → P → ℝ → ℝ) (n : ℕ) (θ : Θ) : ℝ :=
  populationIntegratorObjective μ ν loss
    (fun p h ↦ TauCeti.flowOfLipschitz (field p) (hf p) ((n : ℝ) * h) (init p))
    (fun θ p h ↦ (step θ (field p) h)^[n] (init p)) reg θ
/-- Definitional unfolding of `odeRolloutObjective`. -/
lemma odeRolloutObjective_def [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure P) (ν : Measure ℝ) (loss : E → E → ℝ) (field : P → E → E) {K : P → ℝ≥0}
    (hf : ∀ p : P, LipschitzWith (K p) (field p)) (init : P → E)
    (step : Θ → (E → E) → ℝ → E → E) (reg : Θ → P → ℝ → ℝ) (n : ℕ) :
    odeRolloutObjective μ ν loss field hf init step reg n = fun θ ↦
      populationIntegratorObjective μ ν loss
        (fun p h ↦ TauCeti.flowOfLipschitz (field p) (hf p) ((n : ℝ) * h) (init p))
        (fun θ p h ↦ (step θ (field p) h)^[n] (init p)) reg θ := by rfl
/-- Evaluation formula for `odeRolloutObjective`. -/
@[simp, grind =] lemma odeRolloutObjective_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure P) (ν : Measure ℝ) (loss : E → E → ℝ) (field : P → E → E)
    {K : P → ℝ≥0} (hf : ∀ p : P, LipschitzWith (K p) (field p)) (init : P → E)
    (step : Θ → (E → E) → ℝ → E → E) (reg : Θ → P → ℝ → ℝ) (n : ℕ) (θ : Θ) :
    odeRolloutObjective μ ν loss field hf init step reg n θ =
      ∫ q : P × ℝ,
        (loss (TauCeti.flowOfLipschitz (field q.1) (hf q.1) ((n : ℝ) * q.2) (init q.1))
            ((step θ (field q.1) q.2)^[n] (init q.1)) + reg θ q.1 q.2) ∂(μ.prod ν) := by rfl

/-- When `loss` and `reg θ` are pointwise non-negative, `populationIntegratorObjective` is
non-negative. -/
theorem populationIntegratorObjective_nonneg (μ : Measure P) (ν : Measure ℝ)
    {loss : E → E → ℝ} {exactSol : P → ℝ → E} {approxSol : Θ → P → ℝ → E}
    {reg : Θ → P → ℝ → ℝ} {θ : Θ} (hloss : ∀ y yHat : E, 0 ≤ loss y yHat)
    (hreg : ∀ p h, 0 ≤ reg θ p h) :
    0 ≤ populationIntegratorObjective μ ν loss exactSol approxSol reg θ :=
  integral_nonneg fun q ↦ add_nonneg (hloss _ _) (hreg q.1 q.2)

/-- Under `μ.prod ν`-integrability and pointwise non-negativity of `loss` and `reg θ`,
`populationIntegratorObjective` vanishes if and only if both `loss` and `reg θ` vanish
`μ.prod ν`-almost everywhere. -/
theorem populationIntegratorObjective_eq_zero_iff (μ : Measure P) (ν : Measure ℝ)
    {loss : E → E → ℝ} {exactSol : P → ℝ → E} {approxSol : Θ → P → ℝ → E}
    {reg : Θ → P → ℝ → ℝ} {θ : Θ}
    (hint : Integrable (fun q : P × ℝ ↦
      loss (exactSol q.1 q.2) (approxSol θ q.1 q.2) + reg θ q.1 q.2) (μ.prod ν))
    (hloss : ∀ y yHat : E, 0 ≤ loss y yHat) (hreg : ∀ p h, 0 ≤ reg θ p h) :
    populationIntegratorObjective μ ν loss exactSol approxSol reg θ = 0 ↔
      ∀ᵐ q ∂(μ.prod ν),
        loss (exactSol q.1 q.2) (approxSol θ q.1 q.2) = 0 ∧ reg θ q.1 q.2 = 0 := by
  let g : P × ℝ → ℝ := fun q ↦ loss (exactSol q.1 q.2) (approxSol θ q.1 q.2) + reg θ q.1 q.2
  refine (integral_eq_zero_iff_of_nonneg_ae (f := g)
    (ae_of_all _ fun q ↦ add_nonneg (hloss _ _) (hreg q.1 q.2)) hint).trans ?_
  refine eventually_congr (ae_of_all _ fun q ↦ ?_)
  change g q = 0 ↔ _
  dsimp only [g]
  have hl := hloss (exactSol q.1 q.2) (approxSol θ q.1 q.2)
  have hr := hreg q.1 q.2
  exact ⟨fun hsum ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩

/-- If `loss` is a proper pointwise loss and parameter `θStar` reproduces `exactSol` with zero
regularization, then `populationIntegratorObjective` vanishes at `θStar`. -/
theorem populationIntegratorObjective_eq_zero_of_exact (μ : Measure P) (ν : Measure ℝ)
    {loss : E → E → ℝ} {exactSol : P → ℝ → E} {approxSol : Θ → P → ℝ → E}
    {reg : Θ → P → ℝ → ℝ} {θStar : Θ} (hloss : IsProperPointwiseLoss loss)
    (hexact : ∀ p h, approxSol θStar p h = exactSol p h)
    (hregStar : ∀ p h, reg θStar p h = 0) :
    populationIntegratorObjective μ ν loss exactSol approxSol reg θStar = 0 := by
  simp [populationIntegratorObjective_apply, hexact, hloss.diag_eq_zero, hregStar]

/-- Zero-objective global optimality on `S : Set Θ`: if `loss` is proper, `reg θ` is non-negative
for all `θ ∈ S`, and `θStar ∈ S` achieves exact trajectories with zero regularization, then
`θStar` attains the global minimum `0` of `populationIntegratorObjective` over `S`. -/
theorem isLeast_populationIntegratorObjective (μ : Measure P) (ν : Measure ℝ)
    {loss : E → E → ℝ} {exactSol : P → ℝ → E} {approxSol : Θ → P → ℝ → E}
    {reg : Θ → P → ℝ → ℝ} {S : Set Θ} {θStar : Θ} (hloss : IsProperPointwiseLoss loss)
    (hθStar : θStar ∈ S) (hreg_nn : ∀ θ ∈ S, ∀ p h, 0 ≤ reg θ p h)
    (hexact : ∀ p h, approxSol θStar p h = exactSol p h)
    (hregStar : ∀ p h, reg θStar p h = 0) :
    IsLeast (populationIntegratorObjective μ ν loss exactSol approxSol reg '' S)
      (populationIntegratorObjective μ ν loss exactSol approxSol reg θStar) := by
  refine ⟨⟨θStar, hθStar, rfl⟩, ?_⟩
  rintro _ ⟨θ, hθS, rfl⟩
  rw [populationIntegratorObjective_eq_zero_of_exact μ ν hloss hexact hregStar]
  exact populationIntegratorObjective_nonneg μ ν hloss.nonneg (hreg_nn θ hθS)

/-- Fubini iterated-expectation representation of `populationIntegratorObjective` over task
measure `μ` and `SFinite` step-size measure `ν`. -/
theorem populationIntegratorObjective_eq_iterated_integral (μ : Measure P) (ν : Measure ℝ)
    [SFinite μ] [SFinite ν] {loss : E → E → ℝ} {exactSol : P → ℝ → E}
    {approxSol : Θ → P → ℝ → E} {reg : Θ → P → ℝ → ℝ} {θ : Θ}
    (hint : Integrable (fun q : P × ℝ ↦
      loss (exactSol q.1 q.2) (approxSol θ q.1 q.2) + reg θ q.1 q.2) (μ.prod ν)) :
    populationIntegratorObjective μ ν loss exactSol approxSol reg θ =
      ∫ p : P, (∫ h : ℝ, (loss (exactSol p h) (approxSol θ p h) + reg θ p h) ∂ν) ∂μ :=
  integral_prod _ hint

/-- Additive splitting of `populationIntegratorObjective` into expected trajectory loss plus
expected regularization under `μ.prod ν`-integrability of each term. -/
theorem populationIntegratorObjective_eq_add (μ : Measure P) (ν : Measure ℝ)
    {loss : E → E → ℝ} {exactSol : P → ℝ → E} {approxSol : Θ → P → ℝ → E}
    {reg : Θ → P → ℝ → ℝ} {θ : Θ}
    (hIntLoss : Integrable (fun q : P × ℝ ↦ loss (exactSol q.1 q.2) (approxSol θ q.1 q.2))
      (μ.prod ν))
    (hIntReg : Integrable (fun q : P × ℝ ↦ reg θ q.1 q.2) (μ.prod ν)) :
    populationIntegratorObjective μ ν loss exactSol approxSol reg θ =
      (∫ q : P × ℝ, loss (exactSol q.1 q.2) (approxSol θ q.1 q.2) ∂(μ.prod ν)) +
        ∫ q : P × ℝ, reg θ q.1 q.2 ∂(μ.prod ν) :=
  integral_add hIntLoss hIntReg

/-- When the regularizer `reg θ p h = reg₀ θ p` is independent of the step size `h` and `ν` is a
probability measure on `ℝ`, the pure regularization objective reduces to `∫ p, reg₀ θ p ∂μ`,
independent of the step-size distribution `ν`. -/
theorem populationIntegratorObjective_zero_loss_const_reg (μ : Measure P) [SFinite μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (exactSol : P → ℝ → E)
    (approxSol : Θ → P → ℝ → E) (reg₀ : Θ → P → ℝ) (θ : Θ) :
    populationIntegratorObjective μ ν (fun _ _ ↦ 0) exactSol approxSol (fun θ p _ ↦ reg₀ θ p) θ =
      ∫ p : P, reg₀ θ p ∂μ := by
  simp [populationIntegratorObjective_apply, integral_fun_fst]

/-- When `reg θ p h = reg₀ θ p` is independent of `h` and `ν` is a probability measure on `ℝ`,
`populationIntegratorObjective` splits into the `(μ ⊗ ν)`-expected trajectory loss plus the
`ν`-independent task expectation `∫ p, reg₀ θ p ∂μ`. -/
theorem populationIntegratorObjective_const_reg_eq_add (μ : Measure P) [SFinite μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {loss : E → E → ℝ} {exactSol : P → ℝ → E}
    {approxSol : Θ → P → ℝ → E} {reg₀ : Θ → P → ℝ} {θ : Θ}
    (hIntLoss : Integrable (fun q : P × ℝ ↦ loss (exactSol q.1 q.2) (approxSol θ q.1 q.2))
      (μ.prod ν))
    (hIntReg : Integrable (reg₀ θ) μ) :
    populationIntegratorObjective μ ν loss exactSol approxSol (fun θ p _ ↦ reg₀ θ p) θ =
      (∫ q : P × ℝ, loss (exactSol q.1 q.2) (approxSol θ q.1 q.2) ∂(μ.prod ν)) +
        ∫ p : P, reg₀ θ p ∂μ := by
  have hIntRegProd : Integrable (fun q : P × ℝ ↦ reg₀ θ q.1) (μ.prod ν) := by
    simpa using hIntReg.smul_prod (integrable_const (1 : ℝ)) (ν := ν)
  rw [populationIntegratorObjective_eq_add μ ν hIntLoss hIntRegProd, integral_fun_fst]
  simp

end PopulationObjective
end LearningFormulation

end Papers.arxiv_2105_01303
