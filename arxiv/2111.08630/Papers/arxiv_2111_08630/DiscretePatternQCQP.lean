module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Multi-User Continuous-Aperture MIMO", arXiv:2111.08630
   (v1), https://arxiv.org/abs/2111.08630, DOI: https://doi.org/10.1109/JSAC.2023.3288244.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_08630.FourierPDM
public import Papers.arxiv_2111_08630.SumRateWMMSE

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Wavenumber-Domain Convex QCQP Solver and Alternating BCD Convergence

This module formalizes the finite-mode wavenumber discretization of the multi-user continuous
pattern optimization subproblem, its vectorization into a convex quadratically constrained
quadratic program (QCQP), the repaired Karush–Kuhn–Tucker (KKT) Lagrange-multiplier closed-form
solution and optimal multiplier characterization, and the monotonic block-coordinate descent (BCD)
sum-rate convergence chain under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_08630.effectiveWavenumberVec`, `discreteSubproblemTerm`,
  `discreteP4Objective`, `transmitPower_reconstructPattern`,
  `isPowerFeasible_reconstructPattern_iff`, `patternSubproblemTerm_reconstructPattern`,
  `tendsto_discreteP4Objective_patternCoeff`: discretized wavenumber-domain subproblem, exact
  finite-mode reconstruction bridges, and asymptotic truncation convergence.
* `Papers.arxiv_2111_08630.ModeIdx`, `ModeVec`, `ModeMat`, `card_modeIdx`, `packModeVec`,
  `unpackModeVec`, `norm_sq_packModeVec`, `inner_packModeVec`, `qcqpP5Objective`,
  `discreteP4Objective_eq_qcqpP5Objective`: stacked `3 N_F`-dimensional Euclidean mode vectors and
  equivalence between the indexed and vectorized discrete objectives.
* `Papers.arxiv_2111_08630.qcqpGramMatrix`, `qcqpSystemMatrix`, `qcqpOptimalVec`,
  `qcqpLagrangian`, `posSemidef_qcqpGramMatrix`, `posDef_qcqpSystemMatrix`,
  `qcqpLagrangian_eq_min_add_quad`, `qcqpP5Objective_min_of_kkt`, `qcqpOptimalVec_unique_min`:
  repaired multi-user Gram matrix, positive-definite regularized system, completing-the-square
  Lagrangian identity, and KKT global optimality and uniqueness.
* `Papers.arxiv_2111_08630.exists_qcqpP5_minimizer`, `optimalMultiplier`,
  `norm_qcqpOptimalVec_le`, `qcqpOptimalPower_le_div_sq`, `tendsto_qcqpOptimalPower_zero`,
  `qcqpOptimalPower_antitone`, `optimalMultiplier_pos_and_eq_power`: compactness-based global
  minimizer existence, power decay, resolvent antitonicity, and exact complementary slackness at
  the minimum multiplier in the active-power regime.
* `Papers.arxiv_2111_08630.bcdPatternUpdate`, `wmmseObjective_le_bcdPatternUpdate`,
  `bcd_iteration_monotone_chain`, `bcdStep`, `bcdIter`, `sumRate_bcdIter_monotone`,
  `channelGainBound`, `sumRate_le_channelGainBound`, `exists_tendsto_sumRate_bcdIter`: finite-mode
  BCD pattern update, three-step augmented WMMSE monotonicity chain, uniform channel-gain sum-rate
  ceiling, and monotonic sum-rate convergence.

## Source correspondence

* `arXiv:2111.08630v3`, Section IV-A, Algorithm 1,
  continuous pattern subproblem, discretized pattern subproblem, vectorized QCQP,
  closed-form mode update, Lagrange multiplier rule,
  and continuous pattern reconstruction.
* `arXiv:2111.08630v3`, Section IV-B, three-step alternating monotonicity
  chain and asymptotic convergence of the sum-rate sequence.

## Formalization Notes

* In `\label{eqn:problem_p3}`, and `\label{eqn:problem_p5}`, maximizing
  the augmented WMMSE objective `R_{\mathrm{sum}}'` in `\label{eqn:Rsum'}` for fixed positive
  weights `\rho_k > 0` and combiners `\psi_k` corresponds to minimizing (rather than maximizing)
  `\sum_{k=1}^K \rho_k g_k` and its discrete counterparts, because `\sum_{k=1}^K \rho_k E_k`
  appears in `R_{\mathrm{sum}}'` with prefactor `-1 / \ln 2`.
* In `\label{eqn:w_update}`, differentiating the Lagrangian of `\label{eqn:problem_p5}` with
  respect to `w_k^*` yields `(\sum_{j=1}^K \rho_j h_j h_j^{\mathrm{H}} + \zeta I_{3 N_F}) w_k =
  \rho_k h_k`; each rank-one term inside the inverted Gram matrix carries its own user weight
  `\rho_j` rather than a factor `\rho_k` pulled outside `\sum_{j=1}^K h_j h_j^{\mathrm{H}}`.
-/

namespace Papers.arxiv_2111_08630

open MeasureTheory Complex Matrix
open scoped ComplexConjugate ENNReal ComplexOrder

public section

private lemma tendsto_sum_finset {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_sum_finset {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace α]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_sum_finset {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace α]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {t : Set α} {f : ι → α → β}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuousOn_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Discretized Wavenumber Subproblem and Reconstruction Bridges -/

/-- Effective conjugate wavenumber channel vector `h_{k,n} = Ω_{k,n}ᴴ ψ_k ∈ ℂ³` for user `k` and
Fourier mode `n`. -/
noncomputable def effectiveWavenumberVec {K : ℕ} (c L : Space3)
    (G : Fin K → Space3 → ChannelMat) (ψ : Fin K → FieldVec) (k : Fin K) (n : Fin 3 → ℤ) :
    FieldVec :=
  matAct (wavenumberChannel c L (G k) n)ᴴ (ψ k)

lemma effectiveWavenumberVec_def {K : ℕ} (c L : Space3) (G : Fin K → Space3 → ChannelMat)
    (ψ : Fin K → FieldVec) (k : Fin K) (n : Fin 3 → ℤ) :
    effectiveWavenumberVec c L G ψ k n = matAct (wavenumberChannel c L (G k) n)ᴴ (ψ k) := by rfl

/-- Adjoint identity `⟪h_{k,n}, w⟫ = ⟪ψ_k, Ω_{k,n} w⟫` relating `effectiveWavenumberVec` to the
wavenumber channel action. -/
theorem inner_effectiveWavenumberVec {K : ℕ} (c L : Space3) (G : Fin K → Space3 → ChannelMat)
    (ψ : Fin K → FieldVec) (k : Fin K) (n : Fin 3 → ℤ) (w : FieldVec) :
    inner ℂ (effectiveWavenumberVec c L G ψ k n) w =
      inner ℂ (ψ k) (matAct (wavenumberChannel c L (G k) n) w) := by
  rw [effectiveWavenumberVec_def, ← inner_matAct_adj]

/-- Discretized per-user pattern MSE component
`ĝ_k(w) = ∑_j |∑_{n ∈ wavenumberBox N} h_{k,n}ᴴ w_{j,n}|² -
  2 Re(∑_{n ∈ wavenumberBox N} h_{k,n}ᴴ w_{k,n})`. -/
noncomputable def discreteSubproblemTerm {K : ℕ} (c L : Space3) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (ψ : Fin K → FieldVec) (k : Fin K) (w : Fin K → (Fin 3 → ℤ) → FieldVec) : ℝ :=
  (∑ j : Fin K,
    ‖∑ n ∈ wavenumberBox N, inner ℂ (effectiveWavenumberVec c L G ψ k n) (w j n)‖ ^ 2) -
    2 * (∑ n ∈ wavenumberBox N, inner ℂ (effectiveWavenumberVec c L G ψ k n) (w k n)).re

lemma discreteSubproblemTerm_def {K : ℕ} (c L : Space3) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (ψ : Fin K → FieldVec) (k : Fin K) (w : Fin K → (Fin 3 → ℤ) → FieldVec) :
    discreteSubproblemTerm c L G N ψ k w =
      (∑ j : Fin K,
        ‖∑ n ∈ wavenumberBox N, inner ℂ (effectiveWavenumberVec c L G ψ k n) (w j n)‖ ^ 2) -
        2 * (∑ n ∈ wavenumberBox N, inner ℂ (effectiveWavenumberVec c L G ψ k n) (w k n)).re := by
  rfl

/-- Weighted discrete pattern objective `∑_{k=1}^K ρ_k ĝ_k(w)` over finite wavenumber box `N`. -/
noncomputable def discreteP4Objective {K : ℕ} (c L : Space3) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec)
    (w : Fin K → (Fin 3 → ℤ) → FieldVec) : ℝ :=
  ∑ k : Fin K, ρ k * discreteSubproblemTerm c L G N ψ k w

lemma discreteP4Objective_def {K : ℕ} (c L : Space3) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec)
    (w : Fin K → (Fin 3 → ℤ) → FieldVec) :
    discreteP4Objective c L G N ρ ψ w =
      ∑ k : Fin K, ρ k * discreteSubproblemTerm c L G N ψ k w := by rfl

/-- Total multi-user transmit power of finite-mode reconstructed patterns equals the finite sum of
squared mode norms `∑_k ∑_{n ∈ wavenumberBox N} ‖w_{k,n}‖²`. -/
theorem transmitPower_reconstructPattern {K : ℕ} {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    (N : Fin 3 → ℕ) (w : Fin K → (Fin 3 → ℤ) → FieldVec) :
    transmitPower (apertureMeasure c L) (fun k ↦ reconstructPattern L N (w k)) =
      ∑ k : Fin K, ∑ n ∈ wavenumberBox N, ‖w k n‖ ^ 2 := by
  rw [transmitPower_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← userPower_def, userPower_reconstructPattern hL N (w k)]

/-- Exact power-feasibility equivalence for finite-mode reconstructed patterns on a rectangular
aperture of positive side lengths. -/
theorem isPowerFeasible_reconstructPattern_iff {K : ℕ} {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    (P_T : ℝ) (N : Fin 3 → ℕ) (w : Fin K → (Fin 3 → ℤ) → FieldVec) :
    IsPowerFeasible (apertureMeasure c L) P_T (fun k ↦ reconstructPattern L N (w k)) ↔
      (∑ k : Fin K, ∑ n ∈ wavenumberBox N, ‖w k n‖ ^ 2) ≤ P_T := by
  rw [isPowerFeasible_iff, transmitPower_reconstructPattern hL N w]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun k ↦ memLp_reconstructPattern c L N (w k), h⟩⟩

/-- Effective channel vector induced by finite-mode reconstructed patterns against an entrywise
integrable aperture channel. -/
theorem effectiveChannel_reconstructPattern {K : ℕ} {c L : Space3}
    (G : Fin K → Space3 → ChannelMat) (N : Fin 3 → ℕ) (w : Fin K → (Fin 3 → ℤ) → FieldVec)
    (k j : Fin K) (hGk : ∀ p q : Fin 3, Integrable (fun s ↦ G k s p q) (apertureMeasure c L)) :
    effectiveChannel (apertureMeasure c L) G (fun m ↦ reconstructPattern L N (w m)) k j =
      ∑ n ∈ wavenumberBox N, matAct (wavenumberChannel c L (G k) n) (w j n) := by
  rw [effectiveChannel_def, apertureMeasure_def, integral_matAct_reconstructPattern hGk N (w j)]

/-- Evaluating the continuous pattern functional `patternSubproblemTerm` on finite-mode
reconstructed patterns yields `discreteSubproblemTerm` identically. -/
theorem patternSubproblemTerm_reconstructPattern {K : ℕ} {c L : Space3}
    {G : Fin K → Space3 → ChannelMat}
    (hG : ∀ (k : Fin K) (p q : Fin 3), Integrable (fun s ↦ G k s p q) (apertureMeasure c L))
    (N : Fin 3 → ℕ) (ψ : Fin K → FieldVec) (k : Fin K) (w : Fin K → (Fin 3 → ℤ) → FieldVec) :
    patternSubproblemTerm (apertureMeasure c L) G (ψ k) k
        (fun j ↦ reconstructPattern L N (w j)) =
      discreteSubproblemTerm c L G N ψ k w := by
  have hinner : ∀ j : Fin K,
      inner ℂ (ψ k)
        (effectiveChannel (apertureMeasure c L) G (fun m ↦ reconstructPattern L N (w m)) k j) =
        ∑ n ∈ wavenumberBox N, inner ℂ (effectiveWavenumberVec c L G ψ k n) (w j n) := fun j ↦ by
    rw [effectiveChannel_reconstructPattern G N w k j (hG k), inner_sum]
    exact Finset.sum_congr rfl fun n _ ↦ (inner_effectiveWavenumberVec c L G ψ k n (w j n)).symm
  rw [patternSubproblemTerm_def, desiredChannel_def, discreteSubproblemTerm_def]
  simp_rw [hinner]

/-- Weighted sum of `patternSubproblemTerm` on finite-mode reconstructed patterns equals
`discreteP4Objective`. -/
theorem sum_patternSubproblemTerm_reconstructPattern {K : ℕ} {c L : Space3}
    {G : Fin K → Space3 → ChannelMat}
    (hG : ∀ (k : Fin K) (p q : Fin 3), Integrable (fun s ↦ G k s p q) (apertureMeasure c L))
    (N : Fin 3 → ℕ) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec)
    (w : Fin K → (Fin 3 → ℤ) → FieldVec) :
    (∑ k : Fin K,
      ρ k * patternSubproblemTerm (apertureMeasure c L) G (ψ k) k
        (fun j ↦ reconstructPattern L N (w j))) =
      discreteP4Objective c L G N ρ ψ w := by
  rw [discreteP4Objective_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [patternSubproblemTerm_reconstructPattern hG N ψ k w]

/-- Asymptotic convergence of `discreteSubproblemTerm` evaluated at the Fourier coefficients of
square-integrable patterns `θ` to the continuous functional `patternSubproblemTerm` as `N → ∞`. -/
theorem tendsto_discreteSubproblemTerm_patternCoeff {K : ℕ} {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {G : Fin K → Space3 → ChannelMat}
    (hG : ∀ (k : Fin K) (p q : Fin 3), MemLp (fun s ↦ G k s p q) 2 (apertureMeasure c L))
    {θ : Fin K → Space3 → FieldVec} (hθ : ∀ j : Fin K, MemLp (θ j) 2 (apertureMeasure c L))
    (ψ : Fin K → FieldVec) (k : Fin K) :
    Filter.Tendsto
      (fun N : Fin 3 → ℕ ↦
        discreteSubproblemTerm c L G N ψ k (fun j ↦ patternCoeff c L (θ j)))
      Filter.atTop
      (nhds (patternSubproblemTerm (apertureMeasure c L) G (ψ k) k θ)) := by
  have hinner : ∀ j : Fin K,
      Filter.Tendsto
        (fun N : Fin 3 → ℕ ↦
          ∑ n ∈ wavenumberBox N,
            inner ℂ (effectiveWavenumberVec c L G ψ k n) (patternCoeff c L (θ j) n))
        Filter.atTop
        (nhds (inner ℂ (ψ k) (effectiveChannel (apertureMeasure c L) G θ k j))) := fun j ↦ by
    have heq : (fun N : Fin 3 → ℕ ↦
        ∑ n ∈ wavenumberBox N,
          inner ℂ (effectiveWavenumberVec c L G ψ k n) (patternCoeff c L (θ j) n)) =
        fun N : Fin 3 → ℕ ↦ inner ℂ (ψ k) (∑ n ∈ wavenumberBox N,
          matAct (wavenumberChannel c L (G k) n) (patternCoeff c L (θ j) n)) := by
      ext N; rw [inner_sum]
      exact Finset.sum_congr rfl fun n _ ↦ inner_effectiveWavenumberVec c L G ψ k n _
    rw [heq, effectiveChannel_def, apertureMeasure_def]
    exact ((innerSL ℂ (ψ k)).continuous.tendsto _).comp
      (tendsto_wavenumberBox_electricField hL (hG k) (hθ j))
  simp_rw [discreteSubproblemTerm_def]
  rw [patternSubproblemTerm_def, desiredChannel_def]
  exact (tendsto_sum_finset Finset.univ fun j _ ↦ ((hinner j).norm.pow 2)).sub
    (((Complex.continuous_re.tendsto _).comp (hinner k)).const_mul 2)

/-- Asymptotic convergence of the truncated discrete objective `discreteP4Objective` on Fourier
pattern coefficients to the continuous weighted functional `∑_k ρ_k g_k(θ)` as `N → ∞`. -/
theorem tendsto_discreteP4Objective_patternCoeff {K : ℕ} {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {G : Fin K → Space3 → ChannelMat}
    (hG : ∀ (k : Fin K) (p q : Fin 3), MemLp (fun s ↦ G k s p q) 2 (apertureMeasure c L))
    {θ : Fin K → Space3 → FieldVec} (hθ : ∀ j : Fin K, MemLp (θ j) 2 (apertureMeasure c L))
    (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec) :
    Filter.Tendsto
      (fun N : Fin 3 → ℕ ↦
        discreteP4Objective c L G N ρ ψ (fun j ↦ patternCoeff c L (θ j)))
      Filter.atTop
      (nhds (∑ k : Fin K, ρ k * patternSubproblemTerm (apertureMeasure c L) G (ψ k) k θ)) := by
  simp_rw [discreteP4Objective_def]
  exact tendsto_sum_finset Finset.univ fun k _ ↦
    (tendsto_discreteSubproblemTerm_patternCoeff hL hG hθ ψ k).const_mul (ρ k)

/-- Asymptotic vanishing of the finite-mode truncation gap in `wmmseObjective` as `N → ∞` for any
square-integrable multi-user pattern profile `θ`. -/
theorem tendsto_wmmseObjective_reconstructPattern_patternCoeff {K : ℕ} {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) (σ : ℝ) {G : Fin K → Space3 → ChannelMat}
    (hG : ∀ (k : Fin K) (p q : Fin 3), MemLp (fun s ↦ G k s p q) 2 (apertureMeasure c L))
    {θ : Fin K → Space3 → FieldVec} (hθ : ∀ j : Fin K, MemLp (θ j) 2 (apertureMeasure c L))
    (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec) :
    Filter.Tendsto
      (fun N : Fin 3 → ℕ ↦
        wmmseObjective (apertureMeasure c L) σ G ρ ψ
          (fun j ↦ reconstructPattern L N (patternCoeff c L (θ j))))
      Filter.atTop
      (nhds (wmmseObjective (apertureMeasure c L) σ G ρ ψ θ)) := by
  have hG_int : ∀ (k : Fin K) (p q : Fin 3),
      Integrable (fun s ↦ G k s p q) (apertureMeasure c L) :=
    fun k p q ↦ (hG k p q).integrable one_le_two
  have hdiff : ∀ N : Fin 3 → ℕ,
      wmmseObjective (apertureMeasure c L) σ G ρ ψ
          (fun j ↦ reconstructPattern L N (patternCoeff c L (θ j))) =
        wmmseObjective (apertureMeasure c L) σ G ρ ψ θ + (-(1 / Real.log 2)) *
          (discreteP4Objective c L G N ρ ψ (fun j ↦ patternCoeff c L (θ j)) -
            ∑ k : Fin K, ρ k * patternSubproblemTerm (apertureMeasure c L) G (ψ k) k θ) := by
    intro N
    have h := wmmseObjective_sub_eq_neg_sum_patternSubproblemTerm (apertureMeasure c L) σ G ρ ψ
      (fun j ↦ reconstructPattern L N (patternCoeff c L (θ j))) θ
    rw [sum_patternSubproblemTerm_reconstructPattern hG_int N ρ ψ] at h; linarith
  simp_rw [hdiff]
  have hlim := ((tendsto_discreteP4Objective_patternCoeff hL hG hθ ρ ψ).sub_const
    (∑ k : Fin K, ρ k * patternSubproblemTerm (apertureMeasure c L) G (ψ k) k θ)).const_mul
    (-(1 / Real.log 2))
  rw [sub_self, mul_zero] at hlim
  simpa using hlim.const_add (wmmseObjective (apertureMeasure c L) σ G ρ ψ θ)

/-! ### Vectorized Convex QCQP and Repaired KKT Closed-Form Solution -/

/-- Combined mode-polarization index type `↥(wavenumberBox N) × Fin 3` of cardinality `3 N_F`. -/
abbrev ModeIdx (N : Fin 3 → ℕ) : Type := ↥(wavenumberBox N) × Fin 3

/-- Stacked `3 N_F`-dimensional Euclidean complex vector space of tri-polarization Fourier modes. -/
abbrev ModeVec (N : Fin 3 → ℕ) : Type := EuclideanSpace ℂ (ModeIdx N)

/-- Square `3 N_F × 3 N_F` complex matrix acting on stacked wavenumber-polarization vectors. -/
abbrev ModeMat (N : Fin 3 → ℕ) : Type := Matrix (ModeIdx N) (ModeIdx N) ℂ

/-- The stacked mode index set `ModeIdx N` has cardinality `3 * reservedModeCount N`. -/
theorem card_modeIdx (N : Fin 3 → ℕ) :
    Fintype.card (ModeIdx N) = 3 * reservedModeCount N := by
  change Fintype.card (↥(wavenumberBox N) × Fin 3) = 3 * reservedModeCount N
  rw [Fintype.card_prod, Fintype.card_coe, card_wavenumberBox, Fintype.card_fin, mul_comm]

/-- Vectorization map stacking `(wk n)_{n ∈ wavenumberBox N}` into `ModeVec N`. -/
noncomputable def packModeVec (N : Fin 3 → ℕ) (wk : (Fin 3 → ℤ) → FieldVec) : ModeVec N :=
  WithLp.toLp 2 fun p ↦ wk p.1.1 p.2

lemma packModeVec_def (N : Fin 3 → ℕ) (wk : (Fin 3 → ℤ) → FieldVec) :
    packModeVec N wk = WithLp.toLp 2 fun p ↦ wk p.1.1 p.2 := by rfl

@[simp]
lemma packModeVec_apply (N : Fin 3 → ℕ) (wk : (Fin 3 → ℤ) → FieldVec) (p : ModeIdx N) :
    packModeVec N wk p = wk p.1.1 p.2 := by rfl

/-- Unpacking map extracting tri-polarization mode vectors supported on `wavenumberBox N` from a
stacked vector `v : ModeVec N`. -/
noncomputable def unpackModeVec (N : Fin 3 → ℕ) (v : ModeVec N) (n : Fin 3 → ℤ) : FieldVec :=
  if hn : n ∈ wavenumberBox N then WithLp.toLp 2 fun i ↦ v (⟨n, hn⟩, i) else 0

lemma unpackModeVec_def (N : Fin 3 → ℕ) (v : ModeVec N) (n : Fin 3 → ℤ) :
    unpackModeVec N v n =
      if hn : n ∈ wavenumberBox N then WithLp.toLp 2 fun i ↦ v (⟨n, hn⟩, i) else 0 := by rfl

@[simp]
lemma unpackModeVec_of_mem {N : Fin 3 → ℕ} (v : ModeVec N) {n : Fin 3 → ℤ}
    (hn : n ∈ wavenumberBox N) :
    unpackModeVec N v n = WithLp.toLp 2 fun i ↦ v (⟨n, hn⟩, i) := by simp [unpackModeVec, hn]

@[simp]
lemma unpackModeVec_of_notMem {N : Fin 3 → ℕ} (v : ModeVec N) {n : Fin 3 → ℤ}
    (hn : n ∉ wavenumberBox N) : unpackModeVec N v n = 0 := by simp [unpackModeVec, hn]

/-- Packing after unpacking recovers any stacked vector `v : ModeVec N`. -/
@[simp]
theorem packModeVec_unpackModeVec (N : Fin 3 → ℕ) (v : ModeVec N) :
    packModeVec N (unpackModeVec N v) = v := by
  ext ⟨⟨n, hn⟩, i⟩; simp [packModeVec, unpackModeVec]

/-- Unpacking after packing recovers `wk n` on every mode `n ∈ wavenumberBox N`. -/
theorem unpackModeVec_packModeVec_of_mem {N : Fin 3 → ℕ} (wk : (Fin 3 → ℤ) → FieldVec)
    {n : Fin 3 → ℤ} (hn : n ∈ wavenumberBox N) :
    unpackModeVec N (packModeVec N wk) n = wk n := by
  ext i; simp [unpackModeVec, packModeVec, hn]

/-- Euclidean norm squared of `packModeVec N wk` equals `∑_{n ∈ wavenumberBox N} ‖wk n‖²`. -/
theorem norm_sq_packModeVec (N : Fin 3 → ℕ) (wk : (Fin 3 → ℤ) → FieldVec) :
    ‖packModeVec N wk‖ ^ 2 = ∑ n ∈ wavenumberBox N, ‖wk n‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  have hinner : ∀ m : ↥(wavenumberBox N),
      (∑ i : Fin 3, ‖packModeVec N wk (m, i)‖ ^ 2) = ‖wk m.1‖ ^ 2 :=
    fun m ↦ (PiLp.norm_sq_eq_of_L2 _ (wk m.1)).symm
  simp_rw [hinner]
  exact Finset.sum_coe_sort (wavenumberBox N) fun n ↦ ‖wk n‖ ^ 2

/-- Euclidean inner product of stacked vectors equals the sum of tri-polarization inner products
over `wavenumberBox N`. -/
theorem inner_packModeVec (N : Fin 3 → ℕ) (hk wj : (Fin 3 → ℤ) → FieldVec) :
    inner ℂ (packModeVec N hk) (packModeVec N wj) =
      ∑ n ∈ wavenumberBox N, inner ℂ (hk n) (wj n) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have hinner : ∀ m : ↥(wavenumberBox N),
      (∑ i : Fin 3, inner ℂ (packModeVec N hk (m, i)) (packModeVec N wj (m, i))) =
        inner ℂ (hk m.1) (wj m.1) :=
    fun m ↦ (PiLp.inner_apply (hk m.1) (wj m.1)).symm
  simp_rw [hinner]
  exact Finset.sum_coe_sort (wavenumberBox N) fun n ↦ inner ℂ (hk n) (wj n)

/-- Sum of squared norms of `unpackModeVec N v` over `wavenumberBox N` equals `‖v‖²`. -/
theorem sum_norm_sq_unpackModeVec (N : Fin 3 → ℕ) (v : ModeVec N) :
    (∑ n ∈ wavenumberBox N, ‖unpackModeVec N v n‖ ^ 2) = ‖v‖ ^ 2 := by
  rw [← norm_sq_packModeVec N (unpackModeVec N v), packModeVec_unpackModeVec]

/-- Reconstructing a pattern after packing and unpacking agrees identically with direct
finite-mode reconstruction. -/
theorem reconstructPattern_unpackModeVec (L : Space3) (N : Fin 3 → ℕ)
    (wk : (Fin 3 → ℤ) → FieldVec) :
    reconstructPattern L N (unpackModeVec N (packModeVec N wk)) = reconstructPattern L N wk := by
  funext s; rw [reconstructPattern_def, reconstructPattern_def]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [unpackModeVec_packModeVec_of_mem wk hn]

/-- Vectorized multi-user QCQP objective
`∑_{k=1}^K ρ_k (∑_{j=1}^K |h_kᴴ w_j|² - 2 Re(h_kᴴ w_k))`. -/
noncomputable def qcqpP5Objective {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (wVec : Fin K → ModeVec N) : ℝ :=
  ∑ k : Fin K, ρ k * ((∑ j : Fin K, ‖inner ℂ (hVec k) (wVec j)‖ ^ 2) -
    2 * (inner ℂ (hVec k) (wVec k)).re)

lemma qcqpP5Objective_def {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (wVec : Fin K → ModeVec N) :
    qcqpP5Objective ρ hVec wVec = ∑ k : Fin K,
      ρ k * ((∑ j : Fin K, ‖inner ℂ (hVec k) (wVec j)‖ ^ 2) -
        2 * (inner ℂ (hVec k) (wVec k)).re) := by rfl

/-- Exact algebraic equivalence between `discreteP4Objective` and the vectorized `qcqpP5Objective`
under `packModeVec`. -/
theorem discreteP4Objective_eq_qcqpP5Objective {K : ℕ} (c L : Space3)
    (G : Fin K → Space3 → ChannelMat) (N : Fin 3 → ℕ) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec)
    (w : Fin K → (Fin 3 → ℤ) → FieldVec) :
    discreteP4Objective c L G N ρ ψ w =
      qcqpP5Objective ρ (fun k ↦ packModeVec N (effectiveWavenumberVec c L G ψ k))
        (fun k ↦ packModeVec N (w k)) := by
  rw [discreteP4Objective_def, qcqpP5Objective_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [discreteSubproblemTerm_def]; simp_rw [inner_packModeVec]

/-- Weighted multi-user wavenumber Gram matrix `∑_{j=1}^K ρ_j h_j h_jᴴ ∈ ℂ^{3 N_F × 3 N_F}`. -/
noncomputable def qcqpGramMatrix {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) : ModeMat N :=
  ∑ j : Fin K, ((ρ j : ℝ) : ℂ) • Matrix.vecMulVec (hVec j).ofLp (star (hVec j).ofLp)

lemma qcqpGramMatrix_def {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) :
    qcqpGramMatrix ρ hVec =
      ∑ j : Fin K, ((ρ j : ℝ) : ℂ) • Matrix.vecMulVec (hVec j).ofLp (star (hVec j).ofLp) := by
  rfl

/-- Regularized KKT system matrix `∑_{j=1}^K ρ_j h_j h_jᴴ + ζ I_{3 N_F}` with Lagrange multiplier
`ζ`. -/
noncomputable def qcqpSystemMatrix {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (ζ : ℝ) : ModeMat N :=
  qcqpGramMatrix ρ hVec + (ζ : ℂ) • (1 : ModeMat N)

lemma qcqpSystemMatrix_def {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (ζ : ℝ) :
    qcqpSystemMatrix ρ hVec ζ = qcqpGramMatrix ρ hVec + (ζ : ℂ) • (1 : ModeMat N) := by rfl

/-- Repaired closed-form KKT candidate mode vector
`w_k(ζ) = ρ_k (∑_{j=1}^K ρ_j h_j h_jᴴ + ζ I_{3 N_F})⁻¹ h_k`. -/
noncomputable def qcqpOptimalVec {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (ζ : ℝ) (k : Fin K) : ModeVec N :=
  ((ρ k : ℝ) : ℂ) • ((qcqpSystemMatrix ρ hVec ζ)⁻¹).toEuclideanLin (hVec k)

lemma qcqpOptimalVec_def {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (ζ : ℝ) :
    qcqpOptimalVec ρ hVec ζ =
      fun k ↦ ((ρ k : ℝ) : ℂ) • ((qcqpSystemMatrix ρ hVec ζ)⁻¹).toEuclideanLin (hVec k) := by
  rfl

@[simp]
lemma qcqpOptimalVec_apply {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (ζ : ℝ) (k : Fin K) :
    qcqpOptimalVec ρ hVec ζ k =
      ((ρ k : ℝ) : ℂ) • ((qcqpSystemMatrix ρ hVec ζ)⁻¹).toEuclideanLin (hVec k) := by rfl

/-- Lagrangian `L(w, ζ) = qcqpP5Objective ρ hVec w + ζ (∑_k ‖w_k‖² - P_T)` of the vectorized
power-constrained QCQP. -/
noncomputable def qcqpLagrangian {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (P_T ζ : ℝ) (wVec : Fin K → ModeVec N) : ℝ :=
  qcqpP5Objective ρ hVec wVec + ζ * ((∑ k : Fin K, ‖wVec k‖ ^ 2) - P_T)

lemma qcqpLagrangian_def {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (P_T ζ : ℝ) (wVec : Fin K → ModeVec N) :
    qcqpLagrangian ρ hVec P_T ζ wVec =
      qcqpP5Objective ρ hVec wVec + ζ * ((∑ k : Fin K, ‖wVec k‖ ^ 2) - P_T) := by rfl

private lemma complex_smul_eq_real_smul_modeMat {N : Fin 3 → ℕ} (r : ℝ) (A : ModeMat N) :
    ((r : ℂ) • A) = r • A := by ext p q; simp [Complex.real_smul]

private lemma toEuclideanLin_ofLp {N : Fin 3 → ℕ} (M : ModeMat N) (v : ModeVec N) :
    (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := rfl

private lemma toEuclideanLin_add {N : Fin 3 → ℕ} (A B : ModeMat N) (u : ModeVec N) :
    (A + B).toEuclideanLin u = A.toEuclideanLin u + B.toEuclideanLin u := by simp

private lemma toEuclideanLin_smul_left {N : Fin 3 → ℕ} (c : ℂ) (A : ModeMat N) (u : ModeVec N) :
    (c • A).toEuclideanLin u = c • A.toEuclideanLin u := by simp

private lemma toEuclideanLin_one {N : Fin 3 → ℕ} (u : ModeVec N) :
    (1 : ModeMat N).toEuclideanLin u = u := by simp

private lemma toEuclideanLin_mul {N : Fin 3 → ℕ} (A B : ModeMat N) (u : ModeVec N) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) :=
  (WithLp.ofLp_injective 2) (by simp [Matrix.mulVec_mulVec])

/-- For nonnegative weights `∀ j, 0 ≤ ρ j`, `qcqpGramMatrix ρ hVec` is positive semidefinite. -/
theorem posSemidef_qcqpGramMatrix {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) :
    (qcqpGramMatrix ρ hVec).PosSemidef := by
  rw [qcqpGramMatrix_def]
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  rw [complex_smul_eq_real_smul_modeMat]
  exact (Matrix.posSemidef_vecMulVec_self_star (hVec j).ofLp).smul (hρ j)

/-- For nonnegative weights `∀ j, 0 ≤ ρ j` and `0 ≤ ζ`, `qcqpSystemMatrix ρ hVec ζ` is positive
semidefinite. -/
theorem posSemidef_qcqpSystemMatrix {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    (qcqpSystemMatrix ρ hVec ζ).PosSemidef := by
  rw [qcqpSystemMatrix_def, complex_smul_eq_real_smul_modeMat]
  exact (posSemidef_qcqpGramMatrix hρ hVec).add (Matrix.PosSemidef.one.smul hζ)

/-- For nonnegative weights `∀ j, 0 ≤ ρ j` and strictly positive multiplier `0 < ζ`,
`qcqpSystemMatrix ρ hVec ζ` is strictly positive definite. -/
theorem posDef_qcqpSystemMatrix {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) {ζ : ℝ} (hζ : 0 < ζ) :
    (qcqpSystemMatrix ρ hVec ζ).PosDef := by
  rw [qcqpSystemMatrix_def, add_comm, complex_smul_eq_real_smul_modeMat]
  exact (Matrix.PosDef.one.smul hζ).add_posSemidef (posSemidef_qcqpGramMatrix hρ hVec)

private lemma isHermitian_ofReal_smul {N : Fin 3 → ℕ} (r : ℝ) {A : ModeMat N}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private lemma isHermitian_qcqpSystemMatrix {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (ζ : ℝ) :
    (qcqpSystemMatrix ρ hVec ζ).IsHermitian := by
  have hgram : (qcqpGramMatrix ρ hVec).IsHermitian := by
    rw [qcqpGramMatrix_def]; classical
    refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ ha hb ↦ ha.add hb)
      Matrix.isHermitian_zero fun j _ ↦ isHermitian_ofReal_smul (ρ j)
        (Matrix.posSemidef_vecMulVec_self_star (hVec j).ofLp).isHermitian
  exact hgram.add (isHermitian_ofReal_smul ζ Matrix.isHermitian_one)

private lemma inner_toEuclideanLin_adj {N : Fin 3 → ℕ} (M : ModeMat N) (u v : ModeVec N) :
    inner ℂ u (M.toEuclideanLin v) = inner ℂ (Mᴴ.toEuclideanLin u) v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    toEuclideanLin_ofLp, toEuclideanLin_ofLp]
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toEuclideanLin_symm_re {N : Fin 3 → ℕ} {M : ModeMat N}
    (hM : M.IsHermitian) (u v : ModeVec N) :
    (inner ℂ v (M.toEuclideanLin u)).re = (inner ℂ u (M.toEuclideanLin v)).re := by
  rw [inner_toEuclideanLin_adj, hM.eq, ← inner_conj_symm, Complex.conj_re]

private lemma inner_toEuclideanLin_nonneg {N : Fin 3 → ℕ} {M : ModeMat N}
    (hM : M.PosSemidef) (u : ModeVec N) :
    0 ≤ (inner ℂ u (M.toEuclideanLin u)).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp, dotProduct_comm]
  exact (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg u.ofLp)).1

private lemma inner_toEuclideanLin_pos {N : Fin 3 → ℕ} {M : ModeMat N}
    (hM : M.PosDef) {u : ModeVec N} (hu : u ≠ 0) :
    0 < (inner ℂ u (M.toEuclideanLin u)).re := by
  have hu' : u.ofLp ≠ 0 := fun h0 ↦ hu ((WithLp.ofLp_eq_zero 2).mp h0)
  rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp, dotProduct_comm]
  exact (Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hu')).1

private lemma toEuclideanLin_mul_inv_self {N : Fin 3 → ℕ} {M : ModeMat N}
    (hM : M.PosDef) (u : ModeVec N) : M.toEuclideanLin ((M⁻¹).toEuclideanLin u) = u := by
  rw [← toEuclideanLin_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), toEuclideanLin_one]

private lemma toEuclideanLin_inv_mul_self {N : Fin 3 → ℕ} {M : ModeMat N}
    (hM : M.PosDef) (u : ModeVec N) : (M⁻¹).toEuclideanLin (M.toEuclideanLin u) = u := by
  rw [← toEuclideanLin_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), toEuclideanLin_one]

private lemma sum_toEuclideanLin {ι : Type*} {N : Fin 3 → ℕ} (s : Finset ι)
    (A : ι → ModeMat N) (u : ModeVec N) :
    (∑ i ∈ s, A i).toEuclideanLin u = ∑ i ∈ s, (A i).toEuclideanLin u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, toEuclideanLin_add, ih, Finset.sum_insert ha]

private lemma vecMulVec_toEuclideanLin {N : Fin 3 → ℕ} (h u : ModeVec N) :
    (Matrix.vecMulVec h.ofLp (star h.ofLp)).toEuclideanLin u = inner ℂ h u • h := by
  apply WithLp.ofLp_injective 2; ext p
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

private lemma inner_qcqpGramMatrix_re {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (u : ModeVec N) :
    (inner ℂ u ((qcqpGramMatrix ρ hVec).toEuclideanLin u)).re =
      ∑ j : Fin K, ρ j * ‖inner ℂ (hVec j) u‖ ^ 2 := by
  rw [qcqpGramMatrix_def, sum_toEuclideanLin, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toEuclideanLin_smul_left, vecMulVec_toEuclideanLin, inner_smul_right, inner_smul_right,
    ← inner_conj_symm u (hVec j), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma inner_qcqpSystemMatrix_re {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (ζ : ℝ) (u : ModeVec N) :
    (inner ℂ u ((qcqpSystemMatrix ρ hVec ζ).toEuclideanLin u)).re =
      (inner ℂ u ((qcqpGramMatrix ρ hVec).toEuclideanLin u)).re + ζ * ‖u‖ ^ 2 := by
  rw [qcqpSystemMatrix_def, toEuclideanLin_add, inner_add_right, Complex.add_re,
    toEuclideanLin_smul_left, toEuclideanLin_one, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [sq]

private lemma inner_ofReal_smul_re {N : Fin 3 → ℕ} (r : ℝ) (a b : ModeVec N) :
    (inner ℂ a ((r : ℂ) • b)).re = r * (inner ℂ b a).re := by
  rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← inner_conj_symm b a, Complex.conj_re]

private lemma qcqpP5Objective_add_power_eq_quad {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (ζ : ℝ) (wVec : Fin K → ModeVec N) :
    qcqpP5Objective ρ hVec wVec + ζ * ∑ k : Fin K, ‖wVec k‖ ^ 2 =
      ∑ k : Fin K, ((inner ℂ (wVec k) ((qcqpSystemMatrix ρ hVec ζ).toEuclideanLin (wVec k))).re -
        2 * ρ k * (inner ℂ (hVec k) (wVec k)).re) := by
  have hgram : (∑ k : Fin K, ρ k * ∑ j : Fin K, ‖inner ℂ (hVec k) (wVec j)‖ ^ 2) =
      ∑ k : Fin K, (inner ℂ (wVec k) ((qcqpGramMatrix ρ hVec).toEuclideanLin (wVec k))).re := by
    simp_rw [Finset.mul_sum, inner_qcqpGramMatrix_re]; exact Finset.sum_comm
  have hsplit : qcqpP5Objective ρ hVec wVec =
      (∑ k : Fin K, ρ k * ∑ j : Fin K, ‖inner ℂ (hVec k) (wVec j)‖ ^ 2) -
        ∑ k : Fin K, 2 * ρ k * (inner ℂ (hVec k) (wVec k)).re := by
    rw [qcqpP5Objective_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hgram, Finset.mul_sum]; simp_rw [inner_qcqpSystemMatrix_re]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

/-- Exact completing-the-square identity for the regularized QCQP objective around any solution
`wStar` of the KKT stationarity system `M wStar_k = ρ_k h_k`. -/
theorem qcqpP5Objective_add_power_eq_min_add_quad {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (ζ : ℝ) {wStar : Fin K → ModeVec N}
    (hstat : ∀ k : Fin K,
      (qcqpSystemMatrix ρ hVec ζ).toEuclideanLin (wStar k) = ((ρ k : ℝ) : ℂ) • hVec k)
    (wVec : Fin K → ModeVec N) :
    qcqpP5Objective ρ hVec wVec + ζ * ∑ k : Fin K, ‖wVec k‖ ^ 2 =
      (qcqpP5Objective ρ hVec wStar + ζ * ∑ k : Fin K, ‖wStar k‖ ^ 2) + ∑ k : Fin K,
        (inner ℂ (wVec k - wStar k)
          ((qcqpSystemMatrix ρ hVec ζ).toEuclideanLin (wVec k - wStar k))).re := by
  let M := qcqpSystemMatrix ρ hVec ζ
  have hM : M.IsHermitian := isHermitian_qcqpSystemMatrix ρ hVec ζ
  rw [qcqpP5Objective_add_power_eq_quad ρ hVec ζ wVec,
    qcqpP5Objective_add_power_eq_quad ρ hVec ζ wStar, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (inner ℂ (wVec k) (M.toEuclideanLin (wVec k))).re -
      2 * ρ k * (inner ℂ (hVec k) (wVec k)).re =
    ((inner ℂ (wStar k) (M.toEuclideanLin (wStar k))).re -
      2 * ρ k * (inner ℂ (hVec k) (wStar k)).re) +
      (inner ℂ (wVec k - wStar k) (M.toEuclideanLin (wVec k - wStar k))).re
  rw [map_sub M.toEuclideanLin, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [Complex.sub_re]
  have h1 : (inner ℂ (wStar k) (M.toEuclideanLin (wVec k))).re =
      ρ k * (inner ℂ (hVec k) (wVec k)).re := by
    rw [inner_toEuclideanLin_symm_re hM (wVec k) (wStar k), hstat k, inner_ofReal_smul_re]
  have h2 : (inner ℂ (wVec k) (M.toEuclideanLin (wStar k))).re =
      ρ k * (inner ℂ (hVec k) (wVec k)).re := by rw [hstat k, inner_ofReal_smul_re]
  have h3 : (inner ℂ (wStar k) (M.toEuclideanLin (wStar k))).re =
      ρ k * (inner ℂ (hVec k) (wStar k)).re := by rw [hstat k, inner_ofReal_smul_re]
  linarith

/-- Completing-the-square identity for `qcqpLagrangian` around a stationary mode profile `wStar`. -/
theorem qcqpLagrangian_eq_min_add_quad {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (P_T ζ : ℝ) {wStar : Fin K → ModeVec N}
    (hstat : ∀ k : Fin K,
      (qcqpSystemMatrix ρ hVec ζ).toEuclideanLin (wStar k) = ((ρ k : ℝ) : ℂ) • hVec k)
    (wVec : Fin K → ModeVec N) :
    qcqpLagrangian ρ hVec P_T ζ wVec = qcqpLagrangian ρ hVec P_T ζ wStar +
      ∑ k : Fin K, (inner ℂ (wVec k - wStar k)
        ((qcqpSystemMatrix ρ hVec ζ).toEuclideanLin (wVec k - wStar k))).re := by
  have h := qcqpP5Objective_add_power_eq_min_add_quad ρ hVec ζ hstat wVec
  rw [qcqpLagrangian_def, qcqpLagrangian_def]; linarith

/-- KKT global optimality theorem for the vectorized convex QCQP: any stationary point `wStar`
with dual multiplier `0 ≤ ζ` satisfying complementary slackness globally minimizes
`qcqpP5Objective` over all power-feasible `wVec`. -/
theorem qcqpP5Objective_min_of_kkt {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) {P_T ζ : ℝ} (hζ : 0 ≤ ζ)
    {wStar : Fin K → ModeVec N}
    (hstat : ∀ k : Fin K,
      (qcqpSystemMatrix ρ hVec ζ).toEuclideanLin (wStar k) = ((ρ k : ℝ) : ℂ) • hVec k)
    (hcs : ζ * ((∑ k : Fin K, ‖wStar k‖ ^ 2) - P_T) = 0)
    {wVec : Fin K → ModeVec N} (hw : ∑ k : Fin K, ‖wVec k‖ ^ 2 ≤ P_T) :
    qcqpP5Objective ρ hVec wStar ≤ qcqpP5Objective ρ hVec wVec := by
  have hlag := qcqpLagrangian_eq_min_add_quad ρ hVec P_T ζ hstat wVec
  have hquad : 0 ≤ ∑ k : Fin K, (inner ℂ (wVec k - wStar k)
      ((qcqpSystemMatrix ρ hVec ζ).toEuclideanLin (wVec k - wStar k))).re :=
    Finset.sum_nonneg fun k _ ↦
      inner_toEuclideanLin_nonneg (posSemidef_qcqpSystemMatrix hρ hVec hζ) _
  have hpen : ζ * ((∑ k : Fin K, ‖wVec k‖ ^ 2) - P_T) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hζ (sub_nonpos.mpr hw)
  rw [qcqpLagrangian_def, qcqpLagrangian_def, hcs, add_zero] at hlag; linarith

/-- For `∀ j, 0 ≤ ρ j` and `0 < ζ`, the closed-form candidate `qcqpOptimalVec ρ hVec ζ` satisfies
the KKT stationarity equation `M w_k(ζ) = ρ_k h_k`. -/
theorem qcqpSystemMatrix_toEuclideanLin_qcqpOptimalVec {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) {ζ : ℝ} (hζ : 0 < ζ) (k : Fin K) :
    (qcqpSystemMatrix ρ hVec ζ).toEuclideanLin (qcqpOptimalVec ρ hVec ζ k) =
      ((ρ k : ℝ) : ℂ) • hVec k := by
  rw [qcqpOptimalVec_apply, map_smul,
    toEuclideanLin_mul_inv_self (posDef_qcqpSystemMatrix hρ hVec hζ)]

/-- When `0 < ζ` and `qcqpOptimalVec ρ hVec ζ` meets the power constraint with equality,
`qcqpOptimalVec ρ hVec ζ` is the unique global minimizer of `qcqpP5Objective` over the feasible
ball. -/
theorem qcqpOptimalVec_unique_min {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) {P_T ζ : ℝ} (hζ : 0 < ζ)
    (hpow : (∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ k‖ ^ 2) = P_T) :
    (∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ k‖ ^ 2 ≤ P_T) ∧
      (∀ wVec : Fin K → ModeVec N, (∑ k : Fin K, ‖wVec k‖ ^ 2 ≤ P_T) →
        qcqpP5Objective ρ hVec (qcqpOptimalVec ρ hVec ζ) ≤ qcqpP5Objective ρ hVec wVec) ∧
      (∀ wVec : Fin K → ModeVec N, (∑ k : Fin K, ‖wVec k‖ ^ 2 ≤ P_T) →
        wVec ≠ qcqpOptimalVec ρ hVec ζ →
          qcqpP5Objective ρ hVec (qcqpOptimalVec ρ hVec ζ) < qcqpP5Objective ρ hVec wVec) := by
  have hstat := qcqpSystemMatrix_toEuclideanLin_qcqpOptimalVec hρ hVec hζ
  have hcs : ζ * ((∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ k‖ ^ 2) - P_T) = 0 := by
    rw [hpow, sub_self, mul_zero]
  refine ⟨hpow.le, fun wVec hw ↦ qcqpP5Objective_min_of_kkt hρ hVec hζ.le hstat hcs hw, ?_⟩
  intro wVec hw hne
  have hlag := qcqpLagrangian_eq_min_add_quad ρ hVec P_T ζ hstat wVec
  rw [qcqpLagrangian_def, qcqpLagrangian_def, hcs, add_zero] at hlag
  have hex : ∃ k₀ : Fin K, wVec k₀ - qcqpOptimalVec ρ hVec ζ k₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext fun k ↦ sub_eq_zero.mp (hall k))
  rcases hex with ⟨k₀, hk₀⟩
  have hpd := posDef_qcqpSystemMatrix hρ hVec hζ
  have hquad_pos : 0 < ∑ k : Fin K, (inner ℂ (wVec k - qcqpOptimalVec ρ hVec ζ k)
      ((qcqpSystemMatrix ρ hVec ζ).toEuclideanLin (wVec k - qcqpOptimalVec ρ hVec ζ k))).re :=
    Finset.sum_pos' (fun k _ ↦ inner_toEuclideanLin_nonneg hpd.posSemidef _)
      ⟨k₀, Finset.mem_univ k₀, inner_toEuclideanLin_pos hpd hk₀⟩
  have hpen : ζ * ((∑ k : Fin K, ‖wVec k‖ ^ 2) - P_T) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hζ.le (sub_nonpos.mpr hw)
  linarith

/-! ### Existence of Global Minimizer and Optimal Lagrange Multiplier Properties -/

/-- Continuity of `qcqpP5Objective ρ hVec` on `Fin K → ModeVec N`. -/
theorem continuous_qcqpP5Objective {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) : Continuous (qcqpP5Objective ρ hVec) := by
  rw [funext fun wVec ↦ qcqpP5Objective_def ρ hVec wVec]
  refine continuous_sum_finset Finset.univ fun k _ ↦ continuous_const.mul (Continuous.sub ?_ ?_)
  · exact continuous_sum_finset Finset.univ fun j _ ↦
      (((innerSL ℂ (hVec k)).continuous.comp (continuous_apply j)).norm).pow 2
  · exact continuous_const.mul
      (Complex.continuous_re.comp ((innerSL ℂ (hVec k)).continuous.comp (continuous_apply k)))

/-- For any nonnegative power budget `0 ≤ P_T`, the vectorized QCQP admits a global minimizer on
the compact Euclidean power ball `{wVec | ∑_k ‖wVec k‖² ≤ P_T}`. -/
theorem exists_qcqpP5_minimizer {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) {P_T : ℝ} (hP : 0 ≤ P_T) :
    ∃ wOpt : Fin K → ModeVec N, (∑ k : Fin K, ‖wOpt k‖ ^ 2 ≤ P_T) ∧
      ∀ wVec : Fin K → ModeVec N, (∑ k : Fin K, ‖wVec k‖ ^ 2 ≤ P_T) →
        qcqpP5Objective ρ hVec wOpt ≤ qcqpP5Objective ρ hVec wVec := by
  let S : Set (Fin K → ModeVec N) := {wVec | ∑ k : Fin K, ‖wVec k‖ ^ 2 ≤ P_T}
  have hS_ne : S.Nonempty := ⟨0, by simp [S, hP]⟩
  have hS_closed : IsClosed S := isClosed_Iic.preimage
    (continuous_sum_finset Finset.univ fun k _ ↦ ((continuous_apply k).norm).pow 2)
  let B : Set (Fin K → ModeVec N) :=
    Set.univ.pi fun _ : Fin K ↦ Metric.closedBall (0 : ModeVec N) (Real.sqrt P_T)
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ModeVec N) (Real.sqrt P_T)
  have hSB : S ⊆ B := fun wVec hw k _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hk_sq : ‖wVec k‖ ^ 2 ≤ P_T :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖wVec j‖)) (Finset.mem_univ k)).trans hw
    simpa [Real.sqrt_sq (norm_nonneg (wVec k))] using Real.sqrt_le_sqrt hk_sq
  obtain ⟨wOpt, hwOpt_mem, hwOpt_min⟩ :=
    (IsCompact.of_isClosed_subset hB_compact hS_closed hSB).exists_isMinOn
      hS_ne (continuous_qcqpP5Objective ρ hVec).continuousOn
  exact ⟨wOpt, hwOpt_mem, fun wVec hw ↦ isMinOn_iff.mp hwOpt_min wVec hw⟩

/-- Optimal Lagrange multiplier defined as the infimum of positive multipliers satisfying the
total transmit power constraint `∑_k ‖w_k(ζ)‖² ≤ P_T`. -/
noncomputable def optimalMultiplier {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (P_T : ℝ) : ℝ :=
  sInf {ζ : ℝ | 0 < ζ ∧ ∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ k‖ ^ 2 ≤ P_T}

lemma optimalMultiplier_def {K : ℕ} {N : Fin 3 → ℕ}
    (ρ : Fin K → ℝ) (hVec : Fin K → ModeVec N) (P_T : ℝ) :
    optimalMultiplier ρ hVec P_T =
      sInf {ζ : ℝ | 0 < ζ ∧ ∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ k‖ ^ 2 ≤ P_T} := by rfl

private lemma norm_inv_qcqpSystemMatrix_apply_le {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) {ζ : ℝ} (hζ : 0 < ζ)
    (v : ModeVec N) : ‖((qcqpSystemMatrix ρ hVec ζ)⁻¹).toEuclideanLin v‖ ≤ ‖v‖ / ζ := by
  let u := ((qcqpSystemMatrix ρ hVec ζ)⁻¹).toEuclideanLin v
  by_cases hu : u = 0
  · simp [u, hu, div_nonneg (norm_nonneg v) hζ.le]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hMu : (qcqpSystemMatrix ρ hVec ζ).toEuclideanLin u = v :=
      toEuclideanLin_mul_inv_self (posDef_qcqpSystemMatrix hρ hVec hζ) v
    have hgram_nn : 0 ≤ (inner ℂ u ((qcqpGramMatrix ρ hVec).toEuclideanLin u)).re :=
      inner_toEuclideanLin_nonneg (posSemidef_qcqpGramMatrix hρ hVec) u
    have hlow : ζ * ‖u‖ ^ 2 ≤ (inner ℂ u v).re := by
      rw [← hMu, inner_qcqpSystemMatrix_re]; linarith
    have hcs : (inner ℂ u v).re ≤ ‖u‖ * ‖v‖ :=
      (Complex.re_le_norm (inner ℂ u v)).trans (norm_inner_le_norm u v)
    have hmul : (ζ * ‖u‖) * ‖u‖ ≤ ‖v‖ * ‖u‖ := by
      calc (ζ * ‖u‖) * ‖u‖ = ζ * ‖u‖ ^ 2 := by ring
        _ ≤ (inner ℂ u v).re := hlow
        _ ≤ ‖u‖ * ‖v‖ := hcs
        _ = ‖v‖ * ‖u‖ := mul_comm _ _
    exact (le_div_iff₀' hζ).mpr (le_of_mul_le_mul_right hmul hu_pos)

/-- Norm bound `‖w_k(ζ)‖ ≤ (ρ_k / ζ) ‖h_k‖` for `∀ j, 0 ≤ ρ j` and `0 < ζ`. -/
theorem norm_qcqpOptimalVec_le {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) {ζ : ℝ} (hζ : 0 < ζ) (k : Fin K) :
    ‖qcqpOptimalVec ρ hVec ζ k‖ ≤ (ρ k / ζ) * ‖hVec k‖ := by
  rw [qcqpOptimalVec_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hρ k)]
  calc ρ k * ‖((qcqpSystemMatrix ρ hVec ζ)⁻¹).toEuclideanLin (hVec k)‖
      ≤ ρ k * (‖hVec k‖ / ζ) :=
        mul_le_mul_of_nonneg_left (norm_inv_qcqpSystemMatrix_apply_le hρ hVec hζ (hVec k)) (hρ k)
    _ = (ρ k / ζ) * ‖hVec k‖ := by ring

/-- Inverse-square upper bound on total candidate mode power `∑_k ‖w_k(ζ)‖²` for `0 < ζ`. -/
theorem qcqpOptimalPower_le_div_sq {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) {ζ : ℝ} (hζ : 0 < ζ) :
    (∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ k‖ ^ 2) ≤
      (∑ k : Fin K, (ρ k * ‖hVec k‖) ^ 2) / ζ ^ 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk := norm_qcqpOptimalVec_le hρ hVec hζ k
  rw [show (ρ k / ζ) * ‖hVec k‖ = (ρ k * ‖hVec k‖) / ζ by ring] at hk
  calc ‖qcqpOptimalVec ρ hVec ζ k‖ ^ 2
      ≤ ((ρ k * ‖hVec k‖) / ζ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
    _ = (ρ k * ‖hVec k‖) ^ 2 / ζ ^ 2 := div_pow _ _ 2

/-- Total candidate mode power `∑_k ‖w_k(ζ)‖²` converges to `0` as `ζ → ∞`. -/
theorem tendsto_qcqpOptimalPower_zero {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) :
    Filter.Tendsto (fun ζ : ℝ ↦ ∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ k‖ ^ 2)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let C : ℝ := ∑ k : Fin K, (ρ k * ‖hVec k‖) ^ 2
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨max 1 (Real.sqrt ((C + 1) / ε)), fun ζ hζ ↦ ?_⟩
  have hζ_pos : 0 < ζ := zero_lt_one.trans_le ((le_max_left _ _).trans hζ)
  have hζ_sq : (C + 1) / ε ≤ ζ ^ 2 := by
    calc (C + 1) / ε = (Real.sqrt ((C + 1) / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ ζ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hζ) 2
  have hpow_nn : 0 ≤ ∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpow_nn]
  refine (qcqpOptimalPower_le_div_sq hρ hVec hζ_pos).trans_lt ?_
  rw [div_lt_iff₀ (sq_pos_of_pos hζ_pos)]
  linarith [(div_le_iff₀ hε).mp hζ_sq]

/-- For `0 < P_T` and `∀ j, 0 ≤ ρ j`, the set of positive feasible multipliers is nonempty and
bounded below by `0`, so `0 ≤ optimalMultiplier ρ hVec P_T`. -/
theorem exists_pos_qcqpOptimalPower_le_and_optimalMultiplier_nonneg {K : ℕ} {N : Fin 3 → ℕ}
    {ρ : Fin K → ℝ} (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N)
    {P_T : ℝ} (hP : 0 < P_T) :
    {ζ : ℝ | 0 < ζ ∧ ∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ k‖ ^ 2 ≤ P_T}.Nonempty ∧
      BddBelow {ζ : ℝ | 0 < ζ ∧ ∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ k‖ ^ 2 ≤ P_T} ∧
      0 ≤ optimalMultiplier ρ hVec P_T := by
  have hlim := (tendsto_qcqpOptimalPower_zero hρ hVec).eventually (ge_mem_nhds hP)
  rcases (hlim.and (Filter.eventually_gt_atTop (0 : ℝ))).exists with ⟨ζ, hle, hpos⟩
  refine ⟨⟨ζ, hpos, hle⟩, ⟨0, fun _ h ↦ h.1.le⟩, ?_⟩
  rw [optimalMultiplier_def]; exact Real.sInf_nonneg fun _ h ↦ h.1.le

private lemma resolvent_diff_identity {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) {ζ₁ ζ₂ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ₂ : 0 < ζ₂) (v : ModeVec N) :
    (qcqpSystemMatrix ρ hVec ζ₁).toEuclideanLin
        (((qcqpSystemMatrix ρ hVec ζ₁)⁻¹).toEuclideanLin v -
          ((qcqpSystemMatrix ρ hVec ζ₂)⁻¹).toEuclideanLin v) =
      ((ζ₂ - ζ₁ : ℝ) : ℂ) • ((qcqpSystemMatrix ρ hVec ζ₂)⁻¹).toEuclideanLin v := by
  let u₁ := ((qcqpSystemMatrix ρ hVec ζ₁)⁻¹).toEuclideanLin v
  let u₂ := ((qcqpSystemMatrix ρ hVec ζ₂)⁻¹).toEuclideanLin v
  have h1 : (qcqpSystemMatrix ρ hVec ζ₁).toEuclideanLin u₁ = v :=
    toEuclideanLin_mul_inv_self (posDef_qcqpSystemMatrix hρ hVec hζ₁) v
  have h2 : (qcqpSystemMatrix ρ hVec ζ₂).toEuclideanLin u₂ = v :=
    toEuclideanLin_mul_inv_self (posDef_qcqpSystemMatrix hρ hVec hζ₂) v
  have hmat : qcqpSystemMatrix ρ hVec ζ₂ =
      qcqpSystemMatrix ρ hVec ζ₁ + ((ζ₂ - ζ₁ : ℝ) : ℂ) • (1 : ModeMat N) := by
    ext p q; by_cases hpq : p = q <;> simp [qcqpSystemMatrix_def, hpq]
  rw [hmat, toEuclideanLin_add, toEuclideanLin_smul_left, toEuclideanLin_one] at h2
  rw [map_sub, h1]; exact (eq_sub_of_add_eq' h2).symm

private lemma norm_sq_resolvent_antitone {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) {ζ₁ ζ₂ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ₁₂ : ζ₁ ≤ ζ₂) (v : ModeVec N) :
    ‖((qcqpSystemMatrix ρ hVec ζ₂)⁻¹).toEuclideanLin v‖ ^ 2 ≤
      ‖((qcqpSystemMatrix ρ hVec ζ₁)⁻¹).toEuclideanLin v‖ ^ 2 ∧
      (ζ₁ < ζ₂ → ((qcqpSystemMatrix ρ hVec ζ₂)⁻¹).toEuclideanLin v ≠ 0 →
        ‖((qcqpSystemMatrix ρ hVec ζ₂)⁻¹).toEuclideanLin v‖ ^ 2 <
          ‖((qcqpSystemMatrix ρ hVec ζ₁)⁻¹).toEuclideanLin v‖ ^ 2) := by
  let u₁ := ((qcqpSystemMatrix ρ hVec ζ₁)⁻¹).toEuclideanLin v
  let u₂ := ((qcqpSystemMatrix ρ hVec ζ₂)⁻¹).toEuclideanLin v
  let d := u₁ - u₂
  have hζ₂ : 0 < ζ₂ := hζ₁.trans_le hζ₁₂
  rcases eq_or_lt_of_le hζ₁₂ with rfl | hlt
  · exact ⟨le_rfl, fun h _ ↦ absurd rfl h.ne⟩
  · have hδ : 0 < ζ₂ - ζ₁ := sub_pos.mpr hlt
    have hres : (qcqpSystemMatrix ρ hVec ζ₁).toEuclideanLin d = ((ζ₂ - ζ₁ : ℝ) : ℂ) • u₂ :=
      resolvent_diff_identity hρ hVec hζ₁ hζ₂ v
    have hpd := posDef_qcqpSystemMatrix hρ hVec hζ₁
    have hre_prod : (ζ₂ - ζ₁) * (inner ℂ d u₂).re =
        (inner ℂ d ((qcqpSystemMatrix ρ hVec ζ₁).toEuclideanLin d)).re := by
      have h := congrArg Complex.re (congrArg (inner ℂ d) hres)
      rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at h
      exact h.symm
    have hre_nn : 0 ≤ (inner ℂ d u₂).re :=
      nonneg_of_mul_nonneg_right (hre_prod ▸ inner_toEuclideanLin_nonneg hpd.posSemidef d) hδ
    have hre_symm : (inner ℂ u₂ d).re = (inner ℂ d u₂).re := by
      rw [← inner_conj_symm d u₂, Complex.conj_re]
    have hnorm_eq : ‖u₁‖ ^ 2 = ‖u₂‖ ^ 2 + 2 * (inner ℂ d u₂).re + ‖d‖ ^ 2 := by
      rw [show u₁ = u₂ + d by simp [d], norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, hre_symm]
    refine ⟨by linarith [sq_nonneg ‖d‖], fun _ hu₂_ne ↦ ?_⟩
    have hd_ne : d ≠ 0 := fun hd0 ↦ by
      rw [hd0, map_zero] at hres
      exact hu₂_ne ((smul_eq_zero.mp hres.symm).resolve_left
        (Complex.ofReal_ne_zero.mpr hδ.ne'))
    linarith [pow_pos (norm_pos_iff.mpr hd_ne) 2]

/-- Total candidate mode power `ζ ↦ ∑_k ‖w_k(ζ)‖²` is antitone on `(0, ∞)`. -/
theorem qcqpOptimalPower_antitone {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) {ζ₁ ζ₂ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ₁₂ : ζ₁ ≤ ζ₂) :
    (∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ₂ k‖ ^ 2) ≤
      ∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ₁ k‖ ^ 2 := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [qcqpOptimalVec_apply, qcqpOptimalVec_apply, norm_smul, norm_smul, Complex.norm_real,
     mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (norm_sq_resolvent_antitone hρ hVec hζ₁ hζ₁₂ (hVec k)).1 (sq_nonneg _)

/-- Lipschitz-resolvent continuity of `ζ ↦ qcqpOptimalVec ρ hVec ζ k` on `(0, ∞)`. -/
theorem continuousOn_qcqpOptimalVec {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) (k : Fin K) :
    ContinuousOn (fun ζ : ℝ ↦ qcqpOptimalVec ρ hVec ζ k) (Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]; intro ζ₀ hζ₀ ε hε; change 0 < ζ₀ at hζ₀
  let C : ℝ := ρ k * ‖hVec k‖
  have hC_nn : 0 ≤ C := mul_nonneg (hρ k) (norm_nonneg _)
  let δ : ℝ := min (ζ₀ / 2) ((ε * (ζ₀ * (ζ₀ / 2))) / (C + 1))
  refine ⟨δ, lt_min (half_pos hζ₀) (by positivity), fun ζ _ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hζ_ge : ζ₀ / 2 ≤ ζ := by linarith [(abs_lt.mp (hdist.trans_le (min_le_left _ _))).1]
  have hζ_pos : 0 < ζ := (half_pos hζ₀).trans_le hζ_ge
  let d := ((qcqpSystemMatrix ρ hVec ζ)⁻¹).toEuclideanLin (hVec k) -
    ((qcqpSystemMatrix ρ hVec ζ₀)⁻¹).toEuclideanLin (hVec k)
  have hd_eq : d = ((qcqpSystemMatrix ρ hVec ζ)⁻¹).toEuclideanLin
      (((ζ₀ - ζ : ℝ) : ℂ) • ((qcqpSystemMatrix ρ hVec ζ₀)⁻¹).toEuclideanLin (hVec k)) := by
    rw [← resolvent_diff_identity hρ hVec hζ_pos hζ₀ (hVec k),
      toEuclideanLin_inv_mul_self (posDef_qcqpSystemMatrix hρ hVec hζ_pos)]
  have hd_norm : ‖d‖ ≤ |ζ - ζ₀| * ‖hVec k‖ / (ζ₀ * (ζ₀ / 2)) := by
    have h1 := norm_inv_qcqpSystemMatrix_apply_le hρ hVec hζ_pos
      (((ζ₀ - ζ : ℝ) : ℂ) • ((qcqpSystemMatrix ρ hVec ζ₀)⁻¹).toEuclideanLin (hVec k))
    rw [← hd_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h1
    have h2 := norm_inv_qcqpSystemMatrix_apply_le hρ hVec hζ₀ (hVec k)
    have h3 : ‖d‖ ≤ (|ζ - ζ₀| * ‖hVec k‖) / (ζ₀ * ζ) := by
      calc ‖d‖ ≤ (|ζ - ζ₀| * (‖hVec k‖ / ζ₀)) / ζ :=
            h1.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) hζ_pos.le)
        _ = (|ζ - ζ₀| * ‖hVec k‖) / (ζ₀ * ζ) := by ring
    exact h3.trans (div_le_div_of_nonneg_left (by positivity)
      (mul_pos hζ₀ (half_pos hζ₀)) (mul_le_mul_of_nonneg_left hζ_ge hζ₀.le))
  rw [dist_eq_norm, qcqpOptimalVec_apply, qcqpOptimalVec_apply, ← smul_sub, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (hρ k)]
  have hbound : ρ k * ‖d‖ ≤ (C * |ζ - ζ₀|) / (ζ₀ * (ζ₀ / 2)) := by
    calc ρ k * ‖d‖ ≤ ρ k * (|ζ - ζ₀| * ‖hVec k‖ / (ζ₀ * (ζ₀ / 2))) :=
          mul_le_mul_of_nonneg_left hd_norm (hρ k)
      _ = (C * |ζ - ζ₀|) / (ζ₀ * (ζ₀ / 2)) := by simp [C]; ring
  have hlt_delta : |ζ - ζ₀| < (ε * (ζ₀ * (ζ₀ / 2))) / (C + 1) := hdist.trans_le (min_le_right _ _)
  have hC1_pos : 0 < C + 1 := by linarith
  refine hbound.trans_lt ?_
  rw [div_lt_iff₀ (mul_pos hζ₀ (half_pos hζ₀))]
  have h1 : C * |ζ - ζ₀| ≤ (C + 1) * |ζ - ζ₀| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith [(lt_div_iff₀' hC1_pos).mp hlt_delta]

/-- In the active-power regime (`0 < P_T` and `∃ ζ₀ > 0, P_T ≤ ∑_k ‖w_k(ζ₀)‖²`), the minimum
multiplier `optimalMultiplier ρ hVec P_T` is strictly positive and achieves exact power equality
`∑_k ‖w_k(ζ_opt)‖² = P_T`. -/
theorem optimalMultiplier_pos_and_eq_power {K : ℕ} {N : Fin 3 → ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ j : Fin K, 0 ≤ ρ j) (hVec : Fin K → ModeVec N) {P_T : ℝ} (hP : 0 < P_T)
    (hact : ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ P_T ≤ ∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ₀ k‖ ^ 2) :
    0 < optimalMultiplier ρ hVec P_T ∧
      (∑ k : Fin K, ‖qcqpOptimalVec ρ hVec (optimalMultiplier ρ hVec P_T) k‖ ^ 2) = P_T := by
  let f : ℝ → ℝ := fun ζ ↦ ∑ k : Fin K, ‖qcqpOptimalVec ρ hVec ζ k‖ ^ 2
  let S : Set ℝ := {ζ : ℝ | 0 < ζ ∧ f ζ ≤ P_T}
  obtain ⟨hS_ne, hS_bdd, _⟩ :=
    exists_pos_qcqpOptimalPower_le_and_optimalMultiplier_nonneg hρ hVec hP
  rcases hact with ⟨ζ₀, hζ₀_pos, hζ₀_ge⟩
  have hlb : ∀ ζ ∈ S, ζ₀ ≤ ζ := fun ζ ⟨hζ_pos, hζ_le⟩ ↦ by
    by_contra hlt; push Not at hlt
    have hfζ₀_pos : 0 < f ζ₀ := hP.trans_le hζ₀_ge
    have hex_k : ∃ k₀ : Fin K, 0 < ‖qcqpOptimalVec ρ hVec ζ₀ k₀‖ ^ 2 := by
      by_contra hall; push Not at hall
      linarith [show f ζ₀ ≤ 0 from Finset.sum_nonpos fun k _ ↦ hall k]
    rcases hex_k with ⟨k₀, hk₀_pos⟩
    have hk₀_ne : qcqpOptimalVec ρ hVec ζ₀ k₀ ≠ 0 := fun h0 ↦ by rw [h0] at hk₀_pos; simp at hk₀_pos
    have hρk₀_pos : 0 < ρ k₀ :=
      lt_of_le_of_ne (hρ k₀) (Ne.symm fun h0 ↦ hk₀_ne (by simp [qcqpOptimalVec_apply, h0]))
    have hu₂_ne : ((qcqpSystemMatrix ρ hVec ζ₀)⁻¹).toEuclideanLin (hVec k₀) ≠ 0 :=
      fun h0 ↦ hk₀_ne (by simp [qcqpOptimalVec_apply, h0])
    have hstrict_k₀ : ‖qcqpOptimalVec ρ hVec ζ₀ k₀‖ ^ 2 < ‖qcqpOptimalVec ρ hVec ζ k₀‖ ^ 2 := by
      rw [qcqpOptimalVec_apply, qcqpOptimalVec_apply, norm_smul, norm_smul, Complex.norm_real,
        mul_pow, mul_pow]
      exact mul_lt_mul_of_pos_left
        ((norm_sq_resolvent_antitone hρ hVec hζ_pos hlt.le (hVec k₀)).2 hlt hu₂_ne)
        (pow_pos (abs_pos.mpr hρk₀_pos.ne') 2)
    have hstrict_sum : f ζ₀ < f ζ := Finset.sum_lt_sum
      (fun k _ ↦ by
        rw [qcqpOptimalVec_apply, qcqpOptimalVec_apply, norm_smul, norm_smul,
          Complex.norm_real, mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left
          (norm_sq_resolvent_antitone hρ hVec hζ_pos hlt.le (hVec k)).1 (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, hstrict_k₀⟩
    linarith
  let ζStar := optimalMultiplier ρ hVec P_T
  have hζStar_eq : ζStar = sInf S := rfl
  have hζStar_pos : 0 < ζStar := hζ₀_pos.trans_le (hζStar_eq ▸ le_csInf hS_ne hlb)
  have hf_cont : ContinuousAt f ζStar :=
    (continuousOn_sum_finset Finset.univ fun k _ ↦
      ((continuousOn_qcqpOptimalVec hρ hVec k).norm).pow 2).continuousAt
      (isOpen_Ioi.mem_nhds hζStar_pos)
  refine ⟨hζStar_pos, le_antisymm ?_ ?_⟩
  · by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont (f ζStar - P_T) (sub_pos.mpr hgt)
    obtain ⟨ζ, hζS, hζ_lt⟩ :=
      exists_lt_of_csInf_lt hS_ne (hζStar_eq ▸ lt_add_of_pos_right ζStar hδ_pos)
    have hζ_ge : ζStar ≤ ζ := hζStar_eq ▸ csInf_le hS_bdd hζS
    have hdist : dist ζ ζStar < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hζ_ge)]; linarith
    linarith [hζS.2, (abs_lt.mp (Real.dist_eq (f ζ) (f ζStar) ▸ hδ hdist)).1]
  · by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont (P_T - f ζStar) (sub_pos.mpr hlt)
    let η := min (δ / 2) (ζStar / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos hζStar_pos)
    let ζ₁ := ζStar - η
    have hζ₁_pos : 0 < ζ₁ := by linarith [show η ≤ ζStar / 2 from min_le_right _ _]
    have hdist : dist ζ₁ ζStar < δ := by
      rw [Real.dist_eq, show |ζ₁ - ζStar| = η by
        simp only [ζ₁, sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]]
      linarith [show η ≤ δ / 2 from min_le_left _ _]
    have hζ₁S : ζ₁ ∈ S :=
      ⟨hζ₁_pos, by linarith [(abs_lt.mp (Real.dist_eq (f ζ₁) (f ζStar) ▸ hδ hdist)).2]⟩
    have hle : ζStar ≤ ζStar - η := hζStar_eq ▸ csInf_le hS_bdd hζ₁S
    linarith

/-! ### Alternating BCD Pattern Update and Monotonic Sum-Rate Convergence -/

/-- Optimal stacked mode profile selected on the Euclidean power ball `{wVec | ∑_k ‖wVec k‖² ≤ P_T}`
for fixed weights `ρ` and combiners `ψ` (returning `0` when `P_T < 0`). -/
noncomputable def bcdOptimalModeVec {K : ℕ} (c L : Space3) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (P_T : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec) : Fin K → ModeVec N :=
  if hP : 0 ≤ P_T then
    Classical.choose
      (exists_qcqpP5_minimizer ρ (fun k ↦ packModeVec N (effectiveWavenumberVec c L G ψ k)) hP)
  else 0

lemma bcdOptimalModeVec_def {K : ℕ} (c L : Space3) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (P_T : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec) :
    bcdOptimalModeVec c L G N P_T ρ ψ =
      if hP : 0 ≤ P_T then
        Classical.choose
          (exists_qcqpP5_minimizer ρ (fun k ↦ packModeVec N (effectiveWavenumberVec c L G ψ k)) hP)
      else 0 := by rfl

/-- Finite-mode CAP-MIMO pattern update reconstructing `θ_k(s)` from `bcdOptimalModeVec`. -/
noncomputable def bcdPatternUpdate {K : ℕ} (c L : Space3) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (P_T : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec)
    (k : Fin K) (s : Space3) : FieldVec :=
  reconstructPattern L N (unpackModeVec N (bcdOptimalModeVec c L G N P_T ρ ψ k)) s

lemma bcdPatternUpdate_def {K : ℕ} (c L : Space3) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (P_T : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec) :
    bcdPatternUpdate c L G N P_T ρ ψ = fun k s ↦
      reconstructPattern L N (unpackModeVec N (bcdOptimalModeVec c L G N P_T ρ ψ k)) s := by rfl

@[simp]
lemma bcdPatternUpdate_apply {K : ℕ} (c L : Space3) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (P_T : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec) (k : Fin K) (s : Space3) :
    bcdPatternUpdate c L G N P_T ρ ψ k s =
      reconstructPattern L N (unpackModeVec N (bcdOptimalModeVec c L G N P_T ρ ψ k)) s := by rfl

private lemma bcdOptimalModeVec_spec {K : ℕ} (c L : Space3) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) {P_T : ℝ} (hP : 0 ≤ P_T) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec) :
    (∑ k : Fin K, ‖bcdOptimalModeVec c L G N P_T ρ ψ k‖ ^ 2 ≤ P_T) ∧
      ∀ wVec : Fin K → ModeVec N, (∑ k : Fin K, ‖wVec k‖ ^ 2 ≤ P_T) →
        qcqpP5Objective ρ (fun k ↦ packModeVec N (effectiveWavenumberVec c L G ψ k))
            (bcdOptimalModeVec c L G N P_T ρ ψ) ≤
          qcqpP5Objective ρ (fun k ↦ packModeVec N (effectiveWavenumberVec c L G ψ k)) wVec := by
  have heq : bcdOptimalModeVec c L G N P_T ρ ψ =
      Classical.choose (exists_qcqpP5_minimizer ρ
        (fun k ↦ packModeVec N (effectiveWavenumberVec c L G ψ k)) hP) := by
    simp [bcdOptimalModeVec, hP]
  rw [heq]
  exact Classical.choose_spec
    (exists_qcqpP5_minimizer ρ (fun k ↦ packModeVec N (effectiveWavenumberVec c L G ψ k)) hP)

/-- Power feasibility and WMMSE monotonicity of `bcdPatternUpdate` over any power-feasible
finite-mode pattern `fun k ↦ reconstructPattern L N (w_curr k)`. -/
theorem wmmseObjective_le_bcdPatternUpdate {K : ℕ} {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) (σ : ℝ) {G : Fin K → Space3 → ChannelMat}
    (hG : ∀ (k : Fin K) (p q : Fin 3), Integrable (fun s ↦ G k s p q) (apertureMeasure c L))
    (N : Fin 3 → ℕ) (P_T : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec)
    {w_curr : Fin K → (Fin 3 → ℤ) → FieldVec}
    (hfeas : IsPowerFeasible (apertureMeasure c L) P_T
      (fun k ↦ reconstructPattern L N (w_curr k))) :
    IsPowerFeasible (apertureMeasure c L) P_T (bcdPatternUpdate c L G N P_T ρ ψ) ∧
      wmmseObjective (apertureMeasure c L) σ G ρ ψ (fun k ↦ reconstructPattern L N (w_curr k)) ≤
        wmmseObjective (apertureMeasure c L) σ G ρ ψ (bcdPatternUpdate c L G N P_T ρ ψ) := by
  have hw_pow : (∑ k : Fin K, ∑ n ∈ wavenumberBox N, ‖w_curr k n‖ ^ 2) ≤ P_T :=
    (isPowerFeasible_reconstructPattern_iff hL P_T N w_curr).mp hfeas
  have hP : 0 ≤ P_T :=
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hw_pow
  obtain ⟨hopt_pow, hopt_min⟩ := bcdOptimalModeVec_spec c L G N hP ρ ψ
  have hfeas_next : IsPowerFeasible (apertureMeasure c L) P_T
      (bcdPatternUpdate c L G N P_T ρ ψ) := by
    rw [bcdPatternUpdate_def, isPowerFeasible_reconstructPattern_iff hL P_T N]
    simpa only [sum_norm_sq_unpackModeVec] using hopt_pow
  refine ⟨hfeas_next, ?_⟩
  rw [wmmseObjective_le_iff_sum_patternSubproblemTerm_le, bcdPatternUpdate_def,
    sum_patternSubproblemTerm_reconstructPattern hG N ρ ψ,
    sum_patternSubproblemTerm_reconstructPattern hG N ρ ψ,
    discreteP4Objective_eq_qcqpP5Objective, discreteP4Objective_eq_qcqpP5Objective,
    show (fun k ↦ packModeVec N (unpackModeVec N (bcdOptimalModeVec c L G N P_T ρ ψ k))) =
      bcdOptimalModeVec c L G N P_T ρ ψ from funext fun _ ↦ packModeVec_unpackModeVec N _]
  refine hopt_min (fun k ↦ packModeVec N (w_curr k)) ?_
  simpa only [norm_sq_packModeVec] using hw_pow

/-- Full three-step alternating monotonicity chain across one iteration of the pattern design
scheme: updating `ρ` to `optimalWeight`, `ψ` to `optimalCombiner`, and `θ` to `bcdPatternUpdate`
monotonically increases `wmmseObjective` at every substep while preserving power feasibility. -/
theorem bcd_iteration_monotone_chain {K : ℕ} {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {σ : ℝ} (hσ : σ ≠ 0) {G : Fin K → Space3 → ChannelMat}
    (hG : ∀ (k : Fin K) (p q : Fin 3), Integrable (fun s ↦ G k s p q) (apertureMeasure c L))
    (N : Fin 3 → ℕ) (P_T : ℝ) {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k)
    (ψ : Fin K → FieldVec) {w_curr : Fin K → (Fin 3 → ℤ) → FieldVec}
    (hfeas : IsPowerFeasible (apertureMeasure c L) P_T
      (fun k ↦ reconstructPattern L N (w_curr k))) :
    let μ := apertureMeasure c L
    let θ_curr := fun k ↦ reconstructPattern L N (w_curr k)
    let ρ_next := optimalWeight μ σ G θ_curr ψ
    let ψ_next := optimalCombiner μ σ G θ_curr
    let θ_next := bcdPatternUpdate c L G N P_T ρ_next ψ_next
    (∀ k : Fin K, 0 < ρ_next k) ∧ IsPowerFeasible μ P_T θ_next ∧
      wmmseObjective μ σ G ρ ψ θ_curr ≤ wmmseObjective μ σ G ρ_next ψ θ_curr ∧
      wmmseObjective μ σ G ρ_next ψ θ_curr ≤ wmmseObjective μ σ G ρ_next ψ_next θ_curr ∧
      wmmseObjective μ σ G ρ_next ψ_next θ_curr ≤ wmmseObjective μ σ G ρ_next ψ_next θ_next := by
  dsimp only
  let μ := apertureMeasure c L
  let θ_curr := fun k ↦ reconstructPattern L N (w_curr k)
  let ρ_next := optimalWeight μ σ G θ_curr ψ
  let ψ_next := optimalCombiner μ σ G θ_curr
  have hρ_next : ∀ k : Fin K, 0 < ρ_next k := fun k ↦ optimalWeight_pos μ hσ G θ_curr ψ k
  obtain ⟨hfeas_next, ha⟩ := wmmseObjective_le_bcdPatternUpdate hL σ hG N P_T ρ_next ψ_next hfeas
  exact ⟨hρ_next, hfeas_next, wmmseObjective_le_optimalWeight μ hσ G hρ ψ θ_curr,
    wmmseObjective_le_optimalCombiner μ hσ G hρ_next ψ θ_curr, ha⟩

/-- One complete WMMSE block-coordinate descent mode update step: given current mode coefficients
`w_curr`, compute `θ_curr = reconstructPattern L N w_curr`, update `ψ` to `optimalCombiner`,
update `ρ` to `optimalWeight`, and unpack the globally optimal mode update. -/
noncomputable def bcdStep {K : ℕ} (c L : Space3) (σ : ℝ) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (P_T : ℝ) (w_curr : Fin K → (Fin 3 → ℤ) → FieldVec) :
    Fin K → (Fin 3 → ℤ) → FieldVec :=
  let μ := apertureMeasure c L
  let θ_curr := fun k ↦ reconstructPattern L N (w_curr k)
  let ψ_next := optimalCombiner μ σ G θ_curr
  let ρ_next := optimalWeight μ σ G θ_curr ψ_next
  fun k ↦ unpackModeVec N (bcdOptimalModeVec c L G N P_T ρ_next ψ_next k)

lemma bcdStep_def {K : ℕ} (c L : Space3) (σ : ℝ) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (P_T : ℝ) (w_curr : Fin K → (Fin 3 → ℤ) → FieldVec) :
    bcdStep c L σ G N P_T w_curr =
      let μ := apertureMeasure c L
      let θ_curr := fun k ↦ reconstructPattern L N (w_curr k)
      let ψ_next := optimalCombiner μ σ G θ_curr
      let ρ_next := optimalWeight μ σ G θ_curr ψ_next
      fun k ↦ unpackModeVec N (bcdOptimalModeVec c L G N P_T ρ_next ψ_next k) := by rfl

/-- Sequence of finite-mode CAP-MIMO pattern profiles generated by iterating `bcdStep` from initial
mode coefficients `w₀`. -/
noncomputable def bcdIter {K : ℕ} (c L : Space3) (σ : ℝ) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (P_T : ℝ) (w₀ : Fin K → (Fin 3 → ℤ) → FieldVec) (t : ℕ) :
    Fin K → Space3 → FieldVec :=
  fun k ↦ reconstructPattern L N (((bcdStep c L σ G N P_T)^[t] w₀) k)

@[simp]
lemma bcdIter_zero {K : ℕ} (c L : Space3) (σ : ℝ) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (P_T : ℝ) (w₀ : Fin K → (Fin 3 → ℤ) → FieldVec) :
    bcdIter c L σ G N P_T w₀ 0 = fun k ↦ reconstructPattern L N (w₀ k) := by rfl

lemma bcdIter_succ {K : ℕ} (c L : Space3) (σ : ℝ) (G : Fin K → Space3 → ChannelMat)
    (N : Fin 3 → ℕ) (P_T : ℝ) (w₀ : Fin K → (Fin 3 → ℤ) → FieldVec) (t : ℕ) :
    bcdIter c L σ G N P_T w₀ (t + 1) =
      let μ := apertureMeasure c L
      let θ_t := bcdIter c L σ G N P_T w₀ t
      let ψ_next := optimalCombiner μ σ G θ_t
      let ρ_next := optimalWeight μ σ G θ_t ψ_next
      bcdPatternUpdate c L G N P_T ρ_next ψ_next := by
  funext k s
  dsimp only [bcdIter, bcdPatternUpdate]
  rw [Function.iterate_succ_apply']
  rfl

/-- Every iterate `bcdIter c L σ G N P_T w₀ t` is power-feasible and monotonically nondecreasing in
achievable sum-rate `sumRate`. -/
theorem sumRate_bcdIter_monotone {K : ℕ} {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {σ : ℝ} (hσ : σ ≠ 0) {G : Fin K → Space3 → ChannelMat}
    (hG : ∀ (k : Fin K) (p q : Fin 3), Integrable (fun s ↦ G k s p q) (apertureMeasure c L))
    (N : Fin 3 → ℕ) (P_T : ℝ) {w₀ : Fin K → (Fin 3 → ℤ) → FieldVec}
    (hfeas₀ : IsPowerFeasible (apertureMeasure c L) P_T (fun k ↦ reconstructPattern L N (w₀ k))) :
    (∀ t : ℕ, IsPowerFeasible (apertureMeasure c L) P_T (bcdIter c L σ G N P_T w₀ t)) ∧
      Monotone (fun t : ℕ ↦ sumRate (apertureMeasure c L) σ G (bcdIter c L σ G N P_T w₀ t)) := by
  let μ := apertureMeasure c L
  have hfeas : ∀ t : ℕ, IsPowerFeasible μ P_T (bcdIter c L σ G N P_T w₀ t) := fun t ↦ by
    induction t with
    | zero => exact hfeas₀
    | succ t ih =>
        rw [bcdIter_succ]
        exact (wmmseObjective_le_bcdPatternUpdate hL σ hG N P_T _ _ ih).1
  refine ⟨hfeas, monotone_nat_of_le_succ fun t ↦ ?_⟩
  let θ_t := bcdIter c L σ G N P_T w₀ t
  let ψ_next := optimalCombiner μ σ G θ_t
  let ρ_next := optimalWeight μ σ G θ_t ψ_next
  have hρ_next : ∀ k : Fin K, 0 < ρ_next k := fun k ↦ optimalWeight_pos μ hσ G θ_t ψ_next k
  have hwmmse := (wmmseObjective_le_bcdPatternUpdate hL σ hG N P_T ρ_next ψ_next (hfeas t)).2
  rw [bcdIter_succ]
  calc sumRate μ σ G θ_t
      = wmmseObjective μ σ G ρ_next ψ_next θ_t :=
        (wmmseObjective_optimal_eq_sumRate μ hσ G θ_t).symm
    _ ≤ wmmseObjective μ σ G ρ_next ψ_next (bcdPatternUpdate c L G N P_T ρ_next ψ_next) := hwmmse
    _ ≤ sumRate μ σ G (bcdPatternUpdate c L G N P_T ρ_next ψ_next) :=
        wmmseObjective_le_sumRate μ hσ G hρ_next ψ_next _

/-- Aggregate spatial Frobenius channel gain `∑_k ∑_{p,q} ∫ ‖G_k(s)_{p,q}‖² dμ(s)`. -/
noncomputable def channelGainBound {K : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) : ℝ :=
  ∑ k : Fin K, ∑ p : Fin 3, ∑ q : Fin 3, ∫ s, ‖G k s p q‖ ^ 2 ∂μ

lemma channelGainBound_def {K : ℕ} (μ : Measure Space3) (G : Fin K → Space3 → ChannelMat) :
    channelGainBound μ G = ∑ k : Fin K, ∑ p : Fin 3, ∑ q : Fin 3, ∫ s, ‖G k s p q‖ ^ 2 ∂μ := by rfl

private lemma integral_fieldVec_apply {μ : Measure Space3} {F : Space3 → FieldVec}
    (hF : Integrable F μ) (p : Fin 3) : (∫ s, F s ∂μ) p = ∫ s, F s p ∂μ :=
  ((EuclideanSpace.proj (𝕜 := ℂ) p : FieldVec →L[ℂ] ℂ).integral_comp_comm hF).symm

private lemma norm_integral_mul_sq_le {μ : Measure Space3} {f g : Space3 → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ s, f s * g s ∂μ‖ ^ 2 ≤ (∫ s, ‖f s‖ ^ 2 ∂μ) * (∫ s, ‖g s‖ ^ 2 ∂μ) := by
  have hfc : MemLp (fun s ↦ conj (f s)) 2 μ :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf
  let uf : Lp ℂ 2 μ := hfc.toLp fun s ↦ conj (f s)
  let vg : Lp ℂ 2 μ := hg.toLp g
  have hinner : inner ℂ uf vg = ∫ s, f s * g s ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hfc, MemLp.coeFn_toLp hg] with s hu hv
    rw [RCLike.inner_apply, hu, hv, conj_conj, mul_comm]
  have hnorm_sq : ∀ (h : Space3 → ℂ) (hh : MemLp h 2 μ), ‖hh.toLp h‖ ^ 2 = ∫ s, ‖h s‖ ^ 2 ∂μ :=
    fun h hh ↦ by
      let w := hh.toLp h
      have hre : ‖w‖ ^ 2 = (inner ℂ w w).re := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
      rw [hre, L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner w w)]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hh] with s hs
      change (inner ℂ (w s) (w s)).re = ‖h s‖ ^ 2
      rw [hs, RCLike.inner_apply, mul_conj]; norm_cast; exact Complex.normSq_eq_norm_sq (h s)
  have huf_sq : ‖uf‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ := by
    rw [hnorm_sq _ hfc]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hcs := norm_inner_le_norm (𝕜 := ℂ) uf vg
  rw [hinner] at hcs
  calc ‖∫ s, f s * g s ∂μ‖ ^ 2
      ≤ (‖uf‖ * ‖vg‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = ‖uf‖ ^ 2 * ‖vg‖ ^ 2 := mul_pow _ _ 2
    _ = (∫ s, ‖f s‖ ^ 2 ∂μ) * (∫ s, ‖g s‖ ^ 2 ∂μ) := by rw [huf_sq, hnorm_sq g hg]

/-- Uniform upper bound `sumRate μ σ G θ ≤ K log₂(1 + C_G P_T / σ²)` for every power-feasible
pattern profile `θ` against square-integrable channel matrices `G`. -/
theorem sumRate_le_channelGainBound {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (P_T : ℝ) {G : Fin K → Space3 → ChannelMat}
    (hG : ∀ (k : Fin K) (p q : Fin 3), MemLp (fun s ↦ G k s p q) 2 μ)
    {θ : Fin K → Space3 → FieldVec} (hfeas : IsPowerFeasible μ P_T θ) :
    sumRate μ σ G θ ≤ (K : ℝ) * Real.logb 2 (1 + channelGainBound μ G * P_T / σ ^ 2) := by
  obtain ⟨hθ_lp, hpow_tot⟩ := (isPowerFeasible_iff μ P_T θ).mp hfeas
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hCG_nn : 0 ≤ channelGainBound μ G := by
    rw [channelGainBound_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  refine (sumRate_le_interferenceFree μ hσ G θ).trans ?_
  rw [← show (∑ _k : Fin K, Real.logb 2 (1 + channelGainBound μ G * P_T / σ ^ 2)) =
      (K : ℝ) * Real.logb 2 (1 + channelGainBound μ G * P_T / σ ^ 2) by simp]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hθ_coord : ∀ q : Fin 3, MemLp (fun s ↦ θ k s q) 2 μ :=
    fun q ↦ (EuclideanSpace.proj (𝕜 := ℂ) q : FieldVec →L[ℂ] ℂ).comp_memLp' (hθ_lp k)
  have hint_prod : ∀ p q : Fin 3, Integrable (fun s ↦ G k s p q * θ k s q) μ :=
    fun p q ↦ (hG k p q).integrable_mul (hθ_coord q)
  have hint_mat : Integrable (fun s ↦ matAct (G k s) (θ k s)) μ := by
    rw [show (fun s ↦ matAct (G k s) (θ k s)) = fun s ↦ ∑ p : Fin 3,
      (∑ q : Fin 3, G k s p q * θ k s q) • EuclideanSpace.single p (1 : ℂ) by
      funext s; ext p; simp [matAct_def, Matrix.mulVec, dotProduct, Pi.single_apply]]
    exact integrable_finsetSum Finset.univ fun p _ ↦
      (integrable_finsetSum Finset.univ fun q _ ↦ hint_prod p q).smul_const _
  have hα_coord : ∀ p : Fin 3, ‖desiredChannel μ G θ k p‖ ^ 2 ≤
      (∑ q : Fin 3, ∫ s, ‖G k s p q‖ ^ 2 ∂μ) * userPower μ (θ k) := fun p ↦ by
    have hp_eq : desiredChannel μ G θ k p = ∑ q : Fin 3, ∫ s, G k s p q * θ k s q ∂μ := by
      rw [desiredChannel_def, effectiveChannel_def, integral_fieldVec_apply hint_mat p,
        show (fun s ↦ (matAct (G k s) (θ k s)) p) = fun s ↦ ∑ q : Fin 3, G k s p q * θ k s q by
          funext s; simp [matAct_def, Matrix.mulVec, dotProduct],
        integral_finsetSum Finset.univ fun q _ ↦ hint_prod p q]
    have hpow_eq : (∑ q : Fin 3, ∫ s, ‖θ k s q‖ ^ 2 ∂μ) = userPower μ (θ k) := by
      have hint_q : ∀ q : Fin 3, Integrable (fun s ↦ ‖θ k s q‖ ^ 2) μ := fun q ↦ by
        simpa using (hθ_coord q).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      rw [← integral_finsetSum Finset.univ fun q _ ↦ hint_q q, userPower_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦
        (PiLp.norm_sq_eq_of_L2 _ (θ k s)).symm)
    let a : Fin 3 → ℝ := fun q ↦ Real.sqrt (∫ s, ‖G k s p q‖ ^ 2 ∂μ)
    let b : Fin 3 → ℝ := fun q ↦ Real.sqrt (∫ s, ‖θ k s q‖ ^ 2 ∂μ)
    have hterm_le : ∀ q : Fin 3, ‖∫ s, G k s p q * θ k s q ∂μ‖ ≤ a q * b q := fun q ↦ by
      have hsq := norm_integral_mul_sq_le (hG k p q) (hθ_coord q)
      rw [← show (a q * b q) ^ 2 = (∫ s, ‖G k s p q‖ ^ 2 ∂μ) * (∫ s, ‖θ k s q‖ ^ 2 ∂μ) by
        simp [a, b, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]] at hsq
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
    have hnorm_sum : ‖desiredChannel μ G θ k p‖ ≤ ∑ q : Fin 3, a q * b q := by
      rw [hp_eq]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ hterm_le q)
    have hcs3 : (∑ q : Fin 3, a q * b q) ^ 2 ≤ (∑ q : Fin 3, a q ^ 2) * (∑ q : Fin 3, b q ^ 2) := by
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
        sq_nonneg (a 1 * b 2 - a 2 * b 1)]
    have ha_sum : (∑ q : Fin 3, a q ^ 2) = ∑ q : Fin 3, ∫ s, ‖G k s p q‖ ^ 2 ∂μ :=
      Finset.sum_congr rfl fun q _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    have hb_sum : (∑ q : Fin 3, b q ^ 2) = userPower μ (θ k) := by
      rw [← hpow_eq]
      exact Finset.sum_congr rfl fun q _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    calc ‖desiredChannel μ G θ k p‖ ^ 2
        ≤ (∑ q : Fin 3, a q * b q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
      _ ≤ (∑ q : Fin 3, a q ^ 2) * (∑ q : Fin 3, b q ^ 2) := hcs3
      _ = (∑ q : Fin 3, ∫ s, ‖G k s p q‖ ^ 2 ∂μ) * userPower μ (θ k) := by rw [ha_sum, hb_sum]
  have hα_sq : ‖desiredChannel μ G θ k‖ ^ 2 ≤ channelGainBound μ G * P_T := by
    rw [PiLp.norm_sq_eq_of_L2]
    have h1 : (∑ p : Fin 3, ‖desiredChannel μ G θ k p‖ ^ 2) ≤
        (∑ p : Fin 3, ∑ q : Fin 3, ∫ s, ‖G k s p q‖ ^ 2 ∂μ) * userPower μ (θ k) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun p _ ↦ hα_coord p
    have hGk_le : (∑ p : Fin 3, ∑ q : Fin 3, ∫ s, ‖G k s p q‖ ^ 2 ∂μ) ≤ channelGainBound μ G := by
      rw [channelGainBound_def]
      exact Finset.single_le_sum
        (f := fun j : Fin K ↦ ∑ p : Fin 3, ∑ q : Fin 3, ∫ s, ‖G j s p q‖ ^ 2 ∂μ)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hpow_le : userPower μ (θ k) ≤ P_T := by
      refine (?_ : userPower μ (θ k) ≤ transmitPower μ θ).trans hpow_tot
      rw [userPower_def, transmitPower_def]
      exact Finset.single_le_sum (f := fun j : Fin K ↦ ∫ s, ‖θ j s‖ ^ 2 ∂μ)
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hpow_nn : 0 ≤ userPower μ (θ k) := by
      rw [userPower_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
    exact h1.trans (mul_le_mul hGk_le hpow_le hpow_nn hCG_nn)
  exact Real.logb_le_logb_of_le one_lt_two
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) hσ2_pos.le))
    (add_le_add_right (div_le_div_of_nonneg_right hα_sq hσ2_pos.le) 1)

/-- Convergence of the achievable sum-rate sequence generated by `bcdIter` from any power-feasible
initial finite-mode pattern profile. -/
theorem exists_tendsto_sumRate_bcdIter {K : ℕ} {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {σ : ℝ} (hσ : σ ≠ 0) {G : Fin K → Space3 → ChannelMat}
    (hG : ∀ (k : Fin K) (p q : Fin 3), MemLp (fun s ↦ G k s p q) 2 (apertureMeasure c L))
    (N : Fin 3 → ℕ) (P_T : ℝ) {w₀ : Fin K → (Fin 3 → ℤ) → FieldVec}
    (hfeas₀ : IsPowerFeasible (apertureMeasure c L) P_T (fun k ↦ reconstructPattern L N (w₀ k))) :
    ∃ R_lim : ℝ, Filter.Tendsto
      (fun t : ℕ ↦ sumRate (apertureMeasure c L) σ G (bcdIter c L σ G N P_T w₀ t))
      Filter.atTop (nhds R_lim) := by
  let μ := apertureMeasure c L
  have hG_int : ∀ (k : Fin K) (p q : Fin 3), Integrable (fun s ↦ G k s p q) μ :=
    fun k p q ↦ (hG k p q).integrable one_le_two
  obtain ⟨hfeas, hmono⟩ := sumRate_bcdIter_monotone hL hσ hG_int N P_T hfeas₀
  have hbdd : BddAbove (Set.range fun t : ℕ ↦ sumRate μ σ G (bcdIter c L σ G N P_T w₀ t)) :=
    ⟨(K : ℝ) * Real.logb 2 (1 + channelGainBound μ G * P_T / σ ^ 2),
      by rintro _ ⟨t, rfl⟩; exact sumRate_le_channelGainBound μ hσ P_T hG (hfeas t)⟩
  exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩

end

end Papers.arxiv_2111_08630
