module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Mohammad Pirani, Themistoklis Charalambous, "Consensus-Based Distributed Estimation in
   the Presence of Heterogeneous, Time-Invariant Delays", arXiv:2104.00394 (v2),
   https://arxiv.org/abs/2104.00394. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00394.DelayStability
public import Papers.arxiv_2104_00394.StructuralObservability

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import Mathlib.Analysis.Matrix.Normed

/-!
# Closed-Loop Estimator Bridges and Four-Sensor Directed-Cycle Non-Vacuity Witness

This module bridges the estimator closed-loop matrices `closedLoopDelayMatrix` and
`delayFreeClosedLoopMatrix` from `DistributedEstimator` to the companion-matrix stability criteria
of `DelayStability`, and formalizes the four-sensor directed-cycle non-vacuity witness (`N = 4`,
`n = 6`, `ρ(A) = 26 / 25 > 1`) from Section IV of `arXiv:2104.00394v2`:

1. **Closed-loop estimator matrix bridges**:
   - Exact algebraic identifications `closedLoopDelayMatrix_eq_delayClosedLoopCompanion` and
     `delayFreeClosedLoopMatrix_eq_delayFreeClosedLoop`.
   - Bridged `closedLoopDelayMatrix` stability theorems for uniform link delays
     (`isSchurStable_closedLoopDelayMatrix_of_uniform_iff`,
     `spectralRadius_closedLoopDelayMatrix_of_uniform`), heterogeneous `ℓ_∞` small-gain bounds
     (`isSchurStable_closedLoopDelayMatrix_of_sum_linfty_opNorm_lt_one`), heterogeneous LMI
     Lyapunov small-gain bounds (`isSchurStable_closedLoopDelayMatrix_of_lyapunov_sum_lt_one`),
     and sensor-level Perron-majorant bounds
     (`isSchurStable_closedLoopDelayMatrix_of_perronRoot_majorant_lt_one`).
2. **Four-sensor self-damped directed-cycle witness (`N = 4`, `n = 6`, `ρ(A) = 26 / 25`)**:
   explicit rational matrices `cycleFourMatrix`, `plantSixMatrix`, `sensorFourMatrix`,
   block-diagonal innovation gain `G_cycle` and feedback gain `K_cycle`, heterogeneous link delays
   `cycleDelay`, and positive Perron weight `cycleWeight = ![100, 125, 155, 192]`, proving
   irreducibility and row-stochasticity of `P`, invertibility and instability (`ρ(A) = 26 / 25 > 1`)
   of `A`, global observability (`IsGloballyObservablePlant`) without local or in-neighborhood
   observability (`not_isObservable_plantSixMatrix_local`,
   `not_isObservable_plantSixMatrix_inNeighborhood`), and Schur stability of both the delay-free
   and heterogeneous-delay closed-loop estimators
   (`isSchurStable_delayFreeClosedLoopMatrix_cycle_witness`,
   `isSchurStable_closedLoopDelayMatrix_cycle_witness`).

## Main declarations

* `Papers.arxiv_2104_00394.closedLoopDelayMatrix_eq_delayClosedLoopCompanion`,
  `Papers.arxiv_2104_00394.delayFreeClosedLoopMatrix_eq_delayFreeClosedLoop`,
  `Papers.arxiv_2104_00394.isSchurStable_closedLoopDelayMatrix_of_uniform_iff`,
  `Papers.arxiv_2104_00394.spectralRadius_closedLoopDelayMatrix_of_uniform`,
  `Papers.arxiv_2104_00394.isSchurStable_closedLoopDelayMatrix_of_sum_linfty_opNorm_lt_one`,
  `Papers.arxiv_2104_00394.isSchurStable_closedLoopDelayMatrix_of_lyapunov_sum_lt_one`,
  `Papers.arxiv_2104_00394.isSchurStable_closedLoopDelayMatrix_of_perronRoot_majorant_lt_one`.
* `Papers.arxiv_2104_00394.cycleFourMatrix`, `Papers.arxiv_2104_00394.plantSixMatrix`,
  `Papers.arxiv_2104_00394.sensorFourMatrix`, `Papers.arxiv_2104_00394.G_cycle`,
  `Papers.arxiv_2104_00394.K_cycle`, `Papers.arxiv_2104_00394.cycleDelay`,
  `Papers.arxiv_2104_00394.not_isObservable_plantSixMatrix_inNeighborhood`,
  `Papers.arxiv_2104_00394.isSchurStable_delayFreeClosedLoopMatrix_cycle_witness`,
  `Papers.arxiv_2104_00394.isSchurStable_closedLoopDelayMatrix_cycle_witness`.

## Source correspondence

Corresponds to `dist_delay12.tex` (`arXiv:2104.00394v2`):
* Section II.A, Assumption 1, Remark 1:
  `isGloballyObservablePlant_plantSixMatrix_sensorFourMatrix`,
  `not_isObservable_plantSixMatrix_local`,
  `not_isObservable_plantSixMatrix_inNeighborhood`.
* Section III.B, Theorem 1 (`\label{thm_tau*}`, `\eqref{eq_tau*}`):
  `closedLoopDelayMatrix_eq_delayClosedLoopCompanion`,
  `delayFreeClosedLoopMatrix_eq_delayFreeClosedLoop`,
  `isSchurStable_closedLoopDelayMatrix_of_uniform_iff`,
  `spectralRadius_closedLoopDelayMatrix_of_uniform`,
  `isSchurStable_closedLoopDelayMatrix_of_sum_linfty_opNorm_lt_one`,
  `isSchurStable_closedLoopDelayMatrix_of_lyapunov_sum_lt_one`,
  `isSchurStable_closedLoopDelayMatrix_of_perronRoot_majorant_lt_one`.
* Section IV: `cycleFourMatrix`, `plantSixMatrix`, `sensorFourMatrix`,
  `G_cycle`, `K_cycle`, `cycleDelay`, `cycleWeight`,
  `isSchurStable_delayFreeClosedLoopMatrix_cycle_witness`,
  `isSchurStable_closedLoopDelayMatrix_cycle_witness`.
-/

@[expose] public section

open Filter Polynomial
open scoped Kronecker Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2104_00394

/-! ### 1. Bridges Between `closedLoopDelayMatrix` and `delayClosedLoopCompanion` -/

section ClosedLoopBridges

/-- Exact identification of `closedLoopDelayMatrix` with `delayClosedLoopCompanion` at
innovation gain `G = K * obsDiagGram C`. -/
theorem closedLoopDelayMatrix_eq_delayClosedLoopCompanion {N n : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ) (K : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    closedLoopDelayMatrix P A C K τ τBar =
      delayClosedLoopCompanion P A (K * obsDiagGram C) τ τBar := by
  rw [closedLoopDelayMatrix_eq_blockCompanion, delayClosedLoopCompanion_def]

/-- Exact identification of `delayFreeClosedLoopMatrix` with `delayFreeClosedLoop` at
innovation gain `G = K * obsDiagGram C`. -/
theorem delayFreeClosedLoopMatrix_eq_delayFreeClosedLoop {N n : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ) (K : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    delayFreeClosedLoopMatrix P A C K = delayFreeClosedLoop P A (K * obsDiagGram C) := by
  rw [delayFreeClosedLoopMatrix_def, delayFreeClosedLoop_def, Matrix.sub_mul, Matrix.one_mul]

/-- Under uniform link delays `∀ i j, τ i j = τBar`, `closedLoopDelayMatrix P A C K τ τBar` is
Schur stable if and only if `delayFreeClosedLoopMatrix P (A ^ (τBar + 1)) C K` is Schur stable. -/
theorem isSchurStable_closedLoopDelayMatrix_of_uniform_iff {N n : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ) (K : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : ∀ i j, τ i j = τBar) :
    (closedLoopDelayMatrix P A C K τ τBar).IsSchurStable ↔
      (delayFreeClosedLoopMatrix P (A ^ (τBar + 1)) C K).IsSchurStable := by
  rw [closedLoopDelayMatrix_eq_delayClosedLoopCompanion,
    isSchurStable_delayClosedLoopCompanion_of_uniform_iff P A (K * obsDiagGram C) hτ,
    ← delayFreeClosedLoop_def, ← delayFreeClosedLoopMatrix_eq_delayFreeClosedLoop]

/-- Under uniform link delays `∀ i j, τ i j = τBar` with `0 < N` and `0 < n`, the real spectral
radius of `closedLoopDelayMatrix P A C K τ τBar` equals
`ρ(delayFreeClosedLoopMatrix P (A ^ (τBar + 1)) C K) ^ (1 / (τBar + 1))`. -/
theorem spectralRadius_closedLoopDelayMatrix_of_uniform {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ) (K : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : ∀ i j, τ i j = τBar) :
    realSpectralRadius (closedLoopDelayMatrix P A C K τ τBar) =
      realSpectralRadius (delayFreeClosedLoopMatrix P (A ^ (τBar + 1)) C K) ^
        ((1 : ℝ) / ((τBar : ℝ) + 1)) := by
  rw [closedLoopDelayMatrix_eq_delayClosedLoopCompanion,
    spectralRadius_delayClosedLoopCompanion_of_uniform hN hn P A (K * obsDiagGram C) hτ,
    ← delayFreeClosedLoop_def, ← delayFreeClosedLoopMatrix_eq_delayFreeClosedLoop]

/-- Heterogeneous-delay `ℓ_∞` row operator-norm small-gain stability criterion for
`closedLoopDelayMatrix`. -/
theorem isSchurStable_closedLoopDelayMatrix_of_sum_linfty_opNorm_lt_one {N n τBar : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ) (K : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ)
    (hsum : ∑ r : Fin (τBar + 1),
      linftyRowNorm
        ((1 - K * obsDiagGram C) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))) < 1) :
    (closedLoopDelayMatrix P A C K τ τBar).IsSchurStable := by
  rw [closedLoopDelayMatrix_eq_delayClosedLoopCompanion]
  exact isSchurStable_delayClosedLoopCompanion_of_sum_linfty_opNorm_lt_one
    P A (K * obsDiagGram C) τ hsum

/-- Heterogeneous-delay LMI Lyapunov small-gain stability criterion for `closedLoopDelayMatrix`. -/
theorem isSchurStable_closedLoopDelayMatrix_of_lyapunov_sum_lt_one {N n τBar : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ) (K : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ)
    (X : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (hX : X.PosDef)
    (c : Fin (τBar + 1) → ℝ) (hc_nonneg : ∀ r, 0 ≤ c r)
    (hLMI : ∀ r : Fin (τBar + 1),
      let M := (1 - K * obsDiagGram C) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))
      (c r ^ 2 • X - Mᵀ * X * M).PosSemidef)
    (hsum : ∑ r, c r < 1) :
    (closedLoopDelayMatrix P A C K τ τBar).IsSchurStable := by
  rw [closedLoopDelayMatrix_eq_delayClosedLoopCompanion]
  exact isSchurStable_delayClosedLoopCompanion_of_lyapunov_sum_lt_one
    P A (K * obsDiagGram C) τ X hX c hc_nonneg hLMI hsum

/-- Heterogeneous-delay sensor-level Perron-majorant stability criterion for
`closedLoopDelayMatrix` with block-diagonal feedback gain `gainDiagMatrix K_blocks`. -/
theorem isSchurStable_closedLoopDelayMatrix_of_perronRoot_majorant_lt_one
    {N n τBar : ℕ} (hN : 0 < N) (hn : 0 < n)
    (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.IsEntrywiseNonneg)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ)
    (K_blocks : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ)
    (ψ : (Fin n → ℝ) → ℝ)
    (hψ_nonneg : ∀ z, 0 ≤ ψ z)
    (hψ_eq_zero : ∀ z, ψ z = 0 → z = 0)
    (hψ_smul : ∀ (a : ℝ) (z : Fin n → ℝ), ψ (a • z) = |a| * ψ z)
    (hψ_add : ∀ z₁ z₂, ψ (z₁ + z₂) ≤ ψ z₁ + ψ z₂)
    (β : Fin (τBar + 1) → Fin N → ℝ) (hβ_nonneg : ∀ r i, 0 ≤ β r i)
    (hβ : ∀ r i z,
      ψ (((1 - K_blocks i * ((sensorRow C i)ᵀ * sensorRow C i)) * (A ^ (r.val + 1))) *ᵥ z) ≤
        β r i * ψ z)
    (hρ : realSpectralRadius (sensorMajorantMatrix P τ β) < 1) :
    (closedLoopDelayMatrix P A C (gainDiagMatrix K_blocks) τ τBar).IsSchurStable := by
  rw [closedLoopDelayMatrix_eq_delayClosedLoopCompanion]
  have hG_eq : gainDiagMatrix K_blocks * obsDiagGram C =
      blockDiagMatrix fun i ↦ K_blocks i * ((sensorRow C i)ᵀ * sensorRow C i) := by
    rw [gainDiagMatrix_def, obsDiagGram_eq_blockDiagMatrix, blockDiagMatrix_mul_blockDiagMatrix]
  refine isSchurStable_delayClosedLoopCompanion_of_perronRoot_majorant_lt_one
    hN hn P hP A (gainDiagMatrix K_blocks * obsDiagGram C)
    (fun i ↦ K_blocks i * ((sensorRow C i)ᵀ * sensorRow C i))
    (fun i₁ j₁ i₂ j₂ ↦ ?_) τ ψ hψ_nonneg hψ_eq_zero hψ_smul hψ_add β hβ_nonneg hβ hρ
  rw [hG_eq]
  by_cases hi : i₁ = i₂
  · subst hi
    simp
  · simp [hi]

end ClosedLoopBridges

/-! ### 2. Non-Vacuity Witness on a Four-Sensor Self-Damped Cycle -/

section CycleWitness

private lemma le_spectralRadius_complex_cycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ M) ↦ (‖z‖₊ : ℝ≥0∞)) μ hμ

/-- Four-sensor self-damped directed cycle consensus matrix `P` with diagonal weight `3 / 4` and
directed cycle weight `1 / 4` along `0 → 1 → 2 → 3 → 0`. -/
noncomputable def cycleFourMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 3 / 4
    else if i.val = (j.val + 1) % 4 then 1 / 4
    else 0

theorem cycleFourMatrix_def :
    cycleFourMatrix =
      Matrix.of fun i j ↦
        if i = j then 3 / 4
        else if i.val = (j.val + 1) % 4 then 1 / 4
        else 0 :=
  rfl

@[simp, grind =]
theorem cycleFourMatrix_apply (i j : Fin 4) :
    cycleFourMatrix i j =
      if i = j then 3 / 4
      else if i.val = (j.val + 1) % 4 then 1 / 4
      else 0 :=
  rfl

/-- `cycleFourMatrix` is entrywise nonnegative. -/
theorem cycleFourMatrix_isEntrywiseNonneg : cycleFourMatrix.IsEntrywiseNonneg := by
  intro i j
  fin_cases i
  all_goals fin_cases j
  all_goals norm_num

/-- `cycleFourMatrix` is row-stochastic. -/
theorem cycleFourMatrix_mem_rowStochastic :
    cycleFourMatrix ∈ Matrix.rowStochastic ℝ (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨cycleFourMatrix_isEntrywiseNonneg, fun i ↦ ?_⟩
  fin_cases i
  all_goals norm_num [Fin.sum_univ_four]

/-- `cycleFourMatrix` is irreducible (strongly connected directed 4-cycle). -/
theorem cycleFourMatrix_isIrreducible : cycleFourMatrix.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess cycleFourMatrix_isEntrywiseNonneg]
  let step : Fin 4 → Fin 4 := fun j ↦ ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  have hstep : ∀ j : Fin 4, Matrix.HasAccess cycleFourMatrix (step j) j := fun j ↦
    Matrix.hasAccess_of_pos (by
      fin_cases j
      all_goals norm_num [step])
  have hstep2 : ∀ j : Fin 4, Matrix.HasAccess cycleFourMatrix (step (step j)) j := fun j ↦
    (hstep (step j)).trans cycleFourMatrix_isEntrywiseNonneg (hstep j)
  have hstep3 : ∀ j : Fin 4, Matrix.HasAccess cycleFourMatrix (step (step (step j))) j := fun j ↦
    (hstep (step (step j))).trans cycleFourMatrix_isEntrywiseNonneg (hstep2 j)
  have hstep4 : ∀ j : Fin 4,
      Matrix.HasAccess cycleFourMatrix (step (step (step (step j)))) j := fun j ↦
    (hstep (step (step (step j)))).trans cycleFourMatrix_isEntrywiseNonneg (hstep3 j)
  intro i j
  have hcases : i = step j ∨ i = step (step j) ∨ i = step (step (step j)) ∨
      i = step (step (step (step j))) := by
    fin_cases i
    all_goals fin_cases j
    all_goals decide
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hstep j
  · exact hstep2 j
  · exact hstep3 j
  · exact hstep4 j

/-- Six-state unstable block-diagonal plant matrix `A` with four irreducible components and
spectral radius `26 / 25 = 1.04`. -/
noncomputable def plantSixMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![1 / 2, 27 / 50, 0, 0, 0, 0],
    ![27 / 50, 1 / 2, 0, 0, 0, 0],
    ![0, 0, 1 / 2, 1 / 4, 0, 0],
    ![0, 0, 1 / 4, 1 / 2, 0, 0],
    ![0, 0, 0, 0, 1 / 2, 0],
    ![0, 0, 0, 0, 0, 1 / 3]]

theorem plantSixMatrix_def :
    plantSixMatrix =
      Matrix.of ![![1 / 2, 27 / 50, 0, 0, 0, 0],
        ![27 / 50, 1 / 2, 0, 0, 0, 0],
        ![0, 0, 1 / 2, 1 / 4, 0, 0],
        ![0, 0, 1 / 4, 1 / 2, 0, 0],
        ![0, 0, 0, 0, 1 / 2, 0],
        ![0, 0, 0, 0, 0, 1 / 3]] :=
  rfl

/-- `plantSixMatrix` is entrywise nonnegative. -/
theorem plantSixMatrix_isEntrywiseNonneg : plantSixMatrix.IsEntrywiseNonneg := by
  intro i j
  fin_cases i
  all_goals fin_cases j
  all_goals norm_num [plantSixMatrix]

/-- `plantSixMatrix` has invertible determinant (`det A ≠ 0`). -/
theorem isUnit_det_plantSixMatrix : IsUnit plantSixMatrix.det := by
  let invA : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of ![![-(625 / 52), 675 / 52, 0, 0, 0, 0],
      ![675 / 52, -(625 / 52), 0, 0, 0, 0],
      ![0, 0, 8 / 3, -(4 / 3), 0, 0],
      ![0, 0, -(4 / 3), 8 / 3, 0, 0],
      ![0, 0, 0, 0, 2, 0],
      ![0, 0, 0, 0, 0, 3]]
  have hmul : plantSixMatrix * invA = 1 := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [plantSixMatrix, invA, Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply]
  exact Matrix.isUnit_det_of_right_inverse hmul

theorem plantSixMatrix_det_ne_zero : plantSixMatrix.det ≠ 0 :=
  isUnit_det_plantSixMatrix.ne_zero

/-- The real spectral radius of `plantSixMatrix` equals `26 / 25` (and hence exceeds `1`). -/
theorem spectralRadius_plantSixMatrix_eq :
    realSpectralRadius plantSixMatrix = 26 / 25 := by
  let v₀ : Fin 6 → ℂ := ![1, 1, 0, 0, 0, 0]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simpa [v₀] using congrFun h 0
  have heig : (plantSixMatrix.map Complex.ofRealHom) *ᵥ v₀ = (26 / 25 : ℂ) • v₀ := by
    ext i
    fin_cases i
    all_goals simp [plantSixMatrix, v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    all_goals norm_num
  have hmem : (26 / 25 : ℂ) ∈ spectrum ℂ (plantSixMatrix.map Complex.ofRealHom) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v₀, hv₀_ne, heig⟩
  have hlow : (26 / 25 : ℝ) ≤ realSpectralRadius plantSixMatrix := by
    have h1 := le_spectralRadius_complex_cycle hmem
    rw [← ofReal_realSpectralRadius_eq] at h1
    have hnorm : (‖(26 / 25 : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal (26 / 25) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      have hcast : ((26 / 25 : ℝ) : ℂ) = (26 / 25 : ℂ) := by norm_num
      rw [← hcast, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    exact (ENNReal.ofReal_le_ofReal_iff (realSpectralRadius_nonneg plantSixMatrix)).mp (hnorm ▸ h1)
  have hnorm_le : linftyRowNorm plantSixMatrix ≤ 26 / 25 := by
    rw [linftyRowNorm_eq_sup'_rowSum]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    all_goals simp [plantSixMatrix, Fin.sum_univ_six]
    all_goals norm_num
  have hhigh : realSpectralRadius plantSixMatrix ≤ 26 / 25 :=
    (realSpectralRadius_le_linftyRowNorm plantSixMatrix).trans hnorm_le
  exact le_antisymm hhigh hlow

theorem one_lt_spectralRadius_plantSixMatrix :
    1 < realSpectralRadius plantSixMatrix := by
  rw [spectralRadius_plantSixMatrix_eq]
  norm_num

/-- Four-sensor single-output measurement matrix `C` measuring states `0, 2, 4, 5` (one state
from each of the four irreducible blocks of `plantSixMatrix`). -/
def sensorFourMatrix : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of ![![1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1]]

theorem sensorFourMatrix_def :
    sensorFourMatrix =
      Matrix.of ![![1, 0, 0, 0, 0, 0],
        ![0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, 1, 0],
        ![0, 0, 0, 0, 0, 1]] :=
  rfl

/-- The global pair `(plantSixMatrix, sensorFourMatrix)` is observable. -/
theorem isObservable_plantSixMatrix_sensorFourMatrix :
    Matrix.IsObservable plantSixMatrix sensorFourMatrix := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  simp only [pow_zero, Matrix.mul_one] at h0
  simp only [pow_one, ← Matrix.mulVec_mulVec] at h1
  have hx0 : x 0 = 0 := by
    have := congrFun h0 0
    simpa [sensorFourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using this
  have hx2 : x 2 = 0 := by
    have := congrFun h0 1
    simpa [sensorFourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using this
  have hx4 : x 4 = 0 := by
    have := congrFun h0 2
    simpa [sensorFourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using this
  have hx5 : x 5 = 0 := by
    have := congrFun h0 3
    simpa [sensorFourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using this
  have hx1 : x 1 = 0 := by
    have h10 := congrFun h1 0
    norm_num [sensorFourMatrix, plantSixMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six] at h10
    linarith
  have hx3 : x 3 = 0 := by
    have h11 := congrFun h1 1
    norm_num [sensorFourMatrix, plantSixMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six] at h11
    linarith
  ext j
  fin_cases j
  all_goals simp [hx0, hx1, hx2, hx3, hx4, hx5]

/-- `(plantSixMatrix, sensorFourMatrix)` satisfies Assumption 1 (`IsGloballyObservablePlant`). -/
theorem isGloballyObservablePlant_plantSixMatrix_sensorFourMatrix :
    IsGloballyObservablePlant plantSixMatrix sensorFourMatrix :=
  ⟨isUnit_det_plantSixMatrix, isObservable_plantSixMatrix_sensorFourMatrix⟩

private lemma not_isObservable_row_of_eigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin 1) (Fin n) ℝ) (v : Fin n → ℝ) (hv : v ≠ 0) (lam : ℝ)
    (hAv : A *ᵥ v = lam • v) (hGv : (G *ᵥ v) 0 = 0) :
    ¬ Matrix.IsObservable A G := by
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = lam ^ k • v := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, Matrix.one_mulVec, pow_zero, one_smul]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, ← pow_succ]
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro hobs
  refine hv (hobs v fun k ↦ ?_)
  rw [← Matrix.mulVec_mulVec, hpow k, Matrix.mulVec_smul]
  ext z
  fin_cases z
  simp [hGv]

/-- No individual sensor row `(plantSixMatrix, C_i)` is locally observable. -/
theorem not_isObservable_plantSixMatrix_local :
    ∀ i : Fin 4,
      ¬ Matrix.IsObservable plantSixMatrix
        (Matrix.of fun (_ : Fin 1) j ↦ sensorFourMatrix i j) := by
  have he4 : plantSixMatrix *ᵥ Pi.single 4 (1 : ℝ) = (1 / 2 : ℝ) • Pi.single 4 (1 : ℝ) := by
    ext j
    fin_cases j
    all_goals
      norm_num [plantSixMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pi.single_apply]
  have he5 : plantSixMatrix *ᵥ Pi.single 5 (1 : ℝ) = (1 / 3 : ℝ) • Pi.single 5 (1 : ℝ) := by
    ext j
    fin_cases j
    all_goals
      norm_num [plantSixMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pi.single_apply]
  have hv4 : (Pi.single 4 (1 : ℝ) : Fin 6 → ℝ) ≠ 0 := by simp
  have hv5 : (Pi.single 5 (1 : ℝ) : Fin 6 → ℝ) ≠ 0 := by simp
  intro i
  fin_cases i
  · exact not_isObservable_row_of_eigenvector plantSixMatrix _ _ hv5 (1 / 3) he5
      (by simp [sensorFourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six])
  · exact not_isObservable_row_of_eigenvector plantSixMatrix _ _ hv5 (1 / 3) he5
      (by simp [sensorFourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six])
  · exact not_isObservable_row_of_eigenvector plantSixMatrix _ _ hv5 (1 / 3) he5
      (by simp [sensorFourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six])
  · exact not_isObservable_row_of_eigenvector plantSixMatrix _ _ hv4 (1 / 2) he4
      (by simp [sensorFourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six])

/-- On the four-sensor cycle network, no aggregated in-neighborhood measurement row
`(plantSixMatrix, ∑_{j ∈ N_i} C_j)` is observable either (Remark 1). -/
theorem not_isObservable_plantSixMatrix_inNeighborhood :
    ∀ i : Fin 4,
      ¬ Matrix.IsObservable plantSixMatrix
        (inNeighborhoodSensorSum (influenceDigraph cycleFourMatrix) sensorFourMatrix i) := by
  classical
  have he4 : plantSixMatrix *ᵥ Pi.single 4 (1 : ℝ) = (1 / 2 : ℝ) • Pi.single 4 (1 : ℝ) := by
    ext j
    fin_cases j
    all_goals
      norm_num [plantSixMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pi.single_apply]
  have he5 : plantSixMatrix *ᵥ Pi.single 5 (1 : ℝ) = (1 / 3 : ℝ) • Pi.single 5 (1 : ℝ) := by
    ext j
    fin_cases j
    all_goals
      norm_num [plantSixMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pi.single_apply]
  let v23 : Fin 6 → ℝ := ![0, 0, 1, 1, 0, 0]
  have hv23 : v23 ≠ 0 := fun h ↦ by simpa [v23] using congrFun h 2
  have he23 : plantSixMatrix *ᵥ v23 = (3 / 4 : ℝ) • v23 := by
    ext j
    fin_cases j
    all_goals norm_num [plantSixMatrix, v23, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have hv4 : (Pi.single 4 (1 : ℝ) : Fin 6 → ℝ) ≠ 0 := by simp
  have hv5 : (Pi.single 5 (1 : ℝ) : Fin 6 → ℝ) ≠ 0 := by simp
  intro i
  fin_cases i
  · refine not_isObservable_row_of_eigenvector plantSixMatrix _ _ hv4 (1 / 2) he4 ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_four,
      inNeighborhoodSensorSum_apply, influenceDigraph_adj, cycleFourMatrix_apply,
      sensorFourMatrix]
  · refine not_isObservable_row_of_eigenvector plantSixMatrix _ _ hv5 (1 / 3) he5 ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_four,
      inNeighborhoodSensorSum_apply, influenceDigraph_adj, cycleFourMatrix_apply,
      sensorFourMatrix]
  · refine not_isObservable_row_of_eigenvector plantSixMatrix _ _ hv5 (1 / 3) he5 ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_four,
      inNeighborhoodSensorSum_apply, influenceDigraph_adj, cycleFourMatrix_apply,
      sensorFourMatrix]
  · refine not_isObservable_row_of_eigenvector plantSixMatrix _ _ hv23 (3 / 4) he23 ?_
    simp [v23, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_four,
      inNeighborhoodSensorSum_apply, influenceDigraph_adj, cycleFourMatrix_apply,
      sensorFourMatrix]

/-- Per-sensor column gain vectors `K_0, K_1, K_2, K_3` for the four-sensor cycle. -/
def cycleGainVec : Fin 4 → Fin 6 → ℝ
  | 0 => ![1, 1, 0, 0, 0, 0]
  | 1 => ![0, 0, 1, 0, 0, 0]
  | 2 => ![0, 0, 0, 0, 1, 0]
  | 3 => ![0, 0, 0, 0, 0, 1]

/-- Local `6 × 6` innovation gain block `G_i i = K_i C_i` at sensor `i`. -/
def G_cycle_block (i : Fin 4) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.vecMulVec (cycleGainVec i) (sensorFourMatrix i)

/-- Sensor-block-diagonal `24 × 24` innovation gain matrix `G_cycle` on `Fin 4 × Fin 6`. -/
def G_cycle : Matrix (Fin 4 × Fin 6) (Fin 4 × Fin 6) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then G_cycle_block p.1 p.2 q.2 else 0

theorem G_cycle_def :
    G_cycle = Matrix.of fun p q ↦ if p.1 = q.1 then G_cycle_block p.1 p.2 q.2 else 0 :=
  rfl

@[simp, grind =]
theorem G_cycle_apply (i₁ : Fin 4) (j₁ : Fin 6) (i₂ : Fin 4) (j₂ : Fin 6) :
    G_cycle (i₁, j₁) (i₂, j₂) = if i₁ = i₂ then G_cycle_block i₁ j₁ j₂ else 0 :=
  rfl

/-- Heterogeneous cycle delays: `0` on self-loops (`i = j`) and `1` on inter-sensor links
(`i ≠ j`). -/
def cycleDelay : Fin 4 → Fin 4 → ℕ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem cycleDelay_def :
    cycleDelay = Matrix.of fun i j ↦ if i = j then 0 else 1 :=
  rfl

@[simp, grind =]
theorem cycleDelay_apply (i j : Fin 4) :
    cycleDelay i j = if i = j then 0 else 1 :=
  rfl

/-- `cycleDelay` satisfies `BoundedDelay cycleDelay 1`. -/
theorem cycleDelay_boundedDelay : BoundedDelay cycleDelay 1 :=
  ⟨fun i j ↦ by
    by_cases h : i = j
    · simp [h]
    · simp [h],
   fun i ↦ by simp⟩

/-- Explicit positive rational Perron-subinvariant weight vector `v = [100, 125, 155, 192]`. -/
def cycleWeight : Fin 4 → ℝ := ![100, 125, 155, 192]

theorem cycleWeight_def : cycleWeight = ![100, 125, 155, 192] := rfl

private lemma cycleWeight_pos : ∀ i : Fin 4, 0 < cycleWeight i := by
  intro i
  fin_cases i
  all_goals norm_num [cycleWeight]

private lemma plantSixMatrix_sq_eq :
    plantSixMatrix ^ 2 =
      Matrix.of ![![1354 / 2500, 1350 / 2500, 0, 0, 0, 0],
        ![1350 / 2500, 1354 / 2500, 0, 0, 0, 0],
        ![0, 0, 5 / 16, 1 / 4, 0, 0],
        ![0, 0, 1 / 4, 5 / 16, 0, 0],
        ![0, 0, 0, 0, 1 / 4, 0],
        ![0, 0, 0, 0, 0, 1 / 9]] := by
  rw [sq]
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals norm_num [plantSixMatrix, Matrix.mul_apply, Fin.sum_univ_six]

private noncomputable def cycleBetaOne : Fin 4 → ℝ
  | 0 => 3 / 4
  | _ => 26 / 25

private noncomputable def cycleBetaTwo : Fin 4 → ℝ
  | 0 => 9 / 16
  | _ => 676 / 625

private lemma cycleBetaOne_nonneg : ∀ i : Fin 4, 0 ≤ cycleBetaOne i := fun i ↦ by
  fin_cases i
  all_goals norm_num [cycleBetaOne]

private lemma cycleBetaTwo_nonneg : ∀ i : Fin 4, 0 ≤ cycleBetaTwo i := fun i ↦ by
  fin_cases i
  all_goals norm_num [cycleBetaTwo]

private lemma linftyRowNorm_cycle_pow_one (i : Fin 4) :
    linftyRowNorm ((1 - G_cycle_block i) * (plantSixMatrix ^ 1)) ≤ cycleBetaOne i := by
  rw [pow_one, linftyRowNorm_eq_sup'_rowSum]
  refine Finset.sup'_le _ _ fun r _ ↦ ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_six, Matrix.sub_apply, Matrix.one_apply,
    G_cycle_block, Matrix.vecMulVec_apply]
  fin_cases i
  all_goals fin_cases r
  all_goals simp [cycleGainVec, sensorFourMatrix, plantSixMatrix, cycleBetaOne]
  all_goals norm_num

private lemma linftyRowNorm_cycle_pow_two (i : Fin 4) :
    linftyRowNorm ((1 - G_cycle_block i) * (plantSixMatrix ^ 2)) ≤ cycleBetaTwo i := by
  rw [plantSixMatrix_sq_eq, linftyRowNorm_eq_sup'_rowSum]
  refine Finset.sup'_le _ _ fun r _ ↦ ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_six, Matrix.sub_apply, Matrix.one_apply,
    G_cycle_block, Matrix.vecMulVec_apply]
  fin_cases i
  all_goals fin_cases r
  all_goals simp [cycleGainVec, sensorFourMatrix, cycleBetaTwo]
  all_goals norm_num

private lemma norm_cycle_block_pow_mulVec_le {k : ℕ} (i : Fin 4) {c : ℝ}
    (hc : linftyRowNorm ((1 - G_cycle_block i) * (plantSixMatrix ^ (k + 1))) ≤ c)
    (z : Fin 6 → ℝ) :
    ‖((1 - G_cycle_block i) * (plantSixMatrix ^ (k + 1))) *ᵥ z‖ ≤ c * ‖z‖ := by
  calc ‖((1 - G_cycle_block i) * (plantSixMatrix ^ (k + 1))) *ᵥ z‖
      ≤ linftyRowNorm ((1 - G_cycle_block i) * (plantSixMatrix ^ (k + 1))) * ‖z‖ := by
        rw [linftyRowNorm_eq_norm]
        exact Matrix.linfty_opNorm_mulVec _ z
    _ ≤ c * ‖z‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg z)

/-- The delay-free closed-loop matrix `delayFreeClosedLoop cycleFourMatrix plantSixMatrix G_cycle`
is Schur stable. -/
theorem isSchurStable_delayFreeClosedLoop_cycle_witness :
    (delayFreeClosedLoop cycleFourMatrix plantSixMatrix G_cycle).IsSchurStable := by
  have hunif : ∀ i j : Fin 4, (fun _ _ : Fin 4 ↦ (0 : ℕ)) i j = 0 := fun _ _ ↦ rfl
  rw [delayFreeClosedLoop_def, ← pow_one plantSixMatrix,
    ← isSchurStable_delayClosedLoopCompanion_of_uniform_iff
      cycleFourMatrix plantSixMatrix G_cycle hunif]
  let β : Fin 1 → Fin 4 → ℝ := fun _ i ↦ cycleBetaOne i
  refine isSchurStable_delayClosedLoopCompanion_of_exists_pos_majorant_lt
    (by decide) (by decide) cycleFourMatrix cycleFourMatrix_isEntrywiseNonneg
    plantSixMatrix G_cycle G_cycle_block G_cycle_apply (fun _ _ ↦ 0) norm
    norm_nonneg (fun _ ↦ norm_eq_zero.mp)
    (fun a z ↦ by rw [norm_smul, Real.norm_eq_abs]) norm_add_le
    β (fun _ i ↦ cycleBetaOne_nonneg i) (fun r i z ↦ ?_) cycleWeight cycleWeight_pos ?_
  · fin_cases r
    exact norm_cycle_block_pow_mulVec_le i (linftyRowNorm_cycle_pow_one i) z
  · intro i
    simp only [sensorMajorantMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      delaySplitMatrix_apply, cycleFourMatrix_apply, β]
    fin_cases i
    all_goals simp [cycleBetaOne, cycleWeight]
    all_goals norm_num

/-- The heterogeneous-delay closed-loop companion matrix
`delayClosedLoopCompanion cycleFourMatrix plantSixMatrix G_cycle cycleDelay 1` is Schur stable. -/
theorem isSchurStable_delayClosedLoopCompanion_cycle_witness :
    (delayClosedLoopCompanion
      cycleFourMatrix plantSixMatrix G_cycle cycleDelay 1).IsSchurStable := by
  let β : Fin 2 → Fin 4 → ℝ := fun r i ↦ if r = 0 then cycleBetaOne i else cycleBetaTwo i
  refine isSchurStable_delayClosedLoopCompanion_of_exists_pos_majorant_lt
    (by decide) (by decide) cycleFourMatrix cycleFourMatrix_isEntrywiseNonneg
    plantSixMatrix G_cycle G_cycle_block G_cycle_apply cycleDelay norm
    norm_nonneg (fun _ ↦ norm_eq_zero.mp)
    (fun a z ↦ by rw [norm_smul, Real.norm_eq_abs]) norm_add_le
    β (fun r i ↦ by
      fin_cases r
      · simp [β, cycleBetaOne_nonneg i]
      · simp [β, cycleBetaTwo_nonneg i])
    (fun r i z ↦ ?_) cycleWeight cycleWeight_pos ?_
  · fin_cases r
    · exact norm_cycle_block_pow_mulVec_le i (linftyRowNorm_cycle_pow_one i) z
    · exact norm_cycle_block_pow_mulVec_le i (linftyRowNorm_cycle_pow_two i) z
  · intro i
    simp only [sensorMajorantMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      delaySplitMatrix_apply, cycleDelay_apply, cycleFourMatrix_apply, β]
    fin_cases i
    all_goals simp [cycleBetaOne, cycleBetaTwo, cycleWeight]
    all_goals norm_num

/-- Per-sensor `6 × 6` feedback gain blocks `K_cycle i` for the four-sensor cycle witness,
satisfying `gainDiagMatrix K_cycle * obsDiagGram sensorFourMatrix = G_cycle`. -/
def K_cycle (i : Fin 4) : Matrix (Fin 6) (Fin 6) ℝ :=
  G_cycle_block i

theorem K_cycle_def (i : Fin 4) :
    K_cycle i = G_cycle_block i :=
  rfl

private lemma K_cycle_mul_sensor_gram (i : Fin 4) :
    K_cycle i * ((sensorRow sensorFourMatrix i)ᵀ * sensorRow sensorFourMatrix i) =
      G_cycle_block i := by
  let gCol : Matrix (Fin 6) (Fin 1) ℝ := Matrix.of fun r _ ↦ cycleGainVec i r
  have hfac : G_cycle_block i = gCol * sensorRow sensorFourMatrix i := by
    ext r c
    simp [G_cycle_block, gCol, Matrix.vecMulVec_apply, Matrix.mul_apply, sensorRow_apply]
  have hunit : sensorRow sensorFourMatrix i * (sensorRow sensorFourMatrix i)ᵀ = 1 := by
    ext u v
    fin_cases u
    fin_cases v
    fin_cases i
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_six, sensorRow_apply, sensorFourMatrix]
  rw [K_cycle_def, hfac, ← Matrix.mul_assoc, Matrix.mul_assoc gCol, hunit, Matrix.mul_one]

/-- Multiplying the block-diagonal gain `gainDiagMatrix K_cycle` by `obsDiagGram sensorFourMatrix`
recovers the innovation gain `G_cycle`. -/
theorem gainDiagMatrix_K_cycle_mul_obsDiagGram :
    gainDiagMatrix K_cycle * obsDiagGram sensorFourMatrix = G_cycle := by
  rw [gainDiagMatrix_def, obsDiagGram_eq_blockDiagMatrix, blockDiagMatrix_mul_blockDiagMatrix]
  ext ⟨i₁, r⟩ ⟨i₂, c⟩
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [blockDiagMatrix_apply_same, G_cycle_apply, ↓reduceIte]
    exact congrFun (congrFun (K_cycle_mul_sensor_gram i₁) r) c
  · simp [hi]

/-- The delay-free closed-loop estimator matrix `delayFreeClosedLoopMatrix` on the four-sensor
cycle with block-diagonal gain `gainDiagMatrix K_cycle` is Schur stable. -/
theorem isSchurStable_delayFreeClosedLoopMatrix_cycle_witness :
    (delayFreeClosedLoopMatrix cycleFourMatrix plantSixMatrix sensorFourMatrix
      (gainDiagMatrix K_cycle)).IsSchurStable := by
  rw [delayFreeClosedLoopMatrix_eq_delayFreeClosedLoop, gainDiagMatrix_K_cycle_mul_obsDiagGram]
  exact isSchurStable_delayFreeClosedLoop_cycle_witness

/-- The heterogeneous-delay closed-loop estimator matrix `closedLoopDelayMatrix` on the
four-sensor cycle with block-diagonal gain `gainDiagMatrix K_cycle` is Schur stable. -/
theorem isSchurStable_closedLoopDelayMatrix_cycle_witness :
    (closedLoopDelayMatrix cycleFourMatrix plantSixMatrix sensorFourMatrix
      (gainDiagMatrix K_cycle) cycleDelay 1).IsSchurStable := by
  rw [closedLoopDelayMatrix_eq_delayClosedLoopCompanion, gainDiagMatrix_K_cycle_mul_obsDiagGram]
  exact isSchurStable_delayClosedLoopCompanion_cycle_witness

end CycleWitness

end Papers.arxiv_2104_00394
