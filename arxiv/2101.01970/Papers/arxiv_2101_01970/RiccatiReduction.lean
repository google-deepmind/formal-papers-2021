module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Michael Herty, Dante Kalise,
   Chiara Segala, "Moment-Driven Predictive Control of Mean-Field Collective Dynamics",
   arXiv:2101.01970, https://arxiv.org/abs/2101.01970, DOI: https://doi.org/10.1137/21m1391559.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearization, Finite-Agent Riccati Reduction, and Second-Order Block Riccati Dynamics

Formalizes Section 2.1 of Giacomo Albi, Michael Herty, Dante Kalise, and Chiara Segala,
*Moment-Driven Predictive Control of Mean-Field Collective Dynamics* (`arXiv:2101.01970v2`), under
standard Lean axioms.

## Source correspondence
* `arXiv:2101.01970v2` (`AHKS21.tex`, Section 2.1):
  `nonlinearDrift`, `runningCost`, `nonlinearCost`, `consensusLaplacian` (`consensusLaplacian_def`),
  `hasFDerivAt_nonlinearDrift_const`, `IsMatrixRiccatiSol`, `riccati_feedback_cost_le`,
  `riccatiAnsatzMatrix` (`riccatiAnsatzMatrix_def`, `riccatiAnsatzMatrix_mul_self_diag`,
  `riccatiAnsatzMatrix_mul_self_offDiag`), `isMatrixRiccatiSol_riccatiAnsatzMatrix_iff`,
  `IsScaledRiccatiPairSol`, `microRiccatiCtrl`, `riccatiSumProfile`, `meanFieldKd`, `meanFieldKo`,
  `scaledRiccatiKd`, `unscaledRiccatiKd`, `unscaledRiccatiKo`, `riccatiMatrixSol`,
  `isScaledRiccatiPairSol_scaledRiccati`, `isUnscaledRiccatiPairSol_unscaledRiccati`,
  `isMatrixRiccatiSol_riccatiMatrixSol`, `IsMatrixRiccatiSol.eqOn`,
  `IsMatrixRiccatiSol.isSymm_on`, `IsMatrixRiccatiSol.eqOn_riccatiMatrixSol`,
  `IsMatrixRiccatiSol.eqOn_riccatiAnsatzMatrix`, `IsMatrixRiccatiSol.eqOn_entry_ansatz`,
  `IsScaledRiccatiPairSol.eqOn`, `IsUnscaledRiccatiPairSol.eqOn`, `ensembleMean`,
  `hasDerivAt_ensembleMean_riccatiLinear`, `IsSecondOrderMatrixRiccatiSol`,
  `isSecondOrderMatrixRiccatiSol_fromBlocks_zero_iff`,
  `isSecondOrderMatrixRiccatiSol_fromBlocks_riccatiMatrixSol`,
  `IsSecondOrderMatrixRiccatiSol.eqOn`,
  `IsSecondOrderMatrixRiccatiSol.eqOn_fromBlocks_riccatiMatrixSol`.

## Formalization notes
* Remark 2.2 (`\label{rmk_second order}`, lines 217–225 of `AHKS21.tex`): the displayed block
  Riccati equation writes `0` instead of `K₁₁ + K₁₂ A` in the `(1, 2)` block of `K A₂`, omits `-`
  on `K̇`, and writes `Id` instead of `(1 / N) Id` in the `(2, 2)` state-cost block; see
  `mul_secondOrderDriftMatrix_toBlocks₁₂_ne_zero`,
  `positiveSign_secondOrder_riccati_counterexample`,
  `unscaledStateCost_secondOrder_riccati_counterexample`, and
  `isSecondOrderMatrixRiccatiSol_fromBlocks_zero_iff`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff Matrix NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2101_01970

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Mat[" N "]" => Matrix (Fin N) (Fin N) ℝ
local notation "Mat₂[" N "]" => Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ

/-! ## 1. Microscopic Nonlinear Dynamics, Quadratic Cost, and Consensus Linearization -/
/-- Empirical pairwise interaction drift of agent `i` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def nonlinearDrift {d N : ℕ} (P : ℝ^[d] → ℝ^[d] → ℝ) (v : Fin N → ℝ^[d])
    (i : Fin N) : ℝ^[d] := (N : ℝ)⁻¹ • ∑ j : Fin N, P (v i) (v j) • (v j - v i)
/-- Defining equality for `nonlinearDrift`. -/
theorem nonlinearDrift_def {d N : ℕ} (P : ℝ^[d] → ℝ^[d] → ℝ) : nonlinearDrift (N := N) P =
    fun v i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, P (v i) (v j) • (v j - v i) := by rfl
/-- Pointwise evaluation of `nonlinearDrift`. -/
@[simp, grind =] theorem nonlinearDrift_apply {d N} (P : ℝ^[d] → ℝ^[d] → ℝ) (v : Fin N → ℝ^[d])
    (i) : nonlinearDrift P v i = (N : ℝ)⁻¹ • ∑ j : Fin N, P (v i) (v j) • (v j - v i) := by rfl
/-- Every constant consensus configuration is an equilibrium of `nonlinearDrift`. -/
@[simp] theorem nonlinearDrift_const {d N : ℕ} (P : ℝ^[d] → ℝ^[d] → ℝ) (vbar : ℝ^[d]) :
    nonlinearDrift (N := N) P (fun _ ↦ vbar) = 0 := by ext i k; simp
/-- For any symmetric interaction kernel `P`, the sum of `nonlinearDrift` across agents is zero. -/
theorem sum_nonlinearDrift_eq_zero_of_symm {d N : ℕ} {P : ℝ^[d] → ℝ^[d] → ℝ}
    (hP : ∀ x y, P x y = P y x) (v : Fin N → ℝ^[d]) : ∑ i, nonlinearDrift P v i = 0 := by
  simp only [nonlinearDrift_apply, ← Finset.smul_sum]
  set S : ℝ^[d] := ∑ i : Fin N, ∑ j : Fin N, P (v i) (v j) • (v j - v i)
  suffices h : (2 : ℝ) • S = 0 by rw [(smul_eq_zero.mp h).resolve_left two_ne_zero, smul_zero]
  rw [two_smul]; dsimp only [S]; nth_rw 2 [Finset.sum_comm]; simp only [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [hP (v j) (v i), ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
/-- Instantaneous quadratic consensus running cost with control penalty `ν`. -/
noncomputable def runningCost {d N : ℕ} (ν : ℝ) (vtilde : ℝ^[d]) (v u : Fin N → ℝ^[d]) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, (‖v j - vtilde‖ ^ 2 + ν * ‖u j‖ ^ 2)
/-- Defining equality for `runningCost`. -/
theorem runningCost_def {d N : ℕ} (ν : ℝ) (vtilde : ℝ^[d]) : runningCost (N := N) ν vtilde =
    fun v u ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, (‖v j - vtilde‖ ^ 2 + ν * ‖u j‖ ^ 2) := by rfl
/-- Pointwise evaluation of `runningCost`. -/
@[simp, grind =] theorem runningCost_apply {d N} (ν : ℝ) (vtilde : ℝ^[d]) (v u : Fin N → ℝ^[d]) :
    runningCost ν vtilde v u = (N : ℝ)⁻¹ * ∑ j, (‖v j - vtilde‖ ^ 2 + ν * ‖u j‖ ^ 2) := by rfl
/-- Finite-horizon quadratic cost functional over `[0, T]`. -/
noncomputable def nonlinearCost {d N : ℕ} (ν T : ℝ) (vtilde : ℝ^[d])
    (v u : ℝ → Fin N → ℝ^[d]) : ℝ := ∫ t in (0 : ℝ)..T, runningCost ν vtilde (v t) (u t)
/-- Defining equality for `nonlinearCost`. -/
theorem nonlinearCost_def {d N : ℕ} (ν T : ℝ) (vtilde : ℝ^[d]) : nonlinearCost (N := N) ν T vtilde =
    fun v u ↦ ∫ t in (0 : ℝ)..T, runningCost ν vtilde (v t) (u t) := by rfl
/-- Pointwise evaluation of `nonlinearCost`. -/
@[simp, grind =] theorem nonlinearCost_apply {d N} (ν T : ℝ) (vtilde : ℝ^[d])
    (v u : ℝ → Fin N → ℝ^[d]) :
    nonlinearCost ν T vtilde v u = ∫ t in (0 : ℝ)..T, runningCost ν vtilde (v t) (u t) := by rfl
/-- All-to-all consensus Laplacian matrix with communication weight `pbar`. -/
noncomputable def consensusLaplacian (N : ℕ) (pbar : ℝ) : Mat[N] :=
  Matrix.of fun i j ↦ if i = j then pbar * (1 - (N : ℝ)) / (N : ℝ) else pbar / (N : ℝ)
local notation "Lap[" N "," p "]" => consensusLaplacian N p
local notation "RicRHS[" N "," p "," ν "," M "]" =>
  -(M * Lap[N,p] + (Lap[N,p])ᵀ * M - ((N : ℝ) / ν) • (M * M) + ((N : ℝ)⁻¹ • (1 : Mat[N])))
/-- Defining equality for `consensusLaplacian`. -/
theorem consensusLaplacian_def (N : ℕ) (pbar : ℝ) : Lap[N,pbar] =
    Matrix.of fun i j ↦ if i = j then pbar * (1 - (N : ℝ)) / (N : ℝ) else pbar / (N : ℝ) := by rfl
/-- Entrywise evaluation of `consensusLaplacian`. -/
@[simp, grind =] theorem consensusLaplacian_apply (N : ℕ) (pbar : ℝ) (i j : Fin N) :
    Lap[N,pbar] i j = if i = j then pbar * (1 - (N : ℝ)) / (N : ℝ) else pbar / (N : ℝ) := by rfl
/-- `consensusLaplacian` is symmetric. -/
theorem isSymm_consensusLaplacian (N : ℕ) (pbar : ℝ) : (Lap[N,pbar]).IsSymm := by
  ext i j; simp [consensusLaplacian_apply, eq_comm]
/-- Each row of `consensusLaplacian` sums to zero. -/
theorem sum_consensusLaplacian_row {N : ℕ} (pbar : ℝ) (i : Fin N) :
    ∑ j : Fin N, Lap[N,pbar] i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl
    (g := fun _ ↦ pbar / (N : ℝ)) fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub i.pos]; ring
/-- `consensusLaplacian` is invariant under uniform consensus shifts. -/
theorem sum_consensusLaplacian_smul_sub {d N : ℕ} (pbar : ℝ) (v : Fin N → ℝ^[d]) (vbar : ℝ^[d])
    (i : Fin N) : (∑ j : Fin N, Lap[N,pbar] i j • (v j - vbar)) =
      ∑ j : Fin N, Lap[N,pbar] i j • v j := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    sum_consensusLaplacian_row pbar i, zero_smul, sub_zero]
/-- Equivalence between matrix-vector consensus action and pairwise alignment differences. -/
theorem sum_consensusLaplacian_smul_eq {d N : ℕ} (pbar : ℝ) (w : Fin N → ℝ^[d]) (i : Fin N) :
    (∑ j : Fin N, Lap[N,pbar] i j • w j) = (N : ℝ)⁻¹ • ∑ j : Fin N, pbar • (w j - w i) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl
      (g := fun j ↦ (pbar / (N : ℝ)) • w j) fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm],
    ← Finset.smul_sum]
  simp only [consensusLaplacian_apply, ↓reduceIte, sub_self, smul_zero, zero_add, smul_sub,
    Finset.sum_sub_distrib, Finset.sum_const, ← Finset.smul_sum, smul_smul, Nat.cast_one,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_sub i.pos]
  ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hN]; ring
/-- Continuous linear operator induced by `consensusLaplacian` on `(Fin N → ℝ^d)`. -/
noncomputable def consensusLaplacianCLM (d N : ℕ) (pbar : ℝ) :
    (Fin N → ℝ^[d]) →L[ℝ] (Fin N → ℝ^[d]) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : Fin N, Lap[N,pbar] i j • .proj j
/-- Defining equality for `consensusLaplacianCLM`. -/
theorem consensusLaplacianCLM_def (d N : ℕ) (pbar : ℝ) : consensusLaplacianCLM d N pbar =
    ContinuousLinearMap.pi fun i ↦ ∑ j : Fin N, Lap[N,pbar] i j • .proj j := by rfl
/-- Pointwise evaluation of `consensusLaplacianCLM`. -/
@[simp, grind =] theorem consensusLaplacianCLM_apply {d N} (pbar : ℝ) (h : Fin N → ℝ^[d]) (i) :
    consensusLaplacianCLM d N pbar h i = ∑ j : Fin N, Lap[N,pbar] i j • h j := by
  simp only [consensusLaplacianCLM, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply]
/-- Exact Fréchet derivative of `nonlinearDrift` at consensus `(fun _ ↦ vbar)`. -/
theorem hasFDerivAt_nonlinearDrift_const {d N : ℕ} {P : ℝ^[d] → ℝ^[d] → ℝ} {vbar : ℝ^[d]}
    {pbar : ℝ} (hP : ContinuousAt (Function.uncurry P) (vbar, vbar)) (hpbar : P vbar vbar = pbar) :
    HasFDerivAt (nonlinearDrift (N := N) P) (consensusLaplacianCLM d N pbar) (fun _ ↦ vbar) := by
  let v₀ : Fin N → ℝ^[d] := fun _ ↦ vbar
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ^[d])
  rw [consensusLaplacianCLM_def, hasFDerivAt_pi]; intro i
  have hpair (j : Fin N) : HasFDerivAt (fun v : Fin N → ℝ^[d] ↦ P (v i) (v j) • (v j - v i))
      (pbar • (pr j - pr i)) v₀ := by
    rw [hasFDerivAt_iff_tendsto]
    have hpij : ContinuousAt (fun v : Fin N → ℝ^[d] ↦ P (v i) (v j)) v₀ := hP.comp₂_of_eq
      (continuous_apply i).continuousAt (continuous_apply j).continuousAt rfl
    have hlim : Tendsto (fun v : Fin N → ℝ^[d] ↦ (2 : ℝ) * |P (v i) (v j) - pbar|)
        (𝓝 v₀) (𝓝 0) := by
      have h0 : ContinuousAt (fun v : Fin N → ℝ^[d] ↦ (2 : ℝ) * |P (v i) (v j) - pbar|) v₀ :=
        continuousAt_const.mul (hpij.sub continuousAt_const).abs
      simpa [v₀, hpbar] using h0.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ by positivity)
      fun v ↦ ?_
    rw [show P (v i) (v j) • (v j - v i) - P (v₀ i) (v₀ j) • (v₀ j - v₀ i) -
        (pbar • (pr j - pr i)) (v - v₀) = (P (v i) (v j) - pbar) • ((v - v₀) j - (v - v₀) i) by
        simp [pr, v₀, sub_smul], norm_smul, Real.norm_eq_abs]
    have hdiff : ‖(v - v₀) j - (v - v₀) i‖ ≤ 2 * ‖v - v₀‖ := (norm_sub_le _ _).trans
      ((add_le_add (norm_le_pi_norm (v - v₀) j) (norm_le_pi_norm (v - v₀) i)).trans_eq (by ring))
    by_cases hv : ‖v - v₀‖ = 0
    · rw [hv, inv_zero, zero_mul]; positivity
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
        (by positivity)).trans_eq (by field_simp [hv])
  refine (((HasFDerivAt.fun_sum fun j _ ↦ hpair j).const_smul (N : ℝ)⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ nonlinearDrift_apply P v i)).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [pr, sum_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply]
  exact (sum_consensusLaplacian_smul_eq pbar h i).symm
/-- Matrix differential Riccati solution predicate on `[0, T]` with terminal condition `K T = 0`. -/
def IsMatrixRiccatiSol (N : ℕ) (pbar ν T : ℝ) (K : ℝ → Mat[N]) : Prop :=
  ContinuousOn K (Icc 0 T) ∧ K T = 0 ∧ ∀ t ∈ Ioo 0 T, ∀ i j : Fin N,
    HasDerivAt (fun s ↦ K s i j) (RicRHS[N,pbar,ν,K t] i j) t
/-- Defining equality for `IsMatrixRiccatiSol`. -/
theorem isMatrixRiccatiSol_def (N) (pbar ν T) (K : ℝ → Mat[N]) :
    IsMatrixRiccatiSol N pbar ν T K = (ContinuousOn K (Icc 0 T) ∧ K T = 0 ∧ ∀ t ∈ Ioo 0 T,
      ∀ i j, HasDerivAt (fun s ↦ K s i j) (RicRHS[N,pbar,ν,K t] i j) t) := by rfl
/-- Characterization of `IsMatrixRiccatiSol`. -/
@[simp, grind =] theorem isMatrixRiccatiSol_iff {N : ℕ} {pbar ν T : ℝ} {K : ℝ → Mat[N]} :
    IsMatrixRiccatiSol N pbar ν T K ↔ ContinuousOn K (Icc 0 T) ∧ K T = 0 ∧ ∀ t ∈ Ioo 0 T,
      ∀ i j, HasDerivAt (fun s ↦ K s i j) (RicRHS[N,pbar,ν,K t] i j) t := by rfl
private lemma sum_mul_inner_smul {d N : ℕ} (M L : Mat[N]) (w : Fin N → ℝ^[d]) :
    (∑ i : Fin N, ∑ j : Fin N, M i j * ⟪w i, ∑ k : Fin N, L j k • w k⟫) =
      ∑ i : Fin N, ∑ k : Fin N, (M * L) i k * ⟪w i, w k⟫ := Finset.sum_congr rfl fun i _ ↦ by
  simp_rw [inner_sum, real_inner_smul_right, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
private lemma lqr_pointwise_identity {d N : ℕ} [NeZero N] {ν : ℝ} (hν : 0 < ν) (K A : Mat[N])
    (hK : K.IsSymm) (w u : Fin N → ℝ^[d]) :
    (∑ i, ∑ j, ((-(K * A + Aᵀ * K - ((N : ℝ) / ν) • (K * K) + ((N : ℝ)⁻¹ • (1 : Mat[N]))) i j) *
        ⟪w i, w j⟫ + K i j * (⟪w i, (∑ k, A j k • w k) + u j⟫ +
        ⟪(∑ k, A i k • w k) + u i, w j⟫))) =
      ν * (N : ℝ)⁻¹ * (∑ i, ‖u i + ((N : ℝ) / ν) • ∑ j, K i j • w j‖ ^ 2) -
        runningCost ν 0 w u := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsym (i j) : K i j = K j i := by
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hK i) j).symm
  let z : Fin N → ℝ^[d] := fun i ↦ ∑ j : Fin N, K i j • w j
  have hz_sq : ∑ k, ‖z k‖ ^ 2 = ∑ i, ∑ j, (K * K) i j * ⟪w i, w j⟫ := by
    rw [Finset.sum_congr rfl (g := fun k ↦ ∑ i, K i k * ⟪w i, ∑ j, K k j • w j⟫) fun k _ ↦ by
      rw [← real_inner_self_eq_norm_sq, sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_smul_left, hsym i k], Finset.sum_comm, sum_mul_inner_smul K K w]
  have hA2 : (∑ i, ∑ j, K i j * ⟪∑ k, A i k • w k, w j⟫) = ∑ i, ∑ j, (Aᵀ * K) i j * ⟪w i, w j⟫ := by
    rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun j ↦ ∑ i, K j i * ⟪w j, ∑ k, A i k • w k⟫)
      fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hsym i j, real_inner_comm],
      sum_mul_inner_smul K A w, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [show (K * A) j i = (Aᵀ * K) i j by
        change (K * A)ᵀ i j = _; rw [Matrix.transpose_mul, hK.eq], real_inner_comm]
  have hu1 : (∑ i, ∑ j, K i j * ⟪w i, u j⟫) = ∑ j, ⟪u j, z j⟫ := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [z]; rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_smul_right, hsym i j, real_inner_comm]
  have hu2 : (∑ i, ∑ j, K i j * ⟪u i, w j⟫) = ∑ i, ⟪u i, z i⟫ :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp only [z]; rw [inner_sum]; simp [real_inner_smul_right]
  have hid_term : (∑ i, ∑ j, ((N : ℝ)⁻¹ * (1 : Mat[N]) i j) * ⟪w i, w j⟫) =
      (N : ℝ)⁻¹ * ∑ i, ‖w i‖ ^ 2 := by simp [Matrix.one_apply, Finset.mul_sum]
  have hg_exp : ν * (N : ℝ)⁻¹ * (∑ i, ‖u i + ((N : ℝ) / ν) • z i‖ ^ 2) =
      (N : ℝ)⁻¹ * (∑ i, ν * ‖u i‖ ^ 2) + 2 * (∑ i, ⟪u i, z i⟫) +
        ((N : ℝ) / ν) * ∑ i, ‖z i‖ ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos N)) hν), mul_pow]; field_simp [hN, hν.ne']
  change _ = ν * (N : ℝ)⁻¹ * (∑ i, ‖u i + ((N : ℝ) / ν) • z i‖ ^ 2) - runningCost ν 0 w u
  rw [hg_exp, hz_sq]
  simp only [runningCost_apply, sub_zero, inner_add_right, inner_add_left, mul_add, add_mul,
    sub_mul, neg_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    sum_mul_inner_smul K A w, hA2, hu1, hu2, hid_term]
  simp only [mul_assoc, ← Finset.mul_sum]; ring
/-- LQR completion-of-squares identity along any trajectory of the linearized multi-agent system. -/
theorem nonlinearCost_eq_riccati_completion_of_squares {d N : ℕ} [NeZero N] {pbar ν T : ℝ}
    {K : ℝ → Mat[N]} (hν : 0 < ν) (hT : 0 ≤ T) (hK : IsMatrixRiccatiSol N pbar ν T K)
    (hSymm : ∀ t ∈ Icc 0 T, (K t).IsSymm) {w u : ℝ → Fin N → ℝ^[d]} (hw : ContinuousOn w (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T)) (hode : ∀ t ∈ Ioo 0 T, ∀ i : Fin N,
      HasDerivAt (fun s ↦ w s i) ((∑ j : Fin N, Lap[N,pbar] i j • w t j) + u t i) t) :
    nonlinearCost ν T 0 w u = (∑ i : Fin N, ∑ j : Fin N, K 0 i j * ⟪w 0 i, w 0 j⟫) +
      ν * (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..T,
        ∑ i : Fin N, ‖u t i + ((N : ℝ) / ν) • ∑ j : Fin N, K t i j • w t j‖ ^ 2 := by
  rw [isMatrixRiccatiSol_iff] at hK
  let g : ℝ → ℝ := fun t ↦ ν * (N : ℝ)⁻¹ * ∑ i, ‖u t i + ((N : ℝ) / ν) • ∑ j, K t i j • w t j‖ ^ 2
  have hKij (i j) : ContinuousOn (fun t ↦ K t i j) (Icc 0 T) :=
    continuousOn_pi.mp (continuousOn_pi.mp hK.1 i) j
  have hwi (i) : ContinuousOn (fun t ↦ w t i) (Icc 0 T) := (continuous_apply i).comp_continuousOn hw
  have hui (i) : ContinuousOn (fun t ↦ u t i) (Icc 0 T) := (continuous_apply i).comp_continuousOn hu
  have hint_g : IntervalIntegrable g volume 0 T := (continuousOn_const.fun_mul <|
    continuousOn_finsetSum _ fun i _ ↦ ((hui i).fun_add (continuousOn_const.fun_smul
      (continuousOn_finsetSum _ fun j _ ↦ (hKij i j).fun_smul (hwi j)))).norm.fun_pow 2
    ).intervalIntegrable_of_Icc hT
  have hc_ℓ : ContinuousOn (fun t ↦ runningCost ν 0 (w t) (u t)) (Icc 0 T) := by
    simp only [runningCost_apply, sub_zero]
    exact continuousOn_const.fun_mul (continuousOn_finsetSum _ fun j _ ↦
      ((hwi j).norm.fun_pow 2).fun_add (continuousOn_const.fun_mul ((hui j).norm.fun_pow 2)))
  have hint_ℓ : IntervalIntegrable _ volume 0 T := hc_ℓ.intervalIntegrable_of_Icc hT
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hT (continuousOn_finsetSum _ fun i _ ↦
    continuousOn_finsetSum _ fun j _ ↦ (hKij i j).fun_mul ((hwi i).inner (hwi j)))
    (fun t ht ↦ (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hK.2.2 t ht i j).fun_mul ((hode t ht i).inner ℝ (hode t ht j))).congr_deriv
      (lqr_pointwise_identity hν (K t) Lap[N,pbar] (hSymm t (Ioo_subset_Icc_self ht)) (w t) (u t)))
    (hint_g.sub hint_ℓ)
  rw [intervalIntegral.integral_sub hint_g hint_ℓ,
    show (∑ i : Fin N, ∑ j : Fin N, K T i j * ⟪w T i, w T j⟫) = 0 by simp [hK.2.1],
    show ∫ t in (0 : ℝ)..T, g t = ν * (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..T,
      ∑ i : Fin N, ‖u t i + ((N : ℝ) / ν) • ∑ j : Fin N, K t i j • w t j‖ ^ 2 by
      simp only [g, intervalIntegral.integral_const_mul]] at hftc
  rw [nonlinearCost_apply]; linarith
/-- LQR optimality of the Riccati feedback `u^*(t)_i = -(N / ν) ∑_j K_{ij}(t) w_j(t)`. -/
theorem riccati_feedback_cost_le {d N : ℕ} [NeZero N] {pbar ν T : ℝ} {K : ℝ → Mat[N]}
    (hν : 0 < ν) (hT : 0 ≤ T) (hK : IsMatrixRiccatiSol N pbar ν T K)
    (hSymm : ∀ t ∈ Icc 0 T, (K t).IsSymm) {wStar uStar w u : ℝ → Fin N → ℝ^[d]}
    (hwStar : ContinuousOn wStar (Icc 0 T)) (huStar : ContinuousOn uStar (Icc 0 T))
    (hodeStar : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s ↦ wStar s i)
      ((∑ j, Lap[N,pbar] i j • wStar t j) + uStar t i) t)
    (hfb : ∀ t ∈ Icc 0 T, ∀ i, uStar t i = -(((N : ℝ) / ν) • ∑ j, K t i j • wStar t j))
    (hw : ContinuousOn w (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T)) (hode : ∀ t ∈ Ioo 0 T,
      ∀ i, HasDerivAt (fun s ↦ w s i) ((∑ j, Lap[N,pbar] i j • w t j) + u t i) t)
    (hinit : wStar 0 = w 0) : nonlinearCost ν T 0 wStar uStar ≤ nonlinearCost ν T 0 w u := by
  rw [nonlinearCost_eq_riccati_completion_of_squares hν hT hK hSymm hwStar huStar hodeStar,
    nonlinearCost_eq_riccati_completion_of_squares hν hT hK hSymm hw hu hode, hinit]
  have hzero : ∫ t in (0 : ℝ)..T,
      ∑ i : Fin N, ‖uStar t i + ((N : ℝ) / ν) • ∑ j : Fin N, K t i j • wStar t j‖ ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le hT] at ht; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [hfb t ht i, neg_add_cancel, norm_zero, sq_eq_zero_iff]
  rw [hzero, mul_zero, add_zero]
  exact le_add_of_nonneg_right <| mul_nonneg (mul_nonneg hν.le (inv_nonneg.mpr (Nat.cast_nonneg N)))
    (intervalIntegral.integral_nonneg hT fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
/-! ## 2. Riccati Ansatz Reduction, $N$-Scaling, and Ensemble Mean Relaxation -/
/-- Symmetric diagonal/off-diagonal Riccati ansatz matrix `δ_{ij} kd + (1 - δ_{ij}) ko`. -/
def riccatiAnsatzMatrix (N : ℕ) (kd ko : ℝ) : Mat[N] := Matrix.of fun i j ↦ if i = j then kd else ko
local notation "Ans[" N "," d "," o "]" => riccatiAnsatzMatrix N d o
/-- Defining equality for `riccatiAnsatzMatrix`. -/
theorem riccatiAnsatzMatrix_def (N : ℕ) (kd ko : ℝ) :
    Ans[N,kd,ko] = Matrix.of fun i j ↦ if i = j then kd else ko := by rfl
/-- Entrywise evaluation of `riccatiAnsatzMatrix`. -/
@[simp, grind =] theorem riccatiAnsatzMatrix_apply (N : ℕ) (kd ko : ℝ) (i j : Fin N) :
    Ans[N,kd,ko] i j = if i = j then kd else ko := by rfl
/-- `riccatiAnsatzMatrix` is symmetric. -/
theorem isSymm_riccatiAnsatzMatrix (N : ℕ) (kd ko : ℝ) : (Ans[N,kd,ko]).IsSymm := by
  ext i j; simp [riccatiAnsatzMatrix_apply, eq_comm]
private lemma riccatiAnsatzMatrix_mul_apply {N : ℕ} (d₁ o₁ d₂ o₂ : ℝ) (i j : Fin N) :
    (Ans[N,d₁,o₁] * Ans[N,d₂,o₂]) i j = if i = j then d₁ * d₂ + ((N : ℝ) - 1) * (o₁ * o₂)
      else d₁ * o₂ + o₁ * d₂ + ((N : ℝ) - 2) * (o₁ * o₂) := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_congr rfl (g := fun _ ↦ o₁ * o₂) fun k hk ↦ by
        have hne := Finset.ne_of_mem_erase hk; simp [hne, hne.symm]]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub i.pos]
  · have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hN2 : 2 ≤ N := by
      by_contra hlt; exact hij ((Fin.subsingleton_iff_le_one.mpr (by omega)).elim i j)
    rw [← Finset.add_sum_erase _ _ hj_mem, Finset.sum_congr rfl (g := fun _ ↦ o₁ * o₂) fun k hk ↦ by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm, (Finset.mem_erase.mp hk).1],
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hj_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_one]; simp [hij]; ring
/-- Diagonal entries of the square of `riccatiAnsatzMatrix`. -/
theorem riccatiAnsatzMatrix_mul_self_diag {N : ℕ} (kd ko : ℝ) (i : Fin N) :
    (Ans[N,kd,ko] * Ans[N,kd,ko]) i i = kd ^ 2 + ((N : ℝ) - 1) * ko ^ 2 := by
  simp only [riccatiAnsatzMatrix_mul_apply, ↓reduceIte]; ring
/-- Off-diagonal entries of the square of `riccatiAnsatzMatrix`. -/
theorem riccatiAnsatzMatrix_mul_self_offDiag {N : ℕ} (kd ko : ℝ) {i j : Fin N} (hij : i ≠ j) :
    (Ans[N,kd,ko] * Ans[N,kd,ko]) i j = 2 * kd * ko + ((N : ℝ) - 2) * ko ^ 2 := by
  rw [riccatiAnsatzMatrix_mul_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij]; ring
local notation "URicD[" N "," p "," ν "," d "," o "]" =>
  -(2 * d * (p * (1 - (N : ℝ)) / (N : ℝ)) + 2 * ((N : ℝ) - 1) * o * (p / (N : ℝ)) -
    ((N : ℝ) / ν) * (d ^ 2 + ((N : ℝ) - 1) * o ^ 2) + (N : ℝ)⁻¹)
local notation "URicO[" N "," p "," ν "," d "," o "]" =>
  -(2 * ((N : ℝ) - 2) * o * (p / (N : ℝ)) + 2 * o * (p * (1 - (N : ℝ)) / (N : ℝ)) +
    2 * d * (p / (N : ℝ)) - ((N : ℝ) / ν) * (2 * d * o + ((N : ℝ) - 2) * o ^ 2))
/-- Unscaled two-variable Riccati ODE system for `(kd, ko)` on `[0, T]`. -/
def IsUnscaledRiccatiPairSol (N : ℕ) (pbar ν T : ℝ) (kd ko : ℝ → ℝ) : Prop :=
  ContinuousOn kd (Icc 0 T) ∧ ContinuousOn ko (Icc 0 T) ∧ kd T = 0 ∧ ko T = 0 ∧ ∀ t ∈ Ioo 0 T,
    HasDerivAt kd URicD[N,pbar,ν,kd t,ko t] t ∧ HasDerivAt ko URicO[N,pbar,ν,kd t,ko t] t
/-- Defining equality for `IsUnscaledRiccatiPairSol`. -/
theorem isUnscaledRiccatiPairSol_def (N) (pbar ν T) (kd ko) :
    IsUnscaledRiccatiPairSol N pbar ν T kd ko = (ContinuousOn kd (Icc 0 T) ∧
      ContinuousOn ko (Icc 0 T) ∧ kd T = 0 ∧ ko T = 0 ∧ ∀ t ∈ Ioo 0 T,
        HasDerivAt kd URicD[N,pbar,ν,kd t,ko t] t ∧
        HasDerivAt ko URicO[N,pbar,ν,kd t,ko t] t) := by rfl
/-- Characterization of `IsUnscaledRiccatiPairSol`. -/
@[simp, grind =] theorem isUnscaledRiccatiPairSol_iff {N pbar ν T kd ko} :
    IsUnscaledRiccatiPairSol N pbar ν T kd ko ↔ ContinuousOn kd (Icc 0 T) ∧
      ContinuousOn ko (Icc 0 T) ∧ kd T = 0 ∧ ko T = 0 ∧ ∀ t ∈ Ioo 0 T,
        HasDerivAt kd URicD[N,pbar,ν,kd t,ko t] t ∧
        HasDerivAt ko URicO[N,pbar,ν,kd t,ko t] t := by rfl
/-- Equivalence of `IsUnscaledRiccatiPairSol` with the simplified `(kd - ko)` form. -/
theorem isUnscaledRiccatiPairSol_iff_simplified {N : ℕ} {pbar ν T : ℝ} {kd ko : ℝ → ℝ} :
    IsUnscaledRiccatiPairSol N pbar ν T kd ko ↔ ContinuousOn kd (Icc 0 T) ∧
      ContinuousOn ko (Icc 0 T) ∧ kd T = 0 ∧ ko T = 0 ∧ ∀ t ∈ Ioo 0 T,
        HasDerivAt kd (-(-(2 * pbar * ((N : ℝ) - 1) / (N : ℝ)) * (kd t - ko t) -
          ((N : ℝ) / ν) * (kd t ^ 2 + ((N : ℝ) - 1) * ko t ^ 2) + (N : ℝ)⁻¹)) t ∧
        HasDerivAt ko (-((2 * pbar / (N : ℝ)) * (kd t - ko t) -
          ((N : ℝ) / ν) * (2 * kd t * ko t + ((N : ℝ) - 2) * ko t ^ 2))) t := by
  rw [isUnscaledRiccatiPairSol_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ and_congr
      (iff_of_eq (congr_arg (fun d ↦ HasDerivAt kd d t) (by ring)))
      (iff_of_eq (congr_arg (fun d ↦ HasDerivAt ko d t) (by ring)))
private lemma riccatiAnsatzMatrix_riccati_rhs {N : ℕ} (pbar ν kd ko : ℝ) (i j : Fin N) :
    RicRHS[N,pbar,ν,Ans[N,kd,ko]] i j =
      if i = j then URicD[N,pbar,ν,kd,ko] else URicO[N,pbar,ν,kd,ko] := by
  rw [(isSymm_consensusLaplacian N pbar).eq, show Lap[N,pbar] =
      Ans[N,pbar * (1 - (N : ℝ)) / (N : ℝ),pbar / (N : ℝ)] by ext a b; simp]
  by_cases hij : i = j
  · subst hij; simp [riccatiAnsatzMatrix_mul_apply, smul_eq_mul]; ring
  · simp [riccatiAnsatzMatrix_mul_apply, hij, Matrix.one_apply_ne hij, smul_eq_mul]; ring
/-- Any solution `(kd, ko)` of `IsUnscaledRiccatiPairSol` yields `IsMatrixRiccatiSol`. -/
theorem IsUnscaledRiccatiPairSol.isMatrixRiccatiSol {N : ℕ} {pbar ν T : ℝ} {kd ko : ℝ → ℝ}
    (h : IsUnscaledRiccatiPairSol N pbar ν T kd ko) :
    IsMatrixRiccatiSol N pbar ν T (fun t ↦ Ans[N,kd t,ko t]) := by
  rw [isUnscaledRiccatiPairSol_iff] at h; rw [isMatrixRiccatiSol_iff]
  refine ⟨continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_,
    by ext i j; simp [riccatiAnsatzMatrix_apply, h.2.2.1, h.2.2.2.1], fun t ht i j ↦ ?_⟩
  · by_cases hij : i = j <;> simp [riccatiAnsatzMatrix_apply, hij, h.1, h.2.1]
  · rw [riccatiAnsatzMatrix_riccati_rhs]; by_cases hij : i = j
    · subst hij; simpa using (h.2.2.2.2 t ht).1
    · simpa [riccatiAnsatzMatrix_apply, hij] using (h.2.2.2.2 t ht).2
/-- Converse ansatz reduction for `2 ≤ N`. -/
theorem isUnscaledRiccatiPairSol_of_isMatrixRiccatiSol {N : ℕ} (hN : 2 ≤ N) {pbar ν T : ℝ}
    {kd ko : ℝ → ℝ} (h : IsMatrixRiccatiSol N pbar ν T (fun t ↦ Ans[N,kd t,ko t])) :
    IsUnscaledRiccatiPairSol N pbar ν T kd ko := by
  rw [isMatrixRiccatiSol_iff] at h; rw [isUnscaledRiccatiPairSol_iff]
  let i₀ : Fin N := ⟨0, by omega⟩; let j₀ : Fin N := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  have hkd_eq : kd = fun t ↦ Ans[N,kd t,ko t] i₀ i₀ := by ext t; simp
  have hko_eq : ko = fun t ↦ Ans[N,kd t,ko t] i₀ j₀ := by ext t; simp [hij]
  refine ⟨hkd_eq ▸ continuousOn_pi.mp (continuousOn_pi.mp h.1 i₀) i₀,
    hko_eq ▸ continuousOn_pi.mp (continuousOn_pi.mp h.1 i₀) j₀,
    by simpa using congr_fun (congr_fun h.2.1 i₀) i₀,
    by simpa [hij] using congr_fun (congr_fun h.2.1 i₀) j₀, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hd := h.2.2 t ht i₀ i₀
    rw [← hkd_eq, riccatiAnsatzMatrix_riccati_rhs] at hd; simpa using hd
  · have hd := h.2.2 t ht i₀ j₀
    rw [← hko_eq, riccatiAnsatzMatrix_riccati_rhs] at hd; simpa [hij] using hd
/-- Full ansatz equivalence for `2 ≤ N`. -/
theorem isMatrixRiccatiSol_riccatiAnsatzMatrix_iff {N : ℕ} (hN : 2 ≤ N) {pbar ν T : ℝ}
    {kd ko : ℝ → ℝ} : IsMatrixRiccatiSol N pbar ν T (fun t ↦ Ans[N,kd t,ko t]) ↔
      IsUnscaledRiccatiPairSol N pbar ν T kd ko :=
  ⟨isUnscaledRiccatiPairSol_of_isMatrixRiccatiSol hN, IsUnscaledRiccatiPairSol.isMatrixRiccatiSol⟩
/-- Finite-population scaling factor `α(N) = (N - 1) / N`. -/
noncomputable def riccatiScaleAlpha (N : ℕ) : ℝ := ((N : ℝ) - 1) / (N : ℝ)
/-- Defining equality for `riccatiScaleAlpha`. -/
theorem riccatiScaleAlpha_def : riccatiScaleAlpha = fun N : ℕ ↦ ((N : ℝ) - 1) / (N : ℝ) := by rfl
/-- Evaluation of `riccatiScaleAlpha`. -/
@[simp, grind =] theorem riccatiScaleAlpha_apply (N : ℕ) :
    riccatiScaleAlpha N = ((N : ℝ) - 1) / (N : ℝ) := by rfl
local notation "SRicD[" N "," p "," ν "," d "," o "]" => -(-2 * p * riccatiScaleAlpha N *
  (d - o / (N : ℝ)) - ν⁻¹ * (d ^ 2 + riccatiScaleAlpha N / (N : ℝ) * o ^ 2) + 1)
local notation "SRicO[" N "," p "," ν "," d "," o "]" => -(2 * p * (d - o / (N : ℝ)) -
  ν⁻¹ * (2 * d * o + riccatiScaleAlpha N * o ^ 2 - (N : ℝ)⁻¹ * o ^ 2))
/-- $N$-scaled Riccati ODE system on `[0, T]` obtained via `kd ← N * kd` and `ko ← N^2 * ko`. -/
def IsScaledRiccatiPairSol (N : ℕ) (pbar ν T : ℝ) (kd ko : ℝ → ℝ) : Prop :=
  ContinuousOn kd (Icc 0 T) ∧ ContinuousOn ko (Icc 0 T) ∧ kd T = 0 ∧ ko T = 0 ∧
    ∀ t ∈ Ioo 0 T,
      HasDerivAt kd SRicD[N,pbar,ν,kd t,ko t] t ∧ HasDerivAt ko SRicO[N,pbar,ν,kd t,ko t] t
/-- Defining equality for `IsScaledRiccatiPairSol`. -/
theorem isScaledRiccatiPairSol_def (N) (pbar ν T) (kd ko) :
    IsScaledRiccatiPairSol N pbar ν T kd ko = (ContinuousOn kd (Icc 0 T) ∧
      ContinuousOn ko (Icc 0 T) ∧ kd T = 0 ∧ ko T = 0 ∧ ∀ t ∈ Ioo 0 T,
        HasDerivAt kd SRicD[N,pbar,ν,kd t,ko t] t ∧
        HasDerivAt ko SRicO[N,pbar,ν,kd t,ko t] t) := by rfl
/-- Characterization of `IsScaledRiccatiPairSol`. -/
@[simp, grind =] theorem isScaledRiccatiPairSol_iff {N pbar ν T kd ko} :
    IsScaledRiccatiPairSol N pbar ν T kd ko ↔ ContinuousOn kd (Icc 0 T) ∧
      ContinuousOn ko (Icc 0 T) ∧ kd T = 0 ∧ ko T = 0 ∧ ∀ t ∈ Ioo 0 T,
        HasDerivAt kd SRicD[N,pbar,ν,kd t,ko t] t ∧
        HasDerivAt ko SRicO[N,pbar,ν,kd t,ko t] t := by rfl
/-- Equivalence between unscaled `(kd_u, ko_u)` and $N$-scaled `(N * kd_u, N^2 * ko_u)`. -/
theorem isScaledRiccatiPairSol_iff_isUnscaledRiccatiPairSol {N : ℕ} [NeZero N] {pbar ν T : ℝ}
    {kd_u ko_u : ℝ → ℝ} :
    IsScaledRiccatiPairSol N pbar ν T (fun t ↦ (N : ℝ) * kd_u t) (fun t ↦ (N : ℝ) ^ 2 * ko_u t) ↔
      IsUnscaledRiccatiPairSol N pbar ν T kd_u ko_u := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hN
  rw [isScaledRiccatiPairSol_iff, isUnscaledRiccatiPairSol_iff_simplified]
  refine ⟨fun ⟨hc1, hc2, hT1, hT2, hode⟩ ↦ ?_, fun ⟨hc1, hc2, hT1, hT2, hode⟩ ↦ ?_⟩
  · have hkd : (fun t ↦ (N : ℝ)⁻¹ * ((N : ℝ) * kd_u t)) = kd_u := by ext t; field_simp [hN]
    have hko : (fun t ↦ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ 2 * ko_u t)) = ko_u := by
      ext t; field_simp [hN2]
    refine ⟨hkd ▸ continuousOn_const.mul hc1, hko ▸ continuousOn_const.mul hc2,
      (mul_eq_zero.mp hT1).resolve_left hN, (mul_eq_zero.mp hT2).resolve_left hN2, fun t ht ↦
      ⟨(hkd ▸ (hode t ht).1.const_mul (N : ℝ)⁻¹).congr_deriv (by simp; field_simp [hN]),
        (hko ▸ (hode t ht).2.const_mul ((N : ℝ) ^ 2)⁻¹).congr_deriv
          (by simp; field_simp [hN]; ring)⟩⟩
  · refine ⟨continuousOn_const.mul hc1, continuousOn_const.mul hc2, by simp [hT1], by simp [hT2],
      fun t ht ↦ ⟨((hode t ht).1.const_mul (N : ℝ)).congr_deriv (by simp; field_simp [hN]),
        ((hode t ht).2.const_mul ((N : ℝ) ^ 2)).congr_deriv (by simp; field_simp [hN]; ring)⟩⟩
/-- Microscopic $N$-scaled Riccati feedback control operator `R_i[v]`. -/
noncomputable def microRiccatiCtrl {d N : ℕ} (ν kd ko : ℝ) (v : Fin N → ℝ^[d])
    (i : Fin N) : ℝ^[d] := -ν⁻¹ • ((kd - ko / (N : ℝ)) • v i + (ko / (N : ℝ)) • ∑ j : Fin N, v j)
/-- Defining equality for `microRiccatiCtrl`. -/
theorem microRiccatiCtrl_def {d N : ℕ} (ν kd ko : ℝ) : microRiccatiCtrl (d := d) (N := N) ν kd ko =
    fun v i ↦ -ν⁻¹ • ((kd - ko / (N : ℝ)) • v i + (ko / (N : ℝ)) • ∑ j : Fin N, v j) := by rfl
/-- Pointwise evaluation of `microRiccatiCtrl`. -/
@[simp, grind =] theorem microRiccatiCtrl_apply {d N} (ν kd ko : ℝ) (v : Fin N → ℝ^[d]) (i) :
    microRiccatiCtrl ν kd ko v i =
      -ν⁻¹ • ((kd - ko / (N : ℝ)) • v i + (ko / (N : ℝ)) • ∑ j, v j) := by rfl
/-- Equivalence between `microRiccatiCtrl` under `(N * kd_u, N^2 * ko_u)` and matrix feedback. -/
theorem microRiccatiCtrl_scaled_eq {d N : ℕ} (ν kd_u ko_u : ℝ) (w : Fin N → ℝ^[d]) (i : Fin N) :
    microRiccatiCtrl ν ((N : ℝ) * kd_u) ((N : ℝ) ^ 2 * ko_u) w i =
      -((N : ℝ) / ν) • ∑ j : Fin N, Ans[N,kd_u,ko_u] i j • w j := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have herase : (∑ j ∈ Finset.univ.erase i, Ans[N,kd_u,ko_u] i j • w j) =
      ko_u • ∑ j ∈ Finset.univ.erase i, w j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
  rw [microRiccatiCtrl_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), herase]
  simp only [riccatiAnsatzMatrix_apply, ↓reduceIte]
  ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hN]; ring
/-- Rearranged linear dynamics under `microRiccatiCtrl`. -/
theorem linearDrift_add_microRiccatiCtrl_eq {d N : ℕ} (pbar ν kd ko : ℝ) (w : Fin N → ℝ^[d])
    (i : Fin N) : (N : ℝ)⁻¹ • (∑ j : Fin N, pbar • (w j - w i)) + microRiccatiCtrl ν kd ko w i =
      ((pbar - ko / ν) * (N : ℝ)⁻¹) • (∑ j : Fin N, w j) -
        (pbar + kd / ν - ko / (ν * (N : ℝ))) • w i := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  simp only [microRiccatiCtrl_apply, smul_sub, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ]
  ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hN]; ring
/-- Closed-form weighted Riccati sum profile `s(t) = √ν * tanh((T - t) / √ν)`. -/
noncomputable def riccatiSumProfile (ν T t : ℝ) : ℝ := sqrt ν * tanh ((T - t) / sqrt ν)
/-- Defining equality for `riccatiSumProfile`. -/
theorem riccatiSumProfile_def (ν T : ℝ) :
    riccatiSumProfile ν T = fun t ↦ sqrt ν * tanh ((T - t) / sqrt ν) := by rfl
/-- Evaluation of `riccatiSumProfile`. -/
@[simp, grind =] theorem riccatiSumProfile_apply (ν T t : ℝ) :
    riccatiSumProfile ν T t = sqrt ν * tanh ((T - t) / sqrt ν) := by rfl
/-- Terminal value `riccatiSumProfile ν T T = 0`. -/
theorem riccatiSumProfile_self (ν T : ℝ) : riccatiSumProfile ν T T = 0 := by simp
private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'; rw [funext tanh_eq_sinh_div_cosh]
  exact ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) hc).congr_deriv (by field_simp [hc])
private lemma contDiff_tanh : ContDiff ℝ (⊤ : ℕ∞) tanh :=
  (funext tanh_eq_sinh_div_cosh : tanh = _).symm ▸
    contDiff_sinh.div contDiff_cosh fun x ↦ (cosh_pos x).ne'
/-- `riccatiSumProfile ν T` is smooth on `ℝ`. -/
theorem contDiff_riccatiSumProfile (ν T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (riccatiSumProfile ν T) :=
  contDiff_const.mul (contDiff_tanh.comp ((contDiff_const.sub contDiff_id).div_const _))
/-- `riccatiSumProfile ν T t` is nonnegative for all `t ≤ T`. -/
theorem riccatiSumProfile_nonneg {ν T t : ℝ} (ht : t ≤ T) : 0 ≤ riccatiSumProfile ν T t :=
  mul_nonneg (sqrt_nonneg ν) <| tanh_eq_sinh_div_cosh _ ▸
    div_nonneg (sinh_nonneg_iff.mpr (div_nonneg (sub_nonneg.mpr ht) (sqrt_nonneg ν)))
      (cosh_pos _).le
/-- `riccatiSumProfile ν T` solves `-s'(t) = 1 - s(t)^2 / ν` everywhere on `ℝ` when `0 < ν`. -/
theorem hasDerivAt_riccatiSumProfile {ν : ℝ} (hν : 0 < ν) (T t : ℝ) :
    HasDerivAt (riccatiSumProfile ν T) (riccatiSumProfile ν T t ^ 2 / ν - 1) t := by
  have hsq : sqrt ν ≠ 0 := (sqrt_pos.mpr hν).ne'
  refine (((hasDerivAt_tanh _).comp t (by simpa [div_eq_mul_inv] using
    ((hasDerivAt_id t).const_sub T).div_const (sqrt ν) :
      HasDerivAt (fun s ↦ (T - s) / sqrt ν) (-(sqrt ν)⁻¹) t)).const_mul (sqrt ν)).congr_deriv ?_
  rw [riccatiSumProfile_apply, mul_pow, sq_sqrt hν.le]; field_simp [hsq, hν.ne']; ring
/-- Backward uniqueness on `[a, b]` for a scalar linear ODE `Δ' = q * Δ` with `Δ b = 0`. -/
theorem eqOn_Icc_of_hasDerivAt_mul_of_eq_right {a b : ℝ} {Δ q : ℝ → ℝ}
    (hΔ : ContinuousOn Δ (Icc a b)) (hq : ContinuousOn q (Icc a b)) (hb : Δ b = 0)
    (hode : ∀ t ∈ Ioo a b, HasDerivAt Δ (q t * Δ t) t) : EqOn Δ 0 (Icc a b) := by
  intro t₀ ht₀; have hab : a ≤ b := ht₀.1.trans ht₀.2
  rcases eq_or_lt_of_le ht₀.2 with rfl | hlt; · exact hb
  let P : ℝ → ℝ := fun t ↦ ∫ r in a..t, q r
  have hq_int : IntervalIntegrable q volume a b := hq.intervalIntegrable_of_Icc hab
  have hP_cont : ContinuousOn P (Icc a b) := by simpa only [P, uIcc_of_le hab] using
    intervalIntegral.continuousOn_primitive_interval' hq_int left_mem_uIcc
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Δ t * exp (-P t)) (fun _ ↦ 0) hlt
    ((hΔ.mul (continuous_exp.comp_continuousOn hP_cont.neg)).mono (Icc_subset_Icc_left ht₀.1))
    fun t ht ↦ by
      have ht_ab : t ∈ Ioo a b := ⟨ht₀.1.trans_lt ht.1, ht.2⟩
      exact ((hode t ht_ab).mul (intervalIntegral.integral_hasDerivAt_right (hq_int.mono_set
          (uIcc_subset_uIcc_left (by simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self ht_ab)))
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hq.mono Ioo_subset_Icc_self) t ht_ab)
        (hq.continuousAt (Icc_mem_nhds ht_ab.1 ht_ab.2))).neg.exp).congr_deriv (by ring)
  have hnum := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
  rw [show Δ b * exp (-P b) = 0 by simp [hb], zero_sub, neg_eq_zero] at hnum
  exact (mul_eq_zero.mp hnum).resolve_right (exp_ne_zero _)
/-- Uniqueness of the scalar Riccati ODE `s'(t) = s(t)^2 / ν - 1` on `[0, T]` with `s T = 0`. -/
theorem eqOn_riccatiSumProfile_of_hasDerivAt {ν T : ℝ} (hν : 0 < ν) {s : ℝ → ℝ}
    (hs : ContinuousOn s (Icc 0 T)) (hsT : s T = 0)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt s (s t ^ 2 / ν - 1) t) :
    EqOn s (riccatiSumProfile ν T) (Icc 0 T) := fun t ht ↦
  sub_eq_zero.mp <| eqOn_Icc_of_hasDerivAt_mul_of_eq_right
    (Δ := fun r ↦ s r - riccatiSumProfile ν T r) (q := fun r ↦ (s r + riccatiSumProfile ν T r) / ν)
    (hs.sub (contDiff_riccatiSumProfile ν T).continuous.continuousOn)
    ((hs.add (contDiff_riccatiSumProfile ν T).continuous.continuousOn).div_const ν)
    (by simp [hsT]) (fun r hr ↦ ((hode r hr).sub
      (hasDerivAt_riccatiSumProfile hν T r)).congr_deriv (by field_simp [hν.ne']; ring)) ht
/-- Weighted sum `kd(t) + α(N) * ko(t)` satisfies `-s'(t) = 1 - s(t)^2 / ν` with `s(T) = 0`. -/
theorem IsScaledRiccatiPairSol.hasDerivAt_weightedSum {N : ℕ} {pbar ν T : ℝ} {kd ko : ℝ → ℝ}
    (h : IsScaledRiccatiPairSol N pbar ν T kd ko) :
    ContinuousOn (fun t ↦ kd t + riccatiScaleAlpha N * ko t) (Icc 0 T) ∧
      kd T + riccatiScaleAlpha N * ko T = 0 ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ kd s + riccatiScaleAlpha N * ko s)
        ((kd t + riccatiScaleAlpha N * ko t) ^ 2 / ν - 1) t := by
  rw [isScaledRiccatiPairSol_iff] at h
  exact ⟨h.1.add (continuousOn_const.mul h.2.1), by simp [h.2.2.1, h.2.2.2.1], fun t ht ↦
    ((h.2.2.2.2 t ht).1.add ((h.2.2.2.2 t ht).2.const_mul (riccatiScaleAlpha N))).congr_deriv
      (by ring)⟩
/-- Exact identification `kd(t) + α(N) * ko(t) = riccatiSumProfile ν T t` on `[0, T]`. -/
theorem IsScaledRiccatiPairSol.weightedSum_eq_riccatiSumProfile {N : ℕ} {pbar ν T : ℝ}
    {kd ko : ℝ → ℝ} (hν : 0 < ν) (h : IsScaledRiccatiPairSol N pbar ν T kd ko) :
    ∀ t ∈ Icc 0 T, kd t + riccatiScaleAlpha N * ko t = riccatiSumProfile ν T t :=
  let ⟨hc, hT, hd⟩ := h.hasDerivAt_weightedSum; eqOn_riccatiSumProfile_of_hasDerivAt hν hc hT hd
/-- Global closed-form solution for the mean-field diagonal Riccati gain `kd`. -/
noncomputable def meanFieldKd (pbar ν T t : ℝ) : ℝ :=
  sinh (sqrt (pbar ^ 2 + ν⁻¹) * (T - t)) /
    (sqrt (pbar ^ 2 + ν⁻¹) * cosh (sqrt (pbar ^ 2 + ν⁻¹) * (T - t)) +
      pbar * sinh (sqrt (pbar ^ 2 + ν⁻¹) * (T - t)))
/-- Defining equality for `meanFieldKd`. -/
theorem meanFieldKd_def (pbar ν T : ℝ) : meanFieldKd pbar ν T = fun t ↦
    sinh (sqrt (pbar ^ 2 + ν⁻¹) * (T - t)) /
      (sqrt (pbar ^ 2 + ν⁻¹) * cosh (sqrt (pbar ^ 2 + ν⁻¹) * (T - t)) +
        pbar * sinh (sqrt (pbar ^ 2 + ν⁻¹) * (T - t))) := by rfl
/-- Evaluation of `meanFieldKd`. -/
@[simp, grind =] theorem meanFieldKd_apply (pbar ν T t : ℝ) : meanFieldKd pbar ν T t =
    sinh (sqrt (pbar ^ 2 + ν⁻¹) * (T - t)) /
      (sqrt (pbar ^ 2 + ν⁻¹) * cosh (sqrt (pbar ^ 2 + ν⁻¹) * (T - t)) +
        pbar * sinh (sqrt (pbar ^ 2 + ν⁻¹) * (T - t))) := by rfl
/-- Terminal value `meanFieldKd pbar ν T T = 0`. -/
theorem meanFieldKd_self (pbar ν T : ℝ) : meanFieldKd pbar ν T T = 0 := by
  simp [meanFieldKd_apply]
/-- Global closed-form solution for the mean-field off-diagonal Riccati gain `ko`. -/
noncomputable def meanFieldKo (pbar ν T t : ℝ) : ℝ :=
  riccatiSumProfile ν T t - meanFieldKd pbar ν T t
/-- Defining equality for `meanFieldKo`. -/
theorem meanFieldKo_def (pbar ν T : ℝ) :
    meanFieldKo pbar ν T = fun t ↦ riccatiSumProfile ν T t - meanFieldKd pbar ν T t := by rfl
/-- Evaluation of `meanFieldKo`. -/
@[simp, grind =] theorem meanFieldKo_apply (pbar ν T t : ℝ) :
    meanFieldKo pbar ν T t = riccatiSumProfile ν T t - meanFieldKd pbar ν T t := by rfl
/-- Terminal value `meanFieldKo pbar ν T T = 0`. -/
theorem meanFieldKo_self (pbar ν T : ℝ) : meanFieldKo pbar ν T T = 0 := by
  simp [meanFieldKo_apply]
private lemma meanFieldKd_denom_pos {pbar ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    0 < sqrt (pbar ^ 2 + ν⁻¹) * cosh x + pbar * sinh x := by
  set η := sqrt (pbar ^ 2 + ν⁻¹)
  have hη_sq : η ^ 2 = pbar ^ 2 + ν⁻¹ := sq_sqrt (by positivity)
  have hη_pos : 0 < η := sqrt_pos.mpr (by positivity)
  have habs_pbar : |pbar| < η := by
    rw [← sq_lt_sq₀ (abs_nonneg pbar) hη_pos.le, sq_abs, hη_sq]; linarith [inv_pos.mpr hν]
  have habs_sinh : |sinh x| ≤ cosh x := by
    rw [← sq_le_sq₀ (abs_nonneg _) (cosh_pos x).le, sq_abs, cosh_sq]; linarith
  have hprod : -(pbar * sinh x) ≤ |pbar| * cosh x := (neg_le_abs _).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left habs_sinh (abs_nonneg _)))
  linarith [mul_lt_mul_of_pos_right habs_pbar (cosh_pos x)]
/-- `meanFieldKd pbar ν T` is smooth on `ℝ` whenever `0 < ν`. -/
theorem contDiff_meanFieldKd {pbar ν : ℝ} (hν : 0 < ν) (T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (meanFieldKd pbar ν T) := by
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ sqrt (pbar ^ 2 + ν⁻¹) * (T - t)) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  exact harg.sinh.div ((contDiff_const.mul harg.cosh).add (contDiff_const.mul harg.sinh))
    fun _ ↦ (meanFieldKd_denom_pos hν _).ne'
/-- `meanFieldKo pbar ν T` is smooth on `ℝ` whenever `0 < ν`. -/
theorem contDiff_meanFieldKo {pbar ν : ℝ} (hν : 0 < ν) (T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (meanFieldKo pbar ν T) :=
  (contDiff_riccatiSumProfile ν T).sub (contDiff_meanFieldKd hν T)
/-- Strict positivity `0 < meanFieldKd pbar ν T t` for all `t < T` when `0 < ν`. -/
theorem meanFieldKd_pos {pbar ν T t : ℝ} (hν : 0 < ν) (ht : t < T) : 0 < meanFieldKd pbar ν T t :=
  div_pos (sinh_pos_iff.mpr (mul_pos (sqrt_pos.mpr (by positivity)) (sub_pos.mpr ht)))
    (meanFieldKd_denom_pos hν _)
/-- Nonnegativity `0 ≤ meanFieldKd pbar ν T t` for all `t ≤ T` when `0 < ν`. -/
theorem meanFieldKd_nonneg {pbar ν T t : ℝ} (hν : 0 < ν) (ht : t ≤ T) :
    0 ≤ meanFieldKd pbar ν T t := by
  rcases eq_or_lt_of_le ht with rfl | hlt; · simp
  exact (meanFieldKd_pos hν hlt).le
/-- Exact derivative of `meanFieldKd` everywhere on `ℝ` when `0 < ν`. -/
theorem hasDerivAt_meanFieldKd {pbar ν : ℝ} (hν : 0 < ν) (T t : ℝ) :
    HasDerivAt (meanFieldKd pbar ν T)
      (2 * pbar * meanFieldKd pbar ν T t + meanFieldKd pbar ν T t ^ 2 / ν - 1) t := by
  set η := sqrt (pbar ^ 2 + ν⁻¹)
  have hη_sq : η ^ 2 = pbar ^ 2 + ν⁻¹ := sq_sqrt (by positivity)
  let x : ℝ → ℝ := fun s ↦ η * (T - s)
  have hx : HasDerivAt x (-η) t := by simpa using ((hasDerivAt_id t).const_sub T).const_mul η
  set S := sinh (x t); set C := cosh (x t); set D := η * C + pbar * S
  have hD_ne : D ≠ 0 := (meanFieldKd_denom_pos hν (x t)).ne'
  refine (hx.sinh.div ((hx.cosh.const_mul η).add (hx.sinh.const_mul pbar)) hD_ne).congr_deriv ?_
  rw [meanFieldKd_apply]; dsimp only [Pi.add_apply]
  change (C * (-η) * D - S * (η * (S * (-η)) + pbar * (C * (-η)))) / D ^ 2 =
    2 * pbar * (S / D) + (S / D) ^ 2 / ν - 1
  have hν_eta : η ^ 2 * ν = pbar ^ 2 * ν + 1 := by rw [hη_sq]; field_simp [hν.ne']
  have hpoly : (C * (-η) * D - S * (η * (S * (-η)) + pbar * (C * (-η)))) * ν =
      2 * pbar * ν * S * D + S ^ 2 - ν * D ^ 2 := by
    dsimp only [D]; linear_combination S ^ 2 * hν_eta
  field_simp [hD_ne, hν.ne']; linarith
/-- Exact derivative of `meanFieldKo` everywhere on `ℝ` when `0 < ν`. -/
theorem hasDerivAt_meanFieldKo {pbar ν : ℝ} (hν : 0 < ν) (T t : ℝ) :
    HasDerivAt (meanFieldKo pbar ν T) (-2 * pbar * meanFieldKd pbar ν T t +
      meanFieldKo pbar ν T t / ν * (2 * meanFieldKd pbar ν T t + meanFieldKo pbar ν T t)) t := by
  refine ((hasDerivAt_riccatiSumProfile hν T t).sub (hasDerivAt_meanFieldKd hν T t)).congr_deriv ?_
  rw [show riccatiSumProfile ν T t = meanFieldKd pbar ν T t + meanFieldKo pbar ν T t by
    simp [meanFieldKo_apply]]; field_simp [hν.ne']; ring
/-- Explicit closed-form $N$-scaled diagonal Riccati gain `kd(t) = kd_∞(t) + N⁻¹ * ko_∞(t)`. -/
noncomputable def scaledRiccatiKd (N : ℕ) (pbar ν T t : ℝ) : ℝ :=
  meanFieldKd pbar ν T t + (N : ℝ)⁻¹ * meanFieldKo pbar ν T t
/-- Terminal value `scaledRiccatiKd N pbar ν T T = 0`. -/
@[simp] theorem scaledRiccatiKd_self (N : ℕ) (pbar ν T : ℝ) : scaledRiccatiKd N pbar ν T T = 0 := by
  simp [scaledRiccatiKd]
/-- Recovery of `meanFieldKd` from `scaledRiccatiKd` and `meanFieldKo`. -/
theorem scaledRiccatiKd_sub_inv_mul_meanFieldKo (N : ℕ) (pbar ν T t : ℝ) :
    scaledRiccatiKd N pbar ν T t - (N : ℝ)⁻¹ * meanFieldKo pbar ν T t = meanFieldKd pbar ν T t := by
  simp [scaledRiccatiKd]
/-- Weighted sum identity `scaledRiccatiKd + α(N) * meanFieldKo = riccatiSumProfile`. -/
theorem scaledRiccatiKd_add_weighted {N : ℕ} [NeZero N] (pbar ν T t : ℝ) :
    scaledRiccatiKd N pbar ν T t + riccatiScaleAlpha N * meanFieldKo pbar ν T t =
      riccatiSumProfile ν T t := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  dsimp only [scaledRiccatiKd, riccatiScaleAlpha]
  rw [show meanFieldKd pbar ν T t + (N : ℝ)⁻¹ * meanFieldKo pbar ν T t +
      ((N : ℝ) - 1) / (N : ℝ) * meanFieldKo pbar ν T t =
      meanFieldKd pbar ν T t + meanFieldKo pbar ν T t by field_simp [hN]; ring]
  simp [meanFieldKo_apply]
/-- `scaledRiccatiKd N pbar ν T` is smooth on `ℝ` whenever `0 < ν`. -/
theorem contDiff_scaledRiccatiKd (N : ℕ) {pbar ν : ℝ} (hν : 0 < ν) (T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledRiccatiKd N pbar ν T) :=
  (contDiff_meanFieldKd hν T).add (contDiff_const.mul (contDiff_meanFieldKo hν T))
/-- Explicit closed-form unscaled diagonal Riccati gain `N⁻¹ * scaledRiccatiKd`. -/
noncomputable def unscaledRiccatiKd (N : ℕ) (pbar ν T t : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * scaledRiccatiKd N pbar ν T t
/-- Terminal value `unscaledRiccatiKd N pbar ν T T = 0`. -/
@[simp] theorem unscaledRiccatiKd_self (N : ℕ) (pbar ν T : ℝ) :
    unscaledRiccatiKd N pbar ν T T = 0 := by
  simp [unscaledRiccatiKd]
/-- Rescaling identity `(N : ℝ) * unscaledRiccatiKd = scaledRiccatiKd` for `NeZero N`. -/
theorem mul_unscaledRiccatiKd {N : ℕ} [NeZero N] (pbar ν T t : ℝ) :
    (N : ℝ) * unscaledRiccatiKd N pbar ν T t = scaledRiccatiKd N pbar ν T t := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [unscaledRiccatiKd, mul_inv_cancel_left₀ hN]
/-- `unscaledRiccatiKd N pbar ν T` is smooth on `ℝ` whenever `0 < ν`. -/
theorem contDiff_unscaledRiccatiKd (N : ℕ) {pbar ν : ℝ} (hν : 0 < ν) (T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (unscaledRiccatiKd N pbar ν T) :=
  contDiff_const.mul (contDiff_scaledRiccatiKd N hν T)
/-- Explicit closed-form unscaled off-diagonal Riccati gain `(N ^ 2)⁻¹ * meanFieldKo`. -/
noncomputable def unscaledRiccatiKo (N : ℕ) (pbar ν T t : ℝ) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * meanFieldKo pbar ν T t
/-- Terminal value `unscaledRiccatiKo N pbar ν T T = 0`. -/
@[simp] theorem unscaledRiccatiKo_self (N : ℕ) (pbar ν T : ℝ) :
    unscaledRiccatiKo N pbar ν T T = 0 := by
  simp [unscaledRiccatiKo]
/-- Rescaling identity `(N : ℝ) ^ 2 * unscaledRiccatiKo = meanFieldKo` for `NeZero N`. -/
theorem sq_mul_unscaledRiccatiKo {N : ℕ} [NeZero N] (pbar ν T t : ℝ) :
    (N : ℝ) ^ 2 * unscaledRiccatiKo N pbar ν T t = meanFieldKo pbar ν T t := by
  have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  simp [unscaledRiccatiKo, mul_inv_cancel_left₀ hN2]
/-- `unscaledRiccatiKo N pbar ν T` is smooth on `ℝ` whenever `0 < ν`. -/
theorem contDiff_unscaledRiccatiKo (N : ℕ) {pbar ν : ℝ} (hν : 0 < ν) (T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (unscaledRiccatiKo N pbar ν T) :=
  contDiff_const.mul (contDiff_meanFieldKo hν T)
/-- Explicit closed-form finite-`N` matrix Riccati solution `Ans[N, kd_u, ko_u]`. -/
noncomputable def riccatiMatrixSol (N : ℕ) (pbar ν T t : ℝ) : Mat[N] :=
  Ans[N, unscaledRiccatiKd N pbar ν T t, unscaledRiccatiKo N pbar ν T t]
/-- Terminal value `riccatiMatrixSol N pbar ν T T = 0`. -/
@[simp] theorem riccatiMatrixSol_self (N : ℕ) (pbar ν T : ℝ) :
    riccatiMatrixSol N pbar ν T T = 0 := by
  ext i j; by_cases hij : i = j <;> simp [riccatiMatrixSol, hij]
/-- Symmetry of `riccatiMatrixSol`. -/
theorem isSymm_riccatiMatrixSol (N : ℕ) (pbar ν T t : ℝ) :
    (riccatiMatrixSol N pbar ν T t).IsSymm :=
  isSymm_riccatiAnsatzMatrix N _ _
/-- Diagonal entries of `riccatiMatrixSol`. -/
@[simp] theorem riccatiMatrixSol_diag (N : ℕ) (pbar ν T t : ℝ) (i : Fin N) :
    riccatiMatrixSol N pbar ν T t i i = unscaledRiccatiKd N pbar ν T t := by
  simp [riccatiMatrixSol]
/-- Off-diagonal entries of `riccatiMatrixSol`. -/
theorem riccatiMatrixSol_offDiag (N : ℕ) (pbar ν T t : ℝ) {i j : Fin N} (hij : i ≠ j) :
    riccatiMatrixSol N pbar ν T t i j = unscaledRiccatiKo N pbar ν T t := by
  simp [riccatiMatrixSol, hij]
/-- Explicit `(scaledRiccatiKd, meanFieldKo)` solves `IsScaledRiccatiPairSol` for `NeZero N` and
`0 < ν`. -/
theorem isScaledRiccatiPairSol_scaledRiccati {N : ℕ} [NeZero N] {pbar ν T : ℝ} (hν : 0 < ν) :
    IsScaledRiccatiPairSol N pbar ν T (scaledRiccatiKd N pbar ν T) (meanFieldKo pbar ν T) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [isScaledRiccatiPairSol_iff]
  refine ⟨(contDiff_scaledRiccatiKd N hν T).continuous.continuousOn,
    (contDiff_meanFieldKo hν T).continuous.continuousOn,
    scaledRiccatiKd_self N pbar ν T, meanFieldKo_self pbar ν T, fun t _ ↦ ⟨?_, ?_⟩⟩
  · refine ((hasDerivAt_meanFieldKd hν T t).add
      ((hasDerivAt_meanFieldKo hν T t).const_mul (N : ℝ)⁻¹)).congr_deriv ?_
    dsimp only [scaledRiccatiKd, riccatiScaleAlpha]
    field_simp [hN, hν.ne']; ring
  · refine (hasDerivAt_meanFieldKo hν T t).congr_deriv ?_
    dsimp only [scaledRiccatiKd, riccatiScaleAlpha]
    field_simp [hN, hν.ne']; ring
/-- Existence of an $N$-scaled Riccati pair solution for `NeZero N` and `0 < ν`. -/
theorem exists_isScaledRiccatiPairSol {N : ℕ} [NeZero N] {pbar ν T : ℝ} (hν : 0 < ν) :
    ∃ kd ko, IsScaledRiccatiPairSol N pbar ν T kd ko :=
  ⟨_, _, isScaledRiccatiPairSol_scaledRiccati hν⟩
/-- Explicit `(unscaledRiccatiKd, unscaledRiccatiKo)` solves `IsUnscaledRiccatiPairSol` for
`NeZero N` and `0 < ν`. -/
theorem isUnscaledRiccatiPairSol_unscaledRiccati {N : ℕ} [NeZero N] {pbar ν T : ℝ} (hν : 0 < ν) :
    IsUnscaledRiccatiPairSol N pbar ν T
      (unscaledRiccatiKd N pbar ν T) (unscaledRiccatiKo N pbar ν T) := by
  rw [← isScaledRiccatiPairSol_iff_isUnscaledRiccatiPairSol]
  simpa only [mul_unscaledRiccatiKd, sq_mul_unscaledRiccatiKo] using
    isScaledRiccatiPairSol_scaledRiccati (N := N) (pbar := pbar) (T := T) hν
/-- Existence of an unscaled Riccati pair solution for `NeZero N` and `0 < ν`. -/
theorem exists_isUnscaledRiccatiPairSol {N : ℕ} [NeZero N] {pbar ν T : ℝ} (hν : 0 < ν) :
    ∃ kd ko, IsUnscaledRiccatiPairSol N pbar ν T kd ko :=
  ⟨_, _, isUnscaledRiccatiPairSol_unscaledRiccati hν⟩
/-- Explicit `riccatiMatrixSol` solves `IsMatrixRiccatiSol` for `NeZero N` and `0 < ν`. -/
theorem isMatrixRiccatiSol_riccatiMatrixSol {N : ℕ} [NeZero N] {pbar ν T : ℝ} (hν : 0 < ν) :
    IsMatrixRiccatiSol N pbar ν T (riccatiMatrixSol N pbar ν T) :=
  (isUnscaledRiccatiPairSol_unscaledRiccati hν).isMatrixRiccatiSol
/-- Existence of a matrix differential Riccati solution for `NeZero N` and `0 < ν`. -/
theorem exists_isMatrixRiccatiSol {N : ℕ} [NeZero N] {pbar ν T : ℝ} (hν : 0 < ν) :
    ∃ K, IsMatrixRiccatiSol N pbar ν T K :=
  ⟨_, isMatrixRiccatiSol_riccatiMatrixSol hν⟩
private lemma matrix_abs_sum_mul_left_le {ι : Type*} [Fintype ι] (D M : Matrix ι ι ℝ)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i j, |M i j| ≤ R) :
    |∑ i : ι, ∑ j : ι, D i j * (D * M) i j| ≤
      (Fintype.card ι : ℝ) * R * ∑ i : ι, ∑ j : ι, D i j ^ 2 := by
  have h1 : |∑ i : ι, ∑ j : ι, D i j * (D * M) i j| ≤
      R * ∑ i : ι, ∑ j : ι, ∑ k : ι, |D i j| * |D i k| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Matrix.mul_apply, abs_mul]
    refine ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans_eq
      (Finset.mul_sum _ _ _)).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, ← mul_assoc, mul_comm (|D i j| * |D i k|) |M k j|]
    exact mul_le_mul_of_nonneg_right (hR k j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2 : 2 * ∑ i : ι, ∑ j : ι, ∑ k : ι, |D i j| * |D i k| ≤
      2 * ((Fintype.card ι : ℝ) * ∑ i : ι, ∑ j : ι, D i j ^ 2) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    have hpair : ∑ i : ι, ∑ j : ι, ∑ k : ι, 2 * |D i j| * |D i k| ≤
        ∑ i : ι, ∑ j : ι, ∑ k : ι, (D i j ^ 2 + D i k ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
        (two_mul_le_add_sq |D i j| |D i k|).trans_eq (by simp [sq_abs])
    refine hpair.trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [← Finset.mul_sum]; ring
  have h3 : ∑ i : ι, ∑ j : ι, ∑ k : ι, |D i j| * |D i k| ≤
      (Fintype.card ι : ℝ) * ∑ i : ι, ∑ j : ι, D i j ^ 2 := by linarith
  exact h1.trans ((mul_le_mul_of_nonneg_left h3 hR0).trans_eq (by ring))
private lemma matrix_abs_sum_mul_right_le {ι : Type*} [Fintype ι] (D M : Matrix ι ι ℝ)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i j, |M i j| ≤ R) :
    |∑ i : ι, ∑ j : ι, D i j * (M * D) i j| ≤
      (Fintype.card ι : ℝ) * R * ∑ i : ι, ∑ j : ι, D i j ^ 2 := by
  have hL := matrix_abs_sum_mul_left_le Dᵀ Mᵀ hR0 (fun i j ↦ by simpa using hR j i)
  have hsum1 : (∑ i : ι, ∑ j : ι, D i j * (M * D) i j) =
      ∑ j : ι, ∑ i : ι, Dᵀ j i * (Dᵀ * Mᵀ) j i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, ← Matrix.transpose_mul, Matrix.transpose_apply]
  have hsum2 : (∑ i : ι, ∑ j : ι, D i j ^ 2) = ∑ j : ι, ∑ i : ι, Dᵀ j i ^ 2 := by
    rw [Finset.sum_comm]; simp [Matrix.transpose_apply]
  rw [hsum1, hsum2]; exact hL
private lemma matrix_quadODE_eqOn {ι : Type*} [Fintype ι] {a b c : ℝ}
    {A B Q : Matrix ι ι ℝ} {K₁ K₂ : ℝ → Matrix ι ι ℝ}
    (hK₁ : ContinuousOn K₁ (Icc a b)) (hK₂ : ContinuousOn K₂ (Icc a b))
    (hb : K₁ b = K₂ b)
    (hd₁ : ∀ t ∈ Ioo a b, ∀ i j : ι, HasDerivAt (fun s ↦ K₁ s i j)
      ((-(K₁ t * A + Aᵀ * K₁ t - c • (K₁ t * B * K₁ t) + Q)) i j) t)
    (hd₂ : ∀ t ∈ Ioo a b, ∀ i j : ι, HasDerivAt (fun s ↦ K₂ s i j)
      ((-(K₂ t * A + Aᵀ * K₂ t - c • (K₂ t * B * K₂ t) + Q)) i j) t) :
    EqOn K₁ K₂ (Icc a b) := by
  have hK₁ij (i j : ι) : ContinuousOn (fun t ↦ K₁ t i j) (Icc a b) :=
    continuousOn_pi.mp (continuousOn_pi.mp hK₁ i) j
  have hK₂ij (i j : ι) : ContinuousOn (fun t ↦ K₂ t i j) (Icc a b) :=
    continuousOn_pi.mp (continuousOn_pi.mp hK₂ i) j
  obtain ⟨R₁', hR₁'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ (hK₁ij i j).abs)
  obtain ⟨R₂', hR₂'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ (hK₂ij i j).abs)
  let R₁ : ℝ := max R₁' 0; let R₂ : ℝ := max R₂' 0
  have hR₁_bd (t : ℝ) (ht : t ∈ Icc a b) (i j : ι) : |K₁ t i j| ≤ R₁ := by
    refine ((Finset.single_le_sum (fun l _ ↦ abs_nonneg (K₁ t i l)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg (K₁ t k l))
        (Finset.mem_univ i))).trans
      ((Real.le_norm_self _).trans ((hR₁' t ht).trans (le_max_left _ _)))
  have hR₂_bd (t : ℝ) (ht : t ∈ Icc a b) (i j : ι) : |K₂ t i j| ≤ R₂ := by
    refine ((Finset.single_le_sum (fun l _ ↦ abs_nonneg (K₂ t i l)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg (K₂ t k l))
        (Finset.mem_univ i))).trans
      ((Real.le_norm_self _).trans ((hR₂' t ht).trans (le_max_left _ _)))
  let RA : ℝ := ∑ i : ι, ∑ j : ι, |A i j|
  let RB : ℝ := ∑ i : ι, ∑ j : ι, |B i j|
  have hRA_nonneg : 0 ≤ RA :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i j)
  have hRB_nonneg : 0 ≤ RB :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (B i j)
  have hRA_bd (i j : ι) : |A i j| ≤ RA :=
    (Finset.single_le_sum (fun l _ ↦ abs_nonneg (A i l)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg (A k l))
        (Finset.mem_univ i))
  let φ : ℝ → ℝ := fun t ↦ ∑ i : ι, ∑ j : ι, (K₁ t i j - K₂ t i j) ^ 2
  let C : ℝ := 2 * (Fintype.card ι : ℝ) * (2 * RA + |c| * (RB * R₁ + R₂ * RB))
  let g : ℝ → ℝ := fun t ↦ φ t * exp (C * t)
  have hφ_cont : ContinuousOn φ (Icc a b) := continuousOn_finsetSum _ fun i _ ↦
    continuousOn_finsetSum _ fun j _ ↦ ((hK₁ij i j).sub (hK₂ij i j)).pow 2
  have hg_cont : ContinuousOn g (Icc a b) :=
    hφ_cont.mul ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hg_deriv (t : ℝ) (ht : t ∈ Ioo a b) :
      0 ≤ (2 * (-(∑ i, ∑ j, (K₁ t - K₂ t) i j * ((K₁ t - K₂ t) * A) i j) -
        (∑ i, ∑ j, (K₁ t - K₂ t) i j * (Aᵀ * (K₁ t - K₂ t)) i j) +
        c * (∑ i, ∑ j, (K₁ t - K₂ t) i j * ((K₁ t - K₂ t) * (B * K₁ t)) i j) +
        c * (∑ i, ∑ j, (K₁ t - K₂ t) i j * ((K₂ t * B) * (K₁ t - K₂ t)) i j)) + C * φ t) *
        exp (C * t) ∧
      HasDerivAt g ((2 * (-(∑ i, ∑ j, (K₁ t - K₂ t) i j * ((K₁ t - K₂ t) * A) i j) -
        (∑ i, ∑ j, (K₁ t - K₂ t) i j * (Aᵀ * (K₁ t - K₂ t)) i j) +
        c * (∑ i, ∑ j, (K₁ t - K₂ t) i j * ((K₁ t - K₂ t) * (B * K₁ t)) i j) +
        c * (∑ i, ∑ j, (K₁ t - K₂ t) i j * ((K₂ t * B) * (K₁ t - K₂ t)) i j)) + C * φ t) *
        exp (C * t)) t := by
    have htIcc := Ioo_subset_Icc_self ht
    let D := K₁ t - K₂ t
    have hD_diff (i j : ι) : HasDerivAt (fun s ↦ (K₁ s i j - K₂ s i j) ^ 2)
        (2 * D i j * (-(D * A) i j - (Aᵀ * D) i j + c * (D * (B * K₁ t)) i j +
          c * ((K₂ t * B) * D) i j)) t := by
      have hsub := (hd₁ t ht i j).sub (hd₂ t ht i j)
      refine ((hsub.mul hsub).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [sq])).congr_deriv ?_
      dsimp only [D]
      simp only [Pi.sub_apply, sub_mul, mul_sub, Matrix.mul_assoc, Matrix.neg_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hφ_d : HasDerivAt φ (2 * (-(∑ i, ∑ j, D i j * (D * A) i j) -
        (∑ i, ∑ j, D i j * (Aᵀ * D) i j) + c * (∑ i, ∑ j, D i j * (D * (B * K₁ t)) i j) +
        c * (∑ i, ∑ j, D i j * ((K₂ t * B) * D) i j))) t := by
      refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hD_diff i j).congr_deriv ?_
      simp only [mul_add, mul_sub, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib]
      simp only [mul_left_comm _ c, mul_assoc, ← Finset.mul_sum]
    have h1 := matrix_abs_sum_mul_left_le D A hRA_nonneg hRA_bd
    have h2 := matrix_abs_sum_mul_right_le D Aᵀ hRA_nonneg (fun i j ↦ by simpa using hRA_bd j i)
    have hBK₁ : ∀ k j, |(B * K₁ t) k j| ≤ RB * R₁ := fun k j ↦ by
      rw [Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∑ l : ι, |B k l * K₁ t l j| ≤ ∑ l : ι, |B k l| * R₁ :=
        Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR₁_bd t htIcc l j) (abs_nonneg _)
      refine hterm.trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg (B i l)) (Finset.mem_univ k))
        (le_max_right _ _)
    have hK₂B : ∀ i k, |(K₂ t * B) i k| ≤ R₂ * RB := fun i k ↦ by
      rw [Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∑ l : ι, |K₂ t i l * B l k| ≤ ∑ l : ι, R₂ * |B l k| :=
        Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hR₂_bd t htIcc i l) (abs_nonneg _)
      refine hterm.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
      dsimp only [RB]
      rw [Finset.sum_comm]
      exact Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg (B l j))
        (Finset.mem_univ k)
    have h3 := matrix_abs_sum_mul_left_le D (B * K₁ t)
      (mul_nonneg hRB_nonneg (le_max_right _ _)) hBK₁
    have h4 := matrix_abs_sum_mul_right_le D (K₂ t * B)
      (mul_nonneg (le_max_right _ _) hRB_nonneg) hK₂B
    have hφ_eq : (∑ i : ι, ∑ j : ι, D i j ^ 2) = φ t := by simp [φ, D]
    rw [hφ_eq] at h1 h2 h3 h4
    have habs_bd : |2 * (-(∑ i, ∑ j, D i j * (D * A) i j) - (∑ i, ∑ j, D i j * (Aᵀ * D) i j) +
        c * (∑ i, ∑ j, D i j * (D * (B * K₁ t)) i j) +
        c * (∑ i, ∑ j, D i j * ((K₂ t * B) * D) i j))| ≤ C * φ t := by
      rw [abs_mul, abs_of_nonneg zero_le_two]
      have htri : |-(∑ i, ∑ j, D i j * (D * A) i j) - (∑ i, ∑ j, D i j * (Aᵀ * D) i j) +
          c * (∑ i, ∑ j, D i j * (D * (B * K₁ t)) i j) +
          c * (∑ i, ∑ j, D i j * ((K₂ t * B) * D) i j)| ≤
          |∑ i, ∑ j, D i j * (D * A) i j| + |∑ i, ∑ j, D i j * (Aᵀ * D) i j| +
          |c| * |∑ i, ∑ j, D i j * (D * (B * K₁ t)) i j| +
          |c| * |∑ i, ∑ j, D i j * ((K₂ t * B) * D) i j| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_sub _ _).trans (by rw [abs_neg])) (by rw [abs_mul]))) (by rw [abs_mul]))
      refine (mul_le_mul_of_nonneg_left (htri.trans (add_le_add (add_le_add (add_le_add h1 h2)
        (mul_le_mul_of_nonneg_left h3 (abs_nonneg c)))
        (mul_le_mul_of_nonneg_left h4 (abs_nonneg c)))) zero_le_two).trans_eq ?_
      dsimp only [C]; ring
    refine ⟨mul_nonneg (by linarith [neg_abs_le (2 * (-(∑ i, ∑ j, D i j * (D * A) i j) -
        (∑ i, ∑ j, D i j * (Aᵀ * D) i j) + c * (∑ i, ∑ j, D i j * (D * (B * K₁ t)) i j) +
        c * (∑ i, ∑ j, D i j * ((K₂ t * B) * D) i j)))]) (exp_pos _).le,
      (hφ_d.mul ((hasDerivAt_id t).const_mul C).exp).congr_deriv (by
        simp only [id_eq]; ring)⟩
  have hg_mono : MonotoneOn g (Icc a b) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    hg_cont
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hg_deriv t ht).2.hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hg_deriv t ht).1)
  intro t₀ ht₀
  have hle : g t₀ ≤ g b := hg_mono ht₀ ⟨ht₀.1.trans ht₀.2, le_rfl⟩ ht₀.2
  have hgb : g b = 0 := by simp [g, φ, hb]
  have hg_nonneg : 0 ≤ g t₀ := mul_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (exp_pos _).le
  have hg_zero : g t₀ = 0 := le_antisymm (hgb ▸ hle) hg_nonneg
  have hφ_zero : φ t₀ = 0 := (mul_eq_zero.mp hg_zero).resolve_right (exp_ne_zero _)
  ext i j
  have hsq : (K₁ t₀ i j - K₂ t₀ i j) ^ 2 = 0 := by
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Finset.sum_nonneg fun l _ ↦
      sq_nonneg (K₁ t₀ k l - K₂ t₀ k l))).mp hφ_zero i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦
      sq_nonneg (K₁ t₀ i l - K₂ t₀ i l))).mp hrow j (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
/-- Uniqueness on `[0, T]` for `IsMatrixRiccatiSol`. -/
theorem IsMatrixRiccatiSol.eqOn {N : ℕ} {pbar ν T : ℝ} {K₁ K₂ : ℝ → Mat[N]}
    (h₁ : IsMatrixRiccatiSol N pbar ν T K₁) (h₂ : IsMatrixRiccatiSol N pbar ν T K₂) :
    EqOn K₁ K₂ (Icc 0 T) := by
  rw [isMatrixRiccatiSol_iff] at h₁ h₂
  exact matrix_quadODE_eqOn (A := Lap[N,pbar]) (B := (1 : Mat[N]))
    (Q := (N : ℝ)⁻¹ • (1 : Mat[N])) (c := (N : ℝ) / ν) h₁.1 h₂.1 (h₁.2.1.trans h₂.2.1.symm)
    (fun t ht i j ↦ (h₁.2.2 t ht i j).congr_deriv (by simp only [mul_one]))
    (fun t ht i j ↦ (h₂.2.2 t ht i j).congr_deriv (by simp only [mul_one]))
/-- Every solution of `IsMatrixRiccatiSol` is symmetric on `[0, T]`. -/
theorem IsMatrixRiccatiSol.isSymm_on {N : ℕ} {pbar ν T : ℝ} {K : ℝ → Mat[N]}
    (hK : IsMatrixRiccatiSol N pbar ν T K) : ∀ t ∈ Icc 0 T, (K t).IsSymm := by
  have hKt : IsMatrixRiccatiSol N pbar ν T (fun s ↦ (K s)ᵀ) := by
    rw [isMatrixRiccatiSol_iff] at hK ⊢
    refine ⟨continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        continuousOn_pi.mp (continuousOn_pi.mp hK.1 j) i,
      by simp [hK.2.1], fun t ht i j ↦ (hK.2.2 t ht j i).congr_deriv ?_⟩
    have hLap := (isSymm_consensusLaplacian N pbar).eq
    have hsym_rhs : RicRHS[N,pbar,ν,(K t)ᵀ] i j = (RicRHS[N,pbar,ν,K t])ᵀ i j := by
      simp only [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_one, hLap]; abel_nf
    simpa [Matrix.transpose_apply] using hsym_rhs.symm
  intro t ht; exact (hK.eqOn hKt ht).symm
/-- Every `IsMatrixRiccatiSol` agrees with `riccatiMatrixSol` on `[0, T]` when `NeZero N` and
`0 < ν`. -/
theorem IsMatrixRiccatiSol.eqOn_riccatiMatrixSol {N : ℕ} [NeZero N] {pbar ν T : ℝ}
    (hν : 0 < ν) {K : ℝ → Mat[N]} (hK : IsMatrixRiccatiSol N pbar ν T K) :
    EqOn K (riccatiMatrixSol N pbar ν T) (Icc 0 T) :=
  hK.eqOn (isMatrixRiccatiSol_riccatiMatrixSol hν)
/-- Every `IsMatrixRiccatiSol` coincides with a Riccati ansatz matrix generated by an
`IsUnscaledRiccatiPairSol` on `[0, T]` when `NeZero N` and `0 < ν`. -/
theorem IsMatrixRiccatiSol.eqOn_riccatiAnsatzMatrix {N : ℕ} [NeZero N] {pbar ν T : ℝ}
    (hν : 0 < ν) {K : ℝ → Mat[N]} (hK : IsMatrixRiccatiSol N pbar ν T K) :
    ∃ kd ko, IsUnscaledRiccatiPairSol N pbar ν T kd ko ∧
      EqOn K (fun t ↦ Ans[N,kd t,ko t]) (Icc 0 T) :=
  ⟨unscaledRiccatiKd N pbar ν T, unscaledRiccatiKo N pbar ν T,
    isUnscaledRiccatiPairSol_unscaledRiccati hν, hK.eqOn_riccatiMatrixSol hν⟩
/-- Unconditional entrywise ansatz reduction on `[0, T]` for `2 ≤ N` and `0 < ν`. -/
theorem IsMatrixRiccatiSol.eqOn_entry_ansatz {N : ℕ} (hN : 2 ≤ N) {pbar ν T : ℝ} (hν : 0 < ν)
    {K : ℝ → Mat[N]} (hK : IsMatrixRiccatiSol N pbar ν T K) :
    IsUnscaledRiccatiPairSol N pbar ν T (fun t ↦ K t ⟨0, by omega⟩ ⟨0, by omega⟩)
        (fun t ↦ K t ⟨0, by omega⟩ ⟨1, by omega⟩) ∧
      EqOn K (fun t ↦ Ans[N,K t ⟨0, by omega⟩ ⟨0, by omega⟩,K t ⟨0, by omega⟩ ⟨1, by omega⟩])
        (Icc 0 T) := by
  have : NeZero N := ⟨by omega⟩
  let i₀ : Fin N := ⟨0, by omega⟩; let j₀ : Fin N := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  have heq := hK.eqOn_riccatiMatrixSol hν
  have hans : ∀ t ∈ Icc 0 T, K t = Ans[N,K t i₀ i₀,K t i₀ j₀] := fun t ht ↦ by
    have hKt := heq ht
    have hd : K t i₀ i₀ = unscaledRiccatiKd N pbar ν T t := by rw [hKt, riccatiMatrixSol_diag]
    have ho : K t i₀ j₀ = unscaledRiccatiKo N pbar ν T t := by
      rw [hKt, riccatiMatrixSol_offDiag N pbar ν T t hij]
    rw [hd, ho]; exact hKt
  rw [isMatrixRiccatiSol_iff] at hK
  refine ⟨isUnscaledRiccatiPairSol_iff.mpr
    ⟨continuousOn_pi.mp (continuousOn_pi.mp hK.1 i₀) i₀,
      continuousOn_pi.mp (continuousOn_pi.mp hK.1 i₀) j₀,
      by simp [hK.2.1], by simp [hK.2.1], fun t ht ↦ ⟨?_, ?_⟩⟩, hans⟩
  · have hd := hK.2.2 t ht i₀ i₀
    rw [hans t (Ioo_subset_Icc_self ht), riccatiAnsatzMatrix_riccati_rhs] at hd
    simpa [i₀, j₀] using hd
  · have hd := hK.2.2 t ht i₀ j₀
    rw [hans t (Ioo_subset_Icc_self ht), riccatiAnsatzMatrix_riccati_rhs] at hd
    simpa [i₀, j₀, hij] using hd
/-- Uniqueness on `[0, T]` for `IsScaledRiccatiPairSol` when `NeZero N` and `0 < ν`. -/
theorem IsScaledRiccatiPairSol.eqOn {N : ℕ} [NeZero N] {pbar ν T : ℝ} (hν : 0 < ν)
    {kd ko : ℝ → ℝ} (h : IsScaledRiccatiPairSol N pbar ν T kd ko) :
    EqOn kd (scaledRiccatiKd N pbar ν T) (Icc 0 T) ∧ EqOn ko (meanFieldKo pbar ν T) (Icc 0 T) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum := h.weightedSum_eq_riccatiSumProfile hν
  rw [isScaledRiccatiPairSol_iff] at h
  let d : ℝ → ℝ := fun t ↦ kd t - (N : ℝ)⁻¹ * ko t
  have hd_eq : EqOn d (meanFieldKd pbar ν T) (Icc 0 T) := fun t ht ↦
    sub_eq_zero.mp <| eqOn_Icc_of_hasDerivAt_mul_of_eq_right
      (Δ := fun r ↦ d r - meanFieldKd pbar ν T r)
      (q := fun r ↦ 2 * pbar + (d r + meanFieldKd pbar ν T r) / ν)
      ((h.1.sub (continuousOn_const.mul h.2.1)).sub
        (contDiff_meanFieldKd hν T).continuous.continuousOn)
      (continuousOn_const.fun_add (((h.1.sub (continuousOn_const.mul h.2.1)).fun_add
        (contDiff_meanFieldKd hν T).continuous.continuousOn).div_const ν))
      (by simp [d, h.2.2.1, h.2.2.2.1])
      (fun r hr ↦ by
        have hd_deriv : HasDerivAt d (2 * pbar * d r + d r ^ 2 / ν - 1) r :=
          ((h.2.2.2.2 r hr).1.sub ((h.2.2.2.2 r hr).2.const_mul (N : ℝ)⁻¹)).congr_deriv
            (by dsimp only [d, riccatiScaleAlpha]; field_simp [hN, hν.ne']; ring)
        exact (hd_deriv.sub (hasDerivAt_meanFieldKd hν T r)).congr_deriv
          (by field_simp [hν.ne']; ring)) ht
  have hko_eq : EqOn ko (meanFieldKo pbar ν T) (Icc 0 T) := fun t ht ↦ by
    have h1 := hsum t ht
    have h2 : d t = meanFieldKd pbar ν T t := hd_eq ht
    have hcomb : (riccatiScaleAlpha N + (N : ℝ)⁻¹) * ko t = meanFieldKo pbar ν T t := by
      rw [meanFieldKo_apply, ← h1, ← h2]; dsimp only [d]; ring
    have hcoeff : riccatiScaleAlpha N + (N : ℝ)⁻¹ = 1 := by
      dsimp only [riccatiScaleAlpha]; field_simp [hN]; ring
    rwa [hcoeff, one_mul] at hcomb
  refine ⟨fun t ht ↦ ?_, hko_eq⟩
  have h1 : d t = meanFieldKd pbar ν T t := hd_eq ht
  have h2 : ko t = meanFieldKo pbar ν T t := hko_eq ht
  dsimp only [d] at h1
  dsimp only [scaledRiccatiKd]; rw [← h2]; linarith
/-- Uniqueness on `[0, T]` for `IsUnscaledRiccatiPairSol` when `NeZero N` and `0 < ν`. -/
theorem IsUnscaledRiccatiPairSol.eqOn {N : ℕ} [NeZero N] {pbar ν T : ℝ} (hν : 0 < ν)
    {kd ko : ℝ → ℝ} (h : IsUnscaledRiccatiPairSol N pbar ν T kd ko) :
    EqOn kd (unscaledRiccatiKd N pbar ν T) (Icc 0 T) ∧
      EqOn ko (unscaledRiccatiKo N pbar ν T) (Icc 0 T) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hN
  obtain ⟨hkd, hko⟩ := (isScaledRiccatiPairSol_iff_isUnscaledRiccatiPairSol.mpr h).eqOn hν
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := hkd ht
    dsimp only [unscaledRiccatiKd]
    rw [← h1, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  · have h2 := hko ht
    dsimp only [unscaledRiccatiKo]
    rw [← h2, ← mul_assoc, inv_mul_cancel₀ hN2, one_mul]
/-- Empirical ensemble mean `(1 / N) ∑_j v_j` of an `N`-agent configuration. -/
noncomputable def ensembleMean {d N : ℕ} (v : Fin N → ℝ^[d]) : ℝ^[d] := (N : ℝ)⁻¹ • ∑ j : Fin N, v j
/-- Defining equality for `ensembleMean`. -/
theorem ensembleMean_def {d N : ℕ} :
    ensembleMean (d := d) (N := N) = fun v ↦ (N : ℝ)⁻¹ • ∑ j, v j := by rfl
/-- Pointwise evaluation of `ensembleMean`. -/
@[simp, grind =] theorem ensembleMean_apply {d N : ℕ} (v : Fin N → ℝ^[d]) :
    ensembleMean v = (N : ℝ)⁻¹ • ∑ j : Fin N, v j := by rfl
/-- Relaxation ODE of the ensemble mean towards `vbar` under linearized Riccati feedback. -/
theorem hasDerivAt_ensembleMean_riccatiLinear {d N : ℕ} [NeZero N] {pbar ν T : ℝ} {kd ko : ℝ → ℝ}
    (hν : 0 < ν) (h : IsScaledRiccatiPairSol N pbar ν T kd ko) {v : ℝ → Fin N → ℝ^[d]}
    {vbar : ℝ^[d]} {t : ℝ} (ht : t ∈ Ioo 0 T) (hv : ∀ i : Fin N, HasDerivAt (fun s ↦ v s i)
      ((N : ℝ)⁻¹ • (∑ j : Fin N, pbar • (v t j - v t i)) +
        microRiccatiCtrl ν (kd t) (ko t) (fun j ↦ v t j - vbar) i) t) :
    HasDerivAt (fun s ↦ ensembleMean (v s))
      (-(tanh ((T - t) / sqrt ν) / sqrt ν) • (ensembleMean (v t) - vbar)) t := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsq : sqrt ν ≠ 0 := (sqrt_pos.mpr hν).ne'
  refine ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hv i).const_smul
    (N : ℝ)⁻¹).congr_deriv ?_
  have hdrift_zero : (∑ i : Fin N, (N : ℝ)⁻¹ • ∑ j : Fin N, pbar • (v t j - v t i)) = 0 := by
    simpa [nonlinearDrift_apply] using
      sum_nonlinearDrift_eq_zero_of_symm (P := fun _ _ ↦ pbar) (fun _ _ ↦ rfl) (v t)
  have hs_val : kd t + (((N : ℝ) - 1) / (N : ℝ)) * ko t = sqrt ν * tanh ((T - t) / sqrt ν) := by
    simpa [riccatiScaleAlpha_apply] using
      h.weightedSum_eq_riccatiSumProfile hν t (Ioo_subset_Icc_self ht)
  rw [Finset.sum_add_distrib, hdrift_zero, zero_add]
  simp only [microRiccatiCtrl_apply, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_add, smul_sub, smul_smul, ensembleMean_apply]
  have hcoeff : -((N : ℝ)⁻¹ * (ν⁻¹ * ((kd t - ko t / (N : ℝ)) + (N : ℝ) * (ko t / (N : ℝ))))) =
      -(tanh ((T - t) / sqrt ν) / sqrt ν) * (N : ℝ)⁻¹ := by
    rw [show (kd t - ko t / (N : ℝ)) + (N : ℝ) * (ko t / (N : ℝ)) =
      kd t + (((N : ℝ) - 1) / (N : ℝ)) * ko t by field_simp [hN]; ring, hs_val]
    nth_rw 1 [show ν = sqrt ν * sqrt ν from (mul_self_sqrt hν.le).symm]; field_simp [hN, hsq]
  ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hlin := congr_arg (fun c ↦ c * ((∑ j : Fin N, v t j).ofLp k - (N : ℝ) * vbar.ofLp k)) hcoeff
  dsimp only at hlin; field_simp [hN] at hlin ⊢; linarith
/-! ## 3. Second-Order Block Riccati Dynamics: Counterexamples and Repaired Reduction -/
/-- Block state-drift matrix `[0, 1; 0, A]` for linearized second-order collective dynamics. -/
noncomputable def secondOrderDriftMatrix (N : ℕ) (pbar : ℝ) : Mat₂[N] :=
  Matrix.fromBlocks 0 1 0 Lap[N,pbar]
/-- Defining equality for `secondOrderDriftMatrix`. -/
theorem secondOrderDriftMatrix_def (N : ℕ) (pbar : ℝ) :
    secondOrderDriftMatrix N pbar = Matrix.fromBlocks 0 1 0 Lap[N,pbar] := by rfl
/-- Entrywise evaluation of `secondOrderDriftMatrix`. -/
@[simp, grind =] theorem secondOrderDriftMatrix_apply (N : ℕ) (pbar : ℝ) (i j : Fin N ⊕ Fin N) :
    secondOrderDriftMatrix N pbar i j = Matrix.fromBlocks 0 1 0 Lap[N,pbar] i j := by rfl
/-- Block control-input matrix `[0; 1]` on `(Fin N ⊕ Fin N) × Fin N`. -/
def secondOrderInputMatrix (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ match i with | .inl _ => 0 | .inr i' => (1 : Mat[N]) i' j
/-- Defining equality for `secondOrderInputMatrix`. -/
theorem secondOrderInputMatrix_def (N : ℕ) : secondOrderInputMatrix N =
    Matrix.of fun i j ↦ match i with | .inl _ => 0 | .inr i' => (1 : Mat[N]) i' j := by rfl
/-- Entrywise evaluation of `secondOrderInputMatrix`. -/
@[simp, grind =] theorem secondOrderInputMatrix_apply (N : ℕ) (i : Fin N ⊕ Fin N) (j : Fin N) :
    secondOrderInputMatrix N i j =
      match i with | .inl _ => 0 | .inr i' => (1 : Mat[N]) i' j := by rfl
/-- Block velocity-consensus state-cost matrix `[0, 0; 0, N⁻¹ • 1]`. -/
noncomputable def secondOrderStateCostMatrix (N : ℕ) : Mat₂[N] :=
  Matrix.fromBlocks 0 0 0 ((N : ℝ)⁻¹ • (1 : Mat[N]))
local notation "BlkRHS[" N "," p "," ν "," M "]" =>
  -(M * secondOrderDriftMatrix N p + (secondOrderDriftMatrix N p)ᵀ * M -
    ((N : ℝ) / ν) • (M * secondOrderInputMatrix N * (secondOrderInputMatrix N)ᵀ * M) +
    secondOrderStateCostMatrix N)
/-- Defining equality for `secondOrderStateCostMatrix`. -/
theorem secondOrderStateCostMatrix_def (N : ℕ) :
    secondOrderStateCostMatrix N = Matrix.fromBlocks 0 0 0 ((N : ℝ)⁻¹ • (1 : Mat[N])) := by rfl
/-- Entrywise evaluation of `secondOrderStateCostMatrix`. -/
@[simp, grind =] theorem secondOrderStateCostMatrix_apply (N : ℕ) (i j : Fin N ⊕ Fin N) :
    secondOrderStateCostMatrix N i j =
      Matrix.fromBlocks 0 0 0 ((N : ℝ)⁻¹ • (1 : Mat[N])) i j := by rfl
/-- Outer product `B₂ * B₂ᵀ` of `secondOrderInputMatrix` equals `[0, 0; 0, 1]`. -/
theorem secondOrderInputMatrix_mul_transpose (N : ℕ) :
    secondOrderInputMatrix N * (secondOrderInputMatrix N)ᵀ = Matrix.fromBlocks 0 0 0 1 := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply]
/-- Exact `(Sum.inl, Sum.inr)` block of `K * secondOrderDriftMatrix N pbar`. -/
theorem mul_secondOrderDriftMatrix_toBlocks₁₂ (N : ℕ) (pbar : ℝ) (K₁₁ K₁₂ K₂₁ K₂₂ : Mat[N]) :
    (Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂ * secondOrderDriftMatrix N pbar).toBlocks₁₂ =
      K₁₁ + K₁₂ * Lap[N,pbar] := by simp [secondOrderDriftMatrix_def, Matrix.fromBlocks_multiply]
/-- Non-vanishing `(Sum.inl, Sum.inr)` block `1 ≠ 0` of `K * secondOrderDriftMatrix N pbar`. -/
theorem mul_secondOrderDriftMatrix_toBlocks₁₂_ne_zero {N : ℕ} [NeZero N] (pbar : ℝ) :
    (Matrix.fromBlocks (1 : Mat[N]) 0 0 0 * secondOrderDriftMatrix N pbar).toBlocks₁₂ ≠ 0 := by
  rw [mul_secondOrderDriftMatrix_toBlocks₁₂, zero_mul, add_zero]
  intro h; have h00 := congr_fun (congr_fun h ⟨0, NeZero.pos N⟩) ⟨0, NeZero.pos N⟩; simp at h00
private lemma zeroPbar_diagTanh_props {N : ℕ} [NeZero N] (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    let sqN := sqrt (N : ℝ)
    let K₂₂ : ℝ → Mat[N] := fun t ↦ (sgn * sqN⁻¹ * tanh (sqN * (1 - t))) • (1 : Mat[N])
    ContinuousOn K₂₂ (Icc 0 1) ∧ K₂₂ 1 = 0 ∧ (∀ t i j, HasDerivAt (fun s ↦ K₂₂ s i j)
      ((-sgn * (1 - tanh (sqN * (1 - t)) ^ 2)) * (1 : Mat[N]) i j) t) ∧
      ∀ t, K₂₂ t * Lap[N,0] + (Lap[N,0])ᵀ * K₂₂ t - ((N : ℝ) / 1) • (K₂₂ t * K₂₂ t) =
        (-tanh (sqN * (1 - t)) ^ 2) • (1 : Mat[N]) := by
  intro sqN K₂₂; have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqN_pos : 0 < sqN := sqrt_pos.mpr hN_pos
  have hcK : ContinuousOn K₂₂ (Icc 0 1) := continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    ((continuous_const.mul (contDiff_tanh.continuous.comp (continuous_const.mul
      (continuous_const.sub continuous_id)))).mul continuous_const).continuousOn
  refine ⟨hcK, by ext i j; simp [K₂₂, sqN], fun t i j ↦ ?_, fun t ↦ ?_⟩
  · have hlin : HasDerivAt (fun s ↦ sqN * (1 - s)) (-sqN) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).const_mul sqN
    exact ((((hasDerivAt_tanh _).comp t hlin).const_mul (sgn * sqN⁻¹)).mul_const
      ((1 : Mat[N]) i j)).congr_deriv (by field_simp [hsqN_pos.ne'])
  · have hL0 : Lap[N,0] = 0 := by ext i j; simp [consensusLaplacian_apply]
    have hNc : (N : ℝ) * (sgn * sqN⁻¹ * tanh (sqN * (1 - t))) ^ 2 = tanh (sqN * (1 - t)) ^ 2 := by
      rw [mul_pow, mul_pow, hsgn, one_mul, inv_pow, sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
    rw [hL0, mul_zero, Matrix.transpose_zero, zero_mul, add_zero, zero_sub]
    rw [show K₂₂ t * K₂₂ t = ((sgn * sqN⁻¹ * tanh (sqN * (1 - t))) ^ 2) • (1 : Mat[N]) by
      dsimp only [K₂₂]; rw [smul_mul_smul_comm, mul_one, sq], smul_smul, div_one, hNc, ← neg_smul]
/-- Multi-agent (`[NeZero N]`) counterexample to `+K̇₂₂ = K₂₂ A + Aᵀ K₂₂ - (N / ν) K₂₂^2 + 1`. -/
theorem positiveSign_secondOrder_riccati_counterexample {N : ℕ} [NeZero N] :
    ∃ K₂₂ : ℝ → Mat[N], ContinuousOn K₂₂ (Icc 0 1) ∧ K₂₂ 1 = 0 ∧
      (∀ t ∈ Ioo 0 1, ∀ i j : Fin N, HasDerivAt (fun s ↦ K₂₂ s i j)
        ((K₂₂ t * Lap[N,0] + (Lap[N,0])ᵀ * K₂₂ t -
          ((N : ℝ) / 1) • (K₂₂ t * K₂₂ t) + (1 : Mat[N])) i j) t) ∧
      (∀ t ∈ Ico 0 1, ∀ i : Fin N, K₂₂ t i i < 0) ∧ ¬ IsMatrixRiccatiSol N 0 1 1 K₂₂ := by
  have hsqN_pos : 0 < sqrt (N : ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hsqN_ge : 1 ≤ sqrt (N : ℝ) := sqrt_one ▸ sqrt_le_sqrt (Nat.one_le_cast.mpr (NeZero.pos N))
  obtain ⟨hc, h1, hd, hquad⟩ := zeroPbar_diagTanh_props (N := N) (-1) (by norm_num)
  refine ⟨_, hc, h1, fun t _ i j ↦ (hd t i j).congr_deriv ?_, fun t ht i ↦ ?_, fun hsol ↦ ?_⟩
  · rw [hquad t]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, neg_mul, one_mul,
      tanh_eq_sinh_div_cosh]; exact neg_lt_zero.mpr (mul_pos (inv_pos.mpr hsqN_pos)
      (div_pos (sinh_pos_iff.mpr (mul_pos hsqN_pos (sub_pos.mpr ht.2))) (cosh_pos _)))
  · rw [isMatrixRiccatiSol_iff] at hsol; let i₀ : Fin N := ⟨0, NeZero.pos N⟩
    let sqN := sqrt (N : ℝ)
    have hconst (t) (ht : t ∈ Ioo (0 : ℝ) 1) : 2 * tanh (sqN * (1 - t)) ^ 2 = 1 + (N : ℝ)⁻¹ := by
      have heq := (hd t i₀ i₀).unique (hsol.2.2 t ht i₀ i₀); rw [hquad t] at heq
      simp only [Matrix.neg_apply, Matrix.one_apply_eq, mul_one, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul] at heq; linarith
    have harg (c : ℝ) (hc0 : c ≠ 0) : sqN * (1 - (1 - (c * sqN)⁻¹)) = 1 / c := by
      rw [sub_sub_cancel]; field_simp [hsqN_pos.ne', hc0]; exact div_self hsqN_pos.ne'
    have hpt (c : ℝ) (hc2 : 2 ≤ c) : 1 - (c * sqN)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [one_div c ▸ inv_anti₀ (by linarith) (by nlinarith : c ≤ c * sqN),
        show 1 / c ≤ 1 / 2 by exact one_div_le_one_div_of_le (by norm_num) hc2],
       sub_lt_self 1 (by positivity)⟩
    have ha := hconst _ (hpt 2 le_rfl); have hb := hconst _ (hpt 4 (by norm_num))
    rw [harg 2 two_ne_zero] at ha; rw [harg 4 (by norm_num)] at hb
    have hnn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ tanh x := tanh_eq_sinh_div_cosh x ▸
      div_nonneg (sinh_nonneg_iff.mpr hx) (cosh_pos x).le
    have htanh_eq : tanh (1 / 2) = tanh (1 / 4) :=
      (sq_eq_sq₀ (hnn _ (by norm_num)) (hnn _ (by norm_num))).mp (by linarith)
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh,
      div_eq_div_iff (cosh_pos _).ne' (cosh_pos _).ne'] at htanh_eq
    have hsub := sinh_sub (1 / 2 : ℝ) (1 / 4 : ℝ)
    rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num, htanh_eq, mul_comm (cosh _), sub_self] at hsub
    exact (sinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 1 / 4)).ne' hsub
/-- Multi-agent (`2 ≤ N`) counterexample: unscaled state-cost `1` fails `IsMatrixRiccatiSol`. -/
theorem unscaledStateCost_secondOrder_riccati_counterexample {N : ℕ} (hN : 2 ≤ N) :
    ∃ K₂₂ : ℝ → Mat[N], ContinuousOn K₂₂ (Icc 0 1) ∧ K₂₂ 1 = 0 ∧
      (∀ t ∈ Ioo 0 1, ∀ i j : Fin N, HasDerivAt (fun s ↦ K₂₂ s i j)
        (-(K₂₂ t * Lap[N,0] + (Lap[N,0])ᵀ * K₂₂ t -
          ((N : ℝ) / 1) • (K₂₂ t * K₂₂ t) + (1 : Mat[N])) i j) t) ∧
      ¬ IsMatrixRiccatiSol N 0 1 1 K₂₂ := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨hc, h1, hd, hquad⟩ := zeroPbar_diagTanh_props (N := N) 1 (by norm_num)
  refine ⟨_, hc, h1, fun t _ i j ↦ (hd t i j).congr_deriv ?_, fun hsol ↦ ?_⟩
  · rw [hquad t]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [isMatrixRiccatiSol_iff] at hsol; let i₀ : Fin N := ⟨0, by omega⟩
    have heq := (hd (1 / 2) i₀ i₀).unique (hsol.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩ i₀ i₀)
    rw [hquad (1 / 2)] at heq; simp only [Matrix.neg_apply, Matrix.one_apply_eq, mul_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at heq
    linarith [inv_eq_one.mp (by linarith : (N : ℝ)⁻¹ = 1),
      show (2 : ℝ) ≤ (N : ℝ) from Nat.ofNat_le_cast.mpr hN]
/-- Repaired block matrix differential Riccati equation on `(Fin N ⊕ Fin N)`. -/
def IsSecondOrderMatrixRiccatiSol (N : ℕ) (pbar ν T : ℝ) (K : ℝ → Mat₂[N]) : Prop :=
  ContinuousOn K (Icc 0 T) ∧ K T = 0 ∧ ∀ t ∈ Ioo 0 T, ∀ i j,
    HasDerivAt (fun s ↦ K s i j) (BlkRHS[N,pbar,ν,K t] i j) t
/-- Defining equality for `IsSecondOrderMatrixRiccatiSol`. -/
theorem isSecondOrderMatrixRiccatiSol_def (N) (pbar ν T) (K : ℝ → Mat₂[N]) :
    IsSecondOrderMatrixRiccatiSol N pbar ν T K = (ContinuousOn K (Icc 0 T) ∧ K T = 0 ∧
      ∀ t ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun s ↦ K s i j) (BlkRHS[N,pbar,ν,K t] i j) t) := by rfl
/-- Characterization of `IsSecondOrderMatrixRiccatiSol`. -/
@[simp, grind =] theorem isSecondOrderMatrixRiccatiSol_iff {N pbar ν T} {K : ℝ → Mat₂[N]} :
    IsSecondOrderMatrixRiccatiSol N pbar ν T K ↔ ContinuousOn K (Icc 0 T) ∧ K T = 0 ∧
      ∀ t ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun s ↦ K s i j) (BlkRHS[N,pbar,ν,K t] i j) t := by rfl
/-- Sharp repaired second-order block Riccati reduction. -/
theorem isSecondOrderMatrixRiccatiSol_fromBlocks_zero_iff (N : ℕ) (pbar ν T : ℝ)
    (K₂₂ : ℝ → Mat[N]) :
    IsSecondOrderMatrixRiccatiSol N pbar ν T (fun t ↦ Matrix.fromBlocks 0 0 0 (K₂₂ t)) ↔
      IsMatrixRiccatiSol N pbar ν T K₂₂ := by
  have hblock (M : Mat[N]) : BlkRHS[N,pbar,ν,Matrix.fromBlocks 0 0 0 M] =
      Matrix.fromBlocks 0 0 0 RicRHS[N,pbar,ν,M] := by
    rw [Matrix.mul_assoc _ (secondOrderInputMatrix N), secondOrderInputMatrix_mul_transpose]
    ext (i | i) (j | j) <;> simp [secondOrderDriftMatrix_def, secondOrderStateCostMatrix_def,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  rw [isSecondOrderMatrixRiccatiSol_iff, isMatrixRiccatiSol_iff]
  refine ⟨fun ⟨hc, hT, hode⟩ ↦ ⟨continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      continuousOn_pi.mp (continuousOn_pi.mp hc (.inr i)) (.inr j),
    by ext i j; simpa using congr_fun (congr_fun hT (.inr i)) (.inr j), fun t ht i j ↦
      (hode t ht (.inr i) (.inr j)).congr_deriv (congr_fun (congr_fun (hblock (K₂₂ t)) _) _)⟩,
    fun ⟨hc, hT, hode⟩ ↦ ⟨continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      rcases i with i | i <;> rcases j with j | j <;>
        first | exact continuousOn_const | exact continuousOn_pi.mp (continuousOn_pi.mp hc i) j,
      by ext (i | i) (j | j) <;> simp [hT], fun t ht i j ↦ by
      have hb := (congr_fun (congr_fun (hblock (K₂₂ t)) i) j).symm
      rcases i with i | i <;> rcases j with j | j <;> first
        | exact (hasDerivAt_const t (0 : ℝ)).congr_deriv hb | exact (hode t ht i j).congr_deriv hb⟩⟩
/-- Explicit block extension `fromBlocks 0 0 0 (riccatiMatrixSol ...)` solves
`IsSecondOrderMatrixRiccatiSol` for `NeZero N` and `0 < ν`. -/
theorem isSecondOrderMatrixRiccatiSol_fromBlocks_riccatiMatrixSol {N : ℕ} [NeZero N]
    {pbar ν T : ℝ} (hν : 0 < ν) :
    IsSecondOrderMatrixRiccatiSol N pbar ν T
      (fun t ↦ Matrix.fromBlocks 0 0 0 (riccatiMatrixSol N pbar ν T t)) :=
  (isSecondOrderMatrixRiccatiSol_fromBlocks_zero_iff N pbar ν T _).mpr
    (isMatrixRiccatiSol_riccatiMatrixSol hν)
/-- Existence of a second-order block matrix Riccati solution for `NeZero N` and `0 < ν`. -/
theorem exists_isSecondOrderMatrixRiccatiSol {N : ℕ} [NeZero N] {pbar ν T : ℝ} (hν : 0 < ν) :
    ∃ K, IsSecondOrderMatrixRiccatiSol N pbar ν T K :=
  ⟨_, isSecondOrderMatrixRiccatiSol_fromBlocks_riccatiMatrixSol hν⟩
/-- Uniqueness on `[0, T]` for `IsSecondOrderMatrixRiccatiSol`. -/
theorem IsSecondOrderMatrixRiccatiSol.eqOn {N : ℕ} {pbar ν T : ℝ} {K₁ K₂ : ℝ → Mat₂[N]}
    (h₁ : IsSecondOrderMatrixRiccatiSol N pbar ν T K₁)
    (h₂ : IsSecondOrderMatrixRiccatiSol N pbar ν T K₂) : EqOn K₁ K₂ (Icc 0 T) := by
  rw [isSecondOrderMatrixRiccatiSol_iff] at h₁ h₂
  exact matrix_quadODE_eqOn (A := secondOrderDriftMatrix N pbar)
    (B := secondOrderInputMatrix N * (secondOrderInputMatrix N)ᵀ)
    (Q := secondOrderStateCostMatrix N) (c := (N : ℝ) / ν) h₁.1 h₂.1 (h₁.2.1.trans h₂.2.1.symm)
    (fun t ht i j ↦ (h₁.2.2 t ht i j).congr_deriv (by simp only [Matrix.mul_assoc]))
    (fun t ht i j ↦ (h₂.2.2 t ht i j).congr_deriv (by simp only [Matrix.mul_assoc]))
/-- Every `IsSecondOrderMatrixRiccatiSol` agrees with `fromBlocks 0 0 0 (riccatiMatrixSol ...)` on
`[0, T]` when `NeZero N` and `0 < ν`. -/
theorem IsSecondOrderMatrixRiccatiSol.eqOn_fromBlocks_riccatiMatrixSol {N : ℕ} [NeZero N]
    {pbar ν T : ℝ} (hν : 0 < ν) {K : ℝ → Mat₂[N]}
    (hK : IsSecondOrderMatrixRiccatiSol N pbar ν T K) :
    EqOn K (fun t ↦ Matrix.fromBlocks 0 0 0 (riccatiMatrixSol N pbar ν T t)) (Icc 0 T) :=
  hK.eqOn (isSecondOrderMatrixRiccatiSol_fromBlocks_riccatiMatrixSol hν)
end Papers.arxiv_2101_01970
