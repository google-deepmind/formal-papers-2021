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

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2104_00394.AugmentedMatrix

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Distributed Estimator Dynamics, Augmented Error Recursions, and Delay-Free Stabilization

This module formalizes the sensor-level and augmented distributed estimator equations, exact
noiseless and noisy augmented state/error recursions, observation Gramian equivalence, and
delay-free closed-loop stabilization from `arXiv:2104.00394v2`:

1. **Block-diagonal, selection, and augmented estimator matrices**: `blockDiagMatrix`,
   `sensorRow`, `obsDiagMatrix`, `obsDiagGram`, `gainDiagMatrix`, `coordUnitVec`,
   `extractBlockMat`, `modifiedAugmentedMatrix`, `delayFreeClosedLoopMatrix`, and
   `closedLoopDelayMatrix`, together with `closedLoopDelayMatrix_eq_blockCompanion`.
2. **Sensor-level vs. augmented estimator and error dynamics equivalence**: `localAprioriUpdate`,
   `localPosteriorUpdate`, and `stackWindow`, proving exact equivalence between local sensor
   updates and both the delayed augmented error recursion (`augError_step_noiseless`, Eq. (13))
   and the delay-free error recursion (`delayFreeError_step_noiseless`, Eq. (14)) in the noiseless
   regime, plus the exact multi-step process-noise accumulation identity `augState_step_noisy` and
   counterexample `exists_counterexample_noisy_augState_step`.
3. **Observation Gramian equivalence and delay-free closed-loop stabilization**: equivalence of
   observability with `obsDiagGram C` vs. `obsDiagMatrix C` (`isObservable_obsDiagGram_iff`),
   existence of stabilizing output-injection and Gramian-premultiplied gains
   (`exists_outputGain_isSchurStable_of_isObservable`,
   `exists_gramGain_isSchurStable_of_isObservable`), and Stein discrete Lyapunov characterization
   for block-diagonal gains (`isSchurStable_delayFreeClosedLoopMatrix_iff_stein`).

## Main declarations

* `Papers.arxiv_2104_00394.blockDiagMatrix`, `Papers.arxiv_2104_00394.sensorRow`,
  `Papers.arxiv_2104_00394.obsDiagMatrix`, `Papers.arxiv_2104_00394.obsDiagGram`,
  `Papers.arxiv_2104_00394.gainDiagMatrix`, `Papers.arxiv_2104_00394.coordUnitVec`,
  `Papers.arxiv_2104_00394.extractBlockMat`, `Papers.arxiv_2104_00394.modifiedAugmentedMatrix`,
  `Papers.arxiv_2104_00394.delayFreeClosedLoopMatrix`,
  `Papers.arxiv_2104_00394.closedLoopDelayMatrix`,
  `Papers.arxiv_2104_00394.closedLoopDelayMatrix_eq_blockCompanion`.
* `Papers.arxiv_2104_00394.localAprioriUpdate`, `Papers.arxiv_2104_00394.localPosteriorUpdate`,
  `Papers.arxiv_2104_00394.stackWindow`, `Papers.arxiv_2104_00394.stackWindow_apriori_eq`,
  `Papers.arxiv_2104_00394.stackWindow_posterior_eq`,
  `Papers.arxiv_2104_00394.stackWindow_estimator_step`,
  `Papers.arxiv_2104_00394.augState_step_noiseless`,
  `Papers.arxiv_2104_00394.augError_step_noiseless`,
  `Papers.arxiv_2104_00394.delayFreeError_step_noiseless`,
  `Papers.arxiv_2104_00394.augState_step_noisy`,
  `Papers.arxiv_2104_00394.exists_counterexample_noisy_augState_step`.
* `Papers.arxiv_2104_00394.isObservable_obsDiagGram_iff`,
  `Papers.arxiv_2104_00394.exists_outputGain_isSchurStable_of_isObservable`,
  `Papers.arxiv_2104_00394.exists_gramGain_isSchurStable_of_isObservable`,
  `Papers.arxiv_2104_00394.isSchurStable_delayFreeClosedLoopMatrix_iff_stein`.

## Source correspondence

Corresponds to `dist_delay12.tex` (`arXiv:2104.00394v2`):
* Section III (`\label{sec_pro}`, Eqs. `\eqref{eq_p}`-`\eqref{eq_err1}`, `\eqref{eq_err_nodelay}`):
  `blockDiagMatrix`, `sensorRow`, `obsDiagMatrix`, `obsDiagGram`, `gainDiagMatrix`, `coordUnitVec`,
  `extractBlockMat`, `modifiedAugmentedMatrix`, `delayFreeClosedLoopMatrix`,
  `closedLoopDelayMatrix`, `closedLoopDelayMatrix_eq_blockCompanion`, `localAprioriUpdate`,
  `localPosteriorUpdate`, `stackWindow`, `stackWindow_apriori_eq`, `stackWindow_posterior_eq`,
  `augState_step_noiseless`, `augError_step_noiseless`, `delayFreeError_step_noiseless`,
  `augState_step_noisy`.
* Section III, Corollary 1: `isObservable_obsDiagGram_iff`,
  `exists_outputGain_isSchurStable_of_isObservable`,
  `exists_gramGain_isSchurStable_of_isObservable`.
* Section III.A (`\label{sec_pro}`, Eq. `\eqref{eq_succ}`):
  `isSchurStable_delayFreeClosedLoopMatrix_iff_stein`.

## Formalization notes

In `arXiv:2104.00394v2`:
1. In Section III (`\label{sec_pro}`, Eqs. `\eqref{eq_sys}`-`\eqref{eq_eta}`), the augmented noisy
   state recursion is stated as `\underline{x}_k = \overline{PA}\, \underline{x}_{k-1} +
   b_1^{\overline{\tau}+1} \otimes (1_N \otimes \nu_k)`, neglecting the multi-step process-noise
   terms accumulated when `A^{r+1} x_{k-r}` is expanded in terms of `x_{k+1}` for links with
   delay `r ≥ 1`. The exact block-0 discrepancy is proved in `augState_step_noisy` and witnessed
   on a concrete `N = 2, n = 1` network in `exists_counterexample_noisy_augState_step`. (In the
   noiseless case `ν = 0`, the extra sum vanishes and `augError_step_noiseless` holds verbatim.)
2. In Section III (`\label{sec_pro}`, Eq. `\eqref{eq_p}`), the delayed neighbor estimate index is
   written `\widehat{x}^j_{k-r|k-r}` instead of `\widehat{x}^j_{k-1-r|k-1-r}`. `localAprioriUpdate`
   uses the consistent lag `k - 1 - r` matching Eqs. `\eqref{eq_p_aug}`-`\eqref{eq_aug_WA}`.
-/

@[expose] public section

open Filter Polynomial
open scoped Kronecker Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2104_00394

/-! ### 1. Block-Diagonal, Selection, and Augmented Estimator Matrices -/

section EstimatorMatrices

/-- Block-diagonal matrix `blockdiag(B_0, ..., B_{N-1})` constructed from an `N`-tuple of
`α × β` matrices over `R`. -/
def blockDiagMatrix {N : ℕ} {α β R : Type*} [Zero R]
    (blocks : Fin N → Matrix α β R) : Matrix (Fin N × α) (Fin N × β) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then blocks p.1 p.2 q.2 else 0

/-- Definitional unfolding of `blockDiagMatrix`. -/
theorem blockDiagMatrix_def {N : ℕ} {α β R : Type*} [Zero R] (blocks : Fin N → Matrix α β R) :
    blockDiagMatrix blocks =
      Matrix.of fun p q ↦ if p.1 = q.1 then blocks p.1 p.2 q.2 else 0 := rfl

/-- Diagonal block evaluation of `blockDiagMatrix`. -/
@[simp, grind =]
theorem blockDiagMatrix_apply_same {N : ℕ} {α β R : Type*} [Zero R]
    (blocks : Fin N → Matrix α β R) (i : Fin N) (a : α) (b : β) :
    blockDiagMatrix blocks (i, a) (i, b) = blocks i a b := by
  simp [blockDiagMatrix]

/-- Off-diagonal block evaluation of `blockDiagMatrix`. -/
@[simp, grind =]
theorem blockDiagMatrix_apply_ne {N : ℕ} {α β R : Type*} [Zero R]
    (blocks : Fin N → Matrix α β R) {i j : Fin N} (hij : i ≠ j) (a : α) (b : β) :
    blockDiagMatrix blocks (i, a) (j, b) = 0 := by
  simp [blockDiagMatrix, hij]

/-- Transposing a `blockDiagMatrix` transposes each diagonal block. -/
theorem blockDiagMatrix_transpose {N : ℕ} {α β R : Type*} [Zero R]
    (blocks : Fin N → Matrix α β R) :
    (blockDiagMatrix blocks)ᵀ = blockDiagMatrix fun i ↦ (blocks i)ᵀ := by
  ext ⟨i, b⟩ ⟨j, a⟩
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

/-- Multiplying two `blockDiagMatrix` matrices multiplies their diagonal blocks componentwise. -/
theorem blockDiagMatrix_mul_blockDiagMatrix {N : ℕ} {α β γ R : Type*} [Fintype β]
    [NonUnitalNonAssocSemiring R] (A : Fin N → Matrix α β R) (B : Fin N → Matrix β γ R) :
    blockDiagMatrix A * blockDiagMatrix B = blockDiagMatrix fun i ↦ A i * B i := by
  ext ⟨i, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp [Matrix.mul_apply]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [blockDiagMatrix_apply_ne _ hij]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · simp [Ne.symm hki]

/-- Action of `blockDiagMatrix` on a block-indexed vector. -/
theorem blockDiagMatrix_mulVec {N : ℕ} {α β R : Type*} [Fintype β]
    [NonUnitalNonAssocSemiring R]
    (blocks : Fin N → Matrix α β R) (v : Fin N × β → R) (i : Fin N) (a : α) :
    (blockDiagMatrix blocks *ᵥ v) (i, a) = (blocks i *ᵥ fun b ↦ v (i, b)) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Ne.symm hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Entrywise map commutes with `blockDiagMatrix` when `0 ↦ 0`. -/
theorem blockDiagMatrix_map {N : ℕ} {α β R S : Type*} [Zero R] [Zero S]
    (blocks : Fin N → Matrix α β R) (f : R → S) (hf : f 0 = 0) :
    (blockDiagMatrix blocks).map f = blockDiagMatrix fun i ↦ (blocks i).map f := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, hf]

/-- The `i`-th sensor observation row `C_i : Matrix (Fin 1) (Fin n) ℝ` extracted from
`C : Matrix (Fin N) (Fin n) ℝ`. -/
def sensorRow {N n : ℕ} (C : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) : Matrix (Fin 1) (Fin n) ℝ :=
  Matrix.of fun _ j ↦ C i j

/-- Definitional unfolding of `sensorRow`. -/
theorem sensorRow_def {N n : ℕ} (C : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) :
    sensorRow C i = Matrix.of fun _ j ↦ C i j := rfl

/-- Entrywise evaluation of `sensorRow`. -/
@[simp, grind =]
theorem sensorRow_apply {N n : ℕ} (C : Matrix (Fin N) (Fin n) ℝ) (i : Fin N)
    (r : Fin 1) (j : Fin n) : sensorRow C i r j = C i j := rfl

/-- Block-diagonal observation matrix `D_C = blockdiag(C_0, ..., C_{N-1})` of size
`(N * 1) × (N * n)` associated with `C : Matrix (Fin N) (Fin n) ℝ`. -/
def obsDiagMatrix {N n : ℕ} (C : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin N × Fin 1) (Fin N × Fin n) ℝ := blockDiagMatrix (sensorRow C)

/-- Definitional unfolding of `obsDiagMatrix`. -/
theorem obsDiagMatrix_def {N n : ℕ} (C : Matrix (Fin N) (Fin n) ℝ) :
    obsDiagMatrix C = blockDiagMatrix (sensorRow C) := rfl

/-- Symmetric block-diagonal observation Gramian `D_Cᵀ * D_C` of size `(N * n) × (N * n)`. -/
def obsDiagGram {N n : ℕ} (C : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ := (obsDiagMatrix C)ᵀ * obsDiagMatrix C

/-- Definitional unfolding of `obsDiagGram`. -/
theorem obsDiagGram_def {N n : ℕ} (C : Matrix (Fin N) (Fin n) ℝ) :
    obsDiagGram C = (obsDiagMatrix C)ᵀ * obsDiagMatrix C := rfl

/-- `obsDiagGram C` decomposes as `blockdiag(C_0ᵀ * C_0, ..., C_{N-1}ᵀ * C_{N-1})`. -/
theorem obsDiagGram_eq_blockDiagMatrix {N n : ℕ} (C : Matrix (Fin N) (Fin n) ℝ) :
    obsDiagGram C = blockDiagMatrix fun i ↦ (sensorRow C i)ᵀ * sensorRow C i := by
  rw [obsDiagGram_def, obsDiagMatrix_def, blockDiagMatrix_transpose,
    blockDiagMatrix_mul_blockDiagMatrix]

/-- Block-diagonal estimator feedback gain matrix `K = blockdiag(K_0, ..., K_{N-1})` of size
`(N * n) × (N * n)`. -/
def gainDiagMatrix {N n : ℕ} (K : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ := blockDiagMatrix K

/-- Definitional unfolding of `gainDiagMatrix`. -/
theorem gainDiagMatrix_def {N n : ℕ} (K : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    gainDiagMatrix K = blockDiagMatrix K := rfl

/-- The `i`-th standard unit column vector `b_i^{m+1} : Matrix (Fin (m + 1)) (Fin 1) ℝ`. -/
def coordUnitVec (m : ℕ) (i : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ if r = i then 1 else 0

/-- Definitional unfolding of `coordUnitVec`. -/
theorem coordUnitVec_def (m : ℕ) (i : Fin (m + 1)) :
    coordUnitVec m i = Matrix.of fun r _ ↦ if r = i then 1 else 0 := rfl

/-- Entrywise evaluation of `coordUnitVec`. -/
@[simp, grind =]
theorem coordUnitVec_apply (m : ℕ) (i r : Fin (m + 1)) (c : Fin 1) :
    coordUnitVec m i r c = if r = i then 1 else 0 := rfl

/-- Block-row extraction matrix `\Xi_{i,m}^{|\alpha|}` of type
`Matrix \alpha (Fin (m + 1) \times \alpha) \mathbb{R}` projecting onto the `i`-th block. -/
def extractBlockMat (m : ℕ) (i : Fin (m + 1)) (α : Type*) [DecidableEq α] :
    Matrix α (Fin (m + 1) × α) ℝ :=
  ((coordUnitVec m i ⊗ₖ (1 : Matrix α α ℝ))ᵀ).submatrix (fun a ↦ (0, a)) id

/-- Definitional unfolding of `extractBlockMat`. -/
theorem extractBlockMat_def (m : ℕ) (i : Fin (m + 1)) (α : Type*) [DecidableEq α] :
    extractBlockMat m i α =
      ((coordUnitVec m i ⊗ₖ (1 : Matrix α α ℝ))ᵀ).submatrix (fun a ↦ (0, a)) id := rfl

/-- Entrywise evaluation of `extractBlockMat` on block `i`. -/
@[simp, grind =]
theorem extractBlockMat_apply_same (m : ℕ) (i : Fin (m + 1)) (α : Type*) [DecidableEq α]
    (a b : α) : extractBlockMat m i α a (i, b) = (1 : Matrix α α ℝ) b a := by
  dsimp only [extractBlockMat]
  simp [Matrix.one_apply, eq_comm]

/-- Entrywise evaluation of `extractBlockMat` off block `i`. -/
@[simp, grind =]
theorem extractBlockMat_apply_ne (m : ℕ) (i : Fin (m + 1)) (α : Type*) [DecidableEq α]
    {r : Fin (m + 1)} (hr : r ≠ i) (a b : α) : extractBlockMat m i α a (r, b) = 0 := by
  dsimp only [extractBlockMat]
  simp [hr]

/-- Multiplying `extractBlockMat m i α` by a stacked vector extracts its `i`-th block. -/
theorem extractBlockMat_mulVec (m : ℕ) (i : Fin (m + 1)) (α : Type*) [Fintype α] [DecidableEq α]
    (v : Fin (m + 1) × α → ℝ) : extractBlockMat m i α *ᵥ v = fun a ↦ v (i, a) := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
  · intro r _ hri
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [hri]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma kronCoordVec_mulVec (m : ℕ) (i : Fin (m + 1)) {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) (w : β → ℝ) (r : Fin (m + 1)) (a : α) :
    ((coordUnitVec m i ⊗ₖ M).submatrix id (fun b ↦ (0, b)) *ᵥ w) (r, a) =
      if r = i then (M *ᵥ w) a else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Matrix.kronecker_apply,
    coordUnitVec_apply]
  by_cases hri : r = i
  · simp [hri]
  · simp [hri]

private lemma kronCoordVec_mul_matrix (m : ℕ) (i : Fin (m + 1)) {α β γ : Type*} [Fintype β]
    (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (coordUnitVec m i ⊗ₖ M).submatrix id (fun b ↦ (0, b)) * N =
      (coordUnitVec m i ⊗ₖ (M * N)).submatrix id (fun c ↦ (0, c)) := by
  ext ⟨r, a⟩ c
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.kronecker_apply,
    coordUnitVec_apply]
  by_cases hri : r = i
  · simp [hri]
  · simp [hri]

/-- Modified augmented system-consensus matrix `\overline{PA}` with top block row
`delaySplitMatrix P τ r ⊗ₖ A^{r+1}` for `0 ≤ r ≤ τBar` (`\eqref{eq_aug_WA}`). -/
def modifiedAugmentedMatrix {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    Matrix (Fin (τBar + 1) × (Fin N × Fin n)) (Fin (τBar + 1) × (Fin N × Fin n)) ℝ :=
  blockCompanion fun r ↦ delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1))

/-- Definitional unfolding of `modifiedAugmentedMatrix`. -/
theorem modifiedAugmentedMatrix_def {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    modifiedAugmentedMatrix P A τ τBar =
      blockCompanion fun r ↦ delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)) := rfl

/-- Delay-free closed-loop estimator error transition matrix
`\widehat{A} = P ⊗ A - K \overline{D}_C (P ⊗ A)` (`\eqref{eq_err_nodelay}`). -/
def delayFreeClosedLoopMatrix {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ)
    (K : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ := P ⊗ₖ A - K * obsDiagGram C * (P ⊗ₖ A)

/-- Definitional unfolding of `delayFreeClosedLoopMatrix`. -/
theorem delayFreeClosedLoopMatrix_def {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ)
    (K : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    delayFreeClosedLoopMatrix P A C K = P ⊗ₖ A - K * obsDiagGram C * (P ⊗ₖ A) := rfl

/-- Delayed closed-loop estimator error transition matrix
`\underline{\widehat{A}} = \overline{PA} - (b_0^{\overline{\tau}+1} \otimes K \overline{D}_C)
\Xi_{0,\overline{\tau}}^{Nn} \overline{PA}` (`\eqref{eq_err1}`). -/
def closedLoopDelayMatrix {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ)
    (K : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    Matrix (Fin (τBar + 1) × (Fin N × Fin n)) (Fin (τBar + 1) × (Fin N × Fin n)) ℝ :=
  modifiedAugmentedMatrix P A τ τBar -
    (coordUnitVec τBar 0 ⊗ₖ (K * obsDiagGram C)).submatrix id (fun p ↦ (0, p)) *
      extractBlockMat τBar 0 (Fin N × Fin n) * modifiedAugmentedMatrix P A τ τBar

/-- Definitional unfolding of `closedLoopDelayMatrix`. -/
theorem closedLoopDelayMatrix_def {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ)
    (K : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    closedLoopDelayMatrix P A C K τ τBar =
      modifiedAugmentedMatrix P A τ τBar -
        (coordUnitVec τBar 0 ⊗ₖ (K * obsDiagGram C)).submatrix id (fun p ↦ (0, p)) *
          extractBlockMat τBar 0 (Fin N × Fin n) * modifiedAugmentedMatrix P A τ τBar := rfl

/-- `closedLoopDelayMatrix P A C K τ τBar` simplifies to the block companion matrix whose `r`-th
top block is `(1 - K * obsDiagGram C) * (delaySplitMatrix P τ r.val ⊗ₖ A ^ (r.val + 1))`. -/
theorem closedLoopDelayMatrix_eq_blockCompanion {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ)
    (K : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    closedLoopDelayMatrix P A C K τ τBar =
      blockCompanion fun r ↦
        (1 - K * obsDiagGram C) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1))) := by
  let M := K * obsDiagGram C
  let B : Fin (τBar + 1) → Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
    fun r ↦ delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1))
  have hproj :
      (coordUnitVec τBar 0 ⊗ₖ M).submatrix id (fun p ↦ (0, p)) *
          extractBlockMat τBar 0 (Fin N × Fin n) =
        Matrix.of fun p q : Fin (τBar + 1) × (Fin N × Fin n) ↦
          if p.1 = 0 ∧ q.1 = 0 then M p.2 q.2 else 0 := by
    ext ⟨b₁, p₁⟩ ⟨b₂, p₂⟩
    rw [Matrix.mul_apply, Matrix.of_apply]
    dsimp only
    by_cases hb₁ : b₁ = 0
    · by_cases hb₂ : b₂ = 0
      · simp [hb₁, hb₂, Matrix.one_apply]
      · simp [hb₁, hb₂]
    · by_cases hb₂ : b₂ = 0
      · simp [hb₁, hb₂, Matrix.one_apply]
      · simp [hb₁, hb₂]
  ext ⟨b₁, p₁⟩ ⟨b₃, p₃⟩
  rw [closedLoopDelayMatrix_def, Matrix.sub_apply, modifiedAugmentedMatrix_def]
  change blockCompanion B (b₁, p₁) (b₃, p₃) -
      (((coordUnitVec τBar 0 ⊗ₖ M).submatrix id (fun p ↦ (0, p)) *
        extractBlockMat τBar 0 (Fin N × Fin n)) * blockCompanion B) (b₁, p₁) (b₃, p₃) =
    blockCompanion (fun r ↦ (1 - M) * B r) (b₁, p₁) (b₃, p₃)
  rw [hproj, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hb₁ : b₁ = 0
  · subst hb₁
    rw [Finset.sum_eq_single 0]
    · simp [Matrix.sub_mul, Matrix.mul_apply]
    · intro b₂ _ hb₂
      refine Finset.sum_eq_zero fun p₂ _ ↦ ?_
      simp [hb₂]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  · have hzero :
        (∑ b₂ : Fin (τBar + 1), ∑ p₂ : Fin N × Fin n,
          (Matrix.of fun p q : Fin (τBar + 1) × (Fin N × Fin n) ↦
            if p.1 = 0 ∧ q.1 = 0 then M p.2 q.2 else 0) (b₁, p₁) (b₂, p₂) *
            blockCompanion B (b₂, p₂) (b₃, p₃)) = 0 := by
      refine Finset.sum_eq_zero fun b₂ _ ↦ Finset.sum_eq_zero fun p₂ _ ↦ ?_
      simp [hb₁]
    rw [hzero, sub_zero]
    by_cases hsucc : b₁.val = b₃.val + 1
    · rw [blockCompanion_apply_succ_of_eq _ hsucc, blockCompanion_apply_succ_of_eq _ hsucc]
    · rw [blockCompanion_apply_of_ne _ (Fin.val_ne_of_ne hb₁) hsucc,
        blockCompanion_apply_of_ne _ (Fin.val_ne_of_ne hb₁) hsucc]

end EstimatorMatrices

/-! ### 2. Sensor-Level vs. Augmented Estimator and Error Dynamics Equivalence -/

section EstimatorEquivalence

private lemma modifiedAugmentedMatrix_mulVec_zero {N n τBar : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ) (v : Fin (τBar + 1) × (Fin N × Fin n) → ℝ)
    (i : Fin N) (l : Fin n) :
    (modifiedAugmentedMatrix P A τ τBar *ᵥ v) (0, (i, l)) =
      ∑ r : Fin (τBar + 1), ∑ j : Fin N,
        delaySplitMatrix P τ r.val i j * ((A ^ (r.val + 1)) *ᵥ fun m ↦ v (r, (j, m))) l := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [modifiedAugmentedMatrix_def, blockCompanion_apply_zero, Matrix.kronecker_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma modifiedAugmentedMatrix_mulVec_of_ne_zero {N n τBar : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ) (v : Fin (τBar + 1) × (Fin N × Fin n) → ℝ)
    {b : Fin (τBar + 1)} (hb : b ≠ 0) (i : Fin N) (l : Fin n) :
    (modifiedAugmentedMatrix P A τ τBar *ᵥ v) (b, (i, l)) =
      v (⟨b.val - 1, by omega⟩, (i, l)) := by
  have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb)
  let b₀ : Fin (τBar + 1) := ⟨b.val - 1, by omega⟩
  have hsucc : b.val = b₀.val + 1 := by
    dsimp [b₀]
    omega
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single b₀]
  · simp only [modifiedAugmentedMatrix_def, blockCompanion_apply_succ_of_eq _ hsucc]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single l]
      · simp
        dsimp [b₀]
      · intro m _ hml
        simp [show (i, l) ≠ (i, m) from fun h ↦ hml (Prod.mk.inj h).2.symm]
      · intro hl
        exact absurd (Finset.mem_univ l) hl
    · intro j _ hji
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [show (i, l) ≠ (j, m) from fun h ↦ hji (Prod.mk.inj h).1.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro b₂ _ hb₂
    have hne_succ : b.val ≠ b₂.val + 1 := by
      intro heq
      apply hb₂
      ext
      dsimp [b₀]
      omega
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [modifiedAugmentedMatrix_def, blockCompanion_apply_of_ne _ (Fin.val_ne_of_ne hb) hne_succ]
  · intro hb₀
    exact absurd (Finset.mem_univ b₀) hb₀

/-- Sensor `i`'s local a-priori state estimate `\widehat{x}^i_{k|k-1}` formed by fusing
delayed neighbor posterior estimates `\widehat{x}^j_{k-1-r|k-1-r}` propagated by `A ^ (r + 1)`
(`\eqref{eq_p}`). -/
def localAprioriUpdate {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (τ : Fin N → Fin N → ℕ) (τBar : ℕ)
    (xHat : ℕ → Fin N → Fin n → ℝ) (k : ℕ) (i : Fin N) : Fin n → ℝ :=
  P i i • (A *ᵥ xHat (k - 1) i) +
    ∑ j ∈ Finset.univ.erase i, ∑ r ∈ Finset.range (τBar + 1),
      if τ i j = r then P i j • ((A ^ (r + 1)) *ᵥ xHat (k - 1 - r) j) else 0

/-- Definitional unfolding of `localAprioriUpdate`. -/
theorem localAprioriUpdate_def {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (τ : Fin N → Fin N → ℕ) (τBar : ℕ)
    (xHat : ℕ → Fin N → Fin n → ℝ) (k : ℕ) (i : Fin N) :
    localAprioriUpdate P A τ τBar xHat k i =
      P i i • (A *ᵥ xHat (k - 1) i) +
        ∑ j ∈ Finset.univ.erase i, ∑ r ∈ Finset.range (τBar + 1),
          if τ i j = r then P i j • ((A ^ (r + 1)) *ᵥ xHat (k - 1 - r) j) else 0 := rfl

/-- Under `BoundedDelay τ τBar`, `localAprioriUpdate` simplifies to the double sum over
`r : Fin (τBar + 1)` and `j : Fin N` weighted by `delaySplitMatrix P τ r.val i j`. -/
theorem localAprioriUpdate_eq_sum_delaySplitMatrix {N n : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : BoundedDelay τ τBar)
    (xHat : ℕ → Fin N → Fin n → ℝ) (k : ℕ) (i : Fin N) :
    localAprioriUpdate P A τ τBar xHat k i =
      ∑ r : Fin (τBar + 1), ∑ j : Fin N,
        delaySplitMatrix P τ r.val i j • ((A ^ (r.val + 1)) *ᵥ xHat (k - 1 - r.val) j) := by
  rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    localAprioriUpdate_def]
  congr 1
  · rw [Finset.sum_eq_single (0 : Fin (τBar + 1))]
    · simp [hτ.2 i]
    · intro r _ hr
      have hne : τ i i ≠ r.val := by
        rw [hτ.2 i]
        exact Ne.symm (Fin.val_ne_of_ne hr)
      simp [delaySplitMatrix_apply, hne]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun r ↦
      delaySplitMatrix P τ r i j • ((A ^ (r + 1)) *ᵥ xHat (k - 1 - r) j))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases htr : τ i j = r
    · simp [delaySplitMatrix_apply, htr]
    · simp [delaySplitMatrix_apply, htr]

/-- Sensor `i`'s local posterior measurement update
`\widehat{x}^i_{k|k} = \widehat{x}^i_{k|k-1} + K_i C_iᵀ (y^i_k - C_i \widehat{x}^i_{k|k-1})`
(`\eqref{eq_m}`). -/
def localPosteriorUpdate {N n : ℕ} (C : Matrix (Fin N) (Fin n) ℝ)
    (K_i : Matrix (Fin n) (Fin n) ℝ) (i : Fin N)
    (xPrior_i : Fin n → ℝ) (y_i : Fin 1 → ℝ) : Fin n → ℝ :=
  xPrior_i + (K_i * (sensorRow C i)ᵀ) *ᵥ (y_i - sensorRow C i *ᵥ xPrior_i)

/-- Definitional unfolding of `localPosteriorUpdate`. -/
theorem localPosteriorUpdate_def {N n : ℕ} (C : Matrix (Fin N) (Fin n) ℝ)
    (K_i : Matrix (Fin n) (Fin n) ℝ) (i : Fin N)
    (xPrior_i : Fin n → ℝ) (y_i : Fin 1 → ℝ) :
    localPosteriorUpdate C K_i i xPrior_i y_i =
      xPrior_i + (K_i * (sensorRow C i)ᵀ) *ᵥ (y_i - sensorRow C i *ᵥ xPrior_i) := rfl

/-- Delay-window stacking operator mapping `seq : ℕ → α → ℝ` at time `k` to the `(τBar + 1)`-block
vector `(seq k, seq (k - 1), ..., seq (k - τBar))`. -/
def stackWindow {α : Type*} (τBar : ℕ) (seq : ℕ → α → ℝ) (k : ℕ) : Fin (τBar + 1) × α → ℝ :=
  fun p ↦ seq (k - p.1.val) p.2

/-- Definitional unfolding of `stackWindow`. -/
theorem stackWindow_def {α : Type*} (τBar : ℕ) (seq : ℕ → α → ℝ) (k : ℕ) :
    stackWindow τBar seq k = fun p ↦ seq (k - p.1.val) p.2 := rfl

/-- Pointwise evaluation of `stackWindow`. -/
@[simp, grind =]
theorem stackWindow_apply {α : Type*} (τBar : ℕ) (seq : ℕ → α → ℝ) (k : ℕ)
    (b : Fin (τBar + 1)) (a : α) : stackWindow τBar seq k (b, a) = seq (k - b.val) a := rfl

/-- Applying `modifiedAugmentedMatrix P A τ τBar` to `stackWindow τBar xHat k` (for `k ≥ τBar`)
produces `localAprioriUpdate P A τ τBar xHat (k + 1)` in block `0` and shifts the buffered
posterior estimates `xHat (k + 1 - b)` into blocks `b ≥ 1` (`\eqref{eq_p_aug}`). -/
theorem stackWindow_apriori_eq {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {τ : Fin N → Fin N → ℕ} {τBar : ℕ}
    (hτ : BoundedDelay τ τBar) (xHat : ℕ → Fin N → Fin n → ℝ)
    {k : ℕ} (hk : τBar ≤ k) :
    (fun p : Fin (τBar + 1) × (Fin N × Fin n) ↦
      if p.1 = 0 then localAprioriUpdate P A τ τBar xHat (k + 1) p.2.1 p.2.2
      else xHat (k + 1 - p.1.val) p.2.1 p.2.2) =
      modifiedAugmentedMatrix P A τ τBar *ᵥ
        stackWindow τBar (fun t p ↦ xHat t p.1 p.2) k := by
  ext ⟨b, i, l⟩
  by_cases hb : b = 0
  · subst hb
    rw [modifiedAugmentedMatrix_mulVec_zero]
    simp only [↓reduceIte, localAprioriUpdate_eq_sum_delaySplitMatrix P A hτ,
      Nat.add_sub_cancel, stackWindow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rw [modifiedAugmentedMatrix_mulVec_of_ne_zero P A τ _ hb]
    have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb)
    have hb_le : b.val ≤ k + 1 := by
      have hlt := Nat.lt_succ_iff.mp b.isLt
      omega
    have hsub_eq : k + 1 - b.val = k - (b.val - 1) := by omega
    simp [hb, hsub_eq]

/-- The augmented measurement-update equation modifies block `0` of `xPrior` via
`localPosteriorUpdate` at every sensor while leaving blocks `b ≥ 1` unchanged
(`\eqref{eq_m_aug}`). -/
theorem stackWindow_posterior_eq {N n τBar : ℕ} (C : Matrix (Fin N) (Fin n) ℝ)
    (K : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (xPrior : Fin (τBar + 1) × (Fin N × Fin n) → ℝ) (y : Fin N × Fin 1 → ℝ) :
    (fun p : Fin (τBar + 1) × (Fin N × Fin n) ↦
      if p.1 = 0 then
        localPosteriorUpdate C (K p.2.1) p.2.1
          (fun j ↦ xPrior (0, (p.2.1, j))) (fun r ↦ y (p.2.1, r)) p.2.2
      else xPrior p) =
      xPrior +
        (coordUnitVec τBar 0 ⊗ₖ (gainDiagMatrix K * (obsDiagMatrix C)ᵀ)).submatrix
          id (fun q ↦ (0, q)) *ᵥ
          (y - obsDiagMatrix C *ᵥ (extractBlockMat τBar 0 (Fin N × Fin n) *ᵥ xPrior)) := by
  have hKC : gainDiagMatrix K * (obsDiagMatrix C)ᵀ =
      blockDiagMatrix fun i ↦ K i * (sensorRow C i)ᵀ := by
    rw [gainDiagMatrix_def, obsDiagMatrix_def, blockDiagMatrix_transpose,
      blockDiagMatrix_mul_blockDiagMatrix]
  ext ⟨b, i, l⟩
  rw [Pi.add_apply, kronCoordVec_mulVec]
  by_cases hb : b = 0
  · subst hb
    simp only [↓reduceIte, localPosteriorUpdate_def, Pi.add_apply, add_right_inj]
    rw [hKC, blockDiagMatrix_mulVec]
    congr 1
    ext r
    rw [Pi.sub_apply]
    change y (i, r) - (sensorRow C i *ᵥ fun j ↦ xPrior (0, (i, j))) r =
      y (i, r) - (blockDiagMatrix (sensorRow C) *ᵥ
        (extractBlockMat τBar 0 (Fin N × Fin n) *ᵥ xPrior)) (i, r)
    rw [blockDiagMatrix_mulVec, extractBlockMat_mulVec]
  · simp [hb]

/-- Combining the a-priori consensus update and posterior innovation update yields the one-step
augmented estimator recursion `stackWindow_estimator_step`. -/
theorem stackWindow_estimator_step {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ)
    (K : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : BoundedDelay τ τBar)
    (xHat : ℕ → Fin N → Fin n → ℝ) (y : Fin N × Fin 1 → ℝ)
    {k : ℕ} (hk : τBar ≤ k)
    (hpost : ∀ i : Fin N, xHat (k + 1) i =
      localPosteriorUpdate C (K i) i (localAprioriUpdate P A τ τBar xHat (k + 1) i)
        (fun r ↦ y (i, r))) :
    let xPriorAug := modifiedAugmentedMatrix P A τ τBar *ᵥ
      stackWindow τBar (fun t p ↦ xHat t p.1 p.2) k
    stackWindow τBar (fun t p ↦ xHat t p.1 p.2) (k + 1) =
      xPriorAug +
        (coordUnitVec τBar 0 ⊗ₖ (gainDiagMatrix K * (obsDiagMatrix C)ᵀ)).submatrix
          id (fun q ↦ (0, q)) *ᵥ
          (y - obsDiagMatrix C *ᵥ (extractBlockMat τBar 0 (Fin N × Fin n) *ᵥ xPriorAug)) := by
  intro xPriorAug
  have hap : xPriorAug = fun p : Fin (τBar + 1) × (Fin N × Fin n) ↦
      if p.1 = 0 then localAprioriUpdate P A τ τBar xHat (k + 1) p.2.1 p.2.2
      else xHat (k + 1 - p.1.val) p.2.1 p.2.2 :=
    (stackWindow_apriori_eq P A hτ xHat hk).symm
  rw [← stackWindow_posterior_eq C K xPriorAug y]
  ext ⟨b, i, l⟩
  by_cases hb : b = 0
  · subst hb
    have h0 : (fun j : Fin n ↦ xPriorAug (0, (i, j))) =
        localAprioriUpdate P A τ τBar xHat (k + 1) i := by
      ext j
      rw [hap]
      simp
    simp only [stackWindow_apply, Fin.val_zero, Nat.sub_zero, ↓reduceIte, hpost i, h0]
  · simp only [stackWindow_apply, hb, ↓reduceIte]
    rw [hap]
    simp [hb]

private lemma state_succ_eq_pow_add_noise {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x ν : ℕ → Fin n → ℝ) (hx : ∀ t : ℕ, x (t + 1) = A *ᵥ x t + ν (t + 1))
    {r m : ℕ} (hr : r ≤ m) :
    x (m + 1) = (A ^ (r + 1)) *ᵥ x (m - r) + ν (m + 1) +
      ∑ s ∈ Finset.Icc 1 r, (A ^ s) *ᵥ ν (m + 1 - s) := by
  induction r with
  | zero => simp [hx m]
  | succ r ih =>
    have hr_le : r ≤ m := Nat.le_of_succ_le hr
    have hstep : m - r = (m - (r + 1)) + 1 := by omega
    have hsub_eq : m - (r + 1) + 1 = m + 1 - (r + 1) := by omega
    have hicc_ins : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [ih hr_le, hstep, hx (m - (r + 1)), hsub_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ, hicc_ins, Finset.sum_insert (by simp)]
    abel

/-- **Exact noisy augmented state step (Formalization Note 1)**: for row-stochastic `P`, bounded
delays `∀ i j, τ i j ≤ τBar`, and noisy plant `x (t + 1) = A *ᵥ x t + ν (t + 1)`, the block-0
difference `stackWindow τBar (fun t p ↦ x t p.2) (k + 1) (0, (i, j)) -
(modifiedAugmentedMatrix P A τ τBar *ᵥ stackWindow τBar (fun t p ↦ x t p.2) k) (0, (i, j))`
equals `ν (k + 1) j` plus the delay-weighted sum of propagated past process-noise terms. -/
theorem augState_step_noisy {N n : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin N))
    (A : Matrix (Fin n) (Fin n) ℝ) {τ : Fin N → Fin N → ℕ} {τBar : ℕ}
    (hτ : ∀ i j, τ i j ≤ τBar) (x ν : ℕ → Fin n → ℝ)
    (hx : ∀ t : ℕ, x (t + 1) = A *ᵥ x t + ν (t + 1))
    {k : ℕ} (hk : τBar ≤ k) (i : Fin N) (j : Fin n) :
    stackWindow τBar (fun t p ↦ x t p.2) (k + 1) (0, (i, j)) -
        (modifiedAugmentedMatrix P A τ τBar *ᵥ
          stackWindow τBar (fun t p ↦ x t p.2) k) (0, (i, j)) =
      ν (k + 1) j +
        ∑ r ∈ Finset.Icc 1 τBar,
          (∑ l : Fin N, delaySplitMatrix P τ r i l) *
            (∑ s ∈ Finset.Icc 1 r, ((A ^ s) *ᵥ ν (k + 1 - s)) j) := by
  have hrow_sum : (∑ r : Fin (τBar + 1), ∑ l : Fin N, delaySplitMatrix P τ r.val i l) = 1 := by
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin N, ∑ r : Fin (τBar + 1), delaySplitMatrix P τ r.val i l = P i l := by
      intro l
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ delaySplitMatrix P τ r i l)]
      simpa only [Matrix.sum_apply] using congrFun (congrFun (sum_delaySplitMatrix_eq P hτ) i) l
    simp_rw [hinner]
    exact Matrix.sum_row_of_mem_rowStochastic hP i
  have hmul :
      (modifiedAugmentedMatrix P A τ τBar *ᵥ
          stackWindow τBar (fun t p ↦ x t p.2) k) (0, (i, j)) =
        ∑ r : Fin (τBar + 1),
          (∑ l : Fin N, delaySplitMatrix P τ r.val i l) *
            ((A ^ (r.val + 1)) *ᵥ x (k - r.val)) j := by
    rw [modifiedAugmentedMatrix_mulVec_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    rfl
  have hpow_sub : ∀ r : Fin (τBar + 1),
      ((A ^ (r.val + 1)) *ᵥ x (k - r.val)) j =
        x (k + 1) j - ν (k + 1) j -
          (∑ s ∈ Finset.Icc 1 r.val, ((A ^ s) *ᵥ ν (k + 1 - s)) j) := by
    intro r
    have hst := congrFun (state_succ_eq_pow_add_noise A x ν hx
      ((Nat.lt_succ_iff.mp r.isLt).trans hk)) j
    simp only [Pi.add_apply, Finset.sum_apply] at hst
    linarith
  rw [stackWindow_apply, Fin.val_zero, Nat.sub_zero, hmul]
  simp_rw [hpow_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow_sum, one_mul]
  have hicc :
      (∑ r : Fin (τBar + 1),
          (∑ l : Fin N, delaySplitMatrix P τ r.val i l) *
            (∑ s ∈ Finset.Icc 1 r.val, ((A ^ s) *ᵥ ν (k + 1 - s)) j)) =
        ∑ r ∈ Finset.Icc 1 τBar,
          (∑ l : Fin N, delaySplitMatrix P τ r i l) *
            (∑ s ∈ Finset.Icc 1 r, ((A ^ s) *ᵥ ν (k + 1 - s)) j) := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦
      (∑ l : Fin N, delaySplitMatrix P τ r i l) *
        (∑ s ∈ Finset.Icc 1 r, ((A ^ s) *ᵥ ν (k + 1 - s)) j)), Finset.sum_range_succ']
    simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, mul_zero, add_zero]
    refine Finset.sum_bij (fun (r : ℕ) (_ : r ∈ Finset.range τBar) ↦ r + 1) ?_
      (fun _ _ _ _ h ↦ Nat.succ.inj h) ?_ (fun _ _ ↦ rfl)
    · intro r hr
      have hlt := Finset.mem_range.mp hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro b hb
      have hmem := Finset.mem_Icc.mp hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hicc]
  ring

/-- **Counterexample witness to single-step noise propagation (Formalization Note 1)**: for
`N = 2, n = 1, τBar = 1` with positive irreducible self-damped row-stochastic `P`, invertible
self-damped `A = 1`, delayed link `τ 0 1 = 1` (`P 0 1 = 1/2`), and constant process noise
`ν t = 1`, the block-0 discrepancy in `stackWindow 1 x 2 - \overline{PA} stackWindow 1 x 1`
equals `3/2 ≠ 1 = ν 2 0`. -/
theorem exists_counterexample_noisy_augState_step :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (τ : Fin 2 → Fin 2 → ℕ) (x ν : ℕ → Fin 1 → ℝ),
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ P.IsIrreducible ∧ (∀ i, 0 < P i i) ∧
      IsUnit A.det ∧ (∀ i, A i i ≠ 0) ∧ BoundedDelay τ 1 ∧
      (∀ t : ℕ, x (t + 1) = A *ᵥ x t + ν (t + 1)) ∧
      stackWindow 1 (fun t p ↦ x t p.2) 2 (0, (0, 0)) -
          (modifiedAugmentedMatrix P A τ 1 *ᵥ
            stackWindow 1 (fun t p ↦ x t p.2) 1) (0, (0, 0)) ≠ ν 2 0 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let τ : Fin 2 → Fin 2 → ℕ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let x : ℕ → Fin 1 → ℝ := fun t _ ↦ (t : ℝ)
  let ν : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  have hP_pos : ∀ i j, 0 < P i j := fun _ _ ↦ by simp [P]
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ (hP_pos i j).le, fun i ↦ ?_⟩
    fin_cases i
    · simp [P]
    · simp [P]
  have hP_irr : P.IsIrreducible :=
    (Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ (hP_pos i j).le).mpr
      fun i j ↦ Matrix.hasAccess_of_pos (hP_pos i j)
  have hτ : BoundedDelay τ 1 := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · fin_cases j
        · simp [τ]
        · simp [τ]
      · fin_cases j
        · simp [τ]
        · simp [τ]
    · fin_cases i
      · simp [τ]
      · simp [τ]
  have hx : ∀ t : ℕ, x (t + 1) = A *ᵥ x t + ν (t + 1) := by
    intro t
    ext j
    fin_cases j
    simp [x, A, ν]
  have hA_diag : ∀ i, A i i ≠ 0 := by
    intro i
    fin_cases i
    simp [A]
  refine ⟨P, A, τ, x, ν, hP, hP_irr, fun i ↦ hP_pos i i, by simp [A],
    hA_diag, hτ, hx, ne_of_eq_of_ne
    (augState_step_noisy hP A hτ.1 x ν hx (k := 1) le_rfl 0 0) ?_⟩
  simp only [Finset.Icc_self, Fin.sum_univ_two, Finset.sum_singleton, delaySplitMatrix_apply]
  simp [P, A, τ, ν]

/-- **Noiseless augmented state step**: for row-stochastic `P`, bounded delays
`∀ i j, τ i j ≤ τBar`, `k ≥ τBar`, and noiseless plant `x (t + 1) = A *ᵥ x t`,
`stackWindow τBar (fun t p ↦ x t p.2) (k + 1) =
modifiedAugmentedMatrix P A τ τBar *ᵥ stackWindow τBar (fun t p ↦ x t p.2) k`. -/
theorem augState_step_noiseless {N n : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin N))
    (A : Matrix (Fin n) (Fin n) ℝ) {τ : Fin N → Fin N → ℕ} {τBar : ℕ}
    (hτ : ∀ i j, τ i j ≤ τBar) (x : ℕ → Fin n → ℝ)
    (hx : ∀ t : ℕ, x (t + 1) = A *ᵥ x t) {k : ℕ} (hk : τBar ≤ k) :
    stackWindow τBar (fun t p ↦ x t p.2) (k + 1) =
      modifiedAugmentedMatrix P A τ τBar *ᵥ stackWindow τBar (fun t p ↦ x t p.2) k := by
  have hx0 : ∀ t : ℕ, x (t + 1) = A *ᵥ x t + (0 : ℕ → Fin n → ℝ) (t + 1) :=
    fun t ↦ by simp [hx t]
  ext ⟨b, i, j⟩
  by_cases hb : b = 0
  · subst hb
    have h0 := augState_step_noisy hP A hτ x 0 hx0 hk i j
    simp only [Pi.zero_apply, Matrix.mulVec_zero, Finset.sum_const_zero, mul_zero, add_zero,
      sub_eq_zero] at h0
    exact h0
  · rw [modifiedAugmentedMatrix_mulVec_of_ne_zero P A τ _ hb]
    have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb)
    have hb_le : b.val ≤ k + 1 := by
      have hlt := Nat.lt_succ_iff.mp b.isLt
      omega
    have hsub_eq : k + 1 - b.val = k - (b.val - 1) := by omega
    simp [hsub_eq]

/-- **Noiseless augmented error dynamics (`\eqref{eq_err1}`)**: under noiseless state and
measurement evolution and the local sensor updates `localAprioriUpdate` and `localPosteriorUpdate`,
the augmented error stack `e t = stackWindow τBar (fun s p ↦ x s p.2) t -
stackWindow τBar (fun s p ↦ xHat s p.1 p.2) t` satisfies
`e (k + 1) = closedLoopDelayMatrix P A C (gainDiagMatrix K) τ τBar *ᵥ e k`. -/
theorem augError_step_noiseless {N n : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin N))
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ)
    (K : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : BoundedDelay τ τBar)
    (x : ℕ → Fin n → ℝ) (hx : ∀ t : ℕ, x (t + 1) = A *ᵥ x t)
    (xHat : ℕ → Fin N → Fin n → ℝ) {k : ℕ} (hk : τBar ≤ k)
    (hpost : ∀ i : Fin N, xHat (k + 1) i =
      localPosteriorUpdate C (K i) i (localAprioriUpdate P A τ τBar xHat (k + 1) i)
        (fun r ↦ (obsDiagMatrix C *ᵥ (fun p : Fin N × Fin n ↦ x (k + 1) p.2)) (i, r))) :
    let e : ℕ → Fin (τBar + 1) × (Fin N × Fin n) → ℝ := fun t ↦
      stackWindow τBar (fun s p ↦ x s p.2) t -
        stackWindow τBar (fun s p ↦ xHat s p.1 p.2) t
    e (k + 1) = closedLoopDelayMatrix P A C (gainDiagMatrix K) τ τBar *ᵥ e k := by
  intro e
  let xAug : ℕ → Fin (τBar + 1) × (Fin N × Fin n) → ℝ :=
    stackWindow τBar (fun s p ↦ x s p.2)
  let xHatAug : ℕ → Fin (τBar + 1) × (Fin N × Fin n) → ℝ :=
    stackWindow τBar (fun s p ↦ xHat s p.1 p.2)
  let y : Fin N × Fin 1 → ℝ :=
    obsDiagMatrix C *ᵥ (fun p : Fin N × Fin n ↦ x (k + 1) p.2)
  let xPriorAug : Fin (τBar + 1) × (Fin N × Fin n) → ℝ :=
    modifiedAugmentedMatrix P A τ τBar *ᵥ xHatAug k
  have hx_step : xAug (k + 1) = modifiedAugmentedMatrix P A τ τBar *ᵥ xAug k :=
    augState_step_noiseless hP A hτ.1 x hx hk
  have hxHat_step : xHatAug (k + 1) =
      xPriorAug +
        (coordUnitVec τBar 0 ⊗ₖ (gainDiagMatrix K * (obsDiagMatrix C)ᵀ)).submatrix
          id (fun q ↦ (0, q)) *ᵥ
          (y - obsDiagMatrix C *ᵥ (extractBlockMat τBar 0 (Fin N × Fin n) *ᵥ xPriorAug)) :=
    stackWindow_estimator_step P A C K hτ xHat y hk hpost
  have hy_eq : y = obsDiagMatrix C *ᵥ
      (extractBlockMat τBar 0 (Fin N × Fin n) *ᵥ
        (modifiedAugmentedMatrix P A τ τBar *ᵥ xAug k)) := by
    rw [← hx_step, extractBlockMat_mulVec]
    rfl
  have hgram_mul :
      (coordUnitVec τBar 0 ⊗ₖ (gainDiagMatrix K * (obsDiagMatrix C)ᵀ)).submatrix
          id (fun q ↦ (0, q)) *ᵥ
          (obsDiagMatrix C *ᵥ
            (extractBlockMat τBar 0 (Fin N × Fin n) *ᵥ
              (modifiedAugmentedMatrix P A τ τBar *ᵥ (xAug k - xHatAug k)))) =
        ((coordUnitVec τBar 0 ⊗ₖ (gainDiagMatrix K * obsDiagGram C)).submatrix
            id (fun p ↦ (0, p)) *
          extractBlockMat τBar 0 (Fin N × Fin n) *
          modifiedAugmentedMatrix P A τ τBar) *ᵥ (xAug k - xHatAug k) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, kronCoordVec_mul_matrix,
      Matrix.mul_assoc (gainDiagMatrix K), ← obsDiagGram_def, Matrix.mulVec_mulVec]
  have he_diff :
      extractBlockMat τBar 0 (Fin N × Fin n) *ᵥ
          (modifiedAugmentedMatrix P A τ τBar *ᵥ xAug k) -
        extractBlockMat τBar 0 (Fin N × Fin n) *ᵥ xPriorAug =
      extractBlockMat τBar 0 (Fin N × Fin n) *ᵥ
        (modifiedAugmentedMatrix P A τ τBar *ᵥ (xAug k - xHatAug k)) := by
    dsimp only [xPriorAug]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
  change xAug (k + 1) - xHatAug (k + 1) =
    closedLoopDelayMatrix P A C (gainDiagMatrix K) τ τBar *ᵥ (xAug k - xHatAug k)
  rw [hx_step, hxHat_step, hy_eq, ← Matrix.mulVec_sub, he_diff, hgram_mul,
    closedLoopDelayMatrix_def, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]
  abel

/-- **Noiseless delay-free error dynamics (`\eqref{eq_err_nodelay}`)**: when all link delays vanish
(`τ = 0`, `τBar = 0`), the stacked estimation error `e t p = x t p.2 - xHat t p.1 p.2` evolves
according to `e (k + 1) = delayFreeClosedLoopMatrix P A C (gainDiagMatrix K) *ᵥ e k`. -/
theorem delayFreeError_step_noiseless {N n : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin N))
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ)
    (K : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → ℝ) (hx : ∀ t : ℕ, x (t + 1) = A *ᵥ x t)
    (xHat : ℕ → Fin N → Fin n → ℝ) (k : ℕ)
    (hpost : ∀ i : Fin N, xHat (k + 1) i =
      localPosteriorUpdate C (K i) i (localAprioriUpdate P A (fun _ _ ↦ 0) 0 xHat (k + 1) i)
        (fun r ↦ (obsDiagMatrix C *ᵥ (fun p : Fin N × Fin n ↦ x (k + 1) p.2)) (i, r))) :
    let e : ℕ → Fin N × Fin n → ℝ := fun t p ↦ x t p.2 - xHat t p.1 p.2
    e (k + 1) = delayFreeClosedLoopMatrix P A C (gainDiagMatrix K) *ᵥ e k := by
  intro e
  have hτ0 : BoundedDelay (fun _ _ : Fin N ↦ 0) 0 := ⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩
  have haug :
      stackWindow 0 (fun s (q : Fin N × Fin n) ↦ x s q.2) (k + 1) -
        stackWindow 0 (fun s (q : Fin N × Fin n) ↦ xHat s q.1 q.2) (k + 1) =
      closedLoopDelayMatrix P A C (gainDiagMatrix K) (fun _ _ ↦ 0) 0 *ᵥ
        (stackWindow 0 (fun s (q : Fin N × Fin n) ↦ x s q.2) k -
          stackWindow 0 (fun s (q : Fin N × Fin n) ↦ xHat s q.1 q.2) k) :=
    augError_step_noiseless hP A C K hτ0 x hx xHat (Nat.zero_le k) hpost
  ext p
  have hp : e (k + 1) p =
      (closedLoopDelayMatrix P A C (gainDiagMatrix K) (fun _ _ ↦ 0) 0 *ᵥ
        (stackWindow 0 (fun s (q : Fin N × Fin n) ↦ x s q.2) k -
          stackWindow 0 (fun s (q : Fin N × Fin n) ↦ xHat s q.1 q.2) k)) ((0 : Fin 1), p) :=
    congrFun haug ((0 : Fin 1), p)
  rw [hp, closedLoopDelayMatrix_eq_blockCompanion]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [blockCompanion_apply_zero]
  dsimp only [Fin.val_zero, Nat.zero_add]
  rw [pow_one]
  have hsplit0 : delaySplitMatrix P (fun _ _ ↦ 0) 0 = P := by
    ext i j
    simp [delaySplitMatrix_apply]
  have hentry :
      ((1 - gainDiagMatrix K * obsDiagGram C) *
          (delaySplitMatrix P (fun _ _ ↦ 0) 0 ⊗ₖ A)) p q =
        delayFreeClosedLoopMatrix P A C (gainDiagMatrix K) p q := by
    rw [hsplit0, Matrix.sub_mul, Matrix.one_mul, ← delayFreeClosedLoopMatrix_def]
  rw [hentry]
  rfl

end EstimatorEquivalence

/-! ### 3. Observation Gramian Equivalence and Delay-Free Closed-Loop Stabilization -/

section ObservabilityGramEquivAndStabilization

/-- Observability with respect to the block-diagonal observation Gramian `obsDiagGram C`
is equivalent to observability with respect to `obsDiagMatrix C`. -/
theorem isObservable_obsDiagGram_iff {N n : ℕ}
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ) :
    Matrix.IsObservable M (obsDiagGram C) ↔ Matrix.IsObservable M (obsDiagMatrix C) := by
  simp only [Matrix.isObservable_iff_forall_eq_zero, obsDiagGram_def]
  refine ⟨fun h x hx ↦ h x fun k ↦ ?_, fun h x hx ↦ h x fun k ↦ ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hx k, Matrix.mulVec_zero]
  · have h0 := hx k
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h0
    have hdot :
        ((obsDiagMatrix C * M ^ k) *ᵥ x) ⬝ᵥ ((obsDiagMatrix C * M ^ k) *ᵥ x) = 0 := by
      calc ((obsDiagMatrix C * M ^ k) *ᵥ x) ⬝ᵥ ((obsDiagMatrix C * M ^ k) *ᵥ x)
          = (((M ^ k) *ᵥ x) ᵥ* (obsDiagMatrix C)ᵀ) ⬝ᵥ (obsDiagMatrix C *ᵥ ((M ^ k) *ᵥ x)) := by
              rw [← Matrix.mulVec_mulVec, Matrix.vecMul_transpose]
        _ = ((M ^ k) *ᵥ x) ⬝ᵥ ((obsDiagMatrix C)ᵀ *ᵥ (obsDiagMatrix C *ᵥ ((M ^ k) *ᵥ x))) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
        _ = 0 := by rw [h0, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot

/-- **Stabilizing output-injection gain existence**: if
`(P ⊗ₖ A, obsDiagGram C)` is observable, there exists `L : Matrix (Fin N × Fin n) (Fin N × Fin 1) ℝ`
such that `(P ⊗ₖ A - L * obsDiagMatrix C * (P ⊗ₖ A)).IsSchurStable`. -/
theorem exists_outputGain_isSchurStable_of_isObservable {N n : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin N) (Fin n) ℝ}
    (hobs : Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C)) :
    ∃ L : Matrix (Fin N × Fin n) (Fin N × Fin 1) ℝ,
      (P ⊗ₖ A - L * obsDiagMatrix C * (P ⊗ₖ A)).IsSchurStable :=
  exists_gain_mul_isSchurStable_of_isObservable
    ((isObservable_obsDiagGram_iff (P ⊗ₖ A) C).mp hobs)

/-- **Stabilizing Gramian-premultiplied gain existence**: if
`(P ⊗ₖ A, obsDiagGram C)` is observable, there exists
`L_gram : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ` such that
`(P ⊗ₖ A - L_gram * obsDiagGram C * (P ⊗ₖ A)).IsSchurStable`. -/
theorem exists_gramGain_isSchurStable_of_isObservable {N n : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin N) (Fin n) ℝ}
    (hobs : Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C)) :
    ∃ L_gram : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ,
      (P ⊗ₖ A - L_gram * obsDiagGram C * (P ⊗ₖ A)).IsSchurStable :=
  exists_gain_mul_isSchurStable_of_isObservable hobs

/-- **Stein LMI characterization for block-diagonal estimator gains (`\eqref{eq_succ}`)**: for a
block-diagonal gain `K = gainDiagMatrix K_blocks`, `delayFreeClosedLoopMatrix P A C K` is Schur
stable if and only if there exists `X.PosDef` with
`(Matrix.steinLinearMap (delayFreeClosedLoopMatrix P A C K) X).PosDef`. -/
theorem isSchurStable_delayFreeClosedLoopMatrix_iff_stein {N n : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ) (K_blocks : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    (delayFreeClosedLoopMatrix P A C (gainDiagMatrix K_blocks)).IsSchurStable ↔
      ∃ X : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ, X.PosDef ∧
        (Matrix.steinLinearMap
          (delayFreeClosedLoopMatrix P A C (gainDiagMatrix K_blocks)) X).PosDef := by
  rw [Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
  exact ⟨fun ⟨X, Q, hX, hQ, hstein⟩ ↦ ⟨X, hX, hstein ▸ hQ⟩,
    fun ⟨X, hX, hQ⟩ ↦ ⟨X, _, hX, hQ, rfl⟩⟩

end ObservabilityGramEquivAndStabilization

end Papers.arxiv_2104_00394
