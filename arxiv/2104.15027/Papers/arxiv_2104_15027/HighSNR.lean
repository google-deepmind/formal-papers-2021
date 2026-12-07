module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Emil Björnson, David
   Gesbert, "Team MMSE Precoding with Applications to Cell-free Massive MIMO", arXiv:2104.15027
   (v2), https://arxiv.org/abs/2104.15027. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2104_15027.CellFreeMIMO
public import Papers.arxiv_2104_15027.Defs
public import Papers.arxiv_2104_15027.DualityBoundary
public import Papers.arxiv_2104_15027.GaussianMoments
public import Papers.arxiv_2104_15027.LinearAlgebra
public import Papers.arxiv_2104_15027.QuadraticTeamsBounds
public import Papers.arxiv_2104_15027.QuadraticTeamsOpt
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# High-SNR Sequential Zero-Forcing, SGD Precoding, and Asymptotic Optimality

Formalizes Section IV-C and Appendix A-F of `arXiv:2104.15027v2` under standard Lean axioms:
the sequential zero-forcing (ZF) precoder (`eq:sequentialZF`), the single-antenna SGD precoder
(`eq:SGD`) and its specialization `sgdPrecoder_eq_sequentialZFPrecoder`, exact second moments and
stationarity residual under i.i.d. `CN(0, 1)` Rayleigh fading, Lemma 3 (`lem:bound_high_SNR`,
`eq:bound_high_SNR`), and a genuine complex Gaussian joint non-vacuity witness.

## Main declarations

* `sequentialZFStage`, `sequentialZFPrecoder`, `sequentialZF_residual_eq_prefixLeftProd`,
  `sequentialZF_channelAction_residual`, `sequentialZFPrecoder_eq`
* `sgdResidual`, `sgdPrecoder`, `sgdPrecoder_eq`, `sgdPrecoder_eq_sequentialZFPrecoder`
* `integral_sq_norm_prefixLeftProd_projOrtho`, `integral_sq_norm_sequentialZF_residual`,
  `integral_sq_norm_sequentialZFPrecoder`, `isTeamPrecoder_sequentialZFPrecoder`,
  `hasBlockGramL2_sequentialZFPrecoder`, `mseObjective_sequentialZFPrecoder`,
  `stationarityResidual_sequentialZFPrecoder_ae`
* `bound_high_SNR`, `bound_high_SNR_teamOptMSE`, `bound_high_SNR_nonvacuous`
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder

namespace Papers.arxiv_2104_15027

/-! ### 1. Projection Contraction and Norm Identities -/

section ProjectionContractions

private lemma re_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma posDef_conjTranspose_mul_self_of_det_ne_zero {K N : ℕ}
    {A : Matrix (Fin K) (Fin N) ℂ} (hdet : (Aᴴ * A).det ≠ 0) : (Aᴴ * A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_conjTranspose_mul_self A, fun x hx ↦ ?_⟩
  have hker : A *ᵥ x ≠ 0 := fun h0 ↦ hx (by
    have h1 : (Aᴴ * A) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have h2 := congrArg ((Aᴴ * A)⁻¹ *ᵥ ·) h1
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h2)
  have hdot : star x ⬝ᵥ (Aᴴ * A) *ᵥ x = ((∑ k : Fin K, ‖(A *ᵥ x) k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ ↦ star_mul_self_eq_norm_sq _
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hker
  rw [hdot, Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨k, Finset.mem_univ k, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩, rfl⟩

private lemma rayleighProjMat_of_det_eq_zero {K N : ℕ}
    {A : Matrix (Fin K) (Fin N) ℂ} (hdet : (Aᴴ * A).det = 0) : rayleighProjMat A = 0 := by
  rw [rayleighProjMat_def, show (Aᴴ * A)⁻¹ = 0 from by
    rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul], Matrix.mul_zero, Matrix.zero_mul]

private lemma rayleighProjOrthoMat_of_det_eq_zero {K N : ℕ}
    {A : Matrix (Fin K) (Fin N) ℂ} (hdet : (Aᴴ * A).det = 0) : rayleighProjOrthoMat A = 1 := by
  rw [rayleighProjOrthoMat_def, rayleighProjMat_of_det_eq_zero hdet, sub_zero]

/-- Pythagorean decomposition `‖P(A) v‖^2 + ‖P^⊥(A) v‖^2 = ‖v‖^2` for any complex matrix `A`. -/
theorem rayleighProjMat_norm_sq_add_ortho {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin K)) :
    ‖matVec (rayleighProjMat A) v‖ ^ 2 + ‖matVec (rayleighProjOrthoMat A) v‖ ^ 2 = ‖v‖ ^ 2 := by
  by_cases hdet : (Aᴴ * A).det = 0
  · rw [rayleighProjMat_of_det_eq_zero hdet, rayleighProjOrthoMat_of_det_eq_zero hdet,
      matVec_zero_left, norm_zero, zero_pow two_ne_zero, zero_add, matVec_one]
  · have hA := posDef_conjTranspose_mul_self_of_det_ne_zero hdet
    have hsum : matVec (rayleighProjMat A) v + matVec (rayleighProjOrthoMat A) v = v := by
      rw [← matVec_add_left, rayleighProjOrthoMat_def, add_sub_cancel, matVec_one]
    have horth :
        inner ℂ (matVec (rayleighProjMat A) v) (matVec (rayleighProjOrthoMat A) v) = 0 := by
      rw [inner_matVec_left, (rayleighProjMat_isHermitian hA).eq, ← matVec_mul,
        show rayleighProjMat A * rayleighProjOrthoMat A = 0 from by
          rw [rayleighProjOrthoMat_def, Matrix.mul_sub, Matrix.mul_one,
            rayleighProjMat_idempotent hA, sub_self],
        matVec_zero_left, inner_zero_right]
    have horth' :
        inner ℂ (matVec (rayleighProjOrthoMat A) v) (matVec (rayleighProjMat A) v) = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    nth_rw 3 [← hsum]
    simp only [← re_inner_self, inner_add_left, inner_add_right, horth, horth', add_zero,
      zero_add, Complex.add_re]

/-- Operator-norm contraction `‖P^⊥(A) v‖ ≤ ‖v‖` for the orthogonal complement projection. -/
theorem norm_matVec_rayleighProjOrthoMat_le {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin K)) : ‖matVec (rayleighProjOrthoMat A) v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [rayleighProjMat_norm_sq_add_ortho A v, sq_nonneg ‖matVec (rayleighProjMat A) v‖]

/-- Operator-norm contraction `‖P(A) v‖ ≤ ‖v‖` for the orthogonal column-space projection. -/
theorem norm_matVec_rayleighProjMat_le {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin K)) : ‖matVec (rayleighProjMat A) v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [rayleighProjMat_norm_sq_add_ortho A v, sq_nonneg ‖matVec (rayleighProjOrthoMat A) v‖]

/-- Squared norm identity `‖P^⊥(A) v‖^2 = Re ⟪v, P^⊥(A) v⟫` for any complex matrix `A`. -/
theorem norm_sq_matVec_rayleighProjOrthoMat {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin K)) :
    ‖matVec (rayleighProjOrthoMat A) v‖ ^ 2 =
      (inner ℂ v (matVec (rayleighProjOrthoMat A) v)).re := by
  by_cases hdet : (Aᴴ * A).det = 0
  · rw [rayleighProjOrthoMat_of_det_eq_zero hdet, matVec_one, re_inner_self]
  · have hA := posDef_conjTranspose_mul_self_of_det_ne_zero hdet
    rw [← re_inner_self (matVec (rayleighProjOrthoMat A) v), inner_matVec_left,
      ← matVec_mul, (rayleighProjOrthoMat_isHermitian hA).eq, rayleighProjOrthoMat_idempotent hA]

/-- Squared norm identity `‖((Aᴴ A)⁻¹ Aᴴ) v‖^2 = Re ⟪v, (A (Aᴴ A)⁻² Aᴴ) v⟫`. -/
theorem norm_sq_matVec_sequentialZFStage {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin K)) :
    ‖matVec ((Aᴴ * A)⁻¹ * Aᴴ) v‖ ^ 2 = (inner ℂ v (matVec (rayleighGramInvSqProj A) v)).re := by
  have hherm : ((Aᴴ * A)⁻¹).IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self A).inv
  have hprod : ((Aᴴ * A)⁻¹ * Aᴴ)ᴴ * ((Aᴴ * A)⁻¹ * Aᴴ) = rayleighGramInvSqProj A := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hherm.eq,
      rayleighGramInvSqProj_def, sq, Matrix.mul_assoc]
  rw [← re_inner_self (matVec ((Aᴴ * A)⁻¹ * Aᴴ) v), inner_matVec_left, ← matVec_mul, hprod]

/-- Contraction of `intervalLeftProd` of `rayleighProjOrthoMat` matrices. -/
theorem norm_matVec_intervalLeftProd_projOrtho_le {Ω : Type*} {L K N : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (ω : Ω) (a b : ℕ)
    (v : EuclideanSpace ℂ (Fin K)) :
    ‖matVec (intervalLeftProd
      (fun i ↦ if hi : i < L then rayleighProjOrthoMat (H ⟨i, hi⟩ ω) else 1) a b) v‖ ≤ ‖v‖ := by
  induction b with
  | zero => rw [intervalLeftProd_zero, matVec_one]
  | succ b ih =>
      by_cases hba : b < a
      · rw [intervalLeftProd_of_le _ (Nat.succ_le_of_lt hba), matVec_one]
      · rw [intervalLeftProd_succ_of_le _ (Nat.not_lt.mp hba)]
        split_ifs
        · rw [matVec_mul]; exact (norm_matVec_rayleighProjOrthoMat_le _ _).trans ih
        · rw [Matrix.one_mul]; exact ih

/-- Contraction of `prefixLeftProd` of `rayleighProjOrthoMat` matrices. -/
theorem norm_matVec_prefixLeftProd_projOrtho_le {Ω : Type*} {L K N : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (ω : Ω) (m : ℕ)
    (v : EuclideanSpace ℂ (Fin K)) :
    ‖matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m) v‖ ≤ ‖v‖ := by
  rw [prefixLeftProd_def]; exact norm_matVec_intervalLeftProd_projOrtho_le H ω 0 m v

/-- Contraction of `leftMatrixProd` of `rayleighProjOrthoMat` matrices. -/
theorem norm_matVec_leftMatrixProd_projOrtho_le {Ω : Type*} {L K N : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (ω : Ω) (a b : ℕ)
    (v : EuclideanSpace ℂ (Fin K)) :
    ‖matVec (leftMatrixProd (fun i ↦ rayleighProjOrthoMat (H i ω)) a b) v‖ ≤ ‖v‖ := by
  rw [leftMatrixProd_def]; split_ifs
  · rw [matVec_one]
  · exact norm_matVec_intervalLeftProd_projOrtho_le H ω a (b + 1) v

/-- Entrywise bound `‖M i j‖ ≤ 1` for any Euclidean contraction matrix `M`. -/
theorem norm_apply_le_one_of_norm_matVec_le {K : ℕ} {M : Matrix (Fin K) (Fin K) ℂ}
    (hM : ∀ v : EuclideanSpace ℂ (Fin K), ‖matVec M v‖ ≤ ‖v‖) (i j : Fin K) : ‖M i j‖ ≤ 1 := by
  have hcol : matVec M (stdBasisVec K j) i = M i j := by simp [matVec_apply, stdBasisVec_apply]
  rw [← hcol]
  exact (PiLp.norm_apply_le (matVec M (stdBasisVec K j)) i).trans
    ((hM (stdBasisVec K j)).trans_eq (norm_stdBasisVec K j))

end ProjectionContractions

/-! ### 2. Sequential Zero-Forcing (`eq:sequentialZF`) and SGD (`eq:SGD`) Precoders -/

section SequentialZFAndSGD

variable {Ω : Type*} {L N K : ℕ}

private lemma filter_lt_succ {L m : ℕ} (hm : m < L) :
    Finset.univ.filter (fun j : Fin L ↦ j.1 < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin L ↦ j.1 < m)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]; omega

/-- Local zero-forcing stage `((Aᴴ A)⁻¹ Aᴴ)` (`eq:sequentialZF`). -/
noncomputable def sequentialZFStage (A : Matrix (Fin K) (Fin N) ℂ) : Matrix (Fin N) (Fin K) ℂ :=
  (Aᴴ * A)⁻¹ * Aᴴ

/-- Definitional expansion of `sequentialZFStage`. -/
theorem sequentialZFStage_def (A : Matrix (Fin K) (Fin N) ℂ) :
    sequentialZFStage A = (Aᴴ * A)⁻¹ * Aᴴ := by unfold sequentialZFStage; rfl

/-- Sequential zero-forcing precoder `t_{l, k}(S_l)` (`eq:sequentialZF`). -/
noncomputable def sequentialZFPrecoder (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (k : Fin K) (l : Fin L) (ω : Ω) : EuclideanSpace ℂ (Fin N) :=
  matVec (sequentialZFStage (H l ω) *
    prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) l.1) (stdBasisVec K k)

/-- Definitional expansion of `sequentialZFPrecoder`. -/
theorem sequentialZFPrecoder_def (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (k : Fin K) (l : Fin L) (ω : Ω) :
    sequentialZFPrecoder H k l ω =
      matVec (sequentialZFStage (H l ω) *
        prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) l.1) (stdBasisVec K k) := by
  unfold sequentialZFPrecoder; rfl

/-- Recursive residual identity for sequential zero-forcing: for every `m ≤ L`,
`e_k - ∑_{j < m} H_j t_j = (∏_{i < m} P_i^⊥) e_k`. -/
theorem sequentialZF_residual_eq_prefixLeftProd (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (k : Fin K) (ω : Ω) {m : ℕ} (hm : m ≤ L) :
    stdBasisVec K k -
        ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < m),
          matVec (H j ω) (sequentialZFPrecoder H k j ω) =
      matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m) (stdBasisVec K k) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hnot : (⟨m, hm⟩ : Fin L) ∉ Finset.univ.filter (fun j : Fin L ↦ j.1 < m) := by simp
      have hstep : matVec (H ⟨m, hm⟩ ω) (sequentialZFPrecoder H k ⟨m, hm⟩ ω) =
          matVec (rayleighProjMat (H ⟨m, hm⟩ ω) *
            prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m) (stdBasisVec K k) := by
        rw [sequentialZFPrecoder_def, ← matVec_mul, ← Matrix.mul_assoc, sequentialZFStage_def,
          ← Matrix.mul_assoc, rayleighProjMat_def]
      rw [filter_lt_succ hm, Finset.sum_insert hnot, sub_add_eq_sub_sub_swap,
        ih (Nat.le_of_succ_le hm), hstep, ← matVec_sub_left,
        show prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m -
          rayleighProjMat (H ⟨m, hm⟩ ω) *
            prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m =
          (1 - rayleighProjMat (H ⟨m, hm⟩ ω)) *
            prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m from by
          rw [Matrix.sub_mul, Matrix.one_mul],
        ← rayleighProjOrthoMat_def, prefixLeftProd_succ _ hm]

/-- Full-network residual identity `e_k - H t_k = (∏_{i=0}^{L-1} P_i^⊥) e_k`. -/
theorem sequentialZF_channelAction_residual (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (k : Fin K) (ω : Ω) :
    stdBasisVec K k - channelAction H (sequentialZFPrecoder H k) ω =
      matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) L) (stdBasisVec K k) := by
  have h := sequentialZF_residual_eq_prefixLeftProd H k ω (m := L) le_rfl
  rwa [show Finset.univ.filter (fun j : Fin L ↦ j.1 < L) = Finset.univ from by ext j; simp,
    ← channelAction_def] at h

/-- Fixed-point characterization `eq:sequentialZF`:
`t_{l, k} = (H_lᴴ H_l)⁻¹ H_lᴴ (e_k - ∑_{j < l} H_j t_{j, k})`. -/
theorem sequentialZFPrecoder_eq (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (k : Fin K) (l : Fin L) (ω : Ω) :
    sequentialZFPrecoder H k l ω =
      matVec (((H l ω)ᴴ * H l ω)⁻¹ * (H l ω)ᴴ)
        (stdBasisVec K k -
          ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < l.1),
            matVec (H j ω) (sequentialZFPrecoder H k j ω)) := by
  rw [sequentialZF_residual_eq_prefixLeftProd H k ω l.isLt.le, ← matVec_mul,
    ← sequentialZFStage_def, sequentialZFPrecoder_def]

/-- Recursive residual vector `e_k - ∑_{j < m} h_j T_{j, k}` for the single-antenna SGD scheme. -/
noncomputable def sgdResidual
    (H : Fin L → Ω → Matrix (Fin K) (Fin 1) ℂ) (step : Fin L → Ω → ℝ)
    (k : Fin K) (ω : Ω) : ℕ → EuclideanSpace ℂ (Fin K)
  | 0 => stdBasisVec K k
  | m + 1 =>
      if hm : m < L then
        let t_m := ((step ⟨m, hm⟩ ω : ℝ) : ℂ) •
          matVec (H ⟨m, hm⟩ ω)ᴴ (sgdResidual H step k ω m)
        sgdResidual H step k ω m - matVec (H ⟨m, hm⟩ ω) t_m
      else sgdResidual H step k ω m

/-- Base case `sgdResidual H step k ω 0 = stdBasisVec K k`. -/
@[simp]
theorem sgdResidual_zero (H : Fin L → Ω → Matrix (Fin K) (Fin 1) ℂ) (step : Fin L → Ω → ℝ)
    (k : Fin K) (ω : Ω) : sgdResidual H step k ω 0 = stdBasisVec K k := by
  unfold sgdResidual; rfl

/-- Step recurrence for `sgdResidual` at `m < L`. -/
theorem sgdResidual_succ (H : Fin L → Ω → Matrix (Fin K) (Fin 1) ℂ) (step : Fin L → Ω → ℝ)
    (k : Fin K) (ω : Ω) {m : ℕ} (hm : m < L) :
    sgdResidual H step k ω (m + 1) = sgdResidual H step k ω m - matVec (H ⟨m, hm⟩ ω)
      (((step ⟨m, hm⟩ ω : ℝ) : ℂ) • matVec (H ⟨m, hm⟩ ω)ᴴ (sgdResidual H step k ω m)) := by
  simp [sgdResidual, hm]

/-- Sequential SGD precoding scheme for `N = 1` with scalar step sizes `step l ω` (`eq:SGD`). -/
noncomputable def sgdPrecoder (H : Fin L → Ω → Matrix (Fin K) (Fin 1) ℂ)
    (step : Fin L → Ω → ℝ) (k : Fin K) (l : Fin L) (ω : Ω) : EuclideanSpace ℂ (Fin 1) :=
  ((step l ω : ℝ) : ℂ) • matVec (H l ω)ᴴ (sgdResidual H step k ω l.1)

/-- Definitional expansion of `sgdPrecoder`. -/
theorem sgdPrecoder_def (H : Fin L → Ω → Matrix (Fin K) (Fin 1) ℂ)
    (step : Fin L → Ω → ℝ) (k : Fin K) (l : Fin L) (ω : Ω) :
    sgdPrecoder H step k l ω =
      ((step l ω : ℝ) : ℂ) • matVec (H l ω)ᴴ (sgdResidual H step k ω l.1) := by
  unfold sgdPrecoder; rfl

/-- Residual identity for `sgdPrecoder`: for `m ≤ L`,
`sgdResidual H step k ω m = e_k - ∑_{j < m} H_j t_j`. -/
theorem sgdPrecoder_residual_eq (H : Fin L → Ω → Matrix (Fin K) (Fin 1) ℂ)
    (step : Fin L → Ω → ℝ) (k : Fin K) (ω : Ω) {m : ℕ} (hm : m ≤ L) :
    sgdResidual H step k ω m =
      stdBasisVec K k -
        ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < m),
          matVec (H j ω) (sgdPrecoder H step k j ω) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hnot : (⟨m, hm⟩ : Fin L) ∉ Finset.univ.filter (fun j : Fin L ↦ j.1 < m) := by simp
      rw [sgdResidual_succ _ _ _ _ hm, filter_lt_succ hm, Finset.sum_insert hnot,
        sub_add_eq_sub_sub_swap, sgdPrecoder_def H step k ⟨m, hm⟩ ω, ← ih (Nat.le_of_succ_le hm)]

/-- Exact recursive formula `eq:SGD`:
`T_{l, k} = μ_{l, k} H_lᴴ (e_k - ∑_{j < l} H_j T_{j, k})`. -/
theorem sgdPrecoder_eq (H : Fin L → Ω → Matrix (Fin K) (Fin 1) ℂ)
    (step : Fin L → Ω → ℝ) (k : Fin K) (l : Fin L) (ω : Ω) :
    sgdPrecoder H step k l ω =
      ((step l ω : ℝ) : ℂ) • matVec (H l ω)ᴴ
        (stdBasisVec K k -
          ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < l.1),
            matVec (H j ω) (sgdPrecoder H step k j ω)) := by
  rw [sgdPrecoder_def, sgdPrecoder_residual_eq H step k ω l.isLt.le]

private lemma inv_conjTranspose_mul_self_fin1 {K : ℕ} {A : Matrix (Fin K) (Fin 1) ℂ}
    (hpd : (Aᴴ * A).PosDef) :
    (Aᴴ * A)⁻¹ = Matrix.of (fun (_ _ : Fin 1) ↦ ((∑ r : Fin K, ‖A r 0‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
  have hsum : (∑ r : Fin K, star (A r 0) * A r 0) = ((∑ r : Fin K, ‖A r 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun r _ ↦ star_mul_self_eq_norm_sq _
  have hdiag : ((Aᴴ * A) 0 0) = ((∑ r : Fin K, ‖A r 0‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← hsum]
  have hsum_pos : 0 < ∑ r : Fin K, ‖A r 0‖ ^ 2 := by
    have hp := hpd.diag_pos (i := (0 : Fin 1))
    rw [hdiag, Complex.pos_iff, Complex.ofReal_re] at hp; exact hp.1
  refine Matrix.inv_eq_right_inv ?_
  ext i j; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
  rw [Matrix.mul_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
    Matrix.one_apply_eq, hdiag, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsum_pos.ne')]

private lemma smul_inv_norm_sq_matVec_eq_sequentialZFStage {K : ℕ} {A : Matrix (Fin K) (Fin 1) ℂ}
    (hpd : (Aᴴ * A).PosDef) (v : EuclideanSpace ℂ (Fin K)) :
    (((∑ r : Fin K, ‖A r 0‖ ^ 2)⁻¹ : ℝ) : ℂ) • matVec Aᴴ v = matVec (sequentialZFStage A) v := by
  ext i; obtain rfl := Subsingleton.elim i 0
  rw [sequentialZFStage_def, inv_conjTranspose_mul_self_fin1 hpd]
  simp [matVec_apply, mul_comm]

/-- When `N = 1` and `step l ω = ‖h_l(ω)‖⁻²`, the SGD precoder coincides with
`sequentialZFPrecoder` wherever every `H_lᴴ H_l` is positive definite. -/
theorem sgdPrecoder_eq_sequentialZFPrecoder (H : Fin L → Ω → Matrix (Fin K) (Fin 1) ℂ)
    (step : Fin L → Ω → ℝ) (k : Fin K) (ω : Ω)
    (hstep : ∀ l, step l ω = (∑ r : Fin K, ‖H l ω r 0‖ ^ 2)⁻¹)
    (hpd : ∀ l, ((H l ω)ᴴ * H l ω).PosDef) (l : Fin L) :
    sgdPrecoder H step k l ω = sequentialZFPrecoder H k l ω := by
  have hres : ∀ m ≤ L, sgdResidual H step k ω m =
      matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m) (stdBasisVec K k) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
        rw [sgdResidual_succ _ _ _ _ hm, ih (Nat.le_of_succ_le hm), hstep ⟨m, hm⟩,
          smul_inv_norm_sq_matVec_eq_sequentialZFStage (hpd ⟨m, hm⟩), sequentialZFStage_def,
          ← matVec_mul]
        nth_rw 1 [← matVec_one (matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m)
          (stdBasisVec K k))]
        rw [← matVec_sub_left, ← Matrix.mul_assoc, ← rayleighProjMat_def,
          ← rayleighProjOrthoMat_def, prefixLeftProd_succ _ hm, matVec_mul]
  rw [sgdPrecoder_def, hres l.1 l.isLt.le, hstep l,
    smul_inv_norm_sq_matVec_eq_sequentialZFStage (hpd l), ← matVec_mul, sequentialZFPrecoder_def]

/-- Norm-squared variant of `sgdPrecoder_eq_sequentialZFPrecoder` using the `EuclideanSpace` norm
of the single-antenna channel column `H_l(ω)(·, 0)`. -/
theorem sgdPrecoder_eq_sequentialZFPrecoder_norm (H : Fin L → Ω → Matrix (Fin K) (Fin 1) ℂ)
    (step : Fin L → Ω → ℝ) (k : Fin K) (ω : Ω)
    (hstep : ∀ l, step l ω = (‖WithLp.toLp 2 (fun r : Fin K ↦ H l ω r 0)‖ ^ 2)⁻¹)
    (hpd : ∀ l, ((H l ω)ᴴ * H l ω).PosDef) (l : Fin L) :
    sgdPrecoder H step k l ω = sequentialZFPrecoder H k l ω :=
  sgdPrecoder_eq_sequentialZFPrecoder H step k ω
    (fun j ↦ by simpa [EuclideanSpace.norm_sq_eq] using hstep j) hpd l

end SequentialZFAndSGD

/-! ### 3. Measurability, Independence, and Matrix Expectation Helpers -/

section MeasurabilityAndExpectationHelpers

variable {Ω : Type*} {L N K : ℕ}

private lemma measurable_of_hasStandardRayleighLaw [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasStandardRayleighLaw μ H) (l : Fin L) :
    Measurable (H l) :=
  (hasStandardRayleighLaw_def μ H ▸ hH).1 l

private lemma iIndep_infoSubfield_of_hasStandardRayleighLaw [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasStandardRayleighLaw μ H) :
    iIndep (fun l ↦ infoSubfield (H l)) μ := by
  simp_rw [infoSubfield_def]
  exact (iIndepFun_iff_iIndep _ _ _).mp (iIndepFun_of_hasStandardRayleighLaw hH)

private lemma measurable_const_of {β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace β]
    (c : β) : Measurable[m] (fun _ : Ω ↦ c) := by let _ := m; exact measurable_const

private lemma measurable_matVec_const {m : MeasurableSpace Ω} {a b : ℕ}
    {M : Ω → Matrix (Fin a) (Fin b) ℂ} (hM : Measurable[m] M) (v : EuclideanSpace ℂ (Fin b)) :
    Measurable[m] (fun ω ↦ matVec (M ω) v) := by
  let _ := m; exact (stronglyMeasurable_matVec hM stronglyMeasurable_const).measurable

private lemma measurable_gramInv {K N : ℕ} :
    Measurable (fun A : Matrix (Fin K) (Fin N) ℂ ↦ (Aᴴ * A)⁻¹) :=
  measurable_matrix_inv.comp
    (measurable_matrix_mul (measurable_matrix_conjTranspose measurable_id) measurable_id)

private lemma measurable_rayleighProjOrthoMat {K N : ℕ} :
    Measurable (rayleighProjOrthoMat (K := K) (N := N)) := by
  have hm : Measurable (rayleighProjMat (K := K) (N := N)) := by
    rw [show (rayleighProjMat (K := K) (N := N)) = fun A ↦ A * (Aᴴ * A)⁻¹ * Aᴴ from
      funext rayleighProjMat_def]
    exact measurable_matrix_mul (measurable_matrix_mul measurable_id measurable_gramInv)
      (measurable_matrix_conjTranspose measurable_id)
  rw [show (rayleighProjOrthoMat (K := K) (N := N)) = fun A ↦ 1 - rayleighProjMat A from
    funext rayleighProjOrthoMat_def]
  exact measurable_matrix_sub measurable_const hm

private lemma measurable_rayleighGramInvSqProj {K N : ℕ} :
    Measurable (rayleighGramInvSqProj (K := K) (N := N)) := by
  rw [show (rayleighGramInvSqProj (K := K) (N := N)) = fun A ↦ A * ((Aᴴ * A)⁻¹) ^ 2 * Aᴴ from
    funext rayleighGramInvSqProj_def]
  exact measurable_matrix_mul (measurable_matrix_mul measurable_id
    (by simpa [sq] using measurable_matrix_mul measurable_gramInv measurable_gramInv))
    (measurable_matrix_conjTranspose measurable_id)

private lemma measurable_sequentialZFStage {K N : ℕ} :
    Measurable (sequentialZFStage (K := K) (N := N)) :=
  measurable_matrix_mul measurable_gramInv (measurable_matrix_conjTranspose measurable_id)

private lemma measurable_intervalLeftProd_projOrtho_iSup
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (a b : ℕ) :
    Measurable[⨆ j ∈ {j : Fin L | a ≤ j.1 ∧ j.1 < b}, infoSubfield (H j)]
      (fun ω ↦ intervalLeftProd
        (fun i ↦ if hi : i < L then rayleighProjOrthoMat (H ⟨i, hi⟩ ω) else 1) a b) := by
  induction b with
  | zero => simp_rw [intervalLeftProd_zero]; exact measurable_const_of _ _
  | succ b ih =>
      have ih' := ih.mono (iSup₂_le fun j hj ↦
        le_iSup₂_of_le (f := fun j (_ : j ∈ {j : Fin L | a ≤ j.1 ∧ j.1 < b + 1}) ↦
          infoSubfield (H j)) j ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩ le_rfl) le_rfl
      by_cases hba : b < a
      · simp_rw [intervalLeftProd_of_le _ (Nat.succ_le_of_lt hba)]; exact measurable_const_of _ _
      · simp_rw [intervalLeftProd_succ_of_le _ (Nat.not_lt.mp hba)]
        by_cases hbL : b < L
        · have hb_meas : Measurable[⨆ j ∈ {j : Fin L | a ≤ j.1 ∧ j.1 < b + 1}, infoSubfield (H j)]
              (fun ω ↦ if hi : b < L then rayleighProjOrthoMat (H ⟨b, hi⟩ ω) else 1) := by
            rw [show (fun ω ↦ if hi : b < L then rayleighProjOrthoMat (H ⟨b, hi⟩ ω) else 1) =
                fun ω ↦ rayleighProjOrthoMat (H ⟨b, hbL⟩ ω) from
              funext fun ω ↦ by split_ifs; rfl]
            exact measurable_rayleighProjOrthoMat.comp ((measurable_of_infoSubfield _).mono
              (le_iSup₂_of_le ⟨b, hbL⟩ ⟨Nat.not_lt.mp hba, Nat.lt_succ_self b⟩ le_rfl) le_rfl)
          exact measurable_matrix_mul hb_meas ih'
        · simpa [show ∀ ω, (if hi : b < L then rayleighProjOrthoMat (H ⟨b, hi⟩ ω) else 1) = 1 from
            fun ω ↦ by split_ifs; rfl] using ih'

private lemma measurable_prefixLeftProd_projOrtho_iSup
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (m : ℕ) :
    Measurable[⨆ j ∈ {j : Fin L | j.1 < m}, infoSubfield (H j)]
      (fun ω ↦ prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m) := by
  rw [show {j : Fin L | j.1 < m} = {j : Fin L | (0 : ℕ) ≤ j.1 ∧ j.1 < m} from by ext; simp,
    show (fun ω ↦ prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m) = fun ω ↦
      intervalLeftProd (fun i ↦ if hi : i < L then rayleighProjOrthoMat (H ⟨i, hi⟩ ω) else 1)
        0 m from funext fun ω ↦ prefixLeftProd_def _ m]
  exact measurable_intervalLeftProd_projOrtho_iSup 0 m

private lemma measurable_leftMatrixProd_projOrtho_iSup
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (a b : ℕ) :
    Measurable[⨆ j ∈ {j : Fin L | a ≤ j.1 ∧ j.1 ≤ b}, infoSubfield (H j)]
      (fun ω ↦ leftMatrixProd (fun i ↦ rayleighProjOrthoMat (H i ω)) a b) := by
  by_cases hba : b < a
  · simp_rw [leftMatrixProd_of_lt _ hba]; exact measurable_const_of _ _
  · rw [show {j : Fin L | a ≤ j.1 ∧ j.1 ≤ b} = {j : Fin L | a ≤ j.1 ∧ j.1 < b + 1} from by
        ext; simp,
      show (fun ω ↦ leftMatrixProd (fun i ↦ rayleighProjOrthoMat (H i ω)) a b) = fun ω ↦
        intervalLeftProd (fun i ↦ if hi : i < L then rayleighProjOrthoMat (H ⟨i, hi⟩ ω) else 1)
          a (b + 1) from by ext ω i j; rw [leftMatrixProd_def]; split_ifs; rfl]
    exact measurable_intervalLeftProd_projOrtho_iSup a (b + 1)

private lemma infoSubfield_unidirectionalCSIT_le_iSup
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (l : Fin L) :
    infoSubfield (unidirectionalCSIT H l) ≤ ⨆ j ∈ {j : Fin L | j.1 ≤ l.1}, infoSubfield (H j) := by
  rw [infoSubfield_def]
  refine (@Measurable.of_eval _ _ _ (⨆ j ∈ {j : Fin L | j.1 ≤ l.1}, infoSubfield (H j)) _ _
    fun i ↦ ?_).comap_le
  let j : Fin L := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt l.2)⟩
  rw [show (fun ω ↦ unidirectionalCSIT H l ω i) = H j from
    funext fun ω ↦ unidirectionalCSIT_apply H l ω i]
  exact (measurable_of_infoSubfield (H j)).mono
    (le_iSup₂_of_le j (Nat.lt_succ_iff.mp i.2) le_rfl) le_rfl

private lemma measurable_prefixLeftProd_projOrtho_unidirectional
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {m : ℕ} {l : Fin L} (hm : m ≤ l.1 + 1) :
    Measurable[infoSubfield (unidirectionalCSIT H l)]
      (fun ω ↦ prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m) :=
  (measurable_prefixLeftProd_projOrtho_iSup m).mono
    (iSup₂_le fun _ hj ↦ infoSubfield_le_unidirectionalCSIT H
      (Nat.le_of_lt_succ (lt_of_lt_of_le hj hm))) le_rfl

private lemma indepFun_of_indep_measurable {m₁ m₂ : MeasurableSpace Ω} [MeasurableSpace Ω]
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} (hind : Indep m₁ m₂ μ)
    {f : Ω → β} {g : Ω → γ} (hf : Measurable[m₁] f) (hg : Measurable[m₂] g) :
    IndepFun f g μ :=
  indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦
    (Indep_iff m₁ m₂ μ).mp hind (f ⁻¹' s) (g ⁻¹' t) (hf hs) (hg ht)

private lemma indep_singleton_iSup_of_not_mem {ι : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {m : ι → MeasurableSpace Ω} (hm : ∀ i, m i ≤ mΩ)
    (hind : iIndep m μ) {x : ι} {S : Set ι} (hx : x ∉ S) :
    Indep (m x) (⨆ j ∈ S, m j) μ :=
  indep_of_indep_of_le_left (indep_iSup_of_disjoint hm hind (Set.disjoint_singleton_left.mpr hx))
    (le_iSup₂_of_le x rfl le_rfl)

private lemma integrable_rayleighProjOrthoMat [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasStandardRayleighLaw μ H)
    (l : Fin L) (i j : Fin K) :
    Integrable (fun ω ↦ rayleighProjOrthoMat (H l ω) i j) μ := by
  have _ := isProbabilityMeasure_of_hasStandardRayleighLaw hH
  exact Integrable.of_bound
    (measurable_matrix_entry
      (measurable_rayleighProjOrthoMat.comp (measurable_of_hasStandardRayleighLaw hH l)) i j
      ).aestronglyMeasurable
    1 (Eventually.of_forall fun ω ↦ norm_apply_le_one_of_norm_matVec_le
      (norm_matVec_rayleighProjOrthoMat_le (H l ω)) i j)

private lemma integrable_rayleighGramInvSqProj [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasStandardRayleighLaw μ H)
    (hN : 0 < N) (hNK : N < K) (l : Fin L) (i j : Fin K) :
    Integrable (fun ω ↦ rayleighGramInvSqProj (H l ω) i j) μ := by
  have hdiag : ∀ r : Fin K, Integrable (fun ω ↦ rayleighGramInvSqProj (H l ω) r r) μ := fun r ↦ by
    have hval := congrFun (congrFun (matrixExpectation_gramInvSqProj_eq hH hN hNK l) r) r
    simp only [matrixExpectation_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hval
    have hne : ((N : ℂ) / ((K : ℂ) * ((K - N : ℕ) : ℂ))) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)))
    by_contra hnot; exact hne (hval.symm.trans (integral_undef hnot))
  have hmeas : AEStronglyMeasurable (fun ω ↦ rayleighGramInvSqProj (H l ω) i j) μ :=
    (measurable_matrix_entry
      (measurable_rayleighGramInvSqProj.comp (measurable_of_hasStandardRayleighLaw hH l)) i j
      ).aestronglyMeasurable
  refine ((hdiag i).norm.add (hdiag j).norm).mono' hmeas ?_
  filter_upwards [ae_posDef_conjTranspose_mul_self_of_lt hH hNK l] with ω hpd
  let A := H l ω
  let B : Matrix (Fin K) (Fin N) ℂ := A * (Aᴴ * A)⁻¹
  have hpsd : (rayleighGramInvSqProj A).PosSemidef := by
    have hAi : ((Aᴴ * A)⁻¹)ᴴ = (Aᴴ * A)⁻¹ := hpd.inv.isHermitian.eq
    rw [show rayleighGramInvSqProj A = B * Bᴴ from by
      simp only [B, rayleighGramInvSqProj_def, sq, Matrix.conjTranspose_mul, hAi,
        Matrix.mul_assoc]]
    simpa only [Matrix.mul_one] using Matrix.PosDef.one.posSemidef.mul_mul_conjTranspose_same B
  have hns : ‖rayleighGramInvSqProj A i j‖ ^ 2 ≤
      (rayleighGramInvSqProj A i i).re * (rayleighGramInvSqProj A j j).re := by
    simpa [RCLike.normSq_eq_def'] using hpsd.normSq_le i j
  have hsq : ‖rayleighGramInvSqProj A i j‖ ^ 2 ≤
      (‖rayleighGramInvSqProj A i i‖ + ‖rayleighGramInvSqProj A j j‖) ^ 2 := by
    have hm1 := mul_le_mul (Complex.re_le_norm (rayleighGramInvSqProj A i i))
      (Complex.re_le_norm (rayleighGramInvSqProj A j j))
      (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := j))).1 (norm_nonneg _)
    nlinarith [norm_nonneg (rayleighGramInvSqProj A i i),
      norm_nonneg (rayleighGramInvSqProj A j j)]
  exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma integral_re_inner_matVec_indepFun [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → Matrix (Fin K) (Fin K) ℂ}
    {v : Ω → EuclideanSpace ℂ (Fin K)}
    (_hA_meas : Measurable A) (hv_meas : Measurable v)
    (hA_int : ∀ i j, Integrable (fun ω ↦ A ω i j) μ) (hv_bd : ∀ ω, ‖v ω‖ ≤ 1)
    (hind : IndepFun A v μ) {c : ℝ}
    (hE : matrixExpectation μ A = (c : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) :
    Integrable (fun ω ↦ (inner ℂ (v ω) (matVec (A ω) (v ω))).re) μ ∧
      ∫ ω, (inner ℂ (v ω) (matVec (A ω) (v ω))).re ∂μ = c * ∫ ω, ‖v ω‖ ^ 2 ∂μ := by
  have hc : ∀ i : Fin K, Measurable (fun x : EuclideanSpace ℂ (Fin K) ↦ x i) := fun i ↦
    (PiLp.continuous_apply 2 _ i).measurable
  have hv_coord_bd : ∀ i ω, ‖v ω i‖ ≤ 1 := fun i ω ↦ (PiLp.norm_apply_le (v ω) i).trans (hv_bd ω)
  have hv_prod_sm : ∀ i j : Fin K, AEStronglyMeasurable (fun ω ↦ star (v ω i) * v ω j) μ :=
    fun i j ↦ ((Complex.continuous_conj.measurable.comp ((hc i).comp hv_meas)).mul
      ((hc j).comp hv_meas)).aestronglyMeasurable
  have hterm_int : ∀ i j : Fin K,
      Integrable (fun ω ↦ (star (v ω i) * v ω j) * A ω i j) μ := fun i j ↦
    (hA_int i j).norm.mono' ((hv_prod_sm i j).mul (hA_int i j).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [norm_mul, norm_mul, norm_star]
        have h1 : ‖v ω i‖ * ‖v ω j‖ ≤ 1 := by
          simpa using mul_le_mul (hv_coord_bd i ω) (hv_coord_bd j ω) (norm_nonneg _) zero_le_one
        exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (one_mul _))
  have hinner_eq : (fun ω ↦ inner ℂ (v ω) (matVec (A ω) (v ω))) =
      fun ω ↦ ∑ i : Fin K, ∑ j : Fin K, (star (v ω i) * v ω j) * A ω i j := by
    ext ω; simp only [PiLp.inner_apply, RCLike.inner_apply, matVec_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [starRingEnd_apply]; ring
  have hinner_int : Integrable (fun ω ↦ inner ℂ (v ω) (matVec (A ω) (v ω))) μ :=
    hinner_eq ▸ integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j
  refine ⟨Complex.reCLM.integrable_comp hinner_int, ?_⟩
  have hterm_val : ∀ i j : Fin K, ∫ ω, (star (v ω i) * v ω j) * A ω i j ∂μ =
      (∫ ω, star (v ω i) * v ω j ∂μ) * ((c : ℂ) * (1 : Matrix (Fin K) (Fin K) ℂ) i j) :=
    fun i j ↦ by
      have hmul := ((hind.symm).comp ((Complex.continuous_conj.measurable.comp (hc i)).mul (hc j))
        (measurable_matrix_entry measurable_id i j)).integral_fun_mul_eq_mul_integral
        (hv_prod_sm i j) (hA_int i j).aestronglyMeasurable
      have hEij := congrFun (congrFun hE i) j
      simp only [matrixExpectation_apply, Matrix.smul_apply, smul_eq_mul] at hEij
      exact hmul.trans (congrArg _ hEij)
  have hsum_val : ∫ ω, inner ℂ (v ω) (matVec (A ω) (v ω)) ∂μ =
      (c : ℂ) * ∫ ω, ((‖v ω‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    rw [hinner_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
    have hdiag : ∀ i : Fin K, (∫ ω, ∑ j : Fin K, (star (v ω i) * v ω j) * A ω i j ∂μ) =
        (c : ℂ) * ∫ ω, ((‖v ω i‖ ^ 2 : ℝ) : ℂ) ∂μ := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hterm_int i j]; simp_rw [hterm_val i]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne hji.symm]) (by simp)]
      simp only [Matrix.one_apply_eq, mul_one, mul_comm _ (c : ℂ)]
      exact congrArg ((c : ℂ) * ·) (integral_congr_ae (Eventually.of_forall fun ω ↦
        star_mul_self_eq_norm_sq _))
    simp_rw [hdiag, ← Finset.mul_sum]; congr 1
    have hv_int : ∀ i : Fin K, Integrable (fun ω ↦ ((‖v ω i‖ ^ 2 : ℝ) : ℂ)) μ := fun i ↦
      Integrable.of_bound (Complex.continuous_ofReal.measurable.comp
        (((hc i).comp hv_meas).norm.pow_const 2)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_one_iff₀ (norm_nonneg _) |>.mpr (hv_coord_bd i ω))
    rw [← integral_finsetSum _ fun i _ ↦ hv_int i]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum])
  have hv_sq_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ :=
    Integrable.of_bound (hv_meas.norm.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_one_iff₀ (norm_nonneg _) |>.mpr (hv_bd ω))
  have hof : ∫ ω, ((‖v ω‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ ω, ‖v ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hv_sq_int
  have hre_comm := (Complex.reCLM.integral_comp_comm hinner_int).symm
  simp only [Complex.reCLM_apply] at hre_comm
  rw [← hre_comm, hsum_val, hof, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma matrixExpectation_mul_of_indepFun [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Ω → Matrix (Fin K) (Fin K) ℂ}
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hA_bd : ∀ ω i j, ‖A ω i j‖ ≤ 1) (hB_bd : ∀ ω i j, ‖B ω i j‖ ≤ 1)
    (hind : IndepFun A B μ) :
    matrixExpectation μ (fun ω ↦ A ω * B ω) = matrixExpectation μ A * matrixExpectation μ B := by
  ext i j; simp only [matrixExpectation_apply, Matrix.mul_apply]
  have hterm_int : ∀ r : Fin K, Integrable (fun ω ↦ A ω i r * B ω r j) μ := fun r ↦
    Integrable.of_bound ((measurable_matrix_entry hA_meas i r).mul
      (measurable_matrix_entry hB_meas r j)).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        rw [norm_mul]
        simpa using mul_le_mul (hA_bd ω i r) (hB_bd ω r j) (norm_nonneg _) zero_le_one)
  rw [integral_finsetSum _ fun r _ ↦ hterm_int r]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact (hind.comp (measurable_matrix_entry measurable_id i r)
    (measurable_matrix_entry measurable_id r j)).integral_fun_mul_eq_mul_integral
    (measurable_matrix_entry hA_meas i r).aestronglyMeasurable
    (measurable_matrix_entry hB_meas r j).aestronglyMeasurable

private lemma matrixExpectation_intervalLeftProd_projOrtho [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hNK : N < K) (a b : ℕ) :
    ∃ c : ℂ, matrixExpectation μ (fun ω ↦ intervalLeftProd
        (fun i ↦ if hi : i < L then rayleighProjOrthoMat (H ⟨i, hi⟩ ω) else 1) a b) =
      c • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  have _ := isProbabilityMeasure_of_hasStandardRayleighLaw hH
  have hm_le : ∀ l, infoSubfield (H l) ≤ ‹MeasurableSpace Ω› :=
    fun l ↦ infoSubfield_le (measurable_of_hasStandardRayleighLaw hH l)
  have hind_all := iIndep_infoSubfield_of_hasStandardRayleighLaw hH
  induction b with
  | zero => refine ⟨1, ?_⟩; ext i j; simp [intervalLeftProd_zero, Matrix.one_apply]
  | succ b ih =>
      obtain ⟨c, hc⟩ := ih
      by_cases hba : b < a
      · refine ⟨1, ?_⟩
        ext i j; simp [intervalLeftProd_of_le _ (Nat.succ_le_of_lt hba), Matrix.one_apply]
      · by_cases hbL : b < L
        · let bFin : Fin L := ⟨b, hbL⟩
          have hnot : bFin ∉ {j : Fin L | a ≤ j.1 ∧ j.1 < b} := by simp [bFin]
          have hind_QB : IndepFun (fun ω ↦ rayleighProjOrthoMat (H bFin ω))
              (fun ω ↦ intervalLeftProd
                (fun i ↦ if hi : i < L then rayleighProjOrthoMat (H ⟨i, hi⟩ ω) else 1) a b) μ :=
            indepFun_of_indep_measurable (indep_singleton_iSup_of_not_mem hm_le hind_all hnot)
              (measurable_rayleighProjOrthoMat.comp (measurable_of_infoSubfield (H bFin)))
              (measurable_intervalLeftProd_projOrtho_iSup a b)
          have hmul_eq : (fun ω ↦ intervalLeftProd
              (fun i ↦ if hi : i < L then rayleighProjOrthoMat (H ⟨i, hi⟩ ω) else 1) a (b + 1)) =
              fun ω ↦ rayleighProjOrthoMat (H bFin ω) * intervalLeftProd
                (fun i ↦ if hi : i < L then rayleighProjOrthoMat (H ⟨i, hi⟩ ω) else 1) a b := by
            ext ω i j; rw [intervalLeftProd_succ_of_le _ (Nat.not_lt.mp hba)]; split_ifs; rfl
          have hb_meas : Measurable (fun ω ↦ rayleighProjOrthoMat (H bFin ω)) :=
            measurable_rayleighProjOrthoMat.comp (measurable_of_hasStandardRayleighLaw hH bFin)
          refine ⟨(1 - (N : ℂ) / (K : ℂ)) * c, ?_⟩
          rw [hmul_eq, matrixExpectation_mul_of_indepFun hb_meas
              ((measurable_intervalLeftProd_projOrtho_iSup (H := H) a b).mono
                (iSup₂_le fun j _ ↦ hm_le j) le_rfl)
              (fun ω i j ↦ norm_apply_le_one_of_norm_matVec_le
                (norm_matVec_rayleighProjOrthoMat_le _) i j)
              (fun ω i j ↦ norm_apply_le_one_of_norm_matVec_le
                (norm_matVec_intervalLeftProd_projOrtho_le H ω a b) i j) hind_QB,
            matrixExpectation_projOrthoMat_eq hH hNK bFin, hc, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, smul_smul]
        · refine ⟨c, ?_⟩
          rw [show (fun ω ↦ intervalLeftProd
              (fun i ↦ if hi : i < L then rayleighProjOrthoMat (H ⟨i, hi⟩ ω) else 1) a (b + 1)) =
              fun ω ↦ intervalLeftProd
                (fun i ↦ if hi : i < L then rayleighProjOrthoMat (H ⟨i, hi⟩ ω) else 1) a b from by
            ext ω i j; rw [intervalLeftProd_succ_of_le _ (Nat.not_lt.mp hba)]; split_ifs; simp, hc]

end MeasurabilityAndExpectationHelpers

/-! ### 4. Second-Moment Formulas, Team Feasibility, and `MSE_k` -/

section SecondMomentsAndFeasibility

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}

private lemma indepFun_prefixLeftProd_vec {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasStandardRayleighLaw μ H)
    {β : Type*} [MeasurableSpace β] (F : Matrix (Fin K) (Fin N) ℂ → β) (hF : Measurable F)
    (k : Fin K) (m : Fin L) :
    Measurable (fun ω ↦ matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m.1)
        (stdBasisVec K k)) ∧
      (∀ ω, ‖matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m.1)
        (stdBasisVec K k)‖ ≤ 1) ∧
      IndepFun (fun ω ↦ F (H m ω))
        (fun ω ↦ matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m.1)
          (stdBasisVec K k)) μ := by
  have hm_le : ∀ l, infoSubfield (H l) ≤ ‹MeasurableSpace Ω› :=
    fun l ↦ infoSubfield_le (measurable_of_hasStandardRayleighLaw hH l)
  have hv_sub : Measurable[⨆ j ∈ {j : Fin L | j.1 < m.1}, infoSubfield (H j)]
      (fun ω ↦ matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m.1)
        (stdBasisVec K k)) :=
    measurable_matVec_const (measurable_prefixLeftProd_projOrtho_iSup m.1) (stdBasisVec K k)
  refine ⟨hv_sub.mono (iSup₂_le fun j _ ↦ hm_le j) le_rfl, fun ω ↦
      (norm_matVec_prefixLeftProd_projOrtho_le H ω m.1 (stdBasisVec K k)).trans_eq
        (norm_stdBasisVec K k),
    indepFun_of_indep_measurable
      (indep_singleton_iSup_of_not_mem hm_le (iIndep_infoSubfield_of_hasStandardRayleighLaw hH)
        (by simp : m ∉ {j : Fin L | j.1 < m.1}))
      (hF.comp (measurable_of_infoSubfield (H m))) hv_sub⟩

/-- Exact expected residual energy `𝔼[‖(∏_{i < m} P_i^⊥) e_k‖^2] = (1 - N / K)^m`
for `m ≤ L` under `HasStandardRayleighLaw` with `N < K`. -/
theorem integral_sq_norm_prefixLeftProd_projOrtho {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hNK : N < K) (k : Fin K) {m : ℕ} (hm : m ≤ L) :
    ∫ ω, ‖matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m)
      (stdBasisVec K k)‖ ^ 2 ∂μ = (1 - (N : ℝ) / (K : ℝ)) ^ m := by
  have _ := isProbabilityMeasure_of_hasStandardRayleighLaw hH
  induction m with
  | zero => simp
  | succ m ih =>
      let mFin : Fin L := ⟨m, hm⟩
      obtain ⟨hv_meas, hv_bd, hind_Qv⟩ := indepFun_prefixLeftProd_vec hH
        rayleighProjOrthoMat measurable_rayleighProjOrthoMat k mFin
      have hE : matrixExpectation μ (fun ω ↦ rayleighProjOrthoMat (H mFin ω)) =
          ((1 - (N : ℝ) / (K : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
        simpa [Complex.ofReal_sub, Complex.ofReal_div] using
          matrixExpectation_projOrthoMat_eq hH hNK mFin
      have hstep : (fun ω ↦ ‖matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω))
          (m + 1)) (stdBasisVec K k)‖ ^ 2) = fun ω ↦ (inner ℂ
            (matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m) (stdBasisVec K k))
            (matVec (rayleighProjOrthoMat (H mFin ω))
              (matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) m)
                (stdBasisVec K k)))).re := by
        ext ω; rw [prefixLeftProd_succ _ hm, matVec_mul]
        exact norm_sq_matVec_rayleighProjOrthoMat (H mFin ω) _
      have hm_meas : Measurable (fun ω ↦ rayleighProjOrthoMat (H mFin ω)) :=
        measurable_rayleighProjOrthoMat.comp (measurable_of_hasStandardRayleighLaw hH mFin)
      rw [hstep, (integral_re_inner_matVec_indepFun hm_meas
        hv_meas (fun i j ↦ integrable_rayleighProjOrthoMat hH mFin i j) hv_bd hind_Qv hE).2,
        ih (Nat.le_of_succ_le hm), pow_succ']

/-- Exact residual MSE term `𝔼[‖e_k - H t_k‖^2] = (1 - N / K)^L` for sequential ZF. -/
theorem integral_sq_norm_sequentialZF_residual {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hNK : N < K) (k : Fin K) :
    ∫ ω, ‖stdBasisVec K k - channelAction H (sequentialZFPrecoder H k) ω‖ ^ 2 ∂μ =
      (1 - (N : ℝ) / (K : ℝ)) ^ L := by
  simp_rw [sequentialZF_channelAction_residual]
  exact integral_sq_norm_prefixLeftProd_projOrtho hH hNK k le_rfl

private lemma integrable_and_integral_sq_norm_sequentialZFPrecoder {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hN : 0 < N) (hNK : N < K) (k : Fin K) (l : Fin L) :
    Integrable (fun ω ↦ ‖sequentialZFPrecoder H k l ω‖ ^ 2) μ ∧
      ∫ ω, ‖sequentialZFPrecoder H k l ω‖ ^ 2 ∂μ =
        ((N : ℝ) / ((K : ℝ) * ((K - N : ℕ) : ℝ))) * (1 - (N : ℝ) / (K : ℝ)) ^ l.1 := by
  have _ := isProbabilityMeasure_of_hasStandardRayleighLaw hH
  obtain ⟨hv_meas, hv_bd, hind_Rv⟩ := indepFun_prefixLeftProd_vec hH
    rayleighGramInvSqProj measurable_rayleighGramInvSqProj k l
  have hE : matrixExpectation μ (fun ω ↦ rayleighGramInvSqProj (H l ω)) =
      (((N : ℝ) / ((K : ℝ) * ((K - N : ℕ) : ℝ)) : ℝ) : ℂ) •
        (1 : Matrix (Fin K) (Fin K) ℂ) := by
    simpa [Complex.ofReal_div, Complex.ofReal_mul] using
      matrixExpectation_gramInvSqProj_eq hH hN hNK l
  have hrew : (fun ω ↦ ‖sequentialZFPrecoder H k l ω‖ ^ 2) = fun ω ↦ (inner ℂ
      (matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) l.1) (stdBasisVec K k))
      (matVec (rayleighGramInvSqProj (H l ω))
        (matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) l.1)
          (stdBasisVec K k)))).re := by
    ext ω; rw [sequentialZFPrecoder_def, matVec_mul, sequentialZFStage_def]
    exact norm_sq_matVec_sequentialZFStage (H l ω) _
  have hr_meas : Measurable (fun ω ↦ rayleighGramInvSqProj (H l ω)) :=
    measurable_rayleighGramInvSqProj.comp (measurable_of_hasStandardRayleighLaw hH l)
  have hpair := integral_re_inner_matVec_indepFun hr_meas
    hv_meas (fun i j ↦ integrable_rayleighGramInvSqProj hH hN hNK l i j) hv_bd hind_Rv hE
  rw [← hrew] at hpair
  exact ⟨hpair.1, by rw [hpair.2, integral_sq_norm_prefixLeftProd_projOrtho hH hNK k l.isLt.le]⟩

/-- Exact expected squared norm (note `K * (K - N)` in the denominator matching `ms.tex:651`):
`𝔼[‖t_{l, k}‖^2] = (N / (K (K - N))) (1 - N / K)^l`. -/
theorem integral_sq_norm_sequentialZFPrecoder {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hN : 0 < N) (hNK : N < K) (k : Fin K) (l : Fin L) :
    ∫ ω, ‖sequentialZFPrecoder H k l ω‖ ^ 2 ∂μ =
      ((N : ℝ) / ((K : ℝ) * ((K - N : ℕ) : ℝ))) * (1 - (N : ℝ) / (K : ℝ)) ^ l.1 :=
  (integrable_and_integral_sq_norm_sequentialZFPrecoder hH hN hNK k l).2

/-- Measurability and square-integrability of `sequentialZFPrecoder` in `𝒯` for unidirectional
CSIT sharing. -/
theorem isTeamPrecoder_sequentialZFPrecoder {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hN : 0 < N) (hNK : N < K) (k : Fin K) :
    IsTeamPrecoder μ (unidirectionalCSIT H) (sequentialZFPrecoder H k) := by
  rw [isTeamPrecoder_iff]; intro l; rw [isLocalPrecoder_iff]
  have hH_meas : Measurable[infoSubfield (unidirectionalCSIT H l)] (H l) :=
    (measurable_of_infoSubfield (H l)).mono (infoSubfield_le_unidirectionalCSIT H le_rfl) le_rfl
  have hsm : StronglyMeasurable[infoSubfield (unidirectionalCSIT H l)]
      (sequentialZFPrecoder H k l) := by
    rw [show sequentialZFPrecoder H k l = fun ω ↦
        matVec (sequentialZFStage (H l ω) *
          prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) l.1) (stdBasisVec K k) from
      funext (sequentialZFPrecoder_def H k l)]
    exact stronglyMeasurable_matVec
      (measurable_matrix_mul (measurable_sequentialZFStage.comp hH_meas)
        (measurable_prefixLeftProd_projOrtho_unidirectional H (Nat.le_succ l.1)))
      stronglyMeasurable_const
  refine ⟨hsm, (memLp_two_iff_integrable_sq_norm (hsm.mono (infoSubfield_le
    (measurable_unidirectionalCSIT (measurable_of_hasStandardRayleighLaw hH) l))
    ).aestronglyMeasurable).mpr
    (integrable_and_integral_sq_norm_sequentialZFPrecoder hH hN hNK k l).1⟩

private lemma stronglyMeasurable_channelAction_sequentialZF {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hN : 0 < N) (hNK : N < K) (k : Fin K) :
    StronglyMeasurable (channelAction H (sequentialZFPrecoder H k)) := by
  have hH_meas := measurable_of_hasStandardRayleighLaw hH
  have htp := isTeamPrecoder_sequentialZFPrecoder hH hN hNK k
  have hS := measurable_unidirectionalCSIT hH_meas
  rw [show channelAction H (sequentialZFPrecoder H k) =
      ∑ j : Fin L, fun ω ↦ matVec (H j ω) (sequentialZFPrecoder H k j ω) from by
    ext ω; simp [channelAction_def, Finset.sum_apply]]
  exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
    stronglyMeasurable_matVec (hH_meas j) ((tp_sm htp j).mono (infoSubfield_le (hS j)))

/-- Block-Gram square-integrability `HasBlockGramL2` for `sequentialZFPrecoder`. -/
theorem hasBlockGramL2_sequentialZFPrecoder {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hN : 0 < N) (hNK : N < K) (k : Fin K) :
    HasBlockGramL2 μ H (sequentialZFPrecoder H k) := by
  have _ := isProbabilityMeasure_of_hasStandardRayleighLaw hH
  have hH_meas := measurable_of_hasStandardRayleighLaw hH
  have hfp := (hasFiniteFadingPower_def μ H).mp (hasFiniteFadingPower_of_hasStandardRayleighLaw hH)
  have hact_sm := stronglyMeasurable_channelAction_sequentialZF hH hN hNK k
  rw [hasBlockGramL2_def]; intro l
  have hact_bd : ∀ ω, ‖channelAction H (sequentialZFPrecoder H k) ω‖ ≤ 2 := fun ω ↦ by
    rw [show channelAction H (sequentialZFPrecoder H k) ω = stdBasisVec K k -
        matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) L) (stdBasisVec K k) from
      by rw [← sequentialZF_channelAction_residual H k ω]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_stdBasisVec K k).le
      ((norm_matVec_prefixLeftProd_projOrtho_le H ω L (stdBasisVec K k)).trans_eq
        (norm_stdBasisVec K k))).trans_eq (by norm_num))
  have hsm : AEStronglyMeasurable
      (fun ω ↦ matVec (H l ω)ᴴ (channelAction H (sequentialZFPrecoder H k) ω)) μ :=
    (stronglyMeasurable_matVec (measurable_matrix_conjTranspose (hH_meas l))
      hact_sm).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hsm]
  have hfrob_int : Integrable (fun ω ↦ 4 * frobeniusNormSq (H l ω)) μ := by
    simp only [frobeniusNormSq_def]
    exact (integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun n _ ↦
      (hfp.2 l r n).norm.integrable_sq).const_mul 4
  refine hfrob_int.mono' (hsm.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hfrob_adj : frobeniusNormSq (H l ω)ᴴ = frobeniusNormSq (H l ω) := by
    simp only [frobeniusNormSq_def, Matrix.conjTranspose_apply, RCLike.star_def, Complex.norm_conj]
    exact Finset.sum_comm
  calc ‖matVec (H l ω)ᴴ (channelAction H (sequentialZFPrecoder H k) ω)‖ ^ 2
      ≤ frobeniusNormSq (H l ω)ᴴ * ‖channelAction H (sequentialZFPrecoder H k) ω‖ ^ 2 :=
        norm_sq_matVec_le_frobenius _ _
    _ ≤ frobeniusNormSq (H l ω) * 2 ^ 2 := by
        rw [hfrob_adj]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hact_bd ω) 2) (frobeniusNormSq_nonneg _)
    _ = 4 * frobeniusNormSq (H l ω) := by ring

/-- Exact closed-form MSE of the sequential zero-forcing precoder for all `P > 0`. -/
theorem mseObjective_sequentialZFPrecoder {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hN : 0 < N) (hNK : N < K)
    {P : ℝ} (hP : 0 < P) (k : Fin K) :
    mseObjective μ (unitWeights K) H P k (sequentialZFPrecoder H k) =
      (1 - (N : ℝ) / (K : ℝ)) ^ L +
        P⁻¹ * ∑ l : Fin L, ((N : ℝ) / ((K : ℝ) * ((K - N : ℕ) : ℝ))) *
          (1 - (N : ℝ) / (K : ℝ)) ^ l.1 := by
  have _ := isProbabilityMeasure_of_hasStandardRayleighLaw hH
  let t := sequentialZFPrecoder H k
  have hres_int : Integrable (fun ω ↦ ‖stdBasisVec K k - channelAction H t ω‖ ^ 2) μ := by
    refine Integrable.of_bound ((stronglyMeasurable_const.sub
      (stronglyMeasurable_channelAction_sequentialZF hH hN hNK k)).aestronglyMeasurable.norm.pow 2)
      1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sequentialZF_channelAction_residual]
    exact sq_le_one_iff₀ (norm_nonneg _) |>.mpr
      ((norm_matVec_prefixLeftProd_projOrtho_le H ω L (stdBasisVec K k)).trans_eq
        (norm_stdBasisVec K k))
  have hpow_int : ∀ l : Fin L, Integrable (fun ω ↦ ‖t l ω‖ ^ 2) μ := fun l ↦
    (integrable_and_integral_sq_norm_sequentialZFPrecoder hH hN hNK k l).1
  have hsum_eq : (fun ω ↦ precoderNormSq t ω / P) = fun ω ↦ P⁻¹ * ∑ l : Fin L, ‖t l ω‖ ^ 2 := by
    ext ω; rw [precoderNormSq_def, div_eq_inv_mul]
  have hsum_int : Integrable (fun ω ↦ precoderNormSq t ω / P) μ :=
    hsum_eq ▸ (integrable_finsetSum _ fun l _ ↦ hpow_int l).const_mul P⁻¹
  have hmse_eq : mseIntegrand (unitWeights K) H P k t =
      fun ω ↦ ‖stdBasisVec K k - channelAction H t ω‖ ^ 2 + precoderNormSq t ω / P := by
    ext ω; rw [mseIntegrand_def, unitWeights_weightSqrtMatrix, matVec_one, norm_sub_rev]
  have hmse_nn : ∀ ω, 0 ≤ mseIntegrand (unitWeights K) H P k t ω := fun ω ↦ by
    rw [mseIntegrand_def]
    exact add_nonneg (sq_nonneg _) (div_nonneg (precoderNormSq_nonneg t ω) hP.le)
  rw [mseObjective_def, mseENNReal_def,
    ← ofReal_integral_eq_lintegral_ofReal (hmse_eq ▸ hres_int.add hsum_int)
      (Eventually.of_forall hmse_nn),
    ENNReal.toReal_ofReal (integral_nonneg hmse_nn), hmse_eq, integral_add hres_int hsum_int,
    integral_sq_norm_sequentialZF_residual hH hNK k, hsum_eq, integral_const_mul,
    integral_finsetSum _ fun l _ ↦ hpow_int l]
  exact congrArg (_ + P⁻¹ * ·) (Finset.sum_congr rfl fun l _ ↦
    integral_sq_norm_sequentialZFPrecoder hH hN hNK k l)

end SecondMomentsAndFeasibility

/-! ### 5. Stationarity Residual of Sequential ZF (`ms.tex:662-671`) -/

section StationarityResidualSequentialZF

variable {Ω : Type*} {L N K : ℕ}

private noncomputable def matVecBilin (a b : ℕ) :
    (Fin a → Fin b → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin b) →L[ℝ] EuclideanSpace ℂ (Fin a) :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun v ↦ matVec (Matrix.of A) v
          map_add' := fun u v ↦ matVec_add (Matrix.of A) u v
          map_smul' := fun r v ↦ by simpa using matVec_smul (Matrix.of A) (r : ℂ) v }
      map_add' := fun A B ↦ by
        ext v i; simp [matVec_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ by
        ext v i
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, matVec_apply,
          Matrix.of_apply, Pi.smul_apply, Complex.real_smul, PiLp.smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _ }
    (Real.sqrt ((a : ℝ) * (b : ℝ)))
    (fun A v ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A))
        (norm_nonneg v))
      calc ‖matVec (Matrix.of A) v‖ ^ 2
          ≤ frobeniusNormSq (Matrix.of A) * ‖v‖ ^ 2 := norm_sq_matVec_le_frobenius _ _
        _ ≤ ((a : ℝ) * (b : ℝ) * ‖A‖ ^ 2) * ‖v‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [frobeniusNormSq_def]
            calc ∑ i : Fin a, ∑ j : Fin b, ‖A i j‖ ^ 2
                ≤ ∑ _i : Fin a, ∑ _j : Fin b, ‖A‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
                  Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
                    ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)) 2
              _ = (a : ℝ) * (b : ℝ) * ‖A‖ ^ 2 := by simp [mul_assoc]
        _ = (Real.sqrt ((a : ℝ) * (b : ℝ)) * ‖A‖ * ‖v‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)])

private lemma condExp_matrix_mul_vec_of_indep {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : Indep m₁ m₂ μ)
    {M : Ω → Matrix (Fin K) (Fin K) ℂ} {v : Ω → EuclideanSpace ℂ (Fin K)}
    (hM_meas : Measurable[m₁] M) (hv_meas : Measurable[m₂] v)
    (hM_bd : ∀ ω i j, ‖M ω i j‖ ≤ 1) (hv_bd : ∀ ω, ‖v ω‖ ≤ 1)
    {c : ℂ} (hE : matrixExpectation μ M = c • (1 : Matrix (Fin K) (Fin K) ℂ)) :
    MeasureTheory.condExp m₂ μ (fun ω ↦ matVec (M ω) (v ω)) =ᵐ[μ] fun ω ↦ c • v ω := by
  let M' : Ω → (Fin K → Fin K → ℂ) := fun ω i j ↦ M ω i j
  have hM'_sm₁ : StronglyMeasurable[m₁] M' := by
    let _ := m₁
    exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_matrix_entry hM_meas i j).stronglyMeasurable
  have hM'_int : Integrable M' μ :=
    Integrable.of_bound (hM'_sm₁.mono hm₁).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ hM_bd ω i j)
  have hMv_int : Integrable (fun ω ↦ matVec (M ω) (v ω)) μ := by
    refine Integrable.of_bound (stronglyMeasurable_matVec (hM_meas.mono hm₁ le_rfl)
        (hv_meas.mono hm₂ le_rfl).stronglyMeasurable).aestronglyMeasurable
      (Real.sqrt ((K : ℝ) * (K : ℝ))) (Eventually.of_forall fun ω ↦ ?_)
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    calc ‖matVec (M ω) (v ω)‖ ^ 2
        ≤ frobeniusNormSq (M ω) * ‖v ω‖ ^ 2 := norm_sq_matVec_le_frobenius _ _
      _ ≤ ((K : ℝ) * (K : ℝ)) * 1 ^ 2 := mul_le_mul (by
            rw [frobeniusNormSq_def]
            calc ∑ i : Fin K, ∑ j : Fin K, ‖M ω i j‖ ^ 2
                ≤ ∑ _i : Fin K, ∑ _j : Fin K, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦
                  Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hM_bd ω i j) 2
              _ = (K : ℝ) * (K : ℝ) := by simp)
          (pow_le_pow_left₀ (norm_nonneg _) (hv_bd ω) 2) (sq_nonneg _) (by positivity)
      _ = (K : ℝ) * (K : ℝ) := by ring
  have hv_sm₂ : StronglyMeasurable[m₂] v := by let _ := m₂; exact hv_meas.stronglyMeasurable
  have hpull : MeasureTheory.condExp m₂ μ (fun ω ↦ matVec (M ω) (v ω)) =ᵐ[μ]
      fun ω ↦ matVec (Matrix.of (MeasureTheory.condExp m₂ μ M' ω)) (v ω) :=
    condExp_bilin_of_stronglyMeasurable_right (matVecBilin K K) hv_sm₂ hMv_int hM'_int
  have hind_M' : MeasureTheory.condExp m₂ μ M' =ᵐ[μ] fun _ ↦ ∫ ω, M' ω ∂μ :=
    condExp_indep_eq hm₁ hm₂ hM'_sm₁ hind
  have hint_eq : Matrix.of (∫ ω, M' ω ∂μ) = c • (1 : Matrix (Fin K) (Fin K) ℂ) := by
    rw [← hE]; ext i j; simp only [Matrix.of_apply, matrixExpectation_apply]
    let eval_ij : (Fin K → Fin K → ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ Fin K → ℂ) i)
    exact (eval_ij.integral_comp_comm hM'_int).symm
  filter_upwards [hpull, hind_M'] with ω hp hi
  rw [hp, hi, hint_eq]
  ext i; simp [matVec_apply, Matrix.one_apply]

/-- Exact stationarity residual `z_{l, k}(S_l) = P⁻¹ t_{l, k}(S_l)` a.s. (`ms.tex:662-671`). -/
theorem stationarityResidual_sequentialZFPrecoder_ae [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hN : 0 < N) (hNK : N < K)
    {P : ℝ} (hP : 0 < P) (k : Fin K) (l : Fin L) :
    stationarityResidual μ (unidirectionalCSIT H) H P k (sequentialZFPrecoder H k) l =ᵐ[μ]
      fun ω ↦ ((P⁻¹ : ℝ) : ℂ) • sequentialZFPrecoder H k l ω := by
  have _ := isProbabilityMeasure_of_hasStandardRayleighLaw hH
  have hH_meas := measurable_of_hasStandardRayleighLaw hH
  have hQ := hasFiniteGramSecondMoment_of_hasStandardRayleighLaw hH hP
  have hfp := hasFiniteFadingPower_of_hasStandardRayleighLaw hH
  let S := unidirectionalCSIT H
  let hS := measurable_unidirectionalCSIT hH_meas
  let t := sequentialZFPrecoder H k
  have ht := isTeamPrecoder_sequentialZFPrecoder hH hN hNK k
  have hHl_meas : Measurable[infoSubfield (S l)] (H l) :=
    (measurable_of_infoSubfield (H l)).mono (infoSubfield_le_unidirectionalCSIT H le_rfl) le_rfl
  have hHl_adj_meas : Measurable[infoSubfield (S l)] (fun ω ↦ (H l ω)ᴴ) :=
    measurable_matrix_conjTranspose hHl_meas
  have ht_l_bd : ∀ j : Fin L, ∀ ω, ‖matVec (H j ω) (t j ω)‖ ≤ 1 := fun j ω ↦ by
    have heq : matVec (H j ω) (t j ω) = matVec (rayleighProjMat (H j ω))
        (matVec (prefixLeftProd (fun i ↦ rayleighProjOrthoMat (H i ω)) j.1)
          (stdBasisVec K k)) := by
      rw [← matVec_mul, show t j ω = sequentialZFPrecoder H k j ω from rfl,
        sequentialZFPrecoder_def, ← matVec_mul, ← Matrix.mul_assoc, sequentialZFStage_def,
        ← Matrix.mul_assoc, rayleighProjMat_def]
    rw [heq]
    exact (norm_matVec_rayleighProjMat_le _ _).trans
      ((norm_matVec_prefixLeftProd_projOrtho_le H ω j.1 (stdBasisVec K k)).trans_eq
        (norm_stdBasisVec K k))
  have hHt_sm : ∀ j : Fin L, StronglyMeasurable (fun ω ↦ matVec (H j ω) (t j ω)) := fun j ↦
    stronglyMeasurable_matVec (hH_meas j) ((tp_sm ht j).mono (infoSubfield_le (hS j)))
  have hHt_int : ∀ j : Fin L, Integrable (fun ω ↦ matVec (H j ω) (t j ω)) μ := fun j ↦
    Integrable.of_bound (hHt_sm j).aestronglyMeasurable 1 (Eventually.of_forall (ht_l_bd j))
  have hdiag_ce :
      (fun ω ↦ matVec (condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) ω) (t l ω)) =ᵐ[μ]
        fun ω ↦ ((P⁻¹ : ℝ) : ℂ) • t l ω + matVec (H l ω)ᴴ (matVec (H l ω) (t l ω)) := by
    have hent : ∀ i j : Fin N,
        MeasureTheory.condExp (infoSubfield (S l)) μ (fun ω ↦ gramBlock H P l l ω i j) =ᵐ[μ]
          fun ω ↦ gramBlock H P l l ω i j := fun i j ↦ by
      have hm_ij : StronglyMeasurable[infoSubfield (S l)] (fun ω ↦ gramBlock H P l l ω i j) := by
        rw [show (fun ω ↦ gramBlock H P l l ω i j) = fun ω ↦
            ((H l ω)ᴴ * H l ω) i j +
              (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j from by
          ext ω; simp [gramBlock_diag]]
        exact (measurable_matrix_entry (measurable_matrix_mul hHl_adj_meas hHl_meas) i j).add
          (measurable_const_of (infoSubfield (S l)) _) |>.stronglyMeasurable
      exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (infoSubfield_le (hS l)) hm_ij
        ((memLp_gramBlock_entry hQ l l i j).integrable one_le_two))
    have hmat_ae :
        condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) =ᵐ[μ] gramBlock H P l l := by
      filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hent i j] with ω hω
      ext i j; simpa only [condExpMatrix_apply] using hω i j
    filter_upwards [hmat_ae] with ω hω
    rw [hω, gramBlock_diag, matVec_add_left, matVec_mul, add_comm]
    congr 1; ext n; simp [matVec_apply, Matrix.one_apply]
  have hloc_ce : MeasureTheory.condExp (infoSubfield (S l)) μ (localChannelVec H l k) =ᵐ[μ]
      fun ω ↦ matVec (H l ω)ᴴ (stdBasisVec K k) := by
    have hsm : StronglyMeasurable[infoSubfield (S l)] (localChannelVec H l k) := by
      rw [show localChannelVec H l k = fun ω ↦ matVec (H l ω)ᴴ (stdBasisVec K k) from
        funext (localChannelVec_def H l k)]
      exact stronglyMeasurable_matVec hHl_adj_meas stronglyMeasurable_const
    rw [← funext (localChannelVec_def H l k)]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (infoSubfield_le (hS l)) hsm
      ((memLp_localChannelVec hfp l k).integrable one_le_two))
  have hoff_ce : ∀ j ∈ Finset.univ.erase l,
      MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω')) =ᵐ[μ]
        fun ω ↦ matVec (H l ω)ᴴ
          (MeasureTheory.condExp (infoSubfield (S l)) μ
            (fun ω' ↦ matVec (H j ω') (t j ω')) ω) := fun j hj ↦ by
    have hlj : l ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hrew : (fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω')) =
        fun ω' ↦ matVec (H l ω')ᴴ (matVec (H j ω') (t j ω')) := by
      ext ω' n; rw [gramBlock_offDiag H P hlj ω', matVec_mul]
    rw [hrew]
    let M_l : Ω → (Fin N → Fin K → ℂ) := fun ω n r ↦ (H l ω)ᴴ n r
    have hMl_sm : StronglyMeasurable[infoSubfield (S l)] M_l := by
      let _ := infoSubfield (S l)
      exact (measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun r ↦
        measurable_matrix_entry hHl_adj_meas n r).stronglyMeasurable
    have hMl_int : Integrable M_l μ := integrable_pi_iff.mpr fun n ↦
      integrable_pi_iff.mpr fun r ↦
        ((hasFiniteFadingPower_def μ H ▸ hfp).2 l r n).star.integrable one_le_two
    exact condExp_bilin_of_stronglyMeasurable_left (matVecBilin N K) hMl_sm
      (hrew ▸ integrable_gramBlock_mul_precoder hS hQ ht l j) (hHt_int j)
  have hHl_ce :
      MeasureTheory.condExp (infoSubfield (S l)) μ (fun ω' ↦ matVec (H l ω') (t l ω')) =ᵐ[μ]
        fun ω ↦ matVec (H l ω) (t l ω) :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (infoSubfield_le (hS l))
      (stronglyMeasurable_matVec hHl_meas (tp_sm ht l)) (hHt_int l))
  have hek_ce :
      MeasureTheory.condExp (infoSubfield (S l)) μ (fun _ : Ω ↦ stdBasisVec K k) =ᵐ[μ]
        fun _ ↦ stdBasisVec K k :=
    EventuallyEq.of_eq (condExp_const (infoSubfield_le (hS l)) (stdBasisVec K k))
  have hsum_fn : (fun ω' ↦ ∑ j ∈ Finset.univ.erase l, matVec (H j ω') (t j ω')) =
      ∑ j ∈ Finset.univ.erase l, fun ω' ↦ matVec (H j ω') (t j ω') := by
    ext ω'; simp [Finset.sum_apply]
  have hint_erase :
      Integrable (fun ω' ↦ ∑ j ∈ Finset.univ.erase l, matVec (H j ω') (t j ω')) μ :=
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ hHt_int j
  have hsum_ce :=
    condExp_finsetSum (s := Finset.univ.erase l) (fun j _ ↦ hHt_int j) (infoSubfield (S l))
  rw [← hsum_fn] at hsum_ce
  have hcomb_ce : MeasureTheory.condExp (infoSubfield (S l)) μ
      (fun ω' ↦ stdBasisVec K k - channelAction H t ω') =ᵐ[μ]
      fun ω ↦ stdBasisVec K k - (matVec (H l ω) (t l ω) +
        ∑ j ∈ Finset.univ.erase l,
          MeasureTheory.condExp (infoSubfield (S l)) μ
            (fun ω' ↦ matVec (H j ω') (t j ω')) ω) := by
    have hact_split : (fun ω' ↦ stdBasisVec K k - channelAction H t ω') =
        (fun _ ↦ stdBasisVec K k) - ((fun ω' ↦ matVec (H l ω') (t l ω')) +
          fun ω' ↦ ∑ j ∈ Finset.univ.erase l, matVec (H j ω') (t j ω')) := by
      ext ω'; simp only [Pi.sub_apply, Pi.add_apply, channelAction_def]
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ matVec (H j ω') (t j ω')) (Finset.mem_univ l)]
    rw [hact_split]
    filter_upwards [condExp_sub (integrable_const (stdBasisVec K k))
        ((hHt_int l).add hint_erase) (infoSubfield (S l)),
      condExp_add (hHt_int l) hint_erase (infoSubfield (S l)), hHl_ce, hsum_ce, hek_ce] with
      ω hs ha hHlω hsumω hekω
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply] at hs ha hsumω ⊢
    rw [hs, ha, hekω, hHlω, hsumω]
  let P_mat : Ω → Fin L → Matrix (Fin K) (Fin K) ℂ := fun ω i ↦ rayleighProjOrthoMat (H i ω)
  let M_tail : Ω → Matrix (Fin K) (Fin K) ℂ := fun ω ↦ leftMatrixProd (P_mat ω) (l.1 + 1) (L - 1)
  let v_l : Ω → EuclideanSpace ℂ (Fin K) := fun ω ↦
    matVec (prefixLeftProd (P_mat ω) (l.1 + 1)) (stdBasisVec K k)
  have hfac : (fun ω' ↦ stdBasisVec K k - channelAction H t ω') =
      fun ω' ↦ matVec (M_tail ω') (v_l ω') := by
    ext ω' i
    rw [sequentialZF_channelAction_residual H k ω',
      prefixLeftProd_split (P_mat ω') l.isLt le_rfl, Matrix.mul_assoc, matVec_mul,
      ← prefixLeftProd_succ (P_mat ω') l.isLt]
  have hm_fam : ∀ j, infoSubfield (H j) ≤ ‹MeasurableSpace Ω› :=
    fun j ↦ infoSubfield_le (hH_meas j)
  have hind_all := iIndep_infoSubfield_of_hasStandardRayleighLaw hH
  have hdisj : Disjoint {j : Fin L | l.1 + 1 ≤ j.1 ∧ j.1 ≤ L - 1} {j : Fin L | j.1 ≤ l.1} := by
    rw [Set.disjoint_left]; intro j hj1 hj2; exact absurd (hj1.1.trans hj2) (Nat.not_succ_le_self _)
  have hind_tail :
      Indep (⨆ j ∈ {j : Fin L | l.1 + 1 ≤ j.1 ∧ j.1 ≤ L - 1}, infoSubfield (H j))
        (infoSubfield (S l)) μ :=
    indep_of_indep_of_le_right (indep_iSup_of_disjoint hm_fam hind_all hdisj)
      (infoSubfield_unidirectionalCSIT_le_iSup H l)
  have hM_meas :
      Measurable[⨆ j ∈ {j : Fin L | l.1 + 1 ≤ j.1 ∧ j.1 ≤ L - 1}, infoSubfield (H j)] M_tail :=
    measurable_leftMatrixProd_projOrtho_iSup (H := H) (l.1 + 1) (L - 1)
  have hv_meas : Measurable[infoSubfield (S l)] v_l :=
    measurable_matVec_const (measurable_prefixLeftProd_projOrtho_unidirectional H le_rfl)
      (stdBasisVec K k)
  have hM_bd : ∀ ω i j, ‖M_tail ω i j‖ ≤ 1 := fun ω i j ↦
    norm_apply_le_one_of_norm_matVec_le
      (norm_matVec_leftMatrixProd_projOrtho_le H ω (l.1 + 1) (L - 1)) i j
  have hv_bd : ∀ ω, ‖v_l ω‖ ≤ 1 := fun ω ↦
    (norm_matVec_prefixLeftProd_projOrtho_le H ω (l.1 + 1) (stdBasisVec K k)).trans_eq
      (norm_stdBasisVec K k)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, matrixExpectation μ M_tail = c • (1 : Matrix (Fin K) (Fin K) ℂ) := by
    by_cases hlt : L - 1 < l.1 + 1
    · refine ⟨1, ?_⟩
      ext i j; simp [M_tail, leftMatrixProd_of_lt _ hlt, Matrix.one_apply]
    · simpa [M_tail, leftMatrixProd_def, hlt, P_mat] using
        matrixExpectation_intervalLeftProd_projOrtho hH hNK (l.1 + 1) (L - 1 + 1)
  have htail_ce :
      MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω' ↦ stdBasisVec K k - channelAction H t ω') =ᵐ[μ] fun ω ↦ c • v_l ω := by
    rw [hfac]
    exact condExp_matrix_mul_vec_of_indep
      (iSup₂_le fun j _ ↦ hm_fam j) (infoSubfield_le (hS l))
      hind_tail hM_meas hv_meas hM_bd hv_bd hc
  have hoff_all : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.univ.erase l,
      MeasureTheory.condExp (infoSubfield (S l)) μ
          (fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω')) ω =
        matVec (H l ω)ᴴ
          (MeasureTheory.condExp (infoSubfield (S l)) μ
            (fun ω' ↦ matVec (H j ω') (t j ω')) ω) :=
    ae_all_iff.mpr fun j ↦ by
      by_cases hj : j ∈ Finset.univ.erase l
      · exact (hoff_ce j hj).mono fun ω hω _ ↦ hω
      · exact Eventually.of_forall fun _ h ↦ (hj h).elim
  filter_upwards [hdiag_ce, hloc_ce, hoff_all, hcomb_ce, htail_ce,
    ae_posDef_conjTranspose_mul_self_of_lt hH hNK l] with
    ω hdω hlω hoω hcω htω hpd
  rw [stationarityResidual_def, hdω, hlω, Finset.sum_congr rfl hoω, ← matVec_sum_right]
  have hres_eq : ((P⁻¹ : ℝ) : ℂ) • t l ω + matVec (H l ω)ᴴ (matVec (H l ω) (t l ω)) +
      matVec (H l ω)ᴴ (∑ j ∈ Finset.univ.erase l,
        MeasureTheory.condExp (infoSubfield (S l)) μ (fun ω' ↦ matVec (H j ω') (t j ω')) ω) -
      matVec (H l ω)ᴴ (stdBasisVec K k) =
      ((P⁻¹ : ℝ) : ℂ) • t l ω -
        matVec (H l ω)ᴴ (stdBasisVec K k - (matVec (H l ω) (t l ω) +
          ∑ j ∈ Finset.univ.erase l,
            MeasureTheory.condExp (infoSubfield (S l)) μ
              (fun ω' ↦ matVec (H j ω') (t j ω')) ω)) := by
    rw [matVec_sub, matVec_add]; abel
  rw [hres_eq, ← hcω, htω, matVec_smul]
  have hzero : matVec (H l ω)ᴴ (v_l ω) = 0 := by
    dsimp only [v_l]
    rw [prefixLeftProd_succ (P_mat ω) l.isLt, ← matVec_mul, ← Matrix.mul_assoc,
      show (H l ω)ᴴ * P_mat ω l = 0 from conjTranspose_mul_rayleighProjOrthoMat hpd,
      Matrix.zero_mul, matVec_zero_left]
  rw [hzero, smul_zero, sub_zero]

end StationarityResidualSequentialZF

/-! ### 6. Lemma 3 (`lem:bound_high_SNR`) and Asymptotic Equality -/

section Lemma3BoundHighSNR

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}

/-- Lemma 3 (`lem:bound_high_SNR`, `eq:bound_high_SNR`):
Under standard i.i.d. `CN(0, 1)` Rayleigh fading with `0 < N < K` and unidirectional CSIT sharing,
for every `P > 0` and every optimal TMMSE precoder `t_star`,
`MSE_k(t_star) ≥ (1 - N / K)^L`, the sequential ZF suboptimality gap is bounded by
`P⁻¹ ∑_l 𝔼[‖t_{l, k}‖^2]`, `R_k = -log₂(MSE_k(t_star)) ≤ L log₂(K / (K - N))`, and equality is
attained asymptotically as `P → ∞` by both `sequentialZFPrecoder` and any optimal family. -/
theorem bound_high_SNR {μ : Measure Ω} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hN : 0 < N) (hNK : N < K) (k : Fin K) :
    (∀ {P : ℝ}, 0 < P → ∀ {t_star : Fin L → Ω → EuclideanSpace ℂ (Fin N)},
        IsTeamOptimal μ (unidirectionalCSIT H) (unitWeights K) H P k t_star →
        (1 - (N : ℝ) / (K : ℝ)) ^ L ≤ mseObjective μ (unitWeights K) H P k t_star ∧
          mseObjective μ (unitWeights K) H P k (sequentialZFPrecoder H k) -
              mseObjective μ (unitWeights K) H P k t_star ≤
            P⁻¹ * ∑ l : Fin L, ∫ ω, ‖sequentialZFPrecoder H k l ω‖ ^ 2 ∂μ ∧
          -Real.logb 2 (mseObjective μ (unitWeights K) H P k t_star) ≤
            (L : ℝ) * Real.logb 2 ((K : ℝ) / ((K - N : ℕ) : ℝ))) ∧
      Tendsto (fun P ↦ -Real.logb 2
          (mseObjective μ (unitWeights K) H P k (sequentialZFPrecoder H k)))
        atTop (𝓝 ((L : ℝ) * Real.logb 2 ((K : ℝ) / ((K - N : ℕ) : ℝ)))) ∧
      (∀ t_star : ℝ → Fin L → Ω → EuclideanSpace ℂ (Fin N),
        (∀ P, 0 < P → IsTeamOptimal μ (unidirectionalCSIT H) (unitWeights K) H P k (t_star P)) →
        Tendsto (fun P ↦ -Real.logb 2 (mseObjective μ (unitWeights K) H P k (t_star P)))
          atTop (𝓝 ((L : ℝ) * Real.logb 2 ((K : ℝ) / ((K - N : ℕ) : ℝ))))) ∧
      (∃ t_star : ℝ → Fin L → Ω → EuclideanSpace ℂ (Fin N),
        ∀ P, 0 < P → IsTeamOptimal μ (unidirectionalCSIT H) (unitWeights K) H P k (t_star P)) := by
  have _ := isProbabilityMeasure_of_hasStandardRayleighLaw hH
  have hH_meas := measurable_of_hasStandardRayleighLaw hH
  let S := unidirectionalCSIT H
  let hS := measurable_unidirectionalCSIT hH_meas
  let t := sequentialZFPrecoder H k
  have ht := isTeamPrecoder_sequentialZFPrecoder hH hN hNK k
  have hL2 := hasBlockGramL2_sequentialZFPrecoder hH hN hNK k
  have hfin : ∀ {P : ℝ}, 0 < P → HasFiniteMSE μ (unitWeights K) H P k t := fun {P} hP ↦
    hasFiniteMSE_of_hasBlockGramL2 hS hH_meas hP k ht hL2
  let α : ℝ := 1 - (N : ℝ) / (K : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKN_pos : (0 : ℝ) < ((K - N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_eq : α = ((K - N : ℕ) : ℝ) / (K : ℝ) := by
    simp only [α]; rw [Nat.cast_sub hNK.le]; field_simp [hK_pos.ne']
  have hαL_pos : 0 < α ^ L := pow_pos (by rw [hα_eq]; exact div_pos hKN_pos hK_pos) L
  have hlog_limit : -Real.logb 2 (α ^ L) = (L : ℝ) * Real.logb 2 ((K : ℝ) / ((K - N : ℕ) : ℝ)) := by
    have hinv : α = ((K : ℝ) / ((K - N : ℕ) : ℝ))⁻¹ := by rw [hα_eq, inv_div]
    rw [Real.logb_pow, hinv, Real.logb_inv]; ring
  let C : ℝ := ∑ l : Fin L, ((N : ℝ) / ((K : ℝ) * ((K - N : ℕ) : ℝ))) * α ^ l.1
  have hfinite_P : ∀ {P : ℝ}, 0 < P → ∀ {t_star},
      IsTeamOptimal μ S (unitWeights K) H P k t_star →
      α ^ L ≤ mseObjective μ (unitWeights K) H P k t_star ∧
        mseObjective μ (unitWeights K) H P k t - mseObjective μ (unitWeights K) H P k t_star ≤
          P⁻¹ * ∑ l : Fin L, ∫ ω, ‖t l ω‖ ^ 2 ∂μ ∧
        -Real.logb 2 (mseObjective μ (unitWeights K) H P k t_star) ≤
          (L : ℝ) * Real.logb 2 ((K : ℝ) / ((K - N : ℕ) : ℝ)) := by
    intro P hP t_star ht_star
    have hQ := hasFiniteGramSecondMoment_of_hasStandardRayleighLaw hH hP
    have hsub := suboptimality_bound hS hQ hP ht_star ht hL2
    have hres_sq : ∀ l : Fin L,
        ∫ ω, ‖stationarityResidual μ S H P k t l ω‖ ^ 2 ∂μ =
          (P⁻¹) ^ 2 * ∫ ω, ‖t l ω‖ ^ 2 ∂μ := fun l ↦ by
      have hae := stationarityResidual_sequentialZFPrecoder_ae hH hN hNK hP k l
      calc ∫ ω, ‖stationarityResidual μ S H P k t l ω‖ ^ 2 ∂μ
          = ∫ ω, ‖((P⁻¹ : ℝ) : ℂ) • t l ω‖ ^ 2 ∂μ := integral_congr_ae
            (hae.mono fun ω hω ↦ by dsimp only [S, t] at hω ⊢; rw [hω])
        _ = ∫ ω, (P⁻¹) ^ 2 * ‖t l ω‖ ^ 2 ∂μ := integral_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hP.le), mul_pow])
        _ = (P⁻¹) ^ 2 * ∫ ω, ‖t l ω‖ ^ 2 ∂μ := integral_const_mul _ _
    have hgap_bound : mseObjective μ (unitWeights K) H P k t -
        mseObjective μ (unitWeights K) H P k t_star ≤
        P⁻¹ * ∑ l : Fin L, ∫ ω, ‖t l ω‖ ^ 2 ∂μ := by
      have h1 : mseObjective μ (unitWeights K) H P k t -
          mseObjective μ (unitWeights K) H P k t_star ≤
          P * ∑ l : Fin L, ∫ ω, ‖stationarityResidual μ S H P k t l ω‖ ^ 2 ∂μ :=
        hsub.1.trans hsub.2
      simp_rw [hres_sq, ← Finset.mul_sum] at h1
      have hP_cancel : P * ((P⁻¹) ^ 2 * ∑ l : Fin L, ∫ ω, ‖t l ω‖ ^ 2 ∂μ) =
          P⁻¹ * ∑ l : Fin L, ∫ ω, ‖t l ω‖ ^ 2 ∂μ := by field_simp [hP.ne']
      linarith
    have hmse_t : mseObjective μ (unitWeights K) H P k t =
        α ^ L + P⁻¹ * ∑ l : Fin L, ∫ ω, ‖t l ω‖ ^ 2 ∂μ := by
      rw [mseObjective_sequentialZFPrecoder hH hN hNK hP k]
      congr 2
      exact Finset.sum_congr rfl fun l _ ↦
        (integral_sq_norm_sequentialZFPrecoder hH hN hNK k l).symm
    have hlb : α ^ L ≤ mseObjective μ (unitWeights K) H P k t_star := by linarith
    have hrate : -Real.logb 2 (mseObjective μ (unitWeights K) H P k t_star) ≤
        (L : ℝ) * Real.logb 2 ((K : ℝ) / ((K - N : ℕ) : ℝ)) := by
      rw [← hlog_limit, neg_le_neg_iff]
      exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hαL_pos hlb
    exact ⟨hlb, hgap_bound, hrate⟩
  have htend_seq_mse :
      Tendsto (fun P ↦ mseObjective μ (unitWeights K) H P k t) atTop (𝓝 (α ^ L)) := by
    have hC_lim : Tendsto (fun P : ℝ ↦ α ^ L + P⁻¹ * C) atTop (𝓝 (α ^ L)) := by
      simpa only [zero_mul, add_zero] using
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const C)
    refine hC_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    exact (mseObjective_sequentialZFPrecoder hH hN hNK hP k).symm
  have hcont_log : ContinuousAt (fun x : ℝ ↦ -Real.logb 2 x) (α ^ L) :=
    (Real.continuousAt_logb hαL_pos.ne').neg
  have htend_seq :
      Tendsto (fun P ↦ -Real.logb 2 (mseObjective μ (unitWeights K) H P k t))
        atTop (𝓝 ((L : ℝ) * Real.logb 2 ((K : ℝ) / ((K - N : ℕ) : ℝ)))) := by
    rw [← hlog_limit]
    exact hcont_log.tendsto.comp htend_seq_mse
  refine ⟨hfinite_P, htend_seq, fun t_star ht_star ↦ ?_, ?_⟩
  · have htend_opt_mse :
        Tendsto (fun P ↦ mseObjective μ (unitWeights K) H P k (t_star P)) atTop (𝓝 (α ^ L)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_seq_mse ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
        exact (hfinite_P hP (ht_star P hP)).1
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
        have hopt := ht_star P hP
        rw [isTeamOptimal_def] at hopt
        rw [mseObjective_def, mseObjective_def]
        exact ENNReal.toReal_mono (hasFiniteMSE_def μ _ H P k t ▸ hfin hP).ne (hopt.2.2 t ht)
    rw [← hlog_limit]
    exact hcont_log.tendsto.comp htend_opt_mse
  · have hex : ∀ P : ℝ, ∃ v : Fin L → Ω → EuclideanSpace ℂ (Fin N),
        0 < P → IsTeamOptimal μ S (unitWeights K) H P k v := fun P ↦ by
      by_cases hP : 0 < P
      · obtain ⟨v, hv⟩ := exists_isTeamOptimal (μ := μ) hS hH_meas hP k
        exact ⟨v, fun _ ↦ hv⟩
      · exact ⟨0, fun h ↦ absurd h hP⟩
    choose t_star ht_star using hex
    exact ⟨t_star, ht_star⟩

/-- Corollary of `bound_high_SNR` specialized to `teamOptMSE` and `teamOptRate`. -/
theorem bound_high_SNR_teamOptMSE {μ : Measure Ω} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hN : 0 < N) (hNK : N < K) (k : Fin K) :
    (∀ {P : ℝ}, 0 < P →
        (1 - (N : ℝ) / (K : ℝ)) ^ L ≤ teamOptMSE μ (unidirectionalCSIT H) (unitWeights K) H P k ∧
          teamOptRate μ (unidirectionalCSIT H) (unitWeights K) H P k ≤
            (L : ℝ) * Real.logb 2 ((K : ℝ) / ((K - N : ℕ) : ℝ))) ∧
      Tendsto (fun P ↦ teamOptRate μ (unidirectionalCSIT H) (unitWeights K) H P k)
        atTop (𝓝 ((L : ℝ) * Real.logb 2 ((K : ℝ) / ((K - N : ℕ) : ℝ)))) := by
  have _ := isProbabilityMeasure_of_hasStandardRayleighLaw hH
  have hH_meas := measurable_of_hasStandardRayleighLaw hH
  have hS := measurable_unidirectionalCSIT hH_meas
  have hmain := bound_high_SNR hH hN hNK k
  refine ⟨fun {P} hP ↦ ?_, ?_⟩
  · have hopt := teamOptPrecoder_isTeamOptimal (μ := μ) hS (unitWeights K) hH_meas hP k
    have h1 := hmain.1 hP hopt
    rw [← teamOptMSE_def, ← teamOptRate_def] at h1
    exact ⟨h1.1, h1.2.2⟩
  · refine (hmain.2.2.1 (fun P ↦ teamOptPrecoder μ (unidirectionalCSIT H) (unitWeights K) H P k)
      fun P hP ↦ teamOptPrecoder_isTeamOptimal hS (unitWeights K) hH_meas hP k).congr ?_
    intro P
    rw [teamOptRate_def, teamOptMSE_def]

end Lemma3BoundHighSNR

/-! ### 7. Joint Non-Vacuity Witness on a Standard Complex Gaussian Channel -/

section NonVacuity

/-- Joint non-vacuity of `HasStandardRayleighLaw`, `0 < N < K`,
`sgdPrecoder_eq_sequentialZFPrecoder`, and `bound_high_SNR` on a genuine `L = 2, K = 2, N = 1`
i.i.d. `CN(0, 1)` fading channel. -/
theorem bound_high_SNR_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (H : Fin 2 → Ω → Matrix (Fin 2) (Fin 1) ℂ),
      HasStandardRayleighLaw μ H ∧
      (∀ k l, ∀ᵐ ω ∂μ,
        sgdPrecoder H (fun j ω' ↦ (∑ r : Fin 2, ‖H j ω' r 0‖ ^ 2)⁻¹) k l ω =
          sequentialZFPrecoder H k l ω) ∧
      (∀ (k : Fin 2) {P : ℝ}, 0 < P → ∀ {t_star},
        IsTeamOptimal μ (unidirectionalCSIT H) (unitWeights 2) H P k t_star →
        (1 - (1 : ℝ) / (2 : ℝ)) ^ 2 ≤ mseObjective μ (unitWeights 2) H P k t_star ∧
          -Real.logb 2 (mseObjective μ (unitWeights 2) H P k t_star) ≤
            (2 : ℝ) * Real.logb 2 ((2 : ℝ) / ((2 - 1 : ℕ) : ℝ))) ∧
      (∀ (k : Fin 2),
        Tendsto (fun P ↦ -Real.logb 2
            (mseObjective μ (unitWeights 2) H P k (sequentialZFPrecoder H k)))
          atTop (𝓝 ((2 : ℝ) * Real.logb 2 ((2 : ℝ) / ((2 - 1 : ℕ) : ℝ)))) ∧
        Tendsto (fun P ↦ teamOptRate μ (unidirectionalCSIT H) (unitWeights 2) H P k)
          atTop (𝓝 ((2 : ℝ) * Real.logb 2 ((2 : ℝ) / ((2 - 1 : ℕ) : ℝ))))) := by
  let Ω := Fin 2 × Fin 2 × Fin 1 → ℂ
  let μ : Measure Ω := properComplexGaussianMeasure 0 1
  let H : Fin 2 → Ω → Matrix (Fin 2) (Fin 1) ℂ := fun l ω ↦ Matrix.of fun k n ↦ ω (l, k, n)
  have hH_meas : ∀ l, Measurable (H l) := fun l ↦
    Matrix.measurable_iff.mpr fun k n ↦ measurable_pi_apply (l, k, n)
  have hlaw : HasLaw (fun ω (p : Fin 2 × Fin 2 × Fin 1) ↦ H p.1 ω p.2.1 p.2.2) μ μ := by
    change HasLaw id μ μ
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hH : HasStandardRayleighLaw μ H := (hasStandardRayleighLaw_def μ H).mpr ⟨hH_meas, hlaw⟩
  have _ := isProbabilityMeasure_of_hasStandardRayleighLaw hH
  refine ⟨Ω, inferInstance, μ, inferInstance, H, hH, ?_, ?_, ?_⟩
  · intro k l
    have hae : ∀ᵐ ω ∂μ, ∀ j : Fin 2, ((H j ω)ᴴ * H j ω).PosDef :=
      ae_all_iff.mpr fun j ↦ ae_posDef_conjTranspose_mul_self_of_lt hH (by norm_num) j
    filter_upwards [hae] with ω hpd
    exact sgdPrecoder_eq_sequentialZFPrecoder H (fun j ω' ↦ (∑ r : Fin 2, ‖H j ω' r 0‖ ^ 2)⁻¹)
      k ω (fun _ ↦ rfl) hpd l
  · intro k P hP t_star ht_star
    have hb := (bound_high_SNR hH zero_lt_one (by norm_num) k).1 hP ht_star
    exact ⟨by simpa using hb.1, by simpa using hb.2.2⟩
  · intro k
    exact ⟨by simpa using (bound_high_SNR hH zero_lt_one (by norm_num) k).2.1,
      by simpa using (bound_high_SNR_teamOptMSE hH zero_lt_one (by norm_num) k).2⟩

end NonVacuity

end Papers.arxiv_2104_15027
