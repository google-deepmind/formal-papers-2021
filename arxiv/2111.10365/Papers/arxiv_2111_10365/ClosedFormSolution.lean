module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Qua Nguyen, Taejoon Kim, "Joint Delay
   and Phase Precoding Under True-Time Delay Constraints for THz Massive MIMO", arXiv:2111.10365
   (v1), https://arxiv.org/abs/2111.10365. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10365.PhaseReduction
public import PaperLib.LinearAlgebra.Matrix.BlockBorder
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
# Closed-Form Joint Delay-Phase Solution and KKT Analysis

This module formalizes the block-bordered structure, positive definiteness, explicit inverse,
and closed-form KKT solution of the decoupled per-TTD linearly constrained quadratic program
(10), together with global optimality and uniqueness in (8) and (9), from Section V and
Appendix B of Dang Qua Nguyen and Taejoon Kim, *Joint Delay and Phase Precoding Under True-Time
Delay Constraints for THz Massive MIMO* (`arXiv:2111.10365v4`), under standard Lean axioms.

## Main declarations

* `etaParam`, `etaParam_nonneg`, `etaParam_pos_iff`, `etaParam_pos`: frequency-spread Schur
  parameter $\eta = \frac{N B^2 (K^2 - 1)}{12 K^2 f_c^2}$.
* `hessianMat_submatrix_finSumUnitEquiv`, `schurComplementScalar_hessianMat`,
  `hessianMat_posDef_iff`, `hessianMat_posDef`: exact block-bordered representation of
  `hessianMat`, its scalar Schur complement, and sharp positive definiteness criteria.
* `hessianMatInv`, `hessianMat_inv_eq`,
  `unitLastVec_dotProduct_hessianMat_inv_mulVec_unitLastVec`, `linearTermVec_castSucc`,
  `linearTermVec_last`, `sum_pathPhaseCoeff`,
  `unitLastVec_dotProduct_hessianMat_inv_mulVec_linearTermVec`: closed-form inverse of
  `hessianMat`, closed form of `linearTermVec`, and identities (15a)--(15b).
* `appendixB_kkt_multiplier_factor_discrepancy`: explicit witness showing the factor-of-2
  discrepancy between the KKT stationarity equation (17) and the unscaled multiplier/solution
  expressions in (18).
* `optPSPhase`, `optTTDDelay`, `optNormDelay`, `optCompositeVec`, `optKKTMultiplier`: closed-form
  optimal phase shifts (11), TTD delays (12), normalized delays, composite vectors, and exact
  dual KKT multipliers (valid for all $K > 0$, $N > 0$, $f_c > 0$, $\psi_c \ge 0$, $t_{\max} \ge 0$,
  including $K = 1$ or $B = 0$).
* `isQPKKT_optCompositeVec`, `isQPPrimalOpt_optCompositeVec`,
  `eq_optCompositeVec_of_isQPPrimalOpt`, `isMinOn_matrixPhaseObj_opt`,
  `eq_opt_of_isMinOn_matrixPhaseObj`, `isMinOn_phaseQuadObj_opt`,
  `eq_opt_of_isMinOn_phaseQuadObj`: global optimality and uniqueness across (10), (9), and (8).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.10365v4`):
* Appendix B:
  `etaParam`, `hessianMat_submatrix_finSumUnitEquiv`, `schurComplementScalar_hessianMat`,
  `hessianMat_posDef_iff`, `hessianMatInv`, `hessianMat_inv_eq`,
  `unitLastVec_dotProduct_hessianMat_inv_mulVec_unitLastVec`, `linearTermVec_castSucc`,
  `linearTermVec_last`, `sum_pathPhaseCoeff`,
  `unitLastVec_dotProduct_hessianMat_inv_mulVec_linearTermVec`.
* Appendix B:
  `appendixB_kkt_multiplier_factor_discrepancy`, `optKKTMultiplier`, `isQPKKT_optCompositeVec`.
* Section V:
  `optPSPhase`, `optTTDDelay`, `optNormDelay`, `optCompositeVec`, `optNormDelay_eq_ite`,
  `optTTDDelay_mem_Icc`, `optPSPhase_eq_div_threshold`, `optTTDDelay_eq_div_threshold`,
  `isQPPrimalOpt_optCompositeVec`, `eq_optCompositeVec_of_isQPPrimalOpt`,
  `isMinOn_matrixPhaseObj_opt`, `eq_opt_of_isMinOn_matrixPhaseObj`,
  `isMinOn_phaseQuadObj_opt`, `eq_opt_of_isMinOn_phaseQuadObj`.

## Formalization Notes

* In Appendix B of `arXiv:2111.10365v4`,
  stationarity (17) states $2 \mathbf{C}\mathbf{a}_m^{(l)} - 2\mathbf{d}_m^{(l)} +
  \lambda_1 \mathbf{e}_{N+1} - \lambda_2 \mathbf{e}_{N+1} = 0$, which for
  $\lambda_1 > 0, \lambda_2 = 0$ yields $\mathbf{a}_m^{(l)} = \mathbf{C}^{-1}(\mathbf{d}_m^{(l)} -
  \frac{\lambda_1}{2}\mathbf{e}_{N+1})$ and $\lambda_1 = 2 \frac{\mathbf{e}_{N+1}^T
  \mathbf{C}^{-1}\mathbf{d}_m^{(l)} - \vartheta_{\max}}{\mathbf{e}_{N+1}^T \mathbf{C}^{-1}
  \mathbf{e}_{N+1}}$. The intermediate line and (18) omit both the $1/2$ factor in
  $\mathbf{a}_m^{(l)}$ and the factor $2$ in $\lambda_1$ (as well as writing
  $\mathbf{b}_m^{(l)}$ for $\mathbf{d}_m^{(l)}$). Although the two omitted factors cancel in the
  primal formula $\mathbf{a}_m^{(l)\star}$ (so (11)--(12) remain valid), pairing
  $\mathbf{a}_{\mathrm{unscaled}}$ with the unscaled multiplier $\lambda_{\mathrm{paper}}$
  violates KKT stationarity (17), while applying (17) with $\lambda_{\mathrm{paper}}$ violates
  primal feasibility (`appendixB_kkt_multiplier_factor_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2111_10365

open PaperLib
open scoped Matrix

/-! ### Block-Border Structure, Positive Definiteness, Inverse, and Schur Identities -/

section BlockBorderAndHessian

/-- Frequency-spread Schur complement parameter
$\eta = \frac{N B^2 (K^2 - 1)}{12 K^2 f_c^2}$ of the decoupled LCQP Hessian. -/
noncomputable def etaParam (fc B : ℝ) (K N : ℕ) : ℝ :=
  (N : ℝ) * B ^ 2 * ((K : ℝ) ^ 2 - 1) / (12 * (K : ℝ) ^ 2 * fc ^ 2)

/-- Definitional unfolding lemma for `etaParam`. -/
theorem etaParam_def (fc B : ℝ) (K N : ℕ) :
    etaParam fc B K N =
      (N : ℝ) * B ^ 2 * ((K : ℝ) ^ 2 - 1) / (12 * (K : ℝ) ^ 2 * fc ^ 2) :=
  rfl

/-- `etaParam fc B K N` is always non-negative. -/
theorem etaParam_nonneg (fc B : ℝ) (K N : ℕ) : 0 ≤ etaParam fc B K N := by
  rw [etaParam_def]
  rcases K with _ | K
  · simp
  · have hK1 : (1 : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast Nat.succ_pos K
    have hKsq : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hnum : 0 ≤ (N : ℝ) * B ^ 2 * (((K + 1 : ℕ) : ℝ) ^ 2 - 1) := by positivity
    have hden : 0 ≤ 12 * ((K + 1 : ℕ) : ℝ) ^ 2 * fc ^ 2 := by positivity
    exact div_nonneg hnum hden

/-- When `0 < K`, `fc ≠ 0`, and `0 < N`, `etaParam fc B K N` is strictly positive iff `B ≠ 0`
and `1 < K`. -/
theorem etaParam_pos_iff {fc : ℝ} (B : ℝ) {K N : ℕ} (hK : 0 < K) (hfc : fc ≠ 0) (hN : 0 < N) :
    0 < etaParam fc B K N ↔ B ≠ 0 ∧ 1 < K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden : 0 < 12 * (K : ℝ) ^ 2 * fc ^ 2 := by positivity
  rw [etaParam_def, div_pos_iff_of_pos_right hden]
  constructor
  · intro hnum
    have hB : B ≠ 0 := by
      intro hB0
      rw [hB0] at hnum
      simp at hnum
    have hKgt : 1 < K := by
      by_contra hle
      have hKeq : K = 1 := by omega
      rw [hKeq] at hnum
      simp at hnum
    exact ⟨hB, hKgt⟩
  · rintro ⟨hB, hKgt⟩
    have hK1 : (1 : ℝ) < K := by exact_mod_cast hKgt
    have hKsq : 0 < (K : ℝ) ^ 2 - 1 := by nlinarith
    have hBsq : 0 < B ^ 2 := sq_pos_of_ne_zero hB
    positivity

/-- Positivity of `etaParam` when `2 ≤ K`, `0 < N`, `fc ≠ 0`, and `B ≠ 0`. -/
theorem etaParam_pos {fc B : ℝ} {K N : ℕ} (hK : 2 ≤ K) (hN : 0 < N) (hfc : fc ≠ 0)
    (hB : B ≠ 0) :
    0 < etaParam fc B K N :=
  (etaParam_pos_iff B (by omega) hfc hN).mpr ⟨hB, by omega⟩

/-- Top-left `Fin N × Fin N` entry of `hessianMat fc B K N` equals the identity entry when
`0 < K`. -/
theorem hessianMat_castSucc_castSucc (fc B : ℝ) {K N : ℕ} (hK : 0 < K) (i j : Fin N) :
    hessianMat fc B K N i.castSucc j.castSucc = if i = j then 1 else 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [hessianMat_apply]
  have hterm : ∀ k : Fin K,
      ((subcarrierDesignMat fc B K N k)ᵀ * subcarrierDesignMat fc B K N k)
          i.castSucc j.castSucc =
        if i = j then 1 else 0 := by
    intro k
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, subcarrierDesignMat_apply_castSucc]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hri : r = i
      · subst hri
        simp [hij]
      · simp [hri]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Right border entry `(i.castSucc, Fin.last N)` of `hessianMat fc B K N` equals `-1` when
`0 < K` and `fc ≠ 0`. -/
theorem hessianMat_castSucc_last {fc : ℝ} (B : ℝ) {K N : ℕ} (hK : 0 < K) (hfc : fc ≠ 0)
    (i : Fin N) :
    hessianMat fc B K N i.castSucc (Fin.last N) = -1 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [hessianMat_apply]
  have hterm : ∀ k : Fin K,
      ((subcarrierDesignMat fc B K N k)ᵀ * subcarrierDesignMat fc B K N k)
          i.castSucc (Fin.last N) =
        -subcarrierRatio fc B K k := by
    intro k
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, subcarrierDesignMat_apply_castSucc,
      subcarrierDesignMat_apply_last, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp_rw [hterm, Finset.sum_neg_distrib, sum_subcarrierRatio B hK hfc]
  field_simp

/-- Bottom border entry `(Fin.last N, j.castSucc)` of `hessianMat fc B K N` equals `-1` when
`0 < K` and `fc ≠ 0`. -/
theorem hessianMat_last_castSucc {fc : ℝ} (B : ℝ) {K N : ℕ} (hK : 0 < K) (hfc : fc ≠ 0)
    (j : Fin N) :
    hessianMat fc B K N (Fin.last N) j.castSucc = -1 := by
  have hsymm := (hessianMat_isSymm fc B K N).apply (Fin.last N) j.castSucc
  rw [← hsymm]
  exact hessianMat_castSucc_last B hK hfc j

/-- Bottom-right corner entry `(Fin.last N, Fin.last N)` of `hessianMat fc B K N` equals
`(N : ℝ) + etaParam fc B K N` when `0 < K` and `fc ≠ 0`. -/
theorem hessianMat_last_last {fc : ℝ} (B : ℝ) {K N : ℕ} (hK : 0 < K) (hfc : fc ≠ 0) :
    hessianMat fc B K N (Fin.last N) (Fin.last N) = (N : ℝ) + etaParam fc B K N := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [hessianMat_apply]
  have hterm : ∀ k : Fin K,
      ((subcarrierDesignMat fc B K N k)ᵀ * subcarrierDesignMat fc B K N k)
          (Fin.last N) (Fin.last N) =
        (N : ℝ) * (subcarrierRatio fc B K k) ^ 2 := by
    intro k
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, subcarrierDesignMat_apply_last, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_subcarrierRatio_sq B hK hfc, etaParam_def]
  field_simp

/-- Reindexing `hessianMat fc B K N` by `TauCeti.finSumUnitEquiv N` exhibits its exact
block-bordered form `Matrix.blockBorder 1 (fun _ ↦ -1) ((N : ℝ) + etaParam fc B K N)` when
`0 < K` and `fc ≠ 0`. -/
theorem hessianMat_submatrix_finSumUnitEquiv {fc : ℝ} (B : ℝ) {K N : ℕ} (hK : 0 < K)
    (hfc : fc ≠ 0) :
    (hessianMat fc B K N).submatrix (TauCeti.finSumUnitEquiv N) (TauCeti.finSumUnitEquiv N) =
      Matrix.blockBorder (1 : Matrix (Fin N) (Fin N) ℝ) (fun _ ↦ -1)
        ((N : ℝ) + etaParam fc B K N) := by
  ext (i | _) (j | _)
  · simpa [Matrix.one_apply] using hessianMat_castSucc_castSucc fc B hK i j
  · simpa using hessianMat_castSucc_last B hK hfc i
  · simpa using hessianMat_last_castSucc B hK hfc j
  · simpa using hessianMat_last_last B hK hfc

/-- Action of `hessianMat fc B K N` on a vector at leading index `n.castSucc` when `0 < K` and
`fc ≠ 0`. -/
theorem hessianMat_mulVec_castSucc {fc : ℝ} (B : ℝ) {K N : ℕ} (hK : 0 < K) (hfc : fc ≠ 0)
    (a : Fin (N + 1) → ℝ) (n : Fin N) :
    (hessianMat fc B K N *ᵥ a) n.castSucc = a n.castSucc - a (Fin.last N) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp_rw [hessianMat_castSucc_castSucc fc B hK n, hessianMat_castSucc_last B hK hfc n]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Action of `hessianMat fc B K N` on a vector at last index `Fin.last N` when `0 < K` and
`fc ≠ 0`. -/
theorem hessianMat_mulVec_last {fc : ℝ} (B : ℝ) {K N : ℕ} (hK : 0 < K) (hfc : fc ≠ 0)
    (a : Fin (N + 1) → ℝ) :
    (hessianMat fc B K N *ᵥ a) (Fin.last N) =
      -(∑ n : Fin N, a n.castSucc) + ((N : ℝ) + etaParam fc B K N) * a (Fin.last N) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp_rw [hessianMat_last_castSucc B hK hfc, hessianMat_last_last B hK hfc, neg_one_mul,
    Finset.sum_neg_distrib]

/-- The scalar Schur complement of the `Fin N × Fin N` identity block inside the block-bordered
form of `hessianMat fc B K N` equals `etaParam fc B K N`. -/
theorem schurComplementScalar_hessianMat (fc B : ℝ) (K N : ℕ) :
    Matrix.schurComplementScalar (1 : Matrix (Fin N) (Fin N) ℝ) (fun _ ↦ -1)
        ((N : ℝ) + etaParam fc B K N) =
      etaParam fc B K N := by
  rw [Matrix.schurComplementScalar_def, inv_one, Matrix.one_mulVec]
  simp only [dotProduct, mul_neg, mul_one, neg_neg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

private lemma posDef_submatrix_equiv_iff {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    (M : Matrix n n R) (e : m ≃ n) :
    (M.submatrix e e).PosDef ↔ M.PosDef := by
  constructor
  · intro h
    have h' := h.submatrix e.symm.injective
    have he : e ∘ e.symm = id := funext e.apply_symm_apply
    rwa [Matrix.submatrix_submatrix, he, Matrix.submatrix_id_id] at h'
  · intro h
    exact h.submatrix e.injective

/-- Positive definiteness criterion for `hessianMat`: when `0 < K` and `fc ≠ 0`,
`(hessianMat fc B K N).PosDef ↔ 0 < etaParam fc B K N`. -/
theorem hessianMat_posDef_iff {fc : ℝ} (B : ℝ) {K N : ℕ} (hK : 0 < K) (hfc : fc ≠ 0) :
    (hessianMat fc B K N).PosDef ↔ 0 < etaParam fc B K N := by
  rw [← posDef_submatrix_equiv_iff (hessianMat fc B K N) (TauCeti.finSumUnitEquiv N),
    hessianMat_submatrix_finSumUnitEquiv B hK hfc, Matrix.posDef_blockBorder_iff,
    schurComplementScalar_hessianMat]
  exact and_iff_right Matrix.PosDef.one

/-- `hessianMat fc B K N` is positive definite whenever `0 < N`, `B ≠ 0`, `2 ≤ K`, and
`fc ≠ 0`. -/
theorem hessianMat_posDef {fc B : ℝ} {K N : ℕ} (hN : 0 < N) (hB : B ≠ 0) (hK : 2 ≤ K)
    (hfc : fc ≠ 0) :
    (hessianMat fc B K N).PosDef :=
  (hessianMat_posDef_iff B (by omega) hfc).mpr (etaParam_pos hK hN hfc hB)

/-- Explicit closed-form inverse matrix of `hessianMat fc B K N` when `etaParam fc B K N ≠ 0`. -/
noncomputable def hessianMatInv (fc B : ℝ) (K N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (Matrix.blockBorder
      ((1 : Matrix (Fin N) (Fin N) ℝ) + (etaParam fc B K N)⁻¹ • Matrix.of fun _ _ ↦ 1)
      (fun _ ↦ (etaParam fc B K N)⁻¹) (etaParam fc B K N)⁻¹).submatrix
    (TauCeti.finSumUnitEquiv N).symm (TauCeti.finSumUnitEquiv N).symm

/-- Definitional unfolding lemma for `hessianMatInv`. -/
theorem hessianMatInv_def (fc B : ℝ) (K N : ℕ) :
    hessianMatInv fc B K N =
      (Matrix.blockBorder
          ((1 : Matrix (Fin N) (Fin N) ℝ) + (etaParam fc B K N)⁻¹ • Matrix.of fun _ _ ↦ 1)
          (fun _ ↦ (etaParam fc B K N)⁻¹) (etaParam fc B K N)⁻¹).submatrix
        (TauCeti.finSumUnitEquiv N).symm (TauCeti.finSumUnitEquiv N).symm :=
  rfl

/-- Entrywise evaluation of `hessianMatInv`. -/
@[simp]
theorem hessianMatInv_apply (fc B : ℝ) (K N : ℕ) (r s : Fin (N + 1)) :
    hessianMatInv fc B K N r s =
      Matrix.blockBorder
        ((1 : Matrix (Fin N) (Fin N) ℝ) + (etaParam fc B K N)⁻¹ • Matrix.of fun _ _ ↦ 1)
        (fun _ ↦ (etaParam fc B K N)⁻¹) (etaParam fc B K N)⁻¹
        ((TauCeti.finSumUnitEquiv N).symm r) ((TauCeti.finSumUnitEquiv N).symm s) :=
  rfl

/-- Top-left `Fin N × Fin N` entry of `hessianMatInv`. -/
theorem hessianMatInv_castSucc_castSucc (fc B : ℝ) (K N : ℕ) (i j : Fin N) :
    hessianMatInv fc B K N i.castSucc j.castSucc =
      (if i = j then 1 else 0) + (etaParam fc B K N)⁻¹ := by
  simp [Matrix.one_apply]

/-- Right border entry `(i.castSucc, Fin.last N)` of `hessianMatInv`. -/
theorem hessianMatInv_castSucc_last (fc B : ℝ) (K N : ℕ) (i : Fin N) :
    hessianMatInv fc B K N i.castSucc (Fin.last N) = (etaParam fc B K N)⁻¹ := by
  simp

/-- Bottom border entry `(Fin.last N, j.castSucc)` of `hessianMatInv`. -/
theorem hessianMatInv_last_castSucc (fc B : ℝ) (K N : ℕ) (j : Fin N) :
    hessianMatInv fc B K N (Fin.last N) j.castSucc = (etaParam fc B K N)⁻¹ := by
  simp

/-- Bottom-right corner entry `(Fin.last N, Fin.last N)` of `hessianMatInv`. -/
theorem hessianMatInv_last_last (fc B : ℝ) (K N : ℕ) :
    hessianMatInv fc B K N (Fin.last N) (Fin.last N) = (etaParam fc B K N)⁻¹ := by
  simp

/-- Explicit inverse formula `(hessianMat fc B K N)⁻¹ = hessianMatInv fc B K N` when `0 < K`,
`fc ≠ 0`, and `etaParam fc B K N ≠ 0`. -/
theorem hessianMat_inv_eq {fc : ℝ} (B : ℝ) {K N : ℕ} (hK : 0 < K) (hfc : fc ≠ 0)
    (heta : etaParam fc B K N ≠ 0) :
    (hessianMat fc B K N)⁻¹ = hessianMatInv fc B K N := by
  let e : Fin N ⊕ Unit ≃ Fin (N + 1) := TauCeti.finSumUnitEquiv N
  have hsub := congrArg (fun M : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ ↦ M⁻¹)
    (hessianMat_submatrix_finSumUnitEquiv B hK hfc)
  rw [Matrix.inv_submatrix_equiv] at hsub
  have h1symm : (1 : Matrix (Fin N) (Fin N) ℝ).IsSymm := by
    ext i j; simp [Matrix.one_apply, eq_comm]
  have h1det : IsUnit (1 : Matrix (Fin N) (Fin N) ℝ).det := by simp
  have hschur : Matrix.schurComplementScalar (1 : Matrix (Fin N) (Fin N) ℝ) (fun _ ↦ -1)
      ((N : ℝ) + etaParam fc B K N) ≠ 0 := by
    rw [schurComplementScalar_hessianMat]
    exact heta
  rw [Matrix.inv_blockBorder_of_isSymm h1symm h1det (fun _ ↦ -1) hschur,
    schurComplementScalar_hessianMat, inv_one, Matrix.one_mulVec] at hsub
  have hvec : Matrix.vecMulVec (fun _ : Fin N ↦ (-1 : ℝ)) (fun _ : Fin N ↦ (-1 : ℝ)) =
      Matrix.of fun _ _ ↦ 1 := by
    ext i j
    rw [Matrix.vecMulVec_apply, Matrix.of_apply]
    ring
  have hneg : -((etaParam fc B K N)⁻¹ • (fun _ : Fin N ↦ (-1 : ℝ))) =
      fun _ : Fin N ↦ (etaParam fc B K N)⁻¹ := by
    ext i
    simp
  rw [hvec, hneg] at hsub
  have hre := congrArg (fun M ↦ M.submatrix e.symm e.symm) hsub
  have he : e ∘ e.symm = id := funext e.apply_symm_apply
  rw [Matrix.submatrix_submatrix, he, Matrix.submatrix_id_id] at hre
  exact hre

/-- Closed-form quadratic form $\mathbf{e}_{N+1}^T \mathbf{C}^{-1} \mathbf{e}_{N+1} = 1 / \eta$
when `0 < K`, `fc ≠ 0`, and `etaParam fc B K N ≠ 0`. -/
theorem unitLastVec_dotProduct_hessianMat_inv_mulVec_unitLastVec {fc : ℝ} (B : ℝ) {K N : ℕ}
    (hK : 0 < K) (hfc : fc ≠ 0) (heta : etaParam fc B K N ≠ 0) :
    unitLastVec N ⬝ᵥ ((hessianMat fc B K N)⁻¹ *ᵥ unitLastVec N) = (etaParam fc B K N)⁻¹ := by
  rw [hessianMat_inv_eq B hK hfc heta, unitLastVec_dotProduct, Matrix.mulVec,
    dotProduct_unitLastVec, hessianMatInv_last_last]

private lemma sum_fin_val_real (N : ℕ) :
    ∑ n : Fin N, (n : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

/-- Closed-form sum of `pathPhaseCoeff M N ψc m n` over `n : Fin N`:
$\sum_{n=0}^{N-1} (m N + n) \psi_c = N \frac{(2m + 1) N - 1}{2} \psi_c$. -/
theorem sum_pathPhaseCoeff (M N : ℕ) (ψc : ℝ) (m : Fin M) :
    ∑ n : Fin N, pathPhaseCoeff M N ψc m n =
      (N : ℝ) * (((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc := by
  have hterm : ∀ n : Fin N,
      pathPhaseCoeff M N ψc m n = ((m : ℝ) * N + (n : ℝ)) * ψc := fun n ↦ by
    rw [pathPhaseCoeff_def]
    push_cast
    ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_fin_val_real N]
  ring

/-- Leading entry `(n.castSucc)` of `linearTermVec fc B K M N ψc m` equals
`-pathPhaseCoeff M N ψc m n` whenever `0 < K` and `fc ≠ 0`. -/
theorem linearTermVec_castSucc {fc : ℝ} (B : ℝ) {K : ℕ} (M N : ℕ) (hK : 0 < K) (hfc : fc ≠ 0)
    (ψc : ℝ) (m : Fin M) (n : Fin N) :
    linearTermVec fc B K M N ψc m n.castSucc = -pathPhaseCoeff M N ψc m n := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [linearTermVec_apply, linearTermMat_apply]
  have hterm : ∀ k : Fin K,
      ((subcarrierDesignMat fc B K N k)ᵀ * phaseRefMat fc B K M N ψc k) n.castSucc m =
        -subcarrierRatio fc B K k * pathPhaseCoeff M N ψc m n := by
    intro k
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, subcarrierDesignMat_apply_castSucc, phaseRefMat_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, sum_subcarrierRatio B hK hfc]
  field_simp

/-- Last entry `(Fin.last N)` of `linearTermVec fc B K M N ψc m` equals
`(1 + B ^ 2 * ((K : ℝ) ^ 2 - 1) / (12 * (K : ℝ) ^ 2 * fc ^ 2)) * ∑ n, pathPhaseCoeff M N ψc m n`
whenever `0 < K` and `fc ≠ 0`. -/
theorem linearTermVec_last {fc : ℝ} (B : ℝ) {K : ℕ} (M N : ℕ) (hK : 0 < K) (hfc : fc ≠ 0)
    (ψc : ℝ) (m : Fin M) :
    linearTermVec fc B K M N ψc m (Fin.last N) =
      (1 + B ^ 2 * ((K : ℝ) ^ 2 - 1) / (12 * (K : ℝ) ^ 2 * fc ^ 2)) *
        ∑ n : Fin N, pathPhaseCoeff M N ψc m n := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [linearTermVec_apply, linearTermMat_apply]
  have hterm : ∀ k : Fin K,
      ((subcarrierDesignMat fc B K N k)ᵀ * phaseRefMat fc B K M N ψc k) (Fin.last N) m =
        (subcarrierRatio fc B K k) ^ 2 * ∑ n : Fin N, pathPhaseCoeff M N ψc m n := by
    intro k
    rw [Matrix.mul_apply]
    have hmul : ∀ n : Fin N,
        (subcarrierDesignMat fc B K N k)ᵀ (Fin.last N) n *
            phaseRefMat fc B K M N ψc k n m =
          (subcarrierRatio fc B K k) ^ 2 * pathPhaseCoeff M N ψc m n := fun n ↦ by
      simp only [Matrix.transpose_apply, subcarrierDesignMat_apply_last, phaseRefMat_apply]
      ring
    simp_rw [hmul, ← Finset.mul_sum]
  simp_rw [hterm, ← Finset.sum_mul, sum_subcarrierRatio_sq B hK hfc]
  field_simp

private lemma sum_linearTermVec_castSucc_add_last {fc : ℝ} (B : ℝ) {K : ℕ} (M N : ℕ)
    (hK : 0 < K) (hfc : fc ≠ 0) (ψc : ℝ) (m : Fin M) :
    (∑ n : Fin N, linearTermVec fc B K M N ψc m n.castSucc) +
        linearTermVec fc B K M N ψc m (Fin.last N) =
      etaParam fc B K N * (((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc := by
  simp_rw [linearTermVec_castSucc B M N hK hfc, linearTermVec_last B M N hK hfc,
    Finset.sum_neg_distrib, sum_pathPhaseCoeff, etaParam_def]
  ring

/-- Leading entry `n.castSucc` of `(hessianMat fc B K N)⁻¹ *ᵥ linearTermVec fc B K M N ψc m`
equals `((N - 2n - 1) / 2) * ψc` when `0 < K`, `fc ≠ 0`, and `etaParam fc B K N ≠ 0`. -/
theorem hessianMat_inv_mulVec_linearTermVec_castSucc {fc : ℝ} (B : ℝ) {K : ℕ} (M N : ℕ)
    (hK : 0 < K) (hfc : fc ≠ 0) (heta : etaParam fc B K N ≠ 0) (ψc : ℝ) (m : Fin M)
    (n : Fin N) :
    ((hessianMat fc B K N)⁻¹ *ᵥ linearTermVec fc B K M N ψc m) n.castSucc =
      ((N : ℝ) - 2 * (n : ℝ) - 1) / 2 * ψc := by
  rw [hessianMat_inv_eq B hK hfc heta, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp_rw [hessianMatInv_castSucc_castSucc, hessianMatInv_castSucc_last]
  have hsplit :
      (∑ j : Fin N, ((if n = j then (1 : ℝ) else 0) + (etaParam fc B K N)⁻¹) *
          linearTermVec fc B K M N ψc m j.castSucc) =
        linearTermVec fc B K M N ψc m n.castSucc +
          (etaParam fc B K N)⁻¹ * ∑ j : Fin N, linearTermVec fc B K M N ψc m j.castSucc := by
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.mul_sum]
  rw [hsplit]
  have hcombine :
      linearTermVec fc B K M N ψc m n.castSucc +
          (etaParam fc B K N)⁻¹ * ∑ j : Fin N, linearTermVec fc B K M N ψc m j.castSucc +
          (etaParam fc B K N)⁻¹ * linearTermVec fc B K M N ψc m (Fin.last N) =
        linearTermVec fc B K M N ψc m n.castSucc +
          (etaParam fc B K N)⁻¹ *
            ((∑ j : Fin N, linearTermVec fc B K M N ψc m j.castSucc) +
              linearTermVec fc B K M N ψc m (Fin.last N)) := by
    ring
  rw [hcombine, sum_linearTermVec_castSucc_add_last B M N hK hfc,
    linearTermVec_castSucc B M N hK hfc, pathPhaseCoeff_def]
  have hcancel :
      (etaParam fc B K N)⁻¹ * (etaParam fc B K N * (((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc) =
        (((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc := by
    field_simp [heta]
  rw [hcancel]
  push_cast
  ring

/-- Last entry `(Fin.last N)` of `(hessianMat fc B K N)⁻¹ *ᵥ linearTermVec fc B K M N ψc m`
equals `(((2m + 1) N - 1) / 2) * ψc` when `0 < K`, `fc ≠ 0`, and `etaParam fc B K N ≠ 0`. -/
theorem hessianMat_inv_mulVec_linearTermVec_last {fc : ℝ} (B : ℝ) {K : ℕ} (M N : ℕ)
    (hK : 0 < K) (hfc : fc ≠ 0) (heta : etaParam fc B K N ≠ 0) (ψc : ℝ) (m : Fin M) :
    ((hessianMat fc B K N)⁻¹ *ᵥ linearTermVec fc B K M N ψc m) (Fin.last N) =
      (((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc := by
  rw [hessianMat_inv_eq B hK hfc heta, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp_rw [hessianMatInv_last_castSucc, hessianMatInv_last_last, ← Finset.mul_sum]
  rw [← mul_add, sum_linearTermVec_castSucc_add_last B M N hK hfc]
  field_simp [heta]

/-- Closed-form scalar product
$\mathbf{e}_{N+1}^T \mathbf{C}^{-1} \mathbf{d}_m^{(l)} = \frac{(2m + 1)N - 1}{2}\psi_c$
(0-indexed in `m`) when `0 < K`, `fc ≠ 0`, and `etaParam fc B K N ≠ 0`. -/
theorem unitLastVec_dotProduct_hessianMat_inv_mulVec_linearTermVec {fc : ℝ} (B : ℝ) {K : ℕ}
    (M N : ℕ) (hK : 0 < K) (hfc : fc ≠ 0) (heta : etaParam fc B K N ≠ 0) (ψc : ℝ)
    (m : Fin M) :
    unitLastVec N ⬝ᵥ ((hessianMat fc B K N)⁻¹ *ᵥ linearTermVec fc B K M N ψc m) =
      (((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc := by
  rw [unitLastVec_dotProduct]
  exact hessianMat_inv_mulVec_linearTermVec_last B M N hK hfc heta ψc m

end BlockBorderAndHessian

/-! ### KKT Multiplier Factor-of-2 Discrepancy -/

section KKTFactorDiscrepancy

/-- Transpose action of the two-sided box constraint matrix `lcqpConstraintMat N` on `[lam₀, lam₁]`
yields `(lam₀ - lam₁) • unitLastVec N`. -/
theorem lcqpConstraintMat_transpose_mulVec_pair (N : ℕ) (lam₀ lam₁ : ℝ) :
    (lcqpConstraintMat N)ᵀ *ᵥ ![lam₀, lam₁] = (lam₀ - lam₁) • unitLastVec N := by
  ext r
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, lcqpConstraintMat_apply_zero, lcqpConstraintMat_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  ring

/-- Doubling the Hessian and gradient turns `Optimization.qpObj` into `lcqpObj`:
`Optimization.qpObj (2 • H) (-2 • d) a = lcqpObj H d a`. -/
theorem qpObj_two_smul_eq_lcqpObj {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d a : Fin (N + 1) → ℝ) :
    Optimization.qpObj ((2 : ℝ) • H) (-(2 : ℝ) • d) a = lcqpObj H d a := by
  simp only [Optimization.qpObj_def, lcqpObj_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- Concrete active-constraint witness (`fc = 10`, `B = 2`, `K = 3`, `M = 1`, `N = 2`, `ψc = 1`,
`ϑmax = 1 / 4`, `m = 0`) illustrating the factor-of-2 discrepancy in the intermediate KKT derivation
(17)--(18):
1. All standing assumptions hold, `hessianMat` is positive definite, and the unscaled multiplier
   `λ_paper = (eᵀ C⁻¹ d - ϑmax) / (eᵀ C⁻¹ e) = 1 / 675 > 0`.
2. In the primal formula `a_unscaled = C⁻¹ *ᵥ (d - λ_paper • e)`, the two omitted factors of `2`
   and `1 / 2` cancel so that `e ⬝ᵥ a_unscaled = ϑmax`, yet `(a_unscaled, ![λ_paper, 0])`
   violates KKT stationarity (17) and `Optimization.IsQPKKT` on `(2 • C, -2 • d)`.
3. Solving (17) accurately for `λ₁ = λ_paper` gives `a_from_17 = C⁻¹ *ᵥ (d - (λ_paper / 2) • e)`,
   which violates the primal boundary and primal feasibility; plugging `2 * λ_paper` into (18)
   gives `a_from_18 = C⁻¹ *ᵥ (d - (2 * λ_paper) • e)`, which also violates `e ⬝ᵥ a = ϑmax`.
4. Pairing `a_unscaled` with `2 * λ_paper` satisfies both KKT stationarity (17) and
   `Optimization.IsQPKKT` on `(2 • C, -2 • d)`. -/
theorem appendixB_kkt_multiplier_factor_discrepancy :
    let C : Matrix (Fin 3) (Fin 3) ℝ := hessianMat 10 2 3 2
    let d : Fin 3 → ℝ := linearTermVec 10 2 3 1 2 1 0
    let e : Fin 3 → ℝ := unitLastVec 2
    let ϑmax : ℝ := 1 / 4
    let lamPaper : ℝ := (e ⬝ᵥ (C⁻¹ *ᵥ d) - ϑmax) / (e ⬝ᵥ (C⁻¹ *ᵥ e))
    let aUnscaled : Fin 3 → ℝ := C⁻¹ *ᵥ (d - lamPaper • e)
    let aFrom17 : Fin 3 → ℝ := C⁻¹ *ᵥ (d - (lamPaper / 2) • e)
    let aFrom18 : Fin 3 → ℝ := C⁻¹ *ᵥ (d - (2 * lamPaper) • e)
    C.PosDef ∧
      0 < lamPaper ∧
      lamPaper = 1 / 675 ∧
      e ⬝ᵥ aUnscaled = ϑmax ∧
      (2 : ℝ) • (C *ᵥ aUnscaled) - (2 : ℝ) • d + lamPaper • e ≠ 0 ∧
      ¬ Optimization.IsQPKKT ((2 : ℝ) • C) (-(2 : ℝ) • d) (lcqpConstraintMat 2)
          (lcqpConstraintRhs ϑmax) aUnscaled ![lamPaper, 0] ∧
      (2 : ℝ) • (C *ᵥ aFrom17) - (2 : ℝ) • d + lamPaper • e = 0 ∧
      e ⬝ᵥ aFrom17 ≠ ϑmax ∧
      ¬ Optimization.IsQPFeasible (lcqpConstraintMat 2) (lcqpConstraintRhs ϑmax) aFrom17 ∧
      e ⬝ᵥ aFrom18 ≠ ϑmax ∧
      (2 : ℝ) • (C *ᵥ aUnscaled) - (2 : ℝ) • d + (2 * lamPaper) • e = 0 ∧
      Optimization.IsQPKKT ((2 : ℝ) • C) (-(2 : ℝ) • d) (lcqpConstraintMat 2)
        (lcqpConstraintRhs ϑmax) aUnscaled ![2 * lamPaper, 0] := by
  dsimp only
  let C : Matrix (Fin 3) (Fin 3) ℝ := hessianMat 10 2 3 2
  let d : Fin 3 → ℝ := linearTermVec 10 2 3 1 2 1 0
  let e : Fin 3 → ℝ := unitLastVec 2
  let ϑmax : ℝ := 1 / 4
  let lamPaper : ℝ := (e ⬝ᵥ (C⁻¹ *ᵥ d) - ϑmax) / (e ⬝ᵥ (C⁻¹ *ᵥ e))
  let aUnscaled : Fin 3 → ℝ := C⁻¹ *ᵥ (d - lamPaper • e)
  let aFrom17 : Fin 3 → ℝ := C⁻¹ *ᵥ (d - (lamPaper / 2) • e)
  let aFrom18 : Fin 3 → ℝ := C⁻¹ *ᵥ (d - (2 * lamPaper) • e)
  have heta_val : etaParam 10 2 3 2 = 4 / 675 := by
    rw [etaParam_def]
    norm_num
  have heta_ne : etaParam 10 2 3 2 ≠ 0 := by
    rw [heta_val]
    norm_num
  have hC_posDef : C.PosDef := hessianMat_posDef (by decide) (by norm_num) (by decide) (by norm_num)
  have hdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC_posDef.isUnit
  have hC_cancel : ∀ v : Fin 3 → ℝ, C *ᵥ (C⁻¹ *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hdet, Matrix.one_mulVec]
  have heCe : e ⬝ᵥ (C⁻¹ *ᵥ e) = 675 / 4 := by
    change unitLastVec 2 ⬝ᵥ ((hessianMat 10 2 3 2)⁻¹ *ᵥ unitLastVec 2) = 675 / 4
    rw [unitLastVec_dotProduct_hessianMat_inv_mulVec_unitLastVec 2 (by decide) (by norm_num)
      heta_ne, heta_val]
    norm_num
  have heCd : e ⬝ᵥ (C⁻¹ *ᵥ d) = 1 / 2 := by
    change unitLastVec 2 ⬝ᵥ ((hessianMat 10 2 3 2)⁻¹ *ᵥ linearTermVec 10 2 3 1 2 1 0) = 1 / 2
    rw [unitLastVec_dotProduct_hessianMat_inv_mulVec_linearTermVec 2 1 2 (by decide) (by norm_num)
      heta_ne 1 0]
    norm_num
  have hlam_val : lamPaper = 1 / 675 := by
    dsimp only [lamPaper]
    rw [heCd, heCe]
    norm_num
  have hlam_pos : 0 < lamPaper := by
    rw [hlam_val]
    norm_num
  have he_aUnscaled : e ⬝ᵥ aUnscaled = ϑmax := by
    dsimp only [aUnscaled]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      heCd, heCe, hlam_val]
    norm_num [ϑmax]
  have hstat_unscaled_eq :
      (2 : ℝ) • (C *ᵥ aUnscaled) - (2 : ℝ) • d + lamPaper • e = -(lamPaper • e) := by
    dsimp only [aUnscaled]
    rw [hC_cancel, smul_sub, smul_smul]
    ext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hstat_unscaled_ne : (2 : ℝ) • (C *ᵥ aUnscaled) - (2 : ℝ) • d + lamPaper • e ≠ 0 := by
    rw [hstat_unscaled_eq]
    intro hzero
    have hlast := congrFun hzero (Fin.last 2)
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e, unitLastVec_last,
      mul_one, neg_eq_zero] at hlast
    linarith
  have hnot_kkt_unscaled :
      ¬ Optimization.IsQPKKT ((2 : ℝ) • C) (-(2 : ℝ) • d) (lcqpConstraintMat 2)
          (lcqpConstraintRhs ϑmax) aUnscaled ![lamPaper, 0] := by
    intro hkkt
    have hstat := hkkt.stationarity
    rw [Matrix.smul_mulVec, lcqpConstraintMat_transpose_mulVec_pair, sub_zero] at hstat
    have heq : (2 : ℝ) • (C *ᵥ aUnscaled) - (2 : ℝ) • d + lamPaper • e = 0 := by
      ext r
      have hr := congrFun hstat r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Pi.sub_apply] at hr ⊢
      linarith
    exact hstat_unscaled_ne heq
  have hstat_17 : (2 : ℝ) • (C *ᵥ aFrom17) - (2 : ℝ) • d + lamPaper • e = 0 := by
    dsimp only [aFrom17]
    rw [hC_cancel, smul_sub, smul_smul]
    ext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have he_a17_val : e ⬝ᵥ aFrom17 = 3 / 8 := by
    dsimp only [aFrom17]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      heCd, heCe, hlam_val]
    norm_num
  have he_a17_ne : e ⬝ᵥ aFrom17 ≠ ϑmax := by
    rw [he_a17_val]
    norm_num [ϑmax]
  have hnot_feas_17 :
      ¬ Optimization.IsQPFeasible (lcqpConstraintMat 2) (lcqpConstraintRhs ϑmax) aFrom17 := by
    rw [isQPFeasible_lcqp_iff, Set.mem_Icc]
    have hlast : aFrom17 (Fin.last 2) = 3 / 8 := by
      rw [← unitLastVec_dotProduct aFrom17]
      exact he_a17_val
    rw [hlast]
    norm_num [ϑmax]
  have he_a18_ne : e ⬝ᵥ aFrom18 ≠ ϑmax := by
    dsimp only [aFrom18]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      heCd, heCe, hlam_val]
    norm_num [ϑmax]
  have hstat_2lam : (2 : ℝ) • (C *ᵥ aUnscaled) - (2 : ℝ) • d + (2 * lamPaper) • e = 0 := by
    dsimp only [aUnscaled]
    rw [hC_cancel, smul_sub, smul_smul]
    ext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have hkkt_2lam :
      Optimization.IsQPKKT ((2 : ℝ) • C) (-(2 : ℝ) • d) (lcqpConstraintMat 2)
        (lcqpConstraintRhs ϑmax) aUnscaled ![2 * lamPaper, 0] := by
    rw [Optimization.isQPKKT_iff, isQPFeasible_lcqp_iff]
    have ha_last : aUnscaled (Fin.last 2) = ϑmax := by
      rw [← unitLastVec_dotProduct aUnscaled]
      exact he_aUnscaled
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ha_last]
      exact ⟨by norm_num [ϑmax], le_rfl⟩
    · intro i
      fin_cases i
      · simp; linarith
      · simp
    · intro i
      have h0 : (lcqpConstraintMat 2 *ᵥ aUnscaled) 0 = ϑmax := by
        rw [Matrix.mulVec, show (lcqpConstraintMat 2 0) = e from funext fun _ ↦
          lcqpConstraintMat_apply_zero 2 _]
        exact he_aUnscaled
      have h1 : (lcqpConstraintMat 2 *ᵥ aUnscaled) 1 = -ϑmax := by
        rw [Matrix.mulVec, show (lcqpConstraintMat 2 1) = -e from funext fun _ ↦
          lcqpConstraintMat_apply_one 2 _, neg_dotProduct]
        rw [he_aUnscaled]
      fin_cases i
      · simp [h0]
      · simp
    · rw [Matrix.smul_mulVec, lcqpConstraintMat_transpose_mulVec_pair, sub_zero]
      ext r
      have hr := congrFun hstat_2lam r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at hr ⊢
      linarith
  exact ⟨hC_posDef, hlam_pos, hlam_val, he_aUnscaled, hstat_unscaled_ne, hnot_kkt_unscaled,
    hstat_17, he_a17_ne, hnot_feas_17, he_a18_ne, hstat_2lam, hkkt_2lam⟩

end KKTFactorDiscrepancy

/-! ### Closed-Form Solution, KKT Optimality, and Global Uniqueness -/

section ClosedFormOptimality

/-- Closed-form optimal phase-shifter value $x_{n,m}^{(l)\star}$ (0-indexed on `m : Fin M` and
`n : Fin N`), written with a division-free threshold equivalent to
$\psi_{c,l} \le \frac{4 f_c t_{\max}}{(2m + 1)N - 1}$ when $(2m + 1)N > 1$. -/
noncomputable def optPSPhase (fc : ℝ) (M N : ℕ) (ψc tmax : ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  if (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) then
    ((N : ℝ) - 2 * (n : ℝ) - 1) / 2 * ψc
  else
    normDelayMax fc tmax - pathPhaseCoeff M N ψc m n

/-- Definitional unfolding lemma for `optPSPhase`. -/
theorem optPSPhase_def (fc : ℝ) (M N : ℕ) (ψc tmax : ℝ) (m : Fin M) (n : Fin N) :
    optPSPhase fc M N ψc tmax m n =
      if (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) then
        ((N : ℝ) - 2 * (n : ℝ) - 1) / 2 * ψc
      else
        normDelayMax fc tmax - pathPhaseCoeff M N ψc m n :=
  rfl

/-- Closed-form optimal TTD time delay $t_m^{(l)\star}$ (0-indexed on `m : Fin M`). -/
noncomputable def optTTDDelay (fc : ℝ) (M N : ℕ) (ψc tmax : ℝ) (m : Fin M) : ℝ :=
  if (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) then
    (((2 * (m : ℝ) + 1) * N - 1) / (4 * fc)) * ψc
  else
    tmax

/-- Definitional unfolding lemma for `optTTDDelay`. -/
theorem optTTDDelay_def (fc : ℝ) (M N : ℕ) (ψc tmax : ℝ) (m : Fin M) :
    optTTDDelay fc M N ψc tmax m =
      if (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) then
        (((2 * (m : ℝ) + 1) * N - 1) / (4 * fc)) * ψc
      else
        tmax :=
  rfl

/-- Closed-form optimal normalized TTD delay $\vartheta_m^{(l)\star} = 2 f_c t_m^{(l)\star}$. -/
noncomputable def optNormDelay (fc : ℝ) (M N : ℕ) (ψc tmax : ℝ) (m : Fin M) : ℝ :=
  normDelay fc (optTTDDelay fc M N ψc tmax m)

/-- Definitional unfolding lemma for `optNormDelay`. -/
theorem optNormDelay_def (fc : ℝ) (M N : ℕ) (ψc tmax : ℝ) (m : Fin M) :
    optNormDelay fc M N ψc tmax m = normDelay fc (optTTDDelay fc M N ψc tmax m) :=
  rfl

/-- Closed-form optimal composite vector
$\mathbf{a}_m^{(l)\star} = [\mathbf{x}_m^{(l)\star T}, \vartheta_m^{(l)\star}]^T \in
\mathbb{R}^{N+1}$. -/
noncomputable def optCompositeVec (fc : ℝ) (M N : ℕ) (ψc tmax : ℝ) (m : Fin M) :
    Fin (N + 1) → ℝ :=
  compositeVec (optPSPhase fc M N ψc tmax m) (optNormDelay fc M N ψc tmax m)

/-- Definitional unfolding lemma for `optCompositeVec`. -/
theorem optCompositeVec_def (fc : ℝ) (M N : ℕ) (ψc tmax : ℝ) (m : Fin M) :
    optCompositeVec fc M N ψc tmax m =
      compositeVec (optPSPhase fc M N ψc tmax m) (optNormDelay fc M N ψc tmax m) :=
  rfl

/-- Entrywise evaluation of `optCompositeVec`. -/
@[simp]
theorem optCompositeVec_apply (fc : ℝ) (M N : ℕ) (ψc tmax : ℝ) (m : Fin M)
    (r : Fin (N + 1)) :
    optCompositeVec fc M N ψc tmax m r =
      compositeVec (optPSPhase fc M N ψc tmax m) (optNormDelay fc M N ψc tmax m) r :=
  rfl

/-- Leading `N` entries of `optCompositeVec` recover `optPSPhase`. -/
theorem optCompositeVec_castSucc (fc : ℝ) (M N : ℕ) (ψc tmax : ℝ) (m : Fin M) (n : Fin N) :
    optCompositeVec fc M N ψc tmax m n.castSucc = optPSPhase fc M N ψc tmax m n := by
  simp

/-- Last entry of `optCompositeVec` recovers `optNormDelay`. -/
theorem optCompositeVec_last (fc : ℝ) (M N : ℕ) (ψc tmax : ℝ) (m : Fin M) :
    optCompositeVec fc M N ψc tmax m (Fin.last N) = optNormDelay fc M N ψc tmax m := by
  simp

/-- Closed-form piecewise expression for `optNormDelay` whenever `fc ≠ 0`. -/
theorem optNormDelay_eq_ite {fc : ℝ} (M N : ℕ) (hfc : fc ≠ 0) (ψc tmax : ℝ) (m : Fin M) :
    optNormDelay fc M N ψc tmax m =
      if (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) then
        (((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc
      else
        normDelayMax fc tmax := by
  rw [optNormDelay_def, optTTDDelay_def, normDelay_def, normDelayMax_def]
  split_ifs
  · field_simp
    ring
  · rfl

/-- Physical delay feasibility: `optTTDDelay fc M N ψc tmax m ∈ Set.Icc 0 tmax` whenever `0 < N`,
`0 < fc`, `0 ≤ ψc`, and `0 ≤ tmax`. -/
theorem optTTDDelay_mem_Icc {fc : ℝ} {M N : ℕ} (hN : 0 < N) (hfc : 0 < fc) {ψc tmax : ℝ}
    (hψ : 0 ≤ ψc) (ht : 0 ≤ tmax) (m : Fin M) :
    optTTDDelay fc M N ψc tmax m ∈ Set.Icc 0 tmax := by
  rw [optTTDDelay_def, Set.mem_Icc]
  split_ifs with h
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hcoeff : 0 ≤ (2 * (m : ℝ) + 1) * N - 1 := by nlinarith
    have h4fc : 0 < 4 * fc := by positivity
    refine ⟨by positivity, ?_⟩
    rw [show (((2 * (m : ℝ) + 1) * N - 1) / (4 * fc)) * ψc =
        (((2 * (m : ℝ) + 1) * N - 1) * ψc) / (4 * fc) by ring]
    exact (div_le_iff₀ h4fc).mpr (by linarith)
  · exact ⟨ht, le_rfl⟩

/-- Normalized delay feasibility: `optNormDelay fc M N ψc tmax m ∈ Set.Icc 0 (normDelayMax fc tmax)`
whenever `0 < N`, `0 < fc`, `0 ≤ ψc`, and `0 ≤ tmax`. -/
theorem optNormDelay_mem_Icc {fc : ℝ} {M N : ℕ} (hN : 0 < N) (hfc : 0 < fc) {ψc tmax : ℝ}
    (hψ : 0 ≤ ψc) (ht : 0 ≤ tmax) (m : Fin M) :
    optNormDelay fc M N ψc tmax m ∈ Set.Icc 0 (normDelayMax fc tmax) :=
  (normDelay_mem_Icc_iff hfc (optTTDDelay fc M N ψc tmax m) tmax).mp
    (optTTDDelay_mem_Icc hN hfc hψ ht m)

private lemma mul_threshold_le_iff_div {fc : ℝ} {M N : ℕ} (m : Fin M)
    (hmN : 1 < (2 * (m : ℕ) + 1) * N) (ψc tmax : ℝ) :
    (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) ↔
      ψc ≤ 4 * fc * tmax / ((2 * (m : ℝ) + 1) * N - 1) := by
  have hpos : 0 < (2 * (m : ℝ) + 1) * N - 1 := by
    have hlt : (1 : ℝ) < (2 * (m : ℝ) + 1) * N := by exact_mod_cast hmN
    linarith
  exact (le_div_iff₀' hpos).symm

/-- Equivalence of `optPSPhase` with the fraction-threshold form when `(2m + 1)N > 1`. -/
theorem optPSPhase_eq_div_threshold (fc : ℝ) {M N : ℕ} (ψc tmax : ℝ) (m : Fin M) (n : Fin N)
    (hmN : 1 < (2 * (m : ℕ) + 1) * N) :
    optPSPhase fc M N ψc tmax m n =
      if ψc ≤ 4 * fc * tmax / ((2 * (m : ℝ) + 1) * N - 1) then
        ((N : ℝ) - 2 * (n : ℝ) - 1) / 2 * ψc
      else
        normDelayMax fc tmax - pathPhaseCoeff M N ψc m n := by
  rw [optPSPhase_def]
  by_cases h : (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax)
  · rw [ite_eq_left h, ite_eq_left ((mul_threshold_le_iff_div m hmN ψc tmax).mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt (mul_threshold_le_iff_div m hmN ψc tmax).mpr h)]

/-- Equivalence of `optTTDDelay` with the fraction-threshold form when `(2m + 1)N > 1`. -/
theorem optTTDDelay_eq_div_threshold (fc : ℝ) {M N : ℕ} (ψc tmax : ℝ) (m : Fin M)
    (hmN : 1 < (2 * (m : ℕ) + 1) * N) :
    optTTDDelay fc M N ψc tmax m =
      if ψc ≤ 4 * fc * tmax / ((2 * (m : ℝ) + 1) * N - 1) then
        (((2 * (m : ℝ) + 1) * N - 1) / (4 * fc)) * ψc
      else
        tmax := by
  rw [optTTDDelay_def]
  by_cases h : (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax)
  · rw [ite_eq_left h, ite_eq_left ((mul_threshold_le_iff_div m hmN ψc tmax).mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt (mul_threshold_le_iff_div m hmN ψc tmax).mpr h)]

/-- Equivalence between the unconstrained TTD delay bound `(((2m+1)N - 1)/(4fc)) * ψc ≤ tmax`
and the fraction threshold `ψc ≤ 4 * fc * tmax / ((2m+1)N - 1)` when `1 < (2m + 1)N` and
`0 < fc`. -/
theorem optTTDDelay_unconstrained_le_tmax_iff {fc : ℝ} {M N : ℕ} (hfc : 0 < fc) (ψc tmax : ℝ)
    (m : Fin M) (hmN : 1 < (2 * (m : ℕ) + 1) * N) :
    (((2 * (m : ℝ) + 1) * N - 1) / (4 * fc)) * ψc ≤ tmax ↔
      ψc ≤ 4 * fc * tmax / ((2 * (m : ℝ) + 1) * N - 1) := by
  have h4fc : 0 < 4 * fc := by positivity
  rw [← mul_threshold_le_iff_div m hmN, show (((2 * (m : ℝ) + 1) * N - 1) / (4 * fc)) * ψc =
    (((2 * (m : ℝ) + 1) * N - 1) * ψc) / (4 * fc) by ring, div_le_iff₀ h4fc,
    mul_comm tmax (4 * fc)]

/-- Closed-form KKT dual multiplier $\lambda^\star \in \mathbb{R}^2$ for `Optimization.IsQPKKT`
on `(hessianMat, -linearTermVec, lcqpConstraintMat, lcqpConstraintRhs (normDelayMax fc tmax))`.
It equals `(etaParam fc B K N * ((((2m + 1)N - 1)/2) * ψc - normDelayMax fc tmax), 0)` on the
saturated branch and `(0, 0)` on the unsaturated branch, remaining valid even when `etaParam = 0`
(`K = 1` or `B = 0`). -/
noncomputable def optKKTMultiplier (fc B : ℝ) (K M N : ℕ) (ψc tmax : ℝ) (m : Fin M) :
    Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then
      if (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) then 0
      else etaParam fc B K N * ((((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc - normDelayMax fc tmax)
    else 0

/-- Definitional unfolding lemma for `optKKTMultiplier`. -/
theorem optKKTMultiplier_def (fc B : ℝ) (K M N : ℕ) (ψc tmax : ℝ) (m : Fin M) :
    optKKTMultiplier fc B K M N ψc tmax m =
      fun i ↦
        if i = 0 then
          if (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) then 0
          else etaParam fc B K N * ((((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc - normDelayMax fc tmax)
        else 0 :=
  rfl

/-- Pointwise evaluation lemma for `optKKTMultiplier`. -/
@[simp]
theorem optKKTMultiplier_apply (fc B : ℝ) (K M N : ℕ) (ψc tmax : ℝ) (m : Fin M) (i : Fin 2) :
    optKKTMultiplier fc B K M N ψc tmax m i =
      if i = 0 then
        if (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) then 0
        else etaParam fc B K N * ((((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc - normDelayMax fc tmax)
      else 0 :=
  rfl

/-- Zero-coordinate evaluation of `optKKTMultiplier`. -/
theorem optKKTMultiplier_zero (fc B : ℝ) (K M N : ℕ) (ψc tmax : ℝ) (m : Fin M) :
    optKKTMultiplier fc B K M N ψc tmax m 0 =
      if (((2 * (m : ℝ) + 1) * N - 1) * ψc ≤ 4 * fc * tmax) then 0
      else etaParam fc B K N * ((((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc - normDelayMax fc tmax) := by
  simp

/-- Coordinate-one evaluation of `optKKTMultiplier` always vanishes. -/
theorem optKKTMultiplier_one (fc B : ℝ) (K M N : ℕ) (ψc tmax : ℝ) (m : Fin M) :
    optKKTMultiplier fc B K M N ψc tmax m 1 = 0 := by
  simp

/-- First-order KKT certificate for `(optCompositeVec, optKKTMultiplier)` on the decoupled LCQP
(10), valid for all `0 < K`, `0 < N`, `0 < fc`, `0 ≤ ψc`, and `0 ≤ tmax` (including `K = 1` or
`B = 0`). -/
theorem isQPKKT_optCompositeVec {fc : ℝ} (B : ℝ) {K M N : ℕ} (hK : 0 < K) (hN : 0 < N)
    (hfc : 0 < fc) {ψc tmax : ℝ} (hψ : 0 ≤ ψc) (ht : 0 ≤ tmax) (m : Fin M) :
    Optimization.IsQPKKT (hessianMat fc B K N) (-linearTermVec fc B K M N ψc m)
      (lcqpConstraintMat N) (lcqpConstraintRhs (normDelayMax fc tmax))
      (optCompositeVec fc M N ψc tmax m) (optKKTMultiplier fc B K M N ψc tmax m) := by
  rw [Optimization.isQPKKT_iff, isQPFeasible_lcqp_iff]
  have hfeas : optCompositeVec fc M N ψc tmax m (Fin.last N) ∈
      Set.Icc 0 (normDelayMax fc tmax) := by
    rw [optCompositeVec_last]
    exact optNormDelay_mem_Icc hN hfc hψ ht m
  refine ⟨hfeas, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two, optKKTMultiplier_zero, optKKTMultiplier_one]
    refine ⟨?_, le_rfl⟩
    split_ifs with h
    · exact le_rfl
    · push Not at h
      have hdiff : 0 ≤ (((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc - normDelayMax fc tmax := by
        rw [normDelayMax_def]
        linarith
      exact mul_nonneg (etaParam_nonneg fc B K N) hdiff
  · rw [Fin.forall_fin_two, optKKTMultiplier_zero, optKKTMultiplier_one,
      lcqpConstraintRhs_apply_zero]
    refine ⟨?_, zero_mul _⟩
    have hrow0 : (lcqpConstraintMat N *ᵥ optCompositeVec fc M N ψc tmax m) 0 =
        optNormDelay fc M N ψc tmax m := by
      rw [Matrix.mulVec, show (lcqpConstraintMat N 0) = unitLastVec N from funext fun _ ↦
        lcqpConstraintMat_apply_zero N _, unitLastVec_dotProduct, optCompositeVec_last]
    rw [hrow0, optNormDelay_eq_ite M N hfc.ne' ψc tmax m]
    split_ifs <;> ring
  · ext r
    have hmul_pair :
        (lcqpConstraintMat N)ᵀ *ᵥ optKKTMultiplier fc B K M N ψc tmax m =
          optKKTMultiplier fc B K M N ψc tmax m 0 • unitLastVec N := by
      have heq : optKKTMultiplier fc B K M N ψc tmax m =
          ![optKKTMultiplier fc B K M N ψc tmax m 0, 0] := by
        ext i
        fin_cases i
        · rfl
        · exact optKKTMultiplier_one fc B K M N ψc tmax m
      conv_lhs => rw [heq]
      rw [lcqpConstraintMat_transpose_mulVec_pair, sub_zero]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    rw [hmul_pair, Pi.smul_apply, smul_eq_mul]
    refine Fin.lastCases ?_ (fun n ↦ ?_) r
    · rw [hessianMat_mulVec_last B hK hfc.ne', linearTermVec_last B M N hK hfc.ne',
        unitLastVec_last, mul_one, optKKTMultiplier_zero]
      simp_rw [optCompositeVec_castSucc, optCompositeVec_last, optPSPhase_def]
      rw [optNormDelay_eq_ite M N hfc.ne' ψc tmax m]
      split_ifs
      · have hsum_x :
            ∑ n : Fin N, ((N : ℝ) - 2 * (n : ℝ) - 1) / 2 * ψc = 0 := by
          have hterm : ∀ n : Fin N,
              ((N : ℝ) - 2 * (n : ℝ) - 1) / 2 * ψc =
                (((N : ℝ) - 1) / 2 - (n : ℝ)) * ψc := fun n ↦ by ring
          simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_fin_val_real N]
          ring
        rw [hsum_x, sum_pathPhaseCoeff, etaParam_def]
        ring
      · have hsum_x :
            ∑ n : Fin N, (normDelayMax fc tmax - pathPhaseCoeff M N ψc m n) =
              (N : ℝ) * normDelayMax fc tmax -
                (N : ℝ) * (((2 * (m : ℝ) + 1) * N - 1) / 2) * ψc := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, sum_pathPhaseCoeff]
        rw [hsum_x, sum_pathPhaseCoeff, etaParam_def]
        ring
    · rw [hessianMat_mulVec_castSucc B hK hfc.ne', linearTermVec_castSucc B M N hK hfc.ne',
        unitLastVec_castSucc, mul_zero, add_zero, optCompositeVec_castSucc, optCompositeVec_last,
        optPSPhase_def, optNormDelay_eq_ite M N hfc.ne' ψc tmax m]
      split_ifs
      · rw [pathPhaseCoeff_def]
        push_cast
        ring
      · ring

/-- Global primal optimality of `optCompositeVec fc M N ψc tmax m` for the decoupled LCQP (10),
valid for all `0 < K`, `0 < N`, `0 < fc`, `0 ≤ ψc`, and `0 ≤ tmax` (including `K = 1` or
`B = 0`). -/
theorem isQPPrimalOpt_optCompositeVec {fc : ℝ} (B : ℝ) {K M N : ℕ} (hK : 0 < K) (hN : 0 < N)
    (hfc : 0 < fc) {ψc tmax : ℝ} (hψ : 0 ≤ ψc) (ht : 0 ≤ tmax) (m : Fin M) :
    Optimization.IsQPPrimalOpt (hessianMat fc B K N) (-linearTermVec fc B K M N ψc m)
      (lcqpConstraintMat N) (lcqpConstraintRhs (normDelayMax fc tmax))
      (optCompositeVec fc M N ψc tmax m) :=
  Optimization.isQPPrimalOpt_of_isQPKKT (hessianMat_posSemidef fc B K N)
    (isQPKKT_optCompositeVec B hK hN hfc hψ ht m)

/-- Uniqueness of `optCompositeVec fc M N ψc tmax m` as the global minimizer of (10) whenever
`0 < etaParam fc B K N`. -/
theorem eq_optCompositeVec_of_isQPPrimalOpt {fc B : ℝ} {K M N : ℕ} (hK : 0 < K) (hN : 0 < N)
    (hfc : 0 < fc) (heta : 0 < etaParam fc B K N) {ψc tmax : ℝ} (hψ : 0 ≤ ψc) (ht : 0 ≤ tmax)
    (m : Fin M) {a : Fin (N + 1) → ℝ}
    (ha : Optimization.IsQPPrimalOpt (hessianMat fc B K N) (-linearTermVec fc B K M N ψc m)
      (lcqpConstraintMat N) (lcqpConstraintRhs (normDelayMax fc tmax)) a) :
    a = optCompositeVec fc M N ψc tmax m :=
  Optimization.eq_of_isQPPrimalOpt_of_posDef ((hessianMat_posDef_iff B hK hfc.ne').mpr heta)
    ha (isQPPrimalOpt_optCompositeVec B hK hN hfc hψ ht m)

/-- Uniqueness of `optCompositeVec fc M N ψc tmax m` as the global minimizer of (10) whenever
`2 ≤ K` and `B ≠ 0`. -/
theorem eq_optCompositeVec_of_isQPPrimalOpt_of_ne_zero {fc B : ℝ} {K M N : ℕ} (hK : 2 ≤ K)
    (hN : 0 < N) (hfc : 0 < fc) (hB : B ≠ 0) {ψc tmax : ℝ} (hψ : 0 ≤ ψc) (ht : 0 ≤ tmax)
    (m : Fin M) {a : Fin (N + 1) → ℝ}
    (ha : Optimization.IsQPPrimalOpt (hessianMat fc B K N) (-linearTermVec fc B K M N ψc m)
      (lcqpConstraintMat N) (lcqpConstraintRhs (normDelayMax fc tmax)) a) :
    a = optCompositeVec fc M N ψc tmax m :=
  eq_optCompositeVec_of_isQPPrimalOpt (by omega) hN hfc (etaParam_pos hK hN hfc.ne' hB) hψ ht m
    ha

/-- Global optimality of `(optPSPhase, optNormDelay)` assembled via `compositeMat` in the matrix
reformulation problem (9) across all RF chains and TTD elements. -/
theorem isMinOn_matrixPhaseObj_opt {fc : ℝ} (B : ℝ) {K M N nRF : ℕ} (hK : 0 < K) (hN : 0 < N)
    (hfc : 0 < fc) {ψc : Fin nRF → ℝ} (hψ : ∀ l : Fin nRF, 0 ≤ ψc l) {tmax : ℝ}
    (ht : 0 ≤ tmax) :
    let AStar : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ :=
      fun l ↦ compositeMat (fun m n ↦ optPSPhase fc M N (ψc l) tmax m n)
        (fun m ↦ optNormDelay fc M N (ψc l) tmax m)
    AStar ∈ matrixDelayBox M N nRF (normDelayMax fc tmax) ∧
      IsMinOn (matrixPhaseObj fc B K M N nRF ψc) (matrixDelayBox M N nRF (normDelayMax fc tmax))
        AStar := by
  dsimp only
  rw [isMinOn_matrixPhaseObj_iff_forall_isQPPrimalOpt]
  intro l m
  exact isQPPrimalOpt_optCompositeVec B hK hN hfc (hψ l) ht m

/-- `Optimization.argminOn` form of `isMinOn_matrixPhaseObj_opt`. -/
theorem mem_argminOn_matrixPhaseObj_opt {fc : ℝ} (B : ℝ) {K M N nRF : ℕ} (hK : 0 < K)
    (hN : 0 < N) (hfc : 0 < fc) {ψc : Fin nRF → ℝ} (hψ : ∀ l : Fin nRF, 0 ≤ ψc l) {tmax : ℝ}
    (ht : 0 ≤ tmax) :
    (fun l ↦ compositeMat (fun m n ↦ optPSPhase fc M N (ψc l) tmax m n)
        (fun m ↦ optNormDelay fc M N (ψc l) tmax m)) ∈
      Optimization.argminOn (matrixDelayBox M N nRF (normDelayMax fc tmax))
        (matrixPhaseObj fc B K M N nRF ψc) :=
  isMinOn_matrixPhaseObj_opt B hK hN hfc hψ ht

/-- Uniqueness of the closed-form global minimizer of (9) whenever `0 < etaParam fc B K N`. -/
theorem eq_opt_of_isMinOn_matrixPhaseObj {fc B : ℝ} {K M N nRF : ℕ} (hK : 0 < K) (hN : 0 < N)
    (hfc : 0 < fc) (heta : 0 < etaParam fc B K N) {ψc : Fin nRF → ℝ}
    (hψ : ∀ l : Fin nRF, 0 ≤ ψc l) {tmax : ℝ} (ht : 0 ≤ tmax)
    {A : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ}
    (hA_mem : A ∈ matrixDelayBox M N nRF (normDelayMax fc tmax))
    (hA_min : IsMinOn (matrixPhaseObj fc B K M N nRF ψc)
      (matrixDelayBox M N nRF (normDelayMax fc tmax)) A) :
    A = fun l ↦ compositeMat (fun m n ↦ optPSPhase fc M N (ψc l) tmax m n)
      (fun m ↦ optNormDelay fc M N (ψc l) tmax m) := by
  have hopt := (isMinOn_matrixPhaseObj_iff_forall_isQPPrimalOpt fc B (normDelayMax fc tmax)
    K M N nRF ψc A).mp ⟨hA_mem, hA_min⟩
  ext l r m
  have hcol := eq_optCompositeVec_of_isQPPrimalOpt hK hN hfc heta (hψ l) ht m (hopt l m)
  exact congrFun hcol r

/-- Existence and uniqueness of the global minimizer of (9) when `0 < etaParam fc B K N`. -/
theorem existsUnique_isMinOn_matrixPhaseObj {fc B : ℝ} {K M N nRF : ℕ} (hK : 0 < K) (hN : 0 < N)
    (hfc : 0 < fc) (heta : 0 < etaParam fc B K N) {ψc : Fin nRF → ℝ}
    (hψ : ∀ l : Fin nRF, 0 ≤ ψc l) {tmax : ℝ} (ht : 0 ≤ tmax) :
    ∃! A : Fin nRF → Matrix (Fin (N + 1)) (Fin M) ℝ,
      A ∈ matrixDelayBox M N nRF (normDelayMax fc tmax) ∧
        IsMinOn (matrixPhaseObj fc B K M N nRF ψc)
          (matrixDelayBox M N nRF (normDelayMax fc tmax)) A :=
  ⟨_, isMinOn_matrixPhaseObj_opt B hK hN hfc hψ ht,
    fun _ ⟨hmem, hmin⟩ ↦ eq_opt_of_isMinOn_matrixPhaseObj hK hN hfc heta hψ ht hmem hmin⟩

/-- Global optimality of `(optPSPhase, optNormDelay)` in the phase-domain quadratic program (8)
across all RF chains and TTD elements. -/
theorem isMinOn_phaseQuadObj_opt {fc : ℝ} (B : ℝ) {K M N nRF : ℕ} (hK : 0 < K) (hN : 0 < N)
    (hfc : 0 < fc) {ψc : Fin nRF → ℝ} (hψ : ∀ l : Fin nRF, 0 ≤ ψc l) {tmax : ℝ}
    (ht : 0 ≤ tmax) :
    let xStar : Fin nRF → Fin M → Fin N → ℝ := fun l m n ↦ optPSPhase fc M N (ψc l) tmax m n
    let ϑStar : Fin nRF → Fin M → ℝ := fun l m ↦ optNormDelay fc M N (ψc l) tmax m
    (xStar, ϑStar) ∈ delayBox M nRF (normDelayMax fc tmax) ∧
      IsMinOn (fun p ↦ phaseQuadObj fc B K M N nRF ψc p.1 p.2)
        (delayBox M nRF (normDelayMax fc tmax)) (xStar, ϑStar) := by
  dsimp only
  rw [isMinOn_phaseQuadObj_iff_forall_isQPPrimalOpt]
  intro l m
  exact isQPPrimalOpt_optCompositeVec B hK hN hfc (hψ l) ht m

/-- `Optimization.argminOn` form of `isMinOn_phaseQuadObj_opt`. -/
theorem mem_argminOn_phaseQuadObj_opt {fc : ℝ} (B : ℝ) {K M N nRF : ℕ} (hK : 0 < K) (hN : 0 < N)
    (hfc : 0 < fc) {ψc : Fin nRF → ℝ} (hψ : ∀ l : Fin nRF, 0 ≤ ψc l) {tmax : ℝ}
    (ht : 0 ≤ tmax) :
    ((fun l m n ↦ optPSPhase fc M N (ψc l) tmax m n),
        (fun l m ↦ optNormDelay fc M N (ψc l) tmax m)) ∈
      Optimization.argminOn (delayBox M nRF (normDelayMax fc tmax))
        (fun p ↦ phaseQuadObj fc B K M N nRF ψc p.1 p.2) :=
  isMinOn_phaseQuadObj_opt B hK hN hfc hψ ht

/-- Uniqueness of the closed-form global minimizer `(optPSPhase, optNormDelay)` in (8) whenever
`0 < etaParam fc B K N`. -/
theorem eq_opt_of_isMinOn_phaseQuadObj {fc B : ℝ} {K M N nRF : ℕ} (hK : 0 < K) (hN : 0 < N)
    (hfc : 0 < fc) (heta : 0 < etaParam fc B K N) {ψc : Fin nRF → ℝ}
    (hψ : ∀ l : Fin nRF, 0 ≤ ψc l) {tmax : ℝ} (ht : 0 ≤ tmax)
    {x : Fin nRF → Fin M → Fin N → ℝ} {ϑ : Fin nRF → Fin M → ℝ}
    (hmem : (x, ϑ) ∈ delayBox M nRF (normDelayMax fc tmax))
    (hmin : IsMinOn (fun p ↦ phaseQuadObj fc B K M N nRF ψc p.1 p.2)
      (delayBox M nRF (normDelayMax fc tmax)) (x, ϑ)) :
    x = (fun l m n ↦ optPSPhase fc M N (ψc l) tmax m n) ∧
      ϑ = (fun l m ↦ optNormDelay fc M N (ψc l) tmax m) := by
  have hopt := (isMinOn_phaseQuadObj_iff_forall_isQPPrimalOpt fc B (normDelayMax fc tmax)
    K M N nRF ψc x ϑ).mp ⟨hmem, hmin⟩
  have hcol : ∀ l m, compositeVec (x l m) (ϑ l m) = optCompositeVec fc M N (ψc l) tmax m :=
    fun l m ↦ eq_optCompositeVec_of_isQPPrimalOpt hK hN hfc heta (hψ l) ht m (hopt l m)
  constructor
  · ext l m n
    have h := congrFun (hcol l m) n.castSucc
    simpa [compositeVec_castSucc, optCompositeVec_castSucc] using h
  · ext l m
    have h := congrFun (hcol l m) (Fin.last N)
    simpa [compositeVec_last, optCompositeVec_last] using h

/-- Existence and uniqueness of the global minimizer of (8) when `0 < etaParam fc B K N`. -/
theorem existsUnique_isMinOn_phaseQuadObj {fc B : ℝ} {K M N nRF : ℕ} (hK : 0 < K) (hN : 0 < N)
    (hfc : 0 < fc) (heta : 0 < etaParam fc B K N) {ψc : Fin nRF → ℝ}
    (hψ : ∀ l : Fin nRF, 0 ≤ ψc l) {tmax : ℝ} (ht : 0 ≤ tmax) :
    ∃! p : (Fin nRF → Fin M → Fin N → ℝ) × (Fin nRF → Fin M → ℝ),
      p ∈ delayBox M nRF (normDelayMax fc tmax) ∧
        IsMinOn (fun q ↦ phaseQuadObj fc B K M N nRF ψc q.1 q.2)
          (delayBox M nRF (normDelayMax fc tmax)) p := by
  refine ⟨_, isMinOn_phaseQuadObj_opt B hK hN hfc hψ ht, fun ⟨x, ϑ⟩ ⟨hmem, hmin⟩ ↦ ?_⟩
  rcases eq_opt_of_isMinOn_phaseQuadObj hK hN hfc heta hψ ht hmem hmin with ⟨rfl, rfl⟩
  rfl

end ClosedFormOptimality

end Papers.arxiv_2111_10365
