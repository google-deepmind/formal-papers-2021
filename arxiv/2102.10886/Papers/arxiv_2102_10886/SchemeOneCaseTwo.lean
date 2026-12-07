module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrong Guan, Qingqing Wu, and Rui Zhang,
   "Anchor-Assisted Channel Estimation for Intelligent Reflecting Surface Aided Multiuser
   Communication", arXiv:2102.10886 (v4), https://arxiv.org/abs/2102.10886. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_10886.SchemeOnePhaseTwo
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Scheme 1 Phase II: User-Grouped Kronecker Estimation (Case 2) and Algorithm 1

This module formalizes Case 2 (`M < N`: user grouping, orthogonal pilot/reflection design, and
sign-invariant group least-squares recovery) and Algorithm 1 of Section III-B in Xinrong Guan,
Qingqing Wu, and Rui Zhang, *"Anchor-Assisted Channel Estimation for Intelligent Reflecting Surface
Aided Multiuser Communication"* (`arXiv:2102.10886v4`).

## Main declarations

- `Papers.«arxiv-2102.10886».numUserGroups`, `Papers.«arxiv-2102.10886».lastGroupSize`,
  `Papers.«arxiv-2102.10886».numUserGroups_eq_natCeil`,
  `Papers.«arxiv-2102.10886».userGrouping_partition`,
  `Papers.«arxiv-2102.10886».caseTwoTotalPilotSlots_eq`: Case 2 (`M < N`) user grouping into
  `L = \lceil K / M \rceil` groups (`L - 1` groups of size `M` and a final group of size `M_1 ≤ M`)
  and pilot-slot identity `(L - 1) N + \lceil M_1 N / M \rceil = \lceil K N / M \rceil`.
- `Papers.«arxiv-2102.10886».groupSensingMatrix`, `Papers.«arxiv-2102.10886».stackUserIRSChannels`,
  `Papers.«arxiv-2102.10886».groupSensingMatrix_mulVec_stackUserIRSChannels`,
  `Papers.«arxiv-2102.10886».groupSensingMatrix_mul_diagonal`,
  `Papers.«arxiv-2102.10886».caseTwoGroupIRSEst`, `Papers.«arxiv-2102.10886».extractGroupUserIRS`,
  `Papers.«arxiv-2102.10886».caseTwoGroupCascadedEst_exact`,
  `Papers.«arxiv-2102.10886».repairedGroupCascadedMatrix`,
  `Papers.«arxiv-2102.10886».repairedGroupCascadedMatrix_mul_diagonal`: stacked Kronecker sensing
  matrix, sign-invariant group LS estimation, and the repaired horizontal block cascade formula
  `(1_{mUsers}^T \otimes \tilde{H}_{bs}) \mathrm{diag}(\hat{h}_l)`.
- `Papers.«arxiv-2102.10886».cyclicWindowSubmatrix`,
  `Papers.«arxiv-2102.10886».isUnit_det_groupSensingMatrix_dft_of_cyclicCols`,
  `Papers.«arxiv-2102.10886».isUnit_det_groupSensingMatrix_dft_vandermonde`,
  `Papers.«arxiv-2102.10886».caseTwoStepTwo_slot_bounds`,
  `Papers.«arxiv-2102.10886».caseTwoStepThree_slot_bounds`,
  `Papers.«arxiv-2102.10886».schemeOneAlgorithm1`,
  `Papers.«arxiv-2102.10886».schemeOneAlgorithm1_exact`: cyclic-window and Vandermonde
  full-column-rank verification for the Case 2 DFT training matrices and end-to-end exact recovery
  for Algorithm 1.

## Source correspondence

- Section III-B, Case 2 (`M < N`) user grouping, Kronecker sensing matrices, DFT design, and
  Algorithm 1 (`manuscript_SingleColumn_arxiv.tex:383-558`, `\label{y_case2}`,
  `\label{h_ruk_est_2}`, `\label{y_case2_2}`, `\label{h_ruk_est_3}`, `\label{H_bsu_L}`,
  `\label{Algorithm1}`): `numUserGroups`, `lastGroupSize`, `numUserGroups_eq_natCeil`,
  `userGrouping_partition`, `caseTwoTotalPilotSlots_eq`, `groupSensingMatrix`,
  `stackUserIRSChannels`, `groupSensingMatrix_mulVec_stackUserIRSChannels`,
  `groupSensingMatrix_mul_diagonal`, `caseTwoGroupIRSEst`, `extractGroupUserIRS`,
  `caseTwoGroupCascadedEst_exact`, `repairedGroupCascadedMatrix`,
  `repairedGroupCascadedMatrix_mul_diagonal`, `cyclicWindowSubmatrix`,
  `isUnit_det_groupSensingMatrix_dft_of_cyclicCols`,
  `isUnit_det_groupSensingMatrix_dft_vandermonde`, `caseTwoStepTwo_slot_bounds`,
  `caseTwoStepThree_slot_bounds`, `schemeOneAlgorithm1`, `schemeOneAlgorithm1_exact`.

## Formalization notes

1. In `manuscript_SingleColumn_arxiv.tex:444-446` and `508-511` (Eqs. (23) and (25)), the
   horizontal concatenation of estimated cascaded channels `[\hat{H}_{bsu_1}, ..., \hat{H}_{bsu_M}]`
   (size `M × (M N)`) and `[\hat{H}_{bsu_{\bar{K}+1}}, ..., \hat{H}_{bsu_K}]` (size `M × (M_1 N)`)
   is written as `B_1 \mathrm{diag}(\hat{h}_1)` and `B_2 \mathrm{diag}(\hat{h}_L)`. However,
   `B_1` has size `(M N) × (M N)` and `B_2` has size `(M N_1) × (M_1 N)`, and both incorporate the
   pilot symbols `X` and IRS reflection coefficients `V` across training slots. The horizontal block
   matrix with `k`-th block `\tilde{H}_{bs} \mathrm{diag}(\hat{h}_{su_k})` is instead
   `(1_{mUsers}^T \otimes \tilde{H}_{bs}) \mathrm{diag}(\hat{h}_l)`, formalized as
   `repairedGroupCascadedMatrix` and verified in `repairedGroupCascadedMatrix_mul_diagonal`.
2. In `manuscript_SingleColumn_arxiv.tex:419-443` and `487-506`, the Case 2 (`M < N`) DFT training
   designs `(X_2, V_1)` and `(X_3, V_2)` are stated to guarantee `\mathrm{rank}(B_1) = M N` and
   `\mathrm{rank}(B_2) = M_1 N` unconditionally. When `M < N`, `H_{bs}` has more columns than
   rows, so rank-deficient or zero-column `H_{bs}` yields rank-deficient `B_1` and `B_2`.
   Accordingly, `caseTwoGroupCascadedEst_exact` and `schemeOneAlgorithm1_exact` take the explicit
   nonsingularity condition `IsUnit (B^H B).det` matching the least-squares formulas, while
   `isUnit_det_groupSensingMatrix_dft_of_cyclicCols` and
   `isUnit_det_groupSensingMatrix_dft_vandermonde` establish `IsUnit (B_1^H B_1).det` whenever
   every `M` cyclically consecutive columns of `\tilde{H}_{bs}` are linearly independent (in
   particular for any Vandermonde array response matrix with distinct element parameters).
-/

public section

namespace Papers.arxiv_2102_10886

open scoped ComplexConjugate Matrix Kronecker

/-! ### Case 2 (`M < N`): User Grouping and Pilot Slot Arithmetic -/

/-- Number of user groups `L = \lceil K / M \rceil = (K + M - 1) / M` in Case 2 (`M < N`,
`manuscript_SingleColumn_arxiv.tex:386`). -/
@[expose] def numUserGroups (K M : ℕ) : ℕ :=
  (K + M - 1) / M

/-- Definitional unfolding of `numUserGroups`. -/
theorem numUserGroups_def (K M : ℕ) :
    numUserGroups K M = (K + M - 1) / M :=
  rfl

/-- Number of users `M_1 = K - (L - 1) M` in the last group
(`manuscript_SingleColumn_arxiv.tex:386`). -/
@[expose] def lastGroupSize (K M : ℕ) : ℕ :=
  K - (numUserGroups K M - 1) * M

/-- Definitional unfolding of `lastGroupSize`. -/
theorem lastGroupSize_def (K M : ℕ) :
    lastGroupSize K M = K - (numUserGroups K M - 1) * M :=
  rfl

/-- Equivalence between `numUserGroups K M` and the real ceiling `\lceil K / M \rceil_+` whenever
`0 < M`. -/
theorem numUserGroups_eq_natCeil (K : ℕ) {M : ℕ} (hM : 0 < M) :
    numUserGroups K M = ⌈(K : ℝ) / (M : ℝ)⌉₊ := by
  rw [numUserGroups_def]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [Nat.div_eq_of_lt (Nat.sub_lt hM zero_lt_one)]
  · set q := (K + M - 1) / M
    have hq_pos : 0 < q := by
      have hle : M / M ≤ q := Nat.div_le_div_right (by omega)
      rwa [Nat.div_self hM] at hle
    symm
    rw [Nat.ceil_eq_iff hq_pos.ne']
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [lt_div_iff₀ hM_real, div_le_iff₀ hM_real]
    have h1 : (q - 1) * M < K := by
      have hmul : (q - 1) * M + M ≤ K + M - 1 := by
        calc
          (q - 1) * M + M = (q - 1 + 1) * M := by rw [Nat.add_mul, one_mul]
          _ = q * M := by rw [Nat.sub_add_cancel hq_pos]
          _ ≤ K + M - 1 := Nat.div_mul_le_self _ _
      omega
    have h2 : K ≤ q * M := by
      have hlt : K + M - 1 < q * M + M := Nat.lt_div_mul_add hM
      omega
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Partition of `K` users into `L = numUserGroups K M` groups (`L - 1` full groups of `M` users
and a final group of `M_1 = lastGroupSize K M` users with `1 ≤ M_1 ≤ M`,
`manuscript_SingleColumn_arxiv.tex:386`). -/
theorem userGrouping_partition {K M : ℕ} (hK : 0 < K) (hM : 0 < M) :
    (numUserGroups K M - 1) * M + lastGroupSize K M = K ∧
      0 < numUserGroups K M ∧ 0 < lastGroupSize K M ∧ lastGroupSize K M ≤ M := by
  let L := numUserGroups K M
  have hL_def : L = (K + M - 1) / M := rfl
  have hL_pos : 0 < L := by
    have hle : M / M ≤ (K + M - 1) / M := Nat.div_le_div_right (by omega)
    rwa [Nat.div_self hM, ← hL_def] at hle
  have hLM_eq : L * M = (L - 1) * M + M := by
    calc
      L * M = (L - 1 + 1) * M := by rw [Nat.sub_add_cancel hL_pos]
      _ = (L - 1) * M + M := by rw [Nat.add_mul, one_mul]
  have hmul : (L - 1) * M + M ≤ K + M - 1 := by
    rw [← hLM_eq, hL_def]
    exact Nat.div_mul_le_self _ _
  have hlt : K + M - 1 < (L - 1) * M + M + M := by
    rw [← hLM_eq, hL_def]
    exact Nat.lt_div_mul_add hM
  have hKM_sub : K + M - 1 = (K - 1) + M := by omega
  have hq_lt : (L - 1) * M < K := by
    have h1 : (L - 1) * M ≤ K - 1 := Nat.le_of_add_le_add_right (hmul.trans_eq hKM_sub)
    omega
  have hq_ge : K ≤ (L - 1) * M + M := by
    have h1 : K - 1 < (L - 1) * M + M := Nat.lt_of_add_lt_add_right (hKM_sub.symm.trans_lt hlt)
    omega
  rw [lastGroupSize_def]
  change (L - 1) * M + (K - (L - 1) * M) = K ∧
    0 < L ∧ 0 < K - (L - 1) * M ∧ K - (L - 1) * M ≤ M
  omega

/-- Explicit bijection partitioning `Fin K` into `L - 1` full groups of size `M` and one last
group of size `M_1 = lastGroupSize K M`. -/
def userGroupingEquiv {K M : ℕ} (hK : 0 < K) (hM : 0 < M) :
    Fin K ≃ (Fin (numUserGroups K M - 1) × Fin M) ⊕ Fin (lastGroupSize K M) :=
  (finCongr (userGrouping_partition hK hM).1.symm).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))

/-- Global user index `(l - 1) M + j` for user `j : Fin M` in full group
`l : Fin (numUserGroups K M - 1)`. -/
def fullGroupUserIdx {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (l : Fin (numUserGroups K M - 1)) (j : Fin M) : Fin K :=
  (userGroupingEquiv hK hM).symm (Sum.inl (l, j))

/-- Global user index `(L - 1) M + j` for user `j : Fin (lastGroupSize K M)` in the final group. -/
def lastGroupUserIdx {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (j : Fin (lastGroupSize K M)) : Fin K :=
  (userGroupingEquiv hK hM).symm (Sum.inr j)

@[simp]
theorem fullGroupUserIdx_val {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (l : Fin (numUserGroups K M - 1)) (j : Fin M) :
    (fullGroupUserIdx hK hM l j : ℕ) = (l : ℕ) * M + (j : ℕ) := by
  simp only [fullGroupUserIdx, userGroupingEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Equiv.symm_symm, Sum.map_inl, finCongr_symm, finCongr_apply, Fin.val_cast]
  change (j : ℕ) + M * (l : ℕ) = (l : ℕ) * M + (j : ℕ)
  ring

@[simp]
theorem lastGroupUserIdx_val {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (j : Fin (lastGroupSize K M)) :
    (lastGroupUserIdx hK hM j : ℕ) = (numUserGroups K M - 1) * M + (j : ℕ) := by
  simp only [lastGroupUserIdx, userGroupingEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Sum.map_inr, finCongr_symm,
    finCongr_apply, Fin.val_cast]
  rfl

theorem fullGroupUserIdx_injective {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (l : Fin (numUserGroups K M - 1)) :
    Function.Injective (fullGroupUserIdx hK hM l) := by
  intro j₁ j₂ h
  have hinj := (userGroupingEquiv hK hM).symm.injective h
  exact Prod.ext_iff.mp (Sum.inl.inj hinj) |>.2

theorem lastGroupUserIdx_injective {K M : ℕ} (hK : 0 < K) (hM : 0 < M) :
    Function.Injective (lastGroupUserIdx hK hM) := by
  intro j₁ j₂ h
  exact Sum.inr.inj ((userGroupingEquiv hK hM).symm.injective h)

/-- Total Case 2 (`M < N`) pilot slot identity in `ℕ` using `Nat.ceil`:
`(L - 1) N + \lceil M_1 N / M \rceil_+ = \lceil K N / M \rceil_+`
(`manuscript_SingleColumn_arxiv.tex:512`). -/
theorem caseTwoTotalPilotSlots_eq {K M : ℕ} (N : ℕ) (hK : 0 < K) (hM : 0 < M) :
    (numUserGroups K M - 1) * N +
        ⌈((lastGroupSize K M * N : ℕ) : ℝ) / (M : ℝ)⌉₊ =
      ⌈((K * N : ℕ) : ℝ) / (M : ℝ)⌉₊ := by
  obtain ⟨hpart, _, _, _⟩ := userGrouping_partition hK hM
  set L := numUserGroups K M
  set M₁ := lastGroupSize K M
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hdiv :
      ((K * N : ℕ) : ℝ) / (M : ℝ) =
        ((M₁ * N : ℕ) : ℝ) / (M : ℝ) + (((L - 1) * N : ℕ) : ℝ) := by
    have hkn :
        ((K * N : ℕ) : ℝ) = ((M₁ * N : ℕ) : ℝ) + (((L - 1) * N : ℕ) : ℝ) * (M : ℝ) := by
      exact_mod_cast (by
        calc
          K * N = ((L - 1) * M + M₁) * N := by rw [hpart]
          _ = M₁ * N + (L - 1) * N * M := by ring)
    rw [hkn, add_div, mul_div_cancel_right₀ _ hM0]
  rw [hdiv, Nat.ceil_add_natCast (by positivity), add_comm]

/-- Total Case 2 (`M < N`) pilot slot identity in `ℕ` using `numUserGroups`:
`(L - 1) N + numUserGroups (M_1 N) M = numUserGroups (K N) M`. -/
theorem caseTwoTotalPilotSlots_div_eq {K M : ℕ} (N : ℕ) (hK : 0 < K) (hM : 0 < M) :
    (numUserGroups K M - 1) * N + numUserGroups (lastGroupSize K M * N) M =
      numUserGroups (K * N) M := by
  rw [numUserGroups_eq_natCeil (lastGroupSize K M * N) hM,
    numUserGroups_eq_natCeil (K * N) hM]
  exact caseTwoTotalPilotSlots_eq N hK hM

/-- Total Case 2 (`M < N`) pilot slot identity in `ℝ`:
`(L - 1) N + \lceil M_1 N / M \rceil_+ = \lceil K N / M \rceil_+`
(`manuscript_SingleColumn_arxiv.tex:512`). -/
theorem caseTwoTotalPilotSlots_real_eq {K M : ℕ} (N : ℕ) (hK : 0 < K) (hM : 0 < M) :
    ((numUserGroups K M : ℝ) - 1) * (N : ℝ) +
        (⌈((lastGroupSize K M : ℝ) * (N : ℝ)) / (M : ℝ)⌉₊ : ℝ) =
      (⌈((K : ℝ) * (N : ℝ)) / (M : ℝ)⌉₊ : ℝ) := by
  obtain ⟨_, hL_pos, _, _⟩ := userGrouping_partition hK hM
  have hnat :
      (((numUserGroups K M - 1) * N +
          ⌈((lastGroupSize K M * N : ℕ) : ℝ) / (M : ℝ)⌉₊ : ℕ) : ℝ) =
        ((⌈((K * N : ℕ) : ℝ) / (M : ℝ)⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast caseTwoTotalPilotSlots_eq N hK hM
  push_cast [hL_pos] at hnat
  exact hnat

/-- Pilot-slot dimension bounds for Case 2 Step 2 (`M < N` with `0 < M` implies
`0 < M ≤ N ≤ N`, `manuscript_SingleColumn_arxiv.tex:425`). -/
theorem caseTwoStepTwo_slot_bounds {M N : ℕ} (hM : 0 < M) (hMN : M < N) :
    0 < M ∧ M ≤ N ∧ N ≤ N :=
  ⟨hM, le_of_lt hMN, le_rfl⟩

/-- Pilot-slot dimension bounds for Case 2 Step 3 (`0 < M < N`, `0 < K`,
`M_1 = lastGroupSize K M`, `N_1 = (M_1 N + M - 1) / M` implies `0 < M_1 ≤ N_1 ≤ N`,
`manuscript_SingleColumn_arxiv.tex:492`). -/
theorem caseTwoStepThree_slot_bounds {M N K : ℕ} (hM : 0 < M) (hMN : M < N) (hK : 0 < K) :
    let M₁ := lastGroupSize K M
    let N₁ := (M₁ * N + M - 1) / M
    0 < M₁ ∧ M₁ ≤ N₁ ∧ N₁ ≤ N := by
  obtain ⟨_, _, hM₁_pos, hM₁_le⟩ := userGrouping_partition hK hM
  refine ⟨hM₁_pos, ?_, ?_⟩
  · have hmul_le : lastGroupSize K M * M ≤ lastGroupSize K M * N + M - 1 := by
      have h1 : lastGroupSize K M * M ≤ lastGroupSize K M * N :=
        Nat.mul_le_mul_left _ (le_of_lt hMN)
      have h2 : 1 ≤ lastGroupSize K M * N := Nat.mul_pos hM₁_pos (lt_trans hM hMN)
      omega
    calc
      lastGroupSize K M = (lastGroupSize K M * M) / M := (Nat.mul_div_cancel _ hM).symm
      _ ≤ (lastGroupSize K M * N + M - 1) / M := Nat.div_le_div_right hmul_le
  · have hsub1 : lastGroupSize K M * N + M - 1 = lastGroupSize K M * N + (M - 1) := by
      have hpos : 1 ≤ lastGroupSize K M * N := Nat.mul_pos hM₁_pos (lt_trans hM hMN)
      omega
    have hsub2 : M * N + M - 1 = M * N + (M - 1) := by
      have hpos : 1 ≤ M * N := Nat.mul_pos hM (lt_trans hM hMN)
      omega
    have hdiv_le : (lastGroupSize K M * N + M - 1) / M ≤ (M * N + M - 1) / M := by
      rw [hsub1, hsub2]
      exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right N hM₁_le) (M - 1))
    have hMN_eq : (M * N + M - 1) / M = N := by
      rw [hsub2, Nat.mul_add_div hM, Nat.div_eq_of_lt (Nat.sub_lt hM zero_lt_one), add_zero]
    exact hdiv_le.trans_eq hMN_eq

/-! ### Case 2 (`M < N`): Stacked Kronecker Sensing Matrix and Sign-Invariant LS Estimation -/

/-- Stacked Kronecker sensing matrix `B ∈ ℂ^{(τ M) × (mUsers N)}` whose `t`-th `M × (mUsers N)`
block row is `x_t^T \otimes (H_{bs} \mathrm{diag}(v_t))`, where `x_t` is column `t` of `X` and
`v_t` is column `t` of `V` (`manuscript_SingleColumn_arxiv.tex:398-403, 461-467`). -/
@[expose] def groupSensingMatrix {M N mUsers τ : ℕ} (H_bs : Matrix (Fin M) (Fin N) ℂ)
    (X : Matrix (Fin mUsers) (Fin τ) ℂ) (V : Matrix (Fin N) (Fin τ) ℂ) :
    Matrix (Fin (τ * M)) (Fin (mUsers * N)) ℂ :=
  Matrix.of fun r c ↦
    let tm := finProdFinEquiv.symm r
    let kn := finProdFinEquiv.symm c
    ((Matrix.of fun (_ : Fin 1) (k : Fin mUsers) ↦ X k tm.1) ⊗ₖ
      (H_bs * Matrix.diagonal fun n ↦ V n tm.1)) (0, tm.2) kn

/-- Definitional unfolding of `groupSensingMatrix`. -/
theorem groupSensingMatrix_def {M N mUsers τ : ℕ} (H_bs : Matrix (Fin M) (Fin N) ℂ)
    (X : Matrix (Fin mUsers) (Fin τ) ℂ) (V : Matrix (Fin N) (Fin τ) ℂ) :
    groupSensingMatrix H_bs X V =
      Matrix.of fun r c ↦
        let tm := finProdFinEquiv.symm r
        let kn := finProdFinEquiv.symm c
        ((Matrix.of fun (_ : Fin 1) (k : Fin mUsers) ↦ X k tm.1) ⊗ₖ
          (H_bs * Matrix.diagonal fun n ↦ V n tm.1)) (0, tm.2) kn :=
  rfl

@[simp, grind =]
theorem groupSensingMatrix_apply {M N mUsers τ : ℕ} (H_bs : Matrix (Fin M) (Fin N) ℂ)
    (X : Matrix (Fin mUsers) (Fin τ) ℂ) (V : Matrix (Fin N) (Fin τ) ℂ)
    (t : Fin τ) (m : Fin M) (k : Fin mUsers) (n : Fin N) :
    groupSensingMatrix H_bs X V (finProdFinEquiv (t, m)) (finProdFinEquiv (k, n)) =
      X k t * (H_bs m n * V n t) := by
  simp only [groupSensingMatrix_def, Matrix.of_apply, Equiv.symm_apply_apply,
    Matrix.kronecker_apply, Matrix.mul_diagonal]

/-- Vertically stack `mUsers` IRS-to-user channel vectors `h_k ∈ ℂ^N` into a single vector in
`ℂ^{mUsers * N}` (`manuscript_SingleColumn_arxiv.tex:403-410, 468-476`). -/
@[expose] def stackUserIRSChannels {mUsers N : ℕ} (h : Fin mUsers → Fin N → ℂ) :
    Fin (mUsers * N) → ℂ :=
  fun c ↦
    let kn := finProdFinEquiv.symm c
    h kn.1 kn.2

/-- Definitional unfolding of `stackUserIRSChannels`. -/
theorem stackUserIRSChannels_def {mUsers N : ℕ} (h : Fin mUsers → Fin N → ℂ) :
    stackUserIRSChannels h = fun c ↦
      let kn := finProdFinEquiv.symm c
      h kn.1 kn.2 :=
  rfl

@[simp, grind =]
theorem stackUserIRSChannels_apply {mUsers N : ℕ} (h : Fin mUsers → Fin N → ℂ)
    (k : Fin mUsers) (n : Fin N) :
    stackUserIRSChannels h (finProdFinEquiv (k, n)) = h k n := by
  simp only [stackUserIRSChannels_def, Equiv.symm_apply_apply]

/-- Extract user `k`'s `N`-element IRS-to-user channel vector from a stacked group vector in
`ℂ^{mUsers * N}`. -/
@[expose] def extractGroupUserIRS {mUsers N : ℕ} (h_group : Fin (mUsers * N) → ℂ) (k : Fin mUsers) :
    Fin N → ℂ :=
  fun n ↦ h_group (finProdFinEquiv (k, n))

/-- Definitional unfolding of `extractGroupUserIRS`. -/
theorem extractGroupUserIRS_def {mUsers N : ℕ} (h_group : Fin (mUsers * N) → ℂ)
    (k : Fin mUsers) :
    extractGroupUserIRS h_group k = fun n ↦ h_group (finProdFinEquiv (k, n)) :=
  rfl

@[simp, grind =]
theorem extractGroupUserIRS_apply {mUsers N : ℕ} (h_group : Fin (mUsers * N) → ℂ)
    (k : Fin mUsers) (n : Fin N) :
    extractGroupUserIRS h_group k n = h_group (finProdFinEquiv (k, n)) :=
  rfl

@[simp]
theorem extractGroupUserIRS_stackUserIRSChannels {mUsers N : ℕ}
    (h : Fin mUsers → Fin N → ℂ) (k : Fin mUsers) :
    extractGroupUserIRS (stackUserIRSChannels h) k = h k := by
  ext n
  simp

@[simp]
theorem stackUserIRSChannels_extractGroupUserIRS {mUsers N : ℕ}
    (h_group : Fin (mUsers * N) → ℂ) :
    stackUserIRSChannels (extractGroupUserIRS h_group) = h_group := by
  ext c
  rcases finProdFinEquiv.surjective c with ⟨⟨k, n⟩, rfl⟩
  simp

/-- Block-row action of `groupSensingMatrix`:
`(B h_group)_{(t, m)} = \sum_{k=1}^{mUsers} x_{k, t} (H_{bs} \mathrm{diag}(h_k) v_t)_m`
(`manuscript_SingleColumn_arxiv.tex:389-418, 450-486`). -/
theorem groupSensingMatrix_mulVec_stackUserIRSChannels {M N mUsers τ : ℕ}
    (H_bs : Matrix (Fin M) (Fin N) ℂ) (X : Matrix (Fin mUsers) (Fin τ) ℂ)
    (V : Matrix (Fin N) (Fin τ) ℂ) (h : Fin mUsers → Fin N → ℂ)
    (t : Fin τ) (m : Fin M) :
    (groupSensingMatrix H_bs X V).mulVec (stackUserIRSChannels h) (finProdFinEquiv (t, m)) =
      ∑ k : Fin mUsers, X k t * (H_bs * Matrix.diagonal (h k)).mulVec (fun n ↦ V n t) m := by
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [groupSensingMatrix_apply, stackUserIRSChannels_apply, Matrix.mul_diagonal]
  ring

/-- Right-diagonal column scaling of `groupSensingMatrix`:
`groupSensingMatrix (H_{bs} \mathrm{diag}(d)) X V` equals
`groupSensingMatrix H_bs X V * Matrix.diagonal (1_{mUsers} \otimes d)`. -/
theorem groupSensingMatrix_mul_diagonal {M N mUsers τ : ℕ}
    (H_bs : Matrix (Fin M) (Fin N) ℂ) (X : Matrix (Fin mUsers) (Fin τ) ℂ)
    (V : Matrix (Fin N) (Fin τ) ℂ) (d : Fin N → ℂ) :
    groupSensingMatrix (H_bs * Matrix.diagonal d) X V =
      groupSensingMatrix H_bs X V *
        Matrix.diagonal (fun c ↦ d (finProdFinEquiv.symm c).2) := by
  ext r c
  rcases finProdFinEquiv.surjective r with ⟨⟨t, m⟩, rfl⟩
  rcases finProdFinEquiv.surjective c with ⟨⟨k, n⟩, rfl⟩
  simp only [Matrix.mul_diagonal, groupSensingMatrix_apply, Equiv.symm_apply_apply]
  ring

/-- Case 2 (`M < N`) least-squares group IRS-user vector estimate
`\hat{h}_l = \frac{1}{\sqrt{p}} (B^H B)^{-1} B^H \bar{y}_{4, l}`
(`manuscript_SingleColumn_arxiv.tex:421-423, 488-490`, `\label{h_ruk_est_2}`,
`\label{h_ruk_est_3}`). -/
@[expose] noncomputable def caseTwoGroupIRSEst {R C : ℕ} (p : ℝ) (B : Matrix (Fin R) (Fin C) ℂ)
    (y_bar : Fin R → ℂ) : Fin C → ℂ :=
  lsLeftEstimateVec p B y_bar

/-- Definitional unfolding of `caseTwoGroupIRSEst`. -/
theorem caseTwoGroupIRSEst_def {R C : ℕ} (p : ℝ) (B : Matrix (Fin R) (Fin C) ℂ)
    (y_bar : Fin R → ℂ) :
    caseTwoGroupIRSEst p B y_bar =
      ((1 / Real.sqrt p : ℝ) : ℂ) • ((lsLeftInverse B).mulVec y_bar) :=
  rfl

/-- Embed a group pilot vector `x_group : Fin mUsers → ℂ` into `Fin K → ℂ` along an injective
user-index map `userIdx : Fin mUsers → Fin K` (setting non-group users to `0`). -/
def embedGroupPilots {K mUsers : ℕ} (userIdx : Fin mUsers → Fin K)
    (x_group : Fin mUsers → ℂ) : Fin K → ℂ :=
  fun k_all ↦ ∑ k : Fin mUsers, if userIdx k = k_all then x_group k else 0

/-- Vertically stack `τ` BS received signal vectors `y_t ∈ ℂ^M` into a single vector in
`ℂ^{τ * M}` (`manuscript_SingleColumn_arxiv.tex:391-397, 452-459`). -/
def stackSlotSignals {M τ : ℕ} (y : Fin τ → Fin M → ℂ) : Fin (τ * M) → ℂ :=
  fun r ↦
    let tm := finProdFinEquiv.symm r
    y tm.1 tm.2

@[simp, grind =]
theorem stackSlotSignals_apply {M τ : ℕ} (y : Fin τ → Fin M → ℂ) (t : Fin τ) (m : Fin M) :
    stackSlotSignals y (finProdFinEquiv (t, m)) = y t m := by
  simp only [stackSlotSignals, Equiv.symm_apply_apply]

/-- Equivalence between the stacked direct-link-cancelled BS signal vector `\bar{y}_{4, l}` and
the Kronecker sensing model `\sqrt{p} B h_group + \bar{z}_{4, l}`
(`manuscript_SingleColumn_arxiv.tex:389-418, 450-486`, `\label{y_case2}`, `\label{y_case2_2}`). -/
theorem stackSlotSignals_irsOnBSReduced_eq {M N K mUsers τ : ℕ}
    (ch : AnchorIRSChannels M N K) (p : ℝ) (v : Fin τ → IRSReflection N)
    (X : Matrix (Fin mUsers) (Fin τ) ℂ) (z : Fin τ → Fin M → ℂ)
    (h_bu_hat : Fin K → Fin M → ℂ) (userIdx : Fin mUsers → Fin K) :
    let V : Matrix (Fin N) (Fin τ) ℂ := Matrix.of fun n t ↦ (v t).vec n
    let h_group := stackUserIRSChannels fun k ↦ ch.irsToUser (userIdx k)
    let z_bar := stackSlotSignals fun t ↦
      z t + (Real.sqrt p : ℂ) •
        (∑ k_all : Fin K, embedGroupPilots userIdx (fun k ↦ X k t) k_all •
          (ch.bsToUser k_all - h_bu_hat k_all))
    stackSlotSignals
        (fun t ↦ irsOnBSReduced ch p (v t) (embedGroupPilots userIdx (fun k ↦ X k t)) (z t)
          h_bu_hat) =
      (Real.sqrt p : ℂ) • (groupSensingMatrix ch.bsToIRS X V).mulVec h_group + z_bar := by
  dsimp only
  ext r
  rcases finProdFinEquiv.surjective r with ⟨⟨t, m⟩, rfl⟩
  simp only [stackSlotSignals_apply, irsOnBSReduced_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    groupSensingMatrix_mulVec_stackUserIRSChannels]
  have hsum :
      (∑ k_all : Fin K,
        embedGroupPilots userIdx (fun k ↦ X k t) k_all •
          (ch.cascadedBSIRSUser k_all).mulVec (v t).vec) m =
        ∑ k : Fin mUsers,
          X k t * (ch.bsToIRS * Matrix.diagonal (ch.irsToUser (userIdx k))).mulVec
            (fun n ↦ (Matrix.of fun n₁ t₁ ↦ (v t₁).vec n₁) n t) m := by
    simp only [embedGroupPilots, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (userIdx k)]
    · simp [ch.cascadedBSIRSUser_def, IRSReflection.vec_def]
    · intro k_all _ hk_all
      simp [Ne.symm hk_all]
    · intro hk_mem
      exact False.elim (hk_mem (Finset.mem_univ (userIdx k)))
  rw [hsum]

/-- Sign-invariant exact cascaded channel recovery in Case 2 (`M < N`):
if `B = groupSensingMatrix \tilde{H}_{bs} X V` has full column rank (`IsUnit (B^H B).det`), then
for every user `k` in the group,
`\tilde{H}_{bs} \mathrm{diag}(\hat{h}_{su_k}) = H_{bsu_{userIdx k}}`
regardless of the column sign ambiguity in `\tilde{H}_{bs}`
(`manuscript_SingleColumn_arxiv.tex:443-446, 507-511`). -/
theorem caseTwoGroupCascadedEst_exact {M N K mUsers τ : ℕ}
    (ch : AnchorIRSChannels M N K) (m₀ : Fin M)
    (hm₀ : ∀ n : Fin N, ch.cascadedBSIRSA1 m₀ n ≠ 0)
    {p : ℝ} (hp : 0 < p)
    (X : Matrix (Fin mUsers) (Fin τ) ℂ) (v : Fin τ → IRSReflection N)
    (userIdx : Fin mUsers → Fin K)
    (hB :
      let H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
      let V : Matrix (Fin N) (Fin τ) ℂ := Matrix.of fun n t ↦ (v t).vec n
      let B := groupSensingMatrix H_tilde X V
      IsUnit (Bᴴ * B).det) :
    let H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
    let V : Matrix (Fin N) (Fin τ) ℂ := Matrix.of fun n t ↦ (v t).vec n
    let B := groupSensingMatrix H_tilde X V
    let y_bar := stackSlotSignals fun t ↦
      irsOnBSReduced ch p (v t) (embedGroupPilots userIdx (fun k ↦ X k t)) 0 ch.bsToUser
    let h_hat := caseTwoGroupIRSEst p B y_bar
    ∀ k : Fin mUsers,
      H_tilde * Matrix.diagonal (extractGroupUserIRS h_hat k) =
        ch.cascadedBSIRSUser (userIdx k) := by
  dsimp only at hB ⊢
  rcases exists_signVec_bsToIRS_eq_candidateBSIRS ch m₀ hm₀ with ⟨e, he⟩
  set H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
  set V : Matrix (Fin N) (Fin τ) ℂ := Matrix.of fun n t ↦ (v t).vec n
  set B := groupSensingMatrix H_tilde X V
  have hy :
      (stackSlotSignals fun t ↦
        irsOnBSReduced ch p (v t) (embedGroupPilots userIdx (fun k ↦ X k t)) 0 ch.bsToUser) =
        (Real.sqrt p : ℂ) • B.mulVec (stackUserIRSChannels fun k ↦
          (Matrix.diagonal fun n ↦ ((e n : ℤ) : ℂ)).mulVec (ch.irsToUser (userIdx k))) := by
    have hred := stackSlotSignals_irsOnBSReduced_eq ch p v X 0 ch.bsToUser userIdx
    dsimp only at hred
    simp only [Pi.zero_apply, sub_self, smul_zero, Finset.sum_const_zero, add_zero] at hred
    have hzero :
        (stackSlotSignals fun _ : Fin τ ↦ (0 : Fin M → ℂ)) = 0 := by
      ext r; rcases finProdFinEquiv.surjective r with ⟨⟨t, m⟩, rfl⟩; simp
    rw [hzero, add_zero] at hred
    rw [hred, he, signCandidateBSIRS_def, groupSensingMatrix_mul_diagonal, ← Matrix.mulVec_mulVec]
    congr 2
    ext c; rcases finProdFinEquiv.surjective c with ⟨⟨k, n⟩, rfl⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Equiv.symm_apply_apply,
      stackUserIRSChannels_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [hy]
  have hest := lsLeftEstimateVec_noiseless hp B
    (stackUserIRSChannels fun k ↦
      (Matrix.diagonal fun n ↦ ((e n : ℤ) : ℂ)).mulVec (ch.irsToUser (userIdx k))) hB
  intro k
  rw [caseTwoGroupIRSEst, hest, extractGroupUserIRS_stackUserIRSChannels,
    ch.cascadedBSIRSUser_def, he]
  ext m n
  simp only [Matrix.mul_diagonal, Matrix.mulVec_diagonal, signCandidateBSIRS_def]
  ring

/-- Repaired horizontal block matrix
`(1_{mUsers}^T \otimes \tilde{H}_{bs}) \mathrm{diag}(\hat{h}_l)` of dimensions `M × (mUsers * N)`
for Eqs. (23) and (25) (`manuscript_SingleColumn_arxiv.tex:444-446, 508-511`). -/
@[expose] def repairedGroupCascadedMatrix {M N mUsers : ℕ} (H_tilde : Matrix (Fin M) (Fin N) ℂ)
    (h_hat : Fin (mUsers * N) → ℂ) : Matrix (Fin M) (Fin (mUsers * N)) ℂ :=
  Matrix.reindex (finProdFinEquiv.trans (Fin.castOrderIso (one_mul M)).toEquiv) finProdFinEquiv
    ((Matrix.of fun (_ : Fin 1) (_ : Fin mUsers) ↦ (1 : ℂ)) ⊗ₖ H_tilde) *
    Matrix.diagonal h_hat

/-- Definitional unfolding of `repairedGroupCascadedMatrix`. -/
theorem repairedGroupCascadedMatrix_def {M N mUsers : ℕ} (H_tilde : Matrix (Fin M) (Fin N) ℂ)
    (h_hat : Fin (mUsers * N) → ℂ) :
    repairedGroupCascadedMatrix H_tilde h_hat =
      Matrix.reindex (finProdFinEquiv.trans (Fin.castOrderIso (one_mul M)).toEquiv) finProdFinEquiv
        ((Matrix.of fun (_ : Fin 1) (_ : Fin mUsers) ↦ (1 : ℂ)) ⊗ₖ H_tilde) *
        Matrix.diagonal h_hat :=
  rfl

/-- Block-column characterization of `repairedGroupCascadedMatrix`: the `k`-th `M × N` horizontal
block of `(1_{mUsers}^T \otimes \tilde{H}_{bs}) \mathrm{diag}(\hat{h}_l)` equals
`\tilde{H}_{bs} \mathrm{diag}(\hat{h}_{su_k})`
(`manuscript_SingleColumn_arxiv.tex:444-446, 508-511`). -/
theorem repairedGroupCascadedMatrix_mul_diagonal {M N mUsers : ℕ}
    (H_tilde : Matrix (Fin M) (Fin N) ℂ) (h_hat : Fin (mUsers * N) → ℂ)
    (k : Fin mUsers) (m : Fin M) (n : Fin N) :
    repairedGroupCascadedMatrix H_tilde h_hat m (finProdFinEquiv (k, n)) =
      (H_tilde * Matrix.diagonal (extractGroupUserIRS h_hat k)) m n := by
  simp only [repairedGroupCascadedMatrix_def, Matrix.mul_diagonal, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  have h0m :
      (finProdFinEquiv (m := 1) (n := M)).symm
          ((Fin.castOrderIso (one_mul M)).toEquiv.symm m) = (0, m) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext
    change (m : ℕ) = (m : ℕ) + M * (0 : ℕ)
    ring
  rw [h0m, Matrix.kronecker_apply, Matrix.of_apply, one_mul, extractGroupUserIRS_apply]

/-- Under the hypotheses of `caseTwoGroupCascadedEst_exact`, `repairedGroupCascadedMatrix`
recovers `[H_{bsu_{userIdx 1}}, ..., H_{bsu_{userIdx mUsers}}]` horizontally without ambiguity. -/
theorem repairedGroupCascadedMatrix_exact {M N K mUsers τ : ℕ}
    (ch : AnchorIRSChannels M N K) (m₀ : Fin M)
    (hm₀ : ∀ n : Fin N, ch.cascadedBSIRSA1 m₀ n ≠ 0)
    {p : ℝ} (hp : 0 < p)
    (X : Matrix (Fin mUsers) (Fin τ) ℂ) (v : Fin τ → IRSReflection N)
    (userIdx : Fin mUsers → Fin K)
    (hB :
      let H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
      let V : Matrix (Fin N) (Fin τ) ℂ := Matrix.of fun n t ↦ (v t).vec n
      let B := groupSensingMatrix H_tilde X V
      IsUnit (Bᴴ * B).det) :
    let H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
    let V : Matrix (Fin N) (Fin τ) ℂ := Matrix.of fun n t ↦ (v t).vec n
    let B := groupSensingMatrix H_tilde X V
    let y_bar := stackSlotSignals fun t ↦
      irsOnBSReduced ch p (v t) (embedGroupPilots userIdx (fun k ↦ X k t)) 0 ch.bsToUser
    let h_hat := caseTwoGroupIRSEst p B y_bar
    ∀ (k : Fin mUsers) (m : Fin M) (n : Fin N),
      repairedGroupCascadedMatrix H_tilde h_hat m (finProdFinEquiv (k, n)) =
        ch.cascadedBSIRSUser (userIdx k) m n := by
  dsimp only
  intro k m n
  rw [repairedGroupCascadedMatrix_mul_diagonal,
    caseTwoGroupCascadedEst_exact ch m₀ hm₀ hp X v userIdx hB k]

/-! ### Full-Column-Rank Proof for the DFT Training Design -/

private lemma dotProduct_star_self_eq_zero {R : ℕ} {w : Fin R → ℂ}
    (hw : dotProduct (star w) w = 0) : w = 0 := by
  have hre : (∑ r : Fin R, Complex.normSq (w r)) = 0 := by
    have h0 := congr_arg Complex.re hw
    simp only [dotProduct, Complex.re_sum] at h0
    convert h0 using 2 with r
    simp only [Complex.normSq_apply, Complex.mul_re, Pi.star_apply, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ Complex.normSq_nonneg (w r))] at hre
  ext r
  exact Complex.normSq_eq_zero.mp (hre r (Finset.mem_univ r))

/-- Full-column-rank equivalence for complex matrices: `det (B^H B)` is a unit if and only if
`B.mulVec` is injective. -/
theorem isUnit_det_conjTranspose_mul_iff_injective_mulVec {R C : ℕ}
    (B : Matrix (Fin R) (Fin C) ℂ) :
    IsUnit (Bᴴ * B).det ↔ Function.Injective B.mulVec := by
  constructor
  · intro hB
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit] at hB
    refine (injective_iff_map_eq_zero B.mulVecLin).mpr fun z hz ↦ ?_
    have hBB : (Bᴴ * B).mulVec z = (Bᴴ * B).mulVec 0 := by
      have hz' : B.mulVec z = 0 := hz
      rw [← Matrix.mulVec_mulVec, hz', Matrix.mulVec_zero, Matrix.mulVec_zero]
    exact hB hBB
  · intro hB
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Bᴴ * B).mulVecLin).mpr fun z hz ↦ ?_
    have hdot : dotProduct (star (B.mulVec z)) (B.mulVec z) = 0 := by
      have h0 : dotProduct (star z) ((Bᴴ * B).mulVec z) = 0 := by
        change dotProduct (star z) ((Bᴴ * B).mulVecLin z) = 0
        rw [hz, dotProduct_zero]
      have heq :
          dotProduct (star (B.mulVec z)) (B.mulVec z) =
            dotProduct (star z) ((Bᴴ * B).mulVec z) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2
          ext c₁
          rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c₁ _
        apply Finset.sum_congr rfl; intro c₂ _
        apply Finset.sum_congr rfl; intro r _
        ring
      rw [heq, h0]
    have hBz : B.mulVec z = 0 := dotProduct_star_self_eq_zero hdot
    exact hB (hBz.trans (Matrix.mulVec_zero B).symm)

private lemma isUnit_det_groupSensingMatrix_of_left_inj {M N mUsers τ : ℕ}
    (H_tilde : Matrix (Fin M) (Fin N) ℂ)
    (X : Matrix (Fin mUsers) (Fin τ) ℂ)
    (V : Matrix (Fin N) (Fin τ) ℂ)
    (hH : Function.Injective H_tilde.mulVec)
    (hX : Function.Injective Xᵀ.mulVec)
    (hV : ∀ (n : Fin N) (t : Fin τ), V n t ≠ 0) :
    IsUnit ((groupSensingMatrix H_tilde X V)ᴴ * groupSensingMatrix H_tilde X V).det := by
  rw [isUnit_det_conjTranspose_mul_iff_injective_mulVec]
  refine (injective_iff_map_eq_zero (groupSensingMatrix H_tilde X V).mulVecLin).mpr fun z hz ↦ ?_
  have h1 : ∀ (t : Fin τ) (n : Fin N),
      V n t * (∑ k : Fin mUsers, X k t * z (finProdFinEquiv (k, n))) = 0 := by
    intro t
    have hHt :
        H_tilde.mulVec
            (fun n ↦ V n t * (∑ k : Fin mUsers, X k t * z (finProdFinEquiv (k, n)))) = 0 := by
      ext m
      have htm : (groupSensingMatrix H_tilde X V).mulVec z (finProdFinEquiv (t, m)) = 0 :=
        congr_fun hz (finProdFinEquiv (t, m))
      calc
        H_tilde.mulVec
            (fun n ↦ V n t * (∑ k : Fin mUsers, X k t * z (finProdFinEquiv (k, n)))) m =
            ∑ n : Fin N,
              H_tilde m n * (V n t * (∑ k : Fin mUsers, X k t * z (finProdFinEquiv (k, n)))) :=
          rfl
        _ = ∑ n : Fin N, ∑ k : Fin mUsers,
              (X k t * (H_tilde m n * V n t)) * z (finProdFinEquiv (k, n)) := by
            simp_rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro n _
            apply Finset.sum_congr rfl; intro k _
            ring
        _ = ∑ k : Fin mUsers, ∑ n : Fin N,
              groupSensingMatrix H_tilde X V (finProdFinEquiv (t, m)) (finProdFinEquiv (k, n)) *
                z (finProdFinEquiv (k, n)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            apply Finset.sum_congr rfl; intro n _
            rw [groupSensingMatrix_apply]
        _ = (groupSensingMatrix H_tilde X V).mulVec z (finProdFinEquiv (t, m)) := by
            rw [Matrix.mulVec, dotProduct,
              ← (finProdFinEquiv (m := mUsers) (n := N)).sum_comp, Fintype.sum_prod_type]
        _ = 0 := htm
    exact congr_fun (hH (hHt.trans (Matrix.mulVec_zero H_tilde).symm))
  have h2 : ∀ (n : Fin N) (t : Fin τ),
      (∑ k : Fin mUsers, X k t * z (finProdFinEquiv (k, n))) = 0 :=
    fun n t ↦ (mul_eq_zero.mp (h1 t n)).resolve_left (hV n t)
  have h3 : ∀ (k : Fin mUsers) (n : Fin N), z (finProdFinEquiv (k, n)) = 0 := by
    intro k n
    have hXn : Xᵀ.mulVec (fun k₁ ↦ z (finProdFinEquiv (k₁, n))) = 0 := by
      ext t
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h2 n t
    exact congr_fun (hX (hXn.trans (Matrix.mulVec_zero Xᵀ).symm)) k
  ext c
  rcases finProdFinEquiv.surjective c with ⟨⟨k, n⟩, rfl⟩
  exact h3 k n

private lemma injective_transpose_mulVec_dftRectMatrix {R τ : ℕ}
    (hτ : 0 < τ) (hRτ : R ≤ τ) :
    Function.Injective (dftRectMatrix R τ τ)ᵀ.mulVec := by
  refine (injective_iff_map_eq_zero (dftRectMatrix R τ τ)ᵀ.mulVecLin).mpr fun w hw ↦ ?_
  have hwt : ∀ t : Fin τ, (dftRectMatrix R τ τ)ᵀ.mulVec w t = 0 := fun t ↦ congr_fun hw t
  have hXX : dftRectMatrix R τ τ * (dftRectMatrix R τ τ)ᴴ =
      (τ : ℂ) • (1 : Matrix (Fin R) (Fin R) ℂ) :=
    dftRectMatrix_mul_conjTranspose hτ hRτ
  ext k₀
  have hdot :
      (∑ t : Fin τ,
        ((dftRectMatrix R τ τ)ᵀ.mulVec w t) * star (dftRectMatrix R τ τ k₀ t)) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [hwt t, zero_mul]
  have htau_w : (τ : ℂ) * w k₀ = 0 := by
    rw [← hdot]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hdiag :
        (∑ k : Fin R, (dftRectMatrix R τ τ * (dftRectMatrix R τ τ)ᴴ) k k₀ * w k) =
          (τ : ℂ) * w k₀ := by
      rw [hXX]
      simp [Matrix.smul_apply, Matrix.one_apply]
    rw [← hdiag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.conjTranspose_apply]
    ring
  exact (mul_eq_zero.mp htau_w).resolve_left (Nat.cast_ne_zero.mpr hτ.ne')

/-- Full-column-rank nonsingularity of `B^H B` for the DFT training design
`X = dftRectMatrix mUsers τ τ` and `V = dftRectMatrix N τ N` whenever `0 < mUsers ≤ τ` and
`\tilde{H}_{bs}` has injective `mulVec` (`manuscript_SingleColumn_arxiv.tex:425-442, 492-506`). -/
theorem isUnit_det_groupSensingMatrix_dft {M N mUsers τ : ℕ}
    (H_tilde : Matrix (Fin M) (Fin N) ℂ)
    (hmUsers : 0 < mUsers) (hmτ : mUsers ≤ τ)
    (hH : Function.Injective H_tilde.mulVec) :
    let X := dftRectMatrix mUsers τ τ
    let V := dftRectMatrix N τ N
    IsUnit ((groupSensingMatrix H_tilde X V)ᴴ * groupSensingMatrix H_tilde X V).det := by
  dsimp only
  have hτ : 0 < τ := lt_of_lt_of_le hmUsers hmτ
  exact isUnit_det_groupSensingMatrix_of_left_inj H_tilde _ _ hH
    (injective_transpose_mulVec_dftRectMatrix hτ hmτ) (dftRectMatrix_apply_ne_zero N τ N)

/-- Full-column-rank nonsingularity of `B^H B` for the submatrix DFT training design
`X = dftRectMatrix mUsers τ N` and `V = dftRectMatrix N τ N` when `\tilde{H}_{bs}` has injective
`mulVec` (`manuscript_SingleColumn_arxiv.tex:493-506`). -/
theorem isUnit_det_groupSensingMatrix_dft_paper {M N mUsers τ : ℕ}
    (H_tilde : Matrix (Fin M) (Fin N) ℂ)
    (hmUsers : 0 < mUsers) (hmτ : mUsers ≤ τ) (hτN : τ ≤ N)
    (hH : Function.Injective H_tilde.mulVec) :
    let X := dftRectMatrix mUsers τ N
    let V := dftRectMatrix N τ N
    IsUnit ((groupSensingMatrix H_tilde X V)ᴴ * groupSensingMatrix H_tilde X V).det := by
  dsimp only
  have hmN : mUsers ≤ N := le_trans hmτ hτN
  have hN : 0 < N := lt_of_lt_of_le hmUsers hmN
  have hX : Function.Injective (dftRectMatrix mUsers τ N)ᵀ.mulVec := by
    refine (injective_iff_map_eq_zero (dftRectMatrix mUsers τ N)ᵀ.mulVecLin).mpr fun w hw ↦ ?_
    let f : Fin mUsers → ℂ := fun j ↦
      Complex.exp ((-2 * Real.pi * ((j : ℕ) : ℝ) / (N : ℝ) : ℝ) * Complex.I)
    have hf : Function.Injective f := by
      intro j₁ j₂ hj
      rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub,
        Complex.exp_eq_one_iff] at hj
      rcases hj with ⟨m, hm⟩
      have him :
          (-2 * Real.pi * ((j₁ : ℕ) : ℝ) / (N : ℝ) : ℝ) -
            (-2 * Real.pi * ((j₂ : ℕ) : ℝ) / (N : ℝ) : ℝ) = m * (2 * Real.pi) := by
        simpa [mul_comm] using congr_arg Complex.im hm
      have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hint : (j₁ : ℤ) - (j₂ : ℤ) = -(N : ℤ) * m := by
        apply Int.cast_injective (α := ℝ)
        push_cast
        field_simp [hpi, hN0] at him ⊢
        linarith
      have hj₁ : (j₁ : ℕ) < N := lt_of_lt_of_le j₁.isLt hmN
      have hj₂ : (j₂ : ℕ) < N := lt_of_lt_of_le j₂.isLt hmN
      have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
      have hm0 : m = 0 := by nlinarith
      rw [hm0, mul_zero, sub_eq_zero] at hint
      exact Fin.ext (by exact_mod_cast hint)
    refine Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hf fun j ↦ ?_
    have hj_slot :
        (dftRectMatrix mUsers τ N)ᵀ.mulVec w (Fin.castLE hmτ j) = 0 :=
      congr_fun hw (Fin.castLE hmτ j)
    rw [← hj_slot, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_apply, dftRectMatrix_apply, Fin.val_castLE, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  exact isUnit_det_groupSensingMatrix_of_left_inj H_tilde _ _ hH hX
    (dftRectMatrix_apply_ne_zero N τ N)

private def cyclicShiftEquiv (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k < N) : Fin N ≃ Fin N where
  toFun r := ⟨((r : ℕ) + N - k) % N, Nat.mod_lt _ hN⟩
  invFun n := ⟨((n : ℕ) + k) % N, Nat.mod_lt _ hN⟩
  left_inv r := by
    ext
    dsimp only
    by_cases hrk : (r : ℕ) ≥ k
    · have h1 : (r : ℕ) + N - k = (r : ℕ) - k + N := by omega
      have h2 : (r : ℕ) - k < N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2, Nat.sub_add_cancel hrk,
        Nat.mod_eq_of_lt r.isLt]
    · have h1 : (r : ℕ) + N - k < N := by omega
      have h2 : (r : ℕ) + N - k + k = (r : ℕ) + N := by omega
      rw [Nat.mod_eq_of_lt h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  right_inv n := by
    ext
    dsimp only
    by_cases hnk : (n : ℕ) + k < N
    · have h1 : (n : ℕ) + k + N - k = (n : ℕ) + N := by omega
      rw [Nat.mod_eq_of_lt hnk, h1, Nat.add_mod_right, Nat.mod_eq_of_lt n.isLt]
    · have h1 : (n : ℕ) + k = ((n : ℕ) + k - N) + N := by omega
      have h2 : (n : ℕ) + k - N < N := by omega
      have h3 : (n : ℕ) + k - N + N - k = (n : ℕ) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2, h3, Nat.mod_eq_of_lt n.isLt]

/-- Cyclic `M × M` column-window submatrix of `H_tilde ∈ ℂ^{M × N}` (`0 < M ≤ N`) ending at
column `r` modulo `N`, used to characterize full column rank of the Case 2 (`M < N`) DFT
sensing matrix `B_1` (`manuscript_SingleColumn_arxiv.tex:419-442`). -/
def cyclicWindowSubmatrix {M N : ℕ} (H_tilde : Matrix (Fin M) (Fin N) ℂ) (hN : 0 < N)
    (r : Fin N) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun m (k : Fin M) ↦
    H_tilde m ⟨((r : ℕ) + N - (k : ℕ)) % N, Nat.mod_lt _ hN⟩

/-- Full-column-rank nonsingularity of `B_1^H B_1` in Case 2 (`0 < M ≤ N`, `τ = N`) for the
paper's DFT design `X_2 = dftRectMatrix M N N` and `V_1 = dftRectMatrix N N N` whenever every `M`
cyclically consecutive columns of `\tilde{H}_{bs}` are linearly independent
(`manuscript_SingleColumn_arxiv.tex:419-442`). -/
theorem isUnit_det_groupSensingMatrix_dft_of_cyclicCols {M N : ℕ}
    (H_tilde : Matrix (Fin M) (Fin N) ℂ) (hM : 0 < M) (hMN : M ≤ N)
    (hwin : ∀ r : Fin N, IsUnit (cyclicWindowSubmatrix H_tilde (lt_of_lt_of_le hM hMN) r).det) :
    let X := dftRectMatrix M N N
    let V := dftRectMatrix N N N
    IsUnit ((groupSensingMatrix H_tilde X V)ᴴ * groupSensingMatrix H_tilde X V).det := by
  dsimp only
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  rw [isUnit_det_conjTranspose_mul_iff_injective_mulVec]
  refine (injective_iff_map_eq_zero
    (groupSensingMatrix H_tilde (dftRectMatrix M N N) (dftRectMatrix N N N)).mulVecLin).mpr
    fun z hz ↦ ?_
  have hexp_shift : ∀ (k : Fin M) (r t : Fin N),
      dftRectMatrix M N N k t *
          dftRectMatrix N N N (cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN) r) t =
        dftRectMatrix N N N r t := by
    intro k r t
    have hkN : (k : ℕ) < N := lt_of_lt_of_le k.isLt hMN
    have hmod :
        ((cyclicShiftEquiv N hN k hkN r : Fin N) : ℕ) + (k : ℕ) =
          (r : ℕ) + N * (if (r : ℕ) < (k : ℕ) then 1 else 0) := by
      dsimp [cyclicShiftEquiv]
      split_ifs with hrk
      · have h1 : (r : ℕ) + N - (k : ℕ) < N := by omega
        rw [Nat.mod_eq_of_lt h1]
        omega
      · have h1 : (r : ℕ) + N - (k : ℕ) = (r : ℕ) - (k : ℕ) + N := by omega
        have h2 : (r : ℕ) - (k : ℕ) < N := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        omega
    rw [dftRectMatrix_apply, dftRectMatrix_apply, dftRectMatrix_apply, ← Complex.exp_add]
    have hsub :
        (((cyclicShiftEquiv N hN k hkN r : Fin N) : ℕ) : ℝ) =
          ((r : ℕ) : ℝ) + (N : ℝ) * (if (r : ℕ) < (k : ℕ) then (1 : ℝ) else 0) -
            ((k : ℕ) : ℝ) := by
      have hcast :
          (((cyclicShiftEquiv N hN k hkN r : Fin N) : ℕ) : ℝ) + ((k : ℕ) : ℝ) =
            ((r : ℕ) : ℝ) + (N : ℝ) * (if (r : ℕ) < (k : ℕ) then (1 : ℝ) else 0) := by
        exact_mod_cast hmod
      linarith
    have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hdiff :
        ((-2 * Real.pi * ((k : ℕ) : ℝ) * ((t : ℕ) : ℝ) / (N : ℝ) : ℝ) * Complex.I +
          (-2 * Real.pi * (((cyclicShiftEquiv N hN k hkN r : Fin N) : ℕ) : ℝ) *
            ((t : ℕ) : ℝ) / (N : ℝ) : ℝ) * Complex.I) =
          (-2 * Real.pi * ((r : ℕ) : ℝ) * ((t : ℕ) : ℝ) / (N : ℝ) : ℝ) * Complex.I +
            ((-((if (r : ℕ) < (k : ℕ) then (1 : ℤ) else 0) * (t : ℤ)) : ℤ) : ℂ) *
              (2 * ↑Real.pi * Complex.I) := by
      rw [hsub]
      split_ifs <;>
        · push_cast
          field_simp [hN0C]
          ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsys : ∀ (m : Fin M) (t : Fin N),
      (∑ r : Fin N, dftRectMatrix N N N r t *
        (∑ k : Fin M, cyclicWindowSubmatrix H_tilde hN r m k *
          z (finProdFinEquiv (k, cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN) r)))) = 0 := by
    intro m t
    have htm :
        (groupSensingMatrix H_tilde (dftRectMatrix M N N) (dftRectMatrix N N N)).mulVec z
          (finProdFinEquiv (t, m)) = 0 :=
      congr_fun hz (finProdFinEquiv (t, m))
    rw [Matrix.mulVec, dotProduct,
      ← (finProdFinEquiv (m := M) (n := N)).sum_comp, Fintype.sum_prod_type] at htm
    have hswap :
        (∑ k : Fin M, ∑ n : Fin N,
          groupSensingMatrix H_tilde (dftRectMatrix M N N) (dftRectMatrix N N N)
            (finProdFinEquiv (t, m)) (finProdFinEquiv (k, n)) *
            z (finProdFinEquiv (k, n))) =
          ∑ k : Fin M, ∑ r : Fin N,
            dftRectMatrix N N N r t *
              (cyclicWindowSubmatrix H_tilde hN r m k *
                z (finProdFinEquiv
                  (k, cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN) r))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Fintype.sum_equiv (cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN)).symm _ _
        fun n ↦ ?_
      set r := (cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN)).symm n
      have hn : n = cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN) r :=
        ((cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN)).apply_symm_apply n).symm
      rw [hn, groupSensingMatrix_apply, ← hexp_shift k r t]
      have hwin_eq :
          cyclicWindowSubmatrix H_tilde hN r m k =
            H_tilde m (cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN) r) :=
        rfl
      rw [hwin_eq]
      ring
    rw [hswap, Finset.sum_comm] at htm
    simpa only [Finset.mul_sum] using htm
  have hDFT_inj : Function.Injective (dftRectMatrix N N N)ᵀ.mulVec :=
    injective_transpose_mulVec_dftRectMatrix hN le_rfl
  have hwin_zero : ∀ (r : Fin N) (k : Fin M),
      z (finProdFinEquiv (k, cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN) r)) = 0 := by
    intro r
    have hvec :
        (cyclicWindowSubmatrix H_tilde hN r).mulVec
            (fun k ↦ z (finProdFinEquiv
              (k, cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN) r))) = 0 := by
      ext m
      have hm0 :
          (fun r' : Fin N ↦ ∑ k : Fin M, cyclicWindowSubmatrix H_tilde hN r' m k *
            z (finProdFinEquiv
              (k, cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN) r'))) = 0 := by
        apply hDFT_inj
        ext t
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hsys m t
      exact congr_fun hm0 r
    have hinj : Function.Injective (cyclicWindowSubmatrix H_tilde hN r).mulVec := by
      intro u v huv
      have hsub : (cyclicWindowSubmatrix H_tilde hN r).mulVec (u - v) = 0 := by
        rw [Matrix.mulVec_sub, huv, sub_self]
      have hmul := congr_arg ((cyclicWindowSubmatrix H_tilde hN r)⁻¹).mulVec hsub
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hwin r), Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact sub_eq_zero.mp hmul
    exact congr_fun (hinj (hvec.trans (Matrix.mulVec_zero _).symm))
  ext c
  rcases finProdFinEquiv.surjective c with ⟨⟨k, n⟩, rfl⟩
  set r := (cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN)).symm n
  have hn : n = cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN) r :=
    ((cyclicShiftEquiv N hN k (lt_of_lt_of_le k.isLt hMN)).apply_symm_apply n).symm
  rw [hn]
  exact hwin_zero r k

/-- Vandermonde / uniform linear array (ULA) full-rank guarantee for Case 2 (`0 < M ≤ N`):
for any injective array phase vector `u : Fin N → ℂ`, the `M × N` channel matrix
`H_tilde(m, n) = u_n^m` has nonsingular cyclic `M × M` windows and hence yields an invertible
Case 2 DFT sensing matrix `B_1^H B_1` (`manuscript_SingleColumn_arxiv.tex:419-442`). -/
theorem isUnit_det_groupSensingMatrix_dft_vandermonde {M N : ℕ}
    (u : Fin N → ℂ) (hu : Function.Injective u) (hM : 0 < M) (hMN : M ≤ N) :
    let H_tilde : Matrix (Fin M) (Fin N) ℂ := Matrix.of fun (m : Fin M) (n : Fin N) ↦ u n ^ (m : ℕ)
    IsUnit ((groupSensingMatrix H_tilde (dftRectMatrix M N N) (dftRectMatrix N N N))ᴴ *
      groupSensingMatrix H_tilde (dftRectMatrix M N N) (dftRectMatrix N N N)).det := by
  dsimp only
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  refine isUnit_det_groupSensingMatrix_dft_of_cyclicCols _ hM hMN fun r ↦ ?_
  let v : Fin M → ℂ := fun k ↦ u ⟨((r : ℕ) + N - (k : ℕ)) % N, Nat.mod_lt _ hN⟩
  have hv_inj : Function.Injective v := by
    intro k₁ k₂ hk
    have hcol_eq : ((r : ℕ) + N - (k₁ : ℕ)) % N = ((r : ℕ) + N - (k₂ : ℕ)) % N :=
      congr_arg Fin.val (hu hk)
    have hz := (ZMod.natCast_eq_natCast_iff _ _ N).mpr hcol_eq
    have hk₁N : (k₁ : ℕ) ≤ (r : ℕ) + N :=
      le_trans (le_of_lt (lt_of_lt_of_le k₁.isLt hMN)) (Nat.le_add_left _ _)
    have hk₂N : (k₂ : ℕ) ≤ (r : ℕ) + N :=
      le_trans (le_of_lt (lt_of_lt_of_le k₂.isLt hMN)) (Nat.le_add_left _ _)
    rw [Nat.cast_sub hk₁N, Nat.cast_sub hk₂N] at hz
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero, sub_eq_sub_iff_add_eq_add] at hz
    have hkeq_mod : ((k₂ : ℕ) : ZMod N) = ((k₁ : ℕ) : ZMod N) := by
      have hz2 := congr_arg (fun x : ZMod N ↦ x - (r : ZMod N)) hz
      simpa [add_sub_cancel_left] using hz2
    have hk_val : (k₂ : ℕ) = (k₁ : ℕ) := by
      rw [← ZMod.val_natCast_of_lt (lt_of_lt_of_le k₂.isLt hMN),
        ← ZMod.val_natCast_of_lt (lt_of_lt_of_le k₁.isLt hMN), hkeq_mod]
    exact Fin.ext hk_val.symm
  have hmat :
      cyclicWindowSubmatrix
          (Matrix.of fun (m : Fin M) (n : Fin N) ↦ u n ^ (m : ℕ)) hN r =
        (Matrix.vandermonde v)ᵀ := by
    ext m k
    simp [cyclicWindowSubmatrix, Matrix.vandermonde, v]
  rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  exact sub_ne_zero.mpr (hv_inj.ne (Fin.ne_of_gt (Finset.mem_Ioi.mp hj)))

/-! ### End-to-End Algorithm 1 -/

/-- Proposed Scheme 1 cascaded BS-IRS-user channel estimator (Algorithm 1,
`manuscript_SingleColumn_arxiv.tex:518-558`, `\label{Algorithm1}`), branching between Case 1
(`M ≥ N`, single-user consecutive estimation) and Case 2 (`M < N`, user-grouped Kronecker
estimation across `L - 1` full groups of `M` users and one final group of `M_1` users). -/
@[expose] noncomputable def schemeOneAlgorithm1 {M N K τ_last : ℕ}
    (G H_bsa1 : Matrix (Fin M) (Fin N) ℂ) (m₀ : Fin M) (p : ℝ)
    (y_case1 : Fin K → Fin M → ℂ)
    (X_full : Matrix (Fin M) (Fin N) ℂ) (V_full : Matrix (Fin N) (Fin N) ℂ)
    (y_full : Fin (numUserGroups K M - 1) → Fin (N * M) → ℂ)
    (X_last : Matrix (Fin (lastGroupSize K M)) (Fin τ_last) ℂ)
    (V_last : Matrix (Fin N) (Fin τ_last) ℂ)
    (y_last : Fin (τ_last * M) → ℂ) (k : Fin K) :
    Matrix (Fin M) (Fin N) ℂ :=
  let H_tilde := candidateBSIRS G H_bsa1 m₀
  if N ≤ M then
    H_tilde * Matrix.diagonal (caseOneIRSAntennaEst p H_tilde (y_case1 k))
  else
    let hM : 0 < M := m₀.pos
    let hK : 0 < K := k.pos
    match userGroupingEquiv hK hM k with
    | Sum.inl (l, j) =>
        let B₁ := groupSensingMatrix H_tilde X_full V_full
        let h_hat_l := caseTwoGroupIRSEst p B₁ (y_full l)
        H_tilde * Matrix.diagonal (extractGroupUserIRS h_hat_l j)
    | Sum.inr j =>
        let B₂ := groupSensingMatrix H_tilde X_last V_last
        let h_hat_L := caseTwoGroupIRSEst p B₂ y_last
        H_tilde * Matrix.diagonal (extractGroupUserIRS h_hat_L j)

/-- Definitional unfolding of `schemeOneAlgorithm1`. -/
theorem schemeOneAlgorithm1_def {M N K τ_last : ℕ}
    (G H_bsa1 : Matrix (Fin M) (Fin N) ℂ) (m₀ : Fin M) (p : ℝ)
    (y_case1 : Fin K → Fin M → ℂ)
    (X_full : Matrix (Fin M) (Fin N) ℂ) (V_full : Matrix (Fin N) (Fin N) ℂ)
    (y_full : Fin (numUserGroups K M - 1) → Fin (N * M) → ℂ)
    (X_last : Matrix (Fin (lastGroupSize K M)) (Fin τ_last) ℂ)
    (V_last : Matrix (Fin N) (Fin τ_last) ℂ)
    (y_last : Fin (τ_last * M) → ℂ) (k : Fin K) :
    schemeOneAlgorithm1 G H_bsa1 m₀ p y_case1 X_full V_full y_full X_last V_last y_last k =
      let H_tilde := candidateBSIRS G H_bsa1 m₀
      if N ≤ M then H_tilde * Matrix.diagonal (caseOneIRSAntennaEst p H_tilde (y_case1 k))
      else match userGroupingEquiv k.pos m₀.pos k with
        | Sum.inl (l, j) =>
            H_tilde * Matrix.diagonal (extractGroupUserIRS
              (caseTwoGroupIRSEst p (groupSensingMatrix H_tilde X_full V_full) (y_full l)) j)
        | Sum.inr j =>
            H_tilde * Matrix.diagonal (extractGroupUserIRS
              (caseTwoGroupIRSEst p (groupSensingMatrix H_tilde X_last V_last) y_last) j) :=
  rfl

/-- End-to-end noiseless recovery theorem for Algorithm 1
(`manuscript_SingleColumn_arxiv.tex:518-558`, `\label{Algorithm1}`): in both Case 1 (`M ≥ N`) and
Case 2 (`M < N`), `schemeOneAlgorithm1` recovers the exact cascaded BS-IRS-user channel `H_{bsu_k}`
for every user `k : Fin K`. -/
theorem schemeOneAlgorithm1_exact {M N K τ₁ τ₂ τ₃ τ_last : ℕ}
    (ch : AnchorIRSChannels M N K) (m₀ : Fin M)
    (hm₀ : ∀ n : Fin N, ch.cascadedBSIRSA1 m₀ n ≠ 0)
    (ha12 : ∀ n : Fin N, ch.cascadedA1IRSA2 n ≠ 0)
    {p₁ p₂ p : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : 0 < p)
    (v₁ : Fin τ₁ → IRSReflection N) (v₂ : Fin τ₂ → IRSReflection N)
    (hV₁ : IsUnit (augReflectionMatrix v₁ * (augReflectionMatrix v₁)ᴴ).det)
    (hV₂ : IsUnit (augReflectionMatrix v₂ * (augReflectionMatrix v₂)ᴴ).det)
    (X_direct : Matrix (Fin K) (Fin τ₃) ℂ) (hX : IsUnit (X_direct * X_directᴴ).det)
    (X_full : Matrix (Fin M) (Fin N) ℂ) (v_full : Fin N → IRSReflection N)
    (X_last : Matrix (Fin (lastGroupSize K M)) (Fin τ_last) ℂ)
    (v_last : Fin τ_last → IRSReflection N)
    (hCase1 : N ≤ M → IsUnit (ch.bsToIRSᴴ * ch.bsToIRS).det)
    (hCase2 : M < N →
      let H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
      let V_full : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun n t ↦ (v_full t).vec n
      let V_last : Matrix (Fin N) (Fin τ_last) ℂ := Matrix.of fun n t ↦ (v_last t).vec n
      IsUnit ((groupSensingMatrix H_tilde X_full V_full)ᴴ *
          groupSensingMatrix H_tilde X_full V_full).det ∧
        IsUnit ((groupSensingMatrix H_tilde X_last V_last)ᴴ *
          groupSensingMatrix H_tilde X_last V_last).det)
    (k : Fin K) :
    let V₁ := augReflectionMatrix v₁
    let H_bsa1_hat := cascadedPart
      (lsRightEstimateMatrix p₁ (anchorA1BSReceived ch p₁ v₁ (fun _ ↦ 1) 0) V₁)
    let h_a1sa2_hat := scalarCascadedPart
      (lsRightEstimateVec p₁ (anchorA1A2Received ch p₁ v₁ (fun _ ↦ 1) 0) V₁)
    let H_bsa2_hat := cascadedPart
      (lsRightEstimateMatrix p₂ (anchorA2BSReceived ch p₂ v₂ (fun _ ↦ 1) 0)
        (augReflectionMatrix v₂))
    let G_hat := hadamardSquareEst H_bsa1_hat H_bsa2_hat h_a1sa2_hat
    let H_bu_hat := lsRightEstimateMatrix p (directUserBSReceived ch p X_direct 0) X_direct
    let h_bu_hat : Fin K → Fin M → ℂ := fun k₁ m ↦ H_bu_hat m k₁
    let y_case1 : Fin K → Fin M → ℂ := fun k₁ ↦
      irsOnBSReduced ch p (IRSReflection.identity N) (Pi.single k₁ 1) 0 h_bu_hat
    let V_full : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun n t ↦ (v_full t).vec n
    let y_full : Fin (numUserGroups K M - 1) → Fin (N * M) → ℂ := fun l ↦
      stackSlotSignals fun t ↦ irsOnBSReduced ch p (v_full t)
        (embedGroupPilots (fullGroupUserIdx k.pos m₀.pos l) (fun j ↦ X_full j t)) 0 h_bu_hat
    let V_last : Matrix (Fin N) (Fin τ_last) ℂ := Matrix.of fun n t ↦ (v_last t).vec n
    let y_last : Fin (τ_last * M) → ℂ := stackSlotSignals fun t ↦ irsOnBSReduced ch p (v_last t)
      (embedGroupPilots (lastGroupUserIdx k.pos m₀.pos) (fun j ↦ X_last j t)) 0 h_bu_hat
    schemeOneAlgorithm1 G_hat H_bsa1_hat m₀ p y_case1 X_full V_full y_full X_last V_last y_last k =
      ch.cascadedBSIRSUser k := by
  dsimp only
  have hG := schemeOnePhaseOne_hadamardSquare_exact ch hp₁ hp₂ v₁ v₂ hV₁ hV₂ ha12
  have hA1 := schemeOnePhaseOneBSA1Est_exact ch hp₁ v₁ hV₁
  have hbu :
      (fun k₁ m ↦ lsRightEstimateMatrix p (directUserBSReceived ch p X_direct 0) X_direct m k₁) =
        ch.bsToUser := by
    ext k₁ m; rw [schemeOneDirectBSEst_exact ch hp X_direct hX, Matrix.of_apply]
  rw [hG, hA1, hbu, schemeOneAlgorithm1_def]
  dsimp only
  split_ifs with hMN
  · exact proposition1_caseOne ch m₀ hm₀ hp (hCase1 hMN) k
  · obtain ⟨hB₁, hB₂⟩ := hCase2 (lt_of_not_ge hMN)
    cases hgrp : userGroupingEquiv k.pos m₀.pos k with
    | inl lj =>
        rcases lj with ⟨l, j⟩
        have hk_eq : k = fullGroupUserIdx k.pos m₀.pos l j := by
          rw [fullGroupUserIdx, ← hgrp, Equiv.symm_apply_apply]
        rw [hk_eq]
        exact caseTwoGroupCascadedEst_exact ch m₀ hm₀ hp X_full v_full
          (fullGroupUserIdx k.pos m₀.pos l) hB₁ j
    | inr j =>
        have hk_eq : k = lastGroupUserIdx k.pos m₀.pos j := by
          rw [lastGroupUserIdx, ← hgrp, Equiv.symm_apply_apply]
        rw [hk_eq]
        exact caseTwoGroupCascadedEst_exact ch m₀ hm₀ hp X_last v_last
          (lastGroupUserIdx k.pos m₀.pos) hB₂ j

end Papers.arxiv_2102_10886
