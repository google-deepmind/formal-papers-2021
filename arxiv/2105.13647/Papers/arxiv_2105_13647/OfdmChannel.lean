module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Hyuck Hong, Jaeyong Park, Sung-Jin
   Kim, Junil Choi, "Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave
   MIMO Systems", arXiv:2105.13647 (v5), https://arxiv.org/abs/2105.13647, DOI:
   https://doi.org/10.1109/TWC.2022.3157880. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13647.NarrowbandBaseband

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# MIMO-OFDM Subcarrier Channel and Asymptotic Gram Limits (Section IV.B)

This module defines the IRS-adjusted MIMO-OFDM subcarrier total channels `H_tot⋆[k]` and proves
the common asymptotic Gram matrix limits (Section IV.B–C, Eq. (42)) and invariance of ideal
active-path capacity across subcarriers for `arXiv:2105.13647v5`.

## Main declarations

- `proposedOfdmTotalChannel`: subcarrier total channel `H_tot⋆[k] = H_TR[k] + H_IR[k] Φ⋆ H_TI[k]`
  sharing the single common IRS reflection matrix `Φ⋆`.
- `norm_ofdm_activePathGains`: invariance of active path gain moduli across subcarriers `k`.
- `tendsto_frobeniusNormSq_ofdm_gram_eq`: asymptotic equivalence of `H_tot⋆[k] (H_tot⋆[k])ᴴ` and
  `(H_tot⋆[k])ᴴ H_tot⋆[k]` across all subcarriers `k : Fin K` with their narrowband counterparts
  (Eq. (42) and Section IV.C).
- `maxSpectralEfficiency_idealActiveChannel_ofdm_eq`: subcarrier invariance of the ideal
  active-path waterfilling capacity `R_max(D_ideal[k])`.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Subcarrier Total Channel and Common Gram Limits (Section IV.B, Eq. (42)) -/

/-- Subcarrier total channel `H_tot⋆[k] = H_TR[k] + H_IR[k] Φ⋆ H_TI[k]` sharing the single
common IRS reflection matrix `Φ⋆` across all subcarriers `k : Fin K` (Eq. (42)). -/
def proposedOfdmTotalChannel {nTR nIR nTI : ℕ} (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (K : ℕ) (k : Fin K) (rH rV mH mV tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI) :
    Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ :=
  proposedTotalChannel hnIR hnTI rH rV mH mV tH tV ρ
    (ofdmPathData K k P_TR) (ofdmPathData K k P_IR) (ofdmPathData K k P_TI)

theorem proposedOfdmTotalChannel_def {nTR nIR nTI : ℕ} (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (K : ℕ) (k : Fin K) (rH rV mH mV tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI) :
    proposedOfdmTotalChannel hnIR hnTI K k rH rV mH mV tH tV ρ P_TR P_IR P_TI =
      totalChannel
        (ofdmChannel K k rH rV tH tV ρ P_TR)
        (ofdmChannel K k rH rV mH mV ρ P_IR)
        (proposedIrsMatrix mH mV ρ
          (P_TI.azR ⟨0, hnTI⟩) (P_TI.elR ⟨0, hnTI⟩)
          (P_IR.azT ⟨0, hnIR⟩) (P_IR.elT ⟨0, hnIR⟩))
        (ofdmChannel K k mH mV tH tV ρ P_TI) := by
  rw [proposedOfdmTotalChannel, proposedTotalChannel_def, ofdmChannel_def, ofdmChannel_def,
    ofdmChannel_def]
  simp only [ofdmPathData_azR, ofdmPathData_elR, ofdmPathData_azT, ofdmPathData_elT]

theorem proposedOfdmTotalChannel_eq_proposedTotalChannel {nTR nIR nTI : ℕ}
    (hnIR : 0 < nIR) (hnTI : 0 < nTI) (K : ℕ) (k : Fin K) (rH rV mH mV tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI) :
    proposedOfdmTotalChannel hnIR hnTI K k rH rV mH mV tH tV ρ P_TR P_IR P_TI =
      proposedTotalChannel hnIR hnTI rH rV mH mV tH tV ρ
        (ofdmPathData K k P_TR) (ofdmPathData K k P_IR) (ofdmPathData K k P_TI) := by rfl

theorem norm_ofdm_activePathGains {nTR nIR nTI : ℕ} (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (K : ℕ) (k : Fin K)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI)
    (a : Fin (nTR + 1)) :
    ‖activePathGains (ofdmPathData K k P_TR)
      ((ofdmPathData K k P_TI).gain ⟨0, hnTI⟩) ((ofdmPathData K k P_IR).gain ⟨0, hnIR⟩) a‖ =
      ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) a‖ := by
  cases a using Fin.lastCases with
  | last =>
    simp only [activePathGains_last, norm_mul, norm_ofdmPathData_gain]
  | cast s =>
    simp only [activePathGains_castSucc, norm_ofdmPathData_gain]

theorem candidateTxAngles_ofdmPathData {nTR nTI : ℕ} (K : ℕ) (k : Fin K)
    (P_TR : ChannelPathData nTR) (P_TI : ChannelPathData nTI) :
    candidateTxAngles (ofdmPathData K k P_TR) (ofdmPathData K k P_TI) =
      candidateTxAngles P_TR P_TI := by
  simp [candidateTxAngles_def]

theorem candidateRxAngles_ofdmPathData {nTR nIR : ℕ} (K : ℕ) (k : Fin K)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) :
    candidateRxAngles (ofdmPathData K k P_TR) (ofdmPathData K k P_IR) =
      candidateRxAngles P_TR P_IR := by
  simp [candidateRxAngles_def]

theorem candidateTxArray_ofdmPathData {nTR nTI : ℕ} (K : ℕ) (k : Fin K)
    (tH tV : ℕ) (ρ : ℝ) (P_TR : ChannelPathData nTR) (P_TI : ChannelPathData nTI) :
    candidateTxArray tH tV ρ (ofdmPathData K k P_TR) (ofdmPathData K k P_TI) =
      candidateTxArray tH tV ρ P_TR P_TI := by
  simp only [candidateTxArray_def, candidateTxAngles_ofdmPathData]

theorem candidateRxArray_ofdmPathData {nTR nIR : ℕ} (K : ℕ) (k : Fin K)
    (rH rV : ℕ) (ρ : ℝ) (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) :
    candidateRxArray rH rV ρ (ofdmPathData K k P_TR) (ofdmPathData K k P_IR) =
      candidateRxArray rH rV ρ P_TR P_IR := by
  simp only [candidateRxArray_def, candidateRxAngles_ofdmPathData]

theorem diffFreqF_ofdmPathData {nIR nTI : ℕ} (K : ℕ) (k : Fin K)
    (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI) (m : Fin nIR) (p : Fin nTI) :
    diffFreqF (ofdmPathData K k P_IR) (ofdmPathData K k P_TI) m p = diffFreqF P_IR P_TI m p := by
  simp [diffFreqF_def]

theorem diffFreqG_ofdmPathData {nIR nTI : ℕ} (K : ℕ) (k : Fin K)
    (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI) (m : Fin nIR) (p : Fin nTI) :
    diffFreqG (ofdmPathData K k P_IR) (ofdmPathData K k P_TI) m p = diffFreqG P_IR P_TI m p := by
  simp [diffFreqG_def]

private lemma activeCoeffMatrix_conjTranspose_mul_ofdm {nTR nIR nTI : ℕ}
    (hnIR : 0 < nIR) (hnTI : 0 < nTI) {g₁ g₂ : Fin (nTR + 1) → ℂ}
    (hnorm : ∀ a : Fin (nTR + 1), ‖g₁ a‖ = ‖g₂ a‖) :
    (activeCoeffMatrix hnIR hnTI g₁)ᴴ * activeCoeffMatrix hnIR hnTI g₁ =
      (activeCoeffMatrix hnIR hnTI g₂)ᴴ * activeCoeffMatrix hnIR hnTI g₂ := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    activeCoeffMatrix_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hex : ∃ ℓ₀ : Fin (nTR + 1), a = activeRxIdx hnIR ℓ₀
  · obtain ⟨ℓ₀, rfl⟩ := hex
    have hrow : ∀ (g : Fin (nTR + 1) → ℂ) (b : Fin (nTR + nTI)),
        (∑ ℓ : Fin (nTR + 1), if activeRxIdx hnIR ℓ₀ = activeRxIdx hnIR ℓ ∧
            b = activeTxIdx hnTI ℓ then g ℓ else 0) =
          if b = activeTxIdx hnTI ℓ₀ then g ℓ₀ else 0 := fun g b ↦ by
      rw [Finset.sum_eq_single ℓ₀]
      · simp
      · intro ℓ _ hne
        have hne' : activeRxIdx hnIR ℓ₀ ≠ activeRxIdx hnIR ℓ :=
          fun h ↦ hne ((activeRxIdx hnIR).injective h).symm
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrow g₁ b₁, hrow g₁ b₂, hrow g₂ b₁, hrow g₂ b₂]
    by_cases hb1 : b₁ = activeTxIdx hnTI ℓ₀ <;> by_cases hb2 : b₂ = activeTxIdx hnTI ℓ₀
    · simp only [hb1, hb2, ↓reduceIte]
      have hn1 : starRingEnd ℂ (g₁ ℓ₀) * g₁ ℓ₀ = ((‖g₁ ℓ₀‖ ^ 2 : ℝ) : ℂ) := by
        simpa [RCLike.star_def] using Complex.conj_mul' (g₁ ℓ₀)
      have hn2 : starRingEnd ℂ (g₂ ℓ₀) * g₂ ℓ₀ = ((‖g₂ ℓ₀‖ ^ 2 : ℝ) : ℂ) := by
        simpa [RCLike.star_def] using Complex.conj_mul' (g₂ ℓ₀)
      rw [hn1, hn2, hnorm ℓ₀]
    · simp [hb1, hb2]
    · simp [hb1, hb2]
    · simp [hb1, hb2]
  · have h0 : ∀ (g : Fin (nTR + 1) → ℂ) (b : Fin (nTR + nTI)),
        (∑ ℓ : Fin (nTR + 1), if a = activeRxIdx hnIR ℓ ∧
            b = activeTxIdx hnTI ℓ then g ℓ else 0) = 0 := fun g b ↦
      Finset.sum_eq_zero fun ℓ _ ↦ by
        simp [show a ≠ activeRxIdx hnIR ℓ from fun h ↦ hex ⟨ℓ, h⟩]
    simp [h0]

private lemma frobeniusNormSq_sub_eq_zero_of_common_limit {ι : Type*} {l : Filter ι}
    {m n : ι → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)]
    (X Y L : ∀ k, Matrix (m k) (n k) ℂ)
    (hXL : Filter.Tendsto (fun k ↦ frobeniusNormSq (X k - L k)) l (nhds 0))
    (hYL : Filter.Tendsto (fun k ↦ frobeniusNormSq (Y k - L k)) l (nhds 0)) :
    Filter.Tendsto (fun k ↦ frobeniusNormSq (X k - Y k)) l (nhds 0) := by
  refine squeeze_zero (fun _ ↦ frobeniusNormSq_nonneg _) (fun k ↦ ?_)
    (by simpa only [mul_zero, add_zero] using (hXL.const_mul 2).add (hYL.const_mul 2))
  have hs : X k - Y k = (X k - L k) - (Y k - L k) := by abel
  rw [hs]
  exact frobeniusNormSq_sub_le _ _

private lemma tendsto_gram_sub_Ltx_of_err {ι : Type*} {l : Filter ι}
    {r t : ι → Type*} [∀ m, Fintype (r m)] [∀ m, Fintype (t m)]
    {ar at' : ℕ}
    (A_r : ∀ m, Matrix (r m) (Fin ar) ℂ)
    (A_t : ∀ m, Matrix (t m) (Fin at') ℂ)
    (C C0 : Matrix (Fin ar) (Fin at') ℂ)
    (X : ∀ m, Matrix (r m) (t m) ℂ)
    (hAr_gram : Filter.Tendsto (fun m ↦ frobeniusNormSq ((A_r m)ᴴ * A_r m - 1)) l (nhds 0))
    (hAr_frob : ∀ m, frobeniusNormSq (A_r m) ≤ (ar : ℝ))
    (hAt_frob : ∀ m, frobeniusNormSq (A_t m) ≤ (at' : ℝ))
    (hC : Cᴴ * C = C0ᴴ * C0)
    (hX_err : Filter.Tendsto
      (fun m ↦ frobeniusNormSq (X m - A_r m * C * (A_t m)ᴴ)) l (nhds 0)) :
    Filter.Tendsto
      (fun m ↦ frobeniusNormSq ((X m)ᴴ * X m - A_t m * (C0ᴴ * C0) * (A_t m)ᴴ)) l (nhds 0) := by
  let H_lim := fun m ↦ A_r m * C * (A_t m)ᴴ
  let L_tx := fun m ↦ A_t m * (C0ᴴ * C0) * (A_t m)ᴴ
  have hAr_nn : (0 : ℝ) ≤ (ar : ℝ) := Nat.cast_nonneg _
  have hAt_nn : (0 : ℝ) ≤ (at' : ℝ) := Nat.cast_nonneg _
  have hB_lim_nn : 0 ≤ (ar : ℝ) * frobeniusNormSq C * (at' : ℝ) :=
    mul_nonneg (mul_nonneg hAr_nn (frobeniusNormSq_nonneg _)) hAt_nn
  have hHlim_frob : ∀ m, frobeniusNormSq (H_lim m) ≤
      (ar : ℝ) * frobeniusNormSq C * (at' : ℝ) := fun m ↦ by
    refine (frobeniusNormSq_mul_le _ _).trans ?_
    rw [frobeniusNormSq_conjTranspose]
    exact mul_le_mul ((frobeniusNormSq_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hAr_frob m) (frobeniusNormSq_nonneg _))) (hAt_frob m)
      (frobeniusNormSq_nonneg _) (mul_nonneg hAr_nn (frobeniusNormSq_nonneg _))
  have hX_bdd : ∀ᶠ m in l, frobeniusNormSq (X m) ≤
      2 + 2 * ((ar : ℝ) * frobeniusNormSq C * (at' : ℝ)) := by
    filter_upwards [hX_err.eventually (Metric.ball_mem_nhds 0 one_pos)] with m hm
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (frobeniusNormSq_nonneg _)] at hm
    have hsplit : X m = (X m - H_lim m) + H_lim m := (sub_add_cancel _ _).symm
    rw [hsplit]
    exact (frobeniusNormSq_add_le _ _).trans (by nlinarith [hHlim_frob m])
  let B_X := 2 + 2 * ((ar : ℝ) * frobeniusNormSq C * (at' : ℝ))
  let B_lim := (ar : ℝ) * frobeniusNormSq C * (at' : ℝ)
  have hX_gram : Filter.Tendsto
      (fun m ↦ frobeniusNormSq ((X m)ᴴ * X m - (H_lim m)ᴴ * H_lim m)) l (nhds 0) := by
    have hm : Filter.Tendsto (fun m ↦
        2 * (frobeniusNormSq (X m - H_lim m) * B_X) +
        2 * (B_lim * frobeniusNormSq (X m - H_lim m))) l (nhds 0) := by
      simpa only [zero_mul, mul_zero, add_zero] using
        ((hX_err.mul_const B_X).const_mul 2).add ((hX_err.const_mul B_lim).const_mul 2)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ frobeniusNormSq_nonneg _) ?_ hm
    filter_upwards [hX_bdd] with m hmB
    have hsplit : (X m)ᴴ * X m - (H_lim m)ᴴ * H_lim m =
        (X m - H_lim m)ᴴ * X m + (H_lim m)ᴴ * (X m - H_lim m) := by
      simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsplit]
    refine (frobeniusNormSq_add_le _ _).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ((frobeniusNormSq_mul_le _ _).trans ?_) (by norm_num)
      rw [frobeniusNormSq_conjTranspose]
      exact mul_le_mul_of_nonneg_left hmB (frobeniusNormSq_nonneg _)
    · refine mul_le_mul_of_nonneg_left ((frobeniusNormSq_mul_le _ _).trans ?_) (by norm_num)
      rw [frobeniusNormSq_conjTranspose]
      exact mul_le_mul_of_nonneg_right (hHlim_frob m) (frobeniusNormSq_nonneg _)
  have hHlim_L : Filter.Tendsto
      (fun m ↦ frobeniusNormSq ((H_lim m)ᴴ * H_lim m - L_tx m)) l (nhds 0) := by
    have hm : Filter.Tendsto (fun m ↦
        ((at' : ℝ) * (frobeniusNormSq C *
          (frobeniusNormSq ((A_r m)ᴴ * A_r m - 1) * frobeniusNormSq C))) *
        (at' : ℝ)) l (nhds 0) := by
      have h1 := (((hAr_gram.mul_const (frobeniusNormSq C)).const_mul
        (frobeniusNormSq C)).const_mul (at' : ℝ)).mul_const (at' : ℝ)
      simpa only [zero_mul, mul_zero] using h1
    refine squeeze_zero (fun _ ↦ frobeniusNormSq_nonneg _) (fun m ↦ ?_) hm
    have hdiff : (H_lim m)ᴴ * H_lim m - L_tx m =
        A_t m * (Cᴴ * ((A_r m)ᴴ * A_r m - 1) * C) * (A_t m)ᴴ := by
      have hL_eq : L_tx m =
          A_t m * (Cᴴ * (1 : Matrix (Fin ar) (Fin ar) ℂ) * C) * (A_t m)ᴴ := by
        simp only [L_tx, Matrix.mul_one, hC]
      rw [hL_eq]
      simp only [H_lim, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hdiff]
    set E : Matrix (Fin ar) (Fin ar) ℂ := (A_r m)ᴴ * A_r m - 1
    have hE1 : frobeniusNormSq (Cᴴ * E * C) ≤
        frobeniusNormSq C * (frobeniusNormSq E * frobeniusNormSq C) := by
      calc frobeniusNormSq (Cᴴ * E * C)
          ≤ frobeniusNormSq (Cᴴ * E) * frobeniusNormSq C := frobeniusNormSq_mul_le _ _
        _ ≤ (frobeniusNormSq Cᴴ * frobeniusNormSq E) * frobeniusNormSq C :=
            mul_le_mul_of_nonneg_right (frobeniusNormSq_mul_le _ _) (frobeniusNormSq_nonneg _)
        _ = frobeniusNormSq C * (frobeniusNormSq E * frobeniusNormSq C) := by
            rw [frobeniusNormSq_conjTranspose, mul_assoc]
    have hE1_nn : 0 ≤ frobeniusNormSq C * (frobeniusNormSq E * frobeniusNormSq C) :=
      mul_nonneg (frobeniusNormSq_nonneg _)
        (mul_nonneg (frobeniusNormSq_nonneg _) (frobeniusNormSq_nonneg _))
    have hE2 : frobeniusNormSq (A_t m * (Cᴴ * E * C)) ≤
        (at' : ℝ) * (frobeniusNormSq C * (frobeniusNormSq E * frobeniusNormSq C)) :=
      (frobeniusNormSq_mul_le _ _).trans
        (mul_le_mul (hAt_frob m) hE1 (frobeniusNormSq_nonneg _) hAt_nn)
    calc frobeniusNormSq (A_t m * (Cᴴ * E * C) * (A_t m)ᴴ)
        ≤ frobeniusNormSq (A_t m * (Cᴴ * E * C)) * frobeniusNormSq (A_t m)ᴴ :=
          frobeniusNormSq_mul_le _ _
      _ = frobeniusNormSq (A_t m * (Cᴴ * E * C)) * frobeniusNormSq (A_t m) := by
          rw [frobeniusNormSq_conjTranspose]
      _ ≤ ((at' : ℝ) * (frobeniusNormSq C * (frobeniusNormSq E * frobeniusNormSq C))) *
            (at' : ℝ) :=
          mul_le_mul hE2 (hAt_frob m) (frobeniusNormSq_nonneg _) (mul_nonneg hAt_nn hE1_nn)
  refine squeeze_zero (fun _ ↦ frobeniusNormSq_nonneg _) (fun m ↦ ?_)
    (by simpa only [mul_zero, add_zero] using (hX_gram.const_mul 2).add (hHlim_L.const_mul 2))
  have hsplit : (X m)ᴴ * X m - L_tx m =
      ((X m)ᴴ * X m - (H_lim m)ᴴ * H_lim m) + ((H_lim m)ᴴ * H_lim m - L_tx m) := by abel
  rw [hsplit]
  exact frobeniusNormSq_add_le _ _

private lemma tendsto_frobeniusNormSq_ofdm_tx_gram_eq {ι : Type*} {l : Filter ι}
    {nTR nIR nTI K : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hrPos : ∀ᶠ m in l, 0 < rH m ∧ 0 < rV m)
    (hmPos : ∀ᶠ m in l, 0 < mH m ∧ 0 < mV m)
    (hrTop : Filter.Tendsto (fun m ↦ rH m * rV m) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun m ↦ mH m * mV m) l Filter.atTop)
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (hNonAlias : ∀ (m : Fin nIR) (p : Fin nTI), (m, p) ≠ (⟨0, hnIR⟩, ⟨0, hnTI⟩) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)
        (diffFreqF P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩)
        (diffFreqG P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩))
    (hAllR : ∀ a b : Fin (nTR + nIR), a ≠ b →
      AnglePairNonAliased ρ (candidateRxAngles P_TR P_IR a).1 (candidateRxAngles P_TR P_IR a).2
        (candidateRxAngles P_TR P_IR b).1 (candidateRxAngles P_TR P_IR b).2)
    (k : Fin K) :
    let H_tot_nb := fun m ↦
      proposedTotalChannel hnIR hnTI (rH m) (rV m) (mH m) (mV m) (tH m) (tV m) ρ P_TR P_IR P_TI
    let H_tot_k := fun m ↦
      proposedOfdmTotalChannel hnIR hnTI K k (rH m) (rV m) (mH m) (mV m) (tH m) (tV m) ρ
        P_TR P_IR P_TI
    Filter.Tendsto
      (fun m ↦ frobeniusNormSq ((H_tot_k m)ᴴ * H_tot_k m - (H_tot_nb m)ᴴ * H_tot_nb m))
      l (nhds 0) := by
  intro H_tot_nb H_tot_k
  let m₀ : Fin nIR := ⟨0, hnIR⟩
  let j₀ : Fin nTI := ⟨0, hnTI⟩
  let g0 := activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀)
  let gk := activePathGains (ofdmPathData K k P_TR)
    ((ofdmPathData K k P_TI).gain j₀) ((ofdmPathData K k P_IR).gain m₀)
  let C0 := activeCoeffMatrix hnIR hnTI g0
  let Ck := activeCoeffMatrix hnIR hnTI gk
  let A_r := fun m ↦ candidateRxArray (rH m) (rV m) ρ P_TR P_IR
  let A_t := fun m ↦ candidateTxArray (tH m) (tV m) ρ P_TR P_TI
  let L_tx := fun m ↦ A_t m * (C0ᴴ * C0) * (A_t m)ᴴ
  have hC_eq : Ckᴴ * Ck = C0ᴴ * C0 :=
    activeCoeffMatrix_conjTranspose_mul_ofdm hnIR hnTI
      (norm_ofdm_activePathGains hnIR hnTI K k P_TR P_IR P_TI)
  have hAr_gram : Filter.Tendsto (fun m ↦ frobeniusNormSq ((A_r m)ᴴ * A_r m - 1)) l (nhds 0) :=
    (tendsto_upaGram_sub_one (fun a ↦ (candidateRxAngles P_TR P_IR a).1)
      (fun a ↦ (candidateRxAngles P_TR P_IR a).2) hrPos hrTop hAllR).congr fun m ↦ by
        simp only [A_r, candidateRxArray_def]
  have hAr_frob : ∀ m, frobeniusNormSq (A_r m) ≤ ((nTR + nIR : ℕ) : ℝ) := fun m ↦ by
    simpa [Fintype.card_fin, ← Nat.cast_add] using frobeniusNormSq_upaDict_le (A_r m)
      (candidateRxArray_apply (rH m) (rV m) ρ P_TR P_IR)
  have hAt_frob : ∀ m, frobeniusNormSq (A_t m) ≤ ((nTR + nTI : ℕ) : ℝ) := fun m ↦ by
    simpa [Fintype.card_fin, ← Nat.cast_add] using frobeniusNormSq_upaDict_le (A_t m)
      (candidateTxArray_apply (tH m) (tV m) ρ P_TR P_TI)
  have hnb_err : Filter.Tendsto
      (fun m ↦ frobeniusNormSq (H_tot_nb m - A_r m * C0 * (A_t m)ᴴ)) l (nhds 0) := by
    refine (tendsto_frobeniusNormSq_adjustedTotalChannel_sub (rH := rH) (rV := rV)
      (tH := tH) (tV := tV) (P_TR := P_TR) hmPos hmTop hnIR hnTI hNonAlias).congr fun m ↦ ?_
    have hadj := adjustedChannelLimit_eq_candidate_mul (rH := rH m) (rV := rV m)
      (tH := tH m) (tV := tV m) hnIR hnTI ρ P_TR P_IR P_TI (P_TI.gain j₀) (P_IR.gain m₀)
    dsimp only at hadj
    rw [adjustedChannelLimit_def] at hadj
    dsimp only [H_tot_nb, A_r, A_t, C0, g0]
    rw [proposedTotalChannel_def, hadj]
  have hk_err : Filter.Tendsto
      (fun m ↦ frobeniusNormSq (H_tot_k m - A_r m * Ck * (A_t m)ᴴ)) l (nhds 0) := by
    refine (tendsto_frobeniusNormSq_adjustedTotalChannel_sub (rH := rH) (rV := rV)
      (tH := tH) (tV := tV) (P_TR := ofdmPathData K k P_TR)
      (P_IR := ofdmPathData K k P_IR) (P_TI := ofdmPathData K k P_TI) hmPos hmTop hnIR hnTI
      (by simpa only [diffFreqF_ofdmPathData, diffFreqG_ofdmPathData] using hNonAlias)).congr
      fun m ↦ ?_
    have hadj := adjustedChannelLimit_eq_candidate_mul (rH := rH m) (rV := rV m)
      (tH := tH m) (tV := tV m) hnIR hnTI ρ
      (ofdmPathData K k P_TR) (ofdmPathData K k P_IR) (ofdmPathData K k P_TI)
      ((ofdmPathData K k P_TI).gain j₀) ((ofdmPathData K k P_IR).gain m₀)
    dsimp only at hadj
    rw [adjustedChannelLimit_def] at hadj
    dsimp only [H_tot_k, proposedOfdmTotalChannel, A_r, A_t, Ck, gk]
    rw [proposedTotalChannel_def, hadj, candidateRxArray_ofdmPathData,
      candidateTxArray_ofdmPathData]
  exact frobeniusNormSq_sub_eq_zero_of_common_limit
    (fun m ↦ (H_tot_k m)ᴴ * H_tot_k m) (fun m ↦ (H_tot_nb m)ᴴ * H_tot_nb m) L_tx
    (tendsto_gram_sub_Ltx_of_err A_r A_t Ck C0 H_tot_k hAr_gram hAr_frob hAt_frob hC_eq hk_err)
    (tendsto_gram_sub_Ltx_of_err A_r A_t C0 C0 H_tot_nb hAr_gram hAr_frob hAt_frob rfl hnb_err)

/-- Asymptotic Gram equivalence for MIMO-OFDM (Section IV.B–C, Eq. (42)): at every subcarrier
`k : Fin K`, both `H_tot⋆[k] (H_tot⋆[k])ᴴ` and `(H_tot⋆[k])ᴴ H_tot⋆[k]` converge to the exact
same matrices as narrowband `H_tot⋆ (H_tot⋆)ᴴ` and `(H_tot⋆)ᴴ H_tot⋆`. -/
theorem tendsto_frobeniusNormSq_ofdm_gram_eq {ι : Type*} {l : Filter ι}
    {nTR nIR nTI K : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hrPos : ∀ᶠ m in l, 0 < rH m ∧ 0 < rV m)
    (hmPos : ∀ᶠ m in l, 0 < mH m ∧ 0 < mV m)
    (htPos : ∀ᶠ m in l, 0 < tH m ∧ 0 < tV m)
    (hrTop : Filter.Tendsto (fun m ↦ rH m * rV m) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun m ↦ mH m * mV m) l Filter.atTop)
    (htTop : Filter.Tendsto (fun m ↦ tH m * tV m) l Filter.atTop)
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (hNonAlias : ∀ (m : Fin nIR) (p : Fin nTI), (m, p) ≠ (⟨0, hnIR⟩, ⟨0, hnTI⟩) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)
        (diffFreqF P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩)
        (diffFreqG P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩))
    (hAllR : ∀ a b : Fin (nTR + nIR), a ≠ b →
      AnglePairNonAliased ρ (candidateRxAngles P_TR P_IR a).1 (candidateRxAngles P_TR P_IR a).2
        (candidateRxAngles P_TR P_IR b).1 (candidateRxAngles P_TR P_IR b).2)
    (hAllT : ∀ a b : Fin (nTR + nTI), a ≠ b →
      AnglePairNonAliased ρ (candidateTxAngles P_TR P_TI a).1 (candidateTxAngles P_TR P_TI a).2
        (candidateTxAngles P_TR P_TI b).1 (candidateTxAngles P_TR P_TI b).2)
    (k : Fin K) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    let H_tot_nb := fun m ↦
      proposedTotalChannel hnIR hnTI (rH m) (rV m) (mH m) (mV m) (tH m) (tV m) ρ P_TR P_IR P_TI
    let H_tot_k := fun m ↦
      proposedOfdmTotalChannel hnIR hnTI K k (rH m) (rV m) (mH m) (mV m) (tH m) (tV m) ρ
        P_TR P_IR P_TI
    let L_rx := fun m ↦
      (∑ s : Fin nTR, ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (upaResponse (rH m) (rV m) ρ (P_TR.azR s) (P_TR.elR s))
          (star (upaResponse (rH m) (rV m) ρ (P_TR.azR s) (P_TR.elR s)))) +
      ((‖P_TI.gain j₀‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (upaResponse (rH m) (rV m) ρ (P_IR.azR m₀) (P_IR.elR m₀))
          (star (upaResponse (rH m) (rV m) ρ (P_IR.azR m₀) (P_IR.elR m₀)))
    Filter.Tendsto (fun m ↦ frobeniusNormSq (H_tot_k m * (H_tot_k m)ᴴ - L_rx m)) l (nhds 0) ∧
    Filter.Tendsto
      (fun m ↦ frobeniusNormSq (H_tot_k m * (H_tot_k m)ᴴ - H_tot_nb m * (H_tot_nb m)ᴴ))
      l (nhds 0) ∧
    Filter.Tendsto
      (fun m ↦ frobeniusNormSq ((H_tot_k m)ᴴ * H_tot_k m - (H_tot_nb m)ᴴ * H_tot_nb m))
      l (nhds 0) := by
  intro m₀ j₀ H_tot_nb H_tot_k L_rx
  have hT_TR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azT s₁) (P_TR.elT s₁) (P_TR.azT s₂) (P_TR.elT s₂) :=
    fun s₁ s₂ hne ↦ by
      have h := hAllT (Fin.castAdd nTI s₁) (Fin.castAdd nTI s₂) fun heq ↦
        hne (Fin.ext (by simpa [Fin.val_castAdd] using congrArg Fin.val heq))
      rwa [candidateTxAngles_castAdd, candidateTxAngles_castAdd] at h
  have hT_TI : ∀ j₁ j₂ : Fin nTI, j₁ ≠ j₂ →
      AnglePairNonAliased ρ (P_TI.azT j₁) (P_TI.elT j₁) (P_TI.azT j₂) (P_TI.elT j₂) :=
    fun j₁ j₂ hne ↦ by
      have h := hAllT (Fin.natAdd nTR j₁) (Fin.natAdd nTR j₂) fun heq ↦
        hne (Fin.ext (by simpa [Fin.val_natAdd] using congrArg Fin.val heq))
      rwa [candidateTxAngles_natAdd, candidateTxAngles_natAdd] at h
  have hCross : ∀ (s : Fin nTR) (j : Fin nTI),
      AnglePairNonAliased ρ (P_TR.azT s) (P_TR.elT s) (P_TI.azT j) (P_TI.elT j) :=
    fun s j ↦ by
      have h := hAllT (Fin.castAdd nTI s) (Fin.natAdd nTR j) fun heq ↦ by
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      rwa [candidateTxAngles_castAdd, candidateTxAngles_natAdd] at h
  have hrx_nb : Filter.Tendsto
      (fun m ↦ frobeniusNormSq (H_tot_nb m * (H_tot_nb m)ᴴ - L_rx m)) l (nhds 0) := by
    refine (tendsto_frobeniusNormSq_totalChannel_gram_proposed (rH := rH) (rV := rV) hmPos htPos
      hmTop htTop hT_TR hT_TI hCross m₀ j₀ hNonAlias).congr fun m ↦ ?_
    dsimp only [H_tot_nb, L_rx]
    rw [proposedTotalChannel_def]
  have hrx_k : Filter.Tendsto
      (fun m ↦ frobeniusNormSq (H_tot_k m * (H_tot_k m)ᴴ - L_rx m)) l (nhds 0) := by
    refine (tendsto_frobeniusNormSq_totalChannel_gram_proposed (rH := rH) (rV := rV)
      (P_TR := ofdmPathData K k P_TR) (P_IR := ofdmPathData K k P_IR)
      (P_TI := ofdmPathData K k P_TI) hmPos htPos hmTop htTop
      (by simpa only [ofdmPathData_azT, ofdmPathData_elT] using hT_TR)
      (by simpa only [ofdmPathData_azT, ofdmPathData_elT] using hT_TI)
      (by simpa only [ofdmPathData_azT, ofdmPathData_elT] using hCross) m₀ j₀
      (by simpa only [diffFreqF_ofdmPathData, diffFreqG_ofdmPathData] using hNonAlias)).congr
      fun m ↦ ?_
    dsimp only [H_tot_k, L_rx, m₀, j₀]
    simp only [proposedOfdmTotalChannel_def, ofdmChannel_def,
      ofdmPathData_azR, ofdmPathData_elR, ofdmPathData_azT, ofdmPathData_elT,
      norm_ofdmPathData_gain]
  exact ⟨hrx_k,
    frobeniusNormSq_sub_eq_zero_of_common_limit
      (fun m ↦ H_tot_k m * (H_tot_k m)ᴴ) (fun m ↦ H_tot_nb m * (H_tot_nb m)ᴴ) L_rx hrx_k hrx_nb,
    tendsto_frobeniusNormSq_ofdm_tx_gram_eq hrPos hmPos hrTop hmTop hnIR hnTI hNonAlias hAllR k⟩

theorem maxSpectralEfficiency_idealActiveChannel_ofdm_eq {nTR nIR nTI K : ℕ}
    (hnIR : 0 < nIR) (hnTI : 0 < nTI) (k : Fin K) (Ns : ℕ) {σSq Ptx : ℝ}
    (hσ : 0 < σSq) (hP : 0 ≤ Ptx)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    let g := activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀)
    let gk := activePathGains (ofdmPathData K k P_TR)
      ((ofdmPathData K k P_TI).gain j₀) ((ofdmPathData K k P_IR).gain m₀)
    maxSpectralEfficiency σSq Ptx Ns (idealActiveChannel Ns gk) =
      maxSpectralEfficiency σSq Ptx Ns (idealActiveChannel Ns g) := by
  classical
  intro m₀ j₀ g gk
  let nDim := max Ns (nTR + 1)
  let u : Fin nDim → ℂ := fun ℓ ↦
    if h : (ℓ : ℕ) < nTR + 1 then
      if g ⟨ℓ, h⟩ = 0 then 1 else gk ⟨ℓ, h⟩ / g ⟨ℓ, h⟩
    else 1
  have hu_unit : ∀ ℓ : Fin nDim, ‖u ℓ‖ = 1 := fun ℓ ↦ by
    dsimp only [u]
    split_ifs with h h0
    · simp
    · rw [norm_div, norm_ofdm_activePathGains hnIR hnTI K k P_TR P_IR P_TI ⟨ℓ, h⟩,
        div_self (norm_ne_zero_iff.mpr h0)]
    · simp
  let U : Matrix (Fin nDim) (Fin nDim) ℂ := Matrix.diagonal u
  have hU_semi : IsSemiUnitary U := by
    rw [isSemiUnitary_iff, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]; congr 1; ext ℓ
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul', hu_unit ℓ, one_pow,
      Complex.ofReal_one]
  have hfac : idealActiveChannel Ns gk = U * idealActiveChannel Ns g := by
    rw [idealActiveChannel_def, idealActiveChannel_def, Matrix.diagonal_mul_diagonal]
    congr 1; ext ℓ
    dsimp only [u]
    split_ifs with h h0
    · have hg0 : gk ⟨ℓ, h⟩ = 0 := by
        rw [← norm_eq_zero, norm_ofdm_activePathGains hnIR hnTI K k P_TR P_IR P_TI ⟨ℓ, h⟩,
          norm_eq_zero]
        exact h0
      rw [h0, hg0, mul_zero]
    · exact (div_mul_cancel₀ _ h0).symm
    · rw [mul_zero]
  have hsv : ∀ ℓ : Fin Ns,
      singularValueOf (idealActiveChannel Ns gk) ℓ =
        singularValueOf (idealActiveChannel Ns g) ℓ := fun ℓ ↦ by
    rw [hfac, singularValueOf_def, singularValueOf_def, toEuclideanLin_mul,
      ← toEuclideanLinearIsometry_toLinearMap U hU_semi,
      LinearMap.singularValues_linearIsometry_comp]
  have hm : Ns ≤ Fintype.card (Fin nDim) := by simp [nDim]
  exact maxSpectralEfficiency_eq_of_singularValues_eq hσ hP hm hm hm hm hsv

end Papers.arxiv_2105_13647

end
