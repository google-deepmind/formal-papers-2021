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

public import Papers.arxiv_2105_13647.IrsDesign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Integration

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 2, Adjusted Total Channel `H_tot⋆`, and Quadratic Scaling

This module formalizes the second half of Section III.B of `arXiv:2105.13647v5`:

- `proposition2_ir_eigenvector`, `proposition2_tr_eigenvector`: Proposition 2 (Eqs. (19)–(20)),
  showing that the receive UPA steering vectors `a_r(IR, 0)` and `a_r(TR, s)` are asymptotic
  eigenvectors of `H_tot H_totᴴ` with eigenvalues `|α_{TI, jStar}|² |α_{IR, 0}|²` and
  `|α_{TR, s}|²` as `N_t, N_r, M → ∞`.
- `tendsto_frobeniusNormSq_adjustedTotalChannel_sub`: asymptotic structure of the adjusted total
  channel `H_tot⋆ → H_TR + α_{TI, 0} α_{IR, 0} a_r(IR, 0) a_t(TI, 0)ᴴ` in Frobenius norm
  as `M → ∞` (Eq. (25)).
- `integral_max_sq_gain_prod_ge`: quadratic scaling lower bound
  `𝔼[|α_{TI, 0}|² |α_{IR, 0}|²] ≥ M² c` in the number of IRS elements `M` (Eq. (26)).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix MeasureTheory

namespace Papers.arxiv_2105_13647

private lemma vecMulVec_star_mulVec {r : Type*} [Fintype r] (u x : r → ℂ) :
    Matrix.vecMulVec u (star u) *ᵥ x = (star u ⬝ᵥ x) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Proposition 2 (Eq. (19))**: Under `Φ = proposedIrsMatrix` aligned to path `jStar` of
`H_TI` and path `0` of `H_IR`, `a_r(φ^r_{IR,0}, θ^r_{IR,0})` is an asymptotic eigenvector of
`H_tot H_totᴴ` with eigenvalue `|α_{TI, jStar}|² |α_{IR, 0}|²` as `N_t, N_r, M → ∞`. -/
theorem proposition2_ir_eigenvector {ι : Type*} {l : Filter ι}
    {nTR nIR nTI : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hnIR : 0 < nIR) (jStar : Fin nTI)
    (hTR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azT s₁) (P_TR.elT s₁) (P_TR.azT s₂) (P_TR.elT s₂))
    (hTI : ∀ j₁ j₂ : Fin nTI, j₁ ≠ j₂ →
      AnglePairNonAliased ρ (P_TI.azT j₁) (P_TI.elT j₁) (P_TI.azT j₂) (P_TI.elT j₂))
    (hCross : ∀ (s : Fin nTR) (j : Fin nTI),
      AnglePairNonAliased ρ (P_TR.azT s) (P_TR.elT s) (P_TI.azT j) (P_TI.elT j))
    (hNonAliasIrs : ∀ (m : Fin nIR) (p : Fin nTI), (m, p) ≠ (⟨0, hnIR⟩, jStar) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)
        (diffFreqF P_IR P_TI ⟨0, hnIR⟩ jStar) (diffFreqG P_IR P_TI ⟨0, hnIR⟩ jStar))
    (hNonAliasR_TR_IR : ∀ s : Fin nTR,
      AnglePairNonAliased ρ (P_TR.azR s) (P_TR.elR s)
        (P_IR.azR ⟨0, hnIR⟩) (P_IR.elR ⟨0, hnIR⟩)) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    Filter.Tendsto
      (fun k ↦
        let H_TR := svChannel (rH k) (rV k) (tH k) (tV k) ρ P_TR
        let H_IR := svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
        let H_TI := svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI
        let Φ := proposedIrsMatrix (mH k) (mV k) ρ
          (P_TI.azR jStar) (P_TI.elR jStar) (P_IR.azT m₀) (P_IR.elT m₀)
        let H_tot := totalChannel H_TR H_IR Φ H_TI
        let aIR := upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀)
        vecNormSq ((H_tot * H_totᴴ) *ᵥ aIR -
          ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) • aIR))
      l (nhds 0) := by
  intro m₀
  have hgram := tendsto_frobeniusNormSq_totalChannel_gram_proposed (rH := rH) (rV := rV)
    hmPos htPos hmTop htTop hTR hTI hCross m₀ jStar hNonAliasIrs
  have hTR_sum : Filter.Tendsto (fun k ↦
      (nTR : ℝ) * ∑ s : Fin nTR,
        ‖((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) *
          (star (upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s)) ⬝ᵥ
            upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀))‖ ^ 2)
      l (nhds 0) := by
    have h0 := tendsto_sum_zero (Finset.univ : Finset (Fin nTR))
      (fun s k ↦ ‖((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) *
        (star (upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s)) ⬝ᵥ
          upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀))‖ ^ 2)
      fun s _ ↦ by
        have ht := (tendsto_star_dotProduct_upaResponse_zero hrPos hrTop
          (hNonAliasR_TR_IR s)).const_mul ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ)
        simpa only [mul_zero, norm_zero, zero_pow two_ne_zero] using (ht.norm).pow 2
    simpa only [mul_zero] using h0.const_mul (nTR : ℝ)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _) ?_
    (by simpa only [mul_zero, add_zero] using (hgram.const_mul 2).add (hTR_sum.const_mul 2))
  filter_upwards [hrPos] with k hrk
  set H_tot := totalChannel (svChannel (rH k) (rV k) (tH k) (tV k) ρ P_TR)
    (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)
    (proposedIrsMatrix (mH k) (mV k) ρ
      (P_TI.azR jStar) (P_TI.elR jStar) (P_IR.azT m₀) (P_IR.elT m₀))
    (svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI)
  set aIR := upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀)
  set L_target :=
    (∑ s : Fin nTR, ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) •
      Matrix.vecMulVec (upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s))
        (star (upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s)))) +
    ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) •
      Matrix.vecMulVec aIR (star aIR)
  have hsplit : (H_tot * H_totᴴ) *ᵥ aIR -
      ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) • aIR =
      (H_tot * H_totᴴ - L_target) *ᵥ aIR +
        (L_target *ᵥ aIR - ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) • aIR) := by
    rw [Matrix.sub_mulVec]; abel
  dsimp only
  rw [hsplit]
  refine (vecNormSq_add_le _ _).trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (vecNormSq_mulVec_le_frobeniusNormSq_mul _ _).trans
      (mul_le_of_le_one_right (frobeniusNormSq_nonneg _)
        (vecNormSq_upaResponse_le_one _ _ _ _ _))
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hL : L_target *ᵥ aIR -
        ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) • aIR =
        ∑ s : Fin nTR, (((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) *
          (star (upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s)) ⬝ᵥ aIR)) •
          upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s) := by
      dsimp only [L_target]
      rw [Matrix.add_mulVec, Matrix.sum_mulVec]
      have hself : (((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec aIR (star aIR)) *ᵥ aIR =
          ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) • aIR := by
        rw [Matrix.smul_mulVec, vecMulVec_star_mulVec,
          star_dotProduct_upaResponse_self hrk.1 hrk.2, one_smul]
      rw [hself, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.smul_mulVec, vecMulVec_star_mulVec, smul_smul]
    rw [hL]
    refine (vecNormSq_sum_le Finset.univ _).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (Nat.cast_nonneg _)
    rw [vecNormSq_smul]
    exact mul_le_of_le_one_right (sq_nonneg _) (vecNormSq_upaResponse_le_one _ _ _ _ _)

/-- **Proposition 2 (Eq. (20))**: Under `Φ = proposedIrsMatrix`, each receive steering vector
`a_r(φ^r_{TR, s}, θ^r_{TR, s})` of the direct path is an asymptotic eigenvector of `H_tot H_totᴴ`
with eigenvalue `|α_{TR, s}|²` as `N_t, N_r, M → ∞`. -/
theorem proposition2_tr_eigenvector {ι : Type*} {l : Filter ι}
    {nTR nIR nTI : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hnIR : 0 < nIR) (jStar : Fin nTI) (s : Fin nTR)
    (hTR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azT s₁) (P_TR.elT s₁) (P_TR.azT s₂) (P_TR.elT s₂))
    (hTI : ∀ j₁ j₂ : Fin nTI, j₁ ≠ j₂ →
      AnglePairNonAliased ρ (P_TI.azT j₁) (P_TI.elT j₁) (P_TI.azT j₂) (P_TI.elT j₂))
    (hCross : ∀ (s : Fin nTR) (j : Fin nTI),
      AnglePairNonAliased ρ (P_TR.azT s) (P_TR.elT s) (P_TI.azT j) (P_TI.elT j))
    (hNonAliasIrs : ∀ (m : Fin nIR) (p : Fin nTI), (m, p) ≠ (⟨0, hnIR⟩, jStar) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)
        (diffFreqF P_IR P_TI ⟨0, hnIR⟩ jStar) (diffFreqG P_IR P_TI ⟨0, hnIR⟩ jStar))
    (hNonAliasR_TR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azR s₁) (P_TR.elR s₁) (P_TR.azR s₂) (P_TR.elR s₂))
    (hNonAliasR_TR_IR : ∀ s' : Fin nTR,
      AnglePairNonAliased ρ (P_TR.azR s') (P_TR.elR s')
        (P_IR.azR ⟨0, hnIR⟩) (P_IR.elR ⟨0, hnIR⟩)) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    Filter.Tendsto
      (fun k ↦
        let H_TR := svChannel (rH k) (rV k) (tH k) (tV k) ρ P_TR
        let H_IR := svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
        let H_TI := svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI
        let Φ := proposedIrsMatrix (mH k) (mV k) ρ
          (P_TI.azR jStar) (P_TI.elR jStar) (P_IR.azT m₀) (P_IR.elT m₀)
        let H_tot := totalChannel H_TR H_IR Φ H_TI
        let aTR := upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s)
        vecNormSq ((H_tot * H_totᴴ) *ᵥ aTR - ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) • aTR))
      l (nhds 0) := by
  intro m₀
  have hgram := tendsto_frobeniusNormSq_totalChannel_gram_proposed (rH := rH) (rV := rV)
    hmPos htPos hmTop htTop hTR hTI hCross m₀ jStar hNonAliasIrs
  have hTR_sum : Filter.Tendsto (fun k ↦
      (nTR : ℝ) * ∑ s' ∈ Finset.univ.erase s,
        ‖((‖P_TR.gain s'‖ ^ 2 : ℝ) : ℂ) *
          (star (upaResponse (rH k) (rV k) ρ (P_TR.azR s') (P_TR.elR s')) ⬝ᵥ
            upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s))‖ ^ 2)
      l (nhds 0) := by
    have h0 := tendsto_sum_zero (Finset.univ.erase s)
      (fun s' k ↦ ‖((‖P_TR.gain s'‖ ^ 2 : ℝ) : ℂ) *
        (star (upaResponse (rH k) (rV k) ρ (P_TR.azR s') (P_TR.elR s')) ⬝ᵥ
          upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s))‖ ^ 2)
      fun s' hs' ↦ by
        have ht := (tendsto_star_dotProduct_upaResponse_zero hrPos hrTop
          (hNonAliasR_TR s' s (Finset.ne_of_mem_erase hs'))).const_mul
            ((‖P_TR.gain s'‖ ^ 2 : ℝ) : ℂ)
        simpa only [mul_zero, norm_zero, zero_pow two_ne_zero] using (ht.norm).pow 2
    simpa only [mul_zero] using h0.const_mul (nTR : ℝ)
  have hIR_term : Filter.Tendsto (fun k ↦
      ‖((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) *
        (star (upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀)) ⬝ᵥ
          upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s))‖ ^ 2)
      l (nhds 0) := by
    have ht := (tendsto_star_dotProduct_upaResponse_zero hrPos hrTop
      (hNonAliasR_TR_IR s).symm).const_mul ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ)
    simpa only [mul_zero, norm_zero, zero_pow two_ne_zero] using (ht.norm).pow 2
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _) ?_
    (by simpa only [mul_zero, add_zero] using
      (hgram.const_mul 2).add (((hTR_sum.const_mul 2).add (hIR_term.const_mul 2)).const_mul 2))
  filter_upwards [hrPos] with k hrk
  set H_tot := totalChannel (svChannel (rH k) (rV k) (tH k) (tV k) ρ P_TR)
    (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)
    (proposedIrsMatrix (mH k) (mV k) ρ
      (P_TI.azR jStar) (P_TI.elR jStar) (P_IR.azT m₀) (P_IR.elT m₀))
    (svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI)
  set aTR := upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s)
  set aIR := upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀)
  set L_target :=
    (∑ s' : Fin nTR, ((‖P_TR.gain s'‖ ^ 2 : ℝ) : ℂ) •
      Matrix.vecMulVec (upaResponse (rH k) (rV k) ρ (P_TR.azR s') (P_TR.elR s'))
        (star (upaResponse (rH k) (rV k) ρ (P_TR.azR s') (P_TR.elR s')))) +
    ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) •
      Matrix.vecMulVec aIR (star aIR)
  have hsplit : (H_tot * H_totᴴ) *ᵥ aTR - ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) • aTR =
      (H_tot * H_totᴴ - L_target) *ᵥ aTR +
        (L_target *ᵥ aTR - ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) • aTR) := by
    rw [Matrix.sub_mulVec]; abel
  dsimp only
  rw [hsplit]
  refine (vecNormSq_add_le _ _).trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (vecNormSq_mulVec_le_frobeniusNormSq_mul _ _).trans
      (mul_le_of_le_one_right (frobeniusNormSq_nonneg _)
        (vecNormSq_upaResponse_le_one _ _ _ _ _))
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hL : L_target *ᵥ aTR - ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) • aTR =
        (∑ s' ∈ Finset.univ.erase s, (((‖P_TR.gain s'‖ ^ 2 : ℝ) : ℂ) *
          (star (upaResponse (rH k) (rV k) ρ (P_TR.azR s') (P_TR.elR s')) ⬝ᵥ aTR)) •
          upaResponse (rH k) (rV k) ρ (P_TR.azR s') (P_TR.elR s')) +
        (((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) *
          (star aIR ⬝ᵥ aTR)) • aIR := by
      dsimp only [L_target]
      rw [Matrix.add_mulVec, Matrix.sum_mulVec,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      have hself : (((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec aTR (star aTR)) *ᵥ aTR =
          ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) • aTR := by
        rw [Matrix.smul_mulVec, vecMulVec_star_mulVec,
          star_dotProduct_upaResponse_self hrk.1 hrk.2, one_smul]
      rw [hself, add_assoc, add_sub_cancel_left]
      congr 1
      · refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [Matrix.smul_mulVec, vecMulVec_star_mulVec, smul_smul]
      · rw [Matrix.smul_mulVec, vecMulVec_star_mulVec, smul_smul]
    rw [hL]
    refine (vecNormSq_add_le _ _).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ((vecNormSq_sum_le (Finset.univ.erase s) _).trans ?_)
        (by norm_num)
      refine mul_le_mul
        (Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.erase s)))
        (Finset.sum_le_sum fun s' _ ↦ ?_)
        (Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _) (Nat.cast_nonneg _)
      rw [vecNormSq_smul]
      exact mul_le_of_le_one_right (sq_nonneg _) (vecNormSq_upaResponse_le_one _ _ _ _ _)
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [vecNormSq_smul]
      exact mul_le_of_le_one_right (sq_nonneg _) (vecNormSq_upaResponse_le_one _ _ _ _ _)

/-! ### Adjusted Total Channel `H_tot⋆` & Quadratic Scaling (Eqs. (25)–(26)) -/

/-- Asymptotic structure of the adjusted total channel
`H_tot⋆ → H_TR + α_{TI,0} α_{IR,0} a_r(IR, 0) a_t(TI, 0)ᴴ` in Frobenius norm as `M = mH * mV → ∞`,
independently of `(tH, tV, rH, rV)` (Eq. (25)). -/
theorem tendsto_frobeniusNormSq_adjustedTotalChannel_sub {ι : Type*} {l : Filter ι}
    {nTR nIR nTI : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (hNonAlias : ∀ (m : Fin nIR) (p : Fin nTI), (m, p) ≠ (⟨0, hnIR⟩, ⟨0, hnTI⟩) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)
        (diffFreqF P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩)
        (diffFreqG P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩)) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    Filter.Tendsto
      (fun k ↦
        let H_TR := svChannel (rH k) (rV k) (tH k) (tV k) ρ P_TR
        let H_IR := svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
        let H_TI := svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI
        let Φ_star := proposedIrsMatrix (mH k) (mV k) ρ
          (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀)
        let H_tot_star := totalChannel H_TR H_IR Φ_star H_TI
        frobeniusNormSq (H_tot_star -
          (H_TR + (P_TI.gain j₀ * P_IR.gain m₀) • Matrix.vecMulVec
            (upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀))
            (star (upaResponse (tH k) (tV k) ρ (P_TI.azT j₀) (P_TI.elT j₀))))))
      l (nhds 0) := by
  intro m₀ j₀
  let C := fun k ↦ (txArrayMatrix (mH k) (mV k) ρ P_IR)ᴴ *
    proposedIrsMatrix (mH k) (mV k) ρ (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀) *
    rxArrayMatrix (mH k) (mV k) ρ P_TI
  have hle : ∀ k,
      let H_TR := svChannel (rH k) (rV k) (tH k) (tV k) ρ P_TR
      let H_IR := svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
      let H_TI := svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI
      let Φ_star := proposedIrsMatrix (mH k) (mV k) ρ
        (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀)
      let H_tot_star := totalChannel H_TR H_IR Φ_star H_TI
      frobeniusNormSq (H_tot_star -
        (H_TR + (P_TI.gain j₀ * P_IR.gain m₀) • Matrix.vecMulVec
          (upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀))
          (star (upaResponse (tH k) (tV k) ρ (P_TI.azT j₀) (P_TI.elT j₀))))) ≤
        (nIR : ℝ) * ∑ m : Fin nIR, (nTI : ℝ) * ∑ p : Fin nTI,
          ‖P_IR.gain m * P_TI.gain p * (C k m p - if m = m₀ ∧ p = j₀ then 1 else 0)‖ ^ 2 := by
    intro k
    dsimp only
    rw [totalChannel_def, add_sub_add_left_eq_sub]
    have hcas : svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR *
        proposedIrsMatrix (mH k) (mV k) ρ
          (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀) *
        svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI =
        ∑ m : Fin nIR, ∑ p : Fin nTI,
          (P_IR.gain m * P_TI.gain p * C k m p) • Matrix.vecMulVec
            (upaResponse (rH k) (rV k) ρ (P_IR.azR m) (P_IR.elR m))
            (star (upaResponse (tH k) (tV k) ρ (P_TI.azT p) (P_TI.elT p))) := by
      rw [svChannel_eq_mul_gain_mul_conjTranspose, svChannel_eq_mul_gain_mul_conjTranspose]
      ext i u
      have hassoc :
          rxArrayMatrix (rH k) (rV k) ρ P_IR * gainMatrix P_IR *
            (txArrayMatrix (mH k) (mV k) ρ P_IR)ᴴ *
          proposedIrsMatrix (mH k) (mV k) ρ
            (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀) *
          (rxArrayMatrix (mH k) (mV k) ρ P_TI * gainMatrix P_TI *
            (txArrayMatrix (tH k) (tV k) ρ P_TI)ᴴ) =
          rxArrayMatrix (rH k) (rV k) ρ P_IR *
            (gainMatrix P_IR * C k * gainMatrix P_TI) *
            (txArrayMatrix (tH k) (tV k) ρ P_TI)ᴴ := by
        simp only [C, Matrix.mul_assoc]
      rw [hassoc]
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, rxArrayMatrix_apply, Matrix.conjTranspose_apply,
        txArrayMatrix_apply, Pi.star_apply, gainMatrix_def, Matrix.diagonal_apply,
        ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    have hdiag : (P_TI.gain j₀ * P_IR.gain m₀) • Matrix.vecMulVec
          (upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀))
          (star (upaResponse (tH k) (tV k) ρ (P_TI.azT j₀) (P_TI.elT j₀))) =
        ∑ m : Fin nIR, ∑ p : Fin nTI,
          (P_IR.gain m * P_TI.gain p * (if m = m₀ ∧ p = j₀ then (1 : ℂ) else 0)) •
            Matrix.vecMulVec
              (upaResponse (rH k) (rV k) ρ (P_IR.azR m) (P_IR.elR m))
              (star (upaResponse (tH k) (tV k) ρ (P_TI.azT p) (P_TI.elT p))) := by
      have h1 : ∀ m : Fin nIR,
          (∑ p : Fin nTI,
            (P_IR.gain m * P_TI.gain p * (if m = m₀ ∧ p = j₀ then (1 : ℂ) else 0)) •
              Matrix.vecMulVec
                (upaResponse (rH k) (rV k) ρ (P_IR.azR m) (P_IR.elR m))
                (star (upaResponse (tH k) (tV k) ρ (P_TI.azT p) (P_TI.elT p)))) =
          if m = m₀ then
            (P_TI.gain j₀ * P_IR.gain m₀) • Matrix.vecMulVec
              (upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀))
              (star (upaResponse (tH k) (tV k) ρ (P_TI.azT j₀) (P_TI.elT j₀)))
          else 0 := by
        intro m
        split_ifs with hm
        · subst hm
          simp only [true_and, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm (P_IR.gain m₀)]
        · simp [hm]
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hcas, hdiag, ← Finset.sum_sub_distrib]
    have hcongr : (∑ m : Fin nIR,
        ((∑ p : Fin nTI, (P_IR.gain m * P_TI.gain p * C k m p) •
            Matrix.vecMulVec (upaResponse (rH k) (rV k) ρ (P_IR.azR m) (P_IR.elR m))
              (star (upaResponse (tH k) (tV k) ρ (P_TI.azT p) (P_TI.elT p)))) -
          (∑ p : Fin nTI, (P_IR.gain m * P_TI.gain p * (if m = m₀ ∧ p = j₀ then 1 else 0)) •
            Matrix.vecMulVec (upaResponse (rH k) (rV k) ρ (P_IR.azR m) (P_IR.elR m))
              (star (upaResponse (tH k) (tV k) ρ (P_TI.azT p) (P_TI.elT p)))))) =
        ∑ m : Fin nIR, ∑ p : Fin nTI,
          (P_IR.gain m * P_TI.gain p * (C k m p - if m = m₀ ∧ p = j₀ then 1 else 0)) •
            Matrix.vecMulVec (upaResponse (rH k) (rV k) ρ (P_IR.azR m) (P_IR.elR m))
              (star (upaResponse (tH k) (tV k) ρ (P_TI.azT p) (P_TI.elT p))) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← sub_smul, ← mul_sub]
    rw [hcongr]
    refine (frobeniusNormSq_sum_le Finset.univ _).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (Nat.cast_nonneg _)
    refine (frobeniusNormSq_sum_le Finset.univ _).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (Nat.cast_nonneg _)
    rw [frobeniusNormSq_smul, frobeniusNormSq_vecMulVec_eq, vecNormSq_star]
    have h1 : vecNormSq (upaResponse (rH k) (rV k) ρ (P_IR.azR m) (P_IR.elR m)) *
        vecNormSq (upaResponse (tH k) (tV k) ρ (P_TI.azT p) (P_TI.elT p)) ≤ 1 := by
      simpa only [mul_one] using mul_le_mul
        (vecNormSq_upaResponse_le_one (rH k) (rV k) ρ (P_IR.azR m) (P_IR.elR m))
        (vecNormSq_upaResponse_le_one (tH k) (tV k) ρ (P_TI.azT p) (P_TI.elT p))
        (vecNormSq_nonneg _) zero_le_one
    exact mul_le_of_le_one_right (sq_nonneg _) h1
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ frobeniusNormSq_nonneg _)
    (Filter.Eventually.of_forall hle) ?_
  have hsum := tendsto_sum_zero (Finset.univ : Finset (Fin nIR))
    (fun m k ↦ (nTI : ℝ) * ∑ p : Fin nTI,
      ‖P_IR.gain m * P_TI.gain p * (C k m p - if m = m₀ ∧ p = j₀ then 1 else 0)‖ ^ 2)
    fun m _ ↦ by
      have hin := tendsto_sum_zero (Finset.univ : Finset (Fin nTI))
        (fun p k ↦
          ‖P_IR.gain m * P_TI.gain p * (C k m p - if m = m₀ ∧ p = j₀ then 1 else 0)‖ ^ 2)
        fun p _ ↦ by
          have hc := tendsto_irs_coupling_matrix hmPos hmTop m₀ j₀ hNonAlias m p
          have hsub : Filter.Tendsto
              (fun k ↦ C k m p - if m = m₀ ∧ p = j₀ then (1 : ℂ) else 0) l (nhds 0) := by
            simpa only [sub_self] using
              hc.sub (tendsto_const_nhds (x := if m = m₀ ∧ p = j₀ then (1 : ℂ) else 0))
          simpa only [mul_zero, norm_zero, zero_pow two_ne_zero] using
            ((hsub.const_mul (P_IR.gain m * P_TI.gain p)).norm).pow 2
      simpa only [mul_zero] using hin.const_mul (nTI : ℝ)
  simpa only [mul_zero] using hsum.const_mul (nIR : ℝ)

/-- Quadratic scaling lower bound in the number of IRS elements `M` (Eq. (26)):
when path gains have second moments `(M * N_t / N_path^TI) * 10^(-0.1 PL(d_TI))` and
`(N_r * M / N_path^IR) * 10^(-0.1 PL(d_IR))`, and the sorted maximum gains `|α_{TI, 0}|²` and
`|α_{IR, 0}|²` are independent, their expected product scales at least as `M² c` where
`c = N_t N_r 10^(-0.1 (PL(d_TI) + PL(d_IR))) / (N_path^TI N_path^IR)`. -/
theorem integral_max_sq_gain_prod_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω}
    {nTI nIR : ℕ} [NeZero nTI] [NeZero nIR]
    {M N_t N_r : ℕ} {plTI plIR : ℝ}
    (α_TI : Fin nTI → Ω → ℂ) (α_IR : Fin nIR → Ω → ℂ)
    (hMeasTI : ∀ q, Measurable (α_TI q)) (hMeasIR : ∀ m, Measurable (α_IR m))
    (hIntTI : ∀ q, MeasureTheory.Integrable (fun ω ↦ ‖α_TI q ω‖ ^ 2) P)
    (hIntIR : ∀ m, MeasureTheory.Integrable (fun ω ↦ ‖α_IR m ω‖ ^ 2) P)
    (hVarTI : ∀ q, ∫ ω, ‖α_TI q ω‖ ^ 2 ∂P =
      ((M * N_t : ℕ) : ℝ) / (nTI : ℝ) * (10 : ℝ) ^ (-0.1 * plTI))
    (hVarIR : ∀ m, ∫ ω, ‖α_IR m ω‖ ^ 2 ∂P =
      ((N_r * M : ℕ) : ℝ) / (nIR : ℝ) * (10 : ℝ) ^ (-0.1 * plIR))
    (hIndep : ProbabilityTheory.IndepFun
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun q : Fin nTI ↦ ‖α_TI q ω‖ ^ 2))
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun m : Fin nIR ↦ ‖α_IR m ω‖ ^ 2)) P) :
    let aTI0 := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun q : Fin nTI ↦ ‖α_TI q ω‖ ^ 2)
    let aIR0 := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun m : Fin nIR ↦ ‖α_IR m ω‖ ^ 2)
    let c : ℝ := ((N_t * N_r : ℕ) : ℝ) * (10 : ℝ) ^ (-0.1 * (plTI + plIR)) /
      ((nTI * nIR : ℕ) : ℝ)
    (M : ℝ) ^ 2 * c ≤ ∫ ω, aTI0 ω * aIR0 ω ∂P := by
  intro aTI0 aIR0 c
  have hMeas_sup : ∀ {n : ℕ} [NeZero n] (f : Fin n → Ω → ℂ),
      (∀ i, Measurable (f i)) →
      Measurable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖f i ω‖ ^ 2)) := by
    intro n _ f hf
    have hfun : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖f i ω‖ ^ 2)) =
        Finset.univ.sup' Finset.univ_nonempty (fun (i : Fin n) (ω : Ω) ↦ ‖f i ω‖ ^ 2) := by
      ext ω
      simp only [Finset.sup'_apply]
    rw [hfun]
    exact Finset.measurable_sup' Finset.univ_nonempty fun i _ ↦ (hf i).norm.pow_const 2
  have hInt_sup : ∀ {n : ℕ} [NeZero n] (f : Fin n → Ω → ℂ),
      (∀ i, Measurable (f i)) →
      (∀ i, MeasureTheory.Integrable (fun ω ↦ ‖f i ω‖ ^ 2) P) →
      MeasureTheory.Integrable
        (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖f i ω‖ ^ 2)) P := by
    intro n _ f hmf hif
    refine MeasureTheory.Integrable.mono'
      (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hif i)
      (hMeas_sup f hmf).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖f i ω‖ ^ 2) :=
      le_trans (sq_nonneg _) (Finset.le_sup' (fun i : Fin n ↦ ‖f i ω‖ ^ 2) (Finset.mem_univ 0))
    rw [Real.norm_of_nonneg hnn, Finset.sup'_le_iff]
    intro i _
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖f j ω‖) (Finset.mem_univ i)
  have hIntA : MeasureTheory.Integrable aTI0 P := hInt_sup α_TI hMeasTI hIntTI
  have hIntB : MeasureTheory.Integrable aIR0 P := hInt_sup α_IR hMeasIR hIntIR
  have hprod := hIndep.integral_fun_mul_eq_mul_integral hIntA.aestronglyMeasurable
    hIntB.aestronglyMeasurable
  have hleA : ∫ ω, ‖α_TI 0 ω‖ ^ 2 ∂P ≤ ∫ ω, aTI0 ω ∂P :=
    MeasureTheory.integral_mono (hIntTI 0) hIntA fun ω ↦
      Finset.le_sup' (fun q : Fin nTI ↦ ‖α_TI q ω‖ ^ 2) (Finset.mem_univ 0)
  have hleB : ∫ ω, ‖α_IR 0 ω‖ ^ 2 ∂P ≤ ∫ ω, aIR0 ω ∂P :=
    MeasureTheory.integral_mono (hIntIR 0) hIntB fun ω ↦
      Finset.le_sup' (fun m : Fin nIR ↦ ‖α_IR m ω‖ ^ 2) (Finset.mem_univ 0)
  have h0A : 0 ≤ ∫ ω, ‖α_TI 0 ω‖ ^ 2 ∂P :=
    MeasureTheory.integral_nonneg fun ω ↦ sq_nonneg _
  have h0B : 0 ≤ ∫ ω, ‖α_IR 0 ω‖ ^ 2 ∂P :=
    MeasureTheory.integral_nonneg fun ω ↦ sq_nonneg _
  have hge_prod : (∫ ω, ‖α_TI 0 ω‖ ^ 2 ∂P) * (∫ ω, ‖α_IR 0 ω‖ ^ 2 ∂P) ≤
      (∫ ω, aTI0 ω ∂P) * (∫ ω, aIR0 ω ∂P) :=
    mul_le_mul hleA hleB h0B (h0A.trans hleA)
  have heq : (M : ℝ) ^ 2 * c = (∫ ω, ‖α_TI 0 ω‖ ^ 2 ∂P) * (∫ ω, ‖α_IR 0 ω‖ ^ 2 ∂P) := by
    rw [hVarTI 0, hVarIR 0]
    dsimp only [c]
    have hexp : (10 : ℝ) ^ (-0.1 * plTI) * (10 : ℝ) ^ (-0.1 * plIR) =
        (10 : ℝ) ^ (-0.1 * (plTI + plIR)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
      congr 1; ring
    push_cast
    calc (M : ℝ) ^ 2 * ((N_t : ℝ) * (N_r : ℝ) * (10 : ℝ) ^ (-0.1 * (plTI + plIR)) /
          ((nTI : ℝ) * (nIR : ℝ)))
        = ((M : ℝ) * (N_t : ℝ) / (nTI : ℝ)) * ((N_r : ℝ) * (M : ℝ) / (nIR : ℝ)) *
            (10 : ℝ) ^ (-0.1 * (plTI + plIR)) := by ring
      _ = ((M : ℝ) * (N_t : ℝ) / (nTI : ℝ)) * ((N_r : ℝ) * (M : ℝ) / (nIR : ℝ)) *
            ((10 : ℝ) ^ (-0.1 * plTI) * (10 : ℝ) ^ (-0.1 * plIR)) := by rw [hexp]
      _ = _ := by ring
  rw [heq, hprod]
  exact hge_prod

end Papers.arxiv_2105_13647

end
