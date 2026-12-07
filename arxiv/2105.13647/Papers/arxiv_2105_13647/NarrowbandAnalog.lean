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


public import Papers.arxiv_2105_13647.EffectiveChannel

/-!
# Narrowband Analog Beamformer Design (Section III.C, Eqs. (31)–(33))

This module formalizes the narrowband analog precoder `F_RF⋆` and combiner `W_RF⋆` (Eqs. (31)–(32),
Algorithm 1 Step 2) and proves that the resulting effective channel `H_eff⋆ = W_RF⋆ᴴ H_tot⋆ F_RF⋆`
asymptotically attains the full-channel waterfilling spectral efficiency `R_max(H_tot⋆)` (Eq. (33))
from Section III.C of `arXiv:2105.13647v5`.

## Main declarations

- `alg1RxColSelector`, `alg1TxColSelector`, `alg1AnalogCombiner`, `alg1AnalogPrecoder`: concrete
  top-`ℓ₂`-norm column selection constructions for Eqs. (31)–(32).
- `tendsto_maxSpectralEfficiency_narrowband_analog_of_isTopNorm`,
  `tendsto_maxSpectralEfficiency_narrowband_analog`: constant-modulus feasibility, asymptotic
  semi-unitarity, and asymptotic optimality of the narrowband analog beamformers (Eq. (33)).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Narrowband Analog Beamformer Construction & Optimality (Eqs. (31)–(33), Alg. 1) -/

/-- Canonical top-`rRF` receive column selector ranking columns of `(H_tot⋆)ᴴ A_r` by squared
`ℓ₂`-norm (Eq. (32)). -/
def alg1RxColSelector {nTR nIR rRF : ℕ} (hrRF : rRF ≤ nTR + nIR)
    {rH rV : ℕ} (W_score : Matrix (Fin rH × Fin rV) (Fin (nTR + nIR)) ℂ) :
    Fin rRF ↪ Fin (nTR + nIR) :=
  topScoreSelection (by simpa [Fintype.card_fin] using hrRF) (colNormSq W_score)

theorem alg1RxColSelector_def {nTR nIR rRF : ℕ} (hrRF : rRF ≤ nTR + nIR)
    {rH rV : ℕ} (W_score : Matrix (Fin rH × Fin rV) (Fin (nTR + nIR)) ℂ) :
    alg1RxColSelector hrRF W_score =
      topScoreSelection (by simpa [Fintype.card_fin] using hrRF) (colNormSq W_score) := by
  rfl

/-- Canonical top-`tRF` transmit column selector ranking columns of `H_tot⋆ A_t` by squared
`ℓ₂`-norm (Eq. (31)). -/
def alg1TxColSelector {nTR nTI tRF : ℕ} (htRF : tRF ≤ nTR + nTI)
    {rH rV : ℕ} (F_score : Matrix (Fin rH × Fin rV) (Fin (nTR + nTI)) ℂ) :
    Fin tRF ↪ Fin (nTR + nTI) :=
  topScoreSelection (by simpa [Fintype.card_fin] using htRF) (colNormSq F_score)

theorem alg1TxColSelector_def {nTR nTI tRF : ℕ} (htRF : tRF ≤ nTR + nTI)
    {rH rV : ℕ} (F_score : Matrix (Fin rH × Fin rV) (Fin (nTR + nTI)) ℂ) :
    alg1TxColSelector htRF F_score =
      topScoreSelection (by simpa [Fintype.card_fin] using htRF) (colNormSq F_score) := by
  rfl

/-- Narrowband analog combiner `W_RF⋆` from Eq. (32) and Algorithm 1 Step 2. -/
def alg1AnalogCombiner {nTR nIR rRF : ℕ} (hrRF : rRF ≤ nTR + nIR)
    (rH rV : ℕ) (ρ : ℝ) (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR)
    {tH tV : ℕ} (H_tot : Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ) :
    Matrix (Fin rH × Fin rV) (Fin rRF) ℂ :=
  selectCols (candidateRxArray rH rV ρ P_TR P_IR)
    (alg1RxColSelector hrRF (H_totᴴ * candidateRxArray rH rV ρ P_TR P_IR))

theorem alg1AnalogCombiner_def {nTR nIR rRF : ℕ} (hrRF : rRF ≤ nTR + nIR)
    (rH rV : ℕ) (ρ : ℝ) (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR)
    {tH tV : ℕ} (H_tot : Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ) :
    alg1AnalogCombiner hrRF rH rV ρ P_TR P_IR H_tot =
      selectCols (candidateRxArray rH rV ρ P_TR P_IR)
        (alg1RxColSelector hrRF (H_totᴴ * candidateRxArray rH rV ρ P_TR P_IR)) := by rfl

/-- Narrowband analog precoder `F_RF⋆` from Eq. (31) and Algorithm 1 Step 2. -/
def alg1AnalogPrecoder {nTR nTI tRF : ℕ} (htRF : tRF ≤ nTR + nTI)
    (tH tV : ℕ) (ρ : ℝ) (P_TR : ChannelPathData nTR) (P_TI : ChannelPathData nTI)
    {rH rV : ℕ} (H_tot : Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ) :
    Matrix (Fin tH × Fin tV) (Fin tRF) ℂ :=
  selectCols (candidateTxArray tH tV ρ P_TR P_TI)
    (alg1TxColSelector htRF (H_tot * candidateTxArray tH tV ρ P_TR P_TI))

theorem alg1AnalogPrecoder_def {nTR nTI tRF : ℕ} (htRF : tRF ≤ nTR + nTI)
    (tH tV : ℕ) (ρ : ℝ) (P_TR : ChannelPathData nTR) (P_TI : ChannelPathData nTI)
    {rH rV : ℕ} (H_tot : Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ) :
    alg1AnalogPrecoder htRF tH tV ρ P_TR P_TI H_tot =
      selectCols (candidateTxArray tH tV ρ P_TR P_TI)
        (alg1TxColSelector htRF (H_tot * candidateTxArray tH tV ρ P_TR P_TI)) := by rfl

/-- Narrowband analog optimality (Section III.C, Eqs. (31)–(33)) for ANY top-`N_RF` `ℓ₂`-norm
column selectors `(p k, c k)`: constant-modulus feasibility, uniform asymptotic semi-unitarity,
and `|R_max(H_eff⋆) - R_max(H_tot⋆)| → 0`. -/
theorem tendsto_maxSpectralEfficiency_narrowband_analog_of_isTopNorm {ι : Type*} {l : Filter ι}
    {nTR nIR nTI rRF tRF Ns : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx)
    (hNs_r : Ns ≤ rRF) (hNs_t : Ns ≤ tRF)
    (hrNs : ∀ᶠ k in l, Ns ≤ rH k * rV k)
    (htNs : ∀ᶠ k in l, Ns ≤ tH k * tV k)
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
    (π : Fin (nTR + 1) ≃ Fin (nTR + 1))
    (hπ : Antitone (fun a ↦
      ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π a)‖))
    (hGapR : ∀ hk : rRF < nTR + 1,
      ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π ⟨rRF, hk⟩)‖ = 0 ∨
      (∃ _ : 0 < rRF,
        ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π ⟨rRF, hk⟩)‖ <
        ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩)
          (π ⟨rRF - 1, by omega⟩)‖))
    (hGapT : ∀ hk : tRF < nTR + 1,
      ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π ⟨tRF, hk⟩)‖ = 0 ∨
      (∃ _ : 0 < tRF,
        ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π ⟨tRF, hk⟩)‖ <
        ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩)
          (π ⟨tRF - 1, by omega⟩)‖))
    (p : ι → (Fin rRF ↪ Fin (nTR + nIR))) (c : ι → (Fin tRF ↪ Fin (nTR + nTI)))
    (hp_top : ∀ᶠ k in l,
      let H_tot := proposedTotalChannel hnIR hnTI (rH k) (rV k) (mH k) (mV k) (tH k) (tV k) ρ
        P_TR P_IR P_TI
      IsTopScoreSelection
        (colNormSq (H_totᴴ * candidateRxArray (rH k) (rV k) ρ P_TR P_IR)) (p k))
    (hc_top : ∀ᶠ k in l,
      let H_tot := proposedTotalChannel hnIR hnTI (rH k) (rV k) (mH k) (mV k) (tH k) (tV k) ρ
        P_TR P_IR P_TI
      IsTopScoreSelection
        (colNormSq (H_tot * candidateTxArray (tH k) (tV k) ρ P_TR P_TI)) (c k)) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    let H_tot_star := fun k ↦
      proposedTotalChannel hnIR hnTI (rH k) (rV k) (mH k) (mV k) (tH k) (tV k) ρ P_TR P_IR P_TI
    let W_RF_star := fun k ↦ selectCols (candidateRxArray (rH k) (rV k) ρ P_TR P_IR) (p k)
    let F_RF_star := fun k ↦ selectCols (candidateTxArray (tH k) (tV k) ρ P_TR P_TI) (c k)
    let H_eff_star := fun k ↦ effectiveChannel (W_RF_star k) (H_tot_star k) (F_RF_star k)
    let D_ideal := idealActiveChannel Ns (activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀))
    (∀ k, HasConstantModulus (1 / Real.sqrt ((rH k * rV k : ℕ) : ℝ)) (W_RF_star k)) ∧
    (∀ k, HasConstantModulus (1 / Real.sqrt ((tH k * tV k : ℕ) : ℝ)) (F_RF_star k)) ∧
    Filter.Tendsto (fun k ↦ frobeniusNormSq ((W_RF_star k)ᴴ * W_RF_star k - 1)) l (nhds 0) ∧
    Filter.Tendsto (fun k ↦ frobeniusNormSq ((F_RF_star k)ᴴ * F_RF_star k - 1)) l (nhds 0) ∧
    Filter.Tendsto (fun k ↦ maxSpectralEfficiency σSq Ptx Ns (H_eff_star k)) l
      (nhds (maxSpectralEfficiency σSq Ptx Ns D_ideal)) ∧
    Filter.Tendsto (fun k ↦ |maxSpectralEfficiency σSq Ptx Ns (H_eff_star k) -
      maxSpectralEfficiency σSq Ptx Ns (H_tot_star k)|) l (nhds 0) := by
  intro m₀ j₀ H_tot_star W_RF_star F_RF_star H_eff_star D_ideal
  let g := activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀)
  have hcolR := tendsto_colNormSq_conjTranspose_totalChannel_mul_rxArray hrPos hmPos htPos hrTop
    hmTop htTop hnIR hnTI hNonAlias hAllR hAllT
  have hcolT := tendsto_colNormSq_totalChannel_mul_txArray hrPos hmPos htPos hrTop hmTop htTop
    hnIR hnTI hNonAlias hAllR hAllT
  simp_rw [← proposedTotalChannel_def] at hcolR hcolT
  have hcapR_rRF := eventually_active_subset_of_isTopNorm (activeRxIdx hnIR) g π hπ hGapR
    (fun k ↦ colNormSq ((H_tot_star k)ᴴ * candidateRxArray (rH k) (rV k) ρ P_TR P_IR))
    hcolR p hp_top
  have hcapT_tRF := eventually_active_subset_of_isTopNorm (activeTxIdx hnTI) g π hπ hGapT
    (fun k ↦ colNormSq (H_tot_star k * candidateTxArray (tH k) (tV k) ρ P_TR P_TI))
    hcolT c hc_top
  have hcapR : ∀ᶠ k in l, ∀ a : Fin (nTR + 1), (a : ℕ) < Ns →
      0 < ‖g (π a)‖ → activeRxIdx hnIR (π a) ∈ Set.range (p k) :=
    hcapR_rRF.mono fun k hk a ha hg ↦ hk a (lt_of_lt_of_le ha hNs_r) hg
  have hcapT : ∀ᶠ k in l, ∀ a : Fin (nTR + 1), (a : ℕ) < Ns →
      0 < ‖g (π a)‖ → activeTxIdx hnTI (π a) ∈ Set.range (c k) :=
    hcapT_tRF.mono fun k hk a ha hg ↦ hk a (lt_of_lt_of_le ha hNs_t) hg
  have heff := tendsto_maxSpectralEfficiency_effectiveChannel_of_captures hrPos hmPos htPos
    hrTop hmTop htTop hnIR hnTI hσ hP hNs_r hNs_t hrNs htNs hNonAlias hAllR hAllT p c π hπ
    hcapR hcapT
  have hW_gram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((W_RF_star k)ᴴ * W_RF_star k - 1))
      l (nhds 0) :=
    (tendsto_selectCols_gram_sub_one (fun a ↦ (candidateRxAngles P_TR P_IR a).1)
      (fun a ↦ (candidateRxAngles P_TR P_IR a).2) hrPos hrTop hAllR p).congr fun k ↦ by
        simp only [W_RF_star, candidateRxArray_def]
  have hF_gram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((F_RF_star k)ᴴ * F_RF_star k - 1))
      l (nhds 0) :=
    (tendsto_selectCols_gram_sub_one (fun a ↦ (candidateTxAngles P_TR P_TI a).1)
      (fun a ↦ (candidateTxAngles P_TR P_TI a).2) htPos htTop hAllT c).congr fun k ↦ by
        simp only [F_RF_star, candidateTxArray_def]
  exact ⟨fun k ↦ hasConstantModulus_selectCols_rxArray (rH k) (rV k) ρ P_TR P_IR (p k),
    fun k ↦ hasConstantModulus_selectCols_txArray (tH k) (tV k) ρ P_TR P_TI (c k),
    hW_gram, hF_gram, heff.1, heff.2⟩

/-- Concrete narrowband analog optimality (Eqs. (31)–(33), Algorithm 1 Step 2) for the explicit
constructions `alg1AnalogCombiner` and `alg1AnalogPrecoder`. -/
theorem tendsto_maxSpectralEfficiency_narrowband_analog {ι : Type*} {l : Filter ι}
    {nTR nIR nTI rRF tRF Ns : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx)
    (hNs_r : Ns ≤ rRF) (hNs_t : Ns ≤ tRF)
    (hrRF : rRF ≤ nTR + nIR) (htRF : tRF ≤ nTR + nTI)
    (hrNs : ∀ᶠ k in l, Ns ≤ rH k * rV k)
    (htNs : ∀ᶠ k in l, Ns ≤ tH k * tV k)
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
    (π : Fin (nTR + 1) ≃ Fin (nTR + 1))
    (hπ : Antitone (fun a ↦
      ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π a)‖))
    (hGapR : ∀ hk : rRF < nTR + 1,
      ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π ⟨rRF, hk⟩)‖ = 0 ∨
      (∃ _ : 0 < rRF,
        ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π ⟨rRF, hk⟩)‖ <
        ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩)
          (π ⟨rRF - 1, by omega⟩)‖))
    (hGapT : ∀ hk : tRF < nTR + 1,
      ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π ⟨tRF, hk⟩)‖ = 0 ∨
      (∃ _ : 0 < tRF,
        ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π ⟨tRF, hk⟩)‖ <
        ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩)
          (π ⟨tRF - 1, by omega⟩)‖)) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    let H_tot_star := fun k ↦
      proposedTotalChannel hnIR hnTI (rH k) (rV k) (mH k) (mV k) (tH k) (tV k) ρ P_TR P_IR P_TI
    let W_RF_star := fun k ↦ alg1AnalogCombiner hrRF (rH k) (rV k) ρ P_TR P_IR (H_tot_star k)
    let F_RF_star := fun k ↦ alg1AnalogPrecoder htRF (tH k) (tV k) ρ P_TR P_TI (H_tot_star k)
    let H_eff_star := fun k ↦ effectiveChannel (W_RF_star k) (H_tot_star k) (F_RF_star k)
    let D_ideal := idealActiveChannel Ns (activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀))
    (∀ k, HasConstantModulus (1 / Real.sqrt ((rH k * rV k : ℕ) : ℝ)) (W_RF_star k)) ∧
    (∀ k, HasConstantModulus (1 / Real.sqrt ((tH k * tV k : ℕ) : ℝ)) (F_RF_star k)) ∧
    Filter.Tendsto (fun k ↦ frobeniusNormSq ((W_RF_star k)ᴴ * W_RF_star k - 1)) l (nhds 0) ∧
    Filter.Tendsto (fun k ↦ frobeniusNormSq ((F_RF_star k)ᴴ * F_RF_star k - 1)) l (nhds 0) ∧
    Filter.Tendsto (fun k ↦ maxSpectralEfficiency σSq Ptx Ns (H_eff_star k)) l
      (nhds (maxSpectralEfficiency σSq Ptx Ns D_ideal)) ∧
    Filter.Tendsto (fun k ↦ |maxSpectralEfficiency σSq Ptx Ns (H_eff_star k) -
      maxSpectralEfficiency σSq Ptx Ns (H_tot_star k)|) l (nhds 0) := by
  intro m₀ j₀ H_tot_star W_RF_star F_RF_star H_eff_star D_ideal
  let p : ι → (Fin rRF ↪ Fin (nTR + nIR)) := fun k ↦
    alg1RxColSelector hrRF ((H_tot_star k)ᴴ * candidateRxArray (rH k) (rV k) ρ P_TR P_IR)
  let c : ι → (Fin tRF ↪ Fin (nTR + nTI)) := fun k ↦
    alg1TxColSelector htRF (H_tot_star k * candidateTxArray (tH k) (tV k) ρ P_TR P_TI)
  have hp_top : ∀ᶠ k in l,
      IsTopScoreSelection
        (colNormSq ((H_tot_star k)ᴴ * candidateRxArray (rH k) (rV k) ρ P_TR P_IR)) (p k) :=
    Filter.Eventually.of_forall fun k ↦ by
      dsimp only [p, alg1RxColSelector, H_tot_star]
      exact isTopScoreSelection_topScoreSelection _ _
  have hc_top : ∀ᶠ k in l,
      IsTopScoreSelection
        (colNormSq ((H_tot_star k) * candidateTxArray (tH k) (tV k) ρ P_TR P_TI)) (c k) :=
    Filter.Eventually.of_forall fun k ↦ by
      dsimp only [c, alg1TxColSelector, H_tot_star]
      exact isTopScoreSelection_topScoreSelection _ _
  dsimp only [W_RF_star, F_RF_star, H_eff_star, D_ideal, H_tot_star, m₀, j₀]
  simp_rw [alg1AnalogCombiner_def, alg1AnalogPrecoder_def]
  exact tendsto_maxSpectralEfficiency_narrowband_analog_of_isTopNorm hrPos hmPos htPos hrTop hmTop
    htTop hnIR hnTI hσ hP hNs_r hNs_t hrNs htNs hNonAlias hAllR hAllT π hπ hGapR hGapT p c
    hp_top hc_top

end Papers.arxiv_2105_13647

end
