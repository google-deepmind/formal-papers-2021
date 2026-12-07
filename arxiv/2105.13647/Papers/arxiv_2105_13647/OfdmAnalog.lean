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

public import Papers.arxiv_2105_13647.OfdmChannel

/-!
# MIMO-OFDM Fixed-Subcarrier & Frequency-Counting Analog Beamformers (Section IV.C)

This module proves asymptotic optimality of fixed-subcarrier analog beamformers across all
subcarriers, defines the block concatenation matrices `F_RF^block`, `W_RF^block` (Eqs. (44)–(45))
and frequency-counting Algorithm 2 analog precoder/combiner `F_RF⋆`, `W_RF⋆` (Eqs. (46)–(47),
Alg. 2 Step 2), and proves the pigeonhole frequency capture lemma for `arXiv:2105.13647v5`.

## Main declarations

- `tendsto_ofdm_analog_fixed_subcarrier`: asymptotic sum-rate optimality of fixed-subcarrier
  analog beamformers `(W_{RF, k*}, F_{RF, k*})`.
- `ofdmBlockTxArray`, `ofdmBlockRxArray`, `colFreq`, `candidateArray_cols_injective`,
  `IsTopFreqSelection`, `alg2TxColSelector`, `alg2RxColSelector`, `alg2AnalogPrecoder`,
  `alg2AnalogCombiner`: block concatenation matrices and most-frequent column selectors
  (Eqs. (44)–(47), Algorithm 2 Step 2).
- `ofdm_freq_capture_of_all_subcarriers`: pigeonhole frequency capture showing top-frequency
  selection recovers all active path indices captured across every subcarrier.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Fixed-Subcarrier & Block Frequency-Counting Analog Beamformers (Section IV.C) -/

/-- Asymptotic optimality of narrowband analog beamformers designed from any single fixed
subcarrier `kStar : Fin K` across all subcarriers `k : Fin K` (Section IV.C). -/
theorem tendsto_ofdm_analog_fixed_subcarrier {ι : Type*} {l : Filter ι}
    {nTR nIR nTI K rRF tRF Ns : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hrPos : ∀ᶠ m in l, 0 < rH m ∧ 0 < rV m)
    (hmPos : ∀ᶠ m in l, 0 < mH m ∧ 0 < mV m)
    (htPos : ∀ᶠ m in l, 0 < tH m ∧ 0 < tV m)
    (hrTop : Filter.Tendsto (fun m ↦ rH m * rV m) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun m ↦ mH m * mV m) l Filter.atTop)
    (htTop : Filter.Tendsto (fun m ↦ tH m * tV m) l Filter.atTop)
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    {σSq : ℝ} (Ptx : Fin K → ℝ) (hσ : 0 < σSq) (hP : ∀ k, 0 ≤ Ptx k)
    (hNs_r : Ns ≤ rRF) (hNs_t : Ns ≤ tRF)
    (hrRF : rRF ≤ nTR + nIR) (htRF : tRF ≤ nTR + nTI)
    (hrNs : ∀ᶠ m in l, Ns ≤ rH m * rV m)
    (htNs : ∀ᶠ m in l, Ns ≤ tH m * tV m)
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
    (kStar : Fin K) :
    let H_tot := fun m k ↦
      proposedOfdmTotalChannel hnIR hnTI K k (rH m) (rV m) (mH m) (mV m) (tH m) (tV m) ρ
        P_TR P_IR P_TI
    let W_RF := fun m ↦ alg1AnalogCombiner hrRF (rH m) (rV m) ρ P_TR P_IR (H_tot m kStar)
    let F_RF := fun m ↦ alg1AnalogPrecoder htRF (tH m) (tV m) ρ P_TR P_TI (H_tot m kStar)
    ∀ k : Fin K, Filter.Tendsto (fun m ↦
      |maxSpectralEfficiency σSq (Ptx k) Ns (effectiveChannel (W_RF m) (H_tot m k) (F_RF m)) -
        maxSpectralEfficiency σSq (Ptx k) Ns (H_tot m k)|) l (nhds 0) := by
  intro H_tot W_RF F_RF k
  let m₀ : Fin nIR := ⟨0, hnIR⟩
  let j₀ : Fin nTI := ⟨0, hnTI⟩
  let p_star : ι → (Fin rRF ↪ Fin (nTR + nIR)) := fun m ↦
    alg1RxColSelector hrRF ((H_tot m kStar)ᴴ * candidateRxArray (rH m) (rV m) ρ P_TR P_IR)
  let c_star : ι → (Fin tRF ↪ Fin (nTR + nTI)) := fun m ↦
    alg1TxColSelector htRF (H_tot m kStar * candidateTxArray (tH m) (tV m) ρ P_TR P_TI)
  have hcolR := tendsto_colNormSq_conjTranspose_totalChannel_mul_rxArray hrPos hmPos htPos hrTop
    hmTop htTop hnIR hnTI (P_TR := ofdmPathData K kStar P_TR)
    (P_IR := ofdmPathData K kStar P_IR) (P_TI := ofdmPathData K kStar P_TI)
    (by simpa only [diffFreqF_ofdmPathData, diffFreqG_ofdmPathData] using hNonAlias)
    (by simpa only [candidateRxAngles_ofdmPathData] using hAllR)
    (by simpa only [candidateTxAngles_ofdmPathData] using hAllT)
  have hcolT := tendsto_colNormSq_totalChannel_mul_txArray hrPos hmPos htPos hrTop hmTop htTop
    hnIR hnTI (P_TR := ofdmPathData K kStar P_TR)
    (P_IR := ofdmPathData K kStar P_IR) (P_TI := ofdmPathData K kStar P_TI)
    (by simpa only [diffFreqF_ofdmPathData, diffFreqG_ofdmPathData] using hNonAlias)
    (by simpa only [candidateRxAngles_ofdmPathData] using hAllR)
    (by simpa only [candidateTxAngles_ofdmPathData] using hAllT)
  let gkStar := activePathGains (ofdmPathData K kStar P_TR)
    ((ofdmPathData K kStar P_TI).gain j₀) ((ofdmPathData K kStar P_IR).gain m₀)
  let gk := activePathGains (ofdmPathData K k P_TR)
    ((ofdmPathData K k P_TI).gain j₀) ((ofdmPathData K k P_IR).gain m₀)
  have hπStar : Antitone (fun a ↦ ‖gkStar (π a)‖) := by
    intro a b hab
    dsimp only [gkStar, m₀, j₀]
    rw [norm_ofdm_activePathGains, norm_ofdm_activePathGains]
    exact hπ hab
  have hGapRStar : ∀ hk : rRF < nTR + 1, ‖gkStar (π ⟨rRF, hk⟩)‖ = 0 ∨
      (∃ _ : 0 < rRF, ‖gkStar (π ⟨rRF, hk⟩)‖ < ‖gkStar (π ⟨rRF - 1, by omega⟩)‖) := by
    intro hk
    dsimp only [gkStar, m₀, j₀]
    simp_rw [norm_ofdm_activePathGains]
    exact hGapR hk
  have hGapTStar : ∀ hk : tRF < nTR + 1, ‖gkStar (π ⟨tRF, hk⟩)‖ = 0 ∨
      (∃ _ : 0 < tRF, ‖gkStar (π ⟨tRF, hk⟩)‖ < ‖gkStar (π ⟨tRF - 1, by omega⟩)‖) := by
    intro hk
    dsimp only [gkStar, m₀, j₀]
    simp_rw [norm_ofdm_activePathGains]
    exact hGapT hk
  have hcapR_rRF := eventually_active_subset_of_isTopNorm (activeRxIdx hnIR) gkStar π hπStar
    hGapRStar (fun m ↦ colNormSq ((H_tot m kStar)ᴴ * candidateRxArray (rH m) (rV m) ρ P_TR P_IR))
    (fun i ↦ by
      have hi := hcolR i
      dsimp only [H_tot, gkStar] at hi ⊢
      simp only [proposedOfdmTotalChannel_def, ofdmChannel_def, candidateRxArray_def,
        candidateRxAngles_ofdmPathData, ofdmPathData_azR, ofdmPathData_elR,
        ofdmPathData_azT, ofdmPathData_elT] at hi ⊢
      exact hi)
    p_star (Filter.Eventually.of_forall fun m ↦ by
      dsimp only [p_star, H_tot]
      rw [alg1RxColSelector_def]
      exact isTopScoreSelection_topScoreSelection _ _)
  have hcapT_tRF := eventually_active_subset_of_isTopNorm (activeTxIdx hnTI) gkStar π hπStar
    hGapTStar (fun m ↦ colNormSq (H_tot m kStar * candidateTxArray (tH m) (tV m) ρ P_TR P_TI))
    (fun i ↦ by
      have hi := hcolT i
      dsimp only [H_tot, gkStar] at hi ⊢
      simp only [proposedOfdmTotalChannel_def, ofdmChannel_def, candidateTxArray_def,
        candidateTxAngles_ofdmPathData, ofdmPathData_azR, ofdmPathData_elR,
        ofdmPathData_azT, ofdmPathData_elT] at hi ⊢
      exact hi)
    c_star (Filter.Eventually.of_forall fun m ↦ by
      dsimp only [c_star, H_tot]
      rw [alg1TxColSelector_def]
      exact isTopScoreSelection_topScoreSelection _ _)
  have hπk : Antitone (fun a ↦ ‖gk (π a)‖) := by
    intro a b hab
    dsimp only [gk, m₀, j₀]
    rw [norm_ofdm_activePathGains, norm_ofdm_activePathGains]
    exact hπ hab
  have hcapR : ∀ᶠ m in l, ∀ a : Fin (nTR + 1), (a : ℕ) < Ns →
      0 < ‖gk (π a)‖ → activeRxIdx hnIR (π a) ∈ Set.range (p_star m) :=
    hcapR_rRF.mono fun m hm a ha hg ↦ by
      have hg' : 0 < ‖gkStar (π a)‖ := by
        dsimp only [gkStar, gk, m₀, j₀] at hg ⊢
        rw [norm_ofdm_activePathGains] at hg ⊢
        exact hg
      exact hm a (lt_of_lt_of_le ha hNs_r) hg'
  have hcapT : ∀ᶠ m in l, ∀ a : Fin (nTR + 1), (a : ℕ) < Ns →
      0 < ‖gk (π a)‖ → activeTxIdx hnTI (π a) ∈ Set.range (c_star m) :=
    hcapT_tRF.mono fun m hm a ha hg ↦ by
      have hg' : 0 < ‖gkStar (π a)‖ := by
        dsimp only [gkStar, gk, m₀, j₀] at hg ⊢
        rw [norm_ofdm_activePathGains] at hg ⊢
        exact hg
      exact hm a (lt_of_lt_of_le ha hNs_t) hg'
  have heff := tendsto_maxSpectralEfficiency_effectiveChannel_of_captures hrPos hmPos htPos
    hrTop hmTop htTop hnIR hnTI hσ (hP k) hNs_r hNs_t hrNs htNs
    (P_TR := ofdmPathData K k P_TR) (P_IR := ofdmPathData K k P_IR)
    (P_TI := ofdmPathData K k P_TI)
    (by simpa only [diffFreqF_ofdmPathData, diffFreqG_ofdmPathData] using hNonAlias)
    (by simpa only [candidateRxAngles_ofdmPathData] using hAllR)
    (by simpa only [candidateTxAngles_ofdmPathData] using hAllT)
    p_star c_star π hπk hcapR hcapT
  refine heff.2.congr fun m ↦ ?_
  dsimp only [W_RF, F_RF, H_tot, p_star, c_star]
  rw [alg1AnalogCombiner_def, alg1AnalogPrecoder_def]
  simp only [candidateRxArray_ofdmPathData, candidateTxArray_ofdmPathData,
    proposedOfdmTotalChannel_eq_proposedTotalChannel]

/-- Concatenated transmit analog precoder block `F_RF^block = [F_{RF, 0}⋆, ..., F_{RF, K-1}⋆]`
from Eq. (44). -/
def ofdmBlockTxArray {tH tV K tRF : ℕ}
    (F_sub : Fin K → Matrix (Fin tH × Fin tV) (Fin tRF) ℂ) :
    Matrix (Fin tH × Fin tV) (Fin K × Fin tRF) ℂ :=
  Matrix.of fun v ku ↦ F_sub ku.1 v ku.2

theorem ofdmBlockTxArray_apply {tH tV K tRF : ℕ}
    (F_sub : Fin K → Matrix (Fin tH × Fin tV) (Fin tRF) ℂ)
    (v : Fin tH × Fin tV) (ku : Fin K × Fin tRF) :
    ofdmBlockTxArray F_sub v ku = F_sub ku.1 v ku.2 := by rfl

/-- Concatenated receive analog combiner block `W_RF^block = [W_{RF, 0}⋆, ..., W_{RF, K-1}⋆]`
from Eq. (45). -/
def ofdmBlockRxArray {rH rV K rRF : ℕ}
    (W_sub : Fin K → Matrix (Fin rH × Fin rV) (Fin rRF) ℂ) :
    Matrix (Fin rH × Fin rV) (Fin K × Fin rRF) ℂ :=
  Matrix.of fun u ku ↦ W_sub ku.1 u ku.2

theorem ofdmBlockRxArray_apply {rH rV K rRF : ℕ}
    (W_sub : Fin K → Matrix (Fin rH × Fin rV) (Fin rRF) ℂ)
    (u : Fin rH × Fin rV) (ku : Fin K × Fin rRF) :
    ofdmBlockRxArray W_sub u ku = W_sub ku.1 u ku.2 := by rfl

/-- Frequency count of candidate index `a` in a concatenated block index map `sel : β → α`
(Eqs. (46)–(47)). -/
def colFreq {β α : Type*} [Fintype β] [DecidableEq α] (sel : β → α) (a : α) : ℝ :=
  ((Finset.univ.filter fun u ↦ sel u = a).card : ℝ)

theorem colFreq_def {β α : Type*} [Fintype β] [DecidableEq α] (sel : β → α) (a : α) :
    colFreq sel a = ((Finset.univ.filter fun u ↦ sel u = a).card : ℝ) := by rfl

/-- Injectivity of candidate dictionary columns once off-diagonal Gram entries have modulus `< 1`,
showing index-frequency matches literal vector-frequency in `F_RF^block` / `W_RF^block`. -/
theorem candidateArray_cols_injective {m n : Type*} [Fintype m]
    (A : Matrix m n ℂ) (hdiag : ∀ i, (Aᴴ * A) i i = 1)
    (hoff : ∀ i j, i ≠ j → ‖(Aᴴ * A) i j‖ < 1) :
    Function.Injective (fun j i ↦ A i j) := by
  intro i j hij
  by_contra hne
  have h1 : (Aᴴ * A) i j = (Aᴴ * A) i i := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu : A u i = A u j := congrFun hij u
    rw [hu]
  have hlt := hoff i j hne
  rw [h1, hdiag i, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Predicate characterizing any `k`-element selection achieving maximum frequency in `sel_block`
(Eqs. (46)–(47)). -/
def IsTopFreqSelection {β α : Type*} [Fintype β] [DecidableEq α] {k : ℕ}
    (sel_block : β → α) (sel : Fin k ↪ α) : Prop :=
  IsTopScoreSelection (colFreq sel_block) sel

theorem isTopFreqSelection_iff {β α : Type*} [Fintype β] [DecidableEq α] {k : ℕ}
    (sel_block : β → α) (sel : Fin k ↪ α) :
    IsTopFreqSelection sel_block sel ↔ IsTopScoreSelection (colFreq sel_block) sel := by rfl

/-- Canonical top-`tRF` most-frequent transmit column selector from `F_RF^block` (Eq. (46)). -/
def alg2TxColSelector {nTR nTI K tRF : ℕ} (htRF : tRF ≤ nTR + nTI)
    (c_sub : Fin K → (Fin tRF ↪ Fin (nTR + nTI))) : Fin tRF ↪ Fin (nTR + nTI) :=
  topScoreSelection (by simpa [Fintype.card_fin] using htRF)
    (colFreq (fun ku : Fin K × Fin tRF ↦ c_sub ku.1 ku.2))

theorem alg2TxColSelector_def {nTR nTI K tRF : ℕ} (htRF : tRF ≤ nTR + nTI)
    (c_sub : Fin K → (Fin tRF ↪ Fin (nTR + nTI))) :
    alg2TxColSelector htRF c_sub =
      topScoreSelection (by simpa [Fintype.card_fin] using htRF)
        (colFreq (fun ku : Fin K × Fin tRF ↦ c_sub ku.1 ku.2)) := by rfl

/-- Canonical top-`rRF` most-frequent receive column selector from `W_RF^block` (Eq. (47)). -/
def alg2RxColSelector {nTR nIR K rRF : ℕ} (hrRF : rRF ≤ nTR + nIR)
    (p_sub : Fin K → (Fin rRF ↪ Fin (nTR + nIR))) : Fin rRF ↪ Fin (nTR + nIR) :=
  topScoreSelection (by simpa [Fintype.card_fin] using hrRF)
    (colFreq (fun ku : Fin K × Fin rRF ↦ p_sub ku.1 ku.2))

theorem alg2RxColSelector_def {nTR nIR K rRF : ℕ} (hrRF : rRF ≤ nTR + nIR)
    (p_sub : Fin K → (Fin rRF ↪ Fin (nTR + nIR))) :
    alg2RxColSelector hrRF p_sub =
      topScoreSelection (by simpa [Fintype.card_fin] using hrRF)
        (colFreq (fun ku : Fin K × Fin rRF ↦ p_sub ku.1 ku.2)) := by rfl

/-- Broadband OFDM analog precoder `F_RF⋆` (Eq. (46), Algorithm 2 Step 2). -/
def alg2AnalogPrecoder {nTR nTI K tRF : ℕ} (htRF : tRF ≤ nTR + nTI)
    (tH tV rH rV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_TI : ChannelPathData nTI)
    (H_tot : Fin K → Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ) :
    Matrix (Fin tH × Fin tV) (Fin tRF) ℂ :=
  selectCols (candidateTxArray tH tV ρ P_TR P_TI)
    (alg2TxColSelector htRF fun k ↦
      alg1TxColSelector htRF (H_tot k * candidateTxArray tH tV ρ P_TR P_TI))

theorem alg2AnalogPrecoder_def {nTR nTI K tRF : ℕ} (htRF : tRF ≤ nTR + nTI)
    (tH tV rH rV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_TI : ChannelPathData nTI)
    (H_tot : Fin K → Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ) :
    alg2AnalogPrecoder htRF tH tV rH rV ρ P_TR P_TI H_tot =
      selectCols (candidateTxArray tH tV ρ P_TR P_TI)
        (alg2TxColSelector htRF fun k ↦
          alg1TxColSelector htRF (H_tot k * candidateTxArray tH tV ρ P_TR P_TI)) := by rfl

/-- Broadband OFDM analog combiner `W_RF⋆` (Eq. (47), Algorithm 2 Step 2). -/
def alg2AnalogCombiner {nTR nIR K rRF : ℕ} (hrRF : rRF ≤ nTR + nIR)
    (rH rV tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR)
    (H_tot : Fin K → Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ) :
    Matrix (Fin rH × Fin rV) (Fin rRF) ℂ :=
  selectCols (candidateRxArray rH rV ρ P_TR P_IR)
    (alg2RxColSelector hrRF fun k ↦
      alg1RxColSelector hrRF ((H_tot k)ᴴ * candidateRxArray rH rV ρ P_TR P_IR))

theorem alg2AnalogCombiner_def {nTR nIR K rRF : ℕ} (hrRF : rRF ≤ nTR + nIR)
    (rH rV tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR)
    (H_tot : Fin K → Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ) :
    alg2AnalogCombiner hrRF rH rV tH tV ρ P_TR P_IR H_tot =
      selectCols (candidateRxArray rH rV ρ P_TR P_IR)
        (alg2RxColSelector hrRF fun k ↦
          alg1RxColSelector hrRF ((H_tot k)ᴴ * candidateRxArray rH rV ρ P_TR P_IR)) := by rfl

/-- Frequency-counting pigeonhole capture lemma: whenever `0 < K` and a set `A_keep` is captured
by every per-subcarrier injective selector `sel_sub k : Fin kRF ↪ α`, any top-frequency selection
over the concatenated block `(Fin K × Fin kRF)` captures all of `A_keep`. -/
theorem ofdm_freq_capture_of_all_subcarriers {α : Type*} [DecidableEq α]
    {K kRF : ℕ} (hK : 0 < K) (sel_sub : Fin K → (Fin kRF ↪ α))
    (sel_freq : Fin kRF ↪ α)
    (hfreq : IsTopFreqSelection (fun ku : Fin K × Fin kRF ↦ sel_sub ku.1 ku.2) sel_freq)
    {A_keep : Finset α} (hcap : ∀ k : Fin K, ∀ a ∈ A_keep, a ∈ Set.range (sel_sub k)) :
    ∀ a ∈ A_keep, a ∈ Set.range sel_freq := by
  classical
  have hfreq_eq : ∀ i : α,
      colFreq (fun ku : Fin K × Fin kRF ↦ sel_sub ku.1 ku.2) i =
        ∑ k : Fin K, if i ∈ Set.range (sel_sub k) then (1 : ℝ) else 0 := by
    intro i
    rw [colFreq_def]
    have hcard : (Finset.univ.filter (fun ku : Fin K × Fin kRF ↦ sel_sub ku.1 ku.2 = i)).card =
        ∑ k : Fin K, if i ∈ Set.range (sel_sub k) then 1 else 0 := by
      have hfil : Finset.univ.filter (fun ku : Fin K × Fin kRF ↦ sel_sub ku.1 ku.2 = i) =
          (Finset.univ.sigma (fun k : Fin K ↦ Finset.univ.filter fun u : Fin kRF ↦
            sel_sub k u = i)).map
            ⟨fun ku : Σ _ : Fin K, Fin kRF ↦ (ku.1, ku.2), fun ⟨k1, u1⟩ ⟨k2, u2⟩ h ↦ by
              simp only [Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              rfl⟩ := by
        ext ⟨k, u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_sigma]
        constructor
        · intro h
          exact ⟨⟨k, u⟩, h, rfl⟩
        · rintro ⟨⟨k', u'⟩, h', hprod⟩
          rcases Prod.mk.inj hprod with ⟨rfl, rfl⟩
          exact h'
      rw [hfil, Finset.card_map, Finset.card_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hi : i ∈ Set.range (sel_sub k)
      · obtain ⟨u₀, hu₀⟩ := hi
        simp only [Set.mem_range] at *
        have hex : ∃ y, sel_sub k y = i := ⟨u₀, hu₀⟩
        simp only [hex, ↓reduceIte, Finset.card_eq_one]
        refine ⟨u₀, ?_⟩
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ (sel_sub k).injective (h.trans hu₀.symm), fun h ↦ by rw [h, hu₀]⟩
      · simp only [hi, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ h
        exact hi ⟨u, h⟩
    rw [hcard, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  let k₀ : Fin K := ⟨0, hK⟩
  let B : Finset α :=
    (Finset.univ.image (sel_sub k₀)).filter fun i ↦ ∀ k : Fin K, i ∈ Set.range (sel_sub k)
  have hB_card : B.card ≤ kRF := by
    have hsub : B ⊆ Finset.univ.image (sel_sub k₀) := Finset.filter_subset _ _
    calc B.card ≤ (Finset.univ.image (sel_sub k₀)).card := Finset.card_le_card hsub
      _ = kRF := by
          rw [Finset.card_image_of_injective _ (sel_sub k₀).injective, Finset.card_univ,
            Fintype.card_fin]
  have hsep : ∀ a ∈ B, ∀ b ∉ B,
      colFreq (fun ku : Fin K × Fin kRF ↦ sel_sub ku.1 ku.2) b <
        colFreq (fun ku : Fin K × Fin kRF ↦ sel_sub ku.1 ku.2) a := by
    intro a ha b hb
    have ha' : ∀ k : Fin K, a ∈ Set.range (sel_sub k) := (Finset.mem_filter.mp ha).2
    have hb' : ∃ k : Fin K, b ∉ Set.range (sel_sub k) := by
      by_contra hforall
      push Not at hforall
      apply hb
      obtain ⟨u₀, hu₀⟩ := hforall k₀
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨u₀, Finset.mem_univ _, hu₀⟩, hforall⟩
    obtain ⟨k₁, hk₁⟩ := hb'
    rw [hfreq_eq a, hfreq_eq b]
    have ha_val : (∑ k : Fin K, if a ∈ Set.range (sel_sub k) then (1 : ℝ) else 0) = (K : ℝ) := by
      simp [ha']
    rw [ha_val]
    have hb_le : (∑ k : Fin K, if b ∈ Set.range (sel_sub k) then (1 : ℝ) else 0) ≤
        ((K : ℝ) - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁)]
      simp only [hk₁, ↓reduceIte, zero_add]
      have hterm : ∑ k ∈ Finset.univ.erase k₁,
          (if b ∈ Set.range (sel_sub k) then (1 : ℝ) else 0) ≤
          ∑ _k ∈ Finset.univ.erase k₁, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ by split_ifs <;> linarith
      refine hterm.trans_eq ?_
      simp [Finset.card_erase_of_mem (Finset.mem_univ k₁), Nat.cast_sub hK]
    linarith
  have hB_cap := subset_range_of_isTopScoreSelection (isTopFreqSelection_iff _ _ |>.mp hfreq)
    hB_card hsep
  intro a ha
  obtain ⟨u₀, hu₀⟩ := hcap k₀ a ha
  exact hB_cap a (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨u₀, Finset.mem_univ _, hu₀⟩, fun k ↦ hcap k a ha⟩)

end Papers.arxiv_2105_13647

end
