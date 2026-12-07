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

public import Papers.arxiv_2105_13647.Algorithm1
public import Papers.arxiv_2105_13647.OfdmAnalog

/-!
# End-to-End Algorithm 2 MIMO-OFDM Optimality (Section IV.C–D, Algorithm 2)

This module proves broadband MIMO-OFDM analog sum-rate optimality (Section IV.C, Eq. (48)) and
full end-to-end Algorithm 2 optimality uniting IRS reflection (Step 1), frequency-counting analog
selection (Step 2), and per-subcarrier baseband beamforming (Step 3, Eq. (49)) in
`arXiv:2105.13647v5`.

## Main declarations

- `tendsto_ofdm_analog_sum_of_isTopFreq`, `tendsto_ofdm_analog_sum`: asymptotic sum-rate
  optimality of the frequency-counting analog design (Eq. (48)).
- `alg2BasebandCombiner`, `alg2BasebandPrecoder`: per-subcarrier baseband combiner `W_BB⋆[k]`
  and normalized precoder `F_BB⋆[k]` (Eq. (49), Algorithm 2 Step 3).
- `tendsto_algorithm2_ofdm`: full end-to-end Algorithm 2 MIMO-OFDM optimality uniting Steps 1–3.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

private lemma tendsto_sum_eq {ι α : Type*} {l : Filter ι} (s : Finset α)
    (f : α → ι → ℝ) (c : α → ℝ) (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (c a))) :
    Filter.Tendsto (fun m ↦ ∑ a ∈ s, f a m) l (nhds (∑ a ∈ s, c a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-! ### Broadband Analog Sum-Rate & Full Algorithm 2 Optimality (Section IV.C–D) -/

/-- Broadband OFDM analog sum-rate optimality (Eq. (48)) for any frequency-maximizing column
selectors `(p, c)` built from per-subcarrier top-norm selectors `(p_sub, c_sub)`. -/
theorem tendsto_ofdm_analog_sum_of_isTopFreq {ι : Type*} {l : Filter ι}
    {nTR nIR nTI K rRF tRF Ns : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hK : 0 < K)
    (hrPos : ∀ᶠ m in l, 0 < rH m ∧ 0 < rV m)
    (hmPos : ∀ᶠ m in l, 0 < mH m ∧ 0 < mV m)
    (htPos : ∀ᶠ m in l, 0 < tH m ∧ 0 < tV m)
    (hrTop : Filter.Tendsto (fun m ↦ rH m * rV m) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun m ↦ mH m * mV m) l Filter.atTop)
    (htTop : Filter.Tendsto (fun m ↦ tH m * tV m) l Filter.atTop)
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    {σSq : ℝ} (Ptx : Fin K → ℝ) (hσ : 0 < σSq) (hP : ∀ k, 0 ≤ Ptx k)
    (hNs_r : Ns ≤ rRF) (hNs_t : Ns ≤ tRF)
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
    (p_sub : ι → Fin K → (Fin rRF ↪ Fin (nTR + nIR)))
    (c_sub : ι → Fin K → (Fin tRF ↪ Fin (nTR + nTI)))
    (hp_sub : ∀ k : Fin K, ∀ᶠ m in l,
      let H_tot := proposedOfdmTotalChannel hnIR hnTI K k
        (rH m) (rV m) (mH m) (mV m) (tH m) (tV m) ρ P_TR P_IR P_TI
      IsTopScoreSelection
        (colNormSq (H_totᴴ * candidateRxArray (rH m) (rV m) ρ P_TR P_IR)) (p_sub m k))
    (hc_sub : ∀ k : Fin K, ∀ᶠ m in l,
      let H_tot := proposedOfdmTotalChannel hnIR hnTI K k
        (rH m) (rV m) (mH m) (mV m) (tH m) (tV m) ρ P_TR P_IR P_TI
      IsTopScoreSelection
        (colNormSq (H_tot * candidateTxArray (tH m) (tV m) ρ P_TR P_TI)) (c_sub m k))
    (p : ι → (Fin rRF ↪ Fin (nTR + nIR))) (c : ι → (Fin tRF ↪ Fin (nTR + nTI)))
    (hp_freq : ∀ᶠ m in l,
      IsTopFreqSelection (fun ku : Fin K × Fin rRF ↦ p_sub m ku.1 ku.2) (p m))
    (hc_freq : ∀ᶠ m in l,
      IsTopFreqSelection (fun ku : Fin K × Fin tRF ↦ c_sub m ku.1 ku.2) (c m)) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    let g := activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀)
    let H_tot_star := fun m k ↦
      proposedOfdmTotalChannel hnIR hnTI K k (rH m) (rV m) (mH m) (mV m) (tH m) (tV m) ρ
        P_TR P_IR P_TI
    let W_RF_star := fun m ↦ selectCols (candidateRxArray (rH m) (rV m) ρ P_TR P_IR) (p m)
    let F_RF_star := fun m ↦ selectCols (candidateTxArray (tH m) (tV m) ρ P_TR P_TI) (c m)
    let H_eff_star := fun m k ↦ effectiveChannel (W_RF_star m) (H_tot_star m k) (F_RF_star m)
    let D_ideal := idealActiveChannel Ns g
    (∀ m, HasConstantModulus (1 / Real.sqrt ((rH m * rV m : ℕ) : ℝ)) (W_RF_star m)) ∧
    (∀ m, HasConstantModulus (1 / Real.sqrt ((tH m * tV m : ℕ) : ℝ)) (F_RF_star m)) ∧
    Filter.Tendsto (fun m ↦ frobeniusNormSq ((W_RF_star m)ᴴ * W_RF_star m - 1)) l (nhds 0) ∧
    Filter.Tendsto (fun m ↦ frobeniusNormSq ((F_RF_star m)ᴴ * F_RF_star m - 1)) l (nhds 0) ∧
    (∀ k : Fin K, Filter.Tendsto (fun m ↦ maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k)) l
      (nhds (maxSpectralEfficiency σSq (Ptx k) Ns D_ideal)) ∧
      Filter.Tendsto (fun m ↦ |maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k) -
        maxSpectralEfficiency σSq (Ptx k) Ns (H_tot_star m k)|) l (nhds 0)) ∧
    Filter.Tendsto (fun m ↦
      ∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k)) l
      (nhds (∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns D_ideal)) ∧
    Filter.Tendsto (fun m ↦
      |∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k) -
        ∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns (H_tot_star m k)|) l (nhds 0) := by
  intro m₀ j₀ g H_tot_star W_RF_star F_RF_star H_eff_star D_ideal
  let A_keepR : Finset (Fin (nTR + nIR)) := Finset.univ.filter fun i ↦
    ∃ a : Fin (nTR + 1), (a : ℕ) < Ns ∧ 0 < ‖g (π a)‖ ∧ i = activeRxIdx hnIR (π a)
  let A_keepT : Finset (Fin (nTR + nTI)) := Finset.univ.filter fun i ↦
    ∃ a : Fin (nTR + 1), (a : ℕ) < Ns ∧ 0 < ‖g (π a)‖ ∧ i = activeTxIdx hnTI (π a)
  have hcapR_all : ∀ k : Fin K, ∀ᶠ m in l, ∀ i ∈ A_keepR, i ∈ Set.range (p_sub m k) := by
    intro k
    have hcolR := tendsto_colNormSq_conjTranspose_totalChannel_mul_rxArray hrPos hmPos htPos hrTop
      hmTop htTop hnIR hnTI (P_TR := ofdmPathData K k P_TR)
      (P_IR := ofdmPathData K k P_IR) (P_TI := ofdmPathData K k P_TI)
      (by simpa only [diffFreqF_ofdmPathData, diffFreqG_ofdmPathData] using hNonAlias)
      (by simpa only [candidateRxAngles_ofdmPathData] using hAllR)
      (by simpa only [candidateTxAngles_ofdmPathData] using hAllT)
    let gk := activePathGains (ofdmPathData K k P_TR)
      ((ofdmPathData K k P_TI).gain j₀) ((ofdmPathData K k P_IR).gain m₀)
    have hπk : Antitone (fun a ↦ ‖gk (π a)‖) := fun a b hab ↦ by
      dsimp only [gk, m₀, j₀]
      rw [norm_ofdm_activePathGains, norm_ofdm_activePathGains]
      exact hπ hab
    have hGapRk : ∀ hk : rRF < nTR + 1, ‖gk (π ⟨rRF, hk⟩)‖ = 0 ∨
        (∃ _ : 0 < rRF, ‖gk (π ⟨rRF, hk⟩)‖ < ‖gk (π ⟨rRF - 1, by omega⟩)‖) := fun hk ↦ by
      dsimp only [gk, m₀, j₀]
      simp_rw [norm_ofdm_activePathGains]
      exact hGapR hk
    have hcap := eventually_active_subset_of_isTopNorm (activeRxIdx hnIR) gk π hπk hGapRk
      (fun m ↦ colNormSq ((H_tot_star m k)ᴴ * candidateRxArray (rH m) (rV m) ρ P_TR P_IR))
      (fun i ↦ by
        have hi := hcolR i
        dsimp only [H_tot_star, gk] at hi ⊢
        simp only [proposedOfdmTotalChannel_def, ofdmChannel_def, candidateRxArray_def,
          candidateRxAngles_ofdmPathData, ofdmPathData_azR, ofdmPathData_elR,
          ofdmPathData_azT, ofdmPathData_elT] at hi ⊢
        exact hi)
      (fun m ↦ p_sub m k) (hp_sub k)
    refine hcap.mono fun m hm i hi ↦ ?_
    rcases Finset.mem_filter.mp hi with ⟨_, a, ha, hg, rfl⟩
    have hg' : 0 < ‖gk (π a)‖ := by
      dsimp only [gk, m₀, j₀]
      rw [norm_ofdm_activePathGains]
      exact hg
    exact hm a (lt_of_lt_of_le ha hNs_r) hg'
  have hcapT_all : ∀ k : Fin K, ∀ᶠ m in l, ∀ i ∈ A_keepT, i ∈ Set.range (c_sub m k) := by
    intro k
    have hcolT := tendsto_colNormSq_totalChannel_mul_txArray hrPos hmPos htPos hrTop hmTop htTop
      hnIR hnTI (P_TR := ofdmPathData K k P_TR)
      (P_IR := ofdmPathData K k P_IR) (P_TI := ofdmPathData K k P_TI)
      (by simpa only [diffFreqF_ofdmPathData, diffFreqG_ofdmPathData] using hNonAlias)
      (by simpa only [candidateRxAngles_ofdmPathData] using hAllR)
      (by simpa only [candidateTxAngles_ofdmPathData] using hAllT)
    let gk := activePathGains (ofdmPathData K k P_TR)
      ((ofdmPathData K k P_TI).gain j₀) ((ofdmPathData K k P_IR).gain m₀)
    have hπk : Antitone (fun a ↦ ‖gk (π a)‖) := fun a b hab ↦ by
      dsimp only [gk, m₀, j₀]
      rw [norm_ofdm_activePathGains, norm_ofdm_activePathGains]
      exact hπ hab
    have hGapTk : ∀ hk : tRF < nTR + 1, ‖gk (π ⟨tRF, hk⟩)‖ = 0 ∨
        (∃ _ : 0 < tRF, ‖gk (π ⟨tRF, hk⟩)‖ < ‖gk (π ⟨tRF - 1, by omega⟩)‖) := fun hk ↦ by
      dsimp only [gk, m₀, j₀]
      simp_rw [norm_ofdm_activePathGains]
      exact hGapT hk
    have hcap := eventually_active_subset_of_isTopNorm (activeTxIdx hnTI) gk π hπk hGapTk
      (fun m ↦ colNormSq (H_tot_star m k * candidateTxArray (tH m) (tV m) ρ P_TR P_TI))
      (fun i ↦ by
        have hi := hcolT i
        dsimp only [H_tot_star, gk] at hi ⊢
        simp only [proposedOfdmTotalChannel_def, ofdmChannel_def, candidateTxArray_def,
          candidateTxAngles_ofdmPathData, ofdmPathData_azR, ofdmPathData_elR,
          ofdmPathData_azT, ofdmPathData_elT] at hi ⊢
        exact hi)
      (fun m ↦ c_sub m k) (hc_sub k)
    refine hcap.mono fun m hm i hi ↦ ?_
    rcases Finset.mem_filter.mp hi with ⟨_, a, ha, hg, rfl⟩
    have hg' : 0 < ‖gk (π a)‖ := by
      dsimp only [gk, m₀, j₀]
      rw [norm_ofdm_activePathGains]
      exact hg
    exact hm a (lt_of_lt_of_le ha hNs_t) hg'
  have hcapR_freq : ∀ᶠ m in l, ∀ i ∈ A_keepR, i ∈ Set.range (p m) := by
    rw [← Filter.eventually_all] at hcapR_all
    filter_upwards [hcapR_all, hp_freq] with m hm hp
    exact ofdm_freq_capture_of_all_subcarriers hK (p_sub m) (p m) hp hm
  have hcapT_freq : ∀ᶠ m in l, ∀ i ∈ A_keepT, i ∈ Set.range (c m) := by
    rw [← Filter.eventually_all] at hcapT_all
    filter_upwards [hcapT_all, hc_freq] with m hm hc
    exact ofdm_freq_capture_of_all_subcarriers hK (c_sub m) (c m) hc hm
  have hsub_lim : ∀ k : Fin K,
      Filter.Tendsto (fun m ↦ maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k)) l
        (nhds (maxSpectralEfficiency σSq (Ptx k) Ns D_ideal)) ∧
      Filter.Tendsto (fun m ↦ |maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k) -
        maxSpectralEfficiency σSq (Ptx k) Ns (H_tot_star m k)|) l (nhds 0) := by
    intro k
    let gk := activePathGains (ofdmPathData K k P_TR)
      ((ofdmPathData K k P_TI).gain j₀) ((ofdmPathData K k P_IR).gain m₀)
    have hπk : Antitone (fun a ↦ ‖gk (π a)‖) := fun a b hab ↦ by
      dsimp only [gk, m₀, j₀]
      rw [norm_ofdm_activePathGains, norm_ofdm_activePathGains]
      exact hπ hab
    have hcapRk : ∀ᶠ m in l, ∀ a : Fin (nTR + 1), (a : ℕ) < Ns →
        0 < ‖gk (π a)‖ → activeRxIdx hnIR (π a) ∈ Set.range (p m) :=
      hcapR_freq.mono fun m hm a ha hg ↦ by
        have hg' : 0 < ‖g (π a)‖ := by
          dsimp only [gk, g, m₀, j₀] at hg ⊢
          rw [norm_ofdm_activePathGains] at hg
          exact hg
        exact hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hg', rfl⟩)
    have hcapTk : ∀ᶠ m in l, ∀ a : Fin (nTR + 1), (a : ℕ) < Ns →
        0 < ‖gk (π a)‖ → activeTxIdx hnTI (π a) ∈ Set.range (c m) :=
      hcapT_freq.mono fun m hm a ha hg ↦ by
        have hg' : 0 < ‖g (π a)‖ := by
          dsimp only [gk, g, m₀, j₀] at hg ⊢
          rw [norm_ofdm_activePathGains] at hg
          exact hg
        exact hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hg', rfl⟩)
    have heff := tendsto_maxSpectralEfficiency_effectiveChannel_of_captures hrPos hmPos htPos
      hrTop hmTop htTop hnIR hnTI hσ (hP k) hNs_r hNs_t hrNs htNs
      (P_TR := ofdmPathData K k P_TR) (P_IR := ofdmPathData K k P_IR)
      (P_TI := ofdmPathData K k P_TI)
      (by simpa only [diffFreqF_ofdmPathData, diffFreqG_ofdmPathData] using hNonAlias)
      (by simpa only [candidateRxAngles_ofdmPathData] using hAllR)
      (by simpa only [candidateTxAngles_ofdmPathData] using hAllT)
      p c π hπk hcapRk hcapTk
    have hid := maxSpectralEfficiency_idealActiveChannel_ofdm_eq hnIR hnTI k Ns hσ (hP k)
      P_TR P_IR P_TI
    refine ⟨?_, ?_⟩
    · dsimp only [H_eff_star, W_RF_star, F_RF_star, H_tot_star, D_ideal, g, m₀, j₀]
      rw [← hid]
      simpa only [proposedOfdmTotalChannel_def, ofdmChannel_def, proposedTotalChannel_def,
        candidateRxArray_def, candidateTxArray_def, candidateRxAngles_ofdmPathData,
        candidateTxAngles_ofdmPathData, ofdmPathData_azR, ofdmPathData_elR,
        ofdmPathData_azT, ofdmPathData_elT] using heff.1
    · dsimp only [H_eff_star, W_RF_star, F_RF_star, H_tot_star]
      simpa only [proposedOfdmTotalChannel_def, ofdmChannel_def, proposedTotalChannel_def,
        candidateRxArray_def, candidateTxArray_def, candidateRxAngles_ofdmPathData,
        candidateTxAngles_ofdmPathData, ofdmPathData_azR, ofdmPathData_elR,
        ofdmPathData_azT, ofdmPathData_elT] using heff.2
  have hW_gram : Filter.Tendsto (fun m ↦ frobeniusNormSq ((W_RF_star m)ᴴ * W_RF_star m - 1))
      l (nhds 0) :=
    (tendsto_selectCols_gram_sub_one (fun a ↦ (candidateRxAngles P_TR P_IR a).1)
      (fun a ↦ (candidateRxAngles P_TR P_IR a).2) hrPos hrTop hAllR p).congr fun m ↦ by
        simp only [W_RF_star, candidateRxArray_def]
  have hF_gram : Filter.Tendsto (fun m ↦ frobeniusNormSq ((F_RF_star m)ᴴ * F_RF_star m - 1))
      l (nhds 0) :=
    (tendsto_selectCols_gram_sub_one (fun a ↦ (candidateTxAngles P_TR P_TI a).1)
      (fun a ↦ (candidateTxAngles P_TR P_TI a).2) htPos htTop hAllT c).congr fun m ↦ by
        simp only [F_RF_star, candidateTxArray_def]
  refine ⟨fun m ↦ hasConstantModulus_selectCols_rxArray (rH m) (rV m) ρ P_TR P_IR (p m),
    fun m ↦ hasConstantModulus_selectCols_txArray (tH m) (tV m) ρ P_TR P_TI (c m),
    hW_gram, hF_gram, hsub_lim, ?_, ?_⟩
  · exact tendsto_sum_eq Finset.univ _ _ fun k _ ↦ (hsub_lim k).1
  · have hsum_abs : Filter.Tendsto (fun m ↦
        ∑ k : Fin K, |maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k) -
          maxSpectralEfficiency σSq (Ptx k) Ns (H_tot_star m k)|) l (nhds 0) :=
      tendsto_sum_zero Finset.univ _ fun k _ ↦ (hsub_lim k).2
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hsum_abs
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _

/-- Concrete broadband OFDM analog sum-rate optimality (Eq. (48), Algorithm 2 Step 2) for
`alg2AnalogCombiner` and `alg2AnalogPrecoder`. -/
theorem tendsto_ofdm_analog_sum {ι : Type*} {l : Filter ι}
    {nTR nIR nTI K rRF tRF Ns : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hK : 0 < K)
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
          (π ⟨tRF - 1, by omega⟩)‖)) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    let g := activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀)
    let H_tot_star := fun m k ↦
      proposedOfdmTotalChannel hnIR hnTI K k (rH m) (rV m) (mH m) (mV m) (tH m) (tV m) ρ
        P_TR P_IR P_TI
    let W_RF_star := fun m ↦
      alg2AnalogCombiner hrRF (rH m) (rV m) (tH m) (tV m) ρ P_TR P_IR (H_tot_star m)
    let F_RF_star := fun m ↦
      alg2AnalogPrecoder htRF (tH m) (tV m) (rH m) (rV m) ρ P_TR P_TI (H_tot_star m)
    let H_eff_star := fun m k ↦ effectiveChannel (W_RF_star m) (H_tot_star m k) (F_RF_star m)
    let D_ideal := idealActiveChannel Ns g
    (∀ m, HasConstantModulus (1 / Real.sqrt ((rH m * rV m : ℕ) : ℝ)) (W_RF_star m)) ∧
    (∀ m, HasConstantModulus (1 / Real.sqrt ((tH m * tV m : ℕ) : ℝ)) (F_RF_star m)) ∧
    Filter.Tendsto (fun m ↦ frobeniusNormSq ((W_RF_star m)ᴴ * W_RF_star m - 1)) l (nhds 0) ∧
    Filter.Tendsto (fun m ↦ frobeniusNormSq ((F_RF_star m)ᴴ * F_RF_star m - 1)) l (nhds 0) ∧
    Filter.Tendsto (fun m ↦
      ∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k)) l
      (nhds (∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns D_ideal)) ∧
    Filter.Tendsto (fun m ↦
      |∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k) -
        ∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns (H_tot_star m k)|) l (nhds 0) := by
  intro m₀ j₀ g H_tot_star W_RF_star F_RF_star H_eff_star D_ideal
  let p_sub : ι → Fin K → (Fin rRF ↪ Fin (nTR + nIR)) := fun m k ↦
    alg1RxColSelector hrRF ((H_tot_star m k)ᴴ * candidateRxArray (rH m) (rV m) ρ P_TR P_IR)
  let c_sub : ι → Fin K → (Fin tRF ↪ Fin (nTR + nTI)) := fun m k ↦
    alg1TxColSelector htRF (H_tot_star m k * candidateTxArray (tH m) (tV m) ρ P_TR P_TI)
  let p : ι → (Fin rRF ↪ Fin (nTR + nIR)) := fun m ↦ alg2RxColSelector hrRF (p_sub m)
  let c : ι → (Fin tRF ↪ Fin (nTR + nTI)) := fun m ↦ alg2TxColSelector htRF (c_sub m)
  have hres := tendsto_ofdm_analog_sum_of_isTopFreq hK hrPos hmPos htPos hrTop hmTop htTop hnIR hnTI
    Ptx hσ hP hNs_r hNs_t hrNs htNs hNonAlias hAllR hAllT π hπ hGapR hGapT p_sub c_sub
    (fun k ↦ Filter.Eventually.of_forall fun m ↦ by
      dsimp only [p_sub, H_tot_star]
      rw [alg1RxColSelector_def]
      exact isTopScoreSelection_topScoreSelection _ _)
    (fun k ↦ Filter.Eventually.of_forall fun m ↦ by
      dsimp only [c_sub, H_tot_star]
      rw [alg1TxColSelector_def]
      exact isTopScoreSelection_topScoreSelection _ _)
    p c
    (Filter.Eventually.of_forall fun m ↦ by
      dsimp only [p]
      rw [isTopFreqSelection_iff, alg2RxColSelector_def]
      exact isTopScoreSelection_topScoreSelection _ _)
    (Filter.Eventually.of_forall fun m ↦ by
      dsimp only [c]
      rw [isTopFreqSelection_iff, alg2TxColSelector_def]
      exact isTopScoreSelection_topScoreSelection _ _)
  dsimp only [W_RF_star, F_RF_star, H_eff_star, D_ideal, H_tot_star, g, m₀, j₀]
  simp_rw [alg2AnalogCombiner_def, alg2AnalogPrecoder_def]
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2⟩

/-! ### Full Algorithm 2 MIMO-OFDM Optimality (Section IV.D, Eq. (49), Algorithm 2) -/

/-- Per-subcarrier baseband combiner `W_BB⋆[k]` for MIMO-OFDM (Eq. (49), Alg. 2 Step 3). -/
def alg2BasebandCombiner {rRF tRF Ns : ℕ} (hm : Ns ≤ rRF)
    (H_eff_k : Matrix (Fin rRF) (Fin tRF) ℂ) : Matrix (Fin rRF) (Fin Ns) ℂ :=
  alg1BasebandCombiner hm H_eff_k

theorem alg2BasebandCombiner_def {rRF tRF Ns : ℕ} (hm : Ns ≤ rRF)
    (H_eff_k : Matrix (Fin rRF) (Fin tRF) ℂ) :
    alg2BasebandCombiner hm H_eff_k = alg1BasebandCombiner hm H_eff_k := by rfl

/-- Per-subcarrier normalized baseband precoder `F_BB⋆[k] = γ⋆[k] F_hat_BB⋆[k]` for MIMO-OFDM
(Eq. (49), Alg. 2 Step 3). -/
def alg2BasebandPrecoder {t : Type*} [Fintype t] {rRF tRF Ns : ℕ} (σSq Ptx_k : ℝ) (hn : Ns ≤ tRF)
    (F_RF : Matrix t (Fin tRF) ℂ) (H_eff_k : Matrix (Fin rRF) (Fin tRF) ℂ) :
    Matrix (Fin tRF) (Fin Ns) ℂ :=
  alg1BasebandPrecoder σSq Ptx_k hn F_RF H_eff_k

theorem alg2BasebandPrecoder_def {t : Type*} [Fintype t] {rRF tRF Ns : ℕ} (σSq Ptx_k : ℝ)
    (hn : Ns ≤ tRF) (F_RF : Matrix t (Fin tRF) ℂ) (H_eff_k : Matrix (Fin rRF) (Fin tRF) ℂ) :
    alg2BasebandPrecoder σSq Ptx_k hn F_RF H_eff_k =
      alg1BasebandPrecoder σSq Ptx_k hn F_RF H_eff_k := by rfl

/-- End-to-end Algorithm 2 broadband MIMO-OFDM optimality (Section IV.D, Eq. (49), Algorithm 2)
for the concrete IRS reflection matrix `proposedIrsMatrix`, frequency-counting analog beamformers
`alg2AnalogCombiner` / `alg2AnalogPrecoder`, and per-subcarrier baseband beamformers
`alg2BasebandCombiner` / `alg2BasebandPrecoder`. -/
theorem tendsto_algorithm2_ofdm {ι : Type*} {l : Filter ι}
    {nTR nIR nTI K rRF tRF Ns : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hK : 0 < K)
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
          (π ⟨tRF - 1, by omega⟩)‖)) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    let g := activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀)
    let Φ_star := fun m ↦ proposedIrsMatrix (mH m) (mV m) ρ
      (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀)
    let H_tot_star := fun m k ↦
      proposedOfdmTotalChannel hnIR hnTI K k (rH m) (rV m) (mH m) (mV m) (tH m) (tV m) ρ
        P_TR P_IR P_TI
    let W_RF_star := fun m ↦
      alg2AnalogCombiner hrRF (rH m) (rV m) (tH m) (tV m) ρ P_TR P_IR (H_tot_star m)
    let F_RF_star := fun m ↦
      alg2AnalogPrecoder htRF (tH m) (tV m) (rH m) (rV m) ρ P_TR P_TI (H_tot_star m)
    let H_eff_star := fun m k ↦ effectiveChannel (W_RF_star m) (H_tot_star m k) (F_RF_star m)
    let W_BB_star := fun m k ↦ alg2BasebandCombiner hNs_r (H_eff_star m k)
    let F_hat_BB := fun m k ↦ alg1UnscaledBasebandPrecoder σSq (Ptx k) hNs_t (H_eff_star m k)
    let γ_star := fun m k ↦ basebandScaleFactor (Ptx k) (F_RF_star m) (F_hat_BB m k)
    let F_BB_star := fun m k ↦ alg2BasebandPrecoder σSq (Ptx k) hNs_t (F_RF_star m) (H_eff_star m k)
    let D_ideal := idealActiveChannel Ns g
    (∀ᶠ m in l, IsUnitModulusDiag (Φ_star m)) ∧
    (∀ m, HasConstantModulus (1 / Real.sqrt ((rH m * rV m : ℕ) : ℝ)) (W_RF_star m)) ∧
    (∀ m, HasConstantModulus (1 / Real.sqrt ((tH m * tV m : ℕ) : ℝ)) (F_RF_star m)) ∧
    (∀ᶠ m in l, ∀ k : Fin K,
      ((W_RF_star m * W_BB_star m k)ᴴ * (W_RF_star m * W_BB_star m k)).PosDef) ∧
    (∀ m (k : Fin K), frobeniusNormSq (F_RF_star m * F_BB_star m k) ≤ Ptx k) ∧
    ((∀ k : Fin K, Ptx k = 0 ∨ (0 < Ptx k ∧ 0 < Ns ∧ ∃ a, g a ≠ 0)) →
      ∀ᶠ m in l, ∀ k : Fin K, frobeniusNormSq (F_RF_star m * F_BB_star m k) = Ptx k) ∧
    (∀ k : Fin K, (0 < Ptx k ∧ 0 < Ns ∧ ∃ a, g a ≠ 0) →
      Filter.Tendsto (fun m ↦ γ_star m k) l (nhds 1)) ∧
    Filter.Tendsto (fun m ↦ ∑ k : Fin K, hybridSpectralEfficiency σSq (H_tot_star m k)
      (W_RF_star m) (W_BB_star m k) (F_RF_star m) (F_BB_star m k)) l
      (nhds (∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns D_ideal)) ∧
    Filter.Tendsto (fun m ↦ |∑ k : Fin K, hybridSpectralEfficiency σSq (H_tot_star m k)
      (W_RF_star m) (W_BB_star m k) (F_RF_star m) (F_BB_star m k) -
      ∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns (H_tot_star m k)|) l (nhds 0) := by
  intro m₀ j₀ g Φ_star H_tot_star W_RF_star F_RF_star H_eff_star
    W_BB_star F_hat_BB γ_star F_BB_star D_ideal
  let p_sub : ι → Fin K → (Fin rRF ↪ Fin (nTR + nIR)) := fun m k ↦
    alg1RxColSelector hrRF ((H_tot_star m k)ᴴ * candidateRxArray (rH m) (rV m) ρ P_TR P_IR)
  let c_sub : ι → Fin K → (Fin tRF ↪ Fin (nTR + nTI)) := fun m k ↦
    alg1TxColSelector htRF (H_tot_star m k * candidateTxArray (tH m) (tV m) ρ P_TR P_TI)
  let p : ι → (Fin rRF ↪ Fin (nTR + nIR)) := fun m ↦ alg2RxColSelector hrRF (p_sub m)
  let c : ι → (Fin tRF ↪ Fin (nTR + nTI)) := fun m ↦ alg2TxColSelector htRF (c_sub m)
  have hana := tendsto_ofdm_analog_sum_of_isTopFreq hK hrPos hmPos htPos hrTop hmTop htTop
    hnIR hnTI Ptx hσ hP hNs_r hNs_t hrNs htNs hNonAlias hAllR hAllT π hπ hGapR hGapT p_sub c_sub
    (fun k ↦ Filter.Eventually.of_forall fun m ↦ by
      dsimp only [p_sub, H_tot_star]
      rw [alg1RxColSelector_def]
      exact isTopScoreSelection_topScoreSelection _ _)
    (fun k ↦ Filter.Eventually.of_forall fun m ↦ by
      dsimp only [c_sub, H_tot_star]
      rw [alg1TxColSelector_def]
      exact isTopScoreSelection_topScoreSelection _ _)
    p c
    (Filter.Eventually.of_forall fun m ↦ by
      dsimp only [p]
      rw [isTopFreqSelection_iff, alg2RxColSelector_def]
      exact isTopScoreSelection_topScoreSelection _ _)
    (Filter.Eventually.of_forall fun m ↦ by
      dsimp only [c]
      rw [isTopFreqSelection_iff, alg2TxColSelector_def]
      exact isTopScoreSelection_topScoreSelection _ _)
  have hbase_k : ∀ k : Fin K,
      (∀ᶠ m in l, ((W_RF_star m * W_BB_star m k)ᴴ * (W_RF_star m * W_BB_star m k)).PosDef) ∧
      (∀ m, frobeniusNormSq (F_RF_star m * F_BB_star m k) ≤ Ptx k) ∧
      ((Ptx k = 0 ∨ (0 < Ptx k ∧ 0 < Ns ∧ ∃ a, g a ≠ 0)) →
        ∀ᶠ m in l, frobeniusNormSq (F_RF_star m * F_BB_star m k) = Ptx k) ∧
      ((0 < Ptx k ∧ 0 < Ns ∧ ∃ a, g a ≠ 0) →
        Filter.Tendsto (fun m ↦ γ_star m k) l (nhds 1)) ∧
      Filter.Tendsto (fun m ↦
        |hybridSpectralEfficiency σSq (H_tot_star m k)
          (W_RF_star m) (W_BB_star m k) (F_RF_star m) (F_BB_star m k) -
          maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k)|) l (nhds 0) := by
    intro k
    let gk := activePathGains (ofdmPathData K k P_TR)
      ((ofdmPathData K k P_TI).gain j₀) ((ofdmPathData K k P_IR).gain m₀)
    let Ck := activeCoeffMatrix hnIR hnTI gk
    have hk_err : Filter.Tendsto (fun m ↦
        frobeniusNormSq (H_tot_star m k - candidateRxArray (rH m) (rV m) ρ P_TR P_IR *
          Ck * (candidateTxArray (tH m) (tV m) ρ P_TR P_TI)ᴴ)) l (nhds 0) := by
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
      dsimp only [H_tot_star, Ck, gk]
      rw [proposedOfdmTotalChannel_eq_proposedTotalChannel, proposedTotalChannel_def, hadj,
        candidateRxArray_ofdmPathData, candidateTxArray_ofdmPathData]
    have hHeff_bdd := eventually_frobeniusNormSq_effectiveChannel_le Ck
      (fun m ↦ candidateRxArray (rH m) (rV m) ρ P_TR P_IR)
      (fun m ↦ candidateTxArray (tH m) (tV m) ρ P_TR P_TI)
      W_RF_star F_RF_star (fun m ↦ H_tot_star m k)
      (fun m ↦ by
        simpa [Fintype.card_fin] using frobeniusNormSq_upaDict_le _
          (candidateRxArray_apply (rH m) (rV m) ρ P_TR P_IR))
      (fun m ↦ by
        simpa [Fintype.card_fin] using frobeniusNormSq_upaDict_le _
          (candidateTxArray_apply (tH m) (tV m) ρ P_TR P_TI))
      (fun m ↦ by
        simpa [Fintype.card_fin] using frobeniusNormSq_upaDict_le (W_RF_star m)
          (fun u j ↦ by
            dsimp only [W_RF_star]
            rw [alg2AnalogCombiner_def, selectCols_apply, candidateRxArray_apply]))
      (fun m ↦ by
        simpa [Fintype.card_fin] using frobeniusNormSq_upaDict_le (F_RF_star m)
          (fun v j ↦ by
            dsimp only [F_RF_star]
            rw [alg2AnalogPrecoder_def, selectCols_apply, candidateTxArray_apply]))
      hk_err
    have hbase := tendsto_hybridSpectralEfficiency_alg1Baseband hσ (hP k) hNs_r hNs_t W_RF_star
      F_RF_star (fun m ↦ H_tot_star m k)
      (by simpa only [W_RF_star, alg2AnalogCombiner_def] using hana.2.2.1)
      (by simpa only [F_RF_star, alg2AnalogPrecoder_def] using hana.2.2.2.1) hHeff_bdd
    have hSV_ev : 0 < Ptx k → 0 < Ns → (∃ a, g a ≠ 0) →
        ∀ᶠ m in l, ∃ ℓ : Fin Ns, singularValueOf (H_eff_star m k) ℓ ≠ 0 := by
      rintro hP_pos hNs_pos hag
      have hD_max_pos := idealActiveChannel_maxSpectralEfficiency_pos hσ hP_pos hNs_pos hag
      filter_upwards [(hana.2.2.2.2.1 k).1.eventually (lt_mem_nhds hD_max_pos)] with m hm
      by_contra h0
      push Not at h0
      have hz := maxSpectralEfficiency_eq_zero_of_singularValues_eq_zero hσ (hP k)
        (by simpa [Fintype.card_fin] using hNs_r) (by simpa [Fintype.card_fin] using hNs_t) h0
      dsimp only [H_eff_star, W_RF_star, F_RF_star, H_tot_star] at hz
      rw [alg2AnalogCombiner_def, alg2AnalogPrecoder_def] at hz
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [W_RF_star, F_RF_star, H_eff_star, W_BB_star, alg2BasebandCombiner_def,
        alg2AnalogCombiner_def, alg2AnalogPrecoder_def] using hbase.1
    · simpa [F_RF_star, H_eff_star, F_BB_star, alg2BasebandPrecoder_def,
        alg2AnalogCombiner_def, alg2AnalogPrecoder_def] using hbase.2.1
    · rintro (hk0 | ⟨hP_pos, hNs_pos, hag⟩)
      · simpa [F_RF_star, H_eff_star, F_BB_star, alg2BasebandPrecoder_def,
          alg2AnalogCombiner_def, alg2AnalogPrecoder_def] using hbase.2.2.1 (Or.inl hk0)
      · simpa [F_RF_star, H_eff_star, F_BB_star, alg2BasebandPrecoder_def,
          alg2AnalogCombiner_def, alg2AnalogPrecoder_def] using
          hbase.2.2.1 (Or.inr ⟨hP_pos, hSV_ev hP_pos hNs_pos hag⟩)
    · rintro ⟨hP_pos, hNs_pos, hag⟩
      simpa [W_RF_star, F_RF_star, H_eff_star, F_hat_BB, γ_star, alg2AnalogCombiner_def,
        alg2AnalogPrecoder_def] using hbase.2.2.2.1 ⟨hP_pos, hSV_ev hP_pos hNs_pos hag⟩
    · simpa [W_RF_star, F_RF_star, H_eff_star, W_BB_star, F_BB_star,
        alg2BasebandCombiner_def, alg2BasebandPrecoder_def, alg2AnalogCombiner_def,
        alg2AnalogPrecoder_def] using hbase.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hmPos] with m hm
    exact isUnitModulusDiag_proposedIrsMatrix hm.1 hm.2 ρ _ _ _ _
  · intro m
    simpa [W_RF_star, alg2AnalogCombiner_def] using hana.1 m
  · intro m
    simpa [F_RF_star, alg2AnalogPrecoder_def] using hana.2.1 m
  · exact Filter.eventually_all.mpr fun k ↦ (hbase_k k).1
  · intro m k
    exact (hbase_k k).2.1 m
  · intro hcond
    exact Filter.eventually_all.mpr fun k ↦ (hbase_k k).2.2.1 (hcond k)
  · intro k hk
    exact (hbase_k k).2.2.2.1 hk
  · have hsum_diff : Filter.Tendsto (fun m ↦
        ∑ k : Fin K, (hybridSpectralEfficiency σSq (H_tot_star m k)
          (W_RF_star m) (W_BB_star m k) (F_RF_star m) (F_BB_star m k) -
          maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k))) l (nhds 0) := by
      have h0 : Filter.Tendsto (fun m ↦ ∑ k : Fin K,
          |hybridSpectralEfficiency σSq (H_tot_star m k)
            (W_RF_star m) (W_BB_star m k) (F_RF_star m) (F_BB_star m k) -
            maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k)|) l (nhds 0) :=
        tendsto_sum_zero Finset.univ _ fun k _ ↦ (hbase_k k).2.2.2.2
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h0
      rw [Real.norm_eq_abs]
      exact Finset.abs_sum_le_sum_abs _ _
    have hsum_eff : Filter.Tendsto
        (fun m ↦ ∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k)) l
        (nhds (∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns D_ideal)) := by
      simpa [W_RF_star, F_RF_star, H_eff_star, alg2AnalogCombiner_def, alg2AnalogPrecoder_def] using
        hana.2.2.2.2.2.1
    have hadd := hsum_diff.add hsum_eff
    rw [zero_add] at hadd
    refine hadd.congr fun m ↦ ?_
    rw [Finset.sum_sub_distrib, sub_add_cancel]
  · have h1 : Filter.Tendsto (fun m ↦
        |∑ k : Fin K, hybridSpectralEfficiency σSq (H_tot_star m k)
          (W_RF_star m) (W_BB_star m k) (F_RF_star m) (F_BB_star m k) -
          ∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k)|) l (nhds 0) := by
      have h0 : Filter.Tendsto (fun m ↦ ∑ k : Fin K,
          |hybridSpectralEfficiency σSq (H_tot_star m k)
            (W_RF_star m) (W_BB_star m k) (F_RF_star m) (F_BB_star m k) -
            maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k)|) l (nhds 0) :=
        tendsto_sum_zero Finset.univ _ fun k _ ↦ (hbase_k k).2.2.2.2
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) h0
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have h2 : Filter.Tendsto (fun m ↦
        |∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k) -
          ∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns (H_tot_star m k)|) l (nhds 0) := by
      simpa [W_RF_star, F_RF_star, H_eff_star, alg2AnalogCombiner_def, alg2AnalogPrecoder_def] using
        hana.2.2.2.2.2.2
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ abs_sub_le _
      (∑ k : Fin K, maxSpectralEfficiency σSq (Ptx k) Ns (H_eff_star m k)) _) ?_
    simpa only [add_zero] using h1.add h2

end Papers.arxiv_2105_13647

end
