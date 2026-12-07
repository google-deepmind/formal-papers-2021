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

/-!
# End-to-End Narrowband Algorithm 1 Optimality (Section III.D, Algorithm 1)

This module proves full end-to-end asymptotic optimality of Algorithm 1 (Section III.D) in
`arXiv:2105.13647v5`, uniting IRS reflection (Step 1), analog selection (Step 2), and baseband
power normalization (Step 3).

## Main declarations

- `idealActiveChannel_maxSpectralEfficiency_pos`: strict positivity of the ideal active-path
  waterfilling capacity whenever `0 < Ptx`, `0 < Ns`, and at least one active path is nonzero.
- `eventually_frobeniusNormSq_effectiveChannel_le`: uniform asymptotic Frobenius bound on
  effective channels `W_RFᴴ H_tot F_RF`.
- `tendsto_algorithm1_narrowband_of_isTopNorm`, `tendsto_algorithm1_narrowband`: full end-to-end
  Algorithm 1 optimality uniting Steps 1–3.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Full Algorithm 1 Optimality (Section III.D, Algorithm 1) -/

theorem idealActiveChannel_maxSpectralEfficiency_pos {nTR Ns : ℕ} {σSq Ptx : ℝ}
    (hσ : 0 < σSq) (hP : 0 < Ptx) (hNs : 0 < Ns) {g : Fin (nTR + 1) → ℂ} (hag : ∃ a, g a ≠ 0) :
    0 < maxSpectralEfficiency σSq Ptx Ns (idealActiveChannel Ns g) := by
  let D := idealActiveChannel Ns g
  obtain ⟨a, ha⟩ := hag
  have hD_frob : 0 < frobeniusNormSq D := by
    let a' : Fin (max Ns (nTR + 1)) := ⟨a, by omega⟩
    have hga' : 0 < ‖D a' a'‖ ^ 2 := by
      have hlt : (a' : ℕ) < nTR + 1 := a.isLt
      have hd : D a' a' = g a := by
        dsimp only [D]
        rw [idealActiveChannel_def, Matrix.diagonal_apply_eq]
        simp only [hlt, ↓reduceDIte]
        rfl
      rw [hd]
      exact sq_pos_of_pos (norm_pos_iff.mpr ha)
    have hle1 : ‖D a' a'‖ ^ 2 ≤ ∑ j, ‖D a' j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ ‖D a' j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ a')
    have hle2 : ∑ j, ‖D a' j‖ ^ 2 ≤ frobeniusNormSq D := by
      rw [frobeniusNormSq_def]
      exact Finset.single_le_sum (f := fun i ↦ ∑ j, ‖D i j‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a')
    linarith
  have hD_sv0 : 0 < singularValueOf D 0 := by
    have hsum := sum_sq_singularValueOf_eq_frobeniusNormSq D
    have hex : ∃ ℓ : Fin (max Ns (nTR + 1)), singularValueOf D ℓ ≠ 0 := by
      by_contra h0
      push Not at h0
      have : frobeniusNormSq D = 0 := by
        rw [← hsum]
        exact Finset.sum_eq_zero fun ℓ _ ↦ by rw [h0 ℓ, zero_pow two_ne_zero]
      linarith
    obtain ⟨ℓ, hℓ⟩ := hex
    exact lt_of_lt_of_le (lt_of_le_of_ne (singularValueOf_nonneg D ℓ) (Ne.symm hℓ))
      (singularValueOf_antitone D (Nat.zero_le ℓ))
  have hmD : Ns ≤ Fintype.card (Fin (max Ns (nTR + 1))) := by simp
  rw [maxSpectralEfficiency_eq_waterfilling hσ hP.le hmD hmD D]
  let p₀ : Fin Ns → ℝ := fun ℓ ↦ if (ℓ : ℕ) = 0 then Ptx else 0
  have hp₀_nn : ∀ ℓ, 0 ≤ p₀ ℓ := fun ℓ ↦ by dsimp only [p₀]; split_ifs <;> linarith
  have hp₀_sum : ∑ ℓ : Fin Ns, p₀ ℓ = Ptx := by
    rw [Finset.sum_eq_single ⟨0, hNs⟩]
    · simp [p₀]
    · intro b _ hb
      have hne : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [p₀, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmem : waterfillingRate σSq Ns D p₀ ∈ { r : ℝ | ∃ p : Fin Ns → ℝ,
      (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ ≤ Ptx ∧ r = waterfillingRate σSq Ns D p } :=
    ⟨p₀, hp₀_nn, hp₀_sum.le, rfl⟩
  have hrate_pos : 0 < waterfillingRate σSq Ns D p₀ := by
    rw [waterfillingRate_def]
    have hterm0 : 0 < Real.logb 2 (1 + p₀ ⟨0, hNs⟩ / σSq * (singularValueOf D 0) ^ 2) := by
      refine Real.logb_pos (by norm_num) ?_
      simp only [p₀, ↓reduceIte]
      have : 0 < Ptx / σSq * (singularValueOf D 0) ^ 2 :=
        mul_pos (div_pos hP hσ) (sq_pos_of_pos hD_sv0)
      linarith
    have hle := Finset.single_le_sum (f := fun ℓ : Fin Ns ↦
        Real.logb 2 (1 + p₀ ℓ / σSq * (singularValueOf D ℓ) ^ 2))
      (fun ℓ _ ↦ Real.logb_nonneg (by norm_num) (by
        have : 0 ≤ p₀ ℓ / σSq * (singularValueOf D ℓ) ^ 2 :=
          mul_nonneg (div_nonneg (hp₀_nn ℓ) hσ.le) (sq_nonneg _)
        linarith)) (Finset.mem_univ ⟨0, hNs⟩)
    exact lt_of_lt_of_le hterm0 hle
  have hbdd : BddAbove { r : ℝ | ∃ p : Fin Ns → ℝ,
      (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ ≤ Ptx ∧ r = waterfillingRate σSq Ns D p } := by
    refine ⟨∑ ℓ : Fin Ns, Real.logb 2 (1 + Ptx / σSq * (singularValueOf D ℓ) ^ 2), ?_⟩
    rintro r ⟨p, hp, hsum, rfl⟩
    rw [waterfillingRate_def]
    refine Finset.sum_le_sum fun ℓ _ ↦ Real.logb_le_logb_of_le (by norm_num) ?_ ?_
    · have : 0 ≤ p ℓ / σSq * (singularValueOf D ℓ) ^ 2 :=
        mul_nonneg (div_nonneg (hp ℓ) hσ.le) (sq_nonneg _)
      linarith
    · have hp_le : p ℓ ≤ Ptx :=
        (Finset.single_le_sum (fun i _ ↦ hp i) (Finset.mem_univ ℓ)).trans hsum
      gcongr
  exact lt_of_lt_of_le hrate_pos (le_csSup hbdd hmem)

/-- Helper bounding `‖effectiveChannel (W_RF k) (H_tot k) (F_RF k)‖_F^2` uniformly once `H_tot`
converges in Frobenius norm to `A_r C A_tᴴ` with `‖A_r‖_F^2 ≤ N_r`, `‖A_t‖_F^2 ≤ N_t`,
`‖W_RF‖_F^2 ≤ rRF`, and `‖F_RF‖_F^2 ≤ tRF`. -/
theorem eventually_frobeniusNormSq_effectiveChannel_le {ι : Type*} {l : Filter ι}
    {r t : ι → Type*} [∀ k, Fintype (r k)] [∀ k, Fintype (t k)]
    {ar at' rRF tRF : ℕ}
    (C : Matrix (Fin ar) (Fin at') ℂ)
    (A_r : ∀ k, Matrix (r k) (Fin ar) ℂ) (A_t : ∀ k, Matrix (t k) (Fin at') ℂ)
    (W_RF : ∀ k, Matrix (r k) (Fin rRF) ℂ) (F_RF : ∀ k, Matrix (t k) (Fin tRF) ℂ)
    (H_tot : ∀ k, Matrix (r k) (t k) ℂ)
    (hAr : ∀ k, frobeniusNormSq (A_r k) ≤ (ar : ℝ))
    (hAt : ∀ k, frobeniusNormSq (A_t k) ≤ (at' : ℝ))
    (hW : ∀ k, frobeniusNormSq (W_RF k) ≤ (rRF : ℝ))
    (hF : ∀ k, frobeniusNormSq (F_RF k) ≤ (tRF : ℝ))
    (hH_err : Filter.Tendsto
      (fun k ↦ frobeniusNormSq (H_tot k - A_r k * C * (A_t k)ᴴ)) l (nhds 0)) :
    let B_lim := (ar : ℝ) * frobeniusNormSq C * (at' : ℝ)
    ∀ᶠ k in l,
      frobeniusNormSq (effectiveChannel (W_RF k) (H_tot k) (F_RF k)) ≤
        (rRF : ℝ) * (2 + 2 * B_lim) * (tRF : ℝ) := by
  intro B_lim
  have hB_lim : 0 ≤ B_lim :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (frobeniusNormSq_nonneg _)) (Nat.cast_nonneg _)
  filter_upwards [hH_err.eventually (Metric.ball_mem_nhds 0 one_pos)] with k hk
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (frobeniusNormSq_nonneg _)] at hk
  have hHlim_frob : frobeniusNormSq (A_r k * C * (A_t k)ᴴ) ≤ B_lim := by
    refine (frobeniusNormSq_mul_le _ _).trans ?_
    rw [frobeniusNormSq_conjTranspose]
    exact mul_le_mul ((frobeniusNormSq_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hAr k) (frobeniusNormSq_nonneg _))) (hAt k)
      (frobeniusNormSq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (frobeniusNormSq_nonneg _))
  have hHtot_frob : frobeniusNormSq (H_tot k) ≤ 2 + 2 * B_lim := by
    have hsplit : H_tot k = (H_tot k - A_r k * C * (A_t k)ᴴ) + A_r k * C * (A_t k)ᴴ :=
      (sub_add_cancel _ _).symm
    rw [hsplit]
    exact (frobeniusNormSq_add_le _ _).trans (by nlinarith)
  calc frobeniusNormSq (effectiveChannel (W_RF k) (H_tot k) (F_RF k))
      = frobeniusNormSq ((W_RF k)ᴴ * H_tot k * F_RF k) := by rw [effectiveChannel_def]
    _ ≤ frobeniusNormSq ((W_RF k)ᴴ * H_tot k) * frobeniusNormSq (F_RF k) :=
        frobeniusNormSq_mul_le _ _
    _ ≤ (frobeniusNormSq (W_RF k) * frobeniusNormSq (H_tot k)) * frobeniusNormSq (F_RF k) := by
        refine mul_le_mul_of_nonneg_right ?_ (frobeniusNormSq_nonneg _)
        rw [← frobeniusNormSq_conjTranspose (W_RF k)]
        exact frobeniusNormSq_mul_le _ _
    _ ≤ (rRF : ℝ) * (2 + 2 * B_lim) * (tRF : ℝ) :=
        mul_le_mul (mul_le_mul (hW k) hHtot_frob (frobeniusNormSq_nonneg _) (Nat.cast_nonneg _))
          (hF k) (frobeniusNormSq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))

/-- End-to-end Algorithm 1 asymptotic optimality (Section III.D, Algorithm 1) for any top-`N_RF`
`ℓ₂`-norm column selectors `(p k, c k)`: IRS unit-modulus feasibility, analog constant-modulus
feasibility, asymptotic combiner-noise positive definiteness, exact transmit power enforcement
`‖F_RF⋆ F_BB⋆‖_F^2 = P_TX` (`γ⋆ → 1`), and convergence of `hybridSpectralEfficiency` to both
`R_max(D_ideal)` and `R_max(H_tot⋆)`. -/
theorem tendsto_algorithm1_narrowband_of_isTopNorm {ι : Type*} {l : Filter ι}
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
    let g := activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀)
    let Φ_star := fun k ↦ proposedIrsMatrix (mH k) (mV k) ρ
      (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀)
    let H_tot_star := fun k ↦
      proposedTotalChannel hnIR hnTI (rH k) (rV k) (mH k) (mV k) (tH k) (tV k) ρ P_TR P_IR P_TI
    let W_RF_star := fun k ↦ selectCols (candidateRxArray (rH k) (rV k) ρ P_TR P_IR) (p k)
    let F_RF_star := fun k ↦ selectCols (candidateTxArray (tH k) (tV k) ρ P_TR P_TI) (c k)
    let H_eff_star := fun k ↦ effectiveChannel (W_RF_star k) (H_tot_star k) (F_RF_star k)
    let W_BB_star := fun k ↦ alg1BasebandCombiner hNs_r (H_eff_star k)
    let F_hat_BB := fun k ↦ alg1UnscaledBasebandPrecoder σSq Ptx hNs_t (H_eff_star k)
    let γ_star := fun k ↦ basebandScaleFactor Ptx (F_RF_star k) (F_hat_BB k)
    let F_BB_star := fun k ↦ alg1BasebandPrecoder σSq Ptx hNs_t (F_RF_star k) (H_eff_star k)
    let D_ideal := idealActiveChannel Ns g
    (∀ᶠ k in l, IsUnitModulusDiag (Φ_star k)) ∧
    (∀ k, HasConstantModulus (1 / Real.sqrt ((rH k * rV k : ℕ) : ℝ)) (W_RF_star k)) ∧
    (∀ k, HasConstantModulus (1 / Real.sqrt ((tH k * tV k : ℕ) : ℝ)) (F_RF_star k)) ∧
    (∀ᶠ k in l, ((W_RF_star k * W_BB_star k)ᴴ * (W_RF_star k * W_BB_star k)).PosDef) ∧
    (∀ k, frobeniusNormSq (F_RF_star k * F_BB_star k) ≤ Ptx) ∧
    ((Ptx = 0 ∨ (0 < Ptx ∧ 0 < Ns ∧ ∃ a, g a ≠ 0)) →
      ∀ᶠ k in l, frobeniusNormSq (F_RF_star k * F_BB_star k) = Ptx) ∧
    ((0 < Ptx ∧ 0 < Ns ∧ ∃ a, g a ≠ 0) → Filter.Tendsto γ_star l (nhds 1)) ∧
    Filter.Tendsto (fun k ↦ hybridSpectralEfficiency σSq (H_tot_star k)
      (W_RF_star k) (W_BB_star k) (F_RF_star k) (F_BB_star k)) l
      (nhds (maxSpectralEfficiency σSq Ptx Ns D_ideal)) ∧
    Filter.Tendsto (fun k ↦ |hybridSpectralEfficiency σSq (H_tot_star k)
      (W_RF_star k) (W_BB_star k) (F_RF_star k) (F_BB_star k) -
      maxSpectralEfficiency σSq Ptx Ns (H_tot_star k)|) l (nhds 0) := by
  intro m₀ j₀ g Φ_star H_tot_star W_RF_star F_RF_star H_eff_star
    W_BB_star F_hat_BB γ_star F_BB_star D_ideal
  rcases tendsto_maxSpectralEfficiency_narrowband_analog_of_isTopNorm hrPos hmPos htPos
      hrTop hmTop htTop hnIR hnTI hσ hP hNs_r hNs_t hrNs htNs hNonAlias hAllR hAllT π hπ hGapR
      hGapT p c hp_top hc_top with
    ⟨hW_mod, hF_mod, hW_gram, hF_gram, hReff_lim, hReff_gap⟩
  have hH_err : Filter.Tendsto (fun k ↦
      frobeniusNormSq (H_tot_star k - candidateRxArray (rH k) (rV k) ρ P_TR P_IR *
        activeCoeffMatrix hnIR hnTI g *
        (candidateTxArray (tH k) (tV k) ρ P_TR P_TI)ᴴ)) l (nhds 0) := by
    refine (tendsto_frobeniusNormSq_adjustedTotalChannel_sub (rH := rH) (rV := rV)
      (tH := tH) (tV := tV) (P_TR := P_TR) hmPos hmTop hnIR hnTI hNonAlias).congr fun k ↦ ?_
    have hadj := adjustedChannelLimit_eq_candidate_mul (rH := rH k) (rV := rV k)
      (tH := tH k) (tV := tV k) hnIR hnTI ρ P_TR P_IR P_TI (P_TI.gain j₀) (P_IR.gain m₀)
    dsimp only at hadj
    rw [adjustedChannelLimit_def] at hadj
    dsimp only [H_tot_star, g]
    rw [proposedTotalChannel_def, hadj]
  have hHeff_bdd := eventually_frobeniusNormSq_effectiveChannel_le
    (activeCoeffMatrix hnIR hnTI g)
    (fun k ↦ candidateRxArray (rH k) (rV k) ρ P_TR P_IR)
    (fun k ↦ candidateTxArray (tH k) (tV k) ρ P_TR P_TI)
    W_RF_star F_RF_star H_tot_star
    (fun k ↦ by
      simpa [Fintype.card_fin] using frobeniusNormSq_upaDict_le _
        (candidateRxArray_apply (rH k) (rV k) ρ P_TR P_IR))
    (fun k ↦ by
      simpa [Fintype.card_fin] using frobeniusNormSq_upaDict_le _
        (candidateTxArray_apply (tH k) (tV k) ρ P_TR P_TI))
    (fun k ↦ by
      simpa [Fintype.card_fin] using frobeniusNormSq_upaDict_le (W_RF_star k)
        (fun u j ↦ by dsimp only [W_RF_star]; rw [selectCols_apply, candidateRxArray_apply]))
    (fun k ↦ by
      simpa [Fintype.card_fin] using frobeniusNormSq_upaDict_le (F_RF_star k)
        (fun v j ↦ by dsimp only [F_RF_star]; rw [selectCols_apply, candidateTxArray_apply]))
    hH_err
  rcases tendsto_hybridSpectralEfficiency_alg1Baseband hσ hP hNs_r hNs_t W_RF_star
      F_RF_star H_tot_star hW_gram hF_gram hHeff_bdd with
    ⟨hPD, hPow_le, hPow_eq, hγ_lim, hhyb_gap⟩
  have hSV_ev : 0 < Ptx → 0 < Ns → (∃ a, g a ≠ 0) →
      ∀ᶠ k in l, ∃ ℓ : Fin Ns, singularValueOf (H_eff_star k) ℓ ≠ 0 := by
    intro hP_pos hNs_pos hag
    have hD_pos := idealActiveChannel_maxSpectralEfficiency_pos hσ hP_pos hNs_pos hag
    filter_upwards [hReff_lim.eventually (lt_mem_nhds hD_pos)] with k hk
    by_contra h0
    push Not at h0
    have hz := maxSpectralEfficiency_eq_zero_of_singularValues_eq_zero hσ hP
      (by simpa [Fintype.card_fin] using hNs_r) (by simpa [Fintype.card_fin] using hNs_t) h0
    linarith
  refine ⟨?_, hW_mod, hF_mod, hPD, hPow_le, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hmPos] with k hk
    exact isUnitModulusDiag_proposedIrsMatrix hk.1 hk.2 ρ _ _ _ _
  · rintro (rfl | ⟨hP_pos, hNs_pos, hag⟩)
    · exact hPow_eq (Or.inl rfl)
    · exact hPow_eq (Or.inr ⟨hP_pos, hSV_ev hP_pos hNs_pos hag⟩)
  · rintro ⟨hP_pos, hNs_pos, hag⟩
    exact hγ_lim ⟨hP_pos, hSV_ev hP_pos hNs_pos hag⟩
  · have h0 : Filter.Tendsto (fun k ↦
        |hybridSpectralEfficiency σSq (H_tot_star k)
          (W_RF_star k) (W_BB_star k) (F_RF_star k) (F_BB_star k) -
          maxSpectralEfficiency σSq Ptx Ns (H_eff_star k)| +
        |maxSpectralEfficiency σSq Ptx Ns (H_eff_star k) -
          maxSpectralEfficiency σSq Ptx Ns D_ideal|) l (nhds 0) := by
      have hR := tendsto_iff_norm_sub_tendsto_zero.mp hReff_lim
      simp only [Real.norm_eq_abs] at hR
      dsimp only [D_ideal, g, m₀, j₀, H_eff_star, W_BB_star, F_BB_star, W_RF_star, F_RF_star,
        H_tot_star] at hhyb_gap hR ⊢
      simpa only [add_zero] using hhyb_gap.add hR
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0
    rw [Real.norm_eq_abs]
    exact abs_sub_le _ (maxSpectralEfficiency σSq Ptx Ns (H_eff_star k)) _
  · refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ abs_sub_le _
      (maxSpectralEfficiency σSq Ptx Ns (H_eff_star k)) _) ?_
    simpa only [add_zero] using hhyb_gap.add hReff_gap

/-- Concrete Algorithm 1 narrowband optimality (Section III.D, Algorithm 1) for the explicit
constructions `proposedIrsMatrix`, `alg1AnalogCombiner`, `alg1AnalogPrecoder`,
`alg1BasebandCombiner`, and `alg1BasebandPrecoder`. -/
theorem tendsto_algorithm1_narrowband {ι : Type*} {l : Filter ι}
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
    let g := activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀)
    let Φ_star := fun k ↦ proposedIrsMatrix (mH k) (mV k) ρ
      (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀)
    let H_tot_star := fun k ↦
      proposedTotalChannel hnIR hnTI (rH k) (rV k) (mH k) (mV k) (tH k) (tV k) ρ P_TR P_IR P_TI
    let W_RF_star := fun k ↦ alg1AnalogCombiner hrRF (rH k) (rV k) ρ P_TR P_IR (H_tot_star k)
    let F_RF_star := fun k ↦ alg1AnalogPrecoder htRF (tH k) (tV k) ρ P_TR P_TI (H_tot_star k)
    let H_eff_star := fun k ↦ effectiveChannel (W_RF_star k) (H_tot_star k) (F_RF_star k)
    let W_BB_star := fun k ↦ alg1BasebandCombiner hNs_r (H_eff_star k)
    let F_hat_BB := fun k ↦ alg1UnscaledBasebandPrecoder σSq Ptx hNs_t (H_eff_star k)
    let γ_star := fun k ↦ basebandScaleFactor Ptx (F_RF_star k) (F_hat_BB k)
    let F_BB_star := fun k ↦ alg1BasebandPrecoder σSq Ptx hNs_t (F_RF_star k) (H_eff_star k)
    let D_ideal := idealActiveChannel Ns g
    (∀ᶠ k in l, IsUnitModulusDiag (Φ_star k)) ∧
    (∀ k, HasConstantModulus (1 / Real.sqrt ((rH k * rV k : ℕ) : ℝ)) (W_RF_star k)) ∧
    (∀ k, HasConstantModulus (1 / Real.sqrt ((tH k * tV k : ℕ) : ℝ)) (F_RF_star k)) ∧
    (∀ᶠ k in l, ((W_RF_star k * W_BB_star k)ᴴ * (W_RF_star k * W_BB_star k)).PosDef) ∧
    (∀ k, frobeniusNormSq (F_RF_star k * F_BB_star k) ≤ Ptx) ∧
    ((Ptx = 0 ∨ (0 < Ptx ∧ 0 < Ns ∧ ∃ a, g a ≠ 0)) →
      ∀ᶠ k in l, frobeniusNormSq (F_RF_star k * F_BB_star k) = Ptx) ∧
    ((0 < Ptx ∧ 0 < Ns ∧ ∃ a, g a ≠ 0) → Filter.Tendsto γ_star l (nhds 1)) ∧
    Filter.Tendsto (fun k ↦ hybridSpectralEfficiency σSq (H_tot_star k)
      (W_RF_star k) (W_BB_star k) (F_RF_star k) (F_BB_star k)) l
      (nhds (maxSpectralEfficiency σSq Ptx Ns D_ideal)) ∧
    Filter.Tendsto (fun k ↦ |hybridSpectralEfficiency σSq (H_tot_star k)
      (W_RF_star k) (W_BB_star k) (F_RF_star k) (F_BB_star k) -
      maxSpectralEfficiency σSq Ptx Ns (H_tot_star k)|) l (nhds 0) := by
  intro m₀ j₀ g Φ_star H_tot_star W_RF_star F_RF_star H_eff_star
    W_BB_star F_hat_BB γ_star F_BB_star D_ideal
  let p : ι → (Fin rRF ↪ Fin (nTR + nIR)) := fun k ↦
    alg1RxColSelector hrRF ((H_tot_star k)ᴴ * candidateRxArray (rH k) (rV k) ρ P_TR P_IR)
  let c : ι → (Fin tRF ↪ Fin (nTR + nTI)) := fun k ↦
    alg1TxColSelector htRF (H_tot_star k * candidateTxArray (tH k) (tV k) ρ P_TR P_TI)
  have hp_top : ∀ᶠ k in l,
      IsTopScoreSelection
        (colNormSq ((H_tot_star k)ᴴ * candidateRxArray (rH k) (rV k) ρ P_TR P_IR)) (p k) :=
    Filter.Eventually.of_forall fun k ↦ by
      dsimp only [p, H_tot_star]
      rw [alg1RxColSelector_def]
      exact isTopScoreSelection_topScoreSelection _ _
  have hc_top : ∀ᶠ k in l,
      IsTopScoreSelection
        (colNormSq ((H_tot_star k) * candidateTxArray (tH k) (tV k) ρ P_TR P_TI)) (c k) :=
    Filter.Eventually.of_forall fun k ↦ by
      dsimp only [c, H_tot_star]
      rw [alg1TxColSelector_def]
      exact isTopScoreSelection_topScoreSelection _ _
  dsimp only [Φ_star, W_RF_star, F_RF_star, H_eff_star, W_BB_star, F_hat_BB, γ_star,
    F_BB_star, D_ideal, H_tot_star, g, m₀, j₀]
  simp_rw [alg1AnalogCombiner_def, alg1AnalogPrecoder_def]
  exact tendsto_algorithm1_narrowband_of_isTopNorm hrPos hmPos htPos hrTop hmTop htTop
    hnIR hnTI hσ hP hNs_r hNs_t hrNs htNs hNonAlias hAllR hAllT π hπ hGapR hGapT p c
    hp_top hc_top

end Papers.arxiv_2105_13647

end
