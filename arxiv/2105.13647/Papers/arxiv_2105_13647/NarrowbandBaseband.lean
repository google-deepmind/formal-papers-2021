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

public import Papers.arxiv_2105_13647.HybridStability

/-!
# Narrowband Baseband Beamformer Construction and Asymptotic Optimality (Section III.D)

This module formalizes the baseband combiner `W_BB⋆`, unscaled/normalized baseband precoders
`F_hat_BB⋆`, `F_BB⋆ = γ⋆ F_hat_BB⋆`, and power normalization factor `γ⋆` (Eqs. (34)–(35),
Algorithm 1 Step 3), and proves general asymptotic optimality for any sequence of asymptotically
semi-unitary analog beamformers in `arXiv:2105.13647v5`.

## Main declarations

- `alg1WaterfillingPower`, `alg1BasebandCombiner`, `alg1UnscaledBasebandPrecoder`,
  `basebandScaleFactor`, `alg1BasebandPrecoder`: canonical baseband SVD/waterfilling
  constructions (Eqs. (34)–(35)).
- `tendsto_hybridSpectralEfficiency_alg1Baseband`: general asymptotic baseband optimality for
  any sequence of asymptotically semi-unitary analog beamformers.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Canonical Baseband Combiner and Normalized Precoder (Eqs. (34)–(35)) -/

/-- Canonical waterfilling power allocation `P⋆_ℓ` for `(σSq, Ptx, Ns, H_eff)` (Eq. (34)):
uses `exists_waterfilling_level` whenever `0 < σSq`, `0 < Ptx`, and at least one top-`Ns`
singular value of `H_eff` is nonzero, and returns `0` otherwise. -/
def alg1WaterfillingPower {rRF tRF : ℕ} (σSq Ptx : ℝ) (Ns : ℕ)
    (H_eff : Matrix (Fin rRF) (Fin tRF) ℂ) : Fin Ns → ℝ :=
  if h : 0 < σSq ∧ 0 < Ptx ∧ ∃ ℓ : Fin Ns, singularValueOf H_eff ℓ ≠ 0 then
    fun ℓ ↦ waterfillingPower σSq
      (Classical.choose (exists_waterfilling_level h.1 h.2.1 h.2.2))
      (singularValueOf H_eff ℓ)
  else 0

theorem alg1WaterfillingPower_nonneg {rRF tRF : ℕ} (σSq Ptx : ℝ) (Ns : ℕ)
    (H_eff : Matrix (Fin rRF) (Fin tRF) ℂ) (ℓ : Fin Ns) :
    0 ≤ alg1WaterfillingPower σSq Ptx Ns H_eff ℓ := by
  rw [alg1WaterfillingPower]
  split_ifs
  · exact waterfillingPower_nonneg _ _ _
  · exact le_refl 0

theorem sum_alg1WaterfillingPower_eq {rRF tRF : ℕ} {σSq Ptx : ℝ} {Ns : ℕ}
    (hσ : 0 < σSq) (hP : 0 < Ptx) {H_eff : Matrix (Fin rRF) (Fin tRF) ℂ}
    (hH : ∃ ℓ : Fin Ns, singularValueOf H_eff ℓ ≠ 0) :
    ∑ ℓ : Fin Ns, alg1WaterfillingPower σSq Ptx Ns H_eff ℓ = Ptx := by
  have hcond : 0 < σSq ∧ 0 < Ptx ∧ ∃ ℓ : Fin Ns, singularValueOf H_eff ℓ ≠ 0 := ⟨hσ, hP, hH⟩
  simp only [alg1WaterfillingPower, hcond]
  exact (Classical.choose_spec (exists_waterfilling_level hcond.1 hcond.2.1 hcond.2.2)).2

theorem waterfillingRate_alg1WaterfillingPower_eq_maxSpectralEfficiency {rRF tRF Ns : ℕ}
    {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx) (hm : Ns ≤ rRF) (hn : Ns ≤ tRF)
    (H_eff : Matrix (Fin rRF) (Fin tRF) ℂ) :
    waterfillingRate σSq Ns H_eff (alg1WaterfillingPower σSq Ptx Ns H_eff) =
      maxSpectralEfficiency σSq Ptx Ns H_eff := by
  have hm' : Ns ≤ Fintype.card (Fin rRF) := by simpa [Fintype.card_fin] using hm
  have hn' : Ns ≤ Fintype.card (Fin tRF) := by simpa [Fintype.card_fin] using hn
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · have h0 : alg1WaterfillingPower σSq 0 Ns H_eff = 0 := by
      simp [alg1WaterfillingPower]
    rw [h0, maxSpectralEfficiency_eq_zero_of_Ptx_eq_zero hσ hm' hn']
    simp [waterfillingRate_def]
  · by_cases hH : ∃ ℓ : Fin Ns, singularValueOf H_eff ℓ ≠ 0
    · have hcond : 0 < σSq ∧ 0 < Ptx ∧ ∃ ℓ : Fin Ns, singularValueOf H_eff ℓ ≠ 0 :=
        ⟨hσ, hP_pos, hH⟩
      have hspec := Classical.choose_spec (exists_waterfilling_level hcond.1 hcond.2.1 hcond.2.2)
      simp only [alg1WaterfillingPower, hcond]
      exact (maxSpectralEfficiency_eq_waterfillingPower_of_level hσ hP hspec.1 hm' hn'
        H_eff hspec.2).symm
    · push Not at hH
      have hnot : ¬ (0 < σSq ∧ 0 < Ptx ∧ ∃ ℓ : Fin Ns, singularValueOf H_eff ℓ ≠ 0) :=
        fun h ↦ let ⟨ℓ, hℓ⟩ := h.2.2; hℓ (hH ℓ)
      simp only [alg1WaterfillingPower, hnot, ↓reduceDIte]
      rw [maxSpectralEfficiency_eq_zero_of_singularValues_eq_zero hσ hP hm' hn' hH]
      simp [waterfillingRate_def]

/-- Canonical SVD baseband combiner `W_BB⋆ = [U_eff⋆]_{:, 1:Ns}` (Eq. (34), Alg. 1 Step 3). -/
def alg1BasebandCombiner {rRF tRF Ns : ℕ} (hm : Ns ≤ rRF)
    (H_eff : Matrix (Fin rRF) (Fin tRF) ℂ) : Matrix (Fin rRF) (Fin Ns) ℂ :=
  optBasebandCombiner (Classical.choose (exists_matrix_svd H_eff))
    (by simpa [Fintype.card_fin] using hm)

theorem alg1BasebandCombiner_conjTranspose_mul_self {rRF tRF Ns : ℕ} (hm : Ns ≤ rRF)
    (H_eff : Matrix (Fin rRF) (Fin tRF) ℂ) :
    (alg1BasebandCombiner hm H_eff)ᴴ * alg1BasebandCombiner hm H_eff = 1 := by
  have hspec := Classical.choose_spec (exists_matrix_svd H_eff)
  have hU := (Classical.choose_spec hspec).1
  rw [alg1BasebandCombiner, optBasebandCombiner_def]
  exact (isSemiUnitary_iff _).mp (isSemiUnitary_svdTruncCols hU _)

/-- Canonical unscaled SVD baseband precoder `F_hat_BB⋆ = [V_eff⋆]_{:, 1:Ns} (P_eff⋆)^{1/2}`
(Eq. (34)). -/
def alg1UnscaledBasebandPrecoder {rRF tRF Ns : ℕ} (σSq Ptx : ℝ) (hn : Ns ≤ tRF)
    (H_eff : Matrix (Fin rRF) (Fin tRF) ℂ) : Matrix (Fin tRF) (Fin Ns) ℂ :=
  optBasebandPrecoder
    (Classical.choose (Classical.choose_spec (exists_matrix_svd H_eff)))
    (by simpa [Fintype.card_fin] using hn)
    (alg1WaterfillingPower σSq Ptx Ns H_eff)

theorem frobeniusNormSq_alg1UnscaledBasebandPrecoder {rRF tRF Ns : ℕ} (σSq Ptx : ℝ)
    (hn : Ns ≤ tRF) (H_eff : Matrix (Fin rRF) (Fin tRF) ℂ) :
    frobeniusNormSq (alg1UnscaledBasebandPrecoder σSq Ptx hn H_eff) =
      ∑ ℓ : Fin Ns, alg1WaterfillingPower σSq Ptx Ns H_eff ℓ := by
  have hV := (Classical.choose_spec (Classical.choose_spec (exists_matrix_svd H_eff))).2.2.1
  rw [alg1UnscaledBasebandPrecoder, optBasebandPrecoder_def]
  exact frobeniusNormSq_svd_precoder (isSemiUnitary_svdTruncCols hV _)
    (alg1WaterfillingPower_nonneg σSq Ptx Ns H_eff)

theorem spectralEfficiency_alg1Baseband_unscaled {rRF tRF Ns : ℕ} {σSq Ptx : ℝ}
    (hσ : 0 < σSq) (hP : 0 ≤ Ptx) (hm : Ns ≤ rRF) (hn : Ns ≤ tRF)
    (H_eff : Matrix (Fin rRF) (Fin tRF) ℂ) :
    spectralEfficiency σSq H_eff
      (alg1BasebandCombiner hm H_eff)
      (alg1UnscaledBasebandPrecoder σSq Ptx hn H_eff) =
      maxSpectralEfficiency σSq Ptx Ns H_eff := by
  have hspec := Classical.choose_spec (Classical.choose_spec (exists_matrix_svd H_eff))
  have hsvd := spectralEfficiency_svd_eq_waterfillingRate hσ
    (by simpa [Fintype.card_fin] using hm) (by simpa [Fintype.card_fin] using hn)
    hspec.1 hspec.2.2.1 hspec.2.2.2.2 (alg1WaterfillingPower_nonneg σSq Ptx Ns H_eff)
  rw [alg1BasebandCombiner, alg1UnscaledBasebandPrecoder, hsvd.2,
    waterfillingRate_alg1WaterfillingPower_eq_maxSpectralEfficiency hσ hP hm hn H_eff]

/-- Power normalization factor `γ⋆ = √P_TX / ‖F_RF⋆ F_hat_BB⋆‖_F` (Eq. (35)), guarded cleanly
by `0` when `F_RF⋆ F_hat_BB⋆ = 0`. -/
def basebandScaleFactor {t tRF Ns : Type*} [Fintype t] [Fintype tRF] [Fintype Ns]
    (Ptx : ℝ) (F_RF : Matrix t tRF ℂ) (F_hat_BB : Matrix tRF Ns ℂ) : ℝ :=
  if frobeniusNormSq (F_RF * F_hat_BB) = 0 then 0
  else Real.sqrt Ptx / Real.sqrt (frobeniusNormSq (F_RF * F_hat_BB))

theorem basebandScaleFactor_def {t tRF Ns : Type*} [Fintype t] [Fintype tRF] [Fintype Ns]
    (Ptx : ℝ) (F_RF : Matrix t tRF ℂ) (F_hat_BB : Matrix tRF Ns ℂ) :
    basebandScaleFactor Ptx F_RF F_hat_BB =
      if frobeniusNormSq (F_RF * F_hat_BB) = 0 then 0
      else Real.sqrt Ptx / Real.sqrt (frobeniusNormSq (F_RF * F_hat_BB)) := by rfl

theorem basebandScaleFactor_nonneg {t tRF Ns : Type*} [Fintype t] [Fintype tRF] [Fintype Ns]
    (Ptx : ℝ) (F_RF : Matrix t tRF ℂ) (F_hat_BB : Matrix tRF Ns ℂ) :
    0 ≤ basebandScaleFactor Ptx F_RF F_hat_BB := by
  rw [basebandScaleFactor_def]
  split_ifs
  · exact le_refl 0
  · exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Normalized baseband precoder `F_BB⋆ = γ⋆ F_hat_BB⋆` (Eqs. (34)–(35), Alg. 1 Step 3). -/
def alg1BasebandPrecoder {t : Type*} [Fintype t] {rRF tRF Ns : ℕ} (σSq Ptx : ℝ) (hn : Ns ≤ tRF)
    (F_RF : Matrix t (Fin tRF) ℂ) (H_eff : Matrix (Fin rRF) (Fin tRF) ℂ) :
    Matrix (Fin tRF) (Fin Ns) ℂ :=
  let F_hat := alg1UnscaledBasebandPrecoder σSq Ptx hn H_eff
  (basebandScaleFactor Ptx F_RF F_hat : ℂ) • F_hat

theorem alg1BasebandPrecoder_def {t : Type*} [Fintype t] {rRF tRF Ns : ℕ} (σSq Ptx : ℝ)
    (hn : Ns ≤ tRF) (F_RF : Matrix t (Fin tRF) ℂ) (H_eff : Matrix (Fin rRF) (Fin tRF) ℂ) :
    alg1BasebandPrecoder σSq Ptx hn F_RF H_eff =
      (basebandScaleFactor Ptx F_RF (alg1UnscaledBasebandPrecoder σSq Ptx hn H_eff) : ℂ) •
        alg1UnscaledBasebandPrecoder σSq Ptx hn H_eff := by rfl

theorem frobeniusNormSq_mul_alg1BasebandPrecoder_le {t : Type*} [Fintype t] {rRF tRF Ns : ℕ}
    (σSq Ptx : ℝ) (hP : 0 ≤ Ptx) (hn : Ns ≤ tRF)
    (F_RF : Matrix t (Fin tRF) ℂ) (H_eff : Matrix (Fin rRF) (Fin tRF) ℂ) :
    frobeniusNormSq (F_RF * alg1BasebandPrecoder σSq Ptx hn F_RF H_eff) ≤ Ptx := by
  rw [alg1BasebandPrecoder_def, Matrix.mul_smul, frobeniusNormSq_smul, Complex.norm_real]
  set F_hat := alg1UnscaledBasebandPrecoder σSq Ptx hn H_eff
  rw [basebandScaleFactor_def]
  split_ifs with h0
  · rw [h0, mul_zero]; exact hP
  · have hpos : 0 < frobeniusNormSq (F_RF * F_hat) :=
      lt_of_le_of_ne (frobeniusNormSq_nonneg _) (Ne.symm h0)
    rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), div_pow,
      Real.sq_sqrt hP, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ h0]

theorem frobeniusNormSq_mul_alg1BasebandPrecoder_eq {t : Type*} [Fintype t] {rRF tRF Ns : ℕ}
    (σSq Ptx : ℝ) (hP : 0 ≤ Ptx) (hn : Ns ≤ tRF)
    (F_RF : Matrix t (Fin tRF) ℂ) (H_eff : Matrix (Fin rRF) (Fin tRF) ℂ)
    (hpos : 0 < frobeniusNormSq (F_RF * alg1UnscaledBasebandPrecoder σSq Ptx hn H_eff)) :
    frobeniusNormSq (F_RF * alg1BasebandPrecoder σSq Ptx hn F_RF H_eff) = Ptx := by
  rw [alg1BasebandPrecoder_def, Matrix.mul_smul, frobeniusNormSq_smul, Complex.norm_real]
  set F_hat := alg1UnscaledBasebandPrecoder σSq Ptx hn H_eff
  rw [basebandScaleFactor_def]
  simp only [hpos.ne', ↓reduceIte,
    Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), div_pow,
    Real.sq_sqrt hP, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne']

/-! ### General Asymptotic Baseband Optimality (Shared by Narrowband & MIMO-OFDM) -/

private lemma abs_logb2_one_add_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.logb 2 (1 + x) - Real.logb 2 (1 + y)| ≤ |x - y| / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hlog2]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  have hside : ∀ a b : ℝ, 0 ≤ b → b ≤ a → Real.log (1 + a) - Real.log (1 + b) ≤ a - b := by
    intro a b hb hba
    rw [← Real.log_div (by linarith) (by linarith)]
    calc Real.log ((1 + a) / (1 + b)) ≤ (1 + a) / (1 + b) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
      _ = (a - b) / (1 + b) := by field_simp [(by linarith : 1 + b ≠ 0)]; ring
      _ ≤ (a - b) / 1 := div_le_div_of_nonneg_left (sub_nonneg.mpr hba) one_pos (by linarith)
      _ = a - b := div_one _
  rcases le_total y x with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hside x y hy hle
  · rw [abs_sub_comm (Real.log (1 + x)), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hside y x hx hle

/-- General asymptotic optimality of Algorithm 1 / Algorithm 2 Step 3 baseband beamformers for any
sequence of asymptotically semi-unitary analog beamformers `(W_RF, F_RF)` and Frobenius-bounded
effective channels `H_eff = W_RFᴴ H_tot F_RF`. -/
theorem tendsto_hybridSpectralEfficiency_alg1Baseband {ι : Type*} {l : Filter ι}
    {r t : ι → Type*} [∀ k, Fintype (r k)] [∀ k, Fintype (t k)]
    {rRF tRF Ns : ℕ} {σSq Ptx B_eff : ℝ}
    (hσ : 0 < σSq) (hP : 0 ≤ Ptx) (hm : Ns ≤ rRF) (hn : Ns ≤ tRF)
    (W_RF : ∀ k, Matrix (r k) (Fin rRF) ℂ)
    (F_RF : ∀ k, Matrix (t k) (Fin tRF) ℂ)
    (H_tot : ∀ k, Matrix (r k) (t k) ℂ)
    (hW_gram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((W_RF k)ᴴ * W_RF k - 1)) l (nhds 0))
    (hF_gram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) l (nhds 0))
    (hHeff_bdd : ∀ᶠ k in l,
      frobeniusNormSq (effectiveChannel (W_RF k) (H_tot k) (F_RF k)) ≤ B_eff) :
    let H_eff := fun k ↦ effectiveChannel (W_RF k) (H_tot k) (F_RF k)
    let W_BB := fun k ↦ alg1BasebandCombiner hm (H_eff k)
    let F_hat := fun k ↦ alg1UnscaledBasebandPrecoder σSq Ptx hn (H_eff k)
    let γ := fun k ↦ basebandScaleFactor Ptx (F_RF k) (F_hat k)
    let F_BB := fun k ↦ alg1BasebandPrecoder σSq Ptx hn (F_RF k) (H_eff k)
    (∀ᶠ k in l, ((W_RF k * W_BB k)ᴴ * (W_RF k * W_BB k)).PosDef) ∧
    (∀ k, frobeniusNormSq (F_RF k * F_BB k) ≤ Ptx) ∧
    ((Ptx = 0 ∨ (0 < Ptx ∧ ∀ᶠ k in l, ∃ ℓ : Fin Ns, singularValueOf (H_eff k) ℓ ≠ 0)) →
      ∀ᶠ k in l, frobeniusNormSq (F_RF k * F_BB k) = Ptx) ∧
    ((0 < Ptx ∧ ∀ᶠ k in l, ∃ ℓ : Fin Ns, singularValueOf (H_eff k) ℓ ≠ 0) →
      Filter.Tendsto γ l (nhds 1)) ∧
    Filter.Tendsto (fun k ↦
      |hybridSpectralEfficiency σSq (H_tot k) (W_RF k) (W_BB k) (F_RF k) (F_BB k) -
        maxSpectralEfficiency σSq Ptx Ns (H_eff k)|) l (nhds 0) := by
  intro H_eff W_BB F_hat γ F_BB
  have hε_sqrt : Filter.Tendsto
      (fun k ↦ Real.sqrt (frobeniusNormSq ((W_RF k)ᴴ * W_RF k - 1))) l (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hW_gram
  have hδ_sqrt : Filter.Tendsto
      (fun k ↦ Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1))) l (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hF_gram
  have hε_lt : ∀ᶠ k in l, Real.sqrt (frobeniusNormSq ((W_RF k)ᴴ * W_RF k - 1)) < 1 / 2 :=
    hε_sqrt.eventually (gt_mem_nhds (by norm_num))
  have hδ_le : ∀ᶠ k in l, Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) ≤ 1 / 2 :=
    (hδ_sqrt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun k hk ↦ hk.le
  have hPosDef : ∀ᶠ k in l, ((W_RF k * W_BB k)ᴴ * (W_RF k * W_BB k)).PosDef :=
    hε_lt.mono fun k hk ↦
      (loewner_conjTranspose_mul_of_isSemiUnitary (W_RF k)
        (alg1BasebandCombiner_conjTranspose_mul_self hm (H_eff k))).2.2
        (lt_trans (b := (1 / 2 : ℝ)) hk (by norm_num))
  have hPow_le : ∀ k, frobeniusNormSq (F_RF k * F_BB k) ≤ Ptx := fun k ↦
    frobeniusNormSq_mul_alg1BasebandPrecoder_le σSq Ptx hP hn (F_RF k) (H_eff k)
  have hPow_eq : (Ptx = 0 ∨
      (0 < Ptx ∧ ∀ᶠ k in l, ∃ ℓ : Fin Ns, singularValueOf (H_eff k) ℓ ≠ 0)) →
      ∀ᶠ k in l, frobeniusNormSq (F_RF k * F_BB k) = Ptx := by
    rintro (rfl | ⟨hP_pos, hSV⟩)
    · refine Filter.Eventually.of_forall fun k ↦ ?_
      have hle := hPow_le k
      exact le_antisymm hle (frobeniusNormSq_nonneg _)
    · filter_upwards [hδ_le, hSV] with k hkδ hkSV
      have hhat_sum : frobeniusNormSq (F_hat k) = Ptx := by
        rw [frobeniusNormSq_alg1UnscaledBasebandPrecoder]
        exact sum_alg1WaterfillingPower_eq hσ hP_pos hkSV
      have hdist := abs_frobeniusNormSq_mul_sub_le (F_RF k) (F_hat k)
      rw [hhat_sum] at hdist
      have hpos_mul : 0 < frobeniusNormSq (F_RF k * F_hat k) := by
        have hlo : Ptx - Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) * Ptx ≤
            frobeniusNormSq (F_RF k * F_hat k) := by linarith [(abs_le.mp hdist).1]
        have hhalf : Ptx / 2 ≤ Ptx - Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) * Ptx :=
          by nlinarith
        linarith
      exact frobeniusNormSq_mul_alg1BasebandPrecoder_eq σSq Ptx hP hn (F_RF k) (H_eff k) hpos_mul
  have hγ_lim : (0 < Ptx ∧ ∀ᶠ k in l, ∃ ℓ : Fin Ns, singularValueOf (H_eff k) ℓ ≠ 0) →
      Filter.Tendsto γ l (nhds 1) := by
    rintro ⟨hP_pos, hSV⟩
    have hmul_lim : Filter.Tendsto (fun k ↦ frobeniusNormSq (F_RF k * F_hat k)) l (nhds Ptx) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hmul : Filter.Tendsto
          (fun k ↦ Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) * Ptx) l (nhds 0) := by
        simpa only [zero_mul] using hδ_sqrt.mul_const Ptx
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmul
      filter_upwards [hSV] with k hkSV
      have hhat_sum : frobeniusNormSq (F_hat k) = Ptx := by
        rw [frobeniusNormSq_alg1UnscaledBasebandPrecoder]
        exact sum_alg1WaterfillingPower_eq hσ hP_pos hkSV
      rw [Real.norm_eq_abs]
      simpa only [hhat_sum] using abs_frobeniusNormSq_mul_sub_le (F_RF k) (F_hat k)
    have hdiv_lim : Filter.Tendsto
        (fun k ↦ Real.sqrt Ptx / Real.sqrt (frobeniusNormSq (F_RF k * F_hat k))) l (nhds 1) := by
      have hden := Real.continuous_sqrt.continuousAt.tendsto.comp hmul_lim
      have hdiv := (tendsto_const_nhds (x := Real.sqrt Ptx)).div hden
        (Real.sqrt_pos.mpr hP_pos).ne'
      rwa [Function.comp_def, div_self (Real.sqrt_pos.mpr hP_pos).ne'] at hdiv
    refine hdiv_lim.congr' ?_
    filter_upwards [hmul_lim.eventually (lt_mem_nhds hP_pos)] with k hk
    dsimp only [γ]
    rw [basebandScaleFactor_def]
    simp only [hk.ne', ↓reduceIte]
  have hmaj : Filter.Tendsto (fun k ↦
      (Ns : ℝ) * (Real.log (1 + Real.sqrt (frobeniusNormSq ((W_RF k)ᴴ * W_RF k - 1))) -
        Real.log (1 - Real.sqrt (frobeniusNormSq ((W_RF k)ᴴ * W_RF k - 1)))) / Real.log 2 +
      2 * Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) *
        (Ptx * max B_eff 0 / (σSq * Real.log 2))) l (nhds 0) := by
    have ht1 : Filter.Tendsto (fun k ↦
        (Ns : ℝ) * (Real.log (1 + Real.sqrt (frobeniusNormSq ((W_RF k)ᴴ * W_RF k - 1))) -
          Real.log (1 - Real.sqrt (frobeniusNormSq ((W_RF k)ᴴ * W_RF k - 1)))) / Real.log 2)
        l (nhds 0) := by
      have h1p : Filter.Tendsto (fun k ↦
          Real.log (1 + Real.sqrt (frobeniusNormSq ((W_RF k)ᴴ * W_RF k - 1)))) l (nhds 0) := by
        have ht := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
          (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hε_sqrt)
        simpa only [Function.comp_def, add_zero, Real.log_one] using ht
      have h1m : Filter.Tendsto (fun k ↦
          Real.log (1 - Real.sqrt (frobeniusNormSq ((W_RF k)ᴴ * W_RF k - 1)))) l (nhds 0) := by
        have ht := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
          (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hε_sqrt)
        simpa only [Function.comp_def, sub_zero, Real.log_one] using ht
      have hq := ((h1p.sub h1m).const_mul (Ns : ℝ)).div_const (Real.log 2)
      simpa only [sub_zero, mul_zero, zero_div] using hq
    have ht2 : Filter.Tendsto (fun k ↦
        2 * Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) *
          (Ptx * max B_eff 0 / (σSq * Real.log 2))) l (nhds 0) := by
      simpa only [mul_zero, zero_mul] using
        (hδ_sqrt.const_mul 2).mul_const (Ptx * max B_eff 0 / (σSq * Real.log 2))
    simpa only [add_zero] using ht1.add ht2
  have hrate : Filter.Tendsto (fun k ↦
      |hybridSpectralEfficiency σSq (H_tot k) (W_RF k) (W_BB k) (F_RF k) (F_BB k) -
        maxSpectralEfficiency σSq Ptx Ns (H_eff k)|) l (nhds 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [hε_lt, hδ_le, hHeff_bdd] with k hkε hkδ hkB
    rw [sub_zero, Real.norm_eq_abs, abs_abs]
    have htri : |hybridSpectralEfficiency σSq (H_tot k) (W_RF k) (W_BB k) (F_RF k) (F_BB k) -
        maxSpectralEfficiency σSq Ptx Ns (H_eff k)| ≤
        |hybridSpectralEfficiency σSq (H_tot k) (W_RF k) (W_BB k) (F_RF k) (F_BB k) -
          spectralEfficiency σSq (H_eff k) (W_BB k) (F_BB k)| +
        |spectralEfficiency σSq (H_eff k) (W_BB k) (F_BB k) -
          maxSpectralEfficiency σSq Ptx Ns (H_eff k)| := abs_sub_le _ _ _
    have h1 := abs_hybridSpectralEfficiency_sub_spectralEfficiency_le hσ (H_tot k) (W_RF k)
      (alg1BasebandCombiner_conjTranspose_mul_self hm (H_eff k)) (F_RF k) (F_BB k)
      (lt_trans (b := (1 / 2 : ℝ)) hkε (by norm_num))
    have h2 : |spectralEfficiency σSq (H_eff k) (W_BB k) (F_BB k) -
        maxSpectralEfficiency σSq Ptx Ns (H_eff k)| ≤
        2 * Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) *
          (Ptx * max B_eff 0 / (σSq * Real.log 2)) := by
      by_cases hP0 : Ptx = 0
      · have hγ0 : γ k = 0 := by
          rw [show γ k = basebandScaleFactor Ptx (F_RF k) (F_hat k) from rfl,
            basebandScaleFactor_def, hP0, Real.sqrt_zero, zero_div, ite_self]
        have hF0 : F_BB k = 0 := by
          dsimp only [F_BB]; rw [alg1BasebandPrecoder_def]; change (γ k : ℂ) • F_hat k = 0
          rw [hγ0, Complex.ofReal_zero, zero_smul]
        have hse0 : spectralEfficiency σSq (H_eff k) (W_BB k) (F_BB k) = 0 := by
          simp [spectralEfficiency_def, hF0]
        have hmax0 : maxSpectralEfficiency σSq Ptx Ns (H_eff k) = 0 := by
          rw [hP0]
          exact maxSpectralEfficiency_eq_zero_of_Ptx_eq_zero hσ
            (by simpa [Fintype.card_fin] using hm) (by simpa [Fintype.card_fin] using hn) _
        rw [hse0, hmax0, sub_zero, abs_zero, hP0, zero_mul, zero_div, mul_zero]
      · have hP_pos : 0 < Ptx := lt_of_le_of_ne hP (Ne.symm hP0)
        by_cases hSV : ∃ ℓ : Fin Ns, singularValueOf (H_eff k) ℓ ≠ 0
        · have hspec := Classical.choose_spec (Classical.choose_spec (exists_matrix_svd (H_eff k)))
          let V_eff := Classical.choose (Classical.choose_spec (exists_matrix_svd (H_eff k)))
          let p := alg1WaterfillingPower σSq Ptx Ns (H_eff k)
          have hγ_nn : 0 ≤ γ k := basebandScaleFactor_nonneg Ptx (F_RF k) (F_hat k)
          have hFBB_eq : F_BB k =
              optBasebandPrecoder V_eff (by simpa [Fintype.card_fin] using hn)
                (fun ℓ ↦ (γ k) ^ 2 * p ℓ) := by
            dsimp only [F_BB]
            rw [alg1BasebandPrecoder_def]
            change (γ k : ℂ) • alg1UnscaledBasebandPrecoder σSq Ptx hn (H_eff k) = _
            rw [alg1UnscaledBasebandPrecoder, optBasebandPrecoder_def, optBasebandPrecoder_def,
              ← Matrix.mul_smul]
            congr 1; ext i j
            simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
            split_ifs with hij
            · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hγ_nn]; push_cast; rfl
            · rw [mul_zero]
          have hsvd := spectralEfficiency_svd_eq_waterfillingRate hσ
            (by simpa [Fintype.card_fin] using hm) (by simpa [Fintype.card_fin] using hn)
            hspec.1 hspec.2.2.1 hspec.2.2.2.2 (p := fun ℓ ↦ (γ k) ^ 2 * p ℓ)
            (fun ℓ ↦ mul_nonneg (sq_nonneg _) (alg1WaterfillingPower_nonneg σSq Ptx Ns (H_eff k) ℓ))
          have hse_eq : spectralEfficiency σSq (H_eff k) (W_BB k) (F_BB k) =
              waterfillingRate σSq Ns (H_eff k) (fun ℓ ↦ (γ k) ^ 2 * p ℓ) := by
            simpa only [W_BB, alg1BasebandCombiner, hFBB_eq] using hsvd.2
          have hmax_eq : maxSpectralEfficiency σSq Ptx Ns (H_eff k) =
              waterfillingRate σSq Ns (H_eff k) p :=
            (waterfillingRate_alg1WaterfillingPower_eq_maxSpectralEfficiency hσ hP hm hn
              (H_eff k)).symm
          have hhat_sum : frobeniusNormSq (F_hat k) = Ptx := by
            rw [frobeniusNormSq_alg1UnscaledBasebandPrecoder]
            exact sum_alg1WaterfillingPower_eq hσ hP_pos hSV
          have hdist := abs_frobeniusNormSq_mul_sub_le (F_RF k) (F_hat k)
          rw [hhat_sum] at hdist
          have hpos_mul : 0 < frobeniusNormSq (F_RF k * F_hat k) := by
            have hlo : Ptx - Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) * Ptx ≤
                frobeniusNormSq (F_RF k * F_hat k) := by linarith [(abs_le.mp hdist).1]
            nlinarith
          have hhalf : Ptx / 2 ≤ frobeniusNormSq (F_RF k * F_hat k) := by
            have hlo : Ptx - Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) * Ptx ≤
                frobeniusNormSq (F_RF k * F_hat k) := by linarith [(abs_le.mp hdist).1]
            nlinarith
          have hγ_sq : |(γ k) ^ 2 - 1| ≤
              2 * Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) := by
            have hγeq : (γ k) ^ 2 = Ptx / frobeniusNormSq (F_RF k * F_hat k) := by
              dsimp only [γ]
              rw [basebandScaleFactor_def]
              simp only [hpos_mul.ne', ↓reduceIte, div_pow,
                Real.sq_sqrt hP, Real.sq_sqrt hpos_mul.le]
            rw [hγeq, show Ptx / frobeniusNormSq (F_RF k * F_hat k) - 1 =
              (Ptx - frobeniusNormSq (F_RF k * F_hat k)) / frobeniusNormSq (F_RF k * F_hat k) by
                field_simp [hpos_mul.ne'],
              abs_div, abs_of_pos hpos_mul, abs_sub_comm]
            calc |frobeniusNormSq (F_RF k * F_hat k) - Ptx| / frobeniusNormSq (F_RF k * F_hat k)
                ≤ (Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) * Ptx) / (Ptx / 2) :=
                  div_le_div₀ (by positivity) hdist (by positivity) hhalf
              _ = 2 * Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) := by
                  field_simp [hP_pos.ne']
          rw [hse_eq, hmax_eq, waterfillingRate_def, waterfillingRate_def, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ ℓ : Fin Ns,
              |Real.logb 2 (1 + ((γ k) ^ 2 * p ℓ) / σSq * (singularValueOf (H_eff k) ℓ) ^ 2) -
                Real.logb 2 (1 + p ℓ / σSq * (singularValueOf (H_eff k) ℓ) ^ 2)| ≤
              |(γ k) ^ 2 - 1| * (p ℓ * max B_eff 0 / (σSq * Real.log 2)) := by
            intro ℓ
            have hp_nn : 0 ≤ p ℓ := alg1WaterfillingPower_nonneg σSq Ptx Ns (H_eff k) ℓ
            have hx_nn : 0 ≤ ((γ k) ^ 2 * p ℓ) / σSq * (singularValueOf (H_eff k) ℓ) ^ 2 :=
              mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hp_nn) hσ.le) (sq_nonneg _)
            have hy_nn : 0 ≤ p ℓ / σSq * (singularValueOf (H_eff k) ℓ) ^ 2 :=
              mul_nonneg (div_nonneg hp_nn hσ.le) (sq_nonneg _)
            refine (abs_logb2_one_add_sub_le hx_nn hy_nn).trans ?_
            have hsv_le : (singularValueOf (H_eff k) ℓ) ^ 2 ≤ max B_eff 0 := by
              have hsum_sv := sum_sq_singularValueOf_eq_frobeniusNormSq (H_eff k)
              have hs1 : (singularValueOf (H_eff k) (Fin.castLE hn ℓ)) ^ 2 ≤
                  frobeniusNormSq (H_eff k) := by
                rw [← hsum_sv]
                exact Finset.single_le_sum
                  (f := fun j : Fin tRF ↦ (singularValueOf (H_eff k) j) ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
              have hcast : singularValueOf (H_eff k) (Fin.castLE hn ℓ) =
                  singularValueOf (H_eff k) ℓ := rfl
              rw [hcast] at hs1
              exact hs1.trans (hkB.trans (le_max_left _ _))
            have hfac : ((γ k) ^ 2 * p ℓ) / σSq * (singularValueOf (H_eff k) ℓ) ^ 2 -
                p ℓ / σSq * (singularValueOf (H_eff k) ℓ) ^ 2 =
                ((γ k) ^ 2 - 1) * (p ℓ / σSq * (singularValueOf (H_eff k) ℓ) ^ 2) := by ring
            rw [hfac, abs_mul,
              abs_of_nonneg (mul_nonneg (div_nonneg hp_nn hσ.le) (sq_nonneg _)), div_eq_mul_inv]
            calc |(γ k) ^ 2 - 1| * (p ℓ / σSq * (singularValueOf (H_eff k) ℓ) ^ 2) *
                  (Real.log 2)⁻¹
                = |(γ k) ^ 2 - 1| *
                    ((p ℓ * (singularValueOf (H_eff k) ℓ) ^ 2) / (σSq * Real.log 2)) := by ring
              _ ≤ |(γ k) ^ 2 - 1| * (p ℓ * max B_eff 0 / (σSq * Real.log 2)) := by
                    gcongr
          calc ∑ ℓ : Fin Ns,
                |Real.logb 2 (1 + ((γ k) ^ 2 * p ℓ) / σSq * (singularValueOf (H_eff k) ℓ) ^ 2) -
                  Real.logb 2 (1 + p ℓ / σSq * (singularValueOf (H_eff k) ℓ) ^ 2)|
              ≤ ∑ ℓ : Fin Ns, |(γ k) ^ 2 - 1| * (p ℓ * max B_eff 0 / (σSq * Real.log 2)) :=
                Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
            _ = |(γ k) ^ 2 - 1| * ((∑ ℓ : Fin Ns, p ℓ) * max B_eff 0 / (σSq * Real.log 2)) := by
                rw [← Finset.mul_sum]
                simp only [mul_div_assoc', ← Finset.sum_mul, ← Finset.sum_div]
            _ = |(γ k) ^ 2 - 1| * (Ptx * max B_eff 0 / (σSq * Real.log 2)) := by
                rw [sum_alg1WaterfillingPower_eq hσ hP_pos hSV]
            _ ≤ 2 * Real.sqrt (frobeniusNormSq ((F_RF k)ᴴ * F_RF k - 1)) *
                  (Ptx * max B_eff 0 / (σSq * Real.log 2)) := by
                gcongr
        · push Not at hSV
          have hhat_sum : frobeniusNormSq (F_hat k) = 0 := by
            rw [frobeniusNormSq_alg1UnscaledBasebandPrecoder]
            have hnot : ¬ (0 < σSq ∧ 0 < Ptx ∧ ∃ ℓ : Fin Ns, singularValueOf (H_eff k) ℓ ≠ 0) :=
              fun h ↦ let ⟨ℓ, hℓ⟩ := h.2.2; hℓ (hSV ℓ)
            simp only [alg1WaterfillingPower, hnot, ↓reduceDIte, Pi.zero_apply,
              Finset.sum_const_zero]
          have hF0 : F_hat k = 0 := by
            ext i j
            have hsq0 : ‖F_hat k i j‖ ^ 2 ≤ 0 := by
              rw [← hhat_sum, frobeniusNormSq_def]
              have h1 : ‖F_hat k i j‖ ^ 2 ≤ ∑ j' : Fin Ns, ‖F_hat k i j'‖ ^ 2 :=
                Finset.single_le_sum (f := fun j' ↦ ‖F_hat k i j'‖ ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
              have h2 : ∑ j' : Fin Ns, ‖F_hat k i j'‖ ^ 2 ≤
                  ∑ i' : Fin tRF, ∑ j' : Fin Ns, ‖F_hat k i' j'‖ ^ 2 :=
                Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin Ns, ‖F_hat k i' j'‖ ^ 2)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
              exact h1.trans h2
            have hn0 : ‖F_hat k i j‖ = 0 := by nlinarith [norm_nonneg (F_hat k i j)]
            exact norm_eq_zero.mp hn0
          have hBB0 : F_BB k = 0 := by
            dsimp only [F_BB]; rw [alg1BasebandPrecoder_def]
            change (γ k : ℂ) • F_hat k = 0; rw [hF0, smul_zero]
          have hse0 : spectralEfficiency σSq (H_eff k) (W_BB k) (F_BB k) = 0 := by
            simp [spectralEfficiency_def, hBB0]
          have hmax0 : maxSpectralEfficiency σSq Ptx Ns (H_eff k) = 0 :=
            maxSpectralEfficiency_eq_zero_of_singularValues_eq_zero hσ hP
              (by simpa [Fintype.card_fin] using hm) (by simpa [Fintype.card_fin] using hn) hSV
          rw [hse0, hmax0, sub_zero, abs_zero]
          positivity
    exact htri.trans (add_le_add h1 h2)
  exact ⟨hPosDef, hPow_le, hPow_eq, hγ_lim, hrate⟩


end Papers.arxiv_2105_13647

end
