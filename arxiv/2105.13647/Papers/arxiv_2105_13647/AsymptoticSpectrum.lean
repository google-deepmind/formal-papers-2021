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

public import Papers.arxiv_2105_13647.AnalogReduction
public import Papers.arxiv_2105_13647.IrsSpectrum
public import Papers.arxiv_2105_13647.MatrixPerturbation

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Asymptotic Singular Values of the IRS-Adjusted Channel

This module establishes the exact asymptotic singular-value spectrum and waterfilling capacity
limit of the IRS-adjusted total channel `H_tot⋆` from Section III.B–C (Eqs. (22), (25), (31)–(33))
and Section IV (Eq. (42)) of `arXiv:2105.13647v5`.

## Main declarations

- `activePathGains`, `adjustedChannelLimit`: ideal `(N_path^TR + 1)` active-path limit channel.
- `tendsto_singularValueOf_adjustedChannelLimit`, `tendsto_singularValueOf_adjustedTotalChannel`:
  convergence of all singular values `σ_ℓ(H_tot⋆)` as `N_t, N_r, M → ∞`.
- `tendsto_maxSpectralEfficiency_adjustedTotalChannel`: convergence of `R_max(H_tot⋆)` to the
  waterfilling capacity of `adjustedChannelLimit`.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Asymptotic Spectrum of the IRS-Adjusted Channel `H_tot⋆` -/

/-- Active `(N_path^TR + 1)` path gain vector combining the direct paths `α_{TR, s}` and the
aligned IRS path `α_{TI, 0} α_{IR, 0}`. -/
def activePathGains {nTR : ℕ} (P_TR : ChannelPathData nTR) (α_TI0 α_IR0 : ℂ) :
    Fin (nTR + 1) → ℂ :=
  Fin.snoc P_TR.gain (α_TI0 * α_IR0)

theorem activePathGains_def {nTR : ℕ} (P_TR : ChannelPathData nTR) (α_TI0 α_IR0 : ℂ) :
    activePathGains P_TR α_TI0 α_IR0 = Fin.snoc P_TR.gain (α_TI0 * α_IR0) := by rfl

theorem activePathGains_castSucc {nTR : ℕ} (P_TR : ChannelPathData nTR) (α_TI0 α_IR0 : ℂ)
    (s : Fin nTR) :
    activePathGains P_TR α_TI0 α_IR0 s.castSucc = P_TR.gain s := by
  simp [activePathGains]

theorem activePathGains_last {nTR : ℕ} (P_TR : ChannelPathData nTR) (α_TI0 α_IR0 : ℂ) :
    activePathGains P_TR α_TI0 α_IR0 (Fin.last nTR) = α_TI0 * α_IR0 := by
  simp [activePathGains]

/-- Ideal rank-`(N_path^TR + 1)` channel limit `H_TR + α_{TI,0} α_{IR,0} a_r(IR,0) a_t(TI,0)ᴴ`
from Eq. (25). -/
def adjustedChannelLimit {nTR : ℕ} (rH rV tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (α_TI0 α_IR0 : ℂ)
    (φrIR θrIR φtTI θtTI : ℝ) : Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ :=
  svChannel rH rV tH tV ρ P_TR +
    (α_TI0 * α_IR0) • Matrix.vecMulVec
      (upaResponse rH rV ρ φrIR θrIR)
      (star (upaResponse tH tV ρ φtTI θtTI))

theorem adjustedChannelLimit_def {nTR : ℕ} (rH rV tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (α_TI0 α_IR0 : ℂ)
    (φrIR θrIR φtTI θtTI : ℝ) :
    adjustedChannelLimit rH rV tH tV ρ P_TR α_TI0 α_IR0 φrIR θrIR φtTI θtTI =
      svChannel rH rV tH tV ρ P_TR +
        (α_TI0 * α_IR0) • Matrix.vecMulVec
          (upaResponse rH rV ρ φrIR θrIR)
          (star (upaResponse tH tV ρ φtTI θtTI)) := by rfl

private lemma adjustedChannelLimit_eq_mul_diagonal_mul_conjTranspose {nTR : ℕ}
    (rH rV tH tV : ℕ) (ρ : ℝ) (P_TR : ChannelPathData nTR) (α_TI0 α_IR0 : ℂ)
    (φrIR θrIR φtTI θtTI : ℝ) :
    adjustedChannelLimit rH rV tH tV ρ P_TR α_TI0 α_IR0 φrIR θrIR φtTI θtTI =
      (Matrix.of fun (u : Fin rH × Fin rV) (i : Fin (nTR + 1)) ↦
        (Fin.snoc (α := fun _ ↦ Fin rH × Fin rV → ℂ)
          (fun s ↦ upaResponse rH rV ρ (P_TR.azR s) (P_TR.elR s))
          (upaResponse rH rV ρ φrIR θrIR) i) u) *
      Matrix.diagonal (activePathGains P_TR α_TI0 α_IR0) *
      (Matrix.of fun (v : Fin tH × Fin tV) (i : Fin (nTR + 1)) ↦
        (Fin.snoc (α := fun _ ↦ Fin tH × Fin tV → ℂ)
          (fun s ↦ upaResponse tH tV ρ (P_TR.azT s) (P_TR.elT s))
          (upaResponse tH tV ρ φtTI θtTI) i) v)ᴴ := by
  ext u v
  simp only [adjustedChannelLimit, svChannel_def, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, activePathGains_castSucc, activePathGains_last]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ by ring) (by ring)

/-- Asymptotic Gram convergence `‖Aᴴ A - I‖_F^2 → 0` for any finite family of non-aliased UPA
steering vectors. -/
theorem tendsto_upaGram_sub_one {ι : Type*} {l : Filter ι} {n : ℕ}
    {nH nV : ι → ℕ} {ρ : ℝ} (φ θ : Fin n → ℝ)
    (hnPos : ∀ᶠ k in l, 0 < nH k ∧ 0 < nV k)
    (hnTop : Filter.Tendsto (fun k ↦ nH k * nV k) l Filter.atTop)
    (hna : ∀ a b : Fin n, a ≠ b → AnglePairNonAliased ρ (φ a) (θ a) (φ b) (θ b)) :
    Filter.Tendsto
      (fun k ↦
        let A : Matrix (Fin (nH k) × Fin (nV k)) (Fin n) ℂ :=
          Matrix.of fun u i ↦ upaResponse (nH k) (nV k) ρ (φ i) (θ i) u
        frobeniusNormSq (Aᴴ * A - 1))
      l (nhds 0) := by
  let A (k : ι) : Matrix (Fin (nH k) × Fin (nV k)) (Fin n) ℂ :=
    Matrix.of fun u i ↦ upaResponse (nH k) (nV k) ρ (φ i) (θ i) u
  let entry (k : ι) (i j : Fin n) : ℂ :=
    ((A k)ᴴ * A k - 1 : Matrix (Fin n) (Fin n) ℂ) i j
  have hentry : ∀ i j : Fin n, Filter.Tendsto (fun k ↦ entry k i j) l (nhds 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      refine tendsto_const_nhds.congr' (hnPos.mono fun k hk ↦ ?_)
      have h_eq : entry k i i =
          star (upaResponse (nH k) (nV k) ρ (φ i) (θ i)) ⬝ᵥ
            upaResponse (nH k) (nV k) ρ (φ i) (θ i) - 1 := by
        simp only [entry, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply, A]
        rfl
      dsimp only
      rw [h_eq, star_dotProduct_upaResponse_self hk.1 hk.2, sub_self]
    · have hdot := tendsto_star_dotProduct_upaResponse_zero hnPos hnTop (hna i j hij)
      refine hdot.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
      have h_eq : entry k i j =
          star (upaResponse (nH k) (nV k) ρ (φ i) (θ i)) ⬝ᵥ
            upaResponse (nH k) (nV k) ρ (φ j) (θ j) := by
        simp only [entry, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply, A]
        rfl
      exact h_eq.symm
  simp only [frobeniusNormSq_def]
  change Filter.Tendsto (fun k ↦ ∑ i : Fin n, ∑ j : Fin n, ‖entry k i j‖ ^ 2) l (nhds 0)
  exact tendsto_sum_zero Finset.univ _ fun i _ ↦
    tendsto_sum_zero Finset.univ _ fun j _ ↦ by
      simpa only [norm_zero, zero_pow two_ne_zero] using ((hentry i j).norm).pow 2

/-- Convergence of every singular value `σ_ℓ(adjustedChannelLimit)` to `‖activePathGains (π ℓ)‖`
(for `ℓ < nTR + 1`) and `0` (for `nTR + 1 ≤ ℓ`) as `N_r, N_t → ∞`. -/
theorem tendsto_singularValueOf_adjustedChannelLimit {ι : Type*} {l : Filter ι}
    {nTR : ℕ} {rH rV tH tV : ι → ℕ} {ρ : ℝ}
    (P_TR : ChannelPathData nTR) (α_TI0 α_IR0 : ℂ) (φrIR θrIR φtTI θtTI : ℝ)
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hR_TR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azR s₁) (P_TR.elR s₁) (P_TR.azR s₂) (P_TR.elR s₂))
    (hR_TR_IR : ∀ s : Fin nTR,
      AnglePairNonAliased ρ (P_TR.azR s) (P_TR.elR s) φrIR θrIR)
    (hT_TR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azT s₁) (P_TR.elT s₁) (P_TR.azT s₂) (P_TR.elT s₂))
    (hT_TR_TI : ∀ s : Fin nTR,
      AnglePairNonAliased ρ (P_TR.azT s) (P_TR.elT s) φtTI θtTI)
    (π : Fin (nTR + 1) ≃ Fin (nTR + 1))
    (hπ : Antitone (fun ℓ ↦ ‖activePathGains P_TR α_TI0 α_IR0 (π ℓ)‖)) :
    (∀ ℓ : ℕ, (hℓ : ℓ < nTR + 1) → Filter.Tendsto
      (fun k ↦ singularValueOf
        (adjustedChannelLimit (rH k) (rV k) (tH k) (tV k) ρ P_TR α_TI0 α_IR0 φrIR θrIR φtTI θtTI)
        ℓ)
      l (nhds ‖activePathGains P_TR α_TI0 α_IR0 (π ⟨ℓ, hℓ⟩)‖)) ∧
    (∀ ℓ : ℕ, nTR + 1 ≤ ℓ → Filter.Tendsto
      (fun k ↦ singularValueOf
        (adjustedChannelLimit (rH k) (rV k) (tH k) (tV k) ρ P_TR α_TI0 α_IR0 φrIR θrIR φtTI θtTI)
        ℓ)
      l (nhds 0)) := by
  let φR : Fin (nTR + 1) → ℝ := Fin.snoc P_TR.azR φrIR
  let θR : Fin (nTR + 1) → ℝ := Fin.snoc P_TR.elR θrIR
  let φT : Fin (nTR + 1) → ℝ := Fin.snoc P_TR.azT φtTI
  let θT : Fin (nTR + 1) → ℝ := Fin.snoc P_TR.elT θtTI
  have hnaR : ∀ a b : Fin (nTR + 1), a ≠ b → AnglePairNonAliased ρ (φR a) (θR a) (φR b) (θR b) := by
    intro a b hab
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last => exact absurd rfl hab
      | cast b =>
        simp only [φR, θR, Fin.snoc_last, Fin.snoc_castSucc]
        exact (hR_TR_IR b).symm
    | cast a =>
      cases b using Fin.lastCases with
      | last =>
        simp only [φR, θR, Fin.snoc_last, Fin.snoc_castSucc]
        exact hR_TR_IR a
      | cast b =>
        simp only [φR, θR, Fin.snoc_castSucc]
        exact hR_TR a b (fun h ↦ hab (congrArg Fin.castSucc h))
  have hnaT : ∀ a b : Fin (nTR + 1), a ≠ b → AnglePairNonAliased ρ (φT a) (θT a) (φT b) (θT b) := by
    intro a b hab
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last => exact absurd rfl hab
      | cast b =>
        simp only [φT, θT, Fin.snoc_last, Fin.snoc_castSucc]
        exact (hT_TR_TI b).symm
    | cast a =>
      cases b using Fin.lastCases with
      | last =>
        simp only [φT, θT, Fin.snoc_last, Fin.snoc_castSucc]
        exact hT_TR_TI a
      | cast b =>
        simp only [φT, θT, Fin.snoc_castSucc]
        exact hT_TR a b (fun h ↦ hab (congrArg Fin.castSucc h))
  let U : ∀ k, Matrix (Fin (rH k) × Fin (rV k)) (Fin (nTR + 1)) ℂ := fun k ↦
    Matrix.of fun u i ↦ upaResponse (rH k) (rV k) ρ (φR i) (θR i) u
  let V : ∀ k, Matrix (Fin (tH k) × Fin (tV k)) (Fin (nTR + 1)) ℂ := fun k ↦
    Matrix.of fun v i ↦ upaResponse (tH k) (tV k) ρ (φT i) (θT i) v
  let D : Matrix (Fin (nTR + 1)) (Fin (nTR + 1)) ℂ :=
    Matrix.diagonal (activePathGains P_TR α_TI0 α_IR0)
  have hUgram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((U k)ᴴ * U k - 1)) l (nhds 0) :=
    tendsto_upaGram_sub_one φR θR hrPos hrTop hnaR
  have hVgram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((V k)ᴴ * V k - 1)) l (nhds 0) :=
    tendsto_upaGram_sub_one φT θT htPos htTop hnaT
  have hU_frob : ∀ k, frobeniusNormSq (U k) ≤ (nTR + 1 : ℝ) := fun k ↦ by
    rw [frobeniusNormSq_def, Finset.sum_comm]
    simp only [← vecNormSq_def]
    refine (Finset.sum_le_sum fun i _ ↦
      vecNormSq_upaResponse_le_one (rH k) (rV k) ρ (φR i) (θR i)).trans_eq ?_
    simp
  have hV_frob : ∀ k, frobeniusNormSq (V k) ≤ (nTR + 1 : ℝ) := fun k ↦ by
    rw [frobeniusNormSq_def, Finset.sum_comm]
    simp only [← vecNormSq_def]
    refine (Finset.sum_le_sum fun i _ ↦
      vecNormSq_upaResponse_le_one (tH k) (tV k) ρ (φT i) (θT i)).trans_eq ?_
    simp
  have hU_le_14 : ∀ᶠ k in l, frobeniusNormSq ((U k)ᴴ * U k - 1) ≤ 1 / 4 :=
    (hUgram.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))).mono fun k hk ↦ by
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg (frobeniusNormSq_nonneg _)] at hk
      exact hk.le
  have hV_le_14 : ∀ᶠ k in l, frobeniusNormSq ((V k)ᴴ * V k - 1) ≤ 1 / 4 :=
    (hVgram.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))).mono fun k hk ↦ by
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg (frobeniusNormSq_nonneg _)] at hk
      exact hk.le
  have hdiff_bound : ∀ k,
      frobeniusNormSq ((U k)ᴴ * U k - 1) ≤ 1 / 4 →
      frobeniusNormSq ((V k)ᴴ * V k - 1) ≤ 1 / 4 →
      ∃ (Qr : Matrix (Fin (rH k) × Fin (rV k)) (Fin (nTR + 1)) ℂ)
        (Qt : Matrix (Fin (tH k) × Fin (tV k)) (Fin (nTR + 1)) ℂ),
        IsSemiUnitary Qr ∧ IsSemiUnitary Qt ∧
        frobeniusNormSq (adjustedChannelLimit (rH k) (rV k) (tH k) (tV k) ρ P_TR α_TI0 α_IR0
          φrIR θrIR φtTI θtTI - Qr * D * Qtᴴ) ≤
          2 * (frobeniusNormSq D * (nTR + 1 : ℝ) *
            ((nTR + 1 : ℝ) * frobeniusNormSq ((U k)ᴴ * U k - 1))) +
          2 * (frobeniusNormSq D * (nTR + 1 : ℝ) *
            ((nTR + 1 : ℝ) * frobeniusNormSq ((V k)ᴴ * V k - 1))) := by
    intro k hkU hkV
    obtain ⟨Qr, hQr, hQr_err⟩ := exists_isSemiUnitary_frobenius_close_of_gram_close (U k) hkU
    obtain ⟨Qt, hQt, hQt_err⟩ := exists_isSemiUnitary_frobenius_close_of_gram_close (V k) hkV
    refine ⟨Qr, Qt, hQr, hQt, ?_⟩
    have hlim_eq : adjustedChannelLimit (rH k) (rV k) (tH k) (tV k) ρ P_TR α_TI0 α_IR0
        φrIR θrIR φtTI θtTI = U k * D * (V k)ᴴ := by
      rw [adjustedChannelLimit_eq_mul_diagonal_mul_conjTranspose]
      congr 2
      · congr 1
        ext u i
        cases i using Fin.lastCases with
        | last => simp [φR, θR]
        | cast s => simp [φR, θR]
      · congr 1; ext v i
        cases i using Fin.lastCases with
        | last => simp [φT, θT]
        | cast s => simp [φT, θT]
    have hQr_frob : frobeniusNormSq Qr = (nTR + 1 : ℝ) := by
      apply Complex.ofReal_injective
      rw [frobeniusNormSq_eq_trace_conjTranspose_mul, (isSemiUnitary_iff Qr).mp hQr]
      simp
    have hVerr_conj : frobeniusNormSq ((V k)ᴴ - Qtᴴ) = frobeniusNormSq (V k - Qt) := by
      rw [← Matrix.conjTranspose_sub]
      apply Complex.ofReal_injective
      rw [frobeniusNormSq_eq_trace_mul_conjTranspose, frobeniusNormSq_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have hVf : frobeniusNormSq (V k)ᴴ = frobeniusNormSq (V k) := by
      apply Complex.ofReal_injective
      rw [frobeniusNormSq_eq_trace_mul_conjTranspose,
        frobeniusNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hsplit : U k * D * (V k)ᴴ - Qr * D * Qtᴴ =
        (U k - Qr) * (D * (V k)ᴴ) + Qr * D * ((V k)ᴴ - Qtᴴ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [hlim_eq, hsplit]
    refine (frobeniusNormSq_add_le _ _).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h1 : frobeniusNormSq (U k - Qr) ≤
          (nTR + 1 : ℝ) * frobeniusNormSq ((U k)ᴴ * U k - 1) :=
        hQr_err.trans (mul_le_mul_of_nonneg_right (hU_frob k) (frobeniusNormSq_nonneg _))
      have h2 : frobeniusNormSq (D * (V k)ᴴ) ≤ frobeniusNormSq D * (nTR + 1 : ℝ) :=
        (frobeniusNormSq_mul_le D (V k)ᴴ).trans
          (mul_le_mul_of_nonneg_left (hVf ▸ hV_frob k) (frobeniusNormSq_nonneg D))
      exact (frobeniusNormSq_mul_le _ _).trans
        ((mul_le_mul h1 h2 (frobeniusNormSq_nonneg _)
          (mul_nonneg (by positivity) (frobeniusNormSq_nonneg _))).trans_eq (by ring))
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h1 : frobeniusNormSq (Qr * D) ≤ (nTR + 1 : ℝ) * frobeniusNormSq D :=
        (frobeniusNormSq_mul_le Qr D).trans
          (mul_le_mul_of_nonneg_right hQr_frob.le (frobeniusNormSq_nonneg D))
      have h2 : frobeniusNormSq ((V k)ᴴ - Qtᴴ) ≤
          (nTR + 1 : ℝ) * frobeniusNormSq ((V k)ᴴ * V k - 1) := by
        rw [hVerr_conj]
        exact hQt_err.trans (mul_le_mul_of_nonneg_right (hV_frob k) (frobeniusNormSq_nonneg _))
      exact (frobeniusNormSq_mul_le _ _).trans
        ((mul_le_mul h1 h2 (frobeniusNormSq_nonneg _)
          (mul_nonneg (by positivity) (frobeniusNormSq_nonneg D))).trans_eq (by ring))
  have hdiff_zero : Filter.Tendsto (fun k ↦
      Real.sqrt (2 * (frobeniusNormSq D * (nTR + 1 : ℝ) *
        ((nTR + 1 : ℝ) * frobeniusNormSq ((U k)ᴴ * U k - 1))) +
        2 * (frobeniusNormSq D * (nTR + 1 : ℝ) *
          ((nTR + 1 : ℝ) * frobeniusNormSq ((V k)ᴴ * V k - 1))))) l (nhds 0) := by
    have h1 := ((hUgram.const_mul (nTR + 1 : ℝ)).const_mul
      (frobeniusNormSq D * (nTR + 1 : ℝ))).const_mul 2
    have h2 := ((hVgram.const_mul (nTR + 1 : ℝ)).const_mul
      (frobeniusNormSq D * (nTR + 1 : ℝ))).const_mul 2
    have hadd := h1.add h2
    simp only [mul_zero, add_zero] at hadd
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hadd
  let π' : Fin (Fintype.card (Fin (nTR + 1))) ≃ Fin (nTR + 1) :=
    (finCongr (Fintype.card_fin (nTR + 1))).trans π
  have hπ' : Antitone (fun ℓ ↦ ‖activePathGains P_TR α_TI0 α_IR0 (π' ℓ)‖) :=
    fun a b hab ↦ hπ (Fin.mk_le_mk.mpr hab)
  refine ⟨fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiff_zero
    filter_upwards [hU_le_14, hV_le_14] with k hkU hkV
    obtain ⟨Qr, Qt, hQr, hQt, hbound⟩ := hdiff_bound k hkU hkV
    have hsv_exact := (singularValueOf_semiUnitary_mul_diagonal_mul_conjTranspose
      hQr hQt (activePathGains P_TR α_TI0 α_IR0) π' hπ').1 ℓ
      (by simpa only [Fintype.card_fin] using hℓ)
    have hπ_eq : π' ⟨ℓ, by simpa only [Fintype.card_fin] using hℓ⟩ = π ⟨ℓ, hℓ⟩ := rfl
    rw [Real.norm_eq_abs, ← hπ_eq, ← hsv_exact]
    exact (abs_singularValueOf_sub_le_sqrt_frobeniusNormSq _ _ ℓ).trans (Real.sqrt_le_sqrt hbound)
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiff_zero
    filter_upwards [hU_le_14, hV_le_14] with k hkU hkV
    obtain ⟨Qr, Qt, hQr, hQt, hbound⟩ := hdiff_bound k hkU hkV
    have hsv_exact := (singularValueOf_semiUnitary_mul_diagonal_mul_conjTranspose
      hQr hQt (activePathGains P_TR α_TI0 α_IR0) π' hπ').2 ℓ
      (by simpa only [Fintype.card_fin] using hℓ)
    rw [sub_zero, Real.norm_eq_abs]
    calc |singularValueOf (adjustedChannelLimit (rH k) (rV k) (tH k) (tV k) ρ P_TR
          α_TI0 α_IR0 φrIR θrIR φtTI θtTI) ℓ|
        = |singularValueOf (adjustedChannelLimit (rH k) (rV k) (tH k) (tV k) ρ P_TR
            α_TI0 α_IR0 φrIR θrIR φtTI θtTI) ℓ - singularValueOf (Qr * D * Qtᴴ) ℓ| := by
          rw [show D = Matrix.diagonal (activePathGains P_TR α_TI0 α_IR0) from rfl, hsv_exact,
            sub_zero]
      _ ≤ _ := (abs_singularValueOf_sub_le_sqrt_frobeniusNormSq _ _ ℓ).trans
          (Real.sqrt_le_sqrt hbound)

/-- Every singular value `σ_ℓ(H_tot⋆)` of the IRS-adjusted total channel converges to
`‖activePathGains (π ℓ)‖` (for `ℓ < nTR + 1`) and `0` (for `nTR + 1 ≤ ℓ`) as
`N_r, M, N_t → ∞`. -/
theorem tendsto_singularValueOf_adjustedTotalChannel {ι : Type*} {l : Filter ι}
    {nTR nIR nTI : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (hNonAlias : ∀ (m : Fin nIR) (p : Fin nTI), (m, p) ≠ (⟨0, hnIR⟩, ⟨0, hnTI⟩) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)
        (diffFreqF P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩)
        (diffFreqG P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩))
    (hR_TR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azR s₁) (P_TR.elR s₁) (P_TR.azR s₂) (P_TR.elR s₂))
    (hR_TR_IR : ∀ s : Fin nTR,
      AnglePairNonAliased ρ (P_TR.azR s) (P_TR.elR s)
        (P_IR.azR ⟨0, hnIR⟩) (P_IR.elR ⟨0, hnIR⟩))
    (hT_TR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azT s₁) (P_TR.elT s₁) (P_TR.azT s₂) (P_TR.elT s₂))
    (hT_TR_TI : ∀ s : Fin nTR,
      AnglePairNonAliased ρ (P_TR.azT s) (P_TR.elT s)
        (P_TI.azT ⟨0, hnTI⟩) (P_TI.elT ⟨0, hnTI⟩))
    (π : Fin (nTR + 1) ≃ Fin (nTR + 1))
    (hπ : Antitone (fun ℓ ↦
      ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π ℓ)‖)) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    let H_tot_star := fun k ↦ totalChannel
      (svChannel (rH k) (rV k) (tH k) (tV k) ρ P_TR)
      (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)
      (proposedIrsMatrix (mH k) (mV k) ρ
        (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀))
      (svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI)
    (∀ ℓ : ℕ, (hℓ : ℓ < nTR + 1) → Filter.Tendsto (fun k ↦ singularValueOf (H_tot_star k) ℓ) l
      (nhds ‖activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀) (π ⟨ℓ, hℓ⟩)‖)) ∧
    (∀ ℓ : ℕ, nTR + 1 ≤ ℓ →
      Filter.Tendsto (fun k ↦ singularValueOf (H_tot_star k) ℓ) l (nhds 0)) := by
  intro m₀ j₀ H_tot_star
  have hchan := tendsto_frobeniusNormSq_adjustedTotalChannel_sub (rH := rH) (rV := rV)
    (tH := tH) (tV := tV) (P_TR := P_TR) hmPos hmTop hnIR hnTI hNonAlias
  have hchan' : Filter.Tendsto (fun k ↦ frobeniusNormSq (H_tot_star k -
      adjustedChannelLimit (rH k) (rV k) (tH k) (tV k) ρ P_TR (P_TI.gain j₀) (P_IR.gain m₀)
        (P_IR.azR m₀) (P_IR.elR m₀) (P_TI.azT j₀) (P_TI.elT j₀))) l (nhds 0) := by
    dsimp only [H_tot_star, adjustedChannelLimit]
    exact hchan
  have hsqrt : Filter.Tendsto (fun k ↦
      Real.sqrt (frobeniusNormSq (H_tot_star k -
        adjustedChannelLimit (rH k) (rV k) (tH k) (tV k) ρ P_TR (P_TI.gain j₀) (P_IR.gain m₀)
          (P_IR.azR m₀) (P_IR.elR m₀) (P_TI.azT j₀) (P_TI.elT j₀)))) l (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hchan'
  have hlim := tendsto_singularValueOf_adjustedChannelLimit P_TR (P_TI.gain j₀) (P_IR.gain m₀)
    (P_IR.azR m₀) (P_IR.elR m₀) (P_TI.azT j₀) (P_TI.elT j₀)
    hrPos htPos hrTop htTop hR_TR hR_TR_IR hT_TR hT_TR_TI π hπ
  refine ⟨fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · have hsub : Filter.Tendsto (fun k ↦ singularValueOf (H_tot_star k) ℓ -
        singularValueOf (adjustedChannelLimit (rH k) (rV k) (tH k) (tV k) ρ P_TR
          (P_TI.gain j₀) (P_IR.gain m₀)
          (P_IR.azR m₀) (P_IR.elR m₀) (P_TI.azT j₀) (P_TI.elT j₀)) ℓ) l (nhds 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) hsqrt
      rw [Real.norm_eq_abs]
      exact abs_singularValueOf_sub_le_sqrt_frobeniusNormSq (H_tot_star k)
        (adjustedChannelLimit (rH k) (rV k) (tH k) (tV k) ρ P_TR (P_TI.gain j₀) (P_IR.gain m₀)
          (P_IR.azR m₀) (P_IR.elR m₀) (P_TI.azT j₀) (P_TI.elT j₀)) ℓ
    have hadd := (hlim.1 ℓ hℓ).add hsub
    rw [add_zero] at hadd
    exact hadd.congr fun k ↦ by ring
  · have hsub : Filter.Tendsto (fun k ↦ singularValueOf (H_tot_star k) ℓ -
        singularValueOf (adjustedChannelLimit (rH k) (rV k) (tH k) (tV k) ρ P_TR
          (P_TI.gain j₀) (P_IR.gain m₀)
          (P_IR.azR m₀) (P_IR.elR m₀) (P_TI.azT j₀) (P_TI.elT j₀)) ℓ) l (nhds 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) hsqrt
      rw [Real.norm_eq_abs]
      exact abs_singularValueOf_sub_le_sqrt_frobeniusNormSq (H_tot_star k)
        (adjustedChannelLimit (rH k) (rV k) (tH k) (tV k) ρ P_TR (P_TI.gain j₀) (P_IR.gain m₀)
          (P_IR.azR m₀) (P_IR.elR m₀) (P_TI.azT j₀) (P_TI.elT j₀)) ℓ
    have hadd := (hlim.2 ℓ hℓ).add hsub
    rw [add_zero] at hadd
    exact hadd.congr fun k ↦ by ring

/-- Asymptotic convergence of `R_max(H_tot⋆)` to the waterfilling capacity of the ideal
`(N_path^TR + 1)` active-path diagonal channel as `N_r, M, N_t → ∞`. -/
theorem tendsto_maxSpectralEfficiency_adjustedTotalChannel {ι : Type*} {l : Filter ι}
    {nTR nIR nTI : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    {Ns : ℕ} {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx)
    (hrNs : ∀ᶠ k in l, Ns ≤ rH k * rV k)
    (htNs : ∀ᶠ k in l, Ns ≤ tH k * tV k)
    (hNonAlias : ∀ (m : Fin nIR) (p : Fin nTI), (m, p) ≠ (⟨0, hnIR⟩, ⟨0, hnTI⟩) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)
        (diffFreqF P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩)
        (diffFreqG P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩))
    (hR_TR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azR s₁) (P_TR.elR s₁) (P_TR.azR s₂) (P_TR.elR s₂))
    (hR_TR_IR : ∀ s : Fin nTR,
      AnglePairNonAliased ρ (P_TR.azR s) (P_TR.elR s)
        (P_IR.azR ⟨0, hnIR⟩) (P_IR.elR ⟨0, hnIR⟩))
    (hT_TR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azT s₁) (P_TR.elT s₁) (P_TR.azT s₂) (P_TR.elT s₂))
    (hT_TR_TI : ∀ s : Fin nTR,
      AnglePairNonAliased ρ (P_TR.azT s) (P_TR.elT s)
        (P_TI.azT ⟨0, hnTI⟩) (P_TI.elT ⟨0, hnTI⟩)) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    let H_tot_star := fun k ↦ totalChannel
      (svChannel (rH k) (rV k) (tH k) (tV k) ρ P_TR)
      (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)
      (proposedIrsMatrix (mH k) (mV k) ρ
        (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀))
      (svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI)
    let D_ideal : Matrix (Fin (max Ns (nTR + 1))) (Fin (max Ns (nTR + 1))) ℂ :=
      Matrix.diagonal (fun ℓ ↦ if h : (ℓ : ℕ) < nTR + 1 then
        activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀) ⟨ℓ, h⟩ else 0)
    Filter.Tendsto (fun k ↦ maxSpectralEfficiency σSq Ptx Ns (H_tot_star k)) l
      (nhds (maxSpectralEfficiency σSq Ptx Ns D_ideal)) := by
  classical
  intro m₀ j₀ H_tot_star D_ideal
  obtain ⟨π_raw, hπ_raw⟩ := exists_antitone_perm
    (fun i ↦ ‖activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀) i‖)
  let π : Fin (nTR + 1) ≃ Fin (nTR + 1) :=
    (finCongr (Fintype.card_fin (nTR + 1))).symm.trans π_raw
  have hπ : Antitone (fun ℓ ↦ ‖activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀) (π ℓ)‖) :=
    fun a b hab ↦ hπ_raw (Fin.mk_le_mk.mpr hab)
  have hsv := tendsto_singularValueOf_adjustedTotalChannel hrPos hmPos htPos hrTop hmTop htTop
    hnIR hnTI hNonAlias hR_TR hR_TR_IR hT_TR hT_TR_TI π hπ
  let nDim := max Ns (nTR + 1)
  let σ_act : Fin nDim ≃ Fin nDim :=
    { toFun := fun i ↦ if h : (i : ℕ) < nTR + 1 then ⟨(π ⟨i, h⟩ : ℕ), by omega⟩ else i
      invFun := fun i ↦ if h : (i : ℕ) < nTR + 1 then ⟨(π.symm ⟨i, h⟩ : ℕ), by omega⟩ else i
      left_inv := fun i ↦ by
        by_cases h : (i : ℕ) < nTR + 1
        · have hlt : (π ⟨i, h⟩ : ℕ) < nTR + 1 := (π ⟨i, h⟩).isLt
          simp [h, hlt]
        · simp [h]
      right_inv := fun i ↦ by
        by_cases h : (i : ℕ) < nTR + 1
        · have hlt : (π.symm ⟨i, h⟩ : ℕ) < nTR + 1 := (π.symm ⟨i, h⟩).isLt
          simp [h, hlt]
        · simp [h] }
  have hσ_val_lt : ∀ {x : Fin nDim} (hx : (x : ℕ) < nTR + 1),
      σ_act x = ⟨(π ⟨x, hx⟩ : ℕ), by omega⟩ := fun hx ↦ by
    simp only [σ_act, Equiv.coe_fn_mk, hx, ↓reduceDIte]
  have hσ_val_ge : ∀ {x : Fin nDim} (hx : ¬ (x : ℕ) < nTR + 1),
      σ_act x = x := fun hx ↦ by simp only [σ_act, Equiv.coe_fn_mk, hx, ↓reduceDIte]
  have hσ_anti : Antitone (fun ℓ : Fin nDim ↦
      ‖(if h : (σ_act ℓ : ℕ) < nTR + 1 then
        activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀) ⟨σ_act ℓ, h⟩ else 0)‖) := by
    intro a b hab
    dsimp only
    by_cases ha : (a : ℕ) < nTR + 1
    · by_cases hb : (b : ℕ) < nTR + 1
      · have ha' : (σ_act a : ℕ) < nTR + 1 := by rw [hσ_val_lt ha]; exact (π ⟨a, ha⟩).isLt
        have hb' : (σ_act b : ℕ) < nTR + 1 := by rw [hσ_val_lt hb]; exact (π ⟨b, hb⟩).isLt
        simp only [ha', hb', ↓reduceDIte]
        have hidx_a : (⟨(σ_act a : ℕ), ha'⟩ : Fin (nTR + 1)) = π ⟨a, ha⟩ := by
          ext; change (σ_act a : ℕ) = (π ⟨a, ha⟩ : ℕ); rw [hσ_val_lt ha]
        have hidx_b : (⟨(σ_act b : ℕ), hb'⟩ : Fin (nTR + 1)) = π ⟨b, hb⟩ := by
          ext; change (σ_act b : ℕ) = (π ⟨b, hb⟩ : ℕ); rw [hσ_val_lt hb]
        rw [hidx_a, hidx_b]
        exact hπ (Fin.mk_le_mk.mpr hab)
      · have ha' : (σ_act a : ℕ) < nTR + 1 := by rw [hσ_val_lt ha]; exact (π ⟨a, ha⟩).isLt
        have hb' : ¬ (σ_act b : ℕ) < nTR + 1 := by rw [hσ_val_ge hb]; exact hb
        simp only [ha', hb', ↓reduceDIte, norm_zero]
        exact norm_nonneg _
    · have hb : ¬ (b : ℕ) < nTR + 1 := by omega
      have ha' : ¬ (σ_act a : ℕ) < nTR + 1 := by rw [hσ_val_ge ha]; exact ha
      have hb' : ¬ (σ_act b : ℕ) < nTR + 1 := by rw [hσ_val_ge hb]; exact hb
      simp only [ha', hb', ↓reduceDIte, le_rfl]
  have hD_sv : ∀ ℓ : Fin Ns,
      singularValueOf D_ideal ℓ =
        if h : (ℓ : ℕ) < nTR + 1 then
          ‖activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀) (π ⟨ℓ, h⟩)‖ else 0 := by
    intro ℓ
    let ℓ' : Fin nDim := ⟨ℓ, by omega⟩
    rw [singularValueOf_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    have hdiag := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin nDim) ℂ)
      (fun i : Fin nDim ↦ if h : (i : ℕ) < nTR + 1 then
        activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀) ⟨i, h⟩ else 0) σ_act hσ_anti ℓ'
    change _ = if h : (ℓ : ℕ) < nTR + 1 then
      ‖activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀) (π ⟨ℓ, h⟩)‖ else 0
    dsimp only [D_ideal]
    rw [hdiag]
    by_cases h : (ℓ : ℕ) < nTR + 1
    · have hℓ' : (ℓ' : ℕ) < nTR + 1 := h
      have hlt : (σ_act ℓ' : ℕ) < nTR + 1 := by rw [hσ_val_lt hℓ']; exact (π ⟨ℓ', hℓ'⟩).isLt
      simp only [hlt, h, ↓reduceDIte]
      congr 2; apply Fin.ext; change (σ_act ℓ' : ℕ) = (π ⟨ℓ, h⟩ : ℕ); rw [hσ_val_lt hℓ']
    · have hℓ' : ¬ (ℓ' : ℕ) < nTR + 1 := h
      have hge : ¬ (σ_act ℓ' : ℕ) < nTR + 1 := by rw [hσ_val_ge hℓ']; exact hℓ'
      simp only [hge, h, ↓reduceDIte, norm_zero]
  have hsq_sum : Filter.Tendsto (fun k ↦
      (Ptx / (σSq * Real.log 2)) * ∑ ℓ : Fin Ns,
        |(singularValueOf (H_tot_star k) ℓ) ^ 2 - (singularValueOf D_ideal ℓ) ^ 2|) l (nhds 0) := by
    have hsum := tendsto_sum_zero (Finset.univ : Finset (Fin Ns))
      (fun ℓ k ↦ |(singularValueOf (H_tot_star k) ℓ) ^ 2 - (singularValueOf D_ideal ℓ) ^ 2|)
      fun ℓ _ ↦ by
        rw [hD_sv ℓ]
        by_cases h : (ℓ : ℕ) < nTR + 1
        · simp only [h, ↓reduceDIte]
          have hlim' := (hsv.1 ℓ h).pow 2
          have ht := (hlim'.sub (tendsto_const_nhds (x :=
            ‖activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀) (π ⟨ℓ, h⟩)‖ ^ 2))).abs
          rw [sub_self, abs_zero] at ht
          exact ht
        · simp only [h, ↓reduceDIte]
          have hlim' := ((hsv.2 ℓ (not_lt.mp h)).pow 2).abs
          rw [zero_pow two_ne_zero, abs_zero] at hlim'
          exact hlim'.congr fun k ↦ by rw [zero_pow two_ne_zero, sub_zero]
    have hmul := hsum.const_mul (Ptx / (σSq * Real.log 2))
    rw [mul_zero] at hmul
    exact hmul
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsq_sum
  filter_upwards [hrNs, htNs] with k hrk htk
  have hc1 : Ns ≤ Fintype.card (Fin (rH k) × Fin (rV k)) := by simp [hrk]
  have hc2 : Ns ≤ Fintype.card (Fin (tH k) × Fin (tV k)) := by simp [htk]
  have hc3 : Ns ≤ Fintype.card (Fin nDim) := by simp [nDim]
  exact abs_maxSpectralEfficiency_sub_le hσ hP hc1 hc2 hc3 hc3 (H_tot_star k) D_ideal

end Papers.arxiv_2105_13647

end
