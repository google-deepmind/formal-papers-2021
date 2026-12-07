module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Kang, Changsheng You, Rui Zhang,
   "IRS-Aided Wireless Relaying: Optimal Deployment and Capacity Scaling", arXiv:2105.08495
   (v1), https://arxiv.org/abs/2105.08495, DOI: https://doi.org/10.1109/LWC.2021.3123075.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08495.GeneralRelayModel
public import Papers.arxiv_2105_08495.MultiIrsBeamforming
public import Papers.arxiv_2105_08495.MultiIrsBounds

/-!
# Generalized Multi-IRS Channels, Hop Bounds, and Capacity Lemmas 1–2

This module generalizes the multi-IRS effective channels, hop rates, DF relay capacity, and
non-asymptotic capacity bounds (Lemmas 1–2) of Zhenyu Kang, Changsheng You, and Rui Zhang,
*IRS-Aided Wireless Relaying: Optimal Deployment and Capacity Scaling*, `arXiv:2105.08495v2`
(`you_WCL.tex`), to arbitrary unequal transmit powers
$(P_{\mathrm{S}}, P_{\mathrm{R}})$ and intermediate relay locations $x_{\mathrm{R}} \in (0, 2L)$
(Footnote 2, `you_WCL.tex:350`).

## Main declarations

* `Papers.arxiv_2105_08495.genMultiIrsChannelSR`,
  `Papers.arxiv_2105_08495.genMultiIrsChannelRD`,
  `Papers.arxiv_2105_08495.genMultiIrsRateSR`,
  `Papers.arxiv_2105_08495.genMultiIrsRateRD`,
  `Papers.arxiv_2105_08495.genMultiIrsCapacity`,
  `Papers.arxiv_2105_08495.genMultiIrsCapacity_toGeneral`: generalized multi-IRS channels,
  hop rates, end-to-end DF capacity, and specialization check to symmetric `multiIrsCapacity`.
* `Papers.arxiv_2105_08495.genMultiIrsDoubleGain`,
  `Papers.arxiv_2105_08495.genMultiIrsHopLowGain`,
  `Papers.arxiv_2105_08495.genMultiIrsCapacityLow`,
  `Papers.arxiv_2105_08495.genMultiIrsHopUppGain`,
  `Papers.arxiv_2105_08495.genMultiIrsCapacityUpp`: closed-form generalized amplitude and
  capacity bounds for arbitrary $(P_{\mathrm{S}}, P_{\mathrm{R}})$, $x_{\mathrm{R}} \in (0, 2L)$,
  and $(M_1, M_2, M_3)$.
* `Papers.arxiv_2105_08495.norm_genMultiIrsChannelSR_coop_ge`,
  `Papers.arxiv_2105_08495.norm_genMultiIrsChannelRD_coop_ge`,
  `Papers.arxiv_2105_08495.norm_genMultiIrsChannelSR_le_upp`,
  `Papers.arxiv_2105_08495.norm_genMultiIrsChannelRD_le_upp`,
  `Papers.arxiv_2105_08495.bddAbove_genMultiIrsRateSR`,
  `Papers.arxiv_2105_08495.bddAbove_genMultiIrsRateRD`,
  `Papers.arxiv_2105_08495.genLemma1_multiIrs_capacity_ge_low`,
  `Papers.arxiv_2105_08495.genLemma2_multiIrs_capacity_le_upp`: generalized non-asymptotic
  capacity lower and upper bounds (`C_low^(M) ≤ C^(M) ≤ C_upp^(M)`).

## Source correspondence

Formalizes the multi-IRS channel model and capacity bounds (Sections II & IV, Lemmas 1–2) under
the unequal-power and intermediate-relay extension of Footnote 2 (`you_WCL.tex:350`).

## Formalization notes

Uses repaired cooperative passive phase alignment and physical hop distances (see
`README.md#formalization-notes`).
-/

public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2105_08495

/-! ### Private Algebraic and Normalization Helpers -/

private lemma rpow_half_mul_m {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_three_halves_m {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_add' hx (by norm_num), ← Real.rpow_add' hx (by norm_num)]; norm_num

private lemma half_min_two_mul_m (u v : ℝ) : (1 / 2 : ℝ) * min (2 * u) (2 * v) = min u v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; ring
  · rw [min_eq_right h, min_eq_right (by linarith)]; ring

private lemma two_mul_halfLog2Rate_m (x : ℝ) :
    2 * InformationTheory.halfLog2Rate x = Real.logb 2 (1 + x) := by
  rw [InformationTheory.halfLog2Rate_def]; ring

private lemma halfLog2Rate_mono_sq_m {γ x y : ℝ} (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    InformationTheory.halfLog2Rate (γ * x ^ 2) ≤ InformationTheory.halfLog2Rate (γ * y ^ 2) :=
  InformationTheory.halfLog2Rate_mono
    (by linarith [mul_nonneg hγ (sq_nonneg x)])
    (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hxy) hγ)

private lemma norm_balancedPhaseFactor_m (z : ℂ) :
    ‖((Real.sqrt ‖z‖ : ℝ) : ℂ) *
        Complex.exp (((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I)‖ =
      ‖z‖ ^ (1 / 2 : ℝ) := by
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]

private lemma doubleReflect_prod_gen (p : GeneralChannelParams) (M₁ M₂ : ℕ)
    {hA hB d₁₂ : ℝ} (hhA : 0 ≤ hA) (hhB : 0 ≤ hB) (hd₁₂ : 0 ≤ d₁₂) :
    (M₁ : ℝ) * (M₂ : ℝ) *
        (p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ) *
          (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ)) *
        ((p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
          (p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ))) =
      (M₁ : ℝ) * (M₂ : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
        ((hB * hA * d₁₂) ^ (p.base.pathLossExp / 2 : ℝ)) := by
  have hd : 0 ≤ p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ) :=
    div_nonneg (Real.rpow_nonneg p.base.refGain_pos.le _) (Real.rpow_nonneg hd₁₂ _)
  have hmid :
      (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
        (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) =
      p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ) :=
    rpow_half_mul_m hd
  have hnum : p.base.refGain ^ (1 / 2 : ℝ) * p.base.refGain ^ (1 / 2 : ℝ) *
      p.base.refGain ^ (1 / 2 : ℝ) = p.base.refGain ^ (3 / 2 : ℝ) :=
    rpow_three_halves_m p.base.refGain_pos.le
  have hden : hB ^ (p.base.pathLossExp / 2 : ℝ) * d₁₂ ^ (p.base.pathLossExp / 2 : ℝ) *
      hA ^ (p.base.pathLossExp / 2 : ℝ) =
      (hB * hA * d₁₂) ^ (p.base.pathLossExp / 2 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg hhB hhA) hd₁₂, Real.mul_rpow hhB hhA]; ring
  calc (M₁ : ℝ) * (M₂ : ℝ) *
        (p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ) *
          (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ)) *
        ((p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
          (p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ)))
      = (M₁ : ℝ) * (M₂ : ℝ) *
          (p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ)) *
          ((p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
            (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ)) *
          (p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ)) := by ring
    _ = (M₁ : ℝ) * (M₂ : ℝ) *
          (p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ)) *
          (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) *
          (p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ)) := by rw [hmid]
    _ = (M₁ : ℝ) * (M₂ : ℝ) *
          (p.base.refGain ^ (1 / 2 : ℝ) * p.base.refGain ^ (1 / 2 : ℝ) *
            p.base.refGain ^ (1 / 2 : ℝ)) /
          (hB ^ (p.base.pathLossExp / 2 : ℝ) * d₁₂ ^ (p.base.pathLossExp / 2 : ℝ) *
            hA ^ (p.base.pathLossExp / 2 : ℝ)) := by ring
    _ = (M₁ : ℝ) * (M₂ : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
          ((hB * hA * d₁₂) ^ (p.base.pathLossExp / 2 : ℝ)) := by rw [hnum, hden]

theorem bddAbove_logb_rate_m {α : Type*} (f : α → ℝ) (S : Set α) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x ∈ S, f x ≤ Real.logb 2 (1 + M)) : BddAbove (f '' S) := by
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine (hf x hx).trans ?_
  rw [Real.logb]
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this; exact this
  have hlog : Real.log (1 + M) ≤ M := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + M); linarith
  calc Real.log (1 + M) / Real.log 2 ≤ M / (1 / 2 : ℝ) := div_le_div₀ hM hlog (by norm_num) hln2
    _ = 2 * M := by ring

/-! ### 1. Generalized Multi-IRS Channels, Hop Rates, and Capacity -/

section GenMultiChannels

/-- Effective SISO channel on the `S → R` hop under general intermediate relay placement
`g : GeneralRelayGeometry`. -/
noncomputable def genMultiIrsChannelSR (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) : ℂ :=
  scalarLosGain p.base (genSourcePos g) (genRelayPos g) +
    InformationTheory.doubleReflectChannel
      (fun j ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genRelayPos g)
        ang.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
      (losLinkMatrix p.base (genSourceIrsPos g) (genRelayIrsPos g) ang.angI₁I₂ s₂ s₁)
      (fun i ↦ losLinkMatrix p.base (genSourcePos g) (genSourceIrsPos g)
        ang.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
      Φ₁ Φ₂ +
    InformationTheory.singleReflectChannel 0
      (fun i ↦ star (losLinkMatrix p.base (genSourceIrsPos g) (genRelayPos g)
        ang.angI₁R UpaPartition.single s₁ (⟨0, by simp⟩, ⟨0, by simp⟩) i))
      (fun i ↦ losLinkMatrix p.base (genSourcePos g) (genSourceIrsPos g)
        ang.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
      Φ₁ +
    InformationTheory.singleReflectChannel 0
      (fun j ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genRelayPos g)
        ang.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
      (fun j ↦ losLinkMatrix p.base (genSourcePos g) (genRelayIrsPos g)
        ang.angSI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
      Φ₂

theorem genMultiIrsChannelSR_def (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) :
    genMultiIrsChannelSR g p s₁ s₂ ang Φ₁ Φ₂ =
      scalarLosGain p.base (genSourcePos g) (genRelayPos g) +
        InformationTheory.doubleReflectChannel
          (fun j ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genRelayPos g)
            ang.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
          (losLinkMatrix p.base (genSourceIrsPos g) (genRelayIrsPos g) ang.angI₁I₂ s₂ s₁)
          (fun i ↦ losLinkMatrix p.base (genSourcePos g) (genSourceIrsPos g)
            ang.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
          Φ₁ Φ₂ +
        InformationTheory.singleReflectChannel 0
          (fun i ↦ star (losLinkMatrix p.base (genSourceIrsPos g) (genRelayPos g)
            ang.angI₁R UpaPartition.single s₁ (⟨0, by simp⟩, ⟨0, by simp⟩) i))
          (fun i ↦ losLinkMatrix p.base (genSourcePos g) (genSourceIrsPos g)
            ang.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
          Φ₁ +
        InformationTheory.singleReflectChannel 0
          (fun j ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genRelayPos g)
            ang.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
          (fun j ↦ losLinkMatrix p.base (genSourcePos g) (genRelayIrsPos g)
            ang.angSI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
          Φ₂ := by rfl

/-- Effective SISO channel on the `R → D` hop under general intermediate relay placement
`g : GeneralRelayGeometry`. -/
noncomputable def genMultiIrsChannelRD (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ)
    (Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ) : ℂ :=
  scalarLosGain p.base (genRelayPos g) (genDestPos g) +
    InformationTheory.doubleReflectChannel
      (fun k ↦ star (losLinkMatrix p.base (genDestIrsPos g) (genDestPos g)
        ang.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
      (losLinkMatrix p.base (genRelayIrsPos g) (genDestIrsPos g) ang.angI₂I₃ s₃ s₂)
      (fun j ↦ losLinkMatrix p.base (genRelayPos g) (genRelayIrsPos g)
        ang.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
      Φ₂ Φ₃ +
    InformationTheory.singleReflectChannel 0
      (fun j ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genDestPos g)
        ang.angI₂D UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
      (fun j ↦ losLinkMatrix p.base (genRelayPos g) (genRelayIrsPos g)
        ang.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
      Φ₂ +
    InformationTheory.singleReflectChannel 0
      (fun k ↦ star (losLinkMatrix p.base (genDestIrsPos g) (genDestPos g)
        ang.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
      (fun k ↦ losLinkMatrix p.base (genRelayPos g) (genDestIrsPos g)
        ang.angRI₃ s₃ UpaPartition.single k (⟨0, by simp⟩, ⟨0, by simp⟩))
      Φ₃

theorem genMultiIrsChannelRD_def (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ)
    (Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ) :
    genMultiIrsChannelRD g p s₂ s₃ ang Φ₂ Φ₃ =
      scalarLosGain p.base (genRelayPos g) (genDestPos g) +
        InformationTheory.doubleReflectChannel
          (fun k ↦ star (losLinkMatrix p.base (genDestIrsPos g) (genDestPos g)
            ang.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
          (losLinkMatrix p.base (genRelayIrsPos g) (genDestIrsPos g) ang.angI₂I₃ s₃ s₂)
          (fun j ↦ losLinkMatrix p.base (genRelayPos g) (genRelayIrsPos g)
            ang.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
          Φ₂ Φ₃ +
        InformationTheory.singleReflectChannel 0
          (fun j ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genDestPos g)
            ang.angI₂D UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
          (fun j ↦ losLinkMatrix p.base (genRelayPos g) (genRelayIrsPos g)
            ang.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
          Φ₂ +
        InformationTheory.singleReflectChannel 0
          (fun k ↦ star (losLinkMatrix p.base (genDestIrsPos g) (genDestPos g)
            ang.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
          (fun k ↦ losLinkMatrix p.base (genRelayPos g) (genDestIrsPos g)
            ang.angRI₃ s₃ UpaPartition.single k (⟨0, by simp⟩, ⟨0, by simp⟩))
          Φ₃ := by rfl

/-- `S → R` hop achievable rate under generalized geometry and source transmit power `P_S`. -/
noncomputable def genMultiIrsRateSR (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) : ℝ :=
  Real.logb 2 (1 + snrRatioS p * ‖genMultiIrsChannelSR g p s₁ s₂ ang Φ₁ Φ₂‖ ^ 2)

theorem genMultiIrsRateSR_def (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) :
    genMultiIrsRateSR g p s₁ s₂ ang Φ₁ Φ₂ =
      Real.logb 2 (1 + snrRatioS p * ‖genMultiIrsChannelSR g p s₁ s₂ ang Φ₁ Φ₂‖ ^ 2) := by rfl

/-- `R → D` hop achievable rate under generalized geometry and relay transmit power `P_R`. -/
noncomputable def genMultiIrsRateRD (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ)
    (Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ) : ℝ :=
  Real.logb 2 (1 + snrRatioR p * ‖genMultiIrsChannelRD g p s₂ s₃ ang Φ₂ Φ₃‖ ^ 2)

theorem genMultiIrsRateRD_def (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ)
    (Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ) :
    genMultiIrsRateRD g p s₂ s₃ ang Φ₂ Φ₃ =
      Real.logb 2 (1 + snrRatioR p * ‖genMultiIrsChannelRD g p s₂ s₃ ang Φ₂ Φ₃‖ ^ 2) := by rfl

/-- Generalized half-duplex DF relay capacity `C^(M)` under unequal powers `(P_S, P_R)` and
intermediate relay position `x_R ∈ (0, 2L)`. -/
noncomputable def genMultiIrsCapacity (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (M₁ M₂ M₃ : ℕ) (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) : ℝ :=
  (1 / 2 : ℝ) * min
    (sSup ((fun q :
        Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
        Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
      genMultiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
      {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}))
    (sSup ((fun q :
        Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
        Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
      genMultiIrsRateRD g p s₂ s₃ angRD q.1 q.2) ''
      {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}))

theorem genMultiIrsCapacity_def (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (M₁ M₂ M₃ : ℕ) (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    genMultiIrsCapacity g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD =
      (1 / 2 : ℝ) * min
        (sSup ((fun q :
            Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
            Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
          genMultiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
          {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}))
        (sSup ((fun q :
            Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
            Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
          genMultiIrsRateRD g p s₂ s₃ angRD q.1 q.2) ''
          {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2})) :=
  by rfl

/-- Consistency check: `genMultiIrsCapacity` specializes identically to `multiIrsCapacity` when
`x_R = L` and `P_S = P_R = P`. -/
theorem genMultiIrsCapacity_toGeneral (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ M₃ : ℕ) (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    genMultiIrsCapacity g.toGeneral p.toGeneral M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD =
      multiIrsCapacity g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD := by
  have hs : genSourcePos g.toGeneral = sourcePos g := by rw [genSourcePos_def]; rfl
  have hr : genRelayPos g.toGeneral = relayPos g := by rw [genRelayPos_def]; simp; rfl
  have hd : genDestPos g.toGeneral = destPos g := by rw [genDestPos_def]; simp; rfl
  have hri : genRelayIrsPos g.toGeneral = relayIrsPos g := by rw [genRelayIrsPos_def]; simp; rfl
  have hsi : genSourceIrsPos g.toGeneral = sourceIrsPos g := by rw [genSourceIrsPos_def]; simp; rfl
  have hdi : genDestIrsPos g.toGeneral = destIrsPos g := by rw [genDestIrsPos_def]; simp; rfl
  have hSR : ∀ Φ₁ Φ₂,
      genMultiIrsRateSR g.toGeneral p.toGeneral s₁ s₂ angSR Φ₁ Φ₂ =
        multiIrsRateSR g p s₁ s₂ angSR Φ₁ Φ₂ := by
    intro Φ₁ Φ₂
    simp only [genMultiIrsRateSR_def, multiIrsRateSR_def, ChannelParams.toGeneral_snrRatioS,
      genMultiIrsChannelSR_def, multiIrsChannelSR_def, ChannelParams.toGeneral_base,
      hs, hr, hri, hsi, vecSI₁_def, vecI₁R_def, vecSI₂_def, vecI₂R_def]
  have hRD : ∀ Φ₂ Φ₃,
      genMultiIrsRateRD g.toGeneral p.toGeneral s₂ s₃ angRD Φ₂ Φ₃ =
        multiIrsRateRD g p s₂ s₃ angRD Φ₂ Φ₃ := by
    intro Φ₂ Φ₃
    simp only [genMultiIrsRateRD_def, multiIrsRateRD_def, ChannelParams.toGeneral_snrRatioR,
      genMultiIrsChannelRD_def, multiIrsChannelRD_def, ChannelParams.toGeneral_base,
      hr, hd, hri, hdi, vecRI₂_def, vecI₂D_def, vecRI₃_def, vecI₃D_def]
  rw [genMultiIrsCapacity_def, multiIrsCapacity_def]
  simp_rw [hSR, hRD]

end GenMultiChannels

/-! ### 2. Generalized Hop Gain Bounds and Capacity Lemmas 1–2 -/

section GenMultiBounds

/-- Double-reflection hop amplitude gain at horizontal hop distance `d > 0` with end-IRS size
`M_end` and relay-IRS size `M₂`. -/
noncomputable def genMultiIrsDoubleGain (p : GeneralChannelParams) (H₁ H₂ d : ℝ)
    (M_end M₂ : ℕ) : ℝ :=
  (M_end : ℝ) * (M₂ : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
    ((H₁ * H₂ * Real.sqrt (d ^ 2 + (H₁ - H₂) ^ 2)) ^ (p.base.pathLossExp / 2 : ℝ))

theorem genMultiIrsDoubleGain_def (p : GeneralChannelParams) (H₁ H₂ d : ℝ) (M_end M₂ : ℕ) :
    genMultiIrsDoubleGain p H₁ H₂ d M_end M₂ =
      (M_end : ℝ) * (M₂ : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
        ((H₁ * H₂ * Real.sqrt (d ^ 2 + (H₁ - H₂) ^ 2)) ^ (p.base.pathLossExp / 2 : ℝ)) := by rfl

theorem genMultiIrsDoubleGain_nonneg (p : GeneralChannelParams) {H₁ H₂ : ℝ} (hH₁ : 0 ≤ H₁)
    (hH₂ : 0 ≤ H₂) (d : ℝ) (M_end M₂ : ℕ) :
    0 ≤ genMultiIrsDoubleGain p H₁ H₂ d M_end M₂ := by
  rw [genMultiIrsDoubleGain_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.rpow_nonneg p.base.refGain_pos.le _))
    (Real.rpow_nonneg (mul_nonneg (mul_nonneg hH₁ hH₂) (Real.sqrt_nonneg _)) _)

/-- Constructive hop channel modulus lower bound at horizontal hop distance `d > 0`. -/
noncomputable def genMultiIrsHopLowGain (p : GeneralChannelParams) (H₁ H₂ d : ℝ)
    (M_end M₂ : ℕ) : ℝ :=
  max (genMultiIrsDoubleGain p H₁ H₂ d M_end M₂ -
    p.base.refGain ^ (1 / 2 : ℝ) / d ^ (p.base.pathLossExp / 2 : ℝ)) 0

theorem genMultiIrsHopLowGain_def (p : GeneralChannelParams) (H₁ H₂ d : ℝ) (M_end M₂ : ℕ) :
    genMultiIrsHopLowGain p H₁ H₂ d M_end M₂ =
      max (genMultiIrsDoubleGain p H₁ H₂ d M_end M₂ -
        p.base.refGain ^ (1 / 2 : ℝ) / d ^ (p.base.pathLossExp / 2 : ℝ)) 0 := by rfl

@[simp] theorem genMultiIrsHopLowGain_nonneg (p : GeneralChannelParams) (H₁ H₂ d : ℝ)
    (M_end M₂ : ℕ) : 0 ≤ genMultiIrsHopLowGain p H₁ H₂ d M_end M₂ := by
  rw [genMultiIrsHopLowGain_def]; exact le_max_right _ _

/-- Generalized capacity lower bound `C_low^(M)` for arbitrary `(P_S, P_R)`, `x_R ∈ (0, 2L)`, and
`(M₁, M₂, M₃)`. -/
noncomputable def genMultiIrsCapacityLow (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (M₁ M₂ M₃ : ℕ) : ℝ :=
  min
    (InformationTheory.halfLog2Rate
      (snrRatioS p * genMultiIrsHopLowGain p g.altRelayIrs g.altEndIrs g.relayDist M₁ M₂ ^ 2))
    (InformationTheory.halfLog2Rate
      (snrRatioR p * genMultiIrsHopLowGain p g.altRelayIrs g.altEndIrs g.destRelayDist M₃ M₂ ^ 2))

theorem genMultiIrsCapacityLow_def (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (M₁ M₂ M₃ : ℕ) :
    genMultiIrsCapacityLow g p M₁ M₂ M₃ =
      min
        (InformationTheory.halfLog2Rate
          (snrRatioS p *
            genMultiIrsHopLowGain p g.altRelayIrs g.altEndIrs g.relayDist M₁ M₂ ^ 2))
        (InformationTheory.halfLog2Rate
          (snrRatioR p *
            genMultiIrsHopLowGain p g.altRelayIrs g.altEndIrs g.destRelayDist M₃ M₂ ^ 2)) := by
  rfl

@[simp] theorem genMultiIrsCapacityLow_nonneg (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (M₁ M₂ M₃ : ℕ) : 0 ≤ genMultiIrsCapacityLow g p M₁ M₂ M₃ := by
  rw [genMultiIrsCapacityLow_def]
  exact le_min
    (InformationTheory.halfLog2Rate_nonneg (mul_nonneg (snrRatioS_pos p).le (sq_nonneg _)))
    (InformationTheory.halfLog2Rate_nonneg (mul_nonneg (snrRatioR_pos p).le (sq_nonneg _)))

/-- Upper-bound hop channel modulus at horizontal hop distance `d > 0`, end-IRS size `M_end`,
and relay-IRS size `M₂`. -/
noncomputable def genMultiIrsHopUppGain (p : GeneralChannelParams) (H₁ H₂ d : ℝ)
    (M_end M₂ : ℕ) : ℝ :=
  p.base.refGain ^ (1 / 2 : ℝ) / d ^ (p.base.pathLossExp / 2 : ℝ) +
    genMultiIrsDoubleGain p H₁ H₂ d M_end M₂ +
    (M_end : ℝ) * p.base.refGain /
      (H₂ ^ (p.base.pathLossExp / 2 : ℝ) * (d ^ 2 + H₂ ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) +
    (M₂ : ℝ) * p.base.refGain /
      (H₁ ^ (p.base.pathLossExp / 2 : ℝ) * (d ^ 2 + H₁ ^ 2) ^ (p.base.pathLossExp / 4 : ℝ))

theorem genMultiIrsHopUppGain_def (p : GeneralChannelParams) (H₁ H₂ d : ℝ) (M_end M₂ : ℕ) :
    genMultiIrsHopUppGain p H₁ H₂ d M_end M₂ =
      p.base.refGain ^ (1 / 2 : ℝ) / d ^ (p.base.pathLossExp / 2 : ℝ) +
        genMultiIrsDoubleGain p H₁ H₂ d M_end M₂ +
        (M_end : ℝ) * p.base.refGain /
          (H₂ ^ (p.base.pathLossExp / 2 : ℝ) * (d ^ 2 + H₂ ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) +
        (M₂ : ℝ) * p.base.refGain /
          (H₁ ^ (p.base.pathLossExp / 2 : ℝ) *
            (d ^ 2 + H₁ ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) := by rfl

theorem genMultiIrsHopUppGain_pos (p : GeneralChannelParams) {H₁ H₂ d : ℝ}
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hd : 0 < d) (M_end M₂ : ℕ) :
    0 < genMultiIrsHopUppGain p H₁ H₂ d M_end M₂ := by
  have := p.base.refGain_pos
  have h0 : 0 < p.base.refGain ^ (1 / 2 : ℝ) / d ^ (p.base.pathLossExp / 2 : ℝ) := by positivity
  have h1 := genMultiIrsDoubleGain_nonneg p hH₁.le hH₂.le d M_end M₂
  have hsq2 : 0 ≤ d ^ 2 + H₂ ^ 2 := by positivity
  have hsq1 : 0 ≤ d ^ 2 + H₁ ^ 2 := by positivity
  have h2 : 0 ≤ (M_end : ℝ) * p.base.refGain /
      (H₂ ^ (p.base.pathLossExp / 2 : ℝ) * (d ^ 2 + H₂ ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) p.base.refGain_pos.le)
      (mul_nonneg (Real.rpow_nonneg hH₂.le _) (Real.rpow_nonneg hsq2 _))
  have h3 : 0 ≤ (M₂ : ℝ) * p.base.refGain /
      (H₁ ^ (p.base.pathLossExp / 2 : ℝ) * (d ^ 2 + H₁ ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) p.base.refGain_pos.le)
      (mul_nonneg (Real.rpow_nonneg hH₁.le _) (Real.rpow_nonneg hsq1 _))
  rw [genMultiIrsHopUppGain_def]; linarith

theorem genMultiIrsHopUppGain_nonneg (p : GeneralChannelParams) {H₁ H₂ d : ℝ}
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hd : 0 < d) (M_end M₂ : ℕ) :
    0 ≤ genMultiIrsHopUppGain p H₁ H₂ d M_end M₂ :=
  (genMultiIrsHopUppGain_pos p hH₁ hH₂ hd M_end M₂).le

theorem genMultiIrsHopUppGain_antitoneOn (p : GeneralChannelParams) {H₁ H₂ : ℝ}
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (M_end M₂ : ℕ) :
    AntitoneOn (fun d ↦ genMultiIrsHopUppGain p H₁ H₂ d M_end M₂) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := hx
  have hα2 : 0 < p.base.pathLossExp / 2 := half_pos p.base.pathLossExp_pos
  have hα4 : 0 < p.base.pathLossExp / 4 := by linarith [p.base.pathLossExp_pos]
  have h0 : p.base.refGain ^ (1 / 2 : ℝ) / y ^ (p.base.pathLossExp / 2 : ℝ) ≤
      p.base.refGain ^ (1 / 2 : ℝ) / x ^ (p.base.pathLossExp / 2 : ℝ) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg p.base.refGain_pos.le _)
      (Real.rpow_pos_of_pos hxpos _) (Real.rpow_le_rpow hxpos.le hxy hα2.le)
  have hd_sq : x ^ 2 + (H₁ - H₂) ^ 2 ≤ y ^ 2 + (H₁ - H₂) ^ 2 := by nlinarith
  have hd_pos : 0 < H₁ * H₂ * Real.sqrt (x ^ 2 + (H₁ - H₂) ^ 2) :=
    mul_pos (mul_pos hH₁ hH₂) (Real.sqrt_pos.mpr (by positivity))
  have href : 0 ≤ (M_end : ℝ) * (M₂ : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) := by
    have := p.base.refGain_pos; positivity
  have h1 : genMultiIrsDoubleGain p H₁ H₂ y M_end M₂ ≤
      genMultiIrsDoubleGain p H₁ H₂ x M_end M₂ := by
    rw [genMultiIrsDoubleGain_def, genMultiIrsDoubleGain_def]
    refine div_le_div_of_nonneg_left href (Real.rpow_pos_of_pos hd_pos _) ?_
    exact Real.rpow_le_rpow hd_pos.le
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd_sq) (mul_nonneg hH₁.le hH₂.le)) hα2.le
  have h2 : (M_end : ℝ) * p.base.refGain /
      (H₂ ^ (p.base.pathLossExp / 2 : ℝ) * (y ^ 2 + H₂ ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) ≤
      (M_end : ℝ) * p.base.refGain /
        (H₂ ^ (p.base.pathLossExp / 2 : ℝ) * (x ^ 2 + H₂ ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) := by
    refine div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) p.base.refGain_pos.le)
      (mul_pos (Real.rpow_pos_of_pos hH₂ _) (Real.rpow_pos_of_pos (by positivity) _)) ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by nlinarith) hα4.le) (Real.rpow_nonneg hH₂.le _)
  have h3 : (M₂ : ℝ) * p.base.refGain /
      (H₁ ^ (p.base.pathLossExp / 2 : ℝ) * (y ^ 2 + H₁ ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) ≤
      (M₂ : ℝ) * p.base.refGain /
        (H₁ ^ (p.base.pathLossExp / 2 : ℝ) * (x ^ 2 + H₁ ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) := by
    refine div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) p.base.refGain_pos.le)
      (mul_pos (Real.rpow_pos_of_pos hH₁ _) (Real.rpow_pos_of_pos (by positivity) _)) ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by nlinarith) hα4.le) (Real.rpow_nonneg hH₁.le _)
  dsimp only
  rw [genMultiIrsHopUppGain_def, genMultiIrsHopUppGain_def]
  linarith

/-- Generalized capacity upper bound `C_upp^(M)` for arbitrary `(P_S, P_R)`, `x_R ∈ (0, 2L)`, and
`(M₁, M₂, M₃)`. -/
noncomputable def genMultiIrsCapacityUpp (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (M₁ M₂ M₃ : ℕ) : ℝ :=
  min
    (InformationTheory.halfLog2Rate
      (snrRatioS p * genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs g.relayDist M₁ M₂ ^ 2))
    (InformationTheory.halfLog2Rate
      (snrRatioR p * genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs g.destRelayDist M₃ M₂ ^ 2))

theorem genMultiIrsCapacityUpp_def (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (M₁ M₂ M₃ : ℕ) :
    genMultiIrsCapacityUpp g p M₁ M₂ M₃ =
      min
        (InformationTheory.halfLog2Rate
          (snrRatioS p *
            genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs g.relayDist M₁ M₂ ^ 2))
        (InformationTheory.halfLog2Rate
          (snrRatioR p *
            genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs g.destRelayDist M₃ M₂ ^ 2)) := by
  rfl

@[simp] theorem genMultiIrsCapacityUpp_nonneg (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (M₁ M₂ M₃ : ℕ) : 0 ≤ genMultiIrsCapacityUpp g p M₁ M₂ M₃ := by
  rw [genMultiIrsCapacityUpp_def]
  exact le_min
    (InformationTheory.halfLog2Rate_nonneg (mul_nonneg (snrRatioS_pos p).le (sq_nonneg _)))
    (InformationTheory.halfLog2Rate_nonneg (mul_nonneg (snrRatioR_pos p).le (sq_nonneg _)))

private lemma exists_coop_hop_ge {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂]
    (p : GeneralChannelParams) (M₁ M₂ : ℕ) (hc₁ : Fintype.card m₁ = M₁)
    (hc₂ : Fintype.card m₂ = M₂) (ang₁₂ : LinkAngles) {hA hB d d₁₂ : ℝ}
    (hhA : 0 < hA) (hhB : 0 < hB) (_hd : 0 < d) (hd₁₂ : 0 < d₁₂)
    (g₀ : ℂ) (hg₀ : ‖g₀‖ = p.base.refGain ^ (1 / 2 : ℝ) / d ^ (p.base.pathLossExp / 2 : ℝ))
    (gR₂ : m₂ → ℂ) (hgR₂ : ∀ j, ‖gR₂ j‖ =
      p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ))
    (gT₁ : m₁ → ℂ) (hgT₁ : ∀ i, ‖gT₁ i‖ =
      p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ))
    (gR₁ : m₁ → ℂ) (gT₂ : m₂ → ℂ) (mh₁ mv₁ mh₂ mv₂ : ℕ)
    (e₁ : m₁ ≃ Fin mh₁ × Fin mv₁) (e₂ : m₂ ≃ Fin mh₂ × Fin mv₂)
    (G₁₂ : Matrix m₂ m₁ ℂ)
    (hG₁₂ : ∀ j i, G₁₂ j i = InformationTheory.losChannelMatrix (losLinkGain p.base d₁₂)
      p.base.elemSpacing p.base.wavelength ang₁₂.azR ang₁₂.elR ang₁₂.azT ang₁₂.elT
      mh₂ mv₂ mh₁ mv₁ (e₂ j) (e₁ i)) :
    ∃ Φ₁ : Matrix m₁ m₁ ℂ, ∃ Φ₂ : Matrix m₂ m₂ ℂ,
      InformationTheory.IsUnimodularDiag Φ₁ ∧ InformationTheory.IsUnimodularDiag Φ₂ ∧
      max ((M₁ : ℝ) * (M₂ : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
            ((hB * hA * d₁₂) ^ (p.base.pathLossExp / 2 : ℝ)) -
          p.base.refGain ^ (1 / 2 : ℝ) / d ^ (p.base.pathLossExp / 2 : ℝ)) 0 ≤
        ‖g₀ + InformationTheory.doubleReflectChannel gR₂ G₁₂ gT₁ Φ₁ Φ₂ +
          InformationTheory.singleReflectChannel 0 gR₁ gT₁ Φ₁ +
          InformationTheory.singleReflectChannel 0 gR₂ gT₂ Φ₂‖ := by
  classical
  let g₁₂ := losLinkGain p.base d₁₂
  let ζ : ℂ := ((Real.sqrt ‖g₁₂‖ : ℝ) : ℂ) *
    Complex.exp (((Complex.arg g₁₂ / 2 : ℝ) : ℂ) * Complex.I)
  let t₁ : m₂ → ℂ := fun j ↦ ζ * InformationTheory.upaResponse p.base.elemSpacing
    p.base.wavelength ang₁₂.azR ang₁₂.elR mh₂ mv₂ (e₂ j)
  let t₂ : m₁ → ℂ := fun i ↦ star ζ * InformationTheory.upaResponse p.base.elemSpacing
    p.base.wavelength ang₁₂.azT ang₁₂.elT mh₁ mv₁ (e₁ i)
  have hG : G₁₂ = Matrix.vecMulVec t₁ (star t₂) := by
    ext j i
    have hbal := congrFun (congrFun (InformationTheory.losChannelMatrix_eq_vecMulVec_balanced
      g₁₂ p.base.elemSpacing p.base.wavelength ang₁₂.azR ang₁₂.elR ang₁₂.azT ang₁₂.elT
      mh₂ mv₂ mh₁ mv₁) (e₂ j)) (e₁ i)
    rw [hG₁₂ j i, hbal]
    simp [Matrix.vecMulVec_apply, t₁, t₂, g₁₂, ζ]
  let c₁₂ : ℝ := (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ)
  have hc₁₂ : 0 < c₁₂ := Real.rpow_pos_of_pos
    (div_pos (Real.rpow_pos_of_pos p.base.refGain_pos _) (Real.rpow_pos_of_pos hd₁₂ _)) _
  have ht₁ : ∀ j, ‖t₁ j‖ = c₁₂ := by
    intro j
    rw [norm_mul, InformationTheory.norm_upaResponse, mul_one, norm_balancedPhaseFactor_m,
      norm_losLinkGain p.base hd₁₂]
  have ht₂ : ∀ i, ‖t₂ i‖ = c₁₂ := by
    intro i
    rw [norm_mul, norm_star, InformationTheory.norm_upaResponse, mul_one,
      norm_balancedPhaseFactor_m, norm_losLinkGain p.base hd₁₂]
  let Φ₁ := InformationTheory.coopPhaseShift₁ t₁ gT₂ t₂ gT₁
  let Φ₂ := InformationTheory.coopPhaseShift₂ t₂ gR₁ gR₂ t₁
  refine ⟨Φ₁, Φ₂, InformationTheory.isUnimodularDiag_coopPhaseShift₁ _ _ _ _,
    InformationTheory.isUnimodularDiag_coopPhaseShift₂ _ _ _ _, ?_⟩
  have hge := InformationTheory.norm_coop_totalChannel_constModulus_ge g₀ gR₂ t₁ gT₂ t₂ gT₁ gR₁
    (p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ)) c₁₂ c₁₂
    (p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ))
    hc₁₂ hc₁₂ hgT₁ ht₂ ht₁ hgR₂
  have hdr := doubleReflect_prod_gen p M₁ M₂ hhA.le hhB.le hd₁₂.le
  rw [hc₁, hc₂, hg₀] at hge
  have hlhs :
      (M₂ : ℝ) * (M₁ : ℝ) * (p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ)) *
          c₁₂ * c₁₂ * (p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ)) =
        (M₁ : ℝ) * (M₂ : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
          ((hB * hA * d₁₂) ^ (p.base.pathLossExp / 2 : ℝ)) := by
    dsimp only [c₁₂]
    calc (M₂ : ℝ) * (M₁ : ℝ) *
          (p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ)) *
          (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
          (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
          (p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ))
        = (M₁ : ℝ) * (M₂ : ℝ) *
            (p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ) *
              (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ)) *
            ((p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
              (p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ))) := by ring
      _ = _ := hdr
  rw [hlhs] at hge
  rwa [hG]

/-- Generalized `S → R` cooperative channel modulus lower bound. -/
theorem norm_genMultiIrsChannelSR_coop_ge (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    ∃ Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ,
    ∃ Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ,
      InformationTheory.IsUnimodularDiag Φ₁ ∧ InformationTheory.IsUnimodularDiag Φ₂ ∧
      genMultiIrsHopLowGain p g.altRelayIrs g.altEndIrs g.relayDist M₁ M₂ ≤
        ‖genMultiIrsChannelSR g p s₁ s₂ ang Φ₁ Φ₂‖ := by
  have hd₁₂ := dist_genSourceIrsPos_genRelayIrsPos_pos g
  have hge := exists_coop_hop_ge p M₁ M₂ s₁.card_prod_eq s₂.card_prod_eq ang.angI₁I₂
    g.altEndIrs_pos g.altRelayIrs_pos g.relayDist_pos hd₁₂
    (scalarLosGain p.base (genSourcePos g) (genRelayPos g))
    (by rw [scalarLosGain_def, dist_genSourcePos_genRelayPos,
      norm_losLinkGain p.base g.relayDist_pos])
    (fun j ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genRelayPos g)
      ang.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
    (fun j ↦ by
      rw [norm_star, norm_losLinkMatrix, dist_genRelayIrsPos_genRelayPos,
        norm_losLinkGain p.base g.altRelayIrs_pos])
    (fun i ↦ losLinkMatrix p.base (genSourcePos g) (genSourceIrsPos g)
      ang.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
    (fun i ↦ by
      rw [norm_losLinkMatrix, dist_genSourcePos_genSourceIrsPos,
        norm_losLinkGain p.base g.altEndIrs_pos])
    (fun i ↦ star (losLinkMatrix p.base (genSourceIrsPos g) (genRelayPos g)
      ang.angI₁R UpaPartition.single s₁ (⟨0, by simp⟩, ⟨0, by simp⟩) i))
    (fun j ↦ losLinkMatrix p.base (genSourcePos g) (genRelayIrsPos g)
      ang.angSI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
    s₁.horiz s₁.vert s₂.horiz s₂.vert (Equiv.refl _) (Equiv.refl _)
    (losLinkMatrix p.base (genSourceIrsPos g) (genRelayIrsPos g) ang.angI₁I₂ s₂ s₁)
    (fun j i ↦ by rw [losLinkMatrix_def]; rfl)
  simpa only [genMultiIrsChannelSR_def, genMultiIrsHopLowGain_def, genMultiIrsDoubleGain_def,
    dist_genSourceIrsPos_genRelayIrsPos] using hge

/-- Generalized `R → D` cooperative channel modulus lower bound. -/
theorem norm_genMultiIrsChannelRD_coop_ge (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD) :
    ∃ Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ,
    ∃ Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ,
      InformationTheory.IsUnimodularDiag Φ₂ ∧ InformationTheory.IsUnimodularDiag Φ₃ ∧
      genMultiIrsHopLowGain p g.altRelayIrs g.altEndIrs g.destRelayDist M₃ M₂ ≤
        ‖genMultiIrsChannelRD g p s₂ s₃ ang Φ₂ Φ₃‖ := by
  have hd₂₃ := dist_genRelayIrsPos_genDestIrsPos_pos g
  have hge := exists_coop_hop_ge p M₂ M₃ s₂.card_prod_eq s₃.card_prod_eq ang.angI₂I₃
    g.altRelayIrs_pos g.altEndIrs_pos g.destRelayDist_pos hd₂₃
    (scalarLosGain p.base (genRelayPos g) (genDestPos g))
    (by rw [scalarLosGain_def, dist_genRelayPos_genDestPos,
      norm_losLinkGain p.base g.destRelayDist_pos])
    (fun k ↦ star (losLinkMatrix p.base (genDestIrsPos g) (genDestPos g)
      ang.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
    (fun k ↦ by
      rw [norm_star, norm_losLinkMatrix, dist_genDestIrsPos_genDestPos,
        norm_losLinkGain p.base g.altEndIrs_pos])
    (fun j ↦ losLinkMatrix p.base (genRelayPos g) (genRelayIrsPos g)
      ang.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
    (fun j ↦ by
      rw [norm_losLinkMatrix, dist_genRelayPos_genRelayIrsPos,
        norm_losLinkGain p.base g.altRelayIrs_pos])
    (fun j ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genDestPos g)
      ang.angI₂D UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
    (fun k ↦ losLinkMatrix p.base (genRelayPos g) (genDestIrsPos g)
      ang.angRI₃ s₃ UpaPartition.single k (⟨0, by simp⟩, ⟨0, by simp⟩))
    s₂.horiz s₂.vert s₃.horiz s₃.vert (Equiv.refl _) (Equiv.refl _)
    (losLinkMatrix p.base (genRelayIrsPos g) (genDestIrsPos g) ang.angI₂I₃ s₃ s₂)
    (fun k j ↦ by rw [losLinkMatrix_def]; rfl)
  rw [mul_comm (M₂ : ℝ) (M₃ : ℝ), mul_comm g.altEndIrs g.altRelayIrs] at hge
  simpa only [genMultiIrsChannelRD_def, genMultiIrsHopLowGain_def, genMultiIrsDoubleGain_def,
    dist_genRelayIrsPos_genDestIrsPos] using hge

private lemma norm_hop_le_upp_gen {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂]
    (p : GeneralChannelParams) (M₁ M₂ : ℕ) (hc₁ : Fintype.card m₁ = M₁)
    (hc₂ : Fintype.card m₂ = M₂) (ang₁₂ : LinkAngles) {hA hB d d₁₂ : ℝ}
    (hhA : 0 < hA) (hhB : 0 < hB) (hd₁₂ : 0 < d₁₂)
    (g₀ : ℂ) (hg₀ : ‖g₀‖ = p.base.refGain ^ (1 / 2 : ℝ) / d ^ (p.base.pathLossExp / 2 : ℝ))
    (gR₂ : m₂ → ℂ) (hgR₂ : ∀ j, ‖gR₂ j‖ =
      p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ))
    (gT₂ : m₂ → ℂ) (hgT₂ : ∀ j, ‖gT₂ j‖ =
      p.base.refGain ^ (1 / 2 : ℝ) / (d ^ 2 + hB ^ 2) ^ (p.base.pathLossExp / 4 : ℝ))
    (gT₁ : m₁ → ℂ) (hgT₁ : ∀ i, ‖gT₁ i‖ =
      p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ))
    (gR₁ : m₁ → ℂ) (hgR₁ : ∀ i, ‖gR₁ i‖ =
      p.base.refGain ^ (1 / 2 : ℝ) / (d ^ 2 + hA ^ 2) ^ (p.base.pathLossExp / 4 : ℝ))
    (mh₁ mv₁ mh₂ mv₂ : ℕ) (e₁ : m₁ ≃ Fin mh₁ × Fin mv₁) (e₂ : m₂ ≃ Fin mh₂ × Fin mv₂)
    (G₁₂ : Matrix m₂ m₁ ℂ)
    (hG₁₂ : ∀ j i, G₁₂ j i = InformationTheory.losChannelMatrix (losLinkGain p.base d₁₂)
      p.base.elemSpacing p.base.wavelength ang₁₂.azR ang₁₂.elR ang₁₂.azT ang₁₂.elT
      mh₂ mv₂ mh₁ mv₁ (e₂ j) (e₁ i))
    {Φ₁ : Matrix m₁ m₁ ℂ} {Φ₂ : Matrix m₂ m₂ ℂ}
    (hΦ₁ : InformationTheory.IsUnimodularDiag Φ₁)
    (hΦ₂ : InformationTheory.IsUnimodularDiag Φ₂) :
    ‖g₀ + InformationTheory.doubleReflectChannel gR₂ G₁₂ gT₁ Φ₁ Φ₂ +
        InformationTheory.singleReflectChannel 0 gR₁ gT₁ Φ₁ +
        InformationTheory.singleReflectChannel 0 gR₂ gT₂ Φ₂‖ ≤
      p.base.refGain ^ (1 / 2 : ℝ) / d ^ (p.base.pathLossExp / 2 : ℝ) +
        (M₁ : ℝ) * (M₂ : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
          ((hB * hA * d₁₂) ^ (p.base.pathLossExp / 2 : ℝ)) +
        (M₁ : ℝ) * p.base.refGain /
          (hA ^ (p.base.pathLossExp / 2 : ℝ) * (d ^ 2 + hA ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) +
        (M₂ : ℝ) * p.base.refGain /
          (hB ^ (p.base.pathLossExp / 2 : ℝ) *
            (d ^ 2 + hB ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) := by
  let g₁₂ := losLinkGain p.base d₁₂
  let ζ : ℂ := ((Real.sqrt ‖g₁₂‖ : ℝ) : ℂ) *
    Complex.exp (((Complex.arg g₁₂ / 2 : ℝ) : ℂ) * Complex.I)
  let t₁ : m₂ → ℂ := fun j ↦ ζ * InformationTheory.upaResponse p.base.elemSpacing
    p.base.wavelength ang₁₂.azR ang₁₂.elR mh₂ mv₂ (e₂ j)
  let t₂ : m₁ → ℂ := fun i ↦ star ζ * InformationTheory.upaResponse p.base.elemSpacing
    p.base.wavelength ang₁₂.azT ang₁₂.elT mh₁ mv₁ (e₁ i)
  have hG : G₁₂ = Matrix.vecMulVec t₁ (star t₂) := by
    ext j i
    have hbal := congrFun (congrFun (InformationTheory.losChannelMatrix_eq_vecMulVec_balanced
      g₁₂ p.base.elemSpacing p.base.wavelength ang₁₂.azR ang₁₂.elR ang₁₂.azT ang₁₂.elT
      mh₂ mv₂ mh₁ mv₁) (e₂ j)) (e₁ i)
    rw [hG₁₂ j i, hbal]
    simp [Matrix.vecMulVec_apply, t₁, t₂, g₁₂, ζ]
  have ht₁ : ∀ j, ‖t₁ j‖ =
      (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro j
    rw [norm_mul, InformationTheory.norm_upaResponse, mul_one, norm_balancedPhaseFactor_m,
      norm_losLinkGain p.base hd₁₂]
  have ht₂ : ∀ i, ‖t₂ i‖ =
      (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro i
    rw [norm_mul, norm_star, InformationTheory.norm_upaResponse, mul_one,
      norm_balancedPhaseFactor_m, norm_losLinkGain p.base hd₁₂]
  have hle := InformationTheory.norm_multiReflectSuperposition_le g₀ gR₂ t₁ gT₂ G₁₂ t₂ gT₁ gR₁
    hG hΦ₁ hΦ₂
  simp only [hg₀, hgR₂, ht₁, ht₂, hgT₁, hgR₁, hgT₂, Finset.sum_const, Finset.card_univ, hc₁, hc₂,
    nsmul_eq_mul] at hle
  have hpairL : ∀ h : ℝ,
      (p.base.refGain ^ (1 / 2 : ℝ) / (d ^ 2 + h ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) *
        (p.base.refGain ^ (1 / 2 : ℝ) / h ^ (p.base.pathLossExp / 2 : ℝ)) =
        p.base.refGain /
          (h ^ (p.base.pathLossExp / 2 : ℝ) * (d ^ 2 + h ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) := by
    intro h
    rw [div_mul_div_comm, rpow_half_mul_m p.base.refGain_pos.le, mul_comm _ (h ^ _)]
  have hpairR : ∀ h : ℝ,
      (p.base.refGain ^ (1 / 2 : ℝ) / h ^ (p.base.pathLossExp / 2 : ℝ)) *
        (p.base.refGain ^ (1 / 2 : ℝ) / (d ^ 2 + h ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) =
        p.base.refGain /
          (h ^ (p.base.pathLossExp / 2 : ℝ) * (d ^ 2 + h ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) := by
    intro h; rw [mul_comm, hpairL h]
  have hdr := doubleReflect_prod_gen p M₁ M₂ hhA.le hhB.le hd₁₂.le
  rw [hpairL hA, hpairR hB] at hle
  have hhdr :
      (M₂ : ℝ) *
          (p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ) *
            (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ)) *
          ((M₁ : ℝ) *
            ((p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
              (p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ)))) =
        (M₁ : ℝ) * (M₂ : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
          ((hB * hA * d₁₂) ^ (p.base.pathLossExp / 2 : ℝ)) := by
    calc (M₂ : ℝ) *
          (p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ) *
            (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ)) *
          ((M₁ : ℝ) *
            ((p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
              (p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ))))
        = (M₁ : ℝ) * (M₂ : ℝ) *
            (p.base.refGain ^ (1 / 2 : ℝ) / hB ^ (p.base.pathLossExp / 2 : ℝ) *
              (p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ)) *
            ((p.base.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.base.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
              (p.base.refGain ^ (1 / 2 : ℝ) / hA ^ (p.base.pathLossExp / 2 : ℝ))) := by ring
      _ = _ := hdr
  rw [hhdr] at hle
  calc _ ≤ _ := hle
    _ = _ := by ring

/-- Universal `S → R` channel modulus upper bound for generalized multi-IRS relaying. -/
theorem norm_genMultiIrsChannelSR_le_upp (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    {Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ}
    {Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ}
    (hΦ₁ : InformationTheory.IsUnimodularDiag Φ₁)
    (hΦ₂ : InformationTheory.IsUnimodularDiag Φ₂) :
    ‖genMultiIrsChannelSR g p s₁ s₂ ang Φ₁ Φ₂‖ ≤
      genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs g.relayDist M₁ M₂ := by
  have hd₁₂ := dist_genSourceIrsPos_genRelayIrsPos_pos g
  have hle := norm_hop_le_upp_gen p M₁ M₂ s₁.card_prod_eq s₂.card_prod_eq ang.angI₁I₂
    g.altEndIrs_pos g.altRelayIrs_pos hd₁₂
    (scalarLosGain p.base (genSourcePos g) (genRelayPos g))
    (by rw [scalarLosGain_def, dist_genSourcePos_genRelayPos,
      norm_losLinkGain p.base g.relayDist_pos])
    (fun j ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genRelayPos g)
      ang.angI₂R UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
    (fun j ↦ by
      rw [norm_star, norm_losLinkMatrix, dist_genRelayIrsPos_genRelayPos,
        norm_losLinkGain p.base g.altRelayIrs_pos])
    (fun j ↦ losLinkMatrix p.base (genSourcePos g) (genRelayIrsPos g)
      ang.angSI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
    (fun j ↦ by
      have hpos : 0 < g.relayDist ^ 2 + g.altRelayIrs ^ 2 := by
        have := g.altRelayIrs_pos; positivity
      rw [norm_losLinkMatrix, dist_genSourcePos_genRelayIrsPos,
        norm_losLinkGain_sqrt p.base hpos])
    (fun i ↦ losLinkMatrix p.base (genSourcePos g) (genSourceIrsPos g)
      ang.angSI₁ s₁ UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
    (fun i ↦ by
      rw [norm_losLinkMatrix, dist_genSourcePos_genSourceIrsPos,
        norm_losLinkGain p.base g.altEndIrs_pos])
    (fun i ↦ star (losLinkMatrix p.base (genSourceIrsPos g) (genRelayPos g)
      ang.angI₁R UpaPartition.single s₁ (⟨0, by simp⟩, ⟨0, by simp⟩) i))
    (fun i ↦ by
      have hpos : 0 < g.relayDist ^ 2 + g.altEndIrs ^ 2 := by
        have := g.altEndIrs_pos; positivity
      rw [norm_star, norm_losLinkMatrix, dist_genSourceIrsPos_genRelayPos,
        norm_losLinkGain_sqrt p.base hpos])
    s₁.horiz s₁.vert s₂.horiz s₂.vert (Equiv.refl _) (Equiv.refl _)
    (losLinkMatrix p.base (genSourceIrsPos g) (genRelayIrsPos g) ang.angI₁I₂ s₂ s₁)
    (fun j i ↦ by rw [losLinkMatrix_def]; rfl) hΦ₁ hΦ₂
  simpa only [genMultiIrsChannelSR_def, genMultiIrsHopUppGain_def, genMultiIrsDoubleGain_def,
    dist_genSourceIrsPos_genRelayIrsPos] using hle

/-- Universal `R → D` channel modulus upper bound for generalized multi-IRS relaying. -/
theorem norm_genMultiIrsChannelRD_le_upp (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD)
    {Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ}
    {Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ}
    (hΦ₂ : InformationTheory.IsUnimodularDiag Φ₂)
    (hΦ₃ : InformationTheory.IsUnimodularDiag Φ₃) :
    ‖genMultiIrsChannelRD g p s₂ s₃ ang Φ₂ Φ₃‖ ≤
      genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs g.destRelayDist M₃ M₂ := by
  have hd₂₃ := dist_genRelayIrsPos_genDestIrsPos_pos g
  have hle := norm_hop_le_upp_gen p M₂ M₃ s₂.card_prod_eq s₃.card_prod_eq ang.angI₂I₃
    g.altRelayIrs_pos g.altEndIrs_pos hd₂₃
    (scalarLosGain p.base (genRelayPos g) (genDestPos g))
    (by rw [scalarLosGain_def, dist_genRelayPos_genDestPos,
      norm_losLinkGain p.base g.destRelayDist_pos])
    (fun k ↦ star (losLinkMatrix p.base (genDestIrsPos g) (genDestPos g)
      ang.angI₃D UpaPartition.single s₃ (⟨0, by simp⟩, ⟨0, by simp⟩) k))
    (fun k ↦ by
      rw [norm_star, norm_losLinkMatrix, dist_genDestIrsPos_genDestPos,
        norm_losLinkGain p.base g.altEndIrs_pos])
    (fun k ↦ losLinkMatrix p.base (genRelayPos g) (genDestIrsPos g)
      ang.angRI₃ s₃ UpaPartition.single k (⟨0, by simp⟩, ⟨0, by simp⟩))
    (fun k ↦ by
      have hpos : 0 < g.destRelayDist ^ 2 + g.altEndIrs ^ 2 := by
        have := g.altEndIrs_pos; positivity
      rw [norm_losLinkMatrix, dist_genRelayPos_genDestIrsPos,
        norm_losLinkGain_sqrt p.base hpos])
    (fun j ↦ losLinkMatrix p.base (genRelayPos g) (genRelayIrsPos g)
      ang.angRI₂ s₂ UpaPartition.single j (⟨0, by simp⟩, ⟨0, by simp⟩))
    (fun j ↦ by
      rw [norm_losLinkMatrix, dist_genRelayPos_genRelayIrsPos,
        norm_losLinkGain p.base g.altRelayIrs_pos])
    (fun j ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genDestPos g)
      ang.angI₂D UpaPartition.single s₂ (⟨0, by simp⟩, ⟨0, by simp⟩) j))
    (fun j ↦ by
      have hpos : 0 < g.destRelayDist ^ 2 + g.altRelayIrs ^ 2 := by
        have := g.altRelayIrs_pos; positivity
      rw [norm_star, norm_losLinkMatrix, dist_genRelayIrsPos_genDestPos,
        norm_losLinkGain_sqrt p.base hpos])
    s₂.horiz s₂.vert s₃.horiz s₃.vert (Equiv.refl _) (Equiv.refl _)
    (losLinkMatrix p.base (genRelayIrsPos g) (genDestIrsPos g) ang.angI₂I₃ s₃ s₂)
    (fun k j ↦ by rw [losLinkMatrix_def]; rfl) hΦ₂ hΦ₃
  rw [genMultiIrsHopUppGain_def, genMultiIrsDoubleGain_def]
  rw [genMultiIrsChannelRD_def]
  rw [dist_genRelayIrsPos_genDestIrsPos] at hle
  rw [mul_comm (M₂ : ℝ) (M₃ : ℝ), mul_comm g.altEndIrs g.altRelayIrs] at hle
  linarith

/-- Boundedness from above of the feasible `S → R` hop rate set under generalized parameters. -/
theorem bddAbove_genMultiIrsRateSR (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (angSR : MultiIrsLinkAnglesSR) :
    BddAbove ((fun q :
        Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
        Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
      genMultiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
      {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) := by
  refine bddAbove_logb_rate_m _ _
    (snrRatioS p * genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs g.relayDist M₁ M₂ ^ 2)
    (mul_nonneg (snrRatioS_pos p).le (sq_nonneg _)) ?_
  rintro ⟨A, B⟩ ⟨hA, hB⟩
  have hupp :=
    genMultiIrsHopUppGain_nonneg p g.altRelayIrs_pos g.altEndIrs_pos g.relayDist_pos M₁ M₂
  have hpos : 0 < 1 + snrRatioS p * ‖genMultiIrsChannelSR g p s₁ s₂ angSR A B‖ ^ 2 := by
    have := snrRatioS_pos p; positivity
  exact Real.logb_le_logb_of_le one_lt_two hpos
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (genMultiIrsChannelSR g p s₁ s₂ angSR A B), hupp])
        (norm_genMultiIrsChannelSR_le_upp g p s₁ s₂ angSR hA hB)) (snrRatioS_pos p).le) 1)

/-- Boundedness from above of the feasible `R → D` hop rate set under generalized parameters. -/
theorem bddAbove_genMultiIrsRateRD (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (angRD : MultiIrsLinkAnglesRD) :
    BddAbove ((fun q :
        Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
        Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
      genMultiIrsRateRD g p s₂ s₃ angRD q.1 q.2) ''
      {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) := by
  refine bddAbove_logb_rate_m _ _
    (snrRatioR p * genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs g.destRelayDist M₃ M₂ ^ 2)
    (mul_nonneg (snrRatioR_pos p).le (sq_nonneg _)) ?_
  rintro ⟨A, B⟩ ⟨hA, hB⟩
  have hupp := genMultiIrsHopUppGain_nonneg p
    g.altRelayIrs_pos g.altEndIrs_pos g.destRelayDist_pos M₃ M₂
  have hpos : 0 < 1 + snrRatioR p * ‖genMultiIrsChannelRD g p s₂ s₃ angRD A B‖ ^ 2 := by
    have := snrRatioR_pos p; positivity
  exact Real.logb_le_logb_of_le one_lt_two hpos
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (genMultiIrsChannelRD g p s₂ s₃ angRD A B), hupp])
        (norm_genMultiIrsChannelRD_le_upp g p s₂ s₃ angRD hA hB)) (snrRatioR_pos p).le) 1)

/-- **Footnote 2 (Generalized Lemma 1)**: for arbitrary unequal powers `(P_S, P_R)`, intermediate
relay placement `x_R ∈ (0, 2L)`, and element counts `(M₁, M₂, M₃)`, `C_low^(M) ≤ C^(M)`. -/
theorem genLemma1_multiIrs_capacity_ge_low (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (M₁ M₂ M₃ : ℕ) (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    genMultiIrsCapacityLow g p M₁ M₂ M₃ ≤
      genMultiIrsCapacity g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD := by
  obtain ⟨Φ₁, Φ₂, hΦ₁, hΦ₂, hgeSR⟩ := norm_genMultiIrsChannelSR_coop_ge g p s₁ s₂ angSR
  obtain ⟨Φ₂', Φ₃', hΦ₂', hΦ₃', hgeRD⟩ := norm_genMultiIrsChannelRD_coop_ge g p s₂ s₃ angRD
  have hrateSR : 2 * InformationTheory.halfLog2Rate
      (snrRatioS p * genMultiIrsHopLowGain p g.altRelayIrs g.altEndIrs g.relayDist M₁ M₂ ^ 2) ≤
      genMultiIrsRateSR g p s₁ s₂ angSR Φ₁ Φ₂ := by
    rw [genMultiIrsRateSR_def, ← two_mul_halfLog2Rate_m]
    have hm := halfLog2Rate_mono_sq_m (snrRatioS_pos p).le
      (genMultiIrsHopLowGain_nonneg p _ _ _ _ _) hgeSR
    linarith
  have hrateRD : 2 * InformationTheory.halfLog2Rate
      (snrRatioR p *
        genMultiIrsHopLowGain p g.altRelayIrs g.altEndIrs g.destRelayDist M₃ M₂ ^ 2) ≤
      genMultiIrsRateRD g p s₂ s₃ angRD Φ₂' Φ₃' := by
    rw [genMultiIrsRateRD_def, ← two_mul_halfLog2Rate_m]
    have hm := halfLog2Rate_mono_sq_m (snrRatioR_pos p).le
      (genMultiIrsHopLowGain_nonneg p _ _ _ _ _) hgeRD
    linarith
  have hSR := hrateSR.trans (le_csSup (bddAbove_genMultiIrsRateSR g p s₁ s₂ angSR)
    ⟨(Φ₁, Φ₂), ⟨hΦ₁, hΦ₂⟩, rfl⟩)
  have hRD := hrateRD.trans (le_csSup (bddAbove_genMultiIrsRateRD g p s₂ s₃ angRD)
    ⟨(Φ₂', Φ₃'), ⟨hΦ₂', hΦ₃'⟩, rfl⟩)
  rw [genMultiIrsCapacity_def, genMultiIrsCapacityLow_def, ← half_min_two_mul_m]
  exact mul_le_mul_of_nonneg_left (min_le_min hSR hRD) (by norm_num)

/-- **Footnote 2 (Generalized Lemma 2)**: for arbitrary unequal powers `(P_S, P_R)`, intermediate
relay placement `x_R ∈ (0, 2L)`, and element counts `(M₁, M₂, M₃)`, `C^(M) ≤ C_upp^(M)`. -/
theorem genLemma2_multiIrs_capacity_le_upp (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (M₁ M₂ M₃ : ℕ) (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    genMultiIrsCapacity g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD ≤
      genMultiIrsCapacityUpp g p M₁ M₂ M₃ := by
  have hSR :
      sSup ((fun q :
          Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
        genMultiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) ≤
      2 * InformationTheory.halfLog2Rate
        (snrRatioS p *
          genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs g.relayDist M₁ M₂ ^ 2) := by
    refine csSup_le ⟨_, ⟨(1, 1), ⟨InformationTheory.isUnimodularDiag_one,
      InformationTheory.isUnimodularDiag_one⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨Φ₁, Φ₂⟩, ⟨hΦ₁, hΦ₂⟩, rfl⟩
    dsimp only
    rw [genMultiIrsRateSR_def, ← two_mul_halfLog2Rate_m]
    have hm := halfLog2Rate_mono_sq_m (snrRatioS_pos p).le
      (norm_nonneg (genMultiIrsChannelSR g p s₁ s₂ angSR Φ₁ Φ₂))
      (norm_genMultiIrsChannelSR_le_upp g p s₁ s₂ angSR hΦ₁ hΦ₂)
    linarith
  have hRD :
      sSup ((fun q :
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
          Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
        genMultiIrsRateRD g p s₂ s₃ angRD q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) ≤
      2 * InformationTheory.halfLog2Rate
        (snrRatioR p *
          genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs g.destRelayDist M₃ M₂ ^ 2) := by
    refine csSup_le ⟨_, ⟨(1, 1), ⟨InformationTheory.isUnimodularDiag_one,
      InformationTheory.isUnimodularDiag_one⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨Φ₂, Φ₃⟩, ⟨hΦ₂, hΦ₃⟩, rfl⟩
    dsimp only
    rw [genMultiIrsRateRD_def, ← two_mul_halfLog2Rate_m]
    have hm := halfLog2Rate_mono_sq_m (snrRatioR_pos p).le
      (norm_nonneg (genMultiIrsChannelRD g p s₂ s₃ angRD Φ₂ Φ₃))
      (norm_genMultiIrsChannelRD_le_upp g p s₂ s₃ angRD hΦ₂ hΦ₃)
    linarith
  rw [genMultiIrsCapacity_def, genMultiIrsCapacityUpp_def]
  calc (1 / 2 : ℝ) * min _ _
      ≤ (1 / 2 : ℝ) * min _ _ :=
        mul_le_mul_of_nonneg_left (min_le_min hSR hRD) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    _ = _ := half_min_two_mul_m _ _

end GenMultiBounds

end Papers.arxiv_2105_08495

end
