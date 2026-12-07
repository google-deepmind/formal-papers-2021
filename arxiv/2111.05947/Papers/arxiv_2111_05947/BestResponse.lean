module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Photios A. Stavrou, Serkan Sarıtaş, Mikael
   Skoglund, "Privacy signaling games with binary alphabets", arXiv:2111.05947 (v2),
   https://arxiv.org/abs/2111.05947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05947.Characterization

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Best-Response Characterization for Encoder and Decoders

Formalizes the encoder and decoder best-response characterizations of Stavrou, Sarıtaş, and
Skoglund (`arXiv:2111.05947v2`) under standard Lean axioms, together with the follower
best-response payoff invariance theorem establishing equivalence between policy-map Stackelberg
equilibria and tie-independent strong Stackelberg equilibria for symmetric encoders.

## Main declarations

- `Papers.arxiv_2111_05947.symmEncoderObjFun`, `Papers.arxiv_2111_05947.symmTheta`,
  `Papers.arxiv_2111_05947.symmMinHamming`,
  `Papers.arxiv_2111_05947.symmStackelbergValue`: coordinate-form objective,
  $\theta = \kappa_1(a+d) + \kappa_2(b+c)$, optimal distortion $\min\{a+b, c+d, \theta, 1-\theta\}$,
  and induced leader value under follower best responses.
- `Papers.arxiv_2111_05947.convexOn_symmMutualInfoFun_kappa`,
  `Papers.arxiv_2111_05947.convexOn_symmEncoderObjFun_kappa`,
  `Papers.arxiv_2111_05947.convexOn_encoderObj_kappa`,
  `Papers.arxiv_2111_05947.symmEncoderObjFun_le_max_extreme`,
  `Papers.arxiv_2111_05947.exists_pureSymmetricEncoder_bestResponse`: joint convexity of $J^e$
  in $(\kappa_1, \kappa_2) \in [0, 1]^2$ and extreme-point attainment on $\{00, 01, 10, 11\}$.
- `Papers.arxiv_2111_05947.convexOn_symmMutualInfoFun_delta`,
  `Papers.arxiv_2111_05947.convexOn_mutualInfoY_delta`,
  `Papers.arxiv_2111_05947.symmMutualInfoFun_le_one_zero`,
  `Papers.arxiv_2111_05947.mutualInfoY_le_of_isPureAntiDiagDecoder`,
  `Papers.arxiv_2111_05947.mutualInfoY_eq_of_isPureAntiDiagDecoder`: joint convexity of
  $I(Y; \hat{Y})$ in $(\delta_1, \delta_2) \in [0, 1]^2$ and optimality of
  $\delta_1\delta_2 \in \{01, 10\}$.
- `Papers.arxiv_2111_05947.symmMinHamming_le_symmHammingFun`,
  `Papers.arxiv_2111_05947.optDecoderX`,
  `Papers.arxiv_2111_05947.hammingLossX_mkSymmetricEncoder_optDecoderX`,
  `Papers.arxiv_2111_05947.hammingLossX_optDecoderX_eq_and_le`: characterization of the
  distortion-minimizing decoder $\gamma^{d_x}$.
- `Papers.arxiv_2111_05947.isSymmetricPrivacyStackelbergEquilibrium_iff_value`,
  `Papers.arxiv_2111_05947.isSymmetricPrivacyStackelbergEquilibrium_iff_strong`:
  reduced-form characterization and tie-independence of Stackelberg equilibria.

## Source correspondence

- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Section III:
  Lemma 3.2 (``) and Lemma 3.3
  (``, Table I ``).
- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Appendix B
  (``) and Appendix C
  (``, lines 588–631).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_05947

/-! ### Coordinate objectives and induced Stackelberg value -/

section CoordinateObjectives

/-- Closed-form encoder objective $J^e$ for a symmetric encoder as a function of
$(\varepsilon_1, \varepsilon_2, \delta_1, \delta_2, \kappa_1, \kappa_2) \in \mathbb{R}^6$. -/
def symmEncoderObjFun (P : PMF (Bool × Bool)) (ρ ε₁ ε₂ δ₁ δ₂ κ₁ κ₂ : ℝ) : ℝ :=
  symmMutualInfoFun P δ₁ δ₂ κ₁ κ₂ + ρ * symmHammingFun P ε₁ ε₂ κ₁ κ₂

/-- Definitional unfolding of `symmEncoderObjFun`. -/
lemma symmEncoderObjFun_def (P : PMF (Bool × Bool)) (ρ ε₁ ε₂ δ₁ δ₂ κ₁ κ₂ : ℝ) :
    symmEncoderObjFun P ρ ε₁ ε₂ δ₁ δ₂ κ₁ κ₂ =
      symmMutualInfoFun P δ₁ δ₂ κ₁ κ₂ + ρ * symmHammingFun P ε₁ ε₂ κ₁ κ₂ := by rfl

@[simp]
theorem encoderObj_mkSymmetricEncoder (P : PMF (Bool × Bool)) (ρ : ℝ)
    {κ₁ κ₂ ε₁ ε₂ δ₁ δ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (hε₁ : ε₁ ∈ Icc (0 : ℝ) 1) (hε₂ : ε₂ ∈ Icc (0 : ℝ) 1)
    (hδ₁ : δ₁ ∈ Icc (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Icc (0 : ℝ) 1) :
    encoderObj P ρ (mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂)
        (mkDecoder ε₁ ε₂ hε₁ hε₂) (mkDecoder δ₁ δ₂ hδ₁ hδ₂) =
      symmEncoderObjFun P ρ ε₁ ε₂ δ₁ δ₂ κ₁ κ₂ := by
  rw [encoderObj_def, mutualInfoY_mkSymmetricEncoder, hammingLossX_mkSymmetricEncoder,
    symmEncoderObjFun_def]

/-- Auxiliary parameter $\theta(\kappa_1, \kappa_2) = \kappa_1 (a + d) + \kappa_2 (b + c)$. -/
def symmTheta (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) : ℝ :=
  κ₁ * agreeProb P + κ₂ * disagreeProb P

/-- Definitional unfolding of `symmTheta`. -/
lemma symmTheta_def (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmTheta P κ₁ κ₂ = κ₁ * agreeProb P + κ₂ * disagreeProb P := by rfl

theorem symmTheta_nonneg {P : PMF (Bool × Bool)} {κ₁ κ₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) : 0 ≤ symmTheta P κ₁ κ₂ := by
  rw [symmTheta_def, agreeProb_def, disagreeProb_def]
  exact add_nonneg
    (mul_nonneg hκ₁ (add_nonneg (prior00_nonneg P) (prior11_nonneg P)))
    (mul_nonneg hκ₂ (add_nonneg (prior01_nonneg P) (prior10_nonneg P)))

theorem symmTheta_le_one {P : PMF (Bool × Bool)} {κ₁ κ₂ : ℝ}
    (hκ₁ : κ₁ ≤ 1) (hκ₂ : κ₂ ≤ 1) : symmTheta P κ₁ κ₂ ≤ 1 := by
  rw [symmTheta_def]
  have hag : 0 ≤ agreeProb P := by
    rw [agreeProb_def]; exact add_nonneg (prior00_nonneg P) (prior11_nonneg P)
  have hdis : 0 ≤ disagreeProb P := by
    rw [disagreeProb_def]; exact add_nonneg (prior01_nonneg P) (prior10_nonneg P)
  nlinarith [agreeProb_add_disagreeProb P]

theorem symmTheta_mem_Icc {P : PMF (Bool × Bool)} {κ₁ κ₂ : ℝ}
    (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    symmTheta P κ₁ κ₂ ∈ Icc (0 : ℝ) 1 :=
  ⟨symmTheta_nonneg hκ₁.1 hκ₂.1, symmTheta_le_one hκ₁.2 hκ₂.2⟩

/-- Minimum expected Hamming distortion $\min\{a+b, c+d, \theta, 1-\theta\}$ achieved by the
follower best response $\gamma^{d_x}$ for symmetric encoder parameters $(\kappa_1, \kappa_2)$. -/
def symmMinHamming (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) : ℝ :=
  min (min (privateZeroProb P) (privateOneProb P))
    (min (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂))

/-- Definitional unfolding of `symmMinHamming`. -/
lemma symmMinHamming_def (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmMinHamming P κ₁ κ₂ =
      min (min (privateZeroProb P) (privateOneProb P))
        (min (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂)) := by rfl

/-- Leader objective value $J^e$ under follower best responses as a function of
$(\kappa_1, \kappa_2)$. -/
def symmStackelbergValue (P : PMF (Bool × Bool)) (ρ κ₁ κ₂ : ℝ) : ℝ :=
  symmMutualInfoFun P 1 0 κ₁ κ₂ + ρ * symmMinHamming P κ₁ κ₂

/-- Definitional unfolding of `symmStackelbergValue`. -/
lemma symmStackelbergValue_def (P : PMF (Bool × Bool)) (ρ κ₁ κ₂ : ℝ) :
    symmStackelbergValue P ρ κ₁ κ₂ =
      symmMutualInfoFun P 1 0 κ₁ κ₂ + ρ * symmMinHamming P κ₁ κ₂ := by rfl

end CoordinateObjectives

/-! ### Joint convexity of mutual information and encoder objective -/

section JointConvexity

private def mutualInfoKernelFun (q p₁ p₂ : ℝ) : ℝ :=
  binEntropyBits q + binEntropyBits (p₁ + p₂) +
    p₁ * Real.logb 2 p₁ + p₂ * Real.logb 2 p₂ +
    (q - p₁) * Real.logb 2 (q - p₁) + (1 - q - p₂) * Real.logb 2 (1 - q - p₂)

private lemma symmMutualInfoFun_eq_kernel (P : PMF (Bool × Bool)) (δ₁ δ₂ κ₁ κ₂ : ℝ) :
    symmMutualInfoFun P δ₁ δ₂ κ₁ κ₂ =
      mutualInfoKernelFun (publicZeroProb P)
        (prior00 P * (δ₁ * κ₁ + δ₂ * (1 - κ₁)) +
          prior10 P * (δ₁ * (1 - κ₂) + δ₂ * κ₂))
        (prior01 P * (δ₁ * κ₂ + δ₂ * (1 - κ₂)) +
          prior11 P * (δ₁ * (1 - κ₁) + δ₂ * κ₁)) := by
  rw [symmMutualInfoFun_def, mutualInfoKernelFun]

private lemma mul_logb_div_div {x a b : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ b) (ha : 0 < a) :
    x * Real.logb 2 ((x / a) / b) =
      x * Real.logb 2 x - x * Real.logb 2 a - x * Real.logb 2 b := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · have hb : 0 < b := hx_pos.trans_le hxb
    rw [Real.logb_div (div_pos hx_pos ha).ne' hb.ne', Real.logb_div hx_pos.ne' ha.ne']
    ring

private lemma channelMutualInfo_mkBoolPMF_eq {q p₁ p₂ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp₁0 : 0 ≤ p₁) (hp₁q : p₁ ≤ q)
    (hp₂0 : 0 ≤ p₂) (hp₂q : p₂ ≤ 1 - q) (W : DiscreteChannel Bool Bool)
    (hW0 : (W false false).toReal = p₁ / q) (hW1 : (W true false).toReal = p₂ / (1 - q)) :
    channelMutualInfo (mkBoolPMF q hq0.le hq1.le) W = mutualInfoKernelFun q p₁ p₂ := by
  set pY := mkBoolPMF q hq0.le hq1.le
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq1
  have hW0_t : (W false true).toReal = (q - p₁) / q := by
    have hsum := PMF.sum_toReal_eq_one (W false)
    rw [Fintype.sum_bool, hW0] at hsum
    rw [eq_sub_of_add_eq hsum, eq_div_iff hq0.ne', sub_mul, one_mul, div_mul_cancel₀ p₁ hq0.ne']
  have hW1_t : (W true true).toReal = (1 - q - p₂) / (1 - q) := by
    have hsum := PMF.sum_toReal_eq_one (W true)
    rw [Fintype.sum_bool, hW1] at hsum
    rw [eq_sub_of_add_eq hsum, eq_div_iff h1q_pos.ne', sub_mul, one_mul,
      div_mul_cancel₀ p₂ h1q_pos.ne']
  have hout0 : (channelOutputPMF pY W false).toReal = p₁ + p₂ := by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
    simp only [pY, toReal_mkBoolPMF_true, toReal_mkBoolPMF_false, hW1, hW0]
    rw [mul_div_cancel₀ p₂ h1q_pos.ne', mul_div_cancel₀ p₁ hq0.ne', add_comm]
  have hout1 : (channelOutputPMF pY W true).toReal = 1 - (p₁ + p₂) := by
    have hsum := PMF.sum_toReal_eq_one (channelOutputPMF pY W)
    rw [Fintype.sum_bool, hout0] at hsum
    linarith
  rw [channelMutualInfo_eq_sum, Fintype.sum_bool]
  simp only [Fintype.sum_bool, pY, toReal_mkBoolPMF_true, toReal_mkBoolPMF_false,
    hW0, hW1, hW0_t, hW1_t, hout0, hout1]
  have hq_mul0 : q * (p₁ / q) = p₁ := mul_div_cancel₀ p₁ hq0.ne'
  have hq_mul1 : q * ((q - p₁) / q) = q - p₁ := mul_div_cancel₀ (q - p₁) hq0.ne'
  have h1q_mul0 : (1 - q) * (p₂ / (1 - q)) = p₂ := mul_div_cancel₀ p₂ h1q_pos.ne'
  have h1q_mul1 : (1 - q) * ((1 - q - p₂) / (1 - q)) = 1 - q - p₂ :=
    mul_div_cancel₀ (1 - q - p₂) h1q_pos.ne'
  rw [hq_mul0, hq_mul1, h1q_mul0, h1q_mul1,
    mul_logb_div_div hp₁0 (le_add_of_nonneg_right hp₂0) hq0,
    mul_logb_div_div (sub_nonneg.2 hp₁q) (by linarith) hq0,
    mul_logb_div_div hp₂0 (le_add_of_nonneg_left hp₁0) h1q_pos,
    mul_logb_div_div (sub_nonneg.2 hp₂q) (by linarith) h1q_pos,
    mutualInfoKernelFun, binEntropyBits_eq_logb q, binEntropyBits_eq_logb (p₁ + p₂)]
  ring

private lemma mutualInfoKernelFun_convex {q p₁ p₂ p₁' p₂' u v : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp₁0 : 0 ≤ p₁) (hp₁q : p₁ ≤ q) (hp₂0 : 0 ≤ p₂) (hp₂q : p₂ ≤ 1 - q)
    (hp₁0' : 0 ≤ p₁') (hp₁q' : p₁' ≤ q) (hp₂0' : 0 ≤ p₂') (hp₂q' : p₂' ≤ 1 - q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    mutualInfoKernelFun q (u * p₁ + v * p₁') (u * p₂ + v * p₂') ≤
      u * mutualInfoKernelFun q p₁ p₂ + v * mutualInfoKernelFun q p₁' p₂' := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · have hp₁z : p₁ = 0 := le_antisymm hp₁q hp₁0
    have hp₁z' : p₁' = 0 := le_antisymm hp₁q' hp₁0'
    subst hp₁z hp₁z'
    have hzero : ∀ x : ℝ, mutualInfoKernelFun 0 0 x = 0 := fun x ↦ by
      simp [mutualInfoKernelFun, binEntropyBits_eq_logb x]
    simp [hzero]
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt1
  · have hp₂z : p₂ = 0 := le_antisymm (by linarith) hp₂0
    have hp₂z' : p₂' = 0 := le_antisymm (by linarith) hp₂0'
    subst hp₂z hp₂z'
    have hone : ∀ x : ℝ, mutualInfoKernelFun 1 x 0 = 0 := fun x ↦ by
      simp [mutualInfoKernelFun, binEntropyBits_eq_logb x]
    simp [hone]
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq_lt1
  have hw₁ : p₁ / q ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hp₁0 hq_pos.le, div_le_one_of_le₀ hp₁q hq_pos.le⟩
  have hw₂ : p₂ / (1 - q) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hp₂0 h1q_pos.le, div_le_one_of_le₀ hp₂q h1q_pos.le⟩
  have hw₁' : p₁' / q ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hp₁0' hq_pos.le, div_le_one_of_le₀ hp₁q' hq_pos.le⟩
  have hw₂' : p₂' / (1 - q) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hp₂0' h1q_pos.le, div_le_one_of_le₀ hp₂q' h1q_pos.le⟩
  set pY := mkBoolPMF q hq0 hq1
  set W₁ := mkDecoder (p₁ / q) (p₂ / (1 - q)) hw₁ hw₂
  set W₂ := mkDecoder (p₁' / q) (p₂' / (1 - q)) hw₁' hw₂'
  let a : ℝ≥0 := ⟨u, hu⟩
  let b : ℝ≥0 := ⟨v, hv⟩
  have hab : a + b = 1 := by ext; exact huv
  have hmix0 : (channelMix hab W₁ W₂ false false).toReal = (u * p₁ + v * p₁') / q := by
    rw [channelMix_apply, PMF.mix_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      ← decProb0_def W₁, ← decProb0_def W₂, decProb0_mkDecoder, decProb0_mkDecoder]
    change (u : ℝ) * (p₁ / q) + (v : ℝ) * (p₁' / q) = (u * p₁ + v * p₁') / q
    ring
  have hmix1 : (channelMix hab W₁ W₂ true false).toReal = (u * p₂ + v * p₂') / (1 - q) := by
    rw [channelMix_apply, PMF.mix_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      ← decProb1_def W₁, ← decProb1_def W₂, decProb1_mkDecoder, decProb1_mkDecoder]
    change (u : ℝ) * (p₂ / (1 - q)) + (v : ℝ) * (p₂' / (1 - q)) = (u * p₂ + v * p₂') / (1 - q)
    ring
  have hp₁m0 : 0 ≤ u * p₁ + v * p₁' := add_nonneg (mul_nonneg hu hp₁0) (mul_nonneg hv hp₁0')
  have hp₁mq : u * p₁ + v * p₁' ≤ q := by nlinarith
  have hp₂m0 : 0 ≤ u * p₂ + v * p₂' := add_nonneg (mul_nonneg hu hp₂0) (mul_nonneg hv hp₂0')
  have hp₂mq : u * p₂ + v * p₂' ≤ 1 - q := by nlinarith
  have hW₁0 : (W₁ false false).toReal = p₁ / q := by
    rw [← decProb0_def W₁]; exact decProb0_mkDecoder _ _ hw₁ hw₂
  have hW₁1 : (W₁ true false).toReal = p₂ / (1 - q) := by
    rw [← decProb1_def W₁]; exact decProb1_mkDecoder _ _ hw₁ hw₂
  have hW₂0 : (W₂ false false).toReal = p₁' / q := by
    rw [← decProb0_def W₂]; exact decProb0_mkDecoder _ _ hw₁' hw₂'
  have hW₂1 : (W₂ true false).toReal = p₂' / (1 - q) := by
    rw [← decProb1_def W₂]; exact decProb1_mkDecoder _ _ hw₁' hw₂'
  have hcm := channelMutualInfo_channelMix_le hab pY W₁ W₂
  rw [channelMutualInfo_mkBoolPMF_eq hq_pos hq_lt1 hp₁m0 hp₁mq hp₂m0 hp₂mq _ hmix0 hmix1,
    channelMutualInfo_mkBoolPMF_eq hq_pos hq_lt1 hp₁0 hp₁q hp₂0 hp₂q W₁ hW₁0 hW₁1,
    channelMutualInfo_mkBoolPMF_eq hq_pos hq_lt1 hp₁0' hp₁q' hp₂0' hp₂q' W₂ hW₂0 hW₂1] at hcm
  exact hcm

/-- Joint convexity of base-$2$ mutual information $I(Y; \hat{Y})$ in $(\kappa_1, \kappa_2) \in
[0, 1]^2$ for symmetric encoders. -/
theorem convexOn_symmMutualInfoFun_kappa (P : PMF (Bool × Bool))
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Icc (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (fun κ : ℝ × ℝ ↦ symmMutualInfoFun P δ₁ δ₂ κ.1 κ.2) := by
  refine ⟨(convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1), fun κ hκ κ' hκ' u v hu hv huv ↦ ?_⟩
  rcases κ with ⟨κ₁, κ₂⟩
  rcases κ' with ⟨κ₁', κ₂'⟩
  rcases hκ with ⟨hκ₁, hκ₂⟩
  rcases hκ' with ⟨hκ₁', hκ₂'⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [symmMutualInfoFun_eq_kernel, symmMutualInfoFun_eq_kernel, symmMutualInfoFun_eq_kernel]
  set γe := mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂
  set γe' := mkSymmetricEncoder κ₁' κ₂' hκ₁' hκ₂'
  set γdy := mkDecoder δ₁ δ₂ hδ₁ hδ₂
  have hp₁_nn : 0 ≤ jointYYhat00 P γe γdy := jointYYhat00_nonneg P γe γdy
  have hp₁_le : jointYYhat00 P γe γdy ≤ publicZeroProb P :=
    jointYYhat00_le_publicZeroProb P γe γdy
  have hp₂_nn : 0 ≤ jointYYhat10 P γe γdy := jointYYhat10_nonneg P γe γdy
  have hp₂_le : jointYYhat10 P γe γdy ≤ 1 - publicZeroProb P :=
    jointYYhat10_le_one_sub_publicZeroProb P γe γdy
  have hp₁_nn' : 0 ≤ jointYYhat00 P γe' γdy := jointYYhat00_nonneg P γe' γdy
  have hp₁_le' : jointYYhat00 P γe' γdy ≤ publicZeroProb P :=
    jointYYhat00_le_publicZeroProb P γe' γdy
  have hp₂_nn' : 0 ≤ jointYYhat10 P γe' γdy := jointYYhat10_nonneg P γe' γdy
  have hp₂_le' : jointYYhat10 P γe' γdy ≤ 1 - publicZeroProb P :=
    jointYYhat10_le_one_sub_publicZeroProb P γe' γdy
  simp only [jointYYhat00_def, jointYYhat10_def, effYProb00_def, effYProb01_def, effYProb10_def,
    effYProb11_def, γe, γe', γdy, encProb00_mkSymmetricEncoder, encProb01_mkSymmetricEncoder,
    encProb10_mkSymmetricEncoder, encProb11_mkSymmetricEncoder,
    decProb0_mkDecoder, decProb1_mkDecoder, sub_sub_cancel]
    at hp₁_nn hp₁_le hp₂_nn hp₂_le hp₁_nn' hp₁_le' hp₂_nn' hp₂_le'
  have hlin : ∀ c₁ c₂ : ℝ,
      δ₁ * (u * c₁ + v * c₂) + δ₂ * (1 - (u * c₁ + v * c₂)) =
        u * (δ₁ * c₁ + δ₂ * (1 - c₁)) + v * (δ₁ * c₂ + δ₂ * (1 - c₂)) := fun c₁ c₂ ↦ by
    rw [show 1 - (u * c₁ + v * c₂) = (u + v) - (u * c₁ + v * c₂) by rw [huv]]
    ring
  have h1sub : ∀ c₁ c₂ : ℝ, 1 - (u * c₁ + v * c₂) = u * (1 - c₁) + v * (1 - c₂) :=
    fun c₁ c₂ ↦ by
      rw [show 1 - (u * c₁ + v * c₂) = (u + v) - (u * c₁ + v * c₂) by rw [huv]]
      ring
  have hcomb1 :
      prior00 P * (δ₁ * (u * κ₁ + v * κ₁') + δ₂ * (1 - (u * κ₁ + v * κ₁'))) +
        prior10 P * (δ₁ * (1 - (u * κ₂ + v * κ₂')) + δ₂ * (u * κ₂ + v * κ₂')) =
      u * (prior00 P * (δ₁ * κ₁ + δ₂ * (1 - κ₁)) + prior10 P * (δ₁ * (1 - κ₂) + δ₂ * κ₂)) +
        v * (prior00 P * (δ₁ * κ₁' + δ₂ * (1 - κ₁')) +
          prior10 P * (δ₁ * (1 - κ₂') + δ₂ * κ₂')) := by
    rw [hlin κ₁ κ₁', h1sub κ₂ κ₂']
    ring
  have hcomb2 :
      prior01 P * (δ₁ * (u * κ₂ + v * κ₂') + δ₂ * (1 - (u * κ₂ + v * κ₂'))) +
        prior11 P * (δ₁ * (1 - (u * κ₁ + v * κ₁')) + δ₂ * (u * κ₁ + v * κ₁')) =
      u * (prior01 P * (δ₁ * κ₂ + δ₂ * (1 - κ₂)) + prior11 P * (δ₁ * (1 - κ₁) + δ₂ * κ₁)) +
        v * (prior01 P * (δ₁ * κ₂' + δ₂ * (1 - κ₂')) +
          prior11 P * (δ₁ * (1 - κ₁') + δ₂ * κ₁')) := by
    rw [hlin κ₂ κ₂', h1sub κ₁ κ₁']
    ring
  rw [hcomb1, hcomb2]
  exact mutualInfoKernelFun_convex (publicZeroProb_nonneg P) (publicZeroProb_le_one P)
    hp₁_nn hp₁_le hp₂_nn hp₂_le hp₁_nn' hp₁_le' hp₂_nn' hp₂_le' hu hv huv

/-- For fixed decoder parameters $(\varepsilon_1, \varepsilon_2)$ and $(\delta_1, \delta_2) \in
[0, 1]^2$, the symmetric encoder objective $J^e$ is jointly convex in
$(\kappa_1, \kappa_2) \in [0, 1]^2$. -/
theorem convexOn_symmEncoderObjFun_kappa (P : PMF (Bool × Bool)) (ρ : ℝ)
    {ε₁ ε₂ δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Icc (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (fun κ : ℝ × ℝ ↦ symmEncoderObjFun P ρ ε₁ ε₂ δ₁ δ₂ κ.1 κ.2) := by
  refine ⟨(convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1), fun κ hκ κ' hκ' u v hu hv huv ↦ ?_⟩
  rcases κ with ⟨κ₁, κ₂⟩
  rcases κ' with ⟨κ₁', κ₂'⟩
  have hmi := (convexOn_symmMutualInfoFun_kappa P hδ₁ hδ₂).2 hκ hκ' hu hv huv
  have hham :
      symmHammingFun P ε₁ ε₂ (u * κ₁ + v * κ₁') (u * κ₂ + v * κ₂') =
        u * symmHammingFun P ε₁ ε₂ κ₁ κ₂ + v * symmHammingFun P ε₁ ε₂ κ₁' κ₂' := by
    simp only [symmHammingFun_def]
    conv_lhs => rw [← one_mul (privateZeroProb P), ← one_mul (privateOneProb P), ← huv]
    ring
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, symmEncoderObjFun_def] at hmi ⊢
  rw [hham]
  linarith

/-- For fixed decoder channels $\gamma^{d_x}$ and $\gamma^{d_y}$, the symmetric encoder objective
is jointly convex in $(\kappa_1, \kappa_2) \in [0, 1]^2$. -/
theorem convexOn_encoderObj_kappa (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γdx γdy : DiscreteChannel Bool Bool) :
    ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (fun κ : ℝ × ℝ ↦
        if h : κ.1 ∈ Icc (0 : ℝ) 1 ∧ κ.2 ∈ Icc (0 : ℝ) 1 then
          encoderObj P ρ (mkSymmetricEncoder κ.1 κ.2 h.1 h.2) γdx γdy
        else 0) := by
  refine ⟨(convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1), fun κ hκ κ' hκ' u v hu hv huv ↦ ?_⟩
  have hcomb : u • κ + v • κ' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1) hκ hκ' hu hv huv
  have hconv := (convexOn_symmEncoderObjFun_kappa P ρ (ε₁ := decProb0 γdx) (ε₂ := decProb1 γdx)
    (decProb0_mem_Icc γdy) (decProb1_mem_Icc γdy)).2 hκ hκ' hu hv huv
  dsimp only at hconv ⊢
  rw [dite_eq_left_of_eq_true (eq_true ⟨hcomb.1, hcomb.2⟩),
    dite_eq_left_of_eq_true (eq_true ⟨hκ.1, hκ.2⟩),
    dite_eq_left_of_eq_true (eq_true ⟨hκ'.1, hκ'.2⟩)]
  have heval : ∀ (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1),
      encoderObj P ρ (mkSymmetricEncoder p₁ p₂ hp₁ hp₂) γdx γdy =
        symmEncoderObjFun P ρ (decProb0 γdx) (decProb1 γdx)
          (decProb0 γdy) (decProb1 γdy) p₁ p₂ := fun p₁ p₂ hp₁ hp₂ ↦ by
    conv_lhs => rw [eq_mkDecoder γdx, eq_mkDecoder γdy]
    exact encoderObj_mkSymmetricEncoder P ρ hp₁ hp₂
      (decProb0_mem_Icc γdx) (decProb1_mem_Icc γdx)
      (decProb0_mem_Icc γdy) (decProb1_mem_Icc γdy)
  rw [heval _ _ hcomb.1 hcomb.2, heval _ _ hκ.1 hκ.2, heval _ _ hκ'.1 hκ'.2]
  exact hconv

/-- Channel-level convexity of the encoder objective $J^e$ along convex mixtures of symmetric
encoder channels. -/
theorem encoderObj_channelMix_le (P : PMF (Bool × Bool)) (ρ : ℝ)
    {a b : ℝ≥0} (hab : a + b = 1)
    {γe γe' : DiscreteChannel (Bool × Bool) Bool}
    (hsym : IsSymmetricEncoder γe) (hsym' : IsSymmetricEncoder γe')
    (γdx γdy : DiscreteChannel Bool Bool) :
    IsSymmetricEncoder (channelMix hab γe γe') ∧
      encoderObj P ρ (channelMix hab γe γe') γdx γdy ≤
        (a : ℝ) * encoderObj P ρ γe γdx γdy + (b : ℝ) * encoderObj P ρ γe' γdx γdy := by
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hmix_prob : ∀ xy z,
      (channelMix hab γe γe' xy z).toReal =
        (a : ℝ) * (γe xy z).toReal + (b : ℝ) * (γe' xy z).toReal := fun xy z ↦ by
    rw [channelMix_apply, PMF.mix_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  have hsym_mix : IsSymmetricEncoder (channelMix hab γe γe') := by
    rw [isSymmetricEncoder_iff] at hsym hsym' ⊢
    rw [encProb10_def, encProb01_def, encProb11_def, encProb00_def,
      hmix_prob, hmix_prob, hmix_prob, hmix_prob]
    simp_rw [← encProb10_def, ← encProb01_def, ← encProb11_def, ← encProb00_def]
    rw [hsym.1, hsym'.1, hsym.2, hsym'.2]
    exact ⟨by linarith [habR], by linarith [habR]⟩
  refine ⟨hsym_mix, ?_⟩
  have h00 : encProb00 (channelMix hab γe γe') =
      (a : ℝ) * encProb00 γe + (b : ℝ) * encProb00 γe' := by
    rw [encProb00_def, encProb00_def, encProb00_def, hmix_prob]
  have h01 : encProb01 (channelMix hab γe γe') =
      (a : ℝ) * encProb01 γe + (b : ℝ) * encProb01 γe' := by
    rw [encProb01_def, encProb01_def, encProb01_def, hmix_prob]
  have hmem := mk_mem_prod (encProb00_mem_Icc γe) (encProb01_mem_Icc γe)
  have hmem' := mk_mem_prod (encProb00_mem_Icc γe') (encProb01_mem_Icc γe')
  have hcomb : (a : ℝ) • (encProb00 γe, encProb01 γe) +
      (b : ℝ) • (encProb00 γe', encProb01 γe') ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1) hmem hmem'
      (NNReal.coe_nonneg a) (NNReal.coe_nonneg b) habR
  have hconv := (convexOn_encoderObj_kappa P ρ γdx γdy).2 hmem hmem'
    (NNReal.coe_nonneg a) (NNReal.coe_nonneg b) habR
  dsimp only at hconv
  rw [dite_eq_left_of_eq_true (eq_true ⟨hcomb.1, hcomb.2⟩),
    dite_eq_left_of_eq_true (eq_true ⟨hmem.1, hmem.2⟩),
    dite_eq_left_of_eq_true (eq_true ⟨hmem'.1, hmem'.2⟩)] at hconv
  have hmk : mkSymmetricEncoder
      ((a : ℝ) • (encProb00 γe, encProb01 γe) + (b : ℝ) • (encProb00 γe', encProb01 γe')).1
      ((a : ℝ) • (encProb00 γe, encProb01 γe) + (b : ℝ) • (encProb00 γe', encProb01 γe')).2
      hcomb.1 hcomb.2 = channelMix hab γe γe' := by
    conv_rhs => rw [eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym_mix]
    congr 1 <;> simp [h00, h01]
  rw [hmk, ← eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym,
    ← eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym'] at hconv
  simpa only [smul_eq_mul] using hconv

/-- Any jointly convex function on $[0, 1]^2$ is bounded above by its maximum at the four corners
$(0, 0), (0, 1), (1, 0), (1, 1)$. -/
theorem convexOn_Icc_prod_le_extreme {f : ℝ × ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) f)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    f (x, y) ≤ max (max (f (0, 0)) (f (0, 1))) (max (f (1, 0)) (f (1, 1))) := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h11 : ((1 : ℝ), (1 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  have h0y : ((0 : ℝ), y) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨⟨le_rfl, zero_le_one⟩, hy⟩
  have h1y : ((1 : ℝ), y) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨⟨zero_le_one, le_rfl⟩, hy⟩
  have hy0 : 0 ≤ 1 - y := sub_nonneg.2 hy.2
  have hx0 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have hf0y : f (0, y) ≤ max (f (0, 0)) (f (0, 1)) := by
    have h := hf.2 h00 h01 hy0 hy.1 (sub_add_cancel 1 y)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, mul_one,
      zero_add] at h
    calc f (0, y)
        ≤ (1 - y) * f (0, 0) + y * f (0, 1) := h
      _ ≤ (1 - y) * max (f (0, 0)) (f (0, 1)) + y * max (f (0, 0)) (f (0, 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hy0)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hy.1)
      _ = max (f (0, 0)) (f (0, 1)) := by ring
  have hf1y : f (1, y) ≤ max (f (1, 0)) (f (1, 1)) := by
    have h := hf.2 h10 h11 hy0 hy.1 (sub_add_cancel 1 y)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, zero_add,
      sub_add_cancel] at h
    calc f (1, y)
        ≤ (1 - y) * f (1, 0) + y * f (1, 1) := h
      _ ≤ (1 - y) * max (f (1, 0)) (f (1, 1)) + y * max (f (1, 0)) (f (1, 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hy0)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hy.1)
      _ = max (f (1, 0)) (f (1, 1)) := by ring
  have hfxy := hf.2 h0y h1y hx0 hx.1 (sub_add_cancel 1 x)
  have hxy_eq : (1 - x) • ((0 : ℝ), y) + x • ((1 : ℝ), y) = (x, y) :=
    Prod.ext (by simp) (by simp; ring)
  rw [hxy_eq] at hfxy
  set M₀ := max (f (0, 0)) (f (0, 1))
  set M₁ := max (f (1, 0)) (f (1, 1))
  calc f (x, y)
      ≤ (1 - x) * f (0, y) + x * f (1, y) := hfxy
    _ ≤ (1 - x) * M₀ + x * M₁ :=
        add_le_add (mul_le_mul_of_nonneg_left hf0y hx0) (mul_le_mul_of_nonneg_left hf1y hx.1)
    _ ≤ (1 - x) * max M₀ M₁ + x * max M₀ M₁ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left M₀ M₁) hx0)
          (mul_le_mul_of_nonneg_left (le_max_right M₀ M₁) hx.1)
    _ = max M₀ M₁ := by ring

/-- For all $(\kappa_1, \kappa_2) \in [0, 1]^2$, the symmetric encoder objective
$J^e(\kappa_1, \kappa_2)$ is bounded above by the maximum over the four pure vertices
$\kappa_1\kappa_2 \in \{00, 01, 10, 11\}$. -/
theorem symmEncoderObjFun_le_max_extreme (P : PMF (Bool × Bool)) (ρ : ℝ)
    {ε₁ ε₂ δ₁ δ₂ κ₁ κ₂ : ℝ} (hδ₁ : δ₁ ∈ Icc (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Icc (0 : ℝ) 1)
    (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    symmEncoderObjFun P ρ ε₁ ε₂ δ₁ δ₂ κ₁ κ₂ ≤
      max (max (symmEncoderObjFun P ρ ε₁ ε₂ δ₁ δ₂ 0 0)
               (symmEncoderObjFun P ρ ε₁ ε₂ δ₁ δ₂ 0 1))
          (max (symmEncoderObjFun P ρ ε₁ ε₂ δ₁ δ₂ 1 0)
               (symmEncoderObjFun P ρ ε₁ ε₂ δ₁ δ₂ 1 1)) :=
  convexOn_Icc_prod_le_extreme (convexOn_symmEncoderObjFun_kappa P ρ hδ₁ hδ₂) hκ₁ hκ₂

/-- For any decoder pair $(\gamma^{d_x}, \gamma^{d_y})$, there exists a deterministic symmetric
encoder $\gamma^{e,*} \in \{00, 01, 10, 11\}$ maximizing $J^e(\gamma^e, \gamma^{d_x}, \gamma^{d_y})$
over all symmetric encoders. -/
theorem exists_pureSymmetricEncoder_bestResponse (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γdx γdy : DiscreteChannel Bool Bool) :
    ∃ γe : DiscreteChannel (Bool × Bool) Bool,
      IsPureSymmetricEncoder γe ∧
        ∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
          encoderObj P ρ γe' γdx γdy ≤ encoderObj P ρ γe γdx γdy := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let e00 := mkSymmetricEncoder 0 0 h0 h0
  let e01 := mkSymmetricEncoder 0 1 h0 h1
  let e10 := mkSymmetricEncoder 1 0 h1 h0
  let e11 := mkSymmetricEncoder 1 1 h1 h1
  have hpure : ∀ {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1),
      (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      IsPureSymmetricEncoder (mkSymmetricEncoder a b ha hb) := fun ha hb ha01 hb01 ↦ by
    simp [isPureSymmetricEncoder_iff, ha01, hb01]
  have hall : ∀ e : DiscreteChannel (Bool × Bool) Bool,
      (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
        encoderObj P ρ γe' γdx γdy ≤ encoderObj P ρ e γdx γdy) ↔
      (encoderObj P ρ e00 γdx γdy ≤ encoderObj P ρ e γdx γdy ∧
       encoderObj P ρ e01 γdx γdy ≤ encoderObj P ρ e γdx γdy ∧
       encoderObj P ρ e10 γdx γdy ≤ encoderObj P ρ e γdx γdy ∧
       encoderObj P ρ e11 γdx γdy ≤ encoderObj P ρ e γdx γdy) := fun e ↦ by
    refine ⟨fun h ↦ ⟨h e00 (isSymmetricEncoder_mkSymmetricEncoder 0 0 h0 h0),
      h e01 (isSymmetricEncoder_mkSymmetricEncoder 0 1 h0 h1),
      h e10 (isSymmetricEncoder_mkSymmetricEncoder 1 0 h1 h0),
      h e11 (isSymmetricEncoder_mkSymmetricEncoder 1 1 h1 h1)⟩, ?_⟩
    rintro ⟨h00, h01, h10, h11⟩ γe' hsym'
    rw [eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym', eq_mkDecoder γdx, eq_mkDecoder γdy,
      encoderObj_mkSymmetricEncoder]
    have hmax := symmEncoderObjFun_le_max_extreme P ρ
      (ε₁ := decProb0 γdx) (ε₂ := decProb1 γdx)
      (decProb0_mem_Icc γdy) (decProb1_mem_Icc γdy)
      (encProb00_mem_Icc γe') (encProb01_mem_Icc γe')
    simp only [e00, e01, e10, e11, eq_mkDecoder γdx, eq_mkDecoder γdy,
      encoderObj_mkSymmetricEncoder, decProb0_mkDecoder, decProb1_mkDecoder] at h00 h01 h10 h11
    exact hmax.trans (max_le (max_le h00 h01) (max_le h10 h11))
  rcases le_total (encoderObj P ρ e00 γdx γdy) (encoderObj P ρ e01 γdx γdy) with hA | hA <;>
  rcases le_total (encoderObj P ρ e10 γdx γdy) (encoderObj P ρ e11 γdx γdy) with hB | hB
  · rcases le_total (encoderObj P ρ e01 γdx γdy) (encoderObj P ρ e11 γdx γdy) with hC | hC
    · exact ⟨e11, hpure h1 h1 (Or.inr rfl) (Or.inr rfl),
        (hall e11).2 ⟨hA.trans hC, hC, hB, le_rfl⟩⟩
    · exact ⟨e01, hpure h0 h1 (Or.inl rfl) (Or.inr rfl),
        (hall e01).2 ⟨hA, le_rfl, hB.trans hC, hC⟩⟩
  · rcases le_total (encoderObj P ρ e01 γdx γdy) (encoderObj P ρ e10 γdx γdy) with hC | hC
    · exact ⟨e10, hpure h1 h0 (Or.inr rfl) (Or.inl rfl),
        (hall e10).2 ⟨hA.trans hC, hC, le_rfl, hB⟩⟩
    · exact ⟨e01, hpure h0 h1 (Or.inl rfl) (Or.inr rfl),
        (hall e01).2 ⟨hA, le_rfl, hC, hB.trans hC⟩⟩
  · rcases le_total (encoderObj P ρ e00 γdx γdy) (encoderObj P ρ e11 γdx γdy) with hC | hC
    · exact ⟨e11, hpure h1 h1 (Or.inr rfl) (Or.inr rfl),
        (hall e11).2 ⟨hC, hA.trans hC, hB, le_rfl⟩⟩
    · exact ⟨e00, hpure h0 h0 (Or.inl rfl) (Or.inl rfl),
        (hall e00).2 ⟨le_rfl, hA, hB.trans hC, hC⟩⟩
  · rcases le_total (encoderObj P ρ e00 γdx γdy) (encoderObj P ρ e10 γdx γdy) with hC | hC
    · exact ⟨e10, hpure h1 h0 (Or.inr rfl) (Or.inl rfl),
        (hall e10).2 ⟨hC, hA.trans hC, le_rfl, hB⟩⟩
    · exact ⟨e00, hpure h0 h0 (Or.inl rfl) (Or.inl rfl),
        (hall e00).2 ⟨le_rfl, hA, hC, hB.trans hC⟩⟩

/-- For fixed symmetric encoder parameters $(\kappa_1, \kappa_2) \in [0, 1]^2$, the mutual
information $I(Y; \hat{Y})$ is jointly convex in $(\delta_1, \delta_2) \in [0, 1]^2$. -/
theorem convexOn_symmMutualInfoFun_delta (P : PMF (Bool × Bool))
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (fun δ : ℝ × ℝ ↦ symmMutualInfoFun P δ.1 δ.2 κ₁ κ₂) := by
  refine ⟨(convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1), fun δ hδ δ' hδ' u v hu hv huv ↦ ?_⟩
  rcases δ with ⟨δ₁, δ₂⟩
  rcases δ' with ⟨δ₁', δ₂'⟩
  rcases hδ with ⟨hδ₁, hδ₂⟩
  rcases hδ' with ⟨hδ₁', hδ₂'⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [symmMutualInfoFun_eq_kernel, symmMutualInfoFun_eq_kernel, symmMutualInfoFun_eq_kernel]
  set γe := mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂
  set γdy := mkDecoder δ₁ δ₂ hδ₁ hδ₂
  set γdy' := mkDecoder δ₁' δ₂' hδ₁' hδ₂'
  have hp₁_nn : 0 ≤ jointYYhat00 P γe γdy := jointYYhat00_nonneg P γe γdy
  have hp₁_le : jointYYhat00 P γe γdy ≤ publicZeroProb P :=
    jointYYhat00_le_publicZeroProb P γe γdy
  have hp₂_nn : 0 ≤ jointYYhat10 P γe γdy := jointYYhat10_nonneg P γe γdy
  have hp₂_le : jointYYhat10 P γe γdy ≤ 1 - publicZeroProb P :=
    jointYYhat10_le_one_sub_publicZeroProb P γe γdy
  have hp₁_nn' : 0 ≤ jointYYhat00 P γe γdy' := jointYYhat00_nonneg P γe γdy'
  have hp₁_le' : jointYYhat00 P γe γdy' ≤ publicZeroProb P :=
    jointYYhat00_le_publicZeroProb P γe γdy'
  have hp₂_nn' : 0 ≤ jointYYhat10 P γe γdy' := jointYYhat10_nonneg P γe γdy'
  have hp₂_le' : jointYYhat10 P γe γdy' ≤ 1 - publicZeroProb P :=
    jointYYhat10_le_one_sub_publicZeroProb P γe γdy'
  simp only [jointYYhat00_def, jointYYhat10_def, effYProb00_def, effYProb01_def, effYProb10_def,
    effYProb11_def, γe, γdy, γdy', encProb00_mkSymmetricEncoder, encProb01_mkSymmetricEncoder,
    encProb10_mkSymmetricEncoder, encProb11_mkSymmetricEncoder,
    decProb0_mkDecoder, decProb1_mkDecoder, sub_sub_cancel]
    at hp₁_nn hp₁_le hp₂_nn hp₂_le hp₁_nn' hp₁_le' hp₂_nn' hp₂_le'
  have hcomb1 :
      prior00 P * ((u * δ₁ + v * δ₁') * κ₁ + (u * δ₂ + v * δ₂') * (1 - κ₁)) +
        prior10 P * ((u * δ₁ + v * δ₁') * (1 - κ₂) + (u * δ₂ + v * δ₂') * κ₂) =
      u * (prior00 P * (δ₁ * κ₁ + δ₂ * (1 - κ₁)) + prior10 P * (δ₁ * (1 - κ₂) + δ₂ * κ₂)) +
        v * (prior00 P * (δ₁' * κ₁ + δ₂' * (1 - κ₁)) +
          prior10 P * (δ₁' * (1 - κ₂) + δ₂' * κ₂)) := by ring
  have hcomb2 :
      prior01 P * ((u * δ₁ + v * δ₁') * κ₂ + (u * δ₂ + v * δ₂') * (1 - κ₂)) +
        prior11 P * ((u * δ₁ + v * δ₁') * (1 - κ₁) + (u * δ₂ + v * δ₂') * κ₁) =
      u * (prior01 P * (δ₁ * κ₂ + δ₂ * (1 - κ₂)) + prior11 P * (δ₁ * (1 - κ₁) + δ₂ * κ₁)) +
        v * (prior01 P * (δ₁' * κ₂ + δ₂' * (1 - κ₂)) +
          prior11 P * (δ₁' * (1 - κ₁) + δ₂' * κ₁)) := by ring
  rw [hcomb1, hcomb2]
  exact mutualInfoKernelFun_convex (publicZeroProb_nonneg P) (publicZeroProb_le_one P)
    hp₁_nn hp₁_le hp₂_nn hp₂_le hp₁_nn' hp₁_le' hp₂_nn' hp₂_le' hu hv huv

/-- For any symmetric encoder channel $\gamma^e$, the mutual information $I(Y; \hat{Y})$ is jointly
convex in the public-message decoder parameters $(\delta_1, \delta_2) \in [0, 1]^2$. -/
theorem convexOn_mutualInfoY_delta (P : PMF (Bool × Bool))
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe) :
    ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (fun δ : ℝ × ℝ ↦
        if h : δ.1 ∈ Icc (0 : ℝ) 1 ∧ δ.2 ∈ Icc (0 : ℝ) 1 then
          mutualInfoY P γe (mkDecoder δ.1 δ.2 h.1 h.2)
        else 0) := by
  refine ⟨(convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1), fun δ hδ δ' hδ' u v hu hv huv ↦ ?_⟩
  have hcomb : u • δ + v • δ' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1) hδ hδ' hu hv huv
  have hconv := (convexOn_symmMutualInfoFun_delta P
    (encProb00_mem_Icc γe) (encProb01_mem_Icc γe)).2 hδ hδ' hu hv huv
  dsimp only at hconv ⊢
  rw [dite_eq_left_of_eq_true (eq_true ⟨hcomb.1, hcomb.2⟩),
    dite_eq_left_of_eq_true (eq_true ⟨hδ.1, hδ.2⟩),
    dite_eq_left_of_eq_true (eq_true ⟨hδ'.1, hδ'.2⟩)]
  have heval : ∀ (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1),
      mutualInfoY P γe (mkDecoder p₁ p₂ hp₁ hp₂) =
        symmMutualInfoFun P p₁ p₂ (encProb00 γe) (encProb01 γe) := fun p₁ p₂ hp₁ hp₂ ↦ by
    conv_lhs => rw [eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym]
    exact mutualInfoY_mkSymmetricEncoder P (encProb00_mem_Icc γe) (encProb01_mem_Icc γe) hp₁ hp₂
  rw [heval _ _ hcomb.1 hcomb.2, heval _ _ hδ.1 hδ.2, heval _ _ hδ'.1 hδ'.2]
  exact hconv

/-- Channel-level convexity of $I(Y; \hat{Y})$ along convex mixtures of public-message decoder
channels for a symmetric encoder $\gamma^e$. -/
theorem mutualInfoY_channelMix_le (P : PMF (Bool × Bool))
    {a b : ℝ≥0} (hab : a + b = 1)
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (γdy γdy' : DiscreteChannel Bool Bool) :
    mutualInfoY P γe (channelMix hab γdy γdy') ≤
      (a : ℝ) * mutualInfoY P γe γdy + (b : ℝ) * mutualInfoY P γe γdy' := by
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hmix_prob : ∀ z yhat,
      (channelMix hab γdy γdy' z yhat).toReal =
        (a : ℝ) * (γdy z yhat).toReal + (b : ℝ) * (γdy' z yhat).toReal := fun z yhat ↦ by
    rw [channelMix_apply, PMF.mix_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  have h0 : decProb0 (channelMix hab γdy γdy') =
      (a : ℝ) * decProb0 γdy + (b : ℝ) * decProb0 γdy' := by
    rw [decProb0_def, decProb0_def, decProb0_def, hmix_prob]
  have h1 : decProb1 (channelMix hab γdy γdy') =
      (a : ℝ) * decProb1 γdy + (b : ℝ) * decProb1 γdy' := by
    rw [decProb1_def, decProb1_def, decProb1_def, hmix_prob]
  have hmem := mk_mem_prod (decProb0_mem_Icc γdy) (decProb1_mem_Icc γdy)
  have hmem' := mk_mem_prod (decProb0_mem_Icc γdy') (decProb1_mem_Icc γdy')
  have hcomb : (a : ℝ) • (decProb0 γdy, decProb1 γdy) +
      (b : ℝ) • (decProb0 γdy', decProb1 γdy') ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1) hmem hmem'
      (NNReal.coe_nonneg a) (NNReal.coe_nonneg b) habR
  have hconv := (convexOn_mutualInfoY_delta P hsym).2 hmem hmem'
    (NNReal.coe_nonneg a) (NNReal.coe_nonneg b) habR
  dsimp only at hconv
  rw [dite_eq_left_of_eq_true (eq_true ⟨hcomb.1, hcomb.2⟩),
    dite_eq_left_of_eq_true (eq_true ⟨hmem.1, hmem.2⟩),
    dite_eq_left_of_eq_true (eq_true ⟨hmem'.1, hmem'.2⟩)] at hconv
  have hmk : mkDecoder
      ((a : ℝ) • (decProb0 γdy, decProb1 γdy) + (b : ℝ) • (decProb0 γdy', decProb1 γdy')).1
      ((a : ℝ) • (decProb0 γdy, decProb1 γdy) + (b : ℝ) • (decProb0 γdy', decProb1 γdy')).2
      hcomb.1 hcomb.2 = channelMix hab γdy γdy' := by
    conv_rhs => rw [eq_mkDecoder (channelMix hab γdy γdy')]
    congr 1 <;> simp [h0, h1]
  rw [hmk, ← eq_mkDecoder γdy, ← eq_mkDecoder γdy'] at hconv
  simpa only [smul_eq_mul] using hconv

end JointConvexity

/-! ### Public- and private-message decoder best responses -/

section DecoderBestResponses

/-- Evaluation of $I(Y; \hat{Y})$ at the constant zero decoder $\delta_1\delta_2 = 00$. -/
@[simp]
theorem symmMutualInfoFun_zero_zero (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmMutualInfoFun P 0 0 κ₁ κ₂ = 0 := by
  rw [symmMutualInfoFun_def]
  simp only [zero_mul, sub_zero, add_zero, mul_zero, Real.logb_zero, binEntropyBits_zero]
  rw [binEntropyBits_eq_logb]
  ring

/-- Evaluation of $I(Y; \hat{Y})$ at the constant one decoder $\delta_1\delta_2 = 11$. -/
@[simp]
theorem symmMutualInfoFun_one_one (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmMutualInfoFun P 1 1 κ₁ κ₂ = 0 := by
  rw [symmMutualInfoFun_def]
  dsimp only
  have hp₁ : prior00 P * (1 * κ₁ + 1 * (1 - κ₁)) + prior10 P * (1 * (1 - κ₂) + 1 * κ₂) =
      publicZeroProb P := by
    rw [publicZeroProb_def]; ring
  have hp₂ : prior01 P * (1 * κ₂ + 1 * (1 - κ₂)) + prior11 P * (1 * (1 - κ₁) + 1 * κ₁) =
      1 - publicZeroProb P := by
    rw [one_sub_publicZeroProb]; ring
  rw [hp₁, hp₂]
  simp only [add_sub_cancel, binEntropyBits_one, add_zero, sub_self, mul_zero, Real.logb_zero]
  rw [binEntropyBits_eq_logb]
  ring

/-- Label-relabelling symmetry of $I(Y; \hat{Y})$ between $\delta_1\delta_2 = 01$ and
$\delta_1\delta_2 = 10$. -/
theorem symmMutualInfoFun_zero_one_eq_one_zero (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmMutualInfoFun P 0 1 κ₁ κ₂ = symmMutualInfoFun P 1 0 κ₁ κ₂ := by
  rw [symmMutualInfoFun_def, symmMutualInfoFun_def]
  dsimp only
  set p₁ := prior00 P * (1 * κ₁ + 0 * (1 - κ₁)) + prior10 P * (1 * (1 - κ₂) + 0 * κ₂)
  set p₂ := prior01 P * (1 * κ₂ + 0 * (1 - κ₂)) + prior11 P * (1 * (1 - κ₁) + 0 * κ₁)
  have hp₁' : prior00 P * (0 * κ₁ + 1 * (1 - κ₁)) + prior10 P * (0 * (1 - κ₂) + 1 * κ₂) =
      publicZeroProb P - p₁ := by
    rw [publicZeroProb_def]; dsimp [p₁]; ring
  have hp₂' : prior01 P * (0 * κ₂ + 1 * (1 - κ₂)) + prior11 P * (0 * (1 - κ₁) + 1 * κ₁) =
      1 - publicZeroProb P - p₂ := by
    rw [one_sub_publicZeroProb]; dsimp [p₂]; ring
  rw [hp₁', hp₂', show (publicZeroProb P - p₁) + (1 - publicZeroProb P - p₂) = 1 - (p₁ + p₂) by
    ring, binEntropyBits_symm (p₁ + p₂), sub_sub_cancel, sub_sub_cancel]
  ring

/-- For all $(\delta_1, \delta_2) \in [0, 1]^2$ and $(\kappa_1, \kappa_2) \in [0, 1]^2$,
$I(Y; \hat{Y})$ is bounded above by its value at $\delta_1\delta_2 = 10$. -/
theorem symmMutualInfoFun_le_one_zero (P : PMF (Bool × Bool))
    {κ₁ κ₂ δ₁ δ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (hδ₁ : δ₁ ∈ Icc (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Icc (0 : ℝ) 1) :
    symmMutualInfoFun P δ₁ δ₂ κ₁ κ₂ ≤ symmMutualInfoFun P 1 0 κ₁ κ₂ := by
  have hmax := convexOn_Icc_prod_le_extreme (convexOn_symmMutualInfoFun_delta P hκ₁ hκ₂) hδ₁ hδ₂
  have h0_le : 0 ≤ symmMutualInfoFun P 1 0 κ₁ κ₂ := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [← mutualInfoY_mkSymmetricEncoder P hκ₁ hκ₂ h1 h0]
    exact mutualInfoY_nonneg _ _ _
  rw [symmMutualInfoFun_zero_zero, symmMutualInfoFun_one_one,
    symmMutualInfoFun_zero_one_eq_one_zero] at hmax
  rcases le_max_iff.mp hmax with hL | hR
  · rcases le_max_iff.mp hL with h00 | h01
    · exact h00.trans h0_le
    · exact h01
  · rcases le_max_iff.mp hR with h10 | h11
    · exact h10
    · exact h11.trans h0_le

/-- For all $(\delta_1, \delta_2) \in [0, 1]^2$ and $(\kappa_1, \kappa_2) \in [0, 1]^2$,
$I(Y; \hat{Y})$ is bounded above by its value at $\delta_1\delta_2 = 01$. -/
theorem symmMutualInfoFun_le_zero_one (P : PMF (Bool × Bool))
    {κ₁ κ₂ δ₁ δ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (hδ₁ : δ₁ ∈ Icc (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Icc (0 : ℝ) 1) :
    symmMutualInfoFun P δ₁ δ₂ κ₁ κ₂ ≤ symmMutualInfoFun P 0 1 κ₁ κ₂ := by
  rw [symmMutualInfoFun_zero_one_eq_one_zero]
  exact symmMutualInfoFun_le_one_zero P hκ₁ hκ₂ hδ₁ hδ₂

/-- For any symmetric encoder $\gamma^e$, any deterministic anti-diagonal decoder
$\delta_1\delta_2 \in \{01, 10\}$ maximizes $I(Y; \hat{Y})$ over all decoders $\gamma^{d_y}$. -/
theorem mutualInfoY_le_of_isPureAntiDiagDecoder (P : PMF (Bool × Bool))
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    {γdyStar : DiscreteChannel Bool Bool} (hanti : IsPureAntiDiagDecoder γdyStar)
    (γdy : DiscreteChannel Bool Bool) :
    mutualInfoY P γe γdy ≤ mutualInfoY P γe γdyStar := by
  rw [eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym, eq_mkDecoder γdy, eq_mkDecoder γdyStar,
    mutualInfoY_mkSymmetricEncoder, mutualInfoY_mkSymmetricEncoder]
  rw [isPureAntiDiagDecoder_iff] at hanti
  rcases hanti with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
    exact symmMutualInfoFun_le_zero_one P (encProb00_mem_Icc γe) (encProb01_mem_Icc γe)
      (decProb0_mem_Icc γdy) (decProb1_mem_Icc γdy)
  · rw [h0, h1]
    exact symmMutualInfoFun_le_one_zero P (encProb00_mem_Icc γe) (encProb01_mem_Icc γe)
      (decProb0_mem_Icc γdy) (decProb1_mem_Icc γdy)

/-- Both deterministic anti-diagonal decoders $\delta_1\delta_2 = 01$ and $\delta_1\delta_2 = 10$
achieve the exact same mutual information $I(Y; \hat{Y})$ for any symmetric encoder $\gamma^e$. -/
theorem mutualInfoY_eq_of_isPureAntiDiagDecoder (P : PMF (Bool × Bool))
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    {γdy₁ γdy₂ : DiscreteChannel Bool Bool}
    (h1 : IsPureAntiDiagDecoder γdy₁) (h2 : IsPureAntiDiagDecoder γdy₂) :
    mutualInfoY P γe γdy₁ = mutualInfoY P γe γdy₂ :=
  le_antisymm
    (mutualInfoY_le_of_isPureAntiDiagDecoder P hsym h2 γdy₁)
    (mutualInfoY_le_of_isPureAntiDiagDecoder P hsym h1 γdy₂)

/-! #### Minimum expected Hamming distortion across $\theta$-regimes -/

@[simp]
theorem symmHammingFun_zero_zero (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmHammingFun P 0 0 κ₁ κ₂ = privateZeroProb P := by
  simp [symmHammingFun_def]

@[simp]
theorem symmHammingFun_zero_one (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmHammingFun P 0 1 κ₁ κ₂ = symmTheta P κ₁ κ₂ := by
  simp [symmHammingFun_def, symmTheta_def]

@[simp]
theorem symmHammingFun_one_zero (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmHammingFun P 1 0 κ₁ κ₂ = 1 - symmTheta P κ₁ κ₂ := by
  rw [symmHammingFun_def, symmTheta_def]
  linarith [privateZeroProb_add_privateOneProb P]

@[simp]
theorem symmHammingFun_one_one (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmHammingFun P 1 1 κ₁ κ₂ = privateOneProb P := by
  rw [symmHammingFun_def]
  dsimp only
  linarith [privateZeroProb_add_privateOneProb P]

/-- When $a + b \le \theta \le c + d$, the constant-one decoder $\varepsilon_1\varepsilon_2 = 00$
achieves distortion $a + b$, lower-bounding $\mathbb{E}[d_H(X, \hat{X})]$ over $[0, 1]^2$. -/
theorem symmHammingFun_row1_le (P : PMF (Bool × Bool)) {κ₁ κ₂ ε₁ ε₂ : ℝ}
    (hε₁ : ε₁ ∈ Icc (0 : ℝ) 1) (hε₂ : ε₂ ∈ Icc (0 : ℝ) 1)
    (h1 : privateZeroProb P ≤ symmTheta P κ₁ κ₂) (h2 : symmTheta P κ₁ κ₂ ≤ privateOneProb P) :
    privateZeroProb P ≤ symmHammingFun P ε₁ ε₂ κ₁ κ₂ := by
  rw [symmHammingFun_def, ← symmTheta_def]
  have ht1 : 0 ≤ ε₁ * (privateOneProb P - symmTheta P κ₁ κ₂) :=
    mul_nonneg hε₁.1 (sub_nonneg.2 h2)
  have ht2 : 0 ≤ ε₂ * (symmTheta P κ₁ κ₂ - privateZeroProb P) :=
    mul_nonneg hε₂.1 (sub_nonneg.2 h1)
  linarith

/-- When $\theta \le a + b$ and $\theta \le c + d$, the inverting decoder
$\varepsilon_1\varepsilon_2 = 01$ achieves distortion $\theta$, lower-bounding
$\mathbb{E}[d_H(X, \hat{X})]$ over $[0, 1]^2$. -/
theorem symmHammingFun_row2_le (P : PMF (Bool × Bool)) {κ₁ κ₂ ε₁ ε₂ : ℝ}
    (hε₁ : ε₁ ∈ Icc (0 : ℝ) 1) (hε₂ : ε₂ ∈ Icc (0 : ℝ) 1)
    (h1 : symmTheta P κ₁ κ₂ ≤ privateZeroProb P) (h2 : symmTheta P κ₁ κ₂ ≤ privateOneProb P) :
    symmTheta P κ₁ κ₂ ≤ symmHammingFun P ε₁ ε₂ κ₁ κ₂ := by
  rw [symmHammingFun_def, ← symmTheta_def]
  have ht1 : 0 ≤ (privateZeroProb P - symmTheta P κ₁ κ₂) * (1 - ε₂) :=
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hε₂.2)
  have ht2 : 0 ≤ (privateOneProb P - symmTheta P κ₁ κ₂) * ε₁ :=
    mul_nonneg (sub_nonneg.2 h2) hε₁.1
  linarith

/-- When $\theta \ge a + b$ and $\theta \ge c + d$, the identity decoder
$\varepsilon_1\varepsilon_2 = 10$ achieves distortion $1 - \theta$, lower-bounding
$\mathbb{E}[d_H(X, \hat{X})]$ over $[0, 1]^2$. -/
theorem symmHammingFun_row3_le (P : PMF (Bool × Bool)) {κ₁ κ₂ ε₁ ε₂ : ℝ}
    (hε₁ : ε₁ ∈ Icc (0 : ℝ) 1) (hε₂ : ε₂ ∈ Icc (0 : ℝ) 1)
    (h1 : privateZeroProb P ≤ symmTheta P κ₁ κ₂) (h2 : privateOneProb P ≤ symmTheta P κ₁ κ₂) :
    1 - symmTheta P κ₁ κ₂ ≤ symmHammingFun P ε₁ ε₂ κ₁ κ₂ := by
  rw [symmHammingFun_def, ← symmTheta_def]
  have hsum := privateZeroProb_add_privateOneProb P
  have ht1 : 0 ≤ (symmTheta P κ₁ κ₂ - privateOneProb P) * (1 - ε₁) :=
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hε₁.2)
  have ht2 : 0 ≤ (symmTheta P κ₁ κ₂ - privateZeroProb P) * ε₂ :=
    mul_nonneg (sub_nonneg.2 h1) hε₂.1
  linarith

/-- When $c + d \le \theta \le a + b$, the constant-zero decoder $\varepsilon_1\varepsilon_2 = 11$
achieves distortion $c + d$, lower-bounding $\mathbb{E}[d_H(X, \hat{X})]$ over $[0, 1]^2$. -/
theorem symmHammingFun_row4_le (P : PMF (Bool × Bool)) {κ₁ κ₂ ε₁ ε₂ : ℝ}
    (hε₁ : ε₁ ∈ Icc (0 : ℝ) 1) (hε₂ : ε₂ ∈ Icc (0 : ℝ) 1)
    (h1 : privateOneProb P ≤ symmTheta P κ₁ κ₂) (h2 : symmTheta P κ₁ κ₂ ≤ privateZeroProb P) :
    privateOneProb P ≤ symmHammingFun P ε₁ ε₂ κ₁ κ₂ := by
  rw [symmHammingFun_def, ← symmTheta_def]
  have hsum := privateZeroProb_add_privateOneProb P
  have ht1 : 0 ≤ (1 - ε₁) * (symmTheta P κ₁ κ₂ - privateOneProb P) :=
    mul_nonneg (sub_nonneg.2 hε₁.2) (sub_nonneg.2 h1)
  have ht2 : 0 ≤ (1 - ε₂) * (privateZeroProb P - symmTheta P κ₁ κ₂) :=
    mul_nonneg (sub_nonneg.2 hε₂.2) (sub_nonneg.2 h2)
  linarith

/-- For all $(\varepsilon_1, \varepsilon_2) \in [0, 1]^2$, the expected Hamming distortion is
bounded below by $\min\{a + b, c + d, \theta, 1 - \theta\}$. -/
theorem symmMinHamming_le_symmHammingFun (P : PMF (Bool × Bool)) {κ₁ κ₂ ε₁ ε₂ : ℝ}
    (hε₁ : ε₁ ∈ Icc (0 : ℝ) 1) (hε₂ : ε₂ ∈ Icc (0 : ℝ) 1) :
    symmMinHamming P κ₁ κ₂ ≤ symmHammingFun P ε₁ ε₂ κ₁ κ₂ := by
  rw [symmMinHamming_def]
  rcases le_total (privateZeroProb P) (symmTheta P κ₁ κ₂) with h0θ | hθ0 <;>
  rcases le_total (symmTheta P κ₁ κ₂) (privateOneProb P) with hθ1 | h1θ
  · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
      (symmHammingFun_row1_le P hε₁ hε₂ h0θ hθ1)
  · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
      (symmHammingFun_row3_le P hε₁ hε₂ h0θ h1θ)
  · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
      (symmHammingFun_row2_le P hε₁ hε₂ hθ0 hθ1)
  · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _))
      (symmHammingFun_row4_le P hε₁ hε₂ h1θ hθ0)

/-- Membership $0 \in [0, 1]$. -/
theorem zero_mem_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

/-- Membership $1 \in [0, 1]$. -/
theorem one_mem_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- Distortion-minimizing deterministic decoder $\gamma^{d_x}$ for a symmetric encoder with
parameters $(\kappa_1, \kappa_2)$, selecting among $\{00, 01, 10, 11\}$ according to the ordering of
$a + b$, $c + d$, and $\theta(\kappa_1, \kappa_2)$. -/
def optDecoderX (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) : DiscreteChannel Bool Bool := by
  classical
  exact if privateZeroProb P ≤ symmTheta P κ₁ κ₂ then
    if symmTheta P κ₁ κ₂ ≤ privateOneProb P then
      mkDecoder 0 0 zero_mem_Icc zero_mem_Icc
    else
      mkDecoder 1 0 one_mem_Icc zero_mem_Icc
  else
    if symmTheta P κ₁ κ₂ ≤ privateOneProb P then
      mkDecoder 0 1 zero_mem_Icc one_mem_Icc
    else
      mkDecoder 1 1 one_mem_Icc one_mem_Icc

/-- Definitional unfolding of `optDecoderX`. -/
lemma optDecoderX_def (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    optDecoderX P κ₁ κ₂ =
      @ite _ (privateZeroProb P ≤ symmTheta P κ₁ κ₂) (Classical.propDecidable _)
        (@ite _ (symmTheta P κ₁ κ₂ ≤ privateOneProb P) (Classical.propDecidable _)
          (mkDecoder 0 0 zero_mem_Icc zero_mem_Icc)
          (mkDecoder 1 0 one_mem_Icc zero_mem_Icc))
        (@ite _ (symmTheta P κ₁ κ₂ ≤ privateOneProb P) (Classical.propDecidable _)
          (mkDecoder 0 1 zero_mem_Icc one_mem_Icc)
          (mkDecoder 1 1 one_mem_Icc one_mem_Icc)) := by rfl

theorem isPureDecoder_optDecoderX (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    IsPureDecoder (optDecoderX P κ₁ κ₂) := by
  classical
  rw [optDecoderX_def]
  split_ifs <;> simp [isPureDecoder_iff]

/-- For symmetric encoder parameters $(\kappa_1, \kappa_2) \in [0, 1]^2$, `optDecoderX P κ₁ κ₂`
achieves the exact minimum expected Hamming distortion
$\min\{a + b, c + d, \theta, 1 - \theta\}$. -/
theorem hammingLossX_mkSymmetricEncoder_optDecoderX (P : PMF (Bool × Bool))
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    hammingLossX P (mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂) (optDecoderX P κ₁ κ₂) =
      symmMinHamming P κ₁ κ₂ := by
  classical
  rw [optDecoderX_def, symmMinHamming_def]
  have hsum := privateZeroProb_add_privateOneProb P
  split_ifs with h0θ hθ1 hθ1'
  · rw [hammingLossX_mkSymmetricEncoder, symmHammingFun_zero_zero]
    exact le_antisymm (le_min (le_min le_rfl (by linarith)) (le_min h0θ (by linarith)))
      ((min_le_left _ _).trans (min_le_left _ _))
  · rw [hammingLossX_mkSymmetricEncoder, symmHammingFun_one_zero]
    have h1θ : privateOneProb P ≤ symmTheta P κ₁ κ₂ := le_of_not_ge hθ1
    exact le_antisymm (le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) le_rfl))
      ((min_le_right _ _).trans (min_le_right _ _))
  · rw [hammingLossX_mkSymmetricEncoder, symmHammingFun_zero_one]
    have hθ0 : symmTheta P κ₁ κ₂ ≤ privateZeroProb P := le_of_not_ge h0θ
    exact le_antisymm (le_min (le_min (by linarith) hθ1') (le_min le_rfl (by linarith)))
      ((min_le_right _ _).trans (min_le_left _ _))
  · rw [hammingLossX_mkSymmetricEncoder, symmHammingFun_one_one]
    have hθ0 : symmTheta P κ₁ κ₂ ≤ privateZeroProb P := le_of_not_ge h0θ
    have h1θ : privateOneProb P ≤ symmTheta P κ₁ κ₂ := le_of_not_ge hθ1'
    exact le_antisymm (le_min (le_min (by linarith) le_rfl) (le_min (by linarith) (by linarith)))
      ((min_le_left _ _).trans (min_le_right _ _))

theorem hammingLossX_optDecoderX_le (P : PMF (Bool × Bool))
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (γdx : DiscreteChannel Bool Bool) :
    hammingLossX P (mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂) (optDecoderX P κ₁ κ₂) ≤
      hammingLossX P (mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂) γdx := by
  rw [hammingLossX_mkSymmetricEncoder_optDecoderX P hκ₁ hκ₂, eq_mkDecoder γdx,
    hammingLossX_mkSymmetricEncoder]
  exact symmMinHamming_le_symmHammingFun P (decProb0_mem_Icc γdx) (decProb1_mem_Icc γdx)

/-- Channel-level characterization of minimum expected Hamming distortion: for any symmetric encoder
channel $\gamma^e$, `optDecoderX P (encProb00 γe) (encProb01 γe)` achieves distortion
`symmMinHamming P (encProb00 γe) (encProb01 γe)` and minimizes `hammingLossX P γe` over all
decoders $\gamma^{d_x}$. -/
theorem hammingLossX_optDecoderX_eq_and_le (P : PMF (Bool × Bool))
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe) :
    hammingLossX P γe (optDecoderX P (encProb00 γe) (encProb01 γe)) =
        symmMinHamming P (encProb00 γe) (encProb01 γe) ∧
      ∀ γdx : DiscreteChannel Bool Bool,
        hammingLossX P γe (optDecoderX P (encProb00 γe) (encProb01 γe)) ≤
          hammingLossX P γe γdx := by
  have heq := eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym
  refine ⟨?_, fun γdx ↦ ?_⟩
  · have h0 := hammingLossX_mkSymmetricEncoder_optDecoderX P
      (encProb00_mem_Icc γe) (encProb01_mem_Icc γe)
    rwa [← heq] at h0
  · have h := hammingLossX_optDecoderX_le P (encProb00_mem_Icc γe) (encProb01_mem_Icc γe) γdx
    rwa [← heq] at h

end DecoderBestResponses

/-! ### Follower best-response invariance and Stackelberg equilibrium equivalence -/

section StackelbergReduction

private lemma decoderObj_le_canonical (P : PMF (Bool × Bool))
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (γdx γdy : DiscreteChannel Bool Bool) :
    decoderObj P γe γdx γdy ≤
      decoderObj P γe (optDecoderX P (encProb00 γe) (encProb01 γe))
        (mkDecoder 1 0 one_mem_Icc zero_mem_Icc) := by
  rw [decoderObj_def, decoderObj_def]
  have hanti0 : IsPureAntiDiagDecoder (mkDecoder 1 0 one_mem_Icc zero_mem_Icc) := by
    simp [isPureAntiDiagDecoder_iff]
  have hmi := mutualInfoY_le_of_isPureAntiDiagDecoder P hsym hanti0 γdy
  have hham := (hammingLossX_optDecoderX_eq_and_le P hsym).2 γdx
  linarith

/-- Any follower best response `(γdx, γdy)` to a symmetric encoder `γe` independently maximizes
$I(Y; \hat{Y})$ and minimizes $\mathbb{E}[d_H(X, \hat{X})]$, yielding identical payoffs across all
tied follower best responses. -/
theorem payoffs_of_isFollowerBestResponse (P : PMF (Bool × Bool))
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    {γdx γdy : DiscreteChannel Bool Bool}
    (hbr : ∀ γdx' γdy' : DiscreteChannel Bool Bool,
      decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy) :
    mutualInfoY P γe γdy = symmMutualInfoFun P 1 0 (encProb00 γe) (encProb01 γe) ∧
      hammingLossX P γe γdx = symmMinHamming P (encProb00 γe) (encProb01 γe) := by
  let γdy0 := mkDecoder 1 0 one_mem_Icc zero_mem_Icc
  let γdx0 := optDecoderX P (encProb00 γe) (encProb01 γe)
  have hanti0 : IsPureAntiDiagDecoder γdy0 := by
    simp [isPureAntiDiagDecoder_iff, γdy0]
  have hmi_le : mutualInfoY P γe γdy ≤ mutualInfoY P γe γdy0 :=
    mutualInfoY_le_of_isPureAntiDiagDecoder P hsym hanti0 γdy
  have hham_le : hammingLossX P γe γdx0 ≤ hammingLossX P γe γdx :=
    (hammingLossX_optDecoderX_eq_and_le P hsym).2 γdx
  have hbr1 := hbr γdx γdy0
  have hbr2 := hbr γdx0 γdy
  rw [decoderObj_def, decoderObj_def] at hbr1 hbr2
  have hmi_eq : mutualInfoY P γe γdy = mutualInfoY P γe γdy0 := by linarith
  have hham_eq : hammingLossX P γe γdx = hammingLossX P γe γdx0 := by linarith
  refine ⟨?_, ?_⟩
  · rw [hmi_eq]
    conv_lhs => rw [eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym]
    exact mutualInfoY_mkSymmetricEncoder P (encProb00_mem_Icc γe) (encProb01_mem_Icc γe)
      one_mem_Icc zero_mem_Icc
  · rw [hham_eq]
    exact (hammingLossX_optDecoderX_eq_and_le P hsym).1

theorem encoderObj_of_isFollowerBestResponse (P : PMF (Bool × Bool)) (ρ : ℝ)
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    {γdx γdy : DiscreteChannel Bool Bool}
    (hbr : ∀ γdx' γdy' : DiscreteChannel Bool Bool,
      decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy) :
    encoderObj P ρ γe γdx γdy = symmStackelbergValue P ρ (encProb00 γe) (encProb01 γe) := by
  obtain ⟨hmi, hham⟩ := payoffs_of_isFollowerBestResponse P hsym hbr
  rw [encoderObj_def, symmStackelbergValue_def, hmi, hham]

/-- Reduced-form coordinate characterization of `IsSymmetricPrivacyStackelbergEquilibrium`:
`(γe, γdx, γdy)` is a symmetric Stackelberg equilibrium if and only if `γe` is symmetric,
`(γdx, γdy)` is a follower best response to `γe`, and `(encProb00 γe, encProb01 γe)` maximizes
`symmStackelbergValue P ρ` over `[0, 1]^2`. -/
theorem isSymmetricPrivacyStackelbergEquilibrium_iff_value (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy ↔
      IsSymmetricEncoder γe ∧
        (∀ γdx' γdy' : DiscreteChannel Bool Bool,
          decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy) ∧
        (∀ κ₁ ∈ Icc (0 : ℝ) 1, ∀ κ₂ ∈ Icc (0 : ℝ) 1,
          symmStackelbergValue P ρ κ₁ κ₂ ≤
            symmStackelbergValue P ρ (encProb00 γe) (encProb01 γe)) := by
  rw [isSymmetricPrivacyStackelbergEquilibrium_iff]
  constructor
  · rintro ⟨hsym, br, hbreq, hbr_opt, hlead_opt⟩
    have hbr_self : ∀ γdx' γdy', decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy := by
      intro γdx' γdy'
      have h := hbr_opt γe hsym γdx' γdy'
      rwa [hbreq] at h
    refine ⟨hsym, hbr_self, fun κ₁ hκ₁ κ₂ hκ₂ ↦ ?_⟩
    set γe' := mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂
    have hsym' := isSymmetricEncoder_mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂
    have hbr' := hbr_opt γe' hsym'
    have hval' := encoderObj_of_isFollowerBestResponse P ρ hsym' hbr'
    have hval := encoderObj_of_isFollowerBestResponse P ρ hsym hbr_self
    simp only [γe', encProb00_mkSymmetricEncoder, encProb01_mkSymmetricEncoder] at hval'
    linarith [hlead_opt γe' hsym']
  · rintro ⟨hsym, hbr_self, hmax⟩
    refine ⟨hsym, ?_⟩
    classical
    let br : DiscreteChannel (Bool × Bool) Bool →
        DiscreteChannel Bool Bool × DiscreteChannel Bool Bool :=
      fun e ↦ if e = γe then (γdx, γdy) else
        (optDecoderX P (encProb00 e) (encProb01 e),
          mkDecoder 1 0 one_mem_Icc zero_mem_Icc)
    have hbr_fn : ∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
        ∀ γdx' γdy' : DiscreteChannel Bool Bool,
          decoderObj P γe' γdx' γdy' ≤ decoderObj P γe' (br γe').1 (br γe').2 := by
      intro γe' hsym' γdx' γdy'
      dsimp only [br]
      split_ifs with he
      · subst he; exact hbr_self γdx' γdy'
      · exact decoderObj_le_canonical P hsym' γdx' γdy'
    refine ⟨br, ite_eq_left rfl, hbr_fn, fun γe' hsym' ↦ ?_⟩
    rw [encoderObj_of_isFollowerBestResponse P ρ hsym' (hbr_fn γe' hsym'),
      encoderObj_of_isFollowerBestResponse P ρ hsym hbr_self]
    exact hmax _ (encProb00_mem_Icc γe') _ (encProb01_mem_Icc γe')

/-- For symmetric encoders, the policy-map Stackelberg equilibrium predicate
`IsSymmetricPrivacyStackelbergEquilibrium` is logically equivalent to the tie-independent strong
Stackelberg equilibrium predicate `IsStrongSymmetricPrivacyStackelbergEquilibrium`. -/
theorem isSymmetricPrivacyStackelbergEquilibrium_iff_strong (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy ↔
      IsStrongSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy := by
  rw [isSymmetricPrivacyStackelbergEquilibrium_iff_value,
    isStrongSymmetricPrivacyStackelbergEquilibrium_iff]
  constructor
  · rintro ⟨hsym, hbr_self, hmax⟩
    refine ⟨hsym, hbr_self, fun γe' hsym' γdx' γdy' hbr' ↦ ?_⟩
    rw [encoderObj_of_isFollowerBestResponse P ρ hsym' hbr',
      encoderObj_of_isFollowerBestResponse P ρ hsym hbr_self]
    exact hmax _ (encProb00_mem_Icc γe') _ (encProb01_mem_Icc γe')
  · rintro ⟨hsym, hbr_self, hstrong⟩
    refine ⟨hsym, hbr_self, fun κ₁ hκ₁ κ₂ hκ₂ ↦ ?_⟩
    set γe' := mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂
    have hsym' := isSymmetricEncoder_mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂
    set γdx' := optDecoderX P κ₁ κ₂
    set γdy' := mkDecoder 1 0 one_mem_Icc zero_mem_Icc
    have hbr' : ∀ γdx'' γdy'', decoderObj P γe' γdx'' γdy'' ≤ decoderObj P γe' γdx' γdy' := by
      intro γdx'' γdy''
      have h := decoderObj_le_canonical P hsym' γdx'' γdy''
      simpa only [γe', encProb00_mkSymmetricEncoder, encProb01_mkSymmetricEncoder] using h
    have hval' := encoderObj_of_isFollowerBestResponse P ρ hsym' hbr'
    have hval := encoderObj_of_isFollowerBestResponse P ρ hsym hbr_self
    simp only [encProb00_mkSymmetricEncoder, encProb01_mkSymmetricEncoder] at hval'
    linarith [hstrong γe' hsym' γdx' γdy' hbr']

end StackelbergReduction

end Papers.arxiv_2111_05947
