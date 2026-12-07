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

public import Papers.arxiv_2111_05947.PlateauGeometry

/-!
# Nash Equilibria for Binary Privacy Signaling Games

Formalizes Nash equilibrium optimality and universal stochastic Nash equilibrium existence for the
binary-alphabet privacy signaling game of Stavrou, Sarıtaş, and Skoglund (`arXiv:2111.05947v2`)
under standard Lean axioms:

- Optimality of symmetric anti-diagonal encoders ($\kappa_1\kappa_2 \in \{01, 10\}$) paired with
  prior-marginal constant $\hat{X}$-decoders (`IsCase1OptDecoderX`) and anti-diagonal
  $\hat{Y}$-decoders (`IsPureAntiDiagDecoder`) in the private-marginal minimum regime
  `IsMinPrivatePrior`, yielding general stochastic, symmetric-encoder, and pure-strategy Nash
  equilibria for all $\rho \in \mathbb{R}$.
- Universal existence of general and symmetric-encoder stochastic Nash equilibria across all source
  priors $P$ and all $\rho \in \mathbb{R}$, realized by the uniform symmetric encoder
  $\kappa_1 = \kappa_2 = 1/2$ with constant decoders $\delta_1\delta_2 = 00$ and
  $\epsilon_1\epsilon_2 \in \{00, 11\}$.

## Main declarations

- `Papers.arxiv_2111_05947.isPrivacyNashEquilibrium_case1`
- `Papers.arxiv_2111_05947.isSymmetricPrivacyNashEquilibrium_case1`
- `Papers.arxiv_2111_05947.isPurePrivacyNashEquilibrium_case1`
- `Papers.arxiv_2111_05947.exists_isPrivacyNashEquilibrium_always`
- `Papers.arxiv_2111_05947.exists_isSymmetricPrivacyNashEquilibrium_always`

## Source correspondence

- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Section III (``, Eq. (13)
  `\eqref{stack:strategies}`) and Appendix E (``).

## Formalization Notes

Theorem 3.2 (``) asserts that no Nash equilibrium exists outside the
private-marginal minimum regime; however, over the full stochastic strategy space, a Nash
equilibrium always exists (`exists_isPrivacyNashEquilibrium_always`,
`exists_isSymmetricPrivacyNashEquilibrium_always`), whereas non-existence applies to the
pure-strategy restriction analyzed in Appendix E. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_05947

/-! ### Private-marginal minimum Nash equilibria and universal stochastic existence -/

section NashEquilibria

private lemma mkDecoder_eq_of_decProb {γd : DiscreteChannel Bool Bool} {p₁ p₂ : ℝ}
    {h₁ : p₁ ∈ Icc (0 : ℝ) 1} {h₂ : p₂ ∈ Icc (0 : ℝ) 1}
    (hp₁ : decProb0 γd = p₁) (hp₂ : decProb1 γd = p₂) :
    γd = mkDecoder p₁ p₂ h₁ h₂ := by
  rw [eq_mkDecoder γd]
  congr 1

private lemma hammingLossX_decoder_zero_zero (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) :
    hammingLossX P γe (mkDecoder 0 0 zero_mem_Icc zero_mem_Icc) = privateZeroProb P := by
  rw [hammingLossX_eq_formula]
  simp only [effXProb00_def, effXProb01_def, effXProb10_def, effXProb11_def,
    decProb0_mkDecoder, decProb1_mkDecoder, zero_mul, sub_zero, add_zero, mul_one, mul_zero]
  rw [privateZeroProb_def]

private lemma hammingLossX_decoder_one_one (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) :
    hammingLossX P γe (mkDecoder 1 1 one_mem_Icc one_mem_Icc) = privateOneProb P := by
  rw [hammingLossX_eq_formula, privateOneProb_def]
  simp only [effXProb00_def, effXProb01_def, effXProb10_def, effXProb11_def,
    decProb0_mkDecoder, decProb1_mkDecoder]
  ring

private lemma hammingLossX_eq_min_private_general (P : PMF (Bool × Bool))
    {γdx : DiscreteChannel Bool Bool} (hdx : IsCase1OptDecoderX P γdx)
    (γe' : DiscreteChannel (Bool × Bool) Bool) :
    hammingLossX P γe' γdx = min (privateZeroProb P) (privateOneProb P) := by
  rw [isCase1OptDecoderX_iff] at hdx
  rcases hdx with ⟨hle, h0, h1⟩ | ⟨hle, h0, h1⟩
  · rw [mkDecoder_eq_of_decProb (h₁ := zero_mem_Icc) (h₂ := zero_mem_Icc) h0 h1,
      hammingLossX_decoder_zero_zero, min_eq_left hle]
  · rw [mkDecoder_eq_of_decProb (h₁ := one_mem_Icc) (h₂ := one_mem_Icc) h0 h1,
      hammingLossX_decoder_one_one, min_eq_right hle]

/-- When the minimum of the private marginal probabilities $a + b, c + d$ and the
agreement/disagreement probabilities $a + d, b + c$ is attained by a private marginal
(`IsMinPrivatePrior P`), for any privacy weight $\rho \in \mathbb{R}$, any symmetric anti-diagonal
encoder ($\kappa_1\kappa_2 \in \{01, 10\}$) paired with a prior-marginal constant $\hat{X}$-decoder
(`IsCase1OptDecoderX P γdx`) and a deterministic anti-diagonal $\hat{Y}$-decoder
(`IsPureAntiDiagDecoder γdy`) forms an unconstrained Nash equilibrium over all stochastic encoder
and decoder strategies. -/
theorem isPrivacyNashEquilibrium_case1 (P : PMF (Bool × Bool)) (ρ : ℝ)
    (hmin : IsMinPrivatePrior P)
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨ (encProb00 γe = 1 ∧ encProb01 γe = 0))
    {γdx γdy : DiscreteChannel Bool Bool}
    (hdx : IsCase1OptDecoderX P γdx) (hdy : IsPureAntiDiagDecoder γdy) :
    IsPrivacyNashEquilibrium P ρ γe γdx γdy := by
  rw [isMinPrivatePrior_iff] at hmin
  rw [isPrivacyNashEquilibrium_iff]
  refine ⟨fun γe' ↦ ?_, fun γdx' γdy' ↦ ?_⟩
  · rw [encoderObj_def, encoderObj_def,
      hammingLossX_eq_min_private_general P hdx γe',
      hammingLossX_eq_min_private_general P hdx γe]
    have hmi' : mutualInfoY P γe' γdy ≤ binEntropyBits (publicZeroProb P) :=
      mutualInfoY_le_binEntropyBits_publicZeroProb P γe' γdy
    have hmi_eq : mutualInfoY P γe γdy = binEntropyBits (publicZeroProb P) := by
      rw [eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym, eq_mkDecoder γdy,
        mutualInfoY_mkSymmetricEncoder]
      rw [isPureAntiDiagDecoder_iff] at hdy
      rcases hdy with ⟨d0, d1⟩ | ⟨d0, d1⟩
      · rw [d0, d1, symmMutualInfoFun_zero_one_eq_one_zero]
        rcases henc with ⟨e0, e1⟩ | ⟨e0, e1⟩
        · rw [e0, e1, symmMutualInfoFun_one_zero_zero_one]
        · rw [e0, e1, symmMutualInfoFun_one_zero_one_zero]
      · rw [d0, d1]
        rcases henc with ⟨e0, e1⟩ | ⟨e0, e1⟩
        · rw [e0, e1, symmMutualInfoFun_one_zero_zero_one]
        · rw [e0, e1, symmMutualInfoFun_one_zero_one_zero]
    nlinarith
  · rw [decoderObj_def, decoderObj_def]
    have hmi_le := mutualInfoY_le_of_isPureAntiDiagDecoder P hsym hdy γdy'
    have hham_eq : hammingLossX P γe γdx = symmMinHamming P (encProb00 γe) (encProb01 γe) := by
      refine hammingLossX_eq_symmMinHamming_of_isCase1OptDecoderX P hsym hdx ?_
      rcases henc with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1, symmMinHamming_zero_one, min_eq_left hmin]
      · rw [h0, h1, symmMinHamming_one_zero, min_eq_left hmin]
    have hham_le : symmMinHamming P (encProb00 γe) (encProb01 γe) ≤ hammingLossX P γe γdx' := by
      have h := hammingLossX_optDecoderX_le P (encProb00_mem_Icc γe) (encProb01_mem_Icc γe) γdx'
      rw [hammingLossX_mkSymmetricEncoder_optDecoderX,
        ← eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym] at h
      exact h
    linarith

/-- When `IsMinPrivatePrior P` holds, for any privacy weight $\rho \in \mathbb{R}$, any symmetric
anti-diagonal encoder ($\kappa_1\kappa_2 \in \{01, 10\}$) paired with a prior-marginal constant
$\hat{X}$-decoder (`IsCase1OptDecoderX P γdx`) and a deterministic anti-diagonal $\hat{Y}$-decoder
(`IsPureAntiDiagDecoder γdy`) forms a symmetric-encoder Nash equilibrium. -/
theorem isSymmetricPrivacyNashEquilibrium_case1 (P : PMF (Bool × Bool)) (ρ : ℝ)
    (hmin : IsMinPrivatePrior P)
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨ (encProb00 γe = 1 ∧ encProb01 γe = 0))
    {γdx γdy : DiscreteChannel Bool Bool}
    (hdx : IsCase1OptDecoderX P γdx) (hdy : IsPureAntiDiagDecoder γdy) :
    IsSymmetricPrivacyNashEquilibrium P ρ γe γdx γdy :=
  (isPrivacyNashEquilibrium_case1 P ρ hmin hsym henc hdx hdy).isSymmetric hsym

/-- When `IsMinPrivatePrior P` holds, for any privacy weight $\rho \in \mathbb{R}$, any symmetric
anti-diagonal encoder ($\kappa_1\kappa_2 \in \{01, 10\}$) paired with a prior-marginal constant
$\hat{X}$-decoder (`IsCase1OptDecoderX P γdx`) and a deterministic anti-diagonal $\hat{Y}$-decoder
(`IsPureAntiDiagDecoder γdy`) forms a pure-strategy Nash equilibrium over deterministic symmetric
encoders and deterministic decoders. -/
theorem isPurePrivacyNashEquilibrium_case1 (P : PMF (Bool × Bool)) (ρ : ℝ)
    (hmin : IsMinPrivatePrior P)
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨ (encProb00 γe = 1 ∧ encProb01 γe = 0))
    {γdx γdy : DiscreteChannel Bool Bool}
    (hdx : IsCase1OptDecoderX P γdx) (hdy : IsPureAntiDiagDecoder γdy) :
    IsPurePrivacyNashEquilibrium P ρ γe γdx γdy := by
  have hne := isSymmetricPrivacyNashEquilibrium_case1 P ρ hmin hsym henc hdx hdy
  rw [isSymmetricPrivacyNashEquilibrium_iff] at hne
  rw [isPurePrivacyNashEquilibrium_iff, isPureSymmetricEncoder_iff]
  refine ⟨⟨hsym, ?_, ?_⟩, hdx.isPureDecoder, hdy.isPureDecoder, ?_, ?_⟩
  · rcases henc with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [h0]
  · rcases henc with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp [h1]
  · intro γe' hpure'
    rw [isPureSymmetricEncoder_iff] at hpure'
    exact hne.2.1 γe' hpure'.1
  · intro γdx' γdy' _ _
    exact hne.2.2 γdx' γdy'

private lemma mul_mul_logb_two (x y : ℝ) :
    x * y * Real.logb 2 (x * y) = y * (x * Real.logb 2 x) + x * (y * Real.logb 2 y) := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  rw [Real.logb_mul hx hy]
  ring

private lemma mutualInfoY_decoder_zero_zero (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) :
    mutualInfoY P γe (mkDecoder 0 0 zero_mem_Icc zero_mem_Icc) = 0 := by
  rw [mutualInfoY_eq_formula]
  have h00 : jointYYhat00 P γe (mkDecoder 0 0 zero_mem_Icc zero_mem_Icc) = 0 := by
    simp [jointYYhat00_def, effYProb00_def, effYProb10_def]
  have h10 : jointYYhat10 P γe (mkDecoder 0 0 zero_mem_Icc zero_mem_Icc) = 0 := by
    simp [jointYYhat10_def, effYProb01_def, effYProb11_def]
  rw [h00, h10]
  simp only [add_zero, binEntropyBits_zero, zero_mul, Real.logb_zero, sub_zero]
  rw [binEntropyBits_eq_logb]
  ring

private lemma mutualInfoY_symmetricEncoder_half (P : PMF (Bool × Bool))
    (γdy : DiscreteChannel Bool Bool) :
    mutualInfoY P (mkSymmetricEncoder (1 / 2) (1 / 2)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩) γdy = 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have heq_dy : γdy = mkDecoder (decProb0 γdy) (decProb1 γdy)
      (decProb0_mem_Icc γdy) (decProb1_mem_Icc γdy) := eq_mkDecoder γdy
  conv_lhs => rw [heq_dy]
  rw [mutualInfoY_mkSymmetricEncoder P hhalf hhalf (decProb0_mem_Icc γdy) (decProb1_mem_Icc γdy),
    symmMutualInfoFun_def]
  dsimp only
  let q := publicZeroProb P
  let t := (decProb0 γdy + decProb1 γdy) / 2
  have hp₁ : prior00 P * (decProb0 γdy * (1 / 2) + decProb1 γdy * (1 - 1 / 2)) +
      prior10 P * (decProb0 γdy * (1 - 1 / 2) + decProb1 γdy * (1 / 2)) = q * t := by
    dsimp [q, t]; rw [publicZeroProb_def]; ring
  have hp₂ : prior01 P * (decProb0 γdy * (1 / 2) + decProb1 γdy * (1 - 1 / 2)) +
      prior11 P * (decProb0 γdy * (1 - 1 / 2) + decProb1 γdy * (1 / 2)) = (1 - q) * t := by
    dsimp [q, t]; rw [one_sub_publicZeroProb]; ring
  change binEntropyBits q + binEntropyBits _ + _ * Real.logb 2 _ + _ * Real.logb 2 _ +
    (q - _) * Real.logb 2 (q - _) + (1 - q - _) * Real.logb 2 (1 - q - _) = 0
  rw [hp₁, hp₂, show q * t + (1 - q) * t = t by ring,
    show q - q * t = q * (1 - t) by ring,
    show 1 - q - (1 - q) * t = (1 - q) * (1 - t) by ring,
    mul_mul_logb_two q t, mul_mul_logb_two (1 - q) t,
    mul_mul_logb_two q (1 - t), mul_mul_logb_two (1 - q) (1 - t),
    binEntropyBits_eq_logb q, binEntropyBits_eq_logb t]
  ring

/-- Universal stochastic Nash equilibrium existence over the full stochastic strategy space: for
every source prior $P$ and every privacy weight $\rho \in \mathbb{R}$, the uniform symmetric
encoder $\kappa_1 = \kappa_2 = 1/2$ paired with deterministic constant decoders
$\delta_1\delta_2 = 00$ and $\epsilon_1\epsilon_2 \in \{00, 11\}$ (`IsCase1OptDecoderX`) forms a
Nash equilibrium over all stochastic encoder and decoder strategies. -/
theorem exists_isPrivacyNashEquilibrium_always (P : PMF (Bool × Bool)) (ρ : ℝ) :
    ∃ (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool),
      IsSymmetricEncoder γe ∧
      IsPureDecoder γdx ∧
      IsPureDecoder γdy ∧
      IsPrivacyNashEquilibrium P ρ γe γdx γdy := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let γe := mkSymmetricEncoder (1 / 2) (1 / 2) hhalf hhalf
  have hsym := isSymmetricEncoder_mkSymmetricEncoder (1 / 2) (1 / 2) hhalf hhalf
  obtain ⟨γdx, hdx⟩ := exists_isCase1OptDecoderX P
  let γdy := mkDecoder 0 0 zero_mem_Icc zero_mem_Icc
  have hpure_dy : IsPureDecoder γdy := by simp [isPureDecoder_iff, γdy]
  refine ⟨γe, γdx, γdy, hsym, hdx.isPureDecoder, hpure_dy, ?_⟩
  rw [isPrivacyNashEquilibrium_iff]
  refine ⟨fun γe' ↦ ?_, fun γdx' γdy' ↦ ?_⟩
  · rw [encoderObj_def, encoderObj_def,
      mutualInfoY_decoder_zero_zero P γe', mutualInfoY_decoder_zero_zero P γe,
      hammingLossX_eq_min_private_general P hdx γe',
      hammingLossX_eq_min_private_general P hdx γe]
  · rw [decoderObj_def, decoderObj_def,
      mutualInfoY_symmetricEncoder_half P γdy', mutualInfoY_symmetricEncoder_half P γdy]
    have hham_eq : hammingLossX P γe γdx = min (privateZeroProb P) (privateOneProb P) :=
      hammingLossX_eq_min_private_of_isCase1OptDecoderX P hsym hdx
    have hham_min : symmMinHamming P (1 / 2) (1 / 2) =
        min (privateZeroProb P) (privateOneProb P) := by
      refine symmMinHamming_eq_min_private_of_mem_plateau (κ := (1 / 2, 1 / 2)) ?_
      rw [mem_stackelbergPlateauRegion_iff]
      have hm_half : min (privateZeroProb P) (privateOneProb P) ≤ 1 / 2 := by
        linarith [min_le_left (privateZeroProb P) (privateOneProb P),
          min_le_right (privateZeroProb P) (privateOneProb P),
          privateZeroProb_add_privateOneProb P]
      refine ⟨hhalf, hhalf, ?_, ?_⟩
      · dsimp only
        rw [symmTheta_def, ← mul_add, agreeProb_add_disagreeProb, mul_one]
        exact hm_half
      · dsimp only
        rw [symmTheta_def, ← mul_add, agreeProb_add_disagreeProb, mul_one]
        linarith
    have hham_le : symmMinHamming P (1 / 2) (1 / 2) ≤ hammingLossX P γe γdx' := by
      have h := hammingLossX_optDecoderX_le P hhalf hhalf γdx'
      rw [hammingLossX_mkSymmetricEncoder_optDecoderX] at h
      exact h
    linarith

/-- Universal symmetric-encoder stochastic Nash equilibrium existence across all source priors $P$
and all privacy weights $\rho \in \mathbb{R}$, witnessed by a symmetric encoder paired with
deterministic decoders. -/
theorem exists_isSymmetricPrivacyNashEquilibrium_always (P : PMF (Bool × Bool)) (ρ : ℝ) :
    ∃ (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool),
      IsPureDecoder γdx ∧
      IsPureDecoder γdy ∧
      IsSymmetricPrivacyNashEquilibrium P ρ γe γdx γdy := by
  obtain ⟨γe, γdx, γdy, hsym, hdx, hdy, hne⟩ := exists_isPrivacyNashEquilibrium_always P ρ
  exact ⟨γe, γdx, γdy, hdx, hdy, hne.isSymmetric hsym⟩

end NashEquilibria

end Papers.arxiv_2111_05947
