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
# Stackelberg Equilibria for Binary Privacy Signaling Games

Formalizes the Stackelberg equilibrium characterization and technical comments of Stavrou,
Sarıtaş, and Skoglund (`arXiv:2111.05947v2`) under standard Lean axioms across both source-prior
regimes:

- Case (C1) (`IsMinPrivatePrior P`): equilibrium optimality of the anti-diagonal encoder and
  public-decoder strategies together with the prior-marginal constant private-message decoder
  for all privacy weights $\rho \ge 0$ (both policy-map and strong tie-independent forms).
- Case (C2) (`IsStrictMinCrossPrior P`), small $\rho$: non-vacuity of
  $0 \le \rho \le 4 \min\{q_1, 1 - q_1\}$, optimality of the anti-diagonal encoder paired with the
  repaired anti-diagonal $\hat{X}$-decoder best response `optDecoderX`, and strict suboptimality
  of the constant $\hat{X}$-decoders.
- Case (C2), large $\rho$: existence of a Stackelberg equilibrium on
  `frontier (stackelbergPlateauRegion P)` for
  $\rho \ge 1 / (\min\{a+b, c+d\} - \min\{a+d, b+c\})$, plateau membership, and universal
  frontier necessity whenever $\rho > 1 / (\min\{a+b, c+d\} - \min\{a+d, b+c\})$, proved via
  strict concavity of binary entropy.
- Technical comments (TC1) and (TC2) on private-bit independence in Case (C1) and distortion
  saturation with strict mutual-information loss in Case (C2).

## Main declarations

- `Papers.arxiv_2111_05947.four_min_publicZeroProb_pos_of_isStrictMinCrossPrior`
- `Papers.arxiv_2111_05947.isPrivacyStackelbergEquilibrium_case1`,
  `Papers.arxiv_2111_05947.isSymmetricPrivacyStackelbergEquilibrium_case1`,
  `Papers.arxiv_2111_05947.isStrongSymmetricPrivacyStackelbergEquilibrium_case1`
- `Papers.arxiv_2111_05947.symmStackelbergValue_le_extreme_of_small_rho`,
  `Papers.arxiv_2111_05947.isSymmetricPrivacyStackelbergEquilibrium_case2_small_rho`,
  `Papers.arxiv_2111_05947.isStrongSymmetricPrivacyStackelbergEquilibrium_case2_small_rho`,
  `Papers.arxiv_2111_05947.not_followerBestResponse_case1OptDecoderX_in_case2`
- `Papers.arxiv_2111_05947.exists_symmetricPrivacyStackelbergEquilibrium_case2_large_rho`,
  `Papers.arxiv_2111_05947.mem_stackelbergPlateauRegion_of_stackelberg_large_rho`,
  `Papers.arxiv_2111_05947.mem_frontier_stackelbergPlateauRegion_of_stackelberg_large_rho`
- `Papers.arxiv_2111_05947.remark_tc1_indep_private`,
  `Papers.arxiv_2111_05947.remark_tc2_mutualInfo_strict_lt`

## Source correspondence

- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Section III:
  Theorem 3.1 (``, Eq. (13) `\eqref{stack:strategies}`) and
  Remark 3.2 (``).
- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Appendix D
  (``).

## Formalization Notes

In Case (C2) for small $\rho$, Eq. (13) specifies constant $\hat{X}$-decoders ($\{00, 11\}$),
which are strictly suboptimal against anti-diagonal encoders (`` vs.
Table I and ``); the repaired equilibrium pairs the encoder with
`optDecoderX` (an anti-diagonal decoder). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_05947

/-! ### Stackelberg Equilibria -/

section StackelbergEquilibria

/-- Non-vacuity of the small-$\rho$ regime under strict cross-prior dominance: the upper threshold
$4 \min\{q_1, 1 - q_1\}$ is strictly positive. -/
theorem four_min_publicZeroProb_pos_of_isStrictMinCrossPrior {P : PMF (Bool × Bool)}
    (hcross : IsStrictMinCrossPrior P) :
    0 < 4 * min (publicZeroProb P) (1 - publicZeroProb P) := by
  have hq_pos := publicZeroProb_pos_of_isStrictMinCrossPrior hcross
  have hq_lt1 := publicZeroProb_lt_one_of_isStrictMinCrossPrior hcross
  have hmin : 0 < min (publicZeroProb P) (1 - publicZeroProb P) :=
    lt_min hq_pos (sub_pos.2 hq_lt1)
  linarith

private def genMutualInfoFun (P : PMF (Bool × Bool)) (κ₁ κ₂ κ₃ κ₄ δ₁ δ₂ : ℝ) : ℝ :=
  let t₁ := δ₁ * κ₁ + δ₂ * (1 - κ₁)
  let t₂ := δ₁ * κ₂ + δ₂ * (1 - κ₂)
  let t₃ := δ₁ * κ₃ + δ₂ * (1 - κ₃)
  let t₄ := δ₁ * κ₄ + δ₂ * (1 - κ₄)
  let q₁ := publicZeroProb P
  let p₁ := prior00 P * t₁ + prior10 P * t₃
  let p₂ := prior01 P * t₂ + prior11 P * t₄
  Real.binEntropy q₁ / Real.log 2 + Real.binEntropy (p₁ + p₂) / Real.log 2 -
    (Real.negMulLog p₁ + Real.negMulLog p₂ +
      Real.negMulLog (q₁ - p₁) + Real.negMulLog (1 - q₁ - p₂)) / Real.log 2

private lemma mutualInfoY_eq_genMutualInfoFun (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) {δ₁ δ₂ : ℝ}
    (hδ₁ : δ₁ ∈ Icc (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Icc (0 : ℝ) 1) :
    mutualInfoY P γe (mkDecoder δ₁ δ₂ hδ₁ hδ₂) =
      genMutualInfoFun P (encProb00 γe) (encProb01 γe) (encProb10 γe) (encProb11 γe) δ₁ δ₂ := by
  rw [mutualInfoY_eq_formula, genMutualInfoFun]
  simp only [jointYYhat00_def, jointYYhat10_def, effYProb00_def, effYProb01_def, effYProb10_def,
    effYProb11_def, decProb0_mkDecoder, decProb1_mkDecoder, binEntropyBits_def, Real.logb,
    Real.negMulLog_def]
  ring

private def genHammingFun (P : PMF (Bool × Bool)) (κ₁ κ₂ κ₃ κ₄ ε₁ ε₂ : ℝ) : ℝ :=
  let n₁ := ε₁ * κ₁ + ε₂ * (1 - κ₁)
  let n₂ := ε₁ * κ₂ + ε₂ * (1 - κ₂)
  let n₃ := ε₁ * κ₃ + ε₂ * (1 - κ₃)
  let n₄ := ε₁ * κ₄ + ε₂ * (1 - κ₄)
  prior00 P * (1 - n₁) + prior01 P * (1 - n₂) + prior10 P * n₃ + prior11 P * n₄

private lemma hammingLossX_eq_genHammingFun (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) {ε₁ ε₂ : ℝ}
    (hε₁ : ε₁ ∈ Icc (0 : ℝ) 1) (hε₂ : ε₂ ∈ Icc (0 : ℝ) 1) :
    hammingLossX P γe (mkDecoder ε₁ ε₂ hε₁ hε₂) =
      genHammingFun P (encProb00 γe) (encProb01 γe) (encProb10 γe) (encProb11 γe) ε₁ ε₂ := by
  rw [hammingLossX_eq_formula, genHammingFun, effXProb00_def, effXProb01_def,
    effXProb10_def, effXProb11_def, decProb0_mkDecoder, decProb1_mkDecoder]

private lemma hammingLossX_decoder_zero_zero_gen (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) :
    hammingLossX P γe (mkDecoder 0 0 zero_mem_Icc zero_mem_Icc) = privateZeroProb P := by
  rw [hammingLossX_eq_formula, privateZeroProb_def]
  simp only [effXProb00_def, effXProb01_def, effXProb10_def, effXProb11_def,
    decProb0_mkDecoder, decProb1_mkDecoder]
  ring

private lemma hammingLossX_decoder_one_one_gen (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) :
    hammingLossX P γe (mkDecoder 1 1 one_mem_Icc one_mem_Icc) = privateOneProb P := by
  rw [hammingLossX_eq_formula, privateOneProb_def]
  simp only [effXProb00_def, effXProb01_def, effXProb10_def, effXProb11_def,
    decProb0_mkDecoder, decProb1_mkDecoder]
  ring

private lemma exists_bestResponse_general (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) :
    ∃ γdx γdy : DiscreteChannel Bool Bool,
      (∀ γdx' γdy' : DiscreteChannel Bool Bool,
        decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy) ∧
      hammingLossX P γe γdx ≤ min (privateZeroProb P) (privateOneProb P) := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hS_ne : S.Nonempty := ⟨(0, 0), zero_mem_Icc, zero_mem_Icc⟩
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcont_mi : Continuous (fun δ : ℝ × ℝ ↦
      genMutualInfoFun P (encProb00 γe) (encProb01 γe) (encProb10 γe) (encProb11 γe)
        δ.1 δ.2) := by
    dsimp only [genMutualInfoFun]
    fun_prop
  have hcont_ham : Continuous (fun ε : ℝ × ℝ ↦
      genHammingFun P (encProb00 γe) (encProb01 γe) (encProb10 γe) (encProb11 γe)
        ε.1 ε.2) := by
    dsimp only [genHammingFun]
    fun_prop
  obtain ⟨δStar, hδStar_mem, hδStar_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont_mi.continuousOn
  obtain ⟨εStar, hεStar_mem, hεStar_min⟩ := hS_comp.exists_isMinOn hS_ne hcont_ham.continuousOn
  let γdx := mkDecoder εStar.1 εStar.2 hεStar_mem.1 hεStar_mem.2
  let γdy := mkDecoder δStar.1 δStar.2 hδStar_mem.1 hδStar_mem.2
  have hmi_max : ∀ γdy' : DiscreteChannel Bool Bool,
      mutualInfoY P γe γdy' ≤ mutualInfoY P γe γdy := fun γdy' ↦ by
    rw [eq_mkDecoder γdy',
      mutualInfoY_eq_genMutualInfoFun P γe (decProb0_mem_Icc γdy') (decProb1_mem_Icc γdy'),
      mutualInfoY_eq_genMutualInfoFun P γe hδStar_mem.1 hδStar_mem.2]
    exact hδStar_max (mk_mem_prod (decProb0_mem_Icc γdy') (decProb1_mem_Icc γdy'))
  have hham_min : ∀ γdx' : DiscreteChannel Bool Bool,
      hammingLossX P γe γdx ≤ hammingLossX P γe γdx' := fun γdx' ↦ by
    rw [eq_mkDecoder γdx',
      hammingLossX_eq_genHammingFun P γe (decProb0_mem_Icc γdx') (decProb1_mem_Icc γdx'),
      hammingLossX_eq_genHammingFun P γe hεStar_mem.1 hεStar_mem.2]
    exact hεStar_min (mk_mem_prod (decProb0_mem_Icc γdx') (decProb1_mem_Icc γdx'))
  refine ⟨γdx, γdy, fun γdx' γdy' ↦ ?_, le_min ?_ ?_⟩
  · rw [decoderObj_def, decoderObj_def]
    linarith [hmi_max γdy', hham_min γdx']
  · simpa only [hammingLossX_decoder_zero_zero_gen] using
      hham_min (mkDecoder 0 0 zero_mem_Icc zero_mem_Icc)
  · simpa only [hammingLossX_decoder_one_one_gen] using
      hham_min (mkDecoder 1 1 one_mem_Icc one_mem_Icc)

private lemma mutualInfoY_eq_binEntropy_antiDiag (P : PMF (Bool × Bool))
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨ (encProb00 γe = 1 ∧ encProb01 γe = 0))
    {γdy : DiscreteChannel Bool Bool} (hdy : IsPureAntiDiagDecoder γdy) :
    mutualInfoY P γe γdy = binEntropyBits (publicZeroProb P) := by
  rw [eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym, eq_mkDecoder γdy,
    mutualInfoY_mkSymmetricEncoder]
  rw [isPureAntiDiagDecoder_iff] at hdy
  rcases hdy with ⟨d0, d1⟩ | ⟨d0, d1⟩
  · rw [d0, d1, symmMutualInfoFun_zero_one_eq_one_zero]
    rcases henc with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      simp [e0, e1, symmMutualInfoFun_one_zero_zero_one, symmMutualInfoFun_one_zero_one_zero]
  · rw [d0, d1]
    rcases henc with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      simp [e0, e1, symmMutualInfoFun_one_zero_zero_one, symmMutualInfoFun_one_zero_one_zero]

/-- General unconstrained Stackelberg equilibrium when
$\min\{a+b, c+d\} \le \min\{a+d, b+c\}$: for any privacy weight $\rho \ge 0$, any anti-diagonal
symmetric encoder ($\kappa_1\kappa_2 \in \{01, 10\}$), any anti-diagonal public decoder
($\delta_1\delta_2 \in \{01, 10\}$), and a prior-marginal constant private decoder
($\epsilon_1\epsilon_2 \in \{00, 11\}$ according to $a+b \le c+d$) form a Stackelberg equilibrium
even against non-symmetric encoder deviations. -/
theorem isPrivacyStackelbergEquilibrium_case1 (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hmin : IsMinPrivatePrior P) (hρ : 0 ≤ ρ)
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨ (encProb00 γe = 1 ∧ encProb01 γe = 0))
    {γdx γdy : DiscreteChannel Bool Bool}
    (hdx : IsCase1OptDecoderX P γdx) (hdy : IsPureAntiDiagDecoder γdy) :
    IsPrivacyStackelbergEquilibrium P ρ γe γdx γdy := by
  classical
  rw [isMinPrivatePrior_iff] at hmin
  let pick : DiscreteChannel (Bool × Bool) Bool →
      DiscreteChannel Bool Bool × DiscreteChannel Bool Bool := fun e ↦
    (Classical.choose (exists_bestResponse_general P e),
      Classical.choose (Classical.choose_spec (exists_bestResponse_general P e)))
  have hpick : ∀ e : DiscreteChannel (Bool × Bool) Bool,
      (∀ γdx' γdy' : DiscreteChannel Bool Bool,
        decoderObj P e γdx' γdy' ≤ decoderObj P e (pick e).1 (pick e).2) ∧
      hammingLossX P e (pick e).1 ≤ min (privateZeroProb P) (privateOneProb P) := fun e ↦
    Classical.choose_spec (Classical.choose_spec (exists_bestResponse_general P e))
  let br : DiscreteChannel (Bool × Bool) Bool →
      DiscreteChannel Bool Bool × DiscreteChannel Bool Bool :=
    fun e ↦ if e = γe then (γdx, γdy) else pick e
  have hbr_self : ∀ γdx' γdy' : DiscreteChannel Bool Bool,
      decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy := fun γdx' γdy' ↦ by
    rw [decoderObj_def, decoderObj_def]
    have hmi_le := mutualInfoY_le_of_isPureAntiDiagDecoder P hsym hdy γdy'
    have hham_eq :
        hammingLossX P γe γdx = symmMinHamming P (encProb00 γe) (encProb01 γe) := by
      refine hammingLossX_eq_symmMinHamming_of_isCase1OptDecoderX P hsym hdx ?_
      rcases henc with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1, symmMinHamming_zero_one, min_eq_left hmin]
      · rw [h0, h1, symmMinHamming_one_zero, min_eq_left hmin]
    have hham_le :
        symmMinHamming P (encProb00 γe) (encProb01 γe) ≤ hammingLossX P γe γdx' := by
      have h := hammingLossX_optDecoderX_le P (encProb00_mem_Icc γe) (encProb01_mem_Icc γe) γdx'
      rw [hammingLossX_mkSymmetricEncoder_optDecoderX,
        ← eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym] at h
      exact h
    linarith
  have hopt_mi : mutualInfoY P γe γdy = binEntropyBits (publicZeroProb P) :=
    mutualInfoY_eq_binEntropy_antiDiag P hsym henc hdy
  have hopt_ham : hammingLossX P γe γdx = min (privateZeroProb P) (privateOneProb P) :=
    hammingLossX_eq_min_private_of_isCase1OptDecoderX P hsym hdx
  refine (isPrivacyStackelbergEquilibrium_iff P ρ γe γdx γdy).2 ⟨br, ite_eq_left rfl, ?_, ?_⟩
  · intro γe' γdx' γdy'
    dsimp only [br]
    split_ifs with he
    · subst he; exact hbr_self γdx' γdy'
    · exact (hpick γe').1 γdx' γdy'
  · intro γe'
    rw [encoderObj_def, encoderObj_def, hopt_mi, hopt_ham]
    dsimp only [br]
    split_ifs with he
    · rw [he, hopt_mi, hopt_ham]
    · have hmi_le := mutualInfoY_le_binEntropyBits_publicZeroProb P γe' (pick γe').2
      have hham_le := (hpick γe').2
      nlinarith

/-- Symmetric Stackelberg equilibrium when $\min\{a+b, c+d\} \le \min\{a+d, b+c\}$: for any
privacy weight $\rho \ge 0$, any anti-diagonal symmetric encoder ($\kappa_1\kappa_2 \in
\{01, 10\}$), any anti-diagonal public decoder ($\delta_1\delta_2 \in \{01, 10\}$), and a
prior-marginal constant private decoder ($\epsilon_1\epsilon_2 \in \{00, 11\}$ according to
$a+b \le c+d$) form a Stackelberg equilibrium. -/
theorem isSymmetricPrivacyStackelbergEquilibrium_case1 (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hmin : IsMinPrivatePrior P) (hρ : 0 ≤ ρ)
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨ (encProb00 γe = 1 ∧ encProb01 γe = 0))
    {γdx γdy : DiscreteChannel Bool Bool}
    (hdx : IsCase1OptDecoderX P γdx) (hdy : IsPureAntiDiagDecoder γdy) :
    IsSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy :=
  (isPrivacyStackelbergEquilibrium_case1 P hmin hρ hsym henc hdx hdy).isSymmetric hsym

/-- Tie-independent strong Stackelberg equilibrium when $\min\{a+b, c+d\} \le \min\{a+d, b+c\}$
for every privacy weight $\rho \ge 0$. -/
theorem isStrongSymmetricPrivacyStackelbergEquilibrium_case1 (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hmin : IsMinPrivatePrior P) (hρ : 0 ≤ ρ)
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨ (encProb00 γe = 1 ∧ encProb01 γe = 0))
    {γdx γdy : DiscreteChannel Bool Bool}
    (hdx : IsCase1OptDecoderX P γdx) (hdy : IsPureAntiDiagDecoder γdy) :
    IsStrongSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy :=
  (isSymmetricPrivacyStackelbergEquilibrium_iff_strong P ρ γe γdx γdy).1
    (isSymmetricPrivacyStackelbergEquilibrium_case1 P hmin hρ hsym henc hdx hdy)

/-- Coordinate Stackelberg value bound for small $\rho$ under strict cross-prior dominance: when
$0 \le \rho \le 4 \min\{q_1, 1 - q_1\}$, the pure anti-diagonal encoder parameter $(1, 0)$
maximizes `symmStackelbergValue P ρ` over $[0, 1]^2$. -/
theorem symmStackelbergValue_le_extreme_of_small_rho (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hcross : IsStrictMinCrossPrior P) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 4 * min (publicZeroProb P) (1 - publicZeroProb P))
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    symmStackelbergValue P ρ κ₁ κ₂ ≤ symmStackelbergValue P ρ 1 0 := by
  rw [isStrictMinCrossPrior_iff] at hcross
  rw [symmStackelbergValue_def, symmStackelbergValue_def,
    symmMutualInfoFun_one_zero_one_zero, symmMinHamming_one_zero, min_eq_right hcross.le]
  have hinfo := four_min_prod_le_binEntropyBits_sub_symmMutualInfo P hκ₁ hκ₂
  rcases le_total (symmMinHamming P κ₁ κ₂) (min (agreeProb P) (disagreeProb P)) with hle | hgt
  · have hmi := symmMutualInfoFun_one_zero_le P hκ₁ hκ₂
    nlinarith
  · have hdiff : 0 ≤ symmMinHamming P κ₁ κ₂ - min (agreeProb P) (disagreeProb P) := by linarith
    have hmul : ρ * (symmMinHamming P κ₁ κ₂ - min (agreeProb P) (disagreeProb P)) ≤
        4 * min (publicZeroProb P) (1 - publicZeroProb P) *
          (symmMinHamming P κ₁ κ₂ - min (agreeProb P) (disagreeProb P)) :=
      mul_le_mul_of_nonneg_right hρ hdiff
    linarith

private lemma isPureAntiDiagDecoder_optDecoderX_of_antiDiag (P : PMF (Bool × Bool))
    (hcross : IsStrictMinCrossPrior P) {κ₁ κ₂ : ℝ}
    (henc : (κ₁ = 0 ∧ κ₂ = 1) ∨ (κ₁ = 1 ∧ κ₂ = 0)) :
    IsPureAntiDiagDecoder (optDecoderX P κ₁ κ₂) := by
  classical
  rw [isStrictMinCrossPrior_iff] at hcross
  have hsum_uv := agreeProb_add_disagreeProb P
  have hsum_01 := privateZeroProb_add_privateOneProb P
  have hmin_th : min (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂) <
      min (privateZeroProb P) (privateOneProb P) := by
    rcases henc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [symmTheta_zero_one, show 1 - disagreeProb P = agreeProb P by linarith,
        min_comm (disagreeProb P) (agreeProb P)]
      exact hcross
    · rw [symmTheta_one_zero, show 1 - agreeProb P = disagreeProb P by linarith]
      exact hcross
  rw [optDecoderX_def]
  rcases min_choice (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂) with hmin | hmin
  · rw [hmin] at hmin_th
    have hlt0 : symmTheta P κ₁ κ₂ < privateZeroProb P :=
      hmin_th.trans_le (min_le_left _ _)
    have hlt1 : symmTheta P κ₁ κ₂ < privateOneProb P :=
      hmin_th.trans_le (min_le_right _ _)
    simp [not_le.2 hlt0, hlt1.le]
  · rw [hmin] at hmin_th
    have hlt0 : 1 - symmTheta P κ₁ κ₂ < privateZeroProb P :=
      hmin_th.trans_le (min_le_left _ _)
    have hlt1 : 1 - symmTheta P κ₁ κ₂ < privateOneProb P :=
      hmin_th.trans_le (min_le_right _ _)
    have hgt0 : privateZeroProb P < symmTheta P κ₁ κ₂ := by linarith
    have hgt1 : privateOneProb P < symmTheta P κ₁ κ₂ := by linarith
    simp [hgt0.le, not_le.2 hgt1]

/-- Small-$\rho$ symmetric Stackelberg equilibrium under strict cross-prior dominance: when
$\min\{a+d, b+c\} < \min\{a+b, c+d\}$ and $0 \le \rho \le 4 \min\{q_1, 1 - q_1\}$, the
anti-diagonal encoder strategies $\kappa_1\kappa_2 \in \{01, 10\}$ and anti-diagonal public
decoders $\delta_1\delta_2 \in \{01, 10\}$ remain Stackelberg optimal when paired with the
anti-diagonal private-message decoder best response `optDecoderX`. -/
theorem isSymmetricPrivacyStackelbergEquilibrium_case2_small_rho (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hcross : IsStrictMinCrossPrior P) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 4 * min (publicZeroProb P) (1 - publicZeroProb P))
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨ (encProb00 γe = 1 ∧ encProb01 γe = 0))
    {γdy : DiscreteChannel Bool Bool} (hdy : IsPureAntiDiagDecoder γdy) :
    IsSymmetricPrivacyStackelbergEquilibrium P ρ γe
      (optDecoderX P (encProb00 γe) (encProb01 γe)) γdy ∧
      IsPureAntiDiagDecoder (optDecoderX P (encProb00 γe) (encProb01 γe)) := by
  refine ⟨?_, isPureAntiDiagDecoder_optDecoderX_of_antiDiag P hcross henc⟩
  rw [isSymmetricPrivacyStackelbergEquilibrium_iff_value]
  refine ⟨hsym, fun γdx' γdy' ↦ ?_, fun κ₁ hκ₁ κ₂ hκ₂ ↦ ?_⟩
  · rw [decoderObj_def, decoderObj_def]
    have hmi_le := mutualInfoY_le_of_isPureAntiDiagDecoder P hsym hdy γdy'
    have hham_le : hammingLossX P γe (optDecoderX P (encProb00 γe) (encProb01 γe)) ≤
        hammingLossX P γe γdx' := by
      have h := hammingLossX_optDecoderX_le P (encProb00_mem_Icc γe) (encProb01_mem_Icc γe) γdx'
      rwa [← eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym] at h
    linarith
  · have hle10 := symmStackelbergValue_le_extreme_of_small_rho P hcross hρ0 hρ hκ₁ hκ₂
    rcases henc with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
      have heq01 : symmStackelbergValue P ρ 0 1 = symmStackelbergValue P ρ 1 0 := by
        rw [symmStackelbergValue_def, symmStackelbergValue_def,
          symmMutualInfoFun_one_zero_zero_one, symmMutualInfoFun_one_zero_one_zero,
          symmMinHamming_zero_one, symmMinHamming_one_zero]
      linarith
    · rw [h0, h1]
      exact hle10

/-- Strong (tie-independent) small-$\rho$ Stackelberg equilibrium under strict cross-prior
dominance, pairing an anti-diagonal encoder and public decoder with the anti-diagonal private
decoder `optDecoderX`. -/
theorem isStrongSymmetricPrivacyStackelbergEquilibrium_case2_small_rho
    (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hcross : IsStrictMinCrossPrior P) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 4 * min (publicZeroProb P) (1 - publicZeroProb P))
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨ (encProb00 γe = 1 ∧ encProb01 γe = 0))
    {γdy : DiscreteChannel Bool Bool} (hdy : IsPureAntiDiagDecoder γdy) :
    IsStrongSymmetricPrivacyStackelbergEquilibrium P ρ γe
      (optDecoderX P (encProb00 γe) (encProb01 γe)) γdy ∧
      IsPureAntiDiagDecoder (optDecoderX P (encProb00 γe) (encProb01 γe)) := by
  have h := isSymmetricPrivacyStackelbergEquilibrium_case2_small_rho
    P hcross hρ0 hρ hsym henc hdy
  exact ⟨(isSymmetricPrivacyStackelbergEquilibrium_iff_strong P ρ γe
    (optDecoderX P (encProb00 γe) (encProb01 γe)) γdy).1 h.1, h.2⟩

/-- Under strict cross-prior dominance ($\min\{a+d, b+c\} < \min\{a+b, c+d\}$), any constant
private-message decoder $\epsilon_1\epsilon_2 \in \{00, 11\}$ is strictly suboptimal for the
follower whenever the symmetric encoder plays $\kappa_1\kappa_2 \in \{01, 10\}$. -/
theorem not_followerBestResponse_case1OptDecoderX_in_case2 (P : PMF (Bool × Bool))
    (hcross : IsStrictMinCrossPrior P)
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨ (encProb00 γe = 1 ∧ encProb01 γe = 0))
    {γdx γdy : DiscreteChannel Bool Bool} (hdx : IsCase1OptDecoderX P γdx) :
    decoderObj P γe γdx γdy <
      decoderObj P γe (optDecoderX P (encProb00 γe) (encProb01 γe)) γdy := by
  rw [isStrictMinCrossPrior_iff] at hcross
  rw [decoderObj_def, decoderObj_def]
  have h1 : hammingLossX P γe γdx = min (privateZeroProb P) (privateOneProb P) :=
    hammingLossX_eq_min_private_of_isCase1OptDecoderX P hsym hdx
  have h2 : hammingLossX P γe (optDecoderX P (encProb00 γe) (encProb01 γe)) =
      min (agreeProb P) (disagreeProb P) := by
    have hopt := hammingLossX_mkSymmetricEncoder_optDecoderX P
      (encProb00_mem_Icc γe) (encProb01_mem_Icc γe)
    rw [← eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym] at hopt
    rw [hopt]
    rcases henc with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
    · rw [h0, h1', symmMinHamming_zero_one, min_eq_right hcross.le]
    · rw [h0, h1', symmMinHamming_one_zero, min_eq_right hcross.le]
  linarith

/-- Large-$\rho$ symmetric Stackelberg equilibrium existence under strict cross-prior dominance:
whenever $\rho \ge 1 / (\min\{a+b, c+d\} - \min\{a+d, b+c\})$, there exists a symmetric
Stackelberg equilibrium whose encoder parameters lie on `frontier (stackelbergPlateauRegion P)`
and whose decoders retain the anti-diagonal $\hat{Y}$-decoder and constant $\hat{X}$-decoder
forms. -/
theorem exists_symmetricPrivacyStackelbergEquilibrium_case2_large_rho
    (P : PMF (Bool × Bool)) {ρ : ℝ} (hcross : IsStrictMinCrossPrior P)
    (hρ : 1 / (min (privateZeroProb P) (privateOneProb P) -
      min (agreeProb P) (disagreeProb P)) ≤ ρ) :
    ∃ (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool),
      IsSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy ∧
      (encProb00 γe, encProb01 γe) ∈ frontier (stackelbergPlateauRegion P) ∧
      IsPureAntiDiagDecoder γdy ∧
      IsCase1OptDecoderX P γdx := by
  have hS_ne := nonempty_stackelbergPlateauRegion P
  have hS_comp := isCompact_stackelbergPlateauRegion P
  have hS_conv := convex_stackelbergPlateauRegion P
  have hcont : ContinuousOn (fun κ : ℝ × ℝ ↦ symmStackelbergValue P ρ κ.1 κ.2)
      (stackelbergPlateauRegion P) := (continuous_symmStackelbergValue P ρ).continuousOn
  have hconv_val : ConvexOn ℝ (stackelbergPlateauRegion P)
      (fun κ : ℝ × ℝ ↦ symmStackelbergValue P ρ κ.1 κ.2) := by
    refine ⟨hS_conv, fun κ hκ κ' hκ' u v hu hv huv ↦ ?_⟩
    have hκ_mem := (mem_stackelbergPlateauRegion_iff P κ).1 hκ
    have hκ'_mem := (mem_stackelbergPlateauRegion_iff P κ').1 hκ'
    have hκ_prod : κ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hκ_mem.1, hκ_mem.2.1⟩
    have hκ'_prod : κ' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hκ'_mem.1, hκ'_mem.2.1⟩
    have hκ_comb := hS_conv hκ hκ' hu hv huv
    have hmi := (convexOn_symmMutualInfoFun_kappa P one_mem_Icc zero_mem_Icc).2
      hκ_prod hκ'_prod hu hv huv
    simp only [symmStackelbergValue_def, smul_eq_mul] at hmi ⊢
    rw [symmMinHamming_eq_min_private_of_mem_plateau hκ,
      symmMinHamming_eq_min_private_of_mem_plateau hκ',
      symmMinHamming_eq_min_private_of_mem_plateau hκ_comb]
    set m := min (privateZeroProb P) (privateOneProb P)
    have hlin_m : ρ * m = u * (ρ * m) + v * (ρ * m) := by
      rw [← add_mul, mul_comm ρ m, ← mul_assoc, huv, one_mul]
    linarith
  obtain ⟨⟨κ₁Star, κ₂Star⟩, hfr, hmaxS⟩ :=
    exists_max_on_frontier_of_compact_convex hS_ne hS_comp hcont hconv_val
  have hmemS : (κ₁Star, κ₂Star) ∈ stackelbergPlateauRegion P :=
    hS_comp.isClosed.frontier_subset hfr
  have hprodS := (mem_stackelbergPlateauRegion_iff P (κ₁Star, κ₂Star)).1 hmemS
  let γe := mkSymmetricEncoder κ₁Star κ₂Star hprodS.1 hprodS.2.1
  have hsym := isSymmetricEncoder_mkSymmetricEncoder κ₁Star κ₂Star hprodS.1 hprodS.2.1
  obtain ⟨γdx, hdx⟩ := exists_isCase1OptDecoderX P
  let γdy := mkDecoder 1 0 one_mem_Icc zero_mem_Icc
  have hdy : IsPureAntiDiagDecoder γdy := by simp [isPureAntiDiagDecoder_iff, γdy]
  refine ⟨γe, γdx, γdy, ?_, ?_, hdy, hdx⟩
  · rw [isSymmetricPrivacyStackelbergEquilibrium_iff_value]
    refine ⟨hsym, fun γdx' γdy' ↦ ?_, fun κ₁ hκ₁ κ₂ hκ₂ ↦ ?_⟩
    · rw [decoderObj_def, decoderObj_def]
      have hmi_le := mutualInfoY_le_of_isPureAntiDiagDecoder P hsym hdy γdy'
      have hham_eq :
          hammingLossX P γe γdx = symmMinHamming P (encProb00 γe) (encProb01 γe) := by
        refine hammingLossX_eq_symmMinHamming_of_isCase1OptDecoderX P hsym hdx ?_
        simpa [γe] using symmMinHamming_eq_min_private_of_mem_plateau hmemS
      have hham_le :
          symmMinHamming P (encProb00 γe) (encProb01 γe) ≤ hammingLossX P γe γdx' := by
        have h := hammingLossX_optDecoderX_le P (encProb00_mem_Icc γe) (encProb01_mem_Icc γe) γdx'
        rwa [hammingLossX_mkSymmetricEncoder_optDecoderX,
          ← eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym] at h
      linarith
    · simp only [γe, encProb00_mkSymmetricEncoder, encProb01_mkSymmetricEncoder]
      exact symmStackelbergValue_le_plateau_global P hcross hρ hmemS hmaxS hκ₁ hκ₂
  · simpa [γe] using hfr

/-- Necessity of distortion-plateau membership for large $\rho$: under strict cross-prior
dominance, whenever $\rho > 1 / (\min\{a+b, c+d\} - \min\{a+d, b+c\})$, every symmetric
Stackelberg equilibrium encoder lies in `stackelbergPlateauRegion P`. -/
theorem mem_stackelbergPlateauRegion_of_stackelberg_large_rho
    (P : PMF (Bool × Bool)) {ρ : ℝ} (hcross : IsStrictMinCrossPrior P)
    (hρ : 1 / (min (privateZeroProb P) (privateOneProb P) -
      min (agreeProb P) (disagreeProb P)) < ρ)
    {γe : DiscreteChannel (Bool × Bool) Bool} {γdx γdy : DiscreteChannel Bool Bool}
    (hst : IsSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy) :
    (encProb00 γe, encProb01 γe) ∈ stackelbergPlateauRegion P := by
  rw [isSymmetricPrivacyStackelbergEquilibrium_iff_value] at hst
  rcases hst with ⟨_, _, hopt⟩
  by_contra hnmem
  obtain ⟨κStar, hκStar, hlt⟩ :=
    symmStackelbergValue_lt_plateau_of_not_mem_plateau P hcross hρ
      (encProb00_mem_Icc γe) (encProb01_mem_Icc γe) hnmem
  have hprod := (mem_stackelbergPlateauRegion_iff P κStar).1 hκStar
  have hle := hopt κStar.1 hprod.1 κStar.2 hprod.2.1
  linarith

private def perspBinEntropy (x y : ℝ) : ℝ :=
  (x + y) * Real.binEntropy (x / (x + y))

private lemma perspBinEntropy_midpoint {xP yP xM yM : ℝ}
    (hxP : 0 ≤ xP) (hyP : 0 ≤ yP) (hSP : 0 < xP + yP)
    (hxM : 0 ≤ xM) (hyM : 0 ≤ yM) (hSM : 0 < xM + yM) :
    ((1 / 2 : ℝ) * perspBinEntropy xP yP + (1 / 2 : ℝ) * perspBinEntropy xM yM ≤
      perspBinEntropy ((xP + xM) / 2) ((yP + yM) / 2)) ∧
    ((1 / 2 : ℝ) * perspBinEntropy xP yP + (1 / 2 : ℝ) * perspBinEntropy xM yM =
      perspBinEntropy ((xP + xM) / 2) ((yP + yM) / 2) → xP * yM = yP * xM) := by
  let S_P := xP + yP
  let S_M := xM + yM
  let S_0 := (xP + xM) / 2 + (yP + yM) / 2
  have hS_sum : 0 < S_P + S_M := add_pos hSP hSM
  have hS_0 : 0 < S_0 := by dsimp [S_0]; linarith
  have hS_0_eq : S_0 = (S_P + S_M) / 2 := by dsimp [S_0, S_P, S_M]; ring
  have hSP' : S_P ≠ 0 := hSP.ne'
  have hSM' : S_M ≠ 0 := hSM.ne'
  let t : ℝ := S_P / (S_P + S_M)
  have ht_pos : 0 < t := div_pos hSP hS_sum
  have h1t_pos : 0 < 1 - t := by
    have : 1 - t = S_M / (S_P + S_M) := by dsimp [t]; field_simp [hS_sum.ne']; ring
    rw [this]
    exact div_pos hSM hS_sum
  have hcomb : t * (xP / S_P) + (1 - t) * (xM / S_M) = ((xP + xM) / 2) / S_0 := by
    rw [hS_0_eq]; dsimp [t]; field_simp [hSP', hSM', hS_sum.ne']; ring
  have huP : xP / S_P ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hxP hSP.le, div_le_one_of_le₀ (le_add_of_nonneg_right hyP) hSP.le⟩
  have huM : xM / S_M ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hxM hSM.le, div_le_one_of_le₀ (le_add_of_nonneg_right hyM) hSM.le⟩
  have hlhs : S_0 * (t * Real.binEntropy (xP / S_P) + (1 - t) * Real.binEntropy (xM / S_M)) =
      (1 / 2 : ℝ) * perspBinEntropy xP yP + (1 / 2 : ℝ) * perspBinEntropy xM yM := by
    have ht1 : S_0 * t = (1 / 2 : ℝ) * S_P := by
      rw [hS_0_eq]; dsimp [t]; field_simp [hS_sum.ne']
    have ht2 : S_0 * (1 - t) = (1 / 2 : ℝ) * S_M := by
      rw [hS_0_eq]; dsimp [t]; field_simp [hS_sum.ne']; ring
    rw [mul_add, ← mul_assoc, ← mul_assoc, ht1, ht2]
    dsimp [perspBinEntropy, S_P, S_M]
    ring
  have hrhs : S_0 * Real.binEntropy (((xP + xM) / 2) / S_0) =
      perspBinEntropy ((xP + xM) / 2) ((yP + yM) / 2) := by
    dsimp [perspBinEntropy, S_0]
  refine ⟨?_, fun heq ↦ ?_⟩
  · have hconc := Real.strictConcave_binEntropy.concaveOn.2 huP huM ht_pos.le h1t_pos.le
      (add_sub_cancel t 1)
    simp only [smul_eq_mul] at hconc
    rw [hcomb] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hS_0.le
    linarith
  · have heq_ent : t * Real.binEntropy (xP / S_P) + (1 - t) * Real.binEntropy (xM / S_M) =
        Real.binEntropy (((xP + xM) / 2) / S_0) :=
      mul_left_cancel₀ hS_0.ne' (by linarith)
    have hratio : xP / S_P = xM / S_M := by
      by_contra hne
      have hlt := Real.strictConcave_binEntropy.2 huP huM hne ht_pos h1t_pos (add_sub_cancel t 1)
      simp only [smul_eq_mul] at hlt
      rw [hcomb, heq_ent] at hlt
      exact lt_irrefl _ hlt
    rw [div_eq_div_iff hSP' hSM'] at hratio
    dsimp [S_P, S_M] at hratio
    linarith

private lemma binEntropyBits_sub_symmMutualInfo_eq_persp (P : PMF (Bool × Bool))
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    let q₁ := publicZeroProb P
    let p₁ := prior00 P * κ₁ + prior10 P * (1 - κ₂)
    let p₂ := prior01 P * κ₂ + prior11 P * (1 - κ₁)
    binEntropyBits q₁ - symmMutualInfoFun P 1 0 κ₁ κ₂ =
      (perspBinEntropy p₁ p₂ + perspBinEntropy (q₁ - p₁) (1 - q₁ - p₂)) / Real.log 2 := by
  intro q₁ p₁ p₂
  have hp₁0 : 0 ≤ p₁ := add_nonneg (mul_nonneg (prior00_nonneg P) hκ₁.1)
    (mul_nonneg (prior10_nonneg P) (sub_nonneg.2 hκ₂.2))
  have hp₁q : p₁ ≤ q₁ := by
    dsimp [p₁, q₁]; rw [publicZeroProb_def]
    nlinarith [prior00_nonneg P, prior10_nonneg P, hκ₁.2, hκ₂.1]
  have hp₂0 : 0 ≤ p₂ := add_nonneg (mul_nonneg (prior01_nonneg P) hκ₂.1)
    (mul_nonneg (prior11_nonneg P) (sub_nonneg.2 hκ₁.2))
  have hp₂q : p₂ ≤ 1 - q₁ := by
    dsimp [p₂, q₁]; rw [one_sub_publicZeroProb]
    nlinarith [prior01_nonneg P, prior11_nonneg P, hκ₂.2, hκ₁.1]
  have h1 := add_mul_binEntropyBits_div hp₁0 hp₂0
  have h2 := add_mul_binEntropyBits_div (sub_nonneg.2 hp₁q) (sub_nonneg.2 hp₂q)
  have hsub : binEntropyBits q₁ - symmMutualInfoFun P 1 0 κ₁ κ₂ =
      (p₁ + p₂) * binEntropyBits (p₁ / (p₁ + p₂)) +
        ((q₁ - p₁) + (1 - q₁ - p₂)) *
          binEntropyBits ((q₁ - p₁) / ((q₁ - p₁) + (1 - q₁ - p₂))) := by
    rw [h1, h2, show (q₁ - p₁) + (1 - q₁ - p₂) = 1 - (p₁ + p₂) by ring]
    simp only [symmMutualInfoFun_def, binEntropyBits_eq_logb, one_mul, zero_mul, add_zero]
    dsimp [p₁, p₂, q₁]
    ring
  rw [hsub]
  dsimp [perspBinEntropy]
  simp only [binEntropyBits_def]
  ring

private lemma symmMutualInfoFun_midpoint_eq_imp_cross (P : PMF (Bool × Bool))
    {kP kM : ℝ × ℝ}
    (hkP1 : kP.1 ∈ Ioo (0 : ℝ) 1) (hkP2 : kP.2 ∈ Ioo (0 : ℝ) 1)
    (hkM1 : kM.1 ∈ Ioo (0 : ℝ) 1) (hkM2 : kM.2 ∈ Ioo (0 : ℝ) 1)
    (heq :
      (1 / 2 : ℝ) * symmMutualInfoFun P 1 0 kP.1 kP.2 +
        (1 / 2 : ℝ) * symmMutualInfoFun P 1 0 kM.1 kM.2 =
          symmMutualInfoFun P 1 0 ((kP.1 + kM.1) / 2) ((kP.2 + kM.2) / 2)) :
    (prior00 P * kP.1 + prior10 P * (1 - kP.2)) *
        (prior01 P * kM.2 + prior11 P * (1 - kM.1)) =
      (prior01 P * kP.2 + prior11 P * (1 - kP.1)) *
        (prior00 P * kM.1 + prior10 P * (1 - kM.2)) ∧
    (prior00 P * (1 - kP.1) + prior10 P * kP.2) *
        (prior01 P * (1 - kM.2) + prior11 P * kM.1) =
      (prior01 P * (1 - kP.2) + prior11 P * kP.1) *
        (prior00 P * (1 - kM.1) + prior10 P * kM.2) := by
  let q₁ := publicZeroProb P
  let p1P := prior00 P * kP.1 + prior10 P * (1 - kP.2)
  let p2P := prior01 P * kP.2 + prior11 P * (1 - kP.1)
  let p1M := prior00 P * kM.1 + prior10 P * (1 - kM.2)
  let p2M := prior01 P * kM.2 + prior11 P * (1 - kM.1)
  let p10 := (p1P + p1M) / 2
  let p20 := (p2P + p2M) / 2
  have hmid1 : (kP.1 + kM.1) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hkP1.1, hkM1.1], by linarith [hkP1.2, hkM1.2]⟩
  have hmid2 : (kP.2 + kM.2) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hkP2.1, hkM2.1], by linarith [hkP2.2, hkM2.2]⟩
  have hr1_eq : ∀ {x y : ℝ}, q₁ - (prior00 P * x + prior10 P * (1 - y)) =
      prior00 P * (1 - x) + prior10 P * y := fun {x y} ↦ by
    dsimp [q₁]; rw [publicZeroProb_def]; ring
  have hr2_eq : ∀ {x y : ℝ}, 1 - q₁ - (prior01 P * y + prior11 P * (1 - x)) =
      prior01 P * (1 - y) + prior11 P * x := fun {x y} ↦ by
    dsimp [q₁]; rw [one_sub_publicZeroProb]; ring
  have hbounds : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 →
      0 ≤ prior00 P * x + prior10 P * (1 - y) ∧
      0 ≤ prior01 P * y + prior11 P * (1 - x) ∧
      0 ≤ q₁ - (prior00 P * x + prior10 P * (1 - y)) ∧
      0 ≤ 1 - q₁ - (prior01 P * y + prior11 P * (1 - x)) ∧
      0 < (prior00 P * x + prior10 P * (1 - y)) + (prior01 P * y + prior11 P * (1 - x)) ∧
      0 < (q₁ - (prior00 P * x + prior10 P * (1 - y))) +
        (1 - q₁ - (prior01 P * y + prior11 P * (1 - x))) := fun {x y} hx hy ↦ by
    let m := min (min x (1 - x)) (min y (1 - y))
    have hm0 : 0 < m := lt_min (lt_min hx.1 (sub_pos.2 hx.2)) (lt_min hy.1 (sub_pos.2 hy.2))
    have hmx : m ≤ x := (min_le_left _ _).trans (min_le_left _ _)
    have hm1x : m ≤ 1 - x := (min_le_left _ _).trans (min_le_right _ _)
    have hmy : m ≤ y := (min_le_right _ _).trans (min_le_left _ _)
    have hm1y : m ≤ 1 - y := (min_le_right _ _).trans (min_le_right _ _)
    have ha := prior00_nonneg P
    have hb := prior01_nonneg P
    have hc := prior10_nonneg P
    have hd := prior11_nonneg P
    have h1x := sub_nonneg.2 hx.2.le
    have h1y := sub_nonneg.2 hy.2.le
    have hlo : m = (prior00 P + prior01 P + prior10 P + prior11 P) * m := by
      rw [prior_sum_eq_one P, one_mul]
    refine ⟨add_nonneg (mul_nonneg ha hx.1.le) (mul_nonneg hc h1y),
      add_nonneg (mul_nonneg hb hy.1.le) (mul_nonneg hd h1x),
      by rw [hr1_eq]; exact add_nonneg (mul_nonneg ha h1x) (mul_nonneg hc hy.1.le),
      by rw [hr2_eq]; exact add_nonneg (mul_nonneg hb h1y) (mul_nonneg hd hx.1.le),
      by linarith only [hm0, hlo, mul_le_mul_of_nonneg_left hmx ha,
          mul_le_mul_of_nonneg_left hmy hb, mul_le_mul_of_nonneg_left hm1y hc,
          mul_le_mul_of_nonneg_left hm1x hd],
      by rw [hr1_eq, hr2_eq]; linarith only [hm0, hlo, mul_le_mul_of_nonneg_left hm1x ha,
          mul_le_mul_of_nonneg_left hm1y hb, mul_le_mul_of_nonneg_left hmy hc,
          mul_le_mul_of_nonneg_left hmx hd]⟩
  have hBP := hbounds hkP1 hkP2
  have hBM := hbounds hkM1 hkM2
  have hEP := binEntropyBits_sub_symmMutualInfo_eq_persp P (Ioo_subset_Icc_self hkP1)
    (Ioo_subset_Icc_self hkP2)
  have hEM := binEntropyBits_sub_symmMutualInfo_eq_persp P (Ioo_subset_Icc_self hkM1)
    (Ioo_subset_Icc_self hkM2)
  have hE0 := binEntropyBits_sub_symmMutualInfo_eq_persp P hmid1 hmid2
  have hp10_eq : prior00 P * ((kP.1 + kM.1) / 2) + prior10 P * (1 - (kP.2 + kM.2) / 2) = p10 := by
    dsimp [p10, p1P, p1M]; ring
  have hp20_eq : prior01 P * ((kP.2 + kM.2) / 2) + prior11 P * (1 - (kP.1 + kM.1) / 2) = p20 := by
    dsimp [p20, p2P, p2M]; ring
  have hr10_eq : q₁ - p10 = ((q₁ - p1P) + (q₁ - p1M)) / 2 := by ring
  have hr20_eq : 1 - q₁ - p20 = ((1 - q₁ - p2P) + (1 - q₁ - p2M)) / 2 := by ring
  let sP := perspBinEntropy p1P p2P + perspBinEntropy (q₁ - p1P) (1 - q₁ - p2P)
  let sM := perspBinEntropy p1M p2M + perspBinEntropy (q₁ - p1M) (1 - q₁ - p2M)
  let s0 := perspBinEntropy p10 p20 + perspBinEntropy (q₁ - p10) (1 - q₁ - p20)
  dsimp only at hEP hEM hE0
  change binEntropyBits q₁ - symmMutualInfoFun P 1 0 kP.1 kP.2 = sP / Real.log 2 at hEP
  change binEntropyBits q₁ - symmMutualInfoFun P 1 0 kM.1 kM.2 = sM / Real.log 2 at hEM
  rw [hp10_eq, hp20_eq] at hE0
  change binEntropyBits q₁ - symmMutualInfoFun P 1 0 ((kP.1 + kM.1) / 2) ((kP.2 + kM.2) / 2) =
    s0 / Real.log 2 at hE0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_persp : (1 / 2 : ℝ) * sP + (1 / 2 : ℝ) * sM = s0 := by
    have hdiv : ((1 / 2 : ℝ) * sP + (1 / 2 : ℝ) * sM) / Real.log 2 = s0 / Real.log 2 := by
      rw [add_div, mul_div_assoc, mul_div_assoc, ← hEP, ← hEM, ← hE0]
      linarith only [heq]
    have hmul := congrArg (· * Real.log 2) hdiv
    rwa [div_mul_cancel₀ _ hlog2.ne', div_mul_cancel₀ _ hlog2.ne'] at hmul
  obtain ⟨hle1, himp1⟩ :=
    perspBinEntropy_midpoint hBP.1 hBP.2.1 hBP.2.2.2.2.1 hBM.1 hBM.2.1 hBM.2.2.2.2.1
  obtain ⟨hle2, himp2⟩ :=
    perspBinEntropy_midpoint hBP.2.2.1 hBP.2.2.2.1 hBP.2.2.2.2.2
      hBM.2.2.1 hBM.2.2.2.1 hBM.2.2.2.2.2
  rw [← hr10_eq, ← hr20_eq] at hle2 himp2
  dsimp only [sP, sM, s0] at hsum_persp
  have hcross1 := himp1 (by linarith only [hsum_persp, hle1, hle2])
  have hcross2 := himp2 (by linarith only [hsum_persp, hle1, hle2])
  rw [hr1_eq, hr1_eq, hr2_eq, hr2_eq] at hcross2
  exact ⟨hcross1, hcross2⟩

private lemma frontier_cross_contradiction (P : PMF (Bool × Bool))
    (hcross : IsStrictMinCrossPrior P) (κ₀ : ℝ × ℝ) {ε : ℝ} (hε0 : 0 < ε)
    (hc1a : (prior00 P * (κ₀.1 + ε) + prior10 P * (1 - κ₀.2)) *
        (prior01 P * κ₀.2 + prior11 P * (1 - (κ₀.1 - ε))) =
      (prior01 P * κ₀.2 + prior11 P * (1 - (κ₀.1 + ε))) *
        (prior00 P * (κ₀.1 - ε) + prior10 P * (1 - κ₀.2)))
    (hc1b : (prior00 P * (1 - (κ₀.1 + ε)) + prior10 P * κ₀.2) *
        (prior01 P * (1 - κ₀.2) + prior11 P * (κ₀.1 - ε)) =
      (prior01 P * (1 - κ₀.2) + prior11 P * (κ₀.1 + ε)) *
        (prior00 P * (1 - (κ₀.1 - ε)) + prior10 P * κ₀.2))
    (hc2a : (prior00 P * κ₀.1 + prior10 P * (1 - (κ₀.2 + ε))) *
        (prior01 P * (κ₀.2 - ε) + prior11 P * (1 - κ₀.1)) =
      (prior01 P * (κ₀.2 + ε) + prior11 P * (1 - κ₀.1)) *
        (prior00 P * κ₀.1 + prior10 P * (1 - (κ₀.2 - ε))))
    (hc2b : (prior00 P * (1 - κ₀.1) + prior10 P * (κ₀.2 + ε)) *
        (prior01 P * (1 - (κ₀.2 - ε)) + prior11 P * κ₀.1) =
      (prior01 P * (1 - (κ₀.2 + ε)) + prior11 P * κ₀.1) *
        (prior00 P * (1 - κ₀.1) + prior10 P * (κ₀.2 - ε))) : False := by
  let a := prior00 P
  let b := prior01 P
  let c := prior10 P
  let d := prior11 P
  let p₁ := a * κ₀.1 + c * (1 - κ₀.2)
  let p₂ := b * κ₀.2 + d * (1 - κ₀.1)
  let r₁ := a * (1 - κ₀.1) + c * κ₀.2
  let r₂ := b * (1 - κ₀.2) + d * κ₀.1
  have h2ε_ne : (2 * ε : ℝ) ≠ 0 := (mul_pos zero_lt_two hε0).ne'
  have h1a : p₁ * d + p₂ * a = 0 := by
    have hdiff : (a * (κ₀.1 + ε) + c * (1 - κ₀.2)) * (b * κ₀.2 + d * (1 - (κ₀.1 - ε))) -
        (b * κ₀.2 + d * (1 - (κ₀.1 + ε))) * (a * (κ₀.1 - ε) + c * (1 - κ₀.2)) =
          2 * ε * (p₁ * d + p₂ * a) := by dsimp [p₁, p₂]; ring
    rw [hc1a, sub_self] at hdiff; exact (mul_eq_zero.mp hdiff.symm).resolve_left h2ε_ne
  have h1b : r₁ * d + r₂ * a = 0 := by
    have hdiff : (a * (1 - (κ₀.1 + ε)) + c * κ₀.2) * (b * (1 - κ₀.2) + d * (κ₀.1 - ε)) -
        (b * (1 - κ₀.2) + d * (κ₀.1 + ε)) * (a * (1 - (κ₀.1 - ε)) + c * κ₀.2) =
          -(2 * ε * (r₁ * d + r₂ * a)) := by dsimp [r₁, r₂]; ring
    rw [hc1b, sub_self, eq_comm, neg_eq_zero] at hdiff
    exact (mul_eq_zero.mp hdiff).resolve_left h2ε_ne
  have h2a : p₁ * b + p₂ * c = 0 := by
    have hdiff : (a * κ₀.1 + c * (1 - (κ₀.2 + ε))) * (b * (κ₀.2 - ε) + d * (1 - κ₀.1)) -
        (b * (κ₀.2 + ε) + d * (1 - κ₀.1)) * (a * κ₀.1 + c * (1 - (κ₀.2 - ε))) =
          -(2 * ε * (p₁ * b + p₂ * c)) := by dsimp [p₁, p₂]; ring
    rw [hc2a, sub_self, eq_comm, neg_eq_zero] at hdiff
    exact (mul_eq_zero.mp hdiff).resolve_left h2ε_ne
  have h2b : r₁ * b + r₂ * c = 0 := by
    have hdiff : (a * (1 - κ₀.1) + c * (κ₀.2 + ε)) * (b * (1 - (κ₀.2 - ε)) + d * κ₀.1) -
        (b * (1 - (κ₀.2 + ε)) + d * κ₀.1) * (a * (1 - κ₀.1) + c * (κ₀.2 - ε)) =
          2 * ε * (r₁ * b + r₂ * c) := by dsimp [r₁, r₂]; ring
    rw [hc2b, sub_self] at hdiff; exact (mul_eq_zero.mp hdiff.symm).resolve_left h2ε_ne
  have hq₁_eq : publicZeroProb P = a + c := publicZeroProb_def P
  have hq₂_eq : 1 - publicZeroProb P = b + d := one_sub_publicZeroProb P
  have hqd : publicZeroProb P * d + (1 - publicZeroProb P) * a = 0 := by
    have hs : publicZeroProb P * d + (1 - publicZeroProb P) * a =
        (p₁ * d + p₂ * a) + (r₁ * d + r₂ * a) := by
      dsimp [p₁, p₂, r₁, r₂]; rw [hq₂_eq, hq₁_eq]; ring
    rw [hs, h1a, h1b, add_zero]
  have hqb : publicZeroProb P * b + (1 - publicZeroProb P) * c = 0 := by
    have hs : publicZeroProb P * b + (1 - publicZeroProb P) * c =
        (p₁ * b + p₂ * c) + (r₁ * b + r₂ * c) := by
      dsimp [p₁, p₂, r₁, r₂]; rw [hq₂_eq, hq₁_eq]; ring
    rw [hs, h2a, h2b, add_zero]
  have hq_pos : 0 < publicZeroProb P := publicZeroProb_pos_of_isStrictMinCrossPrior hcross
  have h1q_pos : 0 < 1 - publicZeroProb P :=
    sub_pos.2 (publicZeroProb_lt_one_of_isStrictMinCrossPrior hcross)
  have hzero : ∀ {u v x y : ℝ}, 0 < u → 0 < v → 0 ≤ x → 0 ≤ y → u * x + v * y = 0 →
      x = 0 ∧ y = 0 := fun hu hv hx hy h ↦ by
    have hux := mul_nonneg hu.le hx
    have hvy := mul_nonneg hv.le hy
    exact ⟨(mul_eq_zero.mp (by linarith only [hux, hvy, h])).resolve_left hu.ne',
      (mul_eq_zero.mp (by linarith only [hux, hvy, h])).resolve_left hv.ne'⟩
  obtain ⟨hd_z, ha_z⟩ := hzero hq_pos h1q_pos (prior11_nonneg P) (prior00_nonneg P) hqd
  obtain ⟨hb_z, hc_z⟩ := hzero hq_pos h1q_pos (prior01_nonneg P) (prior10_nonneg P) hqb
  have hsum := prior_sum_eq_one P
  rw [ha_z, hb_z, hc_z, hd_z] at hsum
  norm_num at hsum

/-- Frontier necessity for every large-$\rho$ Stackelberg equilibrium under strict cross-prior
dominance: whenever $\rho > 1 / (\min\{a+b, c+d\} - \min\{a+d, b+c\})$, the encoder parameters
of every symmetric Stackelberg equilibrium lie on `frontier (stackelbergPlateauRegion P)`. -/
theorem mem_frontier_stackelbergPlateauRegion_of_stackelberg_large_rho
    (P : PMF (Bool × Bool)) {ρ : ℝ} (hcross : IsStrictMinCrossPrior P)
    (hρ : 1 / (min (privateZeroProb P) (privateOneProb P) -
      min (agreeProb P) (disagreeProb P)) < ρ)
    {γe : DiscreteChannel (Bool × Bool) Bool} {γdx γdy : DiscreteChannel Bool Bool}
    (hst : IsSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy) :
    (encProb00 γe, encProb01 γe) ∈ frontier (stackelbergPlateauRegion P) := by
  let κ₀ : ℝ × ℝ := (encProb00 γe, encProb01 γe)
  have hmem₀ : κ₀ ∈ stackelbergPlateauRegion P :=
    mem_stackelbergPlateauRegion_of_stackelberg_large_rho P hcross hρ hst
  refine ⟨subset_closure hmem₀, fun h_int ↦ ?_⟩
  obtain ⟨r, hr0, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior κ₀ h_int
  let ε : ℝ := r / 3
  have hε0 : 0 < ε := by positivity
  have h2ε_nn : 0 ≤ 2 * ε := by positivity
  have hz : |(0 : ℝ)| ≤ 2 * ε := by rw [abs_zero]; exact h2ε_nn
  have hball_plat : ∀ {u v : ℝ}, |u| ≤ 2 * ε → |v| ≤ 2 * ε →
      (κ₀.1 + u, κ₀.2 + v) ∈ stackelbergPlateauRegion P := fun {u v} hu hv ↦ by
    refine interior_subset (hr_ball ?_)
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [add_sub_cancel_left]
    exact max_lt (lt_of_le_of_lt hu (by dsimp [ε]; linarith))
      (lt_of_le_of_lt hv (by dsimp [ε]; linarith))
  have hε_le : |ε| ≤ 2 * ε := by rw [abs_of_pos hε0]; linarith
  have hnε_le : |-ε| ≤ 2 * ε := by rw [abs_neg, abs_of_pos hε0]; linarith
  have hκp1 := hball_plat hε_le hz; rw [add_zero] at hκp1
  have hκm1 := hball_plat hnε_le hz; rw [add_zero, ← sub_eq_add_neg] at hκm1
  have hκp2 := hball_plat hz hε_le; rw [add_zero] at hκp2
  have hκm2 := hball_plat hz hnε_le; rw [add_zero, ← sub_eq_add_neg] at hκm2
  have h1_b : 2 * ε ≤ κ₀.1 ∧ κ₀.1 + 2 * ε ≤ 1 := by
    have hm := (mem_stackelbergPlateauRegion_iff P _).1
      (hball_plat (u := -(2 * ε)) (v := 0) (by rw [abs_neg, abs_of_nonneg h2ε_nn]) hz)
    have hp := (mem_stackelbergPlateauRegion_iff P _).1
      (hball_plat (u := 2 * ε) (v := 0) (by rw [abs_of_nonneg h2ε_nn]) hz)
    exact ⟨by linarith only [hm.1.1], by linarith only [hp.1.2]⟩
  have h2_b : 2 * ε ≤ κ₀.2 ∧ κ₀.2 + 2 * ε ≤ 1 := by
    have hm := (mem_stackelbergPlateauRegion_iff P _).1
      (hball_plat (u := 0) (v := -(2 * ε)) hz (by rw [abs_neg, abs_of_nonneg h2ε_nn]))
    have hp := (mem_stackelbergPlateauRegion_iff P _).1
      (hball_plat (u := 0) (v := 2 * ε) hz (by rw [abs_of_nonneg h2ε_nn]))
    exact ⟨by linarith only [hm.2.1.1], by linarith only [hp.2.1.2]⟩
  have hIoo : ∀ {x : ℝ}, 2 * ε ≤ x → x + 2 * ε ≤ 1 →
      x ∈ Ioo (0 : ℝ) 1 ∧ x + ε ∈ Ioo (0 : ℝ) 1 ∧ x - ε ∈ Ioo (0 : ℝ) 1 := fun hlo hhi ↦
    ⟨⟨by linarith only [hε0, hlo], by linarith only [hε0, hhi]⟩,
     ⟨by linarith only [hε0, hlo], by linarith only [hε0, hhi]⟩,
     ⟨by linarith only [hε0, hlo], by linarith only [hε0, hhi]⟩⟩
  obtain ⟨h01, hp1, hm1⟩ := hIoo h1_b.1 h1_b.2
  obtain ⟨h02, hp2, hm2⟩ := hIoo h2_b.1 h2_b.2
  have hopt := ((isSymmetricPrivacyStackelbergEquilibrium_iff_value P ρ γe γdx γdy).1 hst).2.2
  have hmi_le_plat : ∀ {κ : ℝ × ℝ}, κ ∈ stackelbergPlateauRegion P →
      symmMutualInfoFun P 1 0 κ.1 κ.2 ≤ symmMutualInfoFun P 1 0 κ₀.1 κ₀.2 := fun {κ} hκ ↦ by
    have hprod := (mem_stackelbergPlateauRegion_iff P κ).1 hκ
    have hval := hopt κ.1 hprod.1 κ.2 hprod.2.1
    rw [symmStackelbergValue_def, symmStackelbergValue_def,
      symmMinHamming_eq_min_private_of_mem_plateau hκ,
      symmMinHamming_eq_min_private_of_mem_plateau hmem₀] at hval
    linarith only [hval]
  have hconv_mi := convexOn_symmMutualInfoFun_kappa P one_mem_Icc zero_mem_Icc
  have hmid_eq : ∀ (kP kM : ℝ × ℝ), kP ∈ stackelbergPlateauRegion P →
      kM ∈ stackelbergPlateauRegion P → ((kP.1 + kM.1) / 2, (kP.2 + kM.2) / 2) = κ₀ →
      (1 / 2 : ℝ) * symmMutualInfoFun P 1 0 kP.1 kP.2 +
        (1 / 2 : ℝ) * symmMutualInfoFun P 1 0 kM.1 kM.2 =
          symmMutualInfoFun P 1 0 ((kP.1 + kM.1) / 2) ((kP.2 + kM.2) / 2) :=
    fun kP kM hkP hkM hmid ↦ by
      have h1 := (mem_stackelbergPlateauRegion_iff P kP).1 hkP
      have h2 := (mem_stackelbergPlateauRegion_iff P kM).1 hkM
      have hc := hconv_mi.2 (mk_mem_prod h1.1 h1.2.1) (mk_mem_prod h2.1 h2.2.1)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
      have hc1 : 1 / 2 * kP.1 + 1 / 2 * kM.1 = (kP.1 + kM.1) / 2 := by ring
      have hc2 : 1 / 2 * kP.2 + 1 / 2 * kM.2 = (kP.2 + kM.2) / 2 := by ring
      have hmid1 : (kP.1 + kM.1) / 2 = κ₀.1 := congrArg Prod.fst hmid
      have hmid2 : (kP.2 + kM.2) / 2 = κ₀.2 := congrArg Prod.snd hmid
      rw [hc1, hc2, hmid1, hmid2] at hc
      rw [hmid1, hmid2]
      linarith only [hc, hmi_le_plat hkP, hmi_le_plat hkM]
  obtain ⟨hc1a, hc1b⟩ := symmMutualInfoFun_midpoint_eq_imp_cross P (kP := (κ₀.1 + ε, κ₀.2))
    (kM := (κ₀.1 - ε, κ₀.2)) hp1 h02 hm1 h02
    (hmid_eq (κ₀.1 + ε, κ₀.2) (κ₀.1 - ε, κ₀.2) hκp1 hκm1 (Prod.ext (by ring) (by ring)))
  obtain ⟨hc2a, hc2b⟩ := symmMutualInfoFun_midpoint_eq_imp_cross P (kP := (κ₀.1, κ₀.2 + ε))
    (kM := (κ₀.1, κ₀.2 - ε)) h01 hp2 h01 hm2
    (hmid_eq (κ₀.1, κ₀.2 + ε) (κ₀.1, κ₀.2 - ε) hκp2 hκm2 (Prod.ext (by ring) (by ring)))
  exact frontier_cross_contradiction P hcross κ₀ hε0 hc1a hc1b hc2a hc2b

end StackelbergEquilibria

/-! ### Technical Comments -/

section TechnicalComments

/-- When $\min\{a+b, c+d\} \le \min\{a+d, b+c\}$ and the symmetric encoder selects an
anti-diagonal strategy ($\kappa_1\kappa_2 \in \{01, 10\}$) paired with optimal follower decoders,
the encoder channel depends only on the public bit $Y$, the mutual information $I(Y; \hat{Y})$
equals $H_b(q_1)$, and the expected Hamming distortion equals $\min\{a+b, c+d\}$. -/
theorem remark_tc1_indep_private (P : PMF (Bool × Bool))
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    (henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨ (encProb00 γe = 1 ∧ encProb01 γe = 0))
    {γdx γdy : DiscreteChannel Bool Bool}
    (hdx : IsCase1OptDecoderX P γdx) (hdy : IsPureAntiDiagDecoder γdy) :
    (∀ y : Bool, γe (false, y) = γe (true, y)) ∧
      mutualInfoY P γe γdy = binEntropyBits (publicZeroProb P) ∧
      hammingLossX P γe γdx = min (privateZeroProb P) (privateOneProb P) := by
  refine ⟨fun y ↦ ?_, mutualInfoY_eq_binEntropy_antiDiag P hsym henc hdy,
    hammingLossX_eq_min_private_of_isCase1OptDecoderX P hsym hdx⟩
  · rw [eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym]
    rcases henc with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp only [h0, h1] <;> cases y <;> simp

/-- Under strict cross-prior dominance ($\min\{a+d, b+c\} < \min\{a+b, c+d\}$), any symmetric
encoder strategy $(\kappa_1, \kappa_2)$ in the distortion-saturating region
`stackelbergPlateauRegion P` raises the minimum expected Hamming distortion from
$\min\{a+d, b+c\}$ to $\min\{a+b, c+d\}$ while strictly reducing $I(Y; \hat{Y})$ below
$H_b(q_1)$. -/
theorem remark_tc2_mutualInfo_strict_lt (P : PMF (Bool × Bool))
    (hcross : IsStrictMinCrossPrior P) {κ₁ κ₂ : ℝ}
    (hmem : (κ₁, κ₂) ∈ stackelbergPlateauRegion P) :
    symmMinHamming P κ₁ κ₂ = min (privateZeroProb P) (privateOneProb P) ∧
      symmMutualInfoFun P 1 0 κ₁ κ₂ < binEntropyBits (publicZeroProb P) := by
  have hprod := (mem_stackelbergPlateauRegion_iff P (κ₁, κ₂)).1 hmem
  have hham : symmMinHamming P κ₁ κ₂ = min (privateZeroProb P) (privateOneProb P) :=
    symmMinHamming_eq_min_private_of_mem_plateau hmem
  refine ⟨hham, ?_⟩
  have hinfo := four_min_prod_le_binEntropyBits_sub_symmMutualInfo P hprod.1 hprod.2.1
  have hq_pos := publicZeroProb_pos_of_isStrictMinCrossPrior hcross
  have hq_lt1 := publicZeroProb_lt_one_of_isStrictMinCrossPrior hcross
  have hmq_pos : 0 < min (publicZeroProb P) (1 - publicZeroProb P) :=
    lt_min hq_pos (sub_pos.2 hq_lt1)
  rw [isStrictMinCrossPrior_iff] at hcross
  nlinarith

end TechnicalComments

end Papers.arxiv_2111_05947
