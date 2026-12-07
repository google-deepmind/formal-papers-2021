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

public import Papers.arxiv_2111_05947.Stackelberg
public import Papers.arxiv_2111_05947.Nash
public import Papers.arxiv_2111_05947.PureNash

/-!
# Numerical Examples, Non-Vacuity Benchmarks, and Counterexamples

Instantiates the equilibrium theory of Stavrou, Sarıtaş, and Skoglund (`arXiv:2111.05947v2`) on
concrete non-degenerate priors under standard Lean axioms:

- **Section IV benchmark (`sectionPriorEx`)**: $(a, b, c, d) = (0.3, 0.1, 0.2, 0.4)$, satisfying
  `IsStrictMinCrossPrior`:
  - Analytical verification across all $(\kappa_1, \kappa_2)$ that `optDecoderX` never takes
    $\varepsilon_1\varepsilon_2 = 11$ (Section IV(iii)).
  - Exact Stackelberg equilibria and payoffs at $\rho = 1$ ($13/10$) and Figure 4a ($\rho = 2$,
    payoff $8/5$).
  - Large-$\rho$ frontier Stackelberg equilibrium at Figure 4b ($\rho = 20$) with strict mutual
    information loss $< 1$ and payoff strictly exceeding $7$.
- **Case (C1) benchmark (`case1PriorEx`)**: $(a, b, c, d) = (0.2, 0.1, 0.3, 0.4)$, jointly
  inhabiting general/symmetric/strong Stackelberg equilibria, general/symmetric/pure Nash
  equilibria, and Technical Comment (TC1).
- **Errata counterexamples**:
  - Stochastic vs. pure Nash equilibrium on `sectionPriorEx` at $\rho = 1$ (Theorem 3.2).
  - Suboptimality of constant $\hat{X}$-decoder $\varepsilon_1\varepsilon_2 = 00$ against
    $\kappa_1\kappa_2 = 01$ on `sectionPriorEx` (Theorem 3.1 Case (C2), small $\rho$).
  - Uniform prior `uniformPriorEx` $(0.25, 0.25, 0.25, 0.25)$: counterexample at
    $(00, 10, 10)$ for $\rho = 1$, together with $\hat{X}$-decoder indifference along
    $\kappa_1 + \kappa_2 = 1$ (Theorem 3.2 footnote).

## Main declarations

- `Papers.arxiv_2111_05947.sectionPriorEx`,
  `Papers.arxiv_2111_05947.isStrictMinCrossPrior_sectionPriorEx`,
  `Papers.arxiv_2111_05947.optDecoderX_sectionPriorEx_ne_one_one`,
  `Papers.arxiv_2111_05947.stackelberg_sectionPriorEx_rho1`,
  `Papers.arxiv_2111_05947.stackelberg_sectionPriorEx_rho2`,
  `Papers.arxiv_2111_05947.stackelberg_sectionPriorEx_rho20`.
- `Papers.arxiv_2111_05947.case1PriorEx`,
  `Papers.arxiv_2111_05947.case1PriorEx_joint_equilibria`.
- `Papers.arxiv_2111_05947.stochastic_nash_equilibrium_sectionPriorEx`,
  `Papers.arxiv_2111_05947.not_isPurePrivacyNashEquilibrium_sectionPriorEx`,
  `Papers.arxiv_2111_05947.not_followerBestResponse_zero_zero_sectionPriorEx`,
  `Papers.arxiv_2111_05947.uniformPriorEx`,
  `Papers.arxiv_2111_05947.not_all_strategy_pairs_equilibrium_uniformPriorEx`,
  `Papers.arxiv_2111_05947.uniformPriorEx_diagonal_decoderX_indifferent`.

## Source correspondence

- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Section IV (lines 369–442, Figures 1–5).
- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Section III, Theorems 3.1–3.2 and
  footnote on uniform priors (lines 336–358).
-/

public section

noncomputable section

open InformationTheory Set

namespace Papers.arxiv_2111_05947

/-! ### Section IV benchmark prior `(0.3, 0.1, 0.2, 0.4)` -/

section SectionIVBenchmark

/-- Section IV benchmark prior $(a, b, c, d) = (0.3, 0.1, 0.2, 0.4)$. -/
def sectionPriorEx : PMF (Bool × Bool) :=
  mkSourcePMF (3 / 10) (1 / 10) (2 / 10) (4 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Definitional unfolding of `sectionPriorEx`. -/
lemma sectionPriorEx_def :
    sectionPriorEx = mkSourcePMF (3 / 10) (1 / 10) (2 / 10) (4 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by rfl

@[simp]
theorem prior00_sectionPriorEx : prior00 sectionPriorEx = 3 / 10 := by
  simp [sectionPriorEx_def]

@[simp]
theorem prior01_sectionPriorEx : prior01 sectionPriorEx = 1 / 10 := by
  simp [sectionPriorEx_def]

@[simp]
theorem prior10_sectionPriorEx : prior10 sectionPriorEx = 2 / 10 := by
  simp [sectionPriorEx_def]

@[simp]
theorem prior11_sectionPriorEx : prior11 sectionPriorEx = 4 / 10 := by
  simp [sectionPriorEx_def]

@[simp]
theorem publicZeroProb_sectionPriorEx : publicZeroProb sectionPriorEx = 1 / 2 := by
  rw [publicZeroProb_def]
  simp only [prior00_sectionPriorEx, prior10_sectionPriorEx]
  norm_num

@[simp]
theorem privateZeroProb_sectionPriorEx : privateZeroProb sectionPriorEx = 2 / 5 := by
  rw [privateZeroProb_def]
  simp only [prior00_sectionPriorEx, prior01_sectionPriorEx]
  norm_num

@[simp]
theorem privateOneProb_sectionPriorEx : privateOneProb sectionPriorEx = 3 / 5 := by
  rw [privateOneProb_def]
  simp only [prior10_sectionPriorEx, prior11_sectionPriorEx]
  norm_num

@[simp]
theorem agreeProb_sectionPriorEx : agreeProb sectionPriorEx = 7 / 10 := by
  rw [agreeProb_def]
  simp only [prior00_sectionPriorEx, prior11_sectionPriorEx]
  norm_num

@[simp]
theorem disagreeProb_sectionPriorEx : disagreeProb sectionPriorEx = 3 / 10 := by
  rw [disagreeProb_def]
  simp only [prior01_sectionPriorEx, prior10_sectionPriorEx]
  norm_num

/-- `sectionPriorEx` falls strictly in Case (C2), since
$\min\{a+d, b+c\} = 3/10 < 2/5 = \min\{a+b, c+d\}$. -/
theorem isStrictMinCrossPrior_sectionPriorEx : IsStrictMinCrossPrior sectionPriorEx := by
  rw [isStrictMinCrossPrior_iff, agreeProb_sectionPriorEx, disagreeProb_sectionPriorEx,
    privateZeroProb_sectionPriorEx, privateOneProb_sectionPriorEx]
  norm_num

/-- Section IV(iii): for `sectionPriorEx`, because $a + b = 2/5 < 3/5 = c + d$, the optimal
private-message decoder `optDecoderX sectionPriorEx κ₁ κ₂` never takes the constant-zero
strategy $\varepsilon_1\varepsilon_2 = 11$ for any $(\kappa_1, \kappa_2) \in \mathbb{R}^2$. -/
theorem optDecoderX_sectionPriorEx_ne_one_one (κ₁ κ₂ : ℝ) :
    optDecoderX sectionPriorEx κ₁ κ₂ ≠ mkDecoder 1 1 one_mem_Icc one_mem_Icc := by
  classical
  intro h
  have h0 := congrArg decProb0 h
  have h1 := congrArg decProb1 h
  rw [optDecoderX_def, privateZeroProb_sectionPriorEx, privateOneProb_sectionPriorEx] at h0 h1
  split_ifs at h0 h1 with h0θ hθ1 hθ1'
  · simp at h0
  · simp at h1
  · simp at h0
  · linarith

/-- Small-$\rho$ Stackelberg equilibrium on `sectionPriorEx` for any $0 \le \rho \le 2$,
with encoder payoff $1 + \frac{3}{10} \rho$. -/
theorem stackelberg_sectionPriorEx_small_rho {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    let γe := mkSymmetricEncoder 0 1 zero_mem_Icc one_mem_Icc
    let γdx := optDecoderX sectionPriorEx 0 1
    let γdy := mkDecoder 1 0 one_mem_Icc zero_mem_Icc
    IsSymmetricPrivacyStackelbergEquilibrium sectionPriorEx ρ γe γdx γdy ∧
      IsStrongSymmetricPrivacyStackelbergEquilibrium sectionPriorEx ρ γe γdx γdy ∧
      IsPureAntiDiagDecoder γdx ∧
      encoderObj sectionPriorEx ρ γe γdx γdy = 1 + 3 / 10 * ρ := by
  intro γe γdx γdy
  have hsym := isSymmetricEncoder_mkSymmetricEncoder 0 1 zero_mem_Icc one_mem_Icc
  have henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨
      (encProb00 γe = 1 ∧ encProb01 γe = 0) := by
    simp [γe]
  have hdy : IsPureAntiDiagDecoder γdy := by simp [isPureAntiDiagDecoder_iff, γdy]
  have hρ_bd : ρ ≤ 4 * min (publicZeroProb sectionPriorEx) (1 - publicZeroProb sectionPriorEx) := by
    rw [publicZeroProb_sectionPriorEx]
    norm_num
    exact hρ2
  have hst := isSymmetricPrivacyStackelbergEquilibrium_case2_small_rho sectionPriorEx
    isStrictMinCrossPrior_sectionPriorEx hρ0 hρ_bd hsym henc hdy
  have hstr := isStrongSymmetricPrivacyStackelbergEquilibrium_case2_small_rho sectionPriorEx
    isStrictMinCrossPrior_sectionPriorEx hρ0 hρ_bd hsym henc hdy
  have hdx_eq : optDecoderX sectionPriorEx (encProb00 γe) (encProb01 γe) = γdx := by
    simp [γe, γdx]
  rw [hdx_eq] at hst hstr
  refine ⟨hst.1, hstr.1, hst.2, ?_⟩
  rw [encoderObj_def, mutualInfoY_mkSymmetricEncoder, symmMutualInfoFun_one_zero_zero_one,
    publicZeroProb_sectionPriorEx, binEntropyBits_half,
    show γdx = optDecoderX sectionPriorEx 0 1 by rfl,
    hammingLossX_mkSymmetricEncoder_optDecoderX, symmMinHamming_zero_one,
    privateZeroProb_sectionPriorEx, privateOneProb_sectionPriorEx,
    agreeProb_sectionPriorEx, disagreeProb_sectionPriorEx]
  norm_num
  ring

/-- Concrete Stackelberg equilibrium witness on `sectionPriorEx` at $\rho = 1$ with payoff
$13 / 10$. -/
theorem stackelberg_sectionPriorEx_rho1 :
    let γe := mkSymmetricEncoder 0 1 zero_mem_Icc one_mem_Icc
    let γdx := optDecoderX sectionPriorEx 0 1
    let γdy := mkDecoder 1 0 one_mem_Icc zero_mem_Icc
    IsSymmetricPrivacyStackelbergEquilibrium sectionPriorEx 1 γe γdx γdy ∧
      IsPureAntiDiagDecoder γdx ∧
      encoderObj sectionPriorEx 1 γe γdx γdy = 13 / 10 := by
  have h := stackelberg_sectionPriorEx_small_rho (ρ := 1) (by norm_num) (by norm_num)
  refine ⟨h.1, h.2.2.1, ?_⟩
  linarith [h.2.2.2]

/-- Figure 4a benchmark on `sectionPriorEx` at $\rho = 2$ with global Stackelberg payoff
$8 / 5 = 1.6$. -/
theorem stackelberg_sectionPriorEx_rho2 :
    let γe := mkSymmetricEncoder 0 1 zero_mem_Icc one_mem_Icc
    let γdx := optDecoderX sectionPriorEx 0 1
    let γdy := mkDecoder 1 0 one_mem_Icc zero_mem_Icc
    IsSymmetricPrivacyStackelbergEquilibrium sectionPriorEx 2 γe γdx γdy ∧
      IsStrongSymmetricPrivacyStackelbergEquilibrium sectionPriorEx 2 γe γdx γdy ∧
      IsPureAntiDiagDecoder γdx ∧
      encoderObj sectionPriorEx 2 γe γdx γdy = 8 / 5 := by
  have h := stackelberg_sectionPriorEx_small_rho (ρ := 2) (by norm_num) (by norm_num)
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  linarith [h.2.2.2]

/-- Explicit interior boundary witness $(4/7, 0) \in S(\text{sectionPriorEx})$ achieving
$J^e(\rho = 20) \ge 8 > 7$. -/
theorem mem_plateau_four_sevenths_sectionPriorEx :
    ((4 / 7 : ℝ), (0 : ℝ)) ∈ stackelbergPlateauRegion sectionPriorEx ∧
      7 < symmStackelbergValue sectionPriorEx 20 (4 / 7) 0 := by
  have h47 : (4 / 7 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : ((4 / 7 : ℝ), (0 : ℝ)) ∈ stackelbergPlateauRegion sectionPriorEx := by
    rw [mem_stackelbergPlateauRegion_iff, symmTheta_def, agreeProb_sectionPriorEx,
      disagreeProb_sectionPriorEx, privateZeroProb_sectionPriorEx, privateOneProb_sectionPriorEx]
    norm_num
  refine ⟨hmem, ?_⟩
  rw [symmStackelbergValue_def, symmMinHamming_eq_min_private_of_mem_plateau hmem,
    privateZeroProb_sectionPriorEx, privateOneProb_sectionPriorEx]
  have hmi_nn := symmMutualInfoFun_one_zero_nonneg sectionPriorEx h47 zero_mem_Icc
  norm_num
  linarith

/-- Figure 4b benchmark on `sectionPriorEx` at $\rho = 20$: a Stackelberg equilibrium exists on
`frontier (stackelbergPlateauRegion sectionPriorEx)` with $\hat{X}$-decoder
$\varepsilon_1\varepsilon_2 = 00$, distortion $2/5$, strict mutual information loss
$I(Y; \hat{Y}) < 1$, and encoder payoff strictly exceeding the pure anti-diagonal payoff $7$. -/
theorem stackelberg_sectionPriorEx_rho20 :
    ∃ (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool),
      IsSymmetricPrivacyStackelbergEquilibrium sectionPriorEx 20 γe γdx γdy ∧
      (encProb00 γe, encProb01 γe) ∈ frontier (stackelbergPlateauRegion sectionPriorEx) ∧
      IsPureAntiDiagDecoder γdy ∧
      γdx = mkDecoder 0 0 zero_mem_Icc zero_mem_Icc ∧
      mutualInfoY sectionPriorEx γe γdy < 1 ∧
      hammingLossX sectionPriorEx γe γdx = 2 / 5 ∧
      7 < encoderObj sectionPriorEx 20 γe γdx γdy := by
  have hρ : 1 / (min (privateZeroProb sectionPriorEx) (privateOneProb sectionPriorEx) -
      min (agreeProb sectionPriorEx) (disagreeProb sectionPriorEx)) < (20 : ℝ) := by
    rw [privateZeroProb_sectionPriorEx, privateOneProb_sectionPriorEx,
      agreeProb_sectionPriorEx, disagreeProb_sectionPriorEx]
    norm_num
  obtain ⟨γe, γdx, γdy, hst, hfr, hdy, hdx⟩ :=
    exists_symmetricPrivacyStackelbergEquilibrium_case2_large_rho
      sectionPriorEx isStrictMinCrossPrior_sectionPriorEx hρ.le
  have hsym : IsSymmetricEncoder γe :=
    ((isSymmetricPrivacyStackelbergEquilibrium_iff _ _ _ _ _).1 hst).1
  have hmem : (encProb00 γe, encProb01 γe) ∈ stackelbergPlateauRegion sectionPriorEx :=
    mem_stackelbergPlateauRegion_of_stackelberg_large_rho
      sectionPriorEx isStrictMinCrossPrior_sectionPriorEx hρ hst
  have htc2 := remark_tc2_mutualInfo_strict_lt
    sectionPriorEx isStrictMinCrossPrior_sectionPriorEx hmem
  have hdx_eq : γdx = mkDecoder 0 0 zero_mem_Icc zero_mem_Icc := by
    rw [isCase1OptDecoderX_iff, privateZeroProb_sectionPriorEx, privateOneProb_sectionPriorEx]
      at hdx
    rcases hdx with ⟨_, h0, h1⟩ | ⟨hle, _, _⟩
    · rw [eq_mkDecoder γdx]; congr 1
    · norm_num at hle
  have hmi_lt : mutualInfoY sectionPriorEx γe γdy < 1 := by
    rw [eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym, eq_mkDecoder γdy,
      mutualInfoY_mkSymmetricEncoder]
    rw [isPureAntiDiagDecoder_iff] at hdy
    rcases hdy with ⟨d0, d1⟩ | ⟨d0, d1⟩
    · rw [d0, d1, symmMutualInfoFun_zero_one_eq_one_zero]
      simpa only [publicZeroProb_sectionPriorEx, binEntropyBits_half] using htc2.2
    · rw [d0, d1]
      simpa only [publicZeroProb_sectionPriorEx, binEntropyBits_half] using htc2.2
  have hham : hammingLossX sectionPriorEx γe γdx = 2 / 5 := by
    rw [hammingLossX_eq_min_private_of_isCase1OptDecoderX sectionPriorEx hsym hdx,
      privateZeroProb_sectionPriorEx, privateOneProb_sectionPriorEx]
    norm_num
  have hpayoff_gt : 7 < encoderObj sectionPriorEx 20 γe γdx γdy := by
    have hval := (isSymmetricPrivacyStackelbergEquilibrium_iff_value _ _ _ _ _).1 hst
    have hbr_opt := hval.2.1
    have hlead_opt := hval.2.2
    have hobj_eq := encoderObj_of_isFollowerBestResponse sectionPriorEx 20 hsym hbr_opt
    have h47_mem := mem_plateau_four_sevenths_sectionPriorEx
    have h47_le := hlead_opt (4 / 7) ⟨by norm_num, by norm_num⟩ 0 zero_mem_Icc
    linarith
  exact ⟨γe, γdx, γdy, hst, hfr, hdy, hdx_eq, hmi_lt, hham, hpayoff_gt⟩

end SectionIVBenchmark

/-! ### Non-degenerate Case (C1) benchmark `(0.2, 0.1, 0.3, 0.4)` -/

section Case1Benchmark

/-- Concrete Case (C1) benchmark prior $(a, b, c, d) = (0.2, 0.1, 0.3, 0.4)$ with
$\min\{a+b, c+d\} = 3/10 \le 4/10 = \min\{a+d, b+c\}$. -/
def case1PriorEx : PMF (Bool × Bool) :=
  mkSourcePMF (2 / 10) (1 / 10) (3 / 10) (4 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma case1PriorEx_def :
    case1PriorEx = mkSourcePMF (2 / 10) (1 / 10) (3 / 10) (4 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by rfl

@[simp]
theorem prior00_case1PriorEx : prior00 case1PriorEx = 2 / 10 := by
  simp [case1PriorEx_def]

@[simp]
theorem prior01_case1PriorEx : prior01 case1PriorEx = 1 / 10 := by
  simp [case1PriorEx_def]

@[simp]
theorem prior10_case1PriorEx : prior10 case1PriorEx = 3 / 10 := by
  simp [case1PriorEx_def]

@[simp]
theorem prior11_case1PriorEx : prior11 case1PriorEx = 4 / 10 := by
  simp [case1PriorEx_def]

/-- Joint non-vacuity witness on `case1PriorEx` for every $\rho \ge 0$: the profile
$(\kappa_1\kappa_2 = 01, \varepsilon_1\varepsilon_2 = 00, \delta_1\delta_2 = 10)$ jointly realizes
unconstrained, symmetric, and strong Stackelberg equilibria, unconstrained, symmetric, and pure
Nash equilibria, and Technical Comment (TC1). -/
theorem case1PriorEx_joint_equilibria {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let γe := mkSymmetricEncoder 0 1 zero_mem_Icc one_mem_Icc
    let γdx := mkDecoder 0 0 zero_mem_Icc zero_mem_Icc
    let γdy := mkDecoder 1 0 one_mem_Icc zero_mem_Icc
    IsMinPrivatePrior case1PriorEx ∧
      IsPrivacyStackelbergEquilibrium case1PriorEx ρ γe γdx γdy ∧
      IsSymmetricPrivacyStackelbergEquilibrium case1PriorEx ρ γe γdx γdy ∧
      IsStrongSymmetricPrivacyStackelbergEquilibrium case1PriorEx ρ γe γdx γdy ∧
      IsPrivacyNashEquilibrium case1PriorEx ρ γe γdx γdy ∧
      IsSymmetricPrivacyNashEquilibrium case1PriorEx ρ γe γdx γdy ∧
      IsPurePrivacyNashEquilibrium case1PriorEx ρ γe γdx γdy ∧
      (∀ y : Bool, γe (false, y) = γe (true, y)) ∧
      mutualInfoY case1PriorEx γe γdy = 1 ∧
      hammingLossX case1PriorEx γe γdx = 3 / 10 := by
  intro γe γdx γdy
  have hq : publicZeroProb case1PriorEx = 1 / 2 := by
    rw [publicZeroProb_def]
    simp only [prior00_case1PriorEx, prior10_case1PriorEx]
    norm_num
  have hp0 : privateZeroProb case1PriorEx = 3 / 10 := by
    rw [privateZeroProb_def]
    simp only [prior00_case1PriorEx, prior01_case1PriorEx]
    norm_num
  have hp1 : privateOneProb case1PriorEx = 7 / 10 := by
    rw [privateOneProb_def]
    simp only [prior10_case1PriorEx, prior11_case1PriorEx]
    norm_num
  have hmin : IsMinPrivatePrior case1PriorEx := by
    rw [isMinPrivatePrior_iff, agreeProb_def, disagreeProb_def, hp0, hp1]
    simp only [prior00_case1PriorEx, prior01_case1PriorEx, prior10_case1PriorEx,
      prior11_case1PriorEx]
    norm_num
  have hsym := isSymmetricEncoder_mkSymmetricEncoder 0 1 zero_mem_Icc one_mem_Icc
  have henc : (encProb00 γe = 0 ∧ encProb01 γe = 1) ∨
      (encProb00 γe = 1 ∧ encProb01 γe = 0) := by
    simp [γe]
  have hdx : IsCase1OptDecoderX case1PriorEx γdx := by
    apply isCase1OptDecoderX_zero_zero
    rw [hp0, hp1]
    norm_num
  have hdy : IsPureAntiDiagDecoder γdy := by simp [isPureAntiDiagDecoder_iff, γdy]
  have htc1 := remark_tc1_indep_private case1PriorEx hsym henc hdx hdy
  refine ⟨hmin,
    isPrivacyStackelbergEquilibrium_case1 case1PriorEx hmin hρ hsym henc hdx hdy,
    isSymmetricPrivacyStackelbergEquilibrium_case1 case1PriorEx hmin hρ hsym henc hdx hdy,
    isStrongSymmetricPrivacyStackelbergEquilibrium_case1 case1PriorEx hmin hρ hsym henc hdx hdy,
    isPrivacyNashEquilibrium_case1 case1PriorEx ρ hmin hsym henc hdx hdy,
    isSymmetricPrivacyNashEquilibrium_case1 case1PriorEx ρ hmin hsym henc hdx hdy,
    isPurePrivacyNashEquilibrium_case1 case1PriorEx ρ hmin hsym henc hdx hdy,
    htc1.1, ?_, ?_⟩
  · simpa [hq, binEntropyBits_half] using htc1.2.1
  · simpa [hp0, hp1, show min (3 / 10 : ℝ) (7 / 10) = 3 / 10 by norm_num] using htc1.2.2

end Case1Benchmark

/-! ### Machine-checked counterexamples for `README.md#formalization-notes` discrepancies -/

section ErrataCounterexamples

/-- Membership $1 / 2 \in [0, 1]$. -/
theorem half_mem_Icc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- Discrepancy 1 counterexample (Theorem 3.2 in Case (C2)): on `sectionPriorEx` with
$\rho = 1 > 0$, the stochastic profile $\kappa_1 = \kappa_2 = 1/2$, $\delta_1\delta_2 = 00$,
$\varepsilon_1\varepsilon_2 = 00$ forms both a general unconstrained Nash equilibrium and a
symmetric Nash equilibrium with payoffs $J^e = 2/5$ and $J^d = -2/5$. -/
theorem stochastic_nash_equilibrium_sectionPriorEx :
    let γe := mkSymmetricEncoder (1 / 2) (1 / 2) half_mem_Icc half_mem_Icc
    let γdx := mkDecoder 0 0 zero_mem_Icc zero_mem_Icc
    let γdy := mkDecoder 0 0 zero_mem_Icc zero_mem_Icc
    IsStrictMinCrossPrior sectionPriorEx ∧
      IsPrivacyNashEquilibrium sectionPriorEx 1 γe γdx γdy ∧
      IsSymmetricPrivacyNashEquilibrium sectionPriorEx 1 γe γdx γdy ∧
      encoderObj sectionPriorEx 1 γe γdx γdy = 2 / 5 ∧
      decoderObj sectionPriorEx γe γdx γdy = -(2 / 5) := by
  intro γe γdx γdy
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := half_mem_Icc
  have hsym := isSymmetricEncoder_mkSymmetricEncoder (1 / 2) (1 / 2) h12 h12
  have hdx : IsCase1OptDecoderX sectionPriorEx γdx := by
    apply isCase1OptDecoderX_zero_zero
    rw [privateZeroProb_sectionPriorEx, privateOneProb_sectionPriorEx]
    norm_num
  have hne : IsPrivacyNashEquilibrium sectionPriorEx 1 γe γdx γdy := by
    rw [isPrivacyNashEquilibrium_iff]
    have hmi : ∀ (e : DiscreteChannel (Bool × Bool) Bool),
        mutualInfoY sectionPriorEx e γdy = 0 := fun e ↦ by
      rw [mutualInfoY_eq_formula]
      have h00 : jointYYhat00 sectionPriorEx e γdy = 0 := by
        simp [jointYYhat00_def, effYProb00_def, effYProb10_def, γdy]
      have h10 : jointYYhat10 sectionPriorEx e γdy = 0 := by
        simp [jointYYhat10_def, effYProb01_def, effYProb11_def, γdy]
      rw [h00, h10]
      simp [binEntropyBits_eq_logb]
    have hmi_e : ∀ (d : DiscreteChannel Bool Bool),
        mutualInfoY sectionPriorEx γe d = 0 := fun d ↦ by
      dsimp only [γe]
      rw [eq_mkDecoder d, mutualInfoY_mkSymmetricEncoder, symmMutualInfoFun_def]
      dsimp only
      set t := (decProb0 d + decProb1 d) / 2
      have hp1 : prior00 sectionPriorEx * (decProb0 d * (1 / 2) + decProb1 d * (1 - 1 / 2)) +
          prior10 sectionPriorEx * (decProb0 d * (1 - 1 / 2) + decProb1 d * (1 / 2)) =
          (1 / 2) * t := by
        simp only [prior00_sectionPriorEx, prior10_sectionPriorEx, t]
        ring
      have hp2 : prior01 sectionPriorEx * (decProb0 d * (1 / 2) + decProb1 d * (1 - 1 / 2)) +
          prior11 sectionPriorEx * (decProb0 d * (1 - 1 / 2) + decProb1 d * (1 / 2)) =
          (1 / 2) * t := by
        simp only [prior01_sectionPriorEx, prior11_sectionPriorEx, t]
        ring
      have hhalf_log : ∀ x : ℝ, (1 / 2 * x) * Real.logb 2 (1 / 2 * x) =
          x * ((1 / 2) * Real.logb 2 (1 / 2)) + (1 / 2) * (x * Real.logb 2 x) := fun x ↦ by
        by_cases hx : x = 0
        · subst hx; simp
        · rw [Real.logb_mul (by norm_num) hx]; ring
      change binEntropyBits (publicZeroProb sectionPriorEx) + binEntropyBits (_ + _) +
        _ * Real.logb 2 _ + _ * Real.logb 2 _ +
        (publicZeroProb sectionPriorEx - _) * Real.logb 2 (publicZeroProb sectionPriorEx - _) +
        (1 - publicZeroProb sectionPriorEx - _) *
          Real.logb 2 (1 - publicZeroProb sectionPriorEx - _) = 0
      rw [hp1, hp2, publicZeroProb_sectionPriorEx,
        show (1 / 2 : ℝ) * t + (1 / 2) * t = t by ring,
        show (1 / 2 : ℝ) - (1 / 2) * t = (1 / 2) * (1 - t) by ring,
        show 1 - (1 / 2 : ℝ) - (1 / 2) * t = (1 / 2) * (1 - t) by ring,
        hhalf_log t, hhalf_log (1 - t), binEntropyBits_half, binEntropyBits_eq_logb t]
      have h12_log : Real.logb 2 (1 / 2 : ℝ) = -1 := by
        have h := binEntropyBits_eq_logb (1 / 2 : ℝ)
        rw [binEntropyBits_half] at h
        linarith
      rw [h12_log]
      ring
    refine ⟨fun e' ↦ ?_, fun dx' dy' ↦ ?_⟩
    · rw [encoderObj_def, encoderObj_def, hmi e', hmi γe, hammingLossX_eq_formula,
        hammingLossX_eq_formula]
      simp only [effXProb00_def, effXProb01_def, effXProb10_def, effXProb11_def,
        decProb0_mkDecoder, decProb1_mkDecoder, γdx]
      ring_nf
      exact le_rfl
    · rw [decoderObj_def, decoderObj_def, hmi_e dy', hmi_e γdy]
      have hle := hammingLossX_optDecoderX_le sectionPriorEx h12 h12 dx'
      have hopt : hammingLossX sectionPriorEx γe (optDecoderX sectionPriorEx (1 / 2) (1 / 2)) =
          2 / 5 := by
        dsimp only [γe]
        rw [hammingLossX_mkSymmetricEncoder_optDecoderX, symmMinHamming_def, symmTheta_def,
          agreeProb_sectionPriorEx, disagreeProb_sectionPriorEx,
          privateZeroProb_sectionPriorEx, privateOneProb_sectionPriorEx]
        norm_num
      have hdx_val : hammingLossX sectionPriorEx γe γdx = 2 / 5 := by
        dsimp only [γe, γdx]
        rw [hammingLossX_mkSymmetricEncoder, symmHammingFun_zero_zero,
          privateZeroProb_sectionPriorEx]
      linarith
  have hmi0 : mutualInfoY sectionPriorEx γe γdy = 0 := by
    dsimp only [γe, γdy]
    rw [mutualInfoY_mkSymmetricEncoder, symmMutualInfoFun_zero_zero]
  have hham0 : hammingLossX sectionPriorEx γe γdx = 2 / 5 := by
    dsimp only [γe, γdx]
    rw [hammingLossX_mkSymmetricEncoder, symmHammingFun_zero_zero, privateZeroProb_sectionPriorEx]
  refine ⟨isStrictMinCrossPrior_sectionPriorEx, hne, hne.isSymmetric hsym, ?_, ?_⟩
  · rw [encoderObj_def, hmi0, hham0]; norm_num
  · rw [decoderObj_def, hmi0, hham0]; norm_num

/-- Discrepancy 1 companion on `sectionPriorEx`: no pure-strategy Nash equilibrium exists when
$\rho = 1 > 0$. -/
theorem not_isPurePrivacyNashEquilibrium_sectionPriorEx :
    ¬ ∃ (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool),
      IsPurePrivacyNashEquilibrium sectionPriorEx 1 γe γdx γdy :=
  not_isPurePrivacyNashEquilibrium_case2 sectionPriorEx
    isStrictMinCrossPrior_sectionPriorEx (by norm_num)

/-- Discrepancy 2 counterexample (Theorem 3.1 Case (C2), small $\rho$): on `sectionPriorEx`
against $\kappa_1\kappa_2 = 01$ and $\delta_1\delta_2 = 10$, the constant decoder
$\varepsilon_1\varepsilon_2 = 00$ prescribed by Eq. (13) gives distortion $2/5$ and decoder payoff
$3/5$, whereas $\varepsilon_1\varepsilon_2 = 01$ gives distortion $3/10$ and strictly larger decoder
payoff $7/10$, falsifying Eq. (13) at $\rho = 1$. -/
theorem not_followerBestResponse_zero_zero_sectionPriorEx :
    let γe := mkSymmetricEncoder 0 1 zero_mem_Icc one_mem_Icc
    let γdx0 := mkDecoder 0 0 zero_mem_Icc zero_mem_Icc
    let γdx1 := mkDecoder 0 1 zero_mem_Icc one_mem_Icc
    let γdy := mkDecoder 1 0 one_mem_Icc zero_mem_Icc
    hammingLossX sectionPriorEx γe γdx0 = 2 / 5 ∧
      hammingLossX sectionPriorEx γe γdx1 = 3 / 10 ∧
      decoderObj sectionPriorEx γe γdx0 γdy = 3 / 5 ∧
      decoderObj sectionPriorEx γe γdx1 γdy = 7 / 10 ∧
      decoderObj sectionPriorEx γe γdx0 γdy < decoderObj sectionPriorEx γe γdx1 γdy ∧
      ¬ IsSymmetricPrivacyStackelbergEquilibrium sectionPriorEx 1 γe γdx0 γdy := by
  intro γe γdx0 γdx1 γdy
  have hmi : mutualInfoY sectionPriorEx γe γdy = 1 := by
    rw [mutualInfoY_mkSymmetricEncoder, symmMutualInfoFun_one_zero_zero_one,
      publicZeroProb_sectionPriorEx, binEntropyBits_half]
  have hh0 : hammingLossX sectionPriorEx γe γdx0 = 2 / 5 := by
    rw [hammingLossX_mkSymmetricEncoder, symmHammingFun_zero_zero, privateZeroProb_sectionPriorEx]
  have hh1 : hammingLossX sectionPriorEx γe γdx1 = 3 / 10 := by
    rw [hammingLossX_mkSymmetricEncoder, symmHammingFun_zero_one, symmTheta_zero_one,
      disagreeProb_sectionPriorEx]
  have hd0 : decoderObj sectionPriorEx γe γdx0 γdy = 3 / 5 := by
    rw [decoderObj_def, hmi, hh0]; norm_num
  have hd1 : decoderObj sectionPriorEx γe γdx1 γdy = 7 / 10 := by
    rw [decoderObj_def, hmi, hh1]; norm_num
  have hlt : decoderObj sectionPriorEx γe γdx0 γdy < decoderObj sectionPriorEx γe γdx1 γdy := by
    linarith
  refine ⟨hh0, hh1, hd0, hd1, hlt, fun hst ↦ ?_⟩
  have hbr := ((isSymmetricPrivacyStackelbergEquilibrium_iff_value _ _ _ _ _).1 hst).2.1
  linarith [hbr γdx1 γdy]

/-- Uniform source prior $(a, b, c, d) = (1/4, 1/4, 1/4, 1/4)$. -/
def uniformPriorEx : PMF (Bool × Bool) :=
  mkSourcePMF (1 / 4) (1 / 4) (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma uniformPriorEx_def :
    uniformPriorEx = mkSourcePMF (1 / 4) (1 / 4) (1 / 4) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by rfl

@[simp]
theorem prior00_uniformPriorEx : prior00 uniformPriorEx = 1 / 4 := by
  simp [uniformPriorEx_def]

@[simp]
theorem prior01_uniformPriorEx : prior01 uniformPriorEx = 1 / 4 := by
  simp [uniformPriorEx_def]

@[simp]
theorem prior10_uniformPriorEx : prior10 uniformPriorEx = 1 / 4 := by
  simp [uniformPriorEx_def]

@[simp]
theorem prior11_uniformPriorEx : prior11 uniformPriorEx = 1 / 4 := by
  simp [uniformPriorEx_def]

/-- Uniform priors satisfy `IsMinPrivatePrior uniformPriorEx` (Case 1 of Theorem 3.2), because
$a + b = c + d = a + d = b + c = 1/2$. -/
theorem isMinPrivatePrior_uniformPriorEx : IsMinPrivatePrior uniformPriorEx := by
  rw [isMinPrivatePrior_iff, privateZeroProb_def, privateOneProb_def, agreeProb_def,
    disagreeProb_def]
  simp only [prior00_uniformPriorEx, prior01_uniformPriorEx, prior10_uniformPriorEx,
    prior11_uniformPriorEx]
  norm_num

/-- Discrepancy 3 counterexample (Theorem 3.2 footnote on uniform priors): at $a = b = c = d =
1/4$ and $\rho = 1$, the pure profile $(\kappa_1\kappa_2, \delta_1\delta_2, \epsilon_1\epsilon_2) =
(00, 10, 10)$ has payoffs $J^e = 1 < 3/2$ (improved by encoder deviation $\kappa_1'\kappa_2' = 01$)
and $J^d = -1 < 0$ (improved by decoder deviation $\varepsilon_1'\varepsilon_2' = 01$), so it is not
a pure, symmetric, or general Nash equilibrium (nor a symmetric Stackelberg equilibrium). -/
theorem not_all_strategy_pairs_equilibrium_uniformPriorEx :
    let γe := mkSymmetricEncoder 0 0 zero_mem_Icc zero_mem_Icc
    let γdx := mkDecoder 1 0 one_mem_Icc zero_mem_Icc
    let γdy := mkDecoder 1 0 one_mem_Icc zero_mem_Icc
    let γe' := mkSymmetricEncoder 0 1 zero_mem_Icc one_mem_Icc
    let γdx' := mkDecoder 0 1 zero_mem_Icc one_mem_Icc
    encoderObj uniformPriorEx 1 γe γdx γdy = 1 ∧
      encoderObj uniformPriorEx 1 γe' γdx γdy = 3 / 2 ∧
      decoderObj uniformPriorEx γe γdx γdy = -1 ∧
      decoderObj uniformPriorEx γe γdx' γdy = 0 ∧
      ¬ IsPurePrivacyNashEquilibrium uniformPriorEx 1 γe γdx γdy ∧
      ¬ IsSymmetricPrivacyNashEquilibrium uniformPriorEx 1 γe γdx γdy ∧
      ¬ IsPrivacyNashEquilibrium uniformPriorEx 1 γe γdx γdy ∧
      ¬ IsSymmetricPrivacyStackelbergEquilibrium uniformPriorEx 1 γe γdx γdy := by
  intro γe γdx γdy γe' γdx'
  have h12 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    have h := binEntropyBits_eq_logb (1 / 2 : ℝ)
    rw [binEntropyBits_half] at h
    linarith
  have h14 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num,
      Real.logb_mul (by norm_num) (by norm_num), h12]
    ring
  have hq : publicZeroProb uniformPriorEx = 1 / 2 := by
    rw [publicZeroProb_def]
    simp only [prior00_uniformPriorEx, prior10_uniformPriorEx]
    norm_num
  have hmi0 : mutualInfoY uniformPriorEx γe γdy = 0 := by
    rw [mutualInfoY_mkSymmetricEncoder, symmMutualInfoFun_def]
    dsimp only
    rw [hq, prior00_uniformPriorEx, prior01_uniformPriorEx, prior10_uniformPriorEx,
      prior11_uniformPriorEx]
    norm_num [binEntropyBits_half, h14]
  have hmi1 : mutualInfoY uniformPriorEx γe' γdy = 1 := by
    rw [mutualInfoY_mkSymmetricEncoder, symmMutualInfoFun_one_zero_zero_one, hq,
      binEntropyBits_half]
  have hh_00_10 : hammingLossX uniformPriorEx γe γdx = 1 := by
    rw [hammingLossX_mkSymmetricEncoder, symmHammingFun_one_zero, symmTheta_zero_zero]
    norm_num
  have hh_01_10 : hammingLossX uniformPriorEx γe' γdx = 1 / 2 := by
    rw [hammingLossX_mkSymmetricEncoder, symmHammingFun_one_zero, symmTheta_zero_one,
      disagreeProb_def, prior01_uniformPriorEx, prior10_uniformPriorEx]
    norm_num
  have hh_00_01 : hammingLossX uniformPriorEx γe γdx' = 0 := by
    rw [hammingLossX_mkSymmetricEncoder, symmHammingFun_zero_one, symmTheta_zero_zero]
  have he : encoderObj uniformPriorEx 1 γe γdx γdy = 1 := by
    rw [encoderObj_def, hmi0, hh_00_10]; norm_num
  have he' : encoderObj uniformPriorEx 1 γe' γdx γdy = 3 / 2 := by
    rw [encoderObj_def, hmi1, hh_01_10]; norm_num
  have hd : decoderObj uniformPriorEx γe γdx γdy = -1 := by
    rw [decoderObj_def, hmi0, hh_00_10]; norm_num
  have hd' : decoderObj uniformPriorEx γe γdx' γdy = 0 := by
    rw [decoderObj_def, hmi0, hh_00_01]; norm_num
  have hnpure : ¬ IsPurePrivacyNashEquilibrium uniformPriorEx 1 γe γdx γdy := fun h ↦ by
    rw [isPurePrivacyNashEquilibrium_iff] at h
    have hpure' : IsPureSymmetricEncoder γe' := by
      simp [isPureSymmetricEncoder_iff, γe']
    linarith [h.2.2.2.1 γe' hpure']
  have hnsym : ¬ IsSymmetricPrivacyNashEquilibrium uniformPriorEx 1 γe γdx γdy := fun h ↦ by
    rw [isSymmetricPrivacyNashEquilibrium_iff] at h
    linarith [h.2.1 γe' (isSymmetricEncoder_mkSymmetricEncoder 0 1 zero_mem_Icc one_mem_Icc)]
  have hnall : ¬ IsPrivacyNashEquilibrium uniformPriorEx 1 γe γdx γdy := fun h ↦
    hnsym (h.isSymmetric (isSymmetricEncoder_mkSymmetricEncoder 0 0 zero_mem_Icc zero_mem_Icc))
  have hnst : ¬ IsSymmetricPrivacyStackelbergEquilibrium uniformPriorEx 1 γe γdx γdy := fun h ↦ by
    have hbr := ((isSymmetricPrivacyStackelbergEquilibrium_iff_value _ _ _ _ _).1 h).2.1
    linarith [hbr γdx' γdy]
  exact ⟨he, he', hd, hd', hnpure, hnsym, hnall, hnst⟩

/-- Sharp counterpart to the uniform-prior remark: at $a = b = c = d = 1/4$, whenever the
symmetric encoder satisfies $\kappa_1 + \kappa_2 = 1$, we have $\theta = 1/2$ and *every* private
decoder $\gamma^{d_x}$ achieves identical expected Hamming distortion $1/2$. -/
theorem uniformPriorEx_diagonal_decoderX_indifferent {κ₁ κ₂ : ℝ}
    (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) (hsum : κ₁ + κ₂ = 1)
    (γdx : DiscreteChannel Bool Bool) :
    hammingLossX uniformPriorEx (mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂) γdx = 1 / 2 := by
  rw [eq_mkDecoder γdx, hammingLossX_mkSymmetricEncoder, symmHammingFun_def]
  have hth : symmTheta uniformPriorEx κ₁ κ₂ = 1 / 2 := by
    rw [symmTheta_def, agreeProb_def, disagreeProb_def, prior00_uniformPriorEx,
      prior01_uniformPriorEx, prior10_uniformPriorEx, prior11_uniformPriorEx]
    linarith
  have hp0 : privateZeroProb uniformPriorEx = 1 / 2 := by
    rw [privateZeroProb_def, prior00_uniformPriorEx, prior01_uniformPriorEx]; norm_num
  have hp1 : privateOneProb uniformPriorEx = 1 / 2 := by
    rw [privateOneProb_def, prior10_uniformPriorEx, prior11_uniformPriorEx]; norm_num
  dsimp only
  rw [← symmTheta_def, hth, hp0, hp1]
  ring

end ErrataCounterexamples

end Papers.arxiv_2111_05947
