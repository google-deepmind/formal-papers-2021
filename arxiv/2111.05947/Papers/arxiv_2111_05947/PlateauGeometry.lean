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

public import Papers.arxiv_2111_05947.BestResponse

/-!
# Prior Regimes, Distortion Plateau Geometry, and Quantitative Information Bounds

Develops the geometric and analytic infrastructure for binary privacy signaling games in Stavrou,
Sarıtaş, and Skoglund (`arXiv:2111.05947v2`) under standard Lean axioms:

- Extreme-point evaluations, bit-flip symmetry
  $(\kappa_1, \kappa_2) \mapsto (1 - \kappa_1, 1 - \kappa_2)$, and joint continuity of
  `symmMutualInfoFun`, `symmMinHamming`, and `symmStackelbergValue`.
- Exhaustive partition of source priors into `IsMinPrivatePrior` and `IsStrictMinCrossPrior`, the
  prior-marginal $\hat{X}$-decoder predicate `IsCase1OptDecoderX`, and the distortion-saturating
  region `stackelbergPlateauRegion` together with its convexity, compactness, and nonemptiness.
- Quantitative information-loss lower bounds and the convex frontier maximum principle
  `exists_max_on_frontier_of_compact_convex` and `symmStackelbergValue_le_plateau_global`.

## Main declarations

- `Papers.arxiv_2111_05947.binEntropyBits_half`,
  `Papers.arxiv_2111_05947.binEntropyBits_inv_two`: $H_b(1/2) = 1$.
- `Papers.arxiv_2111_05947.IsMinPrivatePrior`,
  `Papers.arxiv_2111_05947.IsStrictMinCrossPrior`,
  `Papers.arxiv_2111_05947.not_isMinPrivatePrior_iff`: complementary source-prior regimes.
- `Papers.arxiv_2111_05947.IsCase1OptDecoderX`,
  `Papers.arxiv_2111_05947.stackelbergPlateauRegion`,
  `Papers.arxiv_2111_05947.convex_stackelbergPlateauRegion`,
  `Papers.arxiv_2111_05947.isCompact_stackelbergPlateauRegion`,
  `Papers.arxiv_2111_05947.nonempty_stackelbergPlateauRegion`.
- `Papers.arxiv_2111_05947.four_min_prod_le_binEntropyBits_sub_symmMutualInfo`,
  `Papers.arxiv_2111_05947.exists_max_on_frontier_of_compact_convex`,
  `Papers.arxiv_2111_05947.symmStackelbergValue_lt_plateau_of_not_mem_plateau`,
  `Papers.arxiv_2111_05947.symmStackelbergValue_le_plateau_global`.

## Source correspondence

- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Section III:
  prior regimes `(C1)` and `(C2)` of Theorem 3.1 (``,
  `\eqref{stack:strategies}`), Case 1 and Case 2 of Theorem 3.2 (``), and
  Remark 3.2 (``).
- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Appendix D (``,
  lines 633–651) and Appendix E (``, lines 653–683).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_05947

/-! ### Extreme-point evaluations, symmetry, and continuity -/

section EvaluationsAndSymmetry

/-- Base-$2$ binary entropy of a fair coin equals $1$ bit. -/
theorem binEntropyBits_half : binEntropyBits (1 / 2 : ℝ) = 1 := by
  rw [binEntropyBits_def]
  have h : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by simp
  rw [h, div_self (Real.log_pos (by norm_num)).ne']

/-- Simp normal form for base-$2$ binary entropy at $2^{-1}$. -/
@[simp]
theorem binEntropyBits_inv_two : binEntropyBits (2⁻¹ : ℝ) = 1 := by
  simpa only [one_div] using binEntropyBits_half

/-- Mutual information at $\delta_1\delta_2 = 10$ and $\kappa_1\kappa_2 = 10$ equals $H_b(q_1)$. -/
theorem symmMutualInfoFun_one_zero_one_zero (P : PMF (Bool × Bool)) :
    symmMutualInfoFun P 1 0 1 0 = binEntropyBits (publicZeroProb P) := by
  rw [symmMutualInfoFun_def]
  dsimp only
  rw [show prior00 P * (1 * 1 + 0 * (1 - 1)) + prior10 P * (1 * (1 - 0) + 0 * 0) =
      publicZeroProb P by rw [publicZeroProb_def]; ring,
    show prior01 P * (1 * 0 + 0 * (1 - 0)) + prior11 P * (1 * (1 - 1) + 0 * 1) = 0 by ring]
  simp only [add_zero, sub_self, mul_zero, Real.logb_zero, sub_zero, binEntropyBits_eq_logb]
  ring

/-- Mutual information at $\delta_1\delta_2 = 10$ and $\kappa_1\kappa_2 = 01$ equals $H_b(q_1)$. -/
theorem symmMutualInfoFun_one_zero_zero_one (P : PMF (Bool × Bool)) :
    symmMutualInfoFun P 1 0 0 1 = binEntropyBits (publicZeroProb P) := by
  rw [symmMutualInfoFun_def]
  dsimp only
  rw [show prior00 P * (1 * 0 + 0 * (1 - 0)) + prior10 P * (1 * (1 - 1) + 0 * 1) = 0 by ring,
    show prior01 P * (1 * 1 + 0 * (1 - 1)) + prior11 P * (1 * (1 - 0) + 0 * 0) =
      1 - publicZeroProb P by rw [one_sub_publicZeroProb]; ring]
  simp only [zero_add, mul_zero, Real.logb_zero, sub_zero, sub_self, binEntropyBits_eq_logb,
    sub_sub_cancel]
  ring

/-- Marginal entropy upper bound $I(Y; \hat{Y}) \le H_b(q_1)$ in coordinate form. -/
theorem symmMutualInfoFun_one_zero_le (P : PMF (Bool × Bool))
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    symmMutualInfoFun P 1 0 κ₁ κ₂ ≤ binEntropyBits (publicZeroProb P) := by
  rw [← mutualInfoY_mkSymmetricEncoder P hκ₁ hκ₂ one_mem_Icc zero_mem_Icc]
  exact mutualInfoY_le_binEntropyBits_publicZeroProb _ _ _

/-- Nonnegativity of $I(Y; \hat{Y})$ in coordinate form on $[0, 1]^2$. -/
theorem symmMutualInfoFun_one_zero_nonneg (P : PMF (Bool × Bool))
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    0 ≤ symmMutualInfoFun P 1 0 κ₁ κ₂ := by
  rw [← mutualInfoY_mkSymmetricEncoder P hκ₁ hκ₂ one_mem_Icc zero_mem_Icc]
  exact mutualInfoY_nonneg _ _ _

/-- One-bit upper bound $I(Y; \hat{Y}) \le 1$ in coordinate form on $[0, 1]^2$. -/
theorem symmMutualInfoFun_one_zero_le_one (P : PMF (Bool × Bool))
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    symmMutualInfoFun P 1 0 κ₁ κ₂ ≤ 1 :=
  (symmMutualInfoFun_one_zero_le P hκ₁ hκ₂).trans
    (binEntropyBits_le_one (publicZeroProb_nonneg P) (publicZeroProb_le_one P))

@[simp]
theorem symmTheta_zero_zero (P : PMF (Bool × Bool)) : symmTheta P 0 0 = 0 := by
  simp [symmTheta_def]

@[simp]
theorem symmTheta_one_one (P : PMF (Bool × Bool)) : symmTheta P 1 1 = 1 := by
  simp [symmTheta_def, agreeProb_add_disagreeProb]

@[simp]
theorem symmTheta_one_zero (P : PMF (Bool × Bool)) : symmTheta P 1 0 = agreeProb P := by
  simp [symmTheta_def]

@[simp]
theorem symmTheta_zero_one (P : PMF (Bool × Bool)) : symmTheta P 0 1 = disagreeProb P := by
  simp [symmTheta_def]

/-- Minimum Hamming distortion never exceeds the prior baseline $\min\{a+b, c+d\}$. -/
theorem symmMinHamming_le_private (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmMinHamming P κ₁ κ₂ ≤ min (privateZeroProb P) (privateOneProb P) := by
  rw [symmMinHamming_def]
  exact min_le_left _ _

/-- Minimum Hamming distortion never exceeds $\min\{\theta, 1 - \theta\}$. -/
theorem symmMinHamming_le_theta (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmMinHamming P κ₁ κ₂ ≤ min (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂) := by
  rw [symmMinHamming_def]
  exact min_le_right _ _

/-- Characterization of when $\min\{a+b, c+d, \theta, 1-\theta\}$ saturates at
$\min\{a+b, c+d\}$. -/
theorem symmMinHamming_eq_min_private_iff (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmMinHamming P κ₁ κ₂ = min (privateZeroProb P) (privateOneProb P) ↔
      (privateZeroProb P ≤ symmTheta P κ₁ κ₂ ∧ symmTheta P κ₁ κ₂ ≤ privateOneProb P) ∨
        (privateOneProb P ≤ symmTheta P κ₁ κ₂ ∧ symmTheta P κ₁ κ₂ ≤ privateZeroProb P) := by
  rw [symmMinHamming_def]
  have hsum := privateZeroProb_add_privateOneProb P
  rcases le_total (privateZeroProb P) (privateOneProb P) with h01 | h10
  · rw [min_eq_left h01, min_eq_left_iff, le_min_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨h1, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by linarith⟩
      · have heq : privateZeroProb P = privateOneProb P := le_antisymm h01 (h1.trans h2)
        exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right h10, min_eq_left_iff, le_min_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨h1, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have heq : privateZeroProb P = privateOneProb P := le_antisymm (h1.trans h2) h10
        exact ⟨by linarith, by linarith⟩
      · exact ⟨h1, by linarith⟩

@[simp]
theorem symmMinHamming_zero_zero (P : PMF (Bool × Bool)) : symmMinHamming P 0 0 = 0 := by
  rw [symmMinHamming_def, symmTheta_zero_zero, sub_zero, min_eq_left zero_le_one]
  refine min_eq_right (le_min ?_ ?_)
  · rw [privateZeroProb_def]; exact add_nonneg (prior00_nonneg P) (prior01_nonneg P)
  · rw [privateOneProb_def]; exact add_nonneg (prior10_nonneg P) (prior11_nonneg P)

@[simp]
theorem symmMinHamming_one_one (P : PMF (Bool × Bool)) : symmMinHamming P 1 1 = 0 := by
  rw [symmMinHamming_def, symmTheta_one_one, sub_self, min_eq_right zero_le_one]
  refine min_eq_right (le_min ?_ ?_)
  · rw [privateZeroProb_def]; exact add_nonneg (prior00_nonneg P) (prior01_nonneg P)
  · rw [privateOneProb_def]; exact add_nonneg (prior10_nonneg P) (prior11_nonneg P)

@[simp]
theorem symmMinHamming_one_zero (P : PMF (Bool × Bool)) :
    symmMinHamming P 1 0 =
      min (min (privateZeroProb P) (privateOneProb P)) (min (agreeProb P) (disagreeProb P)) := by
  rw [symmMinHamming_def, symmTheta_one_zero,
    show 1 - agreeProb P = disagreeProb P by linarith [agreeProb_add_disagreeProb P]]

@[simp]
theorem symmMinHamming_zero_one (P : PMF (Bool × Bool)) :
    symmMinHamming P 0 1 =
      min (min (privateZeroProb P) (privateOneProb P)) (min (agreeProb P) (disagreeProb P)) := by
  rw [symmMinHamming_def, symmTheta_zero_one,
    show 1 - disagreeProb P = agreeProb P by linarith [agreeProb_add_disagreeProb P],
    min_comm (disagreeProb P) (agreeProb P)]

/-- Bit-flip invariance of mutual information under $(\kappa_1, \kappa_2) \mapsto
(1 - \kappa_1, 1 - \kappa_2)$. -/
theorem symmMutualInfoFun_one_zero_flip (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmMutualInfoFun P 1 0 (1 - κ₁) (1 - κ₂) = symmMutualInfoFun P 1 0 κ₁ κ₂ := by
  rw [← symmMutualInfoFun_zero_one_eq_one_zero, symmMutualInfoFun_def, symmMutualInfoFun_def]
  simp only [sub_sub_cancel, one_mul, zero_mul, add_zero, zero_add]

/-- Complement identity $\theta(1 - \kappa_1, 1 - \kappa_2) = 1 - \theta(\kappa_1, \kappa_2)$. -/
theorem symmTheta_flip (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmTheta P (1 - κ₁) (1 - κ₂) = 1 - symmTheta P κ₁ κ₂ := by
  rw [symmTheta_def, symmTheta_def]
  linarith [agreeProb_add_disagreeProb P]

/-- Bit-flip invariance of minimum Hamming distortion. -/
theorem symmMinHamming_flip (P : PMF (Bool × Bool)) (κ₁ κ₂ : ℝ) :
    symmMinHamming P (1 - κ₁) (1 - κ₂) = symmMinHamming P κ₁ κ₂ := by
  rw [symmMinHamming_def, symmMinHamming_def, symmTheta_flip, sub_sub_cancel,
    min_comm (1 - symmTheta P κ₁ κ₂) (symmTheta P κ₁ κ₂)]

/-- Bit-flip invariance of the induced leader Stackelberg value. -/
theorem symmStackelbergValue_flip (P : PMF (Bool × Bool)) (ρ κ₁ κ₂ : ℝ) :
    symmStackelbergValue P ρ (1 - κ₁) (1 - κ₂) = symmStackelbergValue P ρ κ₁ κ₂ := by
  rw [symmStackelbergValue_def, symmStackelbergValue_def,
    symmMutualInfoFun_one_zero_flip, symmMinHamming_flip]

private lemma mul_logb_two_eq_negMulLog (x : ℝ) :
    x * Real.logb 2 x = -(Real.negMulLog x) / Real.log 2 := by
  rw [Real.negMulLog_def, Real.logb]
  ring

/-- Joint continuity of `symmMutualInfoFun` in $(\kappa_1, \kappa_2) \in \mathbb{R}^2$. -/
theorem continuous_symmMutualInfoFun (P : PMF (Bool × Bool)) (δ₁ δ₂ : ℝ) :
    Continuous (fun κ : ℝ × ℝ ↦ symmMutualInfoFun P δ₁ δ₂ κ.1 κ.2) := by
  have heq : (fun κ : ℝ × ℝ ↦ symmMutualInfoFun P δ₁ δ₂ κ.1 κ.2) = fun κ : ℝ × ℝ ↦
      let t₁ := δ₁ * κ.1 + δ₂ * (1 - κ.1)
      let t₂ := δ₁ * κ.2 + δ₂ * (1 - κ.2)
      let t₃ := δ₁ * (1 - κ.2) + δ₂ * κ.2
      let t₄ := δ₁ * (1 - κ.1) + δ₂ * κ.1
      let q₁ := publicZeroProb P
      let p₁ := prior00 P * t₁ + prior10 P * t₃
      let p₂ := prior01 P * t₂ + prior11 P * t₄
      Real.binEntropy q₁ / Real.log 2 + Real.binEntropy (p₁ + p₂) / Real.log 2 -
        (Real.negMulLog p₁ + Real.negMulLog p₂ +
          Real.negMulLog (q₁ - p₁) + Real.negMulLog (1 - q₁ - p₂)) / Real.log 2 := by
    funext κ
    simp only [symmMutualInfoFun_def, binEntropyBits_def, mul_logb_two_eq_negMulLog]
    ring
  rw [heq]
  fun_prop

/-- Joint continuity of `symmMinHamming` in $(\kappa_1, \kappa_2) \in \mathbb{R}^2$. -/
theorem continuous_symmMinHamming (P : PMF (Bool × Bool)) :
    Continuous (fun κ : ℝ × ℝ ↦ symmMinHamming P κ.1 κ.2) := by
  have heq : (fun κ : ℝ × ℝ ↦ symmMinHamming P κ.1 κ.2) = fun κ : ℝ × ℝ ↦
      min (min (privateZeroProb P) (privateOneProb P))
        (min (κ.1 * agreeProb P + κ.2 * disagreeProb P)
          (1 - (κ.1 * agreeProb P + κ.2 * disagreeProb P))) := by
    funext κ
    rw [symmMinHamming_def, symmTheta_def]
  rw [heq]
  fun_prop

/-- Joint continuity of `symmStackelbergValue` in $(\kappa_1, \kappa_2) \in \mathbb{R}^2$. -/
theorem continuous_symmStackelbergValue (P : PMF (Bool × Bool)) (ρ : ℝ) :
    Continuous (fun κ : ℝ × ℝ ↦ symmStackelbergValue P ρ κ.1 κ.2) := by
  have heq : (fun κ : ℝ × ℝ ↦ symmStackelbergValue P ρ κ.1 κ.2) = fun κ : ℝ × ℝ ↦
      symmMutualInfoFun P 1 0 κ.1 κ.2 + ρ * symmMinHamming P κ.1 κ.2 := by
    funext κ
    rw [symmStackelbergValue_def]
  rw [heq]
  exact (continuous_symmMutualInfoFun P 1 0).add
    (continuous_const.mul (continuous_symmMinHamming P))

end EvaluationsAndSymmetry

/-! ### Prior regime predicates, optimal decoders, and plateau region -/

section RegimePredicates

/-- Prior regime where $\min\{a+b, c+d, a+d, b+c\}$ equals one of the private-message marginals
$a+b$ or $c+d$. -/
def IsMinPrivatePrior (P : PMF (Bool × Bool)) : Prop :=
  let m := min (min (privateZeroProb P) (privateOneProb P))
    (min (agreeProb P) (disagreeProb P))
  m = privateZeroProb P ∨ m = privateOneProb P

lemma isMinPrivatePrior_def (P : PMF (Bool × Bool)) :
    IsMinPrivatePrior P =
      (let m := min (min (privateZeroProb P) (privateOneProb P))
        (min (agreeProb P) (disagreeProb P))
      m = privateZeroProb P ∨ m = privateOneProb P) := by rfl

@[simp]
theorem isMinPrivatePrior_iff (P : PMF (Bool × Bool)) :
    IsMinPrivatePrior P ↔
      min (privateZeroProb P) (privateOneProb P) ≤ min (agreeProb P) (disagreeProb P) := by
  rw [isMinPrivatePrior_def]
  dsimp only
  constructor
  · rintro (h | h)
    · have h1 : min (min (privateZeroProb P) (privateOneProb P))
          (min (agreeProb P) (disagreeProb P)) ≤ min (agreeProb P) (disagreeProb P) :=
        min_le_right _ _
      rw [h] at h1
      exact (min_le_left _ _).trans h1
    · have h1 : min (min (privateZeroProb P) (privateOneProb P))
          (min (agreeProb P) (disagreeProb P)) ≤ min (agreeProb P) (disagreeProb P) :=
        min_le_right _ _
      rw [h] at h1
      exact (min_le_right _ _).trans h1
  · intro h
    rw [min_eq_left h]
    exact min_choice (privateZeroProb P) (privateOneProb P)

/-- Complementary prior regime where $\min\{a+d, b+c\} < \min\{a+b, c+d\}$. -/
def IsStrictMinCrossPrior (P : PMF (Bool × Bool)) : Prop :=
  min (agreeProb P) (disagreeProb P) < min (privateZeroProb P) (privateOneProb P)

lemma isStrictMinCrossPrior_def (P : PMF (Bool × Bool)) :
    IsStrictMinCrossPrior P =
      (min (agreeProb P) (disagreeProb P) < min (privateZeroProb P) (privateOneProb P)) := by rfl

@[simp]
theorem isStrictMinCrossPrior_iff (P : PMF (Bool × Bool)) :
    IsStrictMinCrossPrior P ↔
      min (agreeProb P) (disagreeProb P) < min (privateZeroProb P) (privateOneProb P) := by
  rw [isStrictMinCrossPrior_def]

theorem not_isMinPrivatePrior_iff (P : PMF (Bool × Bool)) :
    ¬ IsMinPrivatePrior P ↔ IsStrictMinCrossPrior P := by
  rw [isMinPrivatePrior_iff, isStrictMinCrossPrior_iff, not_le]

/-- Every prior satisfying `IsStrictMinCrossPrior P` has strictly positive public-bit marginal
$q_1 = P(Y = 0) > 0$. -/
theorem publicZeroProb_pos_of_isStrictMinCrossPrior {P : PMF (Bool × Bool)}
    (hcross : IsStrictMinCrossPrior P) : 0 < publicZeroProb P := by
  rw [isStrictMinCrossPrior_iff] at hcross
  by_contra! hle
  have h00 : prior00 P = 0 := by
    linarith [publicZeroProb_def P, prior00_nonneg P, prior10_nonneg P]
  have h10 : prior10 P = 0 := by
    linarith [publicZeroProb_def P, prior00_nonneg P, prior10_nonneg P]
  rw [privateZeroProb_def, privateOneProb_def, agreeProb_def, disagreeProb_def,
    h00, h10] at hcross
  simp only [zero_add, add_zero, min_comm] at hcross
  exact lt_irrefl _ hcross

/-- Every prior satisfying `IsStrictMinCrossPrior P` has public-bit marginal
$q_1 = P(Y = 0) < 1$. -/
theorem publicZeroProb_lt_one_of_isStrictMinCrossPrior {P : PMF (Bool × Bool)}
    (hcross : IsStrictMinCrossPrior P) : publicZeroProb P < 1 := by
  rw [isStrictMinCrossPrior_iff] at hcross
  by_contra! hge
  have h1sub : 1 - publicZeroProb P = 0 := by linarith [publicZeroProb_le_one P]
  have h01 : prior01 P = 0 := by
    linarith [one_sub_publicZeroProb P, prior01_nonneg P, prior11_nonneg P]
  have h11 : prior11 P = 0 := by
    linarith [one_sub_publicZeroProb P, prior01_nonneg P, prior11_nonneg P]
  rw [privateZeroProb_def, privateOneProb_def, agreeProb_def, disagreeProb_def,
    h01, h11] at hcross
  simp only [zero_add, add_zero] at hcross
  exact lt_irrefl _ hcross

/-- Prior-marginal constant $\hat{X}$-decoder predicate: $\varepsilon_1\varepsilon_2 = 00$ if
$a + b \le c + d$ and $\varepsilon_1\varepsilon_2 = 11$ if $a + b \ge c + d$. -/
def IsCase1OptDecoderX (P : PMF (Bool × Bool)) (γdx : DiscreteChannel Bool Bool) : Prop :=
  (privateZeroProb P ≤ privateOneProb P ∧ decProb0 γdx = 0 ∧ decProb1 γdx = 0) ∨
    (privateOneProb P ≤ privateZeroProb P ∧ decProb0 γdx = 1 ∧ decProb1 γdx = 1)

lemma isCase1OptDecoderX_def (P : PMF (Bool × Bool)) (γdx : DiscreteChannel Bool Bool) :
    IsCase1OptDecoderX P γdx =
      ((privateZeroProb P ≤ privateOneProb P ∧ decProb0 γdx = 0 ∧ decProb1 γdx = 0) ∨
        (privateOneProb P ≤ privateZeroProb P ∧ decProb0 γdx = 1 ∧ decProb1 γdx = 1)) := by rfl

@[simp]
theorem isCase1OptDecoderX_iff (P : PMF (Bool × Bool)) (γdx : DiscreteChannel Bool Bool) :
    IsCase1OptDecoderX P γdx ↔
      (privateZeroProb P ≤ privateOneProb P ∧ decProb0 γdx = 0 ∧ decProb1 γdx = 0) ∨
        (privateOneProb P ≤ privateZeroProb P ∧ decProb0 γdx = 1 ∧ decProb1 γdx = 1) := by
  rw [isCase1OptDecoderX_def]

theorem IsCase1OptDecoderX.isPureDecoder {P : PMF (Bool × Bool)}
    {γdx : DiscreteChannel Bool Bool} (h : IsCase1OptDecoderX P γdx) : IsPureDecoder γdx := by
  rw [isCase1OptDecoderX_iff] at h
  rcases h with ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ <;> simp [isPureDecoder_iff, h0, h1]

theorem isCase1OptDecoderX_zero_zero {P : PMF (Bool × Bool)}
    (h : privateZeroProb P ≤ privateOneProb P) :
    IsCase1OptDecoderX P (mkDecoder 0 0 zero_mem_Icc zero_mem_Icc) := by
  simp [h]

theorem isCase1OptDecoderX_one_one {P : PMF (Bool × Bool)}
    (h : privateOneProb P ≤ privateZeroProb P) :
    IsCase1OptDecoderX P (mkDecoder 1 1 one_mem_Icc one_mem_Icc) := by
  simp [h]

theorem exists_isCase1OptDecoderX (P : PMF (Bool × Bool)) :
    ∃ γdx : DiscreteChannel Bool Bool, IsCase1OptDecoderX P γdx := by
  rcases le_total (privateZeroProb P) (privateOneProb P) with h | h
  · exact ⟨mkDecoder 0 0 zero_mem_Icc zero_mem_Icc, isCase1OptDecoderX_zero_zero h⟩
  · exact ⟨mkDecoder 1 1 one_mem_Icc one_mem_Icc, isCase1OptDecoderX_one_one h⟩

theorem hammingLossX_eq_min_private_of_isCase1OptDecoderX (P : PMF (Bool × Bool))
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    {γdx : DiscreteChannel Bool Bool} (hdx : IsCase1OptDecoderX P γdx) :
    hammingLossX P γe γdx = min (privateZeroProb P) (privateOneProb P) := by
  rw [isCase1OptDecoderX_iff] at hdx
  rw [eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym, eq_mkDecoder γdx,
    hammingLossX_mkSymmetricEncoder]
  rcases hdx with ⟨hle, h0, h1⟩ | ⟨hle, h0, h1⟩
  · rw [h0, h1, symmHammingFun_zero_zero, min_eq_left hle]
  · rw [h0, h1, symmHammingFun_one_one, min_eq_right hle]

theorem hammingLossX_eq_symmMinHamming_of_isCase1OptDecoderX (P : PMF (Bool × Bool))
    {γe : DiscreteChannel (Bool × Bool) Bool} (hsym : IsSymmetricEncoder γe)
    {γdx : DiscreteChannel Bool Bool} (hdx : IsCase1OptDecoderX P γdx)
    (hmin : symmMinHamming P (encProb00 γe) (encProb01 γe) =
      min (privateZeroProb P) (privateOneProb P)) :
    hammingLossX P γe γdx = symmMinHamming P (encProb00 γe) (encProb01 γe) :=
  (hammingLossX_eq_min_private_of_isCase1OptDecoderX P hsym hdx).trans hmin.symm

/-- Distortion-saturating encoder region in $[0, 1]^2$:
$S(P) = \{(\kappa_1, \kappa_2) \in [0, 1]^2 \mid (a + b \le \theta \le c + d) \lor
(a + b \ge \theta \ge c + d)\}$. -/
def stackelbergPlateauRegion (P : PMF (Bool × Bool)) : Set (ℝ × ℝ) :=
  {κ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 |
    (privateZeroProb P ≤ symmTheta P κ.1 κ.2 ∧ symmTheta P κ.1 κ.2 ≤ privateOneProb P) ∨
      (privateOneProb P ≤ symmTheta P κ.1 κ.2 ∧ symmTheta P κ.1 κ.2 ≤ privateZeroProb P)}

lemma stackelbergPlateauRegion_def (P : PMF (Bool × Bool)) :
    stackelbergPlateauRegion P =
      {κ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 |
        (privateZeroProb P ≤ symmTheta P κ.1 κ.2 ∧ symmTheta P κ.1 κ.2 ≤ privateOneProb P) ∨
          (privateOneProb P ≤ symmTheta P κ.1 κ.2 ∧ symmTheta P κ.1 κ.2 ≤ privateZeroProb P)} := by
  rfl

theorem mem_stackelbergPlateauRegion_iff (P : PMF (Bool × Bool)) (κ : ℝ × ℝ) :
    κ ∈ stackelbergPlateauRegion P ↔
      κ.1 ∈ Icc (0 : ℝ) 1 ∧ κ.2 ∈ Icc (0 : ℝ) 1 ∧
        min (privateZeroProb P) (privateOneProb P) ≤ symmTheta P κ.1 κ.2 ∧
        symmTheta P κ.1 κ.2 ≤ 1 - min (privateZeroProb P) (privateOneProb P) := by
  rw [stackelbergPlateauRegion_def, Set.mem_ofPred_eq, mem_prod]
  have hsum := privateZeroProb_add_privateOneProb P
  rcases le_total (privateZeroProb P) (privateOneProb P) with h01 | h10
  · rw [min_eq_left h01, show 1 - privateZeroProb P = privateOneProb P by linarith]
    constructor
    · rintro ⟨hmem, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨hmem.1, hmem.2, h1, h2⟩
      · exact ⟨hmem.1, hmem.2, le_trans h01 h1, le_trans h2 h01⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2⟩, Or.inl ⟨h3, h4⟩⟩
  · rw [min_eq_right h10, show 1 - privateOneProb P = privateZeroProb P by linarith]
    constructor
    · rintro ⟨hmem, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨hmem.1, hmem.2, le_trans h10 h1, le_trans h2 h10⟩
      · exact ⟨hmem.1, hmem.2, h1, h2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2⟩, Or.inr ⟨h3, h4⟩⟩

theorem symmMinHamming_eq_min_private_of_mem_plateau {P : PMF (Bool × Bool)} {κ : ℝ × ℝ}
    (hκ : κ ∈ stackelbergPlateauRegion P) :
    symmMinHamming P κ.1 κ.2 = min (privateZeroProb P) (privateOneProb P) := by
  rw [stackelbergPlateauRegion_def, Set.mem_ofPred_eq] at hκ
  exact (symmMinHamming_eq_min_private_iff P κ.1 κ.2).2 hκ.2

/-- Convexity of the distortion-saturating plateau region $S(P) \subseteq [0, 1]^2$. -/
theorem convex_stackelbergPlateauRegion (P : PMF (Bool × Bool)) :
    Convex ℝ (stackelbergPlateauRegion P) := by
  intro κ hκ κ' hκ' u v hu hv huv
  rw [mem_stackelbergPlateauRegion_iff] at hκ hκ' ⊢
  refine ⟨convex_Icc (0 : ℝ) 1 hκ.1 hκ'.1 hu hv huv,
    convex_Icc (0 : ℝ) 1 hκ.2.1 hκ'.2.1 hu hv huv, ?_, ?_⟩
  · simp only [symmTheta_def]
    set m := min (privateZeroProb P) (privateOneProb P)
    have h1 : m ≤ κ.1 * agreeProb P + κ.2 * disagreeProb P := by
      rw [symmTheta_def] at hκ; exact hκ.2.2.1
    have h2 : m ≤ κ'.1 * agreeProb P + κ'.2 * disagreeProb P := by
      rw [symmTheta_def] at hκ'; exact hκ'.2.2.1
    calc m = u * m + v * m := by rw [← add_mul, huv, one_mul]
      _ ≤ u * (κ.1 * agreeProb P + κ.2 * disagreeProb P) +
            v * (κ'.1 * agreeProb P + κ'.2 * disagreeProb P) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hu) (mul_le_mul_of_nonneg_left h2 hv)
      _ = (u * κ.1 + v * κ'.1) * agreeProb P + (u * κ.2 + v * κ'.2) * disagreeProb P := by ring
  · simp only [symmTheta_def]
    set M := 1 - min (privateZeroProb P) (privateOneProb P)
    have h1 : κ.1 * agreeProb P + κ.2 * disagreeProb P ≤ M := by
      rw [symmTheta_def] at hκ; exact hκ.2.2.2
    have h2 : κ'.1 * agreeProb P + κ'.2 * disagreeProb P ≤ M := by
      rw [symmTheta_def] at hκ'; exact hκ'.2.2.2
    calc (u * κ.1 + v * κ'.1) * agreeProb P + (u * κ.2 + v * κ'.2) * disagreeProb P
        = u * (κ.1 * agreeProb P + κ.2 * disagreeProb P) +
            v * (κ'.1 * agreeProb P + κ'.2 * disagreeProb P) := by ring
      _ ≤ u * M + v * M :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hu) (mul_le_mul_of_nonneg_left h2 hv)
      _ = M := by rw [← add_mul, huv, one_mul]

/-- Compactness of the distortion-saturating plateau region $S(P) \subseteq [0, 1]^2$. -/
theorem isCompact_stackelbergPlateauRegion (P : PMF (Bool × Bool)) :
    IsCompact (stackelbergPlateauRegion P) := by
  have heq : stackelbergPlateauRegion P =
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        (fun κ : ℝ × ℝ ↦ symmTheta P κ.1 κ.2) ⁻¹'
          Icc (min (privateZeroProb P) (privateOneProb P))
            (1 - min (privateZeroProb P) (privateOneProb P)) := by
    ext κ
    simp only [mem_stackelbergPlateauRegion_iff, mem_inter_iff, mem_prod, mem_preimage, mem_Icc,
      and_assoc]
  rw [heq]
  have hcont : Continuous (fun κ : ℝ × ℝ ↦ symmTheta P κ.1 κ.2) := by
    simp_rw [symmTheta_def]
    fun_prop
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_Icc.preimage hcont)

/-- Nonemptiness of $S(P)$ for every source prior $P$ (witnessed by $(m, m)$ where
$m = \min\{a+b, c+d\}$). -/
theorem nonempty_stackelbergPlateauRegion (P : PMF (Bool × Bool)) :
    (stackelbergPlateauRegion P).Nonempty := by
  set m := min (privateZeroProb P) (privateOneProb P)
  have hm0 : 0 ≤ m := le_min
    (by rw [privateZeroProb_def]; exact add_nonneg (prior00_nonneg P) (prior01_nonneg P))
    (by rw [privateOneProb_def]; exact add_nonneg (prior10_nonneg P) (prior11_nonneg P))
  have hm_half : m ≤ 1 - m := by
    have h1 : m ≤ privateZeroProb P := min_le_left _ _
    have h2 : m ≤ privateOneProb P := min_le_right _ _
    linarith [privateZeroProb_add_privateOneProb P]
  have hm1 : m ≤ 1 := by linarith
  refine ⟨(m, m), (mem_stackelbergPlateauRegion_iff P (m, m)).2 ⟨⟨hm0, hm1⟩, ⟨hm0, hm1⟩, ?_, ?_⟩⟩
  · rw [symmTheta_def, ← mul_add, agreeProb_add_disagreeProb, mul_one]
  · rw [symmTheta_def, ← mul_add, agreeProb_add_disagreeProb, mul_one]
    exact hm_half

end RegimePredicates

/-! ### Quantitative information-vs-distortion inequality and convex boundary maximum principle -/

section QuantitativeBounds

private lemma two_mul_min_le_binEntropyBits {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * min p (1 - p) ≤ binEntropyBits p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_half : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 2 * x ≤ binEntropyBits x := fun x hx0 hx1 ↦ by
    have hconc := Real.strictConcave_binEntropy.concaveOn.2
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
      (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by linarith) (by ring)
    have hpt : (1 - 2 * x) * 0 + 2 * x * (1 / 2 : ℝ) = x := by ring
    have hhalf_val : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by simp
    simp only [smul_eq_mul] at hconc
    rw [hpt, Real.binEntropy_zero, hhalf_val, mul_zero, zero_add] at hconc
    rw [binEntropyBits_def, le_div_iff₀ hlog2]
    linarith
  rcases le_total p (1 / 2) with hp | hp
  · rw [min_eq_left (by linarith)]
    exact h_half p hp0 hp
  · rw [min_eq_right (by linarith), ← binEntropyBits_symm]
    exact h_half (1 - p) (by linarith) (by linarith)

lemma add_mul_binEntropyBits_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) * binEntropyBits (x / (x + y)) =
      -(x * Real.logb 2 x + y * Real.logb 2 y - (x + y) * Real.logb 2 (x + y)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [zero_add, zero_div, binEntropyBits_zero, mul_zero, zero_mul, sub_self, neg_zero]
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · have hxx : x / (x + 0) = 1 := by simp [hx_pos.ne']
    rw [hxx, binEntropyBits_one, add_zero, mul_zero, zero_mul, add_zero, sub_self, neg_zero]
  have hxy : 0 < x + y := add_pos hx_pos hy_pos
  have h1sub : 1 - x / (x + y) = y / (x + y) := by
    field_simp
    ring
  rw [binEntropyBits_eq_logb, h1sub, Real.logb_div hx_pos.ne' hxy.ne',
    Real.logb_div hy_pos.ne' hxy.ne']
  field_simp
  ring

private lemma two_mul_min_le_add_mul_binEntropyBits {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * min x y ≤ (x + y) * binEntropyBits (x / (x + y)) := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  have hp0 : 0 ≤ x / (x + y) := div_nonneg hx hpos.le
  have hp1 : x / (x + y) ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right hy) hpos.le
  have h := mul_le_mul_of_nonneg_left (two_mul_min_le_binEntropyBits hp0 hp1) hpos.le
  have h1sub : 1 - x / (x + y) = y / (x + y) := by
    field_simp
    ring
  have hmin : (x + y) * (2 * min (x / (x + y)) (1 - x / (x + y))) = 2 * min x y := by
    rw [h1sub, mul_left_comm (x + y) 2, mul_comm (x + y),
      min_mul_of_nonneg (x / (x + y)) (y / (x + y)) hpos.le,
      div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne']
  linarith

lemma two_min_add_le_binEntropyBits_sub_symmMutualInfo (P : PMF (Bool × Bool))
    (δ₁ δ₂ κ₁ κ₂ : ℝ) :
    let t₁ := δ₁ * κ₁ + δ₂ * (1 - κ₁)
    let t₂ := δ₁ * κ₂ + δ₂ * (1 - κ₂)
    let t₃ := δ₁ * (1 - κ₂) + δ₂ * κ₂
    let t₄ := δ₁ * (1 - κ₁) + δ₂ * κ₁
    let q₁ := publicZeroProb P
    let p₁ := prior00 P * t₁ + prior10 P * t₃
    let p₂ := prior01 P * t₂ + prior11 P * t₄
    0 ≤ p₁ → p₁ ≤ q₁ → 0 ≤ p₂ → p₂ ≤ 1 - q₁ →
    2 * (min p₁ p₂ + min (q₁ - p₁) (1 - q₁ - p₂)) ≤
      binEntropyBits q₁ - symmMutualInfoFun P δ₁ δ₂ κ₁ κ₂ := by
  intro t₁ t₂ t₃ t₄ q₁ p₁ p₂ hp₁0 hp₁q hp₂0 hp₂q
  have hqA0 : 0 ≤ q₁ - p₁ := sub_nonneg.2 hp₁q
  have hqB0 : 0 ≤ 1 - q₁ - p₂ := sub_nonneg.2 hp₂q
  have hmi_diff :
      binEntropyBits q₁ - symmMutualInfoFun P δ₁ δ₂ κ₁ κ₂ =
        (p₁ + p₂) * binEntropyBits (p₁ / (p₁ + p₂)) +
          ((q₁ - p₁) + (1 - q₁ - p₂)) *
            binEntropyBits ((q₁ - p₁) / ((q₁ - p₁) + (1 - q₁ - p₂))) := by
    rw [add_mul_binEntropyBits_div hp₁0 hp₂0, add_mul_binEntropyBits_div hqA0 hqB0,
      show (q₁ - p₁) + (1 - q₁ - p₂) = 1 - (p₁ + p₂) by ring]
    simp only [symmMutualInfoFun_def, binEntropyBits_eq_logb]
    ring
  rw [hmi_diff]
  linarith [two_mul_min_le_add_mul_binEntropyBits hp₁0 hp₂0,
    two_mul_min_le_add_mul_binEntropyBits hqA0 hqB0]

/-- Quantitative information-loss lower bound:
$4 \min\{q_1, 1 - q_1\} \bigl(\min\{a+b, c+d, \theta, 1-\theta\} - \min\{a+d, b+c\}\bigr)
\le H_b(q_1) - I(Y; \hat{Y})$. -/
theorem four_min_prod_le_binEntropyBits_sub_symmMutualInfo (P : PMF (Bool × Bool))
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    4 * min (publicZeroProb P) (1 - publicZeroProb P) *
        (symmMinHamming P κ₁ κ₂ - min (agreeProb P) (disagreeProb P)) ≤
      binEntropyBits (publicZeroProb P) - symmMutualInfoFun P 1 0 κ₁ κ₂ := by
  let q₁ := publicZeroProb P
  let q₂ := 1 - q₁
  let A := prior00 P * (1 - κ₁) + prior10 P * κ₂
  let B := prior01 P * κ₂ + prior11 P * (1 - κ₁)
  have hq₁_def : q₁ = prior00 P + prior10 P := publicZeroProb_def P
  have hq₂_def : q₂ = prior01 P + prior11 P := one_sub_publicZeroProb P
  have hA0 : 0 ≤ A := add_nonneg (mul_nonneg (prior00_nonneg P) (sub_nonneg.2 hκ₁.2))
    (mul_nonneg (prior10_nonneg P) hκ₂.1)
  have hAq : A ≤ q₁ := by
    dsimp [A]; rw [hq₁_def]
    nlinarith [prior00_nonneg P, prior10_nonneg P, hκ₁.1, hκ₂.2]
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (prior01_nonneg P) hκ₂.1)
    (mul_nonneg (prior11_nonneg P) (sub_nonneg.2 hκ₁.2))
  have hBq : B ≤ q₂ := by
    dsimp [B]; rw [hq₂_def]
    nlinarith [prior01_nonneg P, prior11_nonneg P, hκ₂.2, hκ₁.1]
  have hqA0 : 0 ≤ q₁ - A := sub_nonneg.2 hAq
  have hqB0 : 0 ≤ q₂ - B := sub_nonneg.2 hBq
  have hstep1 : 2 * (min (q₁ - A) B + min A (q₂ - B)) ≤
      binEntropyBits q₁ - symmMutualInfoFun P 1 0 κ₁ κ₂ := by
    have hraw := two_min_add_le_binEntropyBits_sub_symmMutualInfo P 1 0 κ₁ κ₂
    have hp₁ : prior00 P * (1 * κ₁ + 0 * (1 - κ₁)) + prior10 P * (1 * (1 - κ₂) + 0 * κ₂) =
        q₁ - A := by
      dsimp [A]; rw [hq₁_def]; ring
    have hp₂ : prior01 P * (1 * κ₂ + 0 * (1 - κ₂)) + prior11 P * (1 * (1 - κ₁) + 0 * κ₁) =
        B := by
      dsimp [B]; ring
    dsimp only at hraw
    change 0 ≤ _ → _ ≤ q₁ → 0 ≤ _ → _ ≤ q₂ →
      2 * (min _ _ + min (q₁ - _) (q₂ - _)) ≤
        binEntropyBits q₁ - symmMutualInfoFun P 1 0 κ₁ κ₂ at hraw
    rw [hp₁, hp₂, sub_sub_cancel] at hraw
    exact hraw hqA0 (by linarith) hB0 hBq
  have hq₁0 : 0 ≤ q₁ := publicZeroProb_nonneg P
  have hq₂0 : 0 ≤ q₂ := by dsimp [q₂]; linarith [publicZeroProb_le_one P]
  have hmq0 : 0 ≤ min q₁ q₂ := le_min hq₁0 hq₂0
  have hstep2 : 2 * min q₁ q₂ * min (A + B) (1 - (A + B)) ≤
      min (q₁ - A) B + min A (q₂ - B) := by
    have h2mq : 2 * min q₁ q₂ ≤ 1 := by
      linarith [min_le_left q₁ q₂, min_le_right q₁ q₂]
    have hminAB : min (A + B) (1 - (A + B)) ≤ 1 / 2 := by
      linarith [min_le_left (A + B) (1 - (A + B)), min_le_right (A + B) (1 - (A + B))]
    have h0AB : 0 ≤ min (A + B) (1 - (A + B)) := le_min (add_nonneg hA0 hB0) (by linarith)
    rcases le_total B (q₁ - A) with hB_le | hB_ge <;>
      rcases le_total A (q₂ - B) with hA_le | hA_ge
    · rw [min_eq_right hB_le, min_eq_left hA_le]
      calc 2 * min q₁ q₂ * min (A + B) (1 - (A + B))
          ≤ 1 * min (A + B) (1 - (A + B)) := mul_le_mul_of_nonneg_right h2mq h0AB
        _ ≤ B + A := by rw [one_mul]; linarith [min_le_left (A + B) (1 - (A + B))]
    · rw [min_eq_right hB_le, min_eq_right hA_ge, show B + (q₂ - B) = q₂ by ring]
      calc 2 * min q₁ q₂ * min (A + B) (1 - (A + B))
          ≤ 2 * min q₁ q₂ * (1 / 2) :=
            mul_le_mul_of_nonneg_left hminAB (mul_nonneg zero_le_two hmq0)
        _ = min q₁ q₂ := by ring
        _ ≤ q₂ := min_le_right q₁ q₂
    · rw [min_eq_left hB_ge, min_eq_left hA_le, show (q₁ - A) + A = q₁ by ring]
      calc 2 * min q₁ q₂ * min (A + B) (1 - (A + B))
          ≤ 2 * min q₁ q₂ * (1 / 2) :=
            mul_le_mul_of_nonneg_left hminAB (mul_nonneg zero_le_two hmq0)
        _ = min q₁ q₂ := by ring
        _ ≤ q₁ := min_le_left q₁ q₂
    · rw [min_eq_left hB_ge, min_eq_right hA_ge]
      calc 2 * min q₁ q₂ * min (A + B) (1 - (A + B))
          ≤ 1 * min (A + B) (1 - (A + B)) := mul_le_mul_of_nonneg_right h2mq h0AB
        _ ≤ (q₁ - A) + (q₂ - B) := by
            rw [one_mul]
            linarith [min_le_right (A + B) (1 - (A + B))]
  have hstep3 : symmMinHamming P κ₁ κ₂ - min (agreeProb P) (disagreeProb P) ≤
      min (A + B) (1 - (A + B)) := by
    let u := agreeProb P
    let v := disagreeProb P
    let θ := symmTheta P κ₁ κ₂
    have hu0 : 0 ≤ u := by
      dsimp [u]; rw [agreeProb_def]; exact add_nonneg (prior00_nonneg P) (prior11_nonneg P)
    have hv0 : 0 ≤ v := by
      dsimp [v]; rw [disagreeProb_def]; exact add_nonneg (prior01_nonneg P) (prior10_nonneg P)
    have hu_def : u = prior00 P + prior11 P := agreeProb_def P
    have hv_def : v = prior01 P + prior10 P := disagreeProb_def P
    have huv : u + v = 1 := agreeProb_add_disagreeProb P
    have hAB_eq : A + B = (1 - κ₁) * u + κ₂ * v := by
      dsimp [A, B]; rw [hu_def, hv_def]; ring
    have h1AB_eq : 1 - (A + B) = κ₁ * u + (1 - κ₂) * v := by
      calc 1 - (A + B) = (u + v) - ((1 - κ₁) * u + κ₂ * v) := by rw [huv, hAB_eq]
        _ = κ₁ * u + (1 - κ₂) * v := by ring
    have hθ_eq : θ = κ₁ * u + κ₂ * v := symmTheta_def P κ₁ κ₂
    have h1θ_eq : 1 - θ = (1 - κ₁) * u + (1 - κ₂) * v := by
      calc 1 - θ = (u + v) - (κ₁ * u + κ₂ * v) := by rw [huv, hθ_eq]
        _ = (1 - κ₁) * u + (1 - κ₂) * v := by ring
    have hmin_le : symmMinHamming P κ₁ κ₂ ≤ min θ (1 - θ) := symmMinHamming_le_theta P κ₁ κ₂
    change symmMinHamming P κ₁ κ₂ - min u v ≤ min (A + B) (1 - (A + B))
    rcases le_total u v with huv_le | hvu_le
    · rw [min_eq_left huv_le]
      have h1 : θ - u ≤ A + B := by rw [hθ_eq, hAB_eq]; nlinarith [hκ₁.2, hu0]
      have h2 : 1 - θ - u ≤ 1 - (A + B) := by rw [h1θ_eq, h1AB_eq]; nlinarith [hκ₁.1, hu0]
      exact le_min (by linarith [min_le_left θ (1 - θ)]) (by linarith [min_le_right θ (1 - θ)])
    · rw [min_eq_right hvu_le]
      have h1 : θ - v ≤ 1 - (A + B) := by rw [hθ_eq, h1AB_eq]; nlinarith [hκ₂.2, hv0]
      have h2 : 1 - θ - v ≤ A + B := by rw [h1θ_eq, hAB_eq]; nlinarith [hκ₂.1, hv0]
      exact le_min (by linarith [min_le_right θ (1 - θ)]) (by linarith [min_le_left θ (1 - θ)])
  calc 4 * min q₁ q₂ * (symmMinHamming P κ₁ κ₂ - min (agreeProb P) (disagreeProb P))
      = 2 * (2 * min q₁ q₂ *
          (symmMinHamming P κ₁ κ₂ - min (agreeProb P) (disagreeProb P))) := by ring
    _ ≤ 2 * (2 * min q₁ q₂ * min (A + B) (1 - (A + B))) := by gcongr
    _ ≤ 2 * (min (q₁ - A) B + min A (q₂ - B)) := by gcongr
    _ ≤ binEntropyBits q₁ - symmMutualInfoFun P 1 0 κ₁ κ₂ := hstep1

/-- A continuous convex function on a nonempty compact convex subset $S \subseteq \mathbb{R}^2$
attains its maximum on the topological boundary `frontier S`. -/
theorem exists_max_on_frontier_of_compact_convex {S : Set (ℝ × ℝ)}
    (hne : S.Nonempty) (hcomp : IsCompact S)
    {f : ℝ × ℝ → ℝ} (hcont : ContinuousOn f S) (hconvf : ConvexOn ℝ S f) :
    ∃ κStar ∈ frontier S, ∀ κ ∈ S, f κ ≤ f κStar := by
  obtain ⟨κ₀, hκ₀S, hκ₀max⟩ := hcomp.exists_isMaxOn hne hcont
  by_cases h_int : κ₀ ∈ interior S
  · let A : Set ℝ := {t : ℝ | 0 ≤ t ∧ (κ₀.1 + t, κ₀.2) ∈ S}
    have hA_ne : A.Nonempty := ⟨0, le_rfl, by simpa using hκ₀S⟩
    have hA_closed : IsClosed A := by
      have heq : A = Ici 0 ∩ (fun t : ℝ ↦ (κ₀.1 + t, κ₀.2)) ⁻¹' S := rfl
      rw [heq]
      exact isClosed_Ici.inter (hcomp.isClosed.preimage (by fun_prop))
    have hA_bdd : BddAbove A := by
      rcases hcomp.isBounded.subset_closedBall 0 with ⟨R, hR⟩
      refine ⟨R - κ₀.1, fun t ht ↦ ?_⟩
      have hmem : (κ₀.1 + t, κ₀.2) ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR ht.2
      rw [mem_closedBall_zero_iff] at hmem
      have hle : |κ₀.1 + t| ≤ R := (Real.norm_eq_abs _ ▸ norm_fst_le _).trans hmem
      linarith [(abs_le.1 hle).2]
    have ht_mem := hA_closed.csSup_mem hA_ne hA_bdd
    let tStar := sSup A
    let κStar : ℝ × ℝ := (κ₀.1 + tStar, κ₀.2)
    have hκStarS : κStar ∈ S := ht_mem.2
    obtain ⟨r, hr0, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior κ₀ h_int
    have hr_half_mem : r / 2 ∈ A := by
      refine ⟨by positivity, interior_subset (hr_ball ?_)⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      simp [abs_of_pos (by positivity : 0 < r / 2), hr0]
    have ht_pos : 0 < tStar := lt_of_lt_of_le (by positivity) (le_csSup hA_bdd hr_half_mem)
    have hκmS : (κ₀.1 - r / 2, κ₀.2) ∈ S := by
      refine interior_subset (hr_ball ?_)
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      simp [abs_of_pos (by positivity : 0 < r / 2), hr0]
    have hκStar_nint : κStar ∉ interior S := by
      intro h'
      obtain ⟨ε, hε0, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_interior κStar h'
      have h_more : tStar + ε / 2 ∈ A := by
        refine ⟨by linarith [ht_pos], interior_subset (hε_ball ?_)⟩
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp [κStar]
        simp [abs_of_pos (by positivity : 0 < ε / 2), hε0]
      linarith [le_csSup hA_bdd h_more]
    have hκStar_fr : κStar ∈ frontier S := ⟨subset_closure hκStarS, hκStar_nint⟩
    have hden_pos : 0 < r / 2 + tStar := by positivity
    let u := tStar / (r / 2 + tStar)
    let v := (r / 2) / (r / 2 + tStar)
    have hu0 : 0 ≤ u := by positivity
    have hv0 : 0 ≤ v := by positivity
    have hv_pos : 0 < v := by positivity
    have huv : u + v = 1 := by
      dsimp [u, v]
      field_simp
      ring
    have hconv_in := hconvf.2 hκmS hκStarS hu0 hv0 huv
    have hpt_eq : u • (κ₀.1 - r / 2, κ₀.2) + v • κStar = κ₀ := by
      apply Prod.ext <;> dsimp [u, v, κStar] <;> field_simp <;> ring
    rw [hpt_eq] at hconv_in
    simp only [smul_eq_mul] at hconv_in
    have hle_m : f (κ₀.1 - r / 2, κ₀.2) ≤ f κ₀ := hκ₀max hκmS
    have hv_eq : 1 - u = v := by linarith
    have h_mul_le : v * f κ₀ ≤ v * f κStar := by
      calc v * f κ₀ = f κ₀ - u * f κ₀ := by rw [← hv_eq]; ring
        _ ≤ f κ₀ - u * f (κ₀.1 - r / 2, κ₀.2) := by
            linarith [mul_le_mul_of_nonneg_left hle_m hu0]
        _ ≤ v * f κStar := by linarith
    have hle_star : f κ₀ ≤ f κStar := le_of_mul_le_mul_left h_mul_le hv_pos
    exact ⟨κStar, hκStar_fr, fun κ hκ ↦ (hκ₀max hκ).trans hle_star⟩
  · exact ⟨κ₀, ⟨subset_closure hκ₀S, h_int⟩, fun κ hκ ↦ hκ₀max hκ⟩

private lemma convexOn_symmStackelbergValue_on_lowTheta (P : PMF (Bool × Bool)) (ρ : ℝ) :
    ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (fun κ : ℝ × ℝ ↦ symmMutualInfoFun P 1 0 κ.1 κ.2 + ρ * symmTheta P κ.1 κ.2) := by
  have hmi := convexOn_symmMutualInfoFun_kappa P one_mem_Icc zero_mem_Icc
  refine ⟨(convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1), fun κ hκ κ' hκ' u v hu hv huv ↦ ?_⟩
  rcases κ with ⟨κ₁, κ₂⟩
  rcases κ' with ⟨κ₁', κ₂'⟩
  have h1 := hmi.2 hκ hκ' hu hv huv
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 ⊢
  have hth : symmTheta P (u * κ₁ + v * κ₁') (u * κ₂ + v * κ₂') =
      u * symmTheta P κ₁ κ₂ + v * symmTheta P κ₁' κ₂' := by
    rw [symmTheta_def, symmTheta_def, symmTheta_def]
    ring
  rw [hth]
  linarith

private lemma symmStackelbergValue_eq_on_lowTheta (P : PMF (Bool × Bool)) (ρ : ℝ)
    {κ₁ κ₂ : ℝ} (hθ : symmTheta P κ₁ κ₂ ≤ min (privateZeroProb P) (privateOneProb P)) :
    symmStackelbergValue P ρ κ₁ κ₂ =
      symmMutualInfoFun P 1 0 κ₁ κ₂ + ρ * symmTheta P κ₁ κ₂ := by
  rw [symmStackelbergValue_def, symmMinHamming_def]
  have hm_half : min (privateZeroProb P) (privateOneProb P) ≤
      1 - min (privateZeroProb P) (privateOneProb P) := by
    linarith [min_le_left (privateZeroProb P) (privateOneProb P),
      min_le_right (privateZeroProb P) (privateOneProb P),
      privateZeroProb_add_privateOneProb P]
  have hmin1 : min (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂) = symmTheta P κ₁ κ₂ :=
    min_eq_left (by linarith)
  rw [hmin1, min_eq_right hθ]

private lemma exists_lowTheta_convex_decomp (P : PMF (Bool × Bool))
    (hcross : IsStrictMinCrossPrior P) {κ₁ κ₂ : ℝ}
    (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (hθ : symmTheta P κ₁ κ₂ ≤ min (privateZeroProb P) (privateOneProb P)) :
    ∃ (c q : ℝ × ℝ) (t s : ℝ),
      c ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      symmTheta P c.1 c.2 = min (agreeProb P) (disagreeProb P) ∧
      q ∈ stackelbergPlateauRegion P ∧
      symmTheta P q.1 q.2 = min (privateZeroProb P) (privateOneProb P) ∧
      t ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1 ∧
      (symmTheta P κ₁ κ₂ < min (privateZeroProb P) (privateOneProb P) → s < 1) ∧
      (1 - s) • ((1 - t) • ((0 : ℝ), (0 : ℝ)) + t • c) + s • q = (κ₁, κ₂) := by
  rw [isStrictMinCrossPrior_iff] at hcross
  let u := agreeProb P
  let v := disagreeProb P
  let m := min (privateZeroProb P) (privateOneProb P)
  have hu0 : 0 ≤ u := by
    dsimp [u]; rw [agreeProb_def]; exact add_nonneg (prior00_nonneg P) (prior11_nonneg P)
  have hv0 : 0 ≤ v := by
    dsimp [v]; rw [disagreeProb_def]; exact add_nonneg (prior01_nonneg P) (prior10_nonneg P)
  have huv : u + v = 1 := agreeProb_add_disagreeProb P
  have hm_half : m ≤ 1 - m := by
    dsimp [m]
    linarith [min_le_left (privateZeroProb P) (privateOneProb P),
      min_le_right (privateZeroProb P) (privateOneProb P),
      privateZeroProb_add_privateOneProb P]
  change min u v < m at hcross
  change symmTheta P κ₁ κ₂ ≤ m at hθ
  rcases le_total u v with huv_le | hvu_le
  · have hu_lt : u < m := by rwa [min_eq_left huv_le] at hcross
    have hv_gt : m < v := by linarith
    have hv_pos : 0 < v := lt_of_le_of_lt (le_trans hu0 hu_lt.le) hv_gt
    have hden_pos : 0 < m - κ₁ * u := by nlinarith [hκ₁.2]
    let q₂ := (m - κ₁ * u) / v
    have hq₂_mem : q₂ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hden_pos.le hv_pos.le, (div_le_one hv_pos).2 (by nlinarith [hκ₁.1])⟩
    have hq_theta : symmTheta P κ₁ q₂ = m := by
      rw [symmTheta_def]
      change κ₁ * u + q₂ * v = m
      dsimp [q₂]
      field_simp [hv_pos.ne']
      ring
    have hq_mem : (κ₁, q₂) ∈ stackelbergPlateauRegion P :=
      (mem_stackelbergPlateauRegion_iff P (κ₁, q₂)).2 ⟨hκ₁, hq₂_mem, hq_theta.ge, by linarith⟩
    let s := (κ₂ * v) / (m - κ₁ * u)
    have hkv_le : κ₂ * v ≤ m - κ₁ * u := by
      have hth_eq : symmTheta P κ₁ κ₂ = κ₁ * u + κ₂ * v := symmTheta_def P κ₁ κ₂
      linarith
    have hs_mem : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hκ₂.1 hv0) hden_pos.le, (div_le_one hden_pos).2 hkv_le⟩
    have hs_lt : symmTheta P κ₁ κ₂ < m → s < 1 := fun hlt ↦ by
      have hth_eq : symmTheta P κ₁ κ₂ = κ₁ * u + κ₂ * v := symmTheta_def P κ₁ κ₂
      exact (div_lt_one hden_pos).2 (by linarith)
    refine ⟨(1, 0), (κ₁, q₂), κ₁, s, ⟨one_mem_Icc, zero_mem_Icc⟩, ?_, hq_mem, hq_theta,
      hκ₁, hs_mem, hs_lt, ?_⟩
    · rw [symmTheta_one_zero, min_eq_left huv_le]
    · apply Prod.ext
      · dsimp [s]; ring
      · dsimp [s, q₂]; field_simp [hden_pos.ne', hv_pos.ne']; ring
  · have hv_lt : v < m := by rwa [min_eq_right hvu_le] at hcross
    have hu_gt : m < u := by linarith
    have hu_pos : 0 < u := lt_of_le_of_lt (le_trans hv0 hv_lt.le) hu_gt
    have hden_pos : 0 < m - κ₂ * v := by nlinarith [hκ₂.2]
    let q₁ := (m - κ₂ * v) / u
    have hq₁_mem : q₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hden_pos.le hu_pos.le, (div_le_one hu_pos).2 (by nlinarith [hκ₂.1])⟩
    have hq_theta : symmTheta P q₁ κ₂ = m := by
      rw [symmTheta_def]
      change q₁ * u + κ₂ * v = m
      dsimp [q₁]
      field_simp [hu_pos.ne']
      ring
    have hq_mem : (q₁, κ₂) ∈ stackelbergPlateauRegion P :=
      (mem_stackelbergPlateauRegion_iff P (q₁, κ₂)).2 ⟨hq₁_mem, hκ₂, hq_theta.ge, by linarith⟩
    let s := (κ₁ * u) / (m - κ₂ * v)
    have hku_le : κ₁ * u ≤ m - κ₂ * v := by
      have hth_eq : symmTheta P κ₁ κ₂ = κ₁ * u + κ₂ * v := symmTheta_def P κ₁ κ₂
      linarith
    have hs_mem : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hκ₁.1 hu0) hden_pos.le, (div_le_one hden_pos).2 hku_le⟩
    have hs_lt : symmTheta P κ₁ κ₂ < m → s < 1 := fun hlt ↦ by
      have hth_eq : symmTheta P κ₁ κ₂ = κ₁ * u + κ₂ * v := symmTheta_def P κ₁ κ₂
      exact (div_lt_one hden_pos).2 (by linarith)
    refine ⟨(0, 1), (q₁, κ₂), κ₂, s, ⟨zero_mem_Icc, one_mem_Icc⟩, ?_, hq_mem, hq_theta,
      hκ₂, hs_mem, hs_lt, ?_⟩
    · rw [symmTheta_zero_one, min_eq_right hvu_le]
    · apply Prod.ext
      · dsimp [s, q₁]; field_simp [hden_pos.ne', hu_pos.ne']; ring
      · dsimp [s]; ring

private lemma symmStackelbergValue_le_on_lowTheta_bound (P : PMF (Bool × Bool)) {ρ M : ℝ}
    (hcross : IsStrictMinCrossPrior P)
    (h00 : symmMutualInfoFun P 1 0 0 0 ≤ M)
    (hcorner : ∀ c ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      symmTheta P c.1 c.2 = min (agreeProb P) (disagreeProb P) →
      symmMutualInfoFun P 1 0 c.1 c.2 + ρ * symmTheta P c.1 c.2 ≤ M)
    (hplat : ∀ q ∈ stackelbergPlateauRegion P, symmStackelbergValue P ρ q.1 q.2 ≤ M)
    (κ₁ κ₂ : ℝ) (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (hθ : symmTheta P κ₁ κ₂ ≤ min (privateZeroProb P) (privateOneProb P)) :
    symmStackelbergValue P ρ κ₁ κ₂ ≤ M := by
  obtain ⟨c, q, t, s, hc_mem, hc_th, hq_mem, hq_th, ht_mem, hs_mem, _, hpt⟩ :=
    exists_lowTheta_convex_decomp P hcross hκ₁ hκ₂ hθ
  let g : ℝ × ℝ → ℝ := fun κ ↦ symmMutualInfoFun P 1 0 κ.1 κ.2 + ρ * symmTheta P κ.1 κ.2
  have hg : ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) g :=
    convexOn_symmStackelbergValue_on_lowTheta P ρ
  have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨zero_mem_Icc, zero_mem_Icc⟩
  have hq_prod : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨((mem_stackelbergPlateauRegion_iff P q).1 hq_mem).1,
     ((mem_stackelbergPlateauRegion_iff P q).1 hq_mem).2.1⟩
  have hg00 : g (0, 0) ≤ M := by
    dsimp [g]; rw [symmTheta_zero_zero, mul_zero, add_zero]; exact h00
  have hgc : g c ≤ M := hcorner c hc_mem hc_th
  have hgq : g q ≤ M := by
    dsimp [g]
    rw [← symmStackelbergValue_eq_on_lowTheta P ρ hq_th.le]
    exact hplat q hq_mem
  have hmid_mem : (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • c ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1) h00_mem hc_mem
      (sub_nonneg.2 ht_mem.2) ht_mem.1 (sub_add_cancel 1 t)
  have h1 : g ((1 - t) • ((0 : ℝ), (0 : ℝ)) + t • c) ≤ (1 - t) * g (0, 0) + t * g c :=
    hg.2 h00_mem hc_mem (sub_nonneg.2 ht_mem.2) ht_mem.1 (sub_add_cancel 1 t)
  have h1M : g ((1 - t) • ((0 : ℝ), (0 : ℝ)) + t • c) ≤ M :=
    h1.trans (by nlinarith [ht_mem.1, ht_mem.2])
  have h2 : g ((1 - s) • ((1 - t) • ((0 : ℝ), (0 : ℝ)) + t • c) + s • q) ≤
      (1 - s) * g ((1 - t) • ((0 : ℝ), (0 : ℝ)) + t • c) + s * g q :=
    hg.2 hmid_mem hq_prod (sub_nonneg.2 hs_mem.2) hs_mem.1 (sub_add_cancel 1 s)
  rw [hpt] at h2
  rw [symmStackelbergValue_eq_on_lowTheta P ρ hθ]
  exact h2.trans (by nlinarith [hs_mem.1, hs_mem.2])

/-- Global plateau optimality for large $\rho \ge 1 / (\min\{a+b, c+d\} - \min\{a+d, b+c\})$:
any maximizer of `symmStackelbergValue P ρ` over `stackelbergPlateauRegion P` is a global
maximizer over $[0, 1]^2$. -/
theorem symmStackelbergValue_le_plateau_global (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hcross : IsStrictMinCrossPrior P)
    (hρ : 1 / (min (privateZeroProb P) (privateOneProb P) - min (agreeProb P) (disagreeProb P)) ≤ ρ)
    {κStar : ℝ × ℝ} (hκStar : κStar ∈ stackelbergPlateauRegion P)
    (hκStar_max : ∀ κ ∈ stackelbergPlateauRegion P,
      symmStackelbergValue P ρ κ.1 κ.2 ≤ symmStackelbergValue P ρ κStar.1 κStar.2)
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    symmStackelbergValue P ρ κ₁ κ₂ ≤ symmStackelbergValue P ρ κStar.1 κStar.2 := by
  rw [isStrictMinCrossPrior_iff] at hcross
  let m := min (privateZeroProb P) (privateOneProb P)
  have hu0 : 0 ≤ agreeProb P := by
    rw [agreeProb_def]; exact add_nonneg (prior00_nonneg P) (prior11_nonneg P)
  have hv0 : 0 ≤ disagreeProb P := by
    rw [disagreeProb_def]; exact add_nonneg (prior01_nonneg P) (prior10_nonneg P)
  have hm_pos : 0 < m := lt_of_le_of_lt (le_min hu0 hv0) hcross
  have hden_pos : 0 < m - min (agreeProb P) (disagreeProb P) := sub_pos.2 hcross
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (one_div_pos.2 hden_pos) hρ
  have hρ_diff : 1 ≤ ρ * (m - min (agreeProb P) (disagreeProb P)) := by
    have h := mul_le_mul_of_nonneg_right hρ hden_pos.le
    rwa [one_div_mul_cancel hden_pos.ne'] at h
  have hρ_m : 1 ≤ ρ * m := by
    have : 0 ≤ ρ * min (agreeProb P) (disagreeProb P) := mul_nonneg hρ_pos.le (le_min hu0 hv0)
    linarith
  have hstar_lb : ρ * m ≤ symmStackelbergValue P ρ κStar.1 κStar.2 := by
    have hmemS := (mem_stackelbergPlateauRegion_iff P κStar).1 hκStar
    rw [symmStackelbergValue_def, symmMinHamming_eq_min_private_of_mem_plateau hκStar]
    have hmi_nn := symmMutualInfoFun_one_zero_nonneg P hmemS.1 hmemS.2.1
    linarith
  have h00_le : symmMutualInfoFun P 1 0 0 0 ≤ symmStackelbergValue P ρ κStar.1 κStar.2 :=
    (symmMutualInfoFun_one_zero_le_one P zero_mem_Icc zero_mem_Icc).trans (hρ_m.trans hstar_lb)
  have hc_le : ∀ c ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      symmTheta P c.1 c.2 = min (agreeProb P) (disagreeProb P) →
      symmMutualInfoFun P 1 0 c.1 c.2 + ρ * symmTheta P c.1 c.2 ≤
        symmStackelbergValue P ρ κStar.1 κStar.2 := fun c hc hcth ↦ by
    have hmi1 := symmMutualInfoFun_one_zero_le_one P hc.1 hc.2
    rw [hcth]
    linarith
  have hplat_le : ∀ q ∈ stackelbergPlateauRegion P,
      symmStackelbergValue P ρ q.1 q.2 ≤ symmStackelbergValue P ρ κStar.1 κStar.2 :=
    fun q hq ↦ hκStar_max q hq
  rcases le_total (symmTheta P κ₁ κ₂) m with hlow | hge
  · exact symmStackelbergValue_le_on_lowTheta_bound P hcross h00_le hc_le hplat_le
      κ₁ κ₂ hκ₁ hκ₂ hlow
  · rcases le_total (symmTheta P κ₁ κ₂) (1 - m) with hmid | hhigh
    · exact hκStar_max (κ₁, κ₂)
        ((mem_stackelbergPlateauRegion_iff P (κ₁, κ₂)).2 ⟨hκ₁, hκ₂, hge, hmid⟩)
    · rw [← symmStackelbergValue_flip]
      have hflip1 : 1 - κ₁ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hκ₁.2, sub_le_self 1 hκ₁.1⟩
      have hflip2 : 1 - κ₂ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hκ₂.2, sub_le_self 1 hκ₂.1⟩
      have hflip_theta : symmTheta P (1 - κ₁) (1 - κ₂) ≤ m := by
        rw [symmTheta_flip]
        linarith
      exact symmStackelbergValue_le_on_lowTheta_bound P hcross h00_le hc_le hplat_le
        (1 - κ₁) (1 - κ₂) hflip1 hflip2 hflip_theta

private lemma symmStackelbergValue_lt_plateau_of_lowTheta (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hcross : IsStrictMinCrossPrior P)
    (hρ : 1 / (min (privateZeroProb P) (privateOneProb P) - min (agreeProb P) (disagreeProb P)) < ρ)
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (hθ : symmTheta P κ₁ κ₂ < min (privateZeroProb P) (privateOneProb P)) :
    ∃ κStar ∈ stackelbergPlateauRegion P,
      symmStackelbergValue P ρ κ₁ κ₂ < symmStackelbergValue P ρ κStar.1 κStar.2 := by
  rw [isStrictMinCrossPrior_iff] at hcross
  let m := min (privateZeroProb P) (privateOneProb P)
  have hu0 : 0 ≤ agreeProb P := by
    rw [agreeProb_def]; exact add_nonneg (prior00_nonneg P) (prior11_nonneg P)
  have hv0 : 0 ≤ disagreeProb P := by
    rw [disagreeProb_def]; exact add_nonneg (prior01_nonneg P) (prior10_nonneg P)
  have hm_pos : 0 < m := lt_of_le_of_lt (le_min hu0 hv0) hcross
  have hden_pos : 0 < m - min (agreeProb P) (disagreeProb P) := sub_pos.2 hcross
  have hρ_pos : 0 < ρ := lt_trans (one_div_pos.2 hden_pos) hρ
  have hρ_diff : 1 < ρ * (m - min (agreeProb P) (disagreeProb P)) := by
    have h := mul_lt_mul_of_pos_right hρ hden_pos
    rwa [one_div_mul_cancel hden_pos.ne'] at h
  have hρ_m : 1 < ρ * m := by
    have : 0 ≤ ρ * min (agreeProb P) (disagreeProb P) := mul_nonneg hρ_pos.le (le_min hu0 hv0)
    linarith
  obtain ⟨κ₀, hκ₀⟩ := nonempty_stackelbergPlateauRegion P
  have hκ₀_prod := (mem_stackelbergPlateauRegion_iff P κ₀).1 hκ₀
  have hval_κ₀ : ρ * m ≤ symmStackelbergValue P ρ κ₀.1 κ₀.2 := by
    rw [symmStackelbergValue_def, symmMinHamming_eq_min_private_of_mem_plateau hκ₀]
    linarith [symmMutualInfoFun_one_zero_nonneg P hκ₀_prod.1 hκ₀_prod.2.1]
  obtain ⟨c, q, t, s, hc_mem, hc_th, hq_mem, hq_th, ht_mem, hs_mem, hs_lt, hpt⟩ :=
    exists_lowTheta_convex_decomp P hcross hκ₁ hκ₂ hθ.le
  have hs1 : s < 1 := hs_lt hθ
  let g : ℝ × ℝ → ℝ := fun κ ↦ symmMutualInfoFun P 1 0 κ.1 κ.2 + ρ * symmTheta P κ.1 κ.2
  have hg : ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) g :=
    convexOn_symmStackelbergValue_on_lowTheta P ρ
  have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨zero_mem_Icc, zero_mem_Icc⟩
  have hq_prod : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨((mem_stackelbergPlateauRegion_iff P q).1 hq_mem).1,
     ((mem_stackelbergPlateauRegion_iff P q).1 hq_mem).2.1⟩
  have hg00 : g (0, 0) < symmStackelbergValue P ρ κ₀.1 κ₀.2 := by
    dsimp [g]; rw [symmTheta_zero_zero, mul_zero, add_zero]
    exact lt_of_le_of_lt (symmMutualInfoFun_one_zero_le_one P zero_mem_Icc zero_mem_Icc)
      (lt_of_lt_of_le hρ_m hval_κ₀)
  have hgc : g c < symmStackelbergValue P ρ κ₀.1 κ₀.2 := by
    dsimp [g]; rw [hc_th]
    have hmi1 := symmMutualInfoFun_one_zero_le_one P hc_mem.1 hc_mem.2
    linarith
  have hmid_mem : (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • c ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1) h00_mem hc_mem
      (sub_nonneg.2 ht_mem.2) ht_mem.1 (sub_add_cancel 1 t)
  have h1 : g ((1 - t) • ((0 : ℝ), (0 : ℝ)) + t • c) ≤ (1 - t) * g (0, 0) + t * g c :=
    hg.2 h00_mem hc_mem (sub_nonneg.2 ht_mem.2) ht_mem.1 (sub_add_cancel 1 t)
  have h1_lt : g ((1 - t) • ((0 : ℝ), (0 : ℝ)) + t • c) < symmStackelbergValue P ρ κ₀.1 κ₀.2 := by
    rcases eq_or_lt_of_le ht_mem.1 with ht0 | ht_pos
    · have hcomb : (1 - t) * g (0, 0) + t * g c = g (0, 0) := by rw [← ht0]; ring
      linarith
    · have hcomb : (1 - t) * g (0, 0) + t * g c <
          (1 - t) * symmStackelbergValue P ρ κ₀.1 κ₀.2 +
            t * symmStackelbergValue P ρ κ₀.1 κ₀.2 :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hg00.le (sub_nonneg.2 ht_mem.2))
          (mul_lt_mul_of_pos_left hgc ht_pos)
      have hrhs : (1 - t) * symmStackelbergValue P ρ κ₀.1 κ₀.2 +
          t * symmStackelbergValue P ρ κ₀.1 κ₀.2 = symmStackelbergValue P ρ κ₀.1 κ₀.2 := by ring
      linarith
  have h2 : g ((1 - s) • ((1 - t) • ((0 : ℝ), (0 : ℝ)) + t • c) + s • q) ≤
      (1 - s) * g ((1 - t) • ((0 : ℝ), (0 : ℝ)) + t • c) + s * g q :=
    hg.2 hmid_mem hq_prod (sub_nonneg.2 hs_mem.2) hs_mem.1 (sub_add_cancel 1 s)
  rw [hpt] at h2
  have hgq : g q = symmStackelbergValue P ρ q.1 q.2 := by
    dsimp [g]
    exact (symmStackelbergValue_eq_on_lowTheta P ρ hq_th.le).symm
  have hval_lt : symmStackelbergValue P ρ κ₁ κ₂ <
      (1 - s) * symmStackelbergValue P ρ κ₀.1 κ₀.2 + s * symmStackelbergValue P ρ q.1 q.2 := by
    rw [symmStackelbergValue_eq_on_lowTheta P ρ hθ.le, ← hgq]
    have hlt1 : (1 - s) * g ((1 - t) • ((0 : ℝ), (0 : ℝ)) + t • c) <
        (1 - s) * symmStackelbergValue P ρ κ₀.1 κ₀.2 :=
      mul_lt_mul_of_pos_left h1_lt (sub_pos.2 hs1)
    linarith
  rcases le_total (symmStackelbergValue P ρ κ₀.1 κ₀.2) (symmStackelbergValue P ρ q.1 q.2) with
    h0q | hq0
  · refine ⟨q, hq_mem, lt_of_lt_of_le hval_lt ?_⟩
    nlinarith [hs_mem.1, hs_mem.2, h0q]
  · refine ⟨κ₀, hκ₀, lt_of_lt_of_le hval_lt ?_⟩
    nlinarith [hs_mem.1, hs_mem.2, hq0]

/-- Strict suboptimality outside `stackelbergPlateauRegion P` whenever
$\rho > 1 / (\min\{a+b, c+d\} - \min\{a+d, b+c\})$: every point in $[0, 1]^2 \setminus S(P)$ is
strictly dominated in Stackelberg value by some point in $S(P)$. -/
theorem symmStackelbergValue_lt_plateau_of_not_mem_plateau (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hcross : IsStrictMinCrossPrior P)
    (hρ : 1 / (min (privateZeroProb P) (privateOneProb P) - min (agreeProb P) (disagreeProb P)) < ρ)
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (hnmem : (κ₁, κ₂) ∉ stackelbergPlateauRegion P) :
    ∃ κStar ∈ stackelbergPlateauRegion P,
      symmStackelbergValue P ρ κ₁ κ₂ < symmStackelbergValue P ρ κStar.1 κStar.2 := by
  rw [mem_stackelbergPlateauRegion_iff] at hnmem
  push Not at hnmem
  rcases lt_or_ge (symmTheta P κ₁ κ₂) (min (privateZeroProb P) (privateOneProb P)) with hlow | hge
  · exact symmStackelbergValue_lt_plateau_of_lowTheta P hcross hρ hκ₁ hκ₂ hlow
  · have hhigh : 1 - min (privateZeroProb P) (privateOneProb P) < symmTheta P κ₁ κ₂ :=
      hnmem hκ₁ hκ₂ hge
    have hflip1 : 1 - κ₁ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hκ₁.2, sub_le_self 1 hκ₁.1⟩
    have hflip2 : 1 - κ₂ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hκ₂.2, sub_le_self 1 hκ₂.1⟩
    have hflip_th : symmTheta P (1 - κ₁) (1 - κ₂) < min (privateZeroProb P) (privateOneProb P) := by
      rw [symmTheta_flip]
      linarith
    obtain ⟨κStar, hκStar, hlt⟩ :=
      symmStackelbergValue_lt_plateau_of_lowTheta P hcross hρ hflip1 hflip2 hflip_th
    rw [symmStackelbergValue_flip] at hlt
    exact ⟨κStar, hκStar, hlt⟩

end QuantitativeBounds

end Papers.arxiv_2111_05947
