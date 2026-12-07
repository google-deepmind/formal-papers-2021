module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Astrid Barreiro,
   Gabriele Liga, Alex Alvarado, "A Capacity Region Outer Bound for the Two-User Perturbative
   Nonlinear Fiber Optical Channel", arXiv:2105.14964 (v3), https://arxiv.org/abs/2105.14964.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14964.CodingModel
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.Entropy.Conditional
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Information-Theoretic Converse Steps and Gaussian Maximum Differential Entropy Bounds

This module formalizes the discrete information-theoretic converse derivation steps (message
independence, conditional mutual information decompositions, base-2 Fano bounds, and conditional
data-processing inequalities) together with the 2D and 4D isotropic Gaussian noise laws and
multivariate Gaussian maximum-differential-entropy log-determinant bounds used in Appendix A of the
two-user wavelength-division multiplexing (WDM) perturbative nonlinear optical channel paper under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_14964.condEntropyRVReal_eq_shannonEntropyRVReal_of_indepFun`,
  `Papers.arxiv_2105_14964.condEntropyRVReal_eq_condMutualInfoRVReal_add`,
  `Papers.arxiv_2105_14964.shannonEntropyRVReal_prod_eq_add_of_indepFun`,
  `Papers.arxiv_2105_14964.shannonEntropyRVReal_eq_toReal_mutualInfoRV_add_condEntropyRVReal`:
  message-interferer independence and conditional mutual information decompositions.
* `Papers.arxiv_2105_14964.binEntropy_div_log_two_le_one`,
  `Papers.arxiv_2105_14964.one_add_mul_eq_mul_fanoEpsilon`,
  `Papers.arxiv_2105_14964.fano_remainder_le_mul_fanoEpsilon`,
  `Papers.arxiv_2105_14964.condEntropyRVReal_prod_div_log_two_le_mul_fanoEpsilon`:
  base-2 Fano upper bounds in terms of the remainder sequence $\epsilon_n = 1/n + P_e^{(n)} R$.
* `Papers.arxiv_2105_14964.condMutualInfoRVReal_comp_right_le`,
  `Papers.arxiv_2105_14964.condMutualInfoRVReal_le_add_condMutualInfoRVReal`,
  `Papers.arxiv_2105_14964.condMutualInfoRVReal_comp_encoder_le`:
  conditional data-processing inequality along deterministic encoders and conditional Markov
  chains.
* `Papers.arxiv_2105_14964.gaussianNoiseCov2D`, `Papers.arxiv_2105_14964.gaussianNoiseLaw2D`,
  `Papers.arxiv_2105_14964.gaussianNoiseCov4D`, `Papers.arxiv_2105_14964.gaussianNoiseLaw4D`,
  `Papers.arxiv_2105_14964.det_gaussianNoiseCov2D`,
  `Papers.arxiv_2105_14964.det_gaussianNoiseCov4D`,
  `Papers.arxiv_2105_14964.multivariateDiffEntropy_le_gaussianNoiseLaw2D_add_half_log_det`,
  `Papers.arxiv_2105_14964.toReal_multivariateDiffEntropy_sub_gaussianNoiseLaw2D_div_log_two_le`,
  `Papers.arxiv_2105_14964.multivariateDiffEntropy_le_gaussianNoiseLaw4D_add_half_log_det`,
  `Papers.arxiv_2105_14964.toReal_multivariateDiffEntropy_sub_gaussianNoiseLaw4D_div_log_two_le`:
  2D and 4D isotropic amplified spontaneous emission (ASE) Gaussian noise laws and multivariate
  Gaussian maximum-differential-entropy log-determinant ratio bounds.

## Source correspondence

* Appendix A, Equations (10)–(12) (`\label{eq:conv1}`,
  lines 220–246):
  - Step (a) (independence of $M_1$ and $W^n$, mutual information decomposition):
    `condEntropyRVReal_eq_shannonEntropyRVReal_of_indepFun`,
    `condEntropyRVReal_eq_condMutualInfoRVReal_add`,
    `shannonEntropyRVReal_prod_eq_add_of_indepFun`,
    `shannonEntropyRVReal_eq_toReal_mutualInfoRV_add_condEntropyRVReal`.
  - Steps (b)–(c) (Fano's inequality and $\epsilon_n = 1/n + P_e^{(n)} R$):
    `binEntropy_div_log_two_le_one`, `one_add_mul_eq_mul_fanoEpsilon`,
    `fano_remainder_le_mul_fanoEpsilon`,
    `condEntropyRVReal_prod_div_log_two_le_mul_fanoEpsilon`.
  - Step (d) (data processing inequality along $M_1 \to X^n \to \tilde{Y}^n$):
    `condMutualInfoRVReal_comp_right_le`,
    `condMutualInfoRVReal_le_add_condMutualInfoRVReal`,
    `condMutualInfoRVReal_comp_encoder_le`.
  - Step (f) (Gaussian maximum differential entropy under covariance constraint):
    `gaussianNoiseCov2D`, `gaussianNoiseLaw2D`, `gaussianNoiseCov4D`, `gaussianNoiseLaw4D`,
    `det_gaussianNoiseCov2D`, `det_gaussianNoiseCov4D`,
    `multivariateDiffEntropy_le_gaussianNoiseLaw2D_add_half_log_det`,
    `toReal_multivariateDiffEntropy_sub_gaussianNoiseLaw2D_div_log_two_le`,
    `multivariateDiffEntropy_le_gaussianNoiseLaw4D_add_half_log_det`,
    `toReal_multivariateDiffEntropy_sub_gaussianNoiseLaw4D_div_log_two_le`.

## Formalization Notes

None in the information-theoretic converse steps or Gaussian differential entropy bounds.
-/

public section

namespace Papers.arxiv_2105_14964

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real ENNReal Matrix

noncomputable section

/-! ### Appendix A Converse Steps (a)–(d): Independence, Fano's Inequality, and Data Processing -/

section DiscreteConverseSteps

variable {Ω X Y Z W : Type*} [MeasurableSpace Ω]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [MeasurableSpace W] [MeasurableSingletonClass W]

/-- When a discrete message $M_1$ is independent of the interfering sequence $W^n$, conditioning on
$W^n$ preserves its Shannon entropy: $H(M_1 \mid W^n) = H(M_1)$. -/
theorem condEntropyRVReal_eq_shannonEntropyRVReal_of_indepFun
    {P : Measure Ω} [IsProbabilityMeasure P] {M₁ : Ω → X} {W_n : Ω → Z}
    (hM₁ : AEMeasurable M₁ P) (hW : AEMeasurable W_n P) (hIndep : M₁ ⟂ᵢ[P] W_n) :
    InformationTheory.condEntropyRVReal M₁ W_n P =
      InformationTheory.shannonEntropyRVReal M₁ P :=
  (InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff hM₁ hW).2 hIndep

/-- Conditional mutual information decomposition of the conditioned message entropy:
$H(M_1 \mid W^n) = I(M_1; \tilde{Y}^n \mid W^n) + H(M_1 \mid \tilde{Y}^n, W^n)$. -/
theorem condEntropyRVReal_eq_condMutualInfoRVReal_add
    {P : Measure Ω} [IsFiniteMeasure P] {M₁ : Ω → X} {Y_n : Ω → Y} {W_n : Ω → Z}
    (hM₁ : AEMeasurable M₁ P) (hY : AEMeasurable Y_n P) (hW : AEMeasurable W_n P) :
    InformationTheory.condEntropyRVReal M₁ W_n P =
      InformationTheory.condMutualInfoRVReal M₁ Y_n W_n P +
        InformationTheory.condEntropyRVReal M₁ (fun ω ↦ (Y_n ω, W_n ω)) P := by
  linarith [InformationTheory.condMutualInfoRVReal_eq_cond_sub hM₁ hY hW]

/-- When the two user messages $M_1$ and $M_2$ are independent, their joint Shannon entropy equals
the sum of their individual Shannon entropies: $H(M_1, M_2) = H(M_1) + H(M_2)$. -/
theorem shannonEntropyRVReal_prod_eq_add_of_indepFun
    {P : Measure Ω} [IsProbabilityMeasure P] {M₁ : Ω → X} {M₂ : Ω → Y}
    (hM₁ : AEMeasurable M₁ P) (hM₂ : AEMeasurable M₂ P) (hIndep : M₁ ⟂ᵢ[P] M₂) :
    InformationTheory.shannonEntropyRVReal (fun ω ↦ (M₁ ω, M₂ ω)) P =
      InformationTheory.shannonEntropyRVReal M₁ P +
        InformationTheory.shannonEntropyRVReal M₂ P :=
  (InformationTheory.shannonEntropyRVReal_prod_eq_add_iff hM₁ hM₂).2 hIndep

/-- Unconditioned mutual information decomposition for the joint message entropy:
$H(M) = I(M; \tilde{Y}^n, \tilde{Z}^n) + H(M \mid \tilde{Y}^n, \tilde{Z}^n)$. -/
theorem shannonEntropyRVReal_eq_toReal_mutualInfoRV_add_condEntropyRVReal
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → X} {YZ_n : Ω → Y}
    (hM : AEMeasurable M P) (hYZ : AEMeasurable YZ_n P) :
    InformationTheory.shannonEntropyRVReal M P =
      (InformationTheory.mutualInfoRV M YZ_n P).toReal +
        InformationTheory.condEntropyRVReal M YZ_n P := by
  linarith [InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hM hYZ]

/-- The binary Shannon entropy expressed in bits (divided by $\ln 2$) is at most $1$ bit. -/
theorem binEntropy_div_log_two_le_one (p : ℝ) :
    Real.binEntropy p / Real.log 2 ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two

/-- For any nonzero blocklength $n \ne 0$, the affine Fano error expression $1 + P_e^{(n)} (n R)$
factors as $n \, \epsilon_n$ where $\epsilon_n = \mathrm{fanoEpsilon}\, n\, P_e^{(n)}\, R =
1/n + P_e^{(n)} R$. -/
theorem one_add_mul_eq_mul_fanoEpsilon {n : ℕ} (hn : n ≠ 0) (pe R : ℝ) :
    1 + pe * ((n : ℝ) * R) = (n : ℝ) * fanoEpsilon n pe R := by
  rw [fanoEpsilon_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn']

/-- Base-2 Fano upper bound in terms of `fanoEpsilon`: for a message $M_1$ taking values in
$\mathrm{Fin}\, K$ with $K \ge 2$ and $\log_2 K \le n R_1$, and any decoder $g : Y \to
\mathrm{Fin}\, K$ with error probability $\mathrm{Pr}(g(\tilde{Y}^n) \ne M_1) \le P_e^{(n)}$,
the conditional entropy in bits satisfies
$H(M_1 \mid \tilde{Y}^n) / \ln 2 \le 1 + P_e^{(n)} n R_1 = n \, \epsilon_n$. -/
theorem fano_remainder_le_mul_fanoEpsilon
    {P : Measure Ω} [IsProbabilityMeasure P] {n K : ℕ} (hn : n ≠ 0) (hK : 2 ≤ K)
    {M₁ : Ω → Fin K} {Y_n : Ω → Y} (hM₁ : AEMeasurable M₁ P) (hY : AEMeasurable Y_n P)
    {dec1 : Y → Fin K} (hdec : Measurable dec1) {pe R₁ : ℝ}
    (hR₁ : Real.logb 2 (K : ℝ) ≤ (n : ℝ) * R₁)
    (hpe : P.real {ω | dec1 (Y_n ω) ≠ M₁ ω} ≤ pe) :
    InformationTheory.condEntropyRVReal M₁ Y_n P / Real.log 2 ≤
      (n : ℝ) * fanoEpsilon n pe R₁ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard : 2 ≤ Fintype.card (Fin K) := by simpa using hK
  have hfano := InformationTheory.condEntropyRVReal_sub_log_two_le_mul_error hcard hM₁ hY hdec
  rw [Fintype.card_fin] at hfano
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hlog_mono : Real.log ((K : ℝ) - 1) ≤ Real.log (K : ℝ) :=
    Real.log_le_log hK1_pos (by linarith)
  have hK_ge_one : (1 : ℝ) ≤ (K : ℝ) := by linarith
  have hlogK_nonneg : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK_ge_one
  have herr_nonneg : 0 ≤ P.real {ω | dec1 (Y_n ω) ≠ M₁ ω} := measureReal_nonneg
  have hpe_nonneg : 0 ≤ pe := herr_nonneg.trans hpe
  have hmul1 :
      P.real {ω | dec1 (Y_n ω) ≠ M₁ ω} * Real.log ((K : ℝ) - 1) ≤ pe * Real.log (K : ℝ) :=
    calc
      P.real {ω | dec1 (Y_n ω) ≠ M₁ ω} * Real.log ((K : ℝ) - 1) ≤
          P.real {ω | dec1 (Y_n ω) ≠ M₁ ω} * Real.log (K : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_mono herr_nonneg
      _ ≤ pe * Real.log (K : ℝ) :=
        mul_le_mul_of_nonneg_right hpe hlogK_nonneg
  have hdiv :
      InformationTheory.condEntropyRVReal M₁ Y_n P / Real.log 2 ≤
        1 + pe * Real.logb 2 (K : ℝ) := by
    rw [Real.logb, div_le_iff₀ hlog2]
    have h1 :
        InformationTheory.condEntropyRVReal M₁ Y_n P ≤
          Real.log 2 + pe * Real.log (K : ℝ) := by linarith
    have h2 :
        Real.log 2 + pe * Real.log (K : ℝ) =
          (1 + pe * (Real.log (K : ℝ) / Real.log 2)) * Real.log 2 := by
      field_simp [hlog2.ne']
    linarith
  have hmul2 : pe * Real.logb 2 (K : ℝ) ≤ pe * ((n : ℝ) * R₁) :=
    mul_le_mul_of_nonneg_left hR₁ hpe_nonneg
  have hfactor := one_add_mul_eq_mul_fanoEpsilon hn pe R₁
  linarith

/-- Base-2 Fano upper bound for the side-information conditioned entropy
$H(M_1 \mid \tilde{Y}^n, W^n) / \ln 2 \le n \, \epsilon_n$: since conditioning on $W^n$ cannot
increase conditional entropy, $H(M_1 \mid \tilde{Y}^n, W^n) \le H(M_1 \mid \tilde{Y}^n) \le
n \ln 2 \, \epsilon_n$. -/
theorem condEntropyRVReal_prod_div_log_two_le_mul_fanoEpsilon
    {P : Measure Ω} [IsProbabilityMeasure P] {n K : ℕ} (hn : n ≠ 0) (hK : 2 ≤ K)
    {M₁ : Ω → Fin K} {Y_n : Ω → Y} {W_n : Ω → Z}
    (hM₁ : AEMeasurable M₁ P) (hY : AEMeasurable Y_n P) (hW : AEMeasurable W_n P)
    {dec1 : Y → Fin K} (hdec : Measurable dec1) {pe R₁ : ℝ}
    (hR₁ : Real.logb 2 (K : ℝ) ≤ (n : ℝ) * R₁)
    (hpe : P.real {ω | dec1 (Y_n ω) ≠ M₁ ω} ≤ pe) :
    InformationTheory.condEntropyRVReal M₁ (fun ω ↦ (Y_n ω, W_n ω)) P / Real.log 2 ≤
      (n : ℝ) * fanoEpsilon n pe R₁ := by
  have hswap :
      InformationTheory.condEntropyRVReal M₁ (fun ω ↦ (Y_n ω, W_n ω)) P =
        InformationTheory.condEntropyRVReal M₁ (fun ω ↦ (W_n ω, Y_n ω)) P := by
    change InformationTheory.condEntropyRVReal M₁ (fun ω ↦ (Y_n ω, W_n ω)) P =
      InformationTheory.condEntropyRVReal M₁
        (MeasurableEquiv.prodComm ∘ fun ω ↦ (Y_n ω, W_n ω)) P
    exact (InformationTheory.condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hM₁
      (hY.prodMk hW)).symm
  have hdrop :
      InformationTheory.condEntropyRVReal M₁ (fun ω ↦ (Y_n ω, W_n ω)) P / Real.log 2 ≤
        InformationTheory.condEntropyRVReal M₁ Y_n P / Real.log 2 := by
    rw [hswap]
    exact div_le_div_of_nonneg_right
      (InformationTheory.condEntropyRVReal_prod_right_le hM₁ hW hY)
      (Real.log_pos one_lt_two).le
  exact hdrop.trans (fano_remainder_le_mul_fanoEpsilon hn hK hM₁ hY hdec hR₁ hpe)

/-- Conditional data-processing inequality under post-processing: for any measurable function
$f : Y \to W$, $I(M_1; f(\tilde{Y}^n) \mid W^n) \le I(M_1; \tilde{Y}^n \mid W^n)$. -/
theorem condMutualInfoRVReal_comp_right_le
    {P : Measure Ω} [IsProbabilityMeasure P] {M₁ : Ω → X} {Y_n : Ω → Y} {W_n : Ω → Z}
    (hM₁ : AEMeasurable M₁ P) (hY : AEMeasurable Y_n P) (hW : AEMeasurable W_n P)
    {f : Y → W} (hf : Measurable f) :
    InformationTheory.condMutualInfoRVReal M₁ (f ∘ Y_n) W_n P ≤
      InformationTheory.condMutualInfoRVReal M₁ Y_n W_n P := by
  rw [InformationTheory.condMutualInfoRVReal_eq_cond_sub hM₁ (hf.comp_aemeasurable hY) hW,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub hM₁ hY hW]
  have hcomp :
      (fun ω ↦ ((f ∘ Y_n) ω, W_n ω)) = (Prod.map f id) ∘ fun ω ↦ (Y_n ω, W_n ω) := rfl
  rw [hcomp]
  have hle := InformationTheory.condEntropyRVReal_le_comp_right hM₁ (hY.prodMk hW)
    (hf.prodMap measurable_id)
  linarith

/-- Chain-rule inequality comparing $I(M_1; \tilde{Y}^n \mid W^n)$ and
$I(X^n; \tilde{Y}^n \mid W^n)$:
$I(M_1; \tilde{Y}^n \mid W^n) \le I(X^n; \tilde{Y}^n \mid W^n) +
I(M_1; \tilde{Y}^n \mid X^n, W^n)$. -/
theorem condMutualInfoRVReal_le_add_condMutualInfoRVReal
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M₁ : Ω → X} {X_n : Ω → W} {Y_n : Ω → Y} {W_n : Ω → Z}
    (hM₁ : AEMeasurable M₁ P) (hX : AEMeasurable X_n P)
    (hY : AEMeasurable Y_n P) (hW : AEMeasurable W_n P) :
    InformationTheory.condMutualInfoRVReal M₁ Y_n W_n P ≤
      InformationTheory.condMutualInfoRVReal X_n Y_n W_n P +
        InformationTheory.condMutualInfoRVReal M₁ Y_n (fun ω ↦ (X_n ω, W_n ω)) P := by
  rw [InformationTheory.condMutualInfoRVReal_comm hM₁ hY hW,
    InformationTheory.condMutualInfoRVReal_comm hX hY hW,
    InformationTheory.condMutualInfoRVReal_comm hM₁ hY (hX.prodMk hW),
    InformationTheory.condMutualInfoRVReal_eq_cond_sub hY hM₁ hW,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub hY hX hW,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub hY hM₁ (hX.prodMk hW)]
  let e : (X × (W × Z)) ≃ᵐ (W × (X × Z)) :=
    (MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl Z))).trans
      MeasurableEquiv.prodAssoc
  have heq :
      InformationTheory.condEntropyRVReal Y_n (fun ω ↦ (M₁ ω, (X_n ω, W_n ω))) P =
        InformationTheory.condEntropyRVReal Y_n (fun ω ↦ (X_n ω, (M₁ ω, W_n ω))) P := by
    change InformationTheory.condEntropyRVReal Y_n (fun ω ↦ (M₁ ω, (X_n ω, W_n ω))) P =
      InformationTheory.condEntropyRVReal Y_n (e ∘ fun ω ↦ (M₁ ω, (X_n ω, W_n ω))) P
    exact (InformationTheory.condEntropyRVReal_comp_equiv_right e hY
      (hM₁.prodMk (hX.prodMk hW))).symm
  have hdrop :
      InformationTheory.condEntropyRVReal Y_n (fun ω ↦ (X_n ω, (M₁ ω, W_n ω))) P ≤
        InformationTheory.condEntropyRVReal Y_n (fun ω ↦ (M₁ ω, W_n ω)) P :=
    InformationTheory.condEntropyRVReal_prod_right_le hY hX (hM₁.prodMk hW)
  linarith

/-- Conditional data-processing inequality along the encoding Markov chain
$M_1 \to (X^n, W^n) \to \tilde{Y}^n$: when $X^n = \mathrm{enc}(M_1)$ and the channel output
$\tilde{Y}^n$ is conditionally independent of $M_1$ given $(X^n, W^n)$
($I(M_1; \tilde{Y}^n \mid X^n, W^n) = 0$),
$I(M_1; \tilde{Y}^n \mid W^n) \le I(X^n; \tilde{Y}^n \mid W^n)$. -/
theorem condMutualInfoRVReal_comp_encoder_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M₁ : Ω → X} {Y_n : Ω → Y} {W_n : Ω → Z}
    (hM₁ : AEMeasurable M₁ P) (hY : AEMeasurable Y_n P) (hW : AEMeasurable W_n P)
    {enc : X → W} (henc : Measurable enc)
    (hMarkov :
      InformationTheory.condMutualInfoRVReal M₁ Y_n (fun ω ↦ (enc (M₁ ω), W_n ω)) P = 0) :
    InformationTheory.condMutualInfoRVReal M₁ Y_n W_n P ≤
      InformationTheory.condMutualInfoRVReal (enc ∘ M₁) Y_n W_n P := by
  have hle := condMutualInfoRVReal_le_add_condMutualInfoRVReal hM₁
    (henc.comp_aemeasurable hM₁) hY hW
  change InformationTheory.condMutualInfoRVReal M₁ Y_n W_n P ≤
    InformationTheory.condMutualInfoRVReal (enc ∘ M₁) Y_n W_n P +
      InformationTheory.condMutualInfoRVReal M₁ Y_n (fun ω ↦ (enc (M₁ ω), W_n ω)) P at hle
  linarith

end DiscreteConverseSteps

/-! ### Appendix A Converse Step (f): 2D and 4D Gaussian Maximum Differential Entropy Bounds -/

/-- Covariance matrix $\sigma^2 I_2$ of the 2-dimensional real representation
$(N_i^R, N_i^I) \in \mathbb{R}^2$ of circularly symmetric complex AWGN with per-component variance
$\sigma^2$. -/
def gaussianNoiseCov2D (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional unfolding of `gaussianNoiseCov2D`. -/
theorem gaussianNoiseCov2D_def (σ : ℝ) :
    gaussianNoiseCov2D σ = (σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Zero-mean 2D multivariate Gaussian law $\mathcal{N}(0, \sigma^2 I_2)$ on
`EuclideanSpace ℝ (Fin 2)` representing a single receiver's additive complex Gaussian noise. -/
def gaussianNoiseLaw2D (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian 0 (gaussianNoiseCov2D σ)

/-- Definitional unfolding of `gaussianNoiseLaw2D`. -/
theorem gaussianNoiseLaw2D_def (σ : ℝ) :
    gaussianNoiseLaw2D σ = multivariateGaussian 0 (gaussianNoiseCov2D σ) := by rfl

/-- Covariance matrix $\sigma^2 I_4$ of the 4-dimensional real representation
$(N_i^{(x)R}, N_i^{(x)I}, N_i^{(w)R}, N_i^{(w)I}) \in \mathbb{R}^4$ of the two receivers'
independent circularly symmetric complex AWGN samples. -/
def gaussianNoiseCov4D (σ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (σ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- Definitional unfolding of `gaussianNoiseCov4D`. -/
theorem gaussianNoiseCov4D_def (σ : ℝ) :
    gaussianNoiseCov4D σ = (σ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by rfl

/-- Zero-mean 4D multivariate Gaussian law $\mathcal{N}(0, \sigma^2 I_4)$ on
`EuclideanSpace ℝ (Fin 4)` representing the joint two-receiver additive Gaussian noise. -/
def gaussianNoiseLaw4D (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin 4)) :=
  multivariateGaussian 0 (gaussianNoiseCov4D σ)

/-- Definitional unfolding of `gaussianNoiseLaw4D`. -/
theorem gaussianNoiseLaw4D_def (σ : ℝ) :
    gaussianNoiseLaw4D σ = multivariateGaussian 0 (gaussianNoiseCov4D σ) := by rfl

/-- The determinant of the 2D isotropic noise covariance matrix $\sigma^2 I_2$ is $\sigma^4$. -/
@[simp, grind =]
theorem det_gaussianNoiseCov2D (σ : ℝ) :
    (gaussianNoiseCov2D σ).det = σ ^ 4 := by
  unfold gaussianNoiseCov2D
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  ring

/-- The determinant of the 4D isotropic noise covariance matrix $\sigma^2 I_4$ is $\sigma^8$. -/
@[simp, grind =]
theorem det_gaussianNoiseCov4D (σ : ℝ) :
    (gaussianNoiseCov4D σ).det = σ ^ 8 := by
  unfold gaussianNoiseCov4D
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  ring

/-- The 2D noise covariance matrix $\sigma^2 I_2$ is positive semidefinite for all $\sigma$. -/
theorem posSemidef_gaussianNoiseCov2D (σ : ℝ) :
    (gaussianNoiseCov2D σ).PosSemidef := by
  rw [gaussianNoiseCov2D_def]
  exact Matrix.PosSemidef.one.smul (sq_nonneg σ)

/-- The 4D noise covariance matrix $\sigma^2 I_4$ is positive semidefinite for all $\sigma$. -/
theorem posSemidef_gaussianNoiseCov4D (σ : ℝ) :
    (gaussianNoiseCov4D σ).PosSemidef := by
  rw [gaussianNoiseCov4D_def]
  exact Matrix.PosSemidef.one.smul (sq_nonneg σ)

/-- For $\sigma \ne 0$, the 2D noise covariance matrix $\sigma^2 I_2$ is positive definite. -/
theorem posDef_gaussianNoiseCov2D {σ : ℝ} (hσ : σ ≠ 0) :
    (gaussianNoiseCov2D σ).PosDef := by
  rw [gaussianNoiseCov2D_def]
  exact Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

/-- For $\sigma \ne 0$, the 4D noise covariance matrix $\sigma^2 I_4$ is positive definite. -/
theorem posDef_gaussianNoiseCov4D {σ : ℝ} (hσ : σ ≠ 0) :
    (gaussianNoiseCov4D σ).PosDef := by
  rw [gaussianNoiseCov4D_def]
  exact Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

/-- The covariance matrix of `gaussianNoiseLaw2D σ` is `gaussianNoiseCov2D σ`. -/
@[simp, grind =]
theorem covMatrix_gaussianNoiseLaw2D (σ : ℝ) :
    TauCeti.covMatrix (gaussianNoiseLaw2D σ) = gaussianNoiseCov2D σ := by
  rw [gaussianNoiseLaw2D_def]
  exact TauCeti.Probability.covMatrix_multivariateGaussian 0 (posSemidef_gaussianNoiseCov2D σ)

/-- The covariance matrix of `gaussianNoiseLaw4D σ` is `gaussianNoiseCov4D σ`. -/
@[simp, grind =]
theorem covMatrix_gaussianNoiseLaw4D (σ : ℝ) :
    TauCeti.covMatrix (gaussianNoiseLaw4D σ) = gaussianNoiseCov4D σ := by
  rw [gaussianNoiseLaw4D_def]
  exact TauCeti.Probability.covMatrix_multivariateGaussian 0 (posSemidef_gaussianNoiseCov4D σ)

/-- General $d$-dimensional Gaussian maximum-differential-entropy bound relative to a reference
positive-definite Gaussian law: for any square-integrable probability measure $P$ on
`EuclideanSpace ℝ ι` with positive-definite covariance $S_P$ and any positive-definite
reference covariance $S_N$,
$h(P) \le h(\mathcal{N}(m_N, S_N)) + \frac{1}{2} \ln(\det S_P / \det S_N)$. -/
private lemma multivariateDiffEntropy_le_multivariateGaussian_add_half_log_det_div
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hCov : (TauCeti.covMatrix P).PosDef)
    (m_N : EuclideanSpace ℝ ι) {S_N : Matrix ι ι ℝ} (hN : S_N.PosDef) :
    InformationTheory.multivariateDiffEntropy P ≤
      InformationTheory.multivariateDiffEntropy (multivariateGaussian m_N S_N) +
        ((2⁻¹ * Real.log ((TauCeti.covMatrix P).det / S_N.det) : ℝ) : EReal) := by
  refine (InformationTheory.multivariateDiffEntropy_le_multivariateGaussian_covMatrix
    hP hCov).trans_eq ?_
  rw [InformationTheory.multivariateDiffEntropy_multivariateGaussian (∫ y, y ∂P) hCov,
    InformationTheory.multivariateDiffEntropy_multivariateGaussian m_N hN,
    ← EReal.coe_add, EReal.coe_eq_coe_iff,
    Real.log_div hCov.det_pos.ne' hN.det_pos.ne']
  ring

/-- Real base-2 form of the Gaussian maximum-differential-entropy bound relative to a reference
positive-definite Gaussian law when $h(P) \ne \perp$. -/
private lemma toReal_multivariateDiffEntropy_sub_div_log_two_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hCov : (TauCeti.covMatrix P).PosDef)
    (hbot : InformationTheory.multivariateDiffEntropy P ≠ ⊥)
    (m_N : EuclideanSpace ℝ ι) {S_N : Matrix ι ι ℝ} (hN : S_N.PosDef) :
    ((InformationTheory.multivariateDiffEntropy P).toReal -
        (InformationTheory.multivariateDiffEntropy (multivariateGaussian m_N S_N)).toReal) /
      Real.log 2 ≤
      (1 / 2 : ℝ) * Real.logb 2 ((TauCeti.covMatrix P).det / S_N.det) := by
  have htop : InformationTheory.multivariateDiffEntropy P ≠ ⊤ :=
    InformationTheory.multivariateDiffEntropy_ne_top_of_memLp_two hP
  have hle := multivariateDiffEntropy_le_multivariateGaussian_add_half_log_det_div hP hCov m_N hN
  rw [InformationTheory.multivariateDiffEntropy_multivariateGaussian m_N hN] at hle ⊢
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  rw [EReal.toReal_coe, Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ hlog2]
  have hsub :
      (InformationTheory.multivariateDiffEntropy P).toReal -
        ((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
          2⁻¹ * Real.log S_N.det) ≤
        2⁻¹ * Real.log ((TauCeti.covMatrix P).det / S_N.det) := by linarith
  have heq :
      2⁻¹ * Real.log ((TauCeti.covMatrix P).det / S_N.det) =
        (1 / 2 : ℝ) * (Real.log ((TauCeti.covMatrix P).det / S_N.det) / Real.log 2) *
          Real.log 2 := by
    field_simp [hlog2.ne']
  linarith

/-- **2D Gaussian maximum differential entropy bound**: for any square-integrable probability
measure $P_Y$ on `EuclideanSpace ℝ (Fin 2)` with positive-definite covariance matrix and any noise
parameter $\sigma \ne 0$,
$h(P_Y) \le h(\mathcal{N}(0, \sigma^2 I_2)) + \frac{1}{2} \ln(\det(\mathrm{cov}(P_Y)) /
\det(\sigma^2 I_2))$. -/
theorem multivariateDiffEntropy_le_gaussianNoiseLaw2D_add_half_log_det
    {P_Y : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure P_Y]
    (hP_Y : MemLp id 2 P_Y) (hCov : (TauCeti.covMatrix P_Y).PosDef) {σ : ℝ} (hσ : σ ≠ 0) :
    InformationTheory.multivariateDiffEntropy P_Y ≤
      InformationTheory.multivariateDiffEntropy (gaussianNoiseLaw2D σ) +
        ((2⁻¹ * Real.log ((TauCeti.covMatrix P_Y).det / (gaussianNoiseCov2D σ).det) : ℝ) :
          EReal) := by
  rw [gaussianNoiseLaw2D_def]
  exact multivariateDiffEntropy_le_multivariateGaussian_add_half_log_det_div hP_Y hCov 0
    (posDef_gaussianNoiseCov2D hσ)

/-- **Base-2 2D Gaussian maximum differential entropy difference bound**: for any square-integrable
probability measure $P_Y$ on `EuclideanSpace ℝ (Fin 2)` with positive-definite covariance matrix
and finite differential entropy ($h(P_Y) \ne \perp$), and any $\sigma \ne 0$,
$(h(P_Y) - h(\mathcal{N}(0, \sigma^2 I_2))) / \ln 2 \le
\frac{1}{2} \log_2(\det(\mathrm{cov}(P_Y)) / \det(\sigma^2 I_2))$. -/
theorem toReal_multivariateDiffEntropy_sub_gaussianNoiseLaw2D_div_log_two_le
    {P_Y : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure P_Y]
    (hP_Y : MemLp id 2 P_Y) (hCov : (TauCeti.covMatrix P_Y).PosDef)
    (hbot : InformationTheory.multivariateDiffEntropy P_Y ≠ ⊥) {σ : ℝ} (hσ : σ ≠ 0) :
    ((InformationTheory.multivariateDiffEntropy P_Y).toReal -
        (InformationTheory.multivariateDiffEntropy (gaussianNoiseLaw2D σ)).toReal) /
      Real.log 2 ≤
      (1 / 2 : ℝ) * Real.logb 2 ((TauCeti.covMatrix P_Y).det / (gaussianNoiseCov2D σ).det) := by
  rw [gaussianNoiseLaw2D_def]
  exact toReal_multivariateDiffEntropy_sub_div_log_two_le hP_Y hCov hbot 0
    (posDef_gaussianNoiseCov2D hσ)

/-- **4D Gaussian maximum differential entropy bound**: for any square-integrable probability
measure $P_{YZ}$ on `EuclideanSpace ℝ (Fin 4)` with positive-definite covariance matrix and any
noise parameter $\sigma \ne 0$,
$h(P_{YZ}) \le h(\mathcal{N}(0, \sigma^2 I_4)) + \frac{1}{2} \ln(\det(\mathrm{cov}(P_{YZ})) /
\det(\sigma^2 I_4))$. -/
theorem multivariateDiffEntropy_le_gaussianNoiseLaw4D_add_half_log_det
    {P_YZ : Measure (EuclideanSpace ℝ (Fin 4))} [IsProbabilityMeasure P_YZ]
    (hP_YZ : MemLp id 2 P_YZ) (hCov : (TauCeti.covMatrix P_YZ).PosDef) {σ : ℝ} (hσ : σ ≠ 0) :
    InformationTheory.multivariateDiffEntropy P_YZ ≤
      InformationTheory.multivariateDiffEntropy (gaussianNoiseLaw4D σ) +
        ((2⁻¹ * Real.log ((TauCeti.covMatrix P_YZ).det / (gaussianNoiseCov4D σ).det) : ℝ) :
          EReal) := by
  rw [gaussianNoiseLaw4D_def]
  exact multivariateDiffEntropy_le_multivariateGaussian_add_half_log_det_div hP_YZ hCov 0
    (posDef_gaussianNoiseCov4D hσ)

/-- **Base-2 4D Gaussian maximum differential entropy difference bound**: for any square-integrable
probability measure $P_{YZ}$ on `EuclideanSpace ℝ (Fin 4)` with positive-definite covariance matrix
and finite differential entropy ($h(P_{YZ}) \ne \perp$), and any $\sigma \ne 0$,
$(h(P_{YZ}) - h(\mathcal{N}(0, \sigma^2 I_4))) / \ln 2 \le
\frac{1}{2} \log_2(\det(\mathrm{cov}(P_{YZ})) / \det(\sigma^2 I_4))$. -/
theorem toReal_multivariateDiffEntropy_sub_gaussianNoiseLaw4D_div_log_two_le
    {P_YZ : Measure (EuclideanSpace ℝ (Fin 4))} [IsProbabilityMeasure P_YZ]
    (hP_YZ : MemLp id 2 P_YZ) (hCov : (TauCeti.covMatrix P_YZ).PosDef)
    (hbot : InformationTheory.multivariateDiffEntropy P_YZ ≠ ⊥) {σ : ℝ} (hσ : σ ≠ 0) :
    ((InformationTheory.multivariateDiffEntropy P_YZ).toReal -
        (InformationTheory.multivariateDiffEntropy (gaussianNoiseLaw4D σ)).toReal) /
      Real.log 2 ≤
      (1 / 2 : ℝ) * Real.logb 2 ((TauCeti.covMatrix P_YZ).det / (gaussianNoiseCov4D σ).det) := by
  rw [gaussianNoiseLaw4D_def]
  exact toReal_multivariateDiffEntropy_sub_div_log_two_le hP_YZ hCov hbot 0
    (posDef_gaussianNoiseCov4D hσ)

end

end Papers.arxiv_2105_14964
