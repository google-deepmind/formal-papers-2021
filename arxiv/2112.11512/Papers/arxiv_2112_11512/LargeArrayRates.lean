module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxiong Wang, Mihai-Alin Badiu, Gaojie
   Chen, Justin P. Coon, "Performance Analysis of IOS-Assisted NOMA System with Channel
   Correlation and Phase Errors", arXiv:2112.11512 (v2), https://arxiv.org/abs/2112.11512.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2112_11512.EnvelopeCorrelation
public import Papers.arxiv_2112_11512.RateAnalysis
public import Papers.arxiv_2112_11512.SystemModel
/-!
# Large-Array Rate Approximations, Quantization Gain, and NOMA vs OMA Analysis

Formalization in Lean under standard Lean axioms of the large-array rate approximations, phase
quantization bit gain, von Mises channel-estimation accuracy monotonicity for both users, OMA
large-array rate benchmark, high-SNR NOMA-versus-OMA comparison, and concrete crossover witnesses
of Wang, Badiu, Chen, and Coon (`arXiv:2112.11512v2`).

## Main declarations
* `Papers.arxiv_2112_11512.hardenedGain`, `Papers.arxiv_2112_11512.rateTLargeArray`,
  `Papers.arxiv_2112_11512.rateRLargeArray`,
  `Papers.arxiv_2112_11512.rateRLargeArray_eq_min_postSINR_snr`: deterministic hardened gain
  $\frac{\pi^2}{16} N^2 \epsilon_u^2$ and large-array rate approximations $R_t^+, R_r^+$.
* `Papers.arxiv_2112_11512.quantBitGain`, `Papers.arxiv_2112_11512.quantBitLimitF`,
  `sin_pi_div_two_rpow_pos`, `cos_pi_div_two_rpow_add_one_pos`,
  `Papers.arxiv_2112_11512.tendsto_quantBitGain_div_quantBitLimitF`,
  `Papers.arxiv_2112_11512.hasDerivAt_quantBitLimitF`,
  `Papers.arxiv_2112_11512.strictAntiOn_quantBitLimitF`: one-bit quantization rate gain $R_b$,
  asymptotic limit $f(b)$ with $R_b / f(b) \to 1$, positivity, and negative derivative.
* `Papers.arxiv_2112_11512.strictMonoOn_vonMisesPhaseFactor`,
  `Papers.arxiv_2112_11512.strictMonoOn_rateTLargeArray_vonMises`,
  `Papers.arxiv_2112_11512.monotoneOn_rateRLargeArray_vonMises_t`,
  `Papers.arxiv_2112_11512.monotoneOn_rateRLargeArray_vonMises_r`,
  `Papers.arxiv_2112_11512.strictMonoOn_rateRLargeArray_eps_r_of_le`,
  `Papers.arxiv_2112_11512.strictMonoOn_rateRLargeArray_vonMises_joint`: monotonicity with
  respect to von Mises concentration parameters $\kappa_t, \kappa_r$ for both users $T$ and $R$.
* `Papers.arxiv_2112_11512.omaRateLargeArray`, `Papers.arxiv_2112_11512.sumRateNOMA`,
  `Papers.arxiv_2112_11512.sumRateOMA`, `Papers.arxiv_2112_11512.noma_gt_oma_userT_iff`,
  `Papers.arxiv_2112_11512.tendsto_sumRateNOMA_sub_sumRateOMA`,
  `Papers.arxiv_2112_11512.eventually_section6C_dr6_sumRate_oma_gt_noma`,
  `Papers.arxiv_2112_11512.eventually_section6C_dr15_sumRate_noma_gt_oma`: OMA benchmark rates,
  high-SNR NOMA-vs-OMA comparison, and concrete crossover witnesses at $d_r = 6, 15\,\mathrm{m}$.

## Source correspondence
* `irs.tex`:
  - Section IV-A Eq. (47) & Section IV-B Eq. (48)–(49): `hardenedGain`, `rateTLargeArray`,
    `rateTLargeArray_eq_rateLog2_postSNR_T`, `rateRLargeArray`, `rateRLargeArray_eq_min`,
    `rateRLargeArray_eq_rateRUpperBoundFromGains`, `rateRLargeArray_eq_min_postSINR_snr`.
  - Section IV-B Remark 5 (`\label{remm55}`, Eq. (50)–(54) & line 583): `quantBitGain`,
    `quantBitGain_pos`, `quantBitLimitF`, `tendsto_quantBitGain_div_quantBitLimitF`,
    `quantBitLimitF_pos`, `hasDerivAt_quantBitLimitF`, `strictAntiOn_quantBitLimitF`,
    `strictMonoOn_vonMisesPhaseFactor`, `strictMonoOn_rateTLargeArray_vonMises`,
    `monotoneOn_rateRLargeArray_vonMises_t`, `monotoneOn_rateRLargeArray_vonMises_r`,
    `strictMonoOn_rateRLargeArray_eps_r_of_le`, `strictMonoOn_rateRLargeArray_vonMises_joint`.
  - Section IV-B Corollary 4 (`\label{544a}`, Eq. (55)–(58)): `omaRateLargeArray`,
    `noma_gt_oma_userT_iff`, `eventually_noma_gt_oma_userT`, `tendsto_rateRLargeArray_gamma0`,
    `eventually_oma_gt_noma_userR`, `sumRateNOMA`, `sumRateOMA`,
    `tendsto_sumRateNOMA_sub_sumRateOMA`, `eventually_sumRateOMA_lt_sumRateNOMA`,
    `eventually_sumRateNOMA_lt_sumRateOMA`.
  - Section VI-C (`irs.tex` line 784, Fig. 7 `\label{f_sum}`):
    `section6C_crossover_dr6_oma_better`, `eventually_section6C_dr6_sumRate_oma_gt_noma`,
    `section6C_crossover_dr15_noma_better`, `eventually_section6C_dr15_sumRate_noma_gt_oma`.

## Formalization Notes
None.
-/
public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace Papers.arxiv_2112_11512
/-! ### Deterministic Hardened Gain and Large-Array Rate Approximations (Eq. (47)–(49)) -/

/-- Deterministic channel-hardening gain $\frac{\pi^2}{16} N^2 \epsilon_u^2$ for large $N$. -/
def hardenedGain (N : ℕ) (ε_u : ℝ) : ℝ := (Real.pi ^ 2 / 16) * (N : ℝ) ^ 2 * ε_u ^ 2
/-- Unfolds `hardenedGain`. -/
@[grind =] theorem hardenedGain_def (N : ℕ) (ε_u : ℝ) :
    hardenedGain N ε_u = (Real.pi ^ 2 / 16) * (N : ℝ) ^ 2 * ε_u ^ 2 := by rfl
/-- At $N = 0$, the deterministic hardened gain vanishes. -/
@[simp] theorem hardenedGain_zero_left (ε_u : ℝ) : hardenedGain 0 ε_u = 0 := by
  simp [hardenedGain]
/-- For zero phase-error moment $\epsilon_u = 0$, the deterministic hardened gain vanishes. -/
@[simp] theorem hardenedGain_zero_right (N : ℕ) : hardenedGain N 0 = 0 := by simp [hardenedGain]
/-- The deterministic hardened gain is always nonnegative. -/
theorem hardenedGain_nonneg (N : ℕ) (ε_u : ℝ) : 0 ≤ hardenedGain N ε_u := by
  rw [hardenedGain_def]; positivity
/-- For $N > 0$ and $\epsilon_u \ne 0$, the deterministic hardened gain is strictly positive. -/
theorem hardenedGain_pos {N : ℕ} (hN : 0 < N) {ε_u : ℝ} (hε : ε_u ≠ 0) :
    0 < hardenedGain N ε_u := by
  have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; have : 0 < ε_u ^ 2 := sq_pos_of_ne_zero hε
  rw [hardenedGain_def]; positivity
/-- Large-array channel-hardening rate approximation $R_t^+$ for user $T$:
$R_t^+ = \log_2(1 + \pi^2 N^2 \gamma_0 \epsilon_t^2 q_t^2 \eta_t \alpha^2 / 16)$. -/
def rateTLargeArray (N : ℕ) (gamma_0 q_t eta_t α ε_t : ℝ) : ℝ :=
  Real.logb 2 (1 + Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_t ^ 2 * q_t ^ 2 * eta_t * α ^ 2 / 16)
/-- Unfolds `rateTLargeArray`. -/
@[simp, grind =] theorem rateTLargeArray_def (N : ℕ) (gamma_0 q_t eta_t α ε_t : ℝ) :
    rateTLargeArray N gamma_0 q_t eta_t α ε_t = Real.logb 2
      (1 + Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_t ^ 2 * q_t ^ 2 * eta_t * α ^ 2 / 16) := by rfl
/-- `rateTLargeArray` arises by substituting `hardenedGain N ε_t` for $H_t$ in
`rateLog2 (postSNR_T ...)`. -/
theorem rateTLargeArray_eq_rateLog2_postSNR_T (N : ℕ) (gamma_0 q_t eta_t α ε_t : ℝ) :
    rateTLargeArray N gamma_0 q_t eta_t α ε_t =
      rateLog2 (postSNR_T gamma_0 q_t eta_t α (hardenedGain N ε_t)) := by
  simp only [rateTLargeArray_def, rateLog2_def, postSNR_T_def, hardenedGain_def]; congr 2; ring
/-- Large-array channel-hardening rate approximation $R_r^+$ for user $R$. -/
def rateRLargeArray (N : ℕ) (gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ) : ℝ :=
  if ε_t ^ 2 * eta_t * α ^ 2 < ε_r ^ 2 * eta_r * β ^ 2 then
    Real.logb 2 (1 + q_r ^ 2 /
      (q_t ^ 2 + 16 * (Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_t ^ 2 * eta_t * α ^ 2)⁻¹))
  else
    Real.logb 2 (1 + q_r ^ 2 /
      (q_t ^ 2 + 16 * (Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_r ^ 2 * eta_r * β ^ 2)⁻¹))
/-- Unfolds `rateRLargeArray`. -/
@[grind =] theorem rateRLargeArray_def (N : ℕ) (gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ) :
    rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r =
      if ε_t ^ 2 * eta_t * α ^ 2 < ε_r ^ 2 * eta_r * β ^ 2 then
        Real.logb 2 (1 + q_r ^ 2 /
          (q_t ^ 2 + 16 * (Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_t ^ 2 * eta_t * α ^ 2)⁻¹))
      else
        Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 +
          16 * (Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_r ^ 2 * eta_r * β ^ 2)⁻¹)) := by rfl
private theorem rateRBranch_le_of_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) (q_t q_r : ℝ) :
    Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + 16 * c₁⁻¹)) ≤
      Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + 16 * c₂⁻¹)) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hle; have hinv : c₂⁻¹ ≤ c₁⁻¹ := (inv_le_inv₀ hc₂ hc₁).mpr hle
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg q_r) (by positivity)
    (by linarith : q_t ^ 2 + 16 * c₂⁻¹ ≤ q_t ^ 2 + 16 * c₁⁻¹)
  exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
private theorem rateRBranch_lt_of_lt {c₁ c₂ q_r : ℝ}
    (hc₁ : 0 < c₁) (hlt : c₁ < c₂) (hqr : q_r ≠ 0) (q_t : ℝ) :
    Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + 16 * c₁⁻¹)) <
      Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + 16 * c₂⁻¹)) := by
  have hc₂ : 0 < c₂ := hc₁.trans hlt; have hinv : c₂⁻¹ < c₁⁻¹ := (inv_lt_inv₀ hc₂ hc₁).mpr hlt
  have hdiv := div_lt_div_of_pos_left (sq_pos_of_ne_zero hqr) (by positivity)
    (by linarith : q_t ^ 2 + 16 * c₂⁻¹ < q_t ^ 2 + 16 * c₁⁻¹)
  exact Real.logb_lt_logb one_lt_two (by positivity) (by linarith)
/-- When $N > 0, \gamma_0 > 0, \eta_t > 0, \eta_r > 0, \alpha \ne 0, \beta \ne 0,
\epsilon_t \ne 0, \epsilon_r \ne 0$, `rateRLargeArray` equals the minimum of its two branches. -/
theorem rateRLargeArray_eq_min {N : ℕ} (hN : 0 < N) {gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ}
    (hg0 : 0 < gamma_0) (het : 0 < eta_t) (her : 0 < eta_r)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0) :
    rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r = min
      (Real.logb 2 (1 + q_r ^ 2 /
        (q_t ^ 2 + 16 * (Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_t ^ 2 * eta_t * α ^ 2)⁻¹)))
      (Real.logb 2 (1 + q_r ^ 2 /
        (q_t ^ 2 + 16 * (Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_r ^ 2 * eta_r * β ^ 2)⁻¹))) := by
  have hC : 0 < Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; positivity
  have hAt : 0 < ε_t ^ 2 * eta_t * α ^ 2 := by positivity
  have hAr : 0 < ε_r ^ 2 * eta_r * β ^ 2 := by positivity
  rw [rateRLargeArray_def]; split_ifs with hlt
  · exact (min_eq_left (rateRBranch_le_of_le (by nlinarith) (by nlinarith) q_t q_r)).symm
  · exact (min_eq_right (rateRBranch_le_of_le (by nlinarith) (by nlinarith) q_t q_r)).symm
/-- `rateRLargeArray` coincides with `rateRUpperBoundFromGains` evaluated at the deterministic
hardened effective SNR gains $\gamma_0 \eta_t \alpha^2 H_t^{\mathrm{hard}}$ and
$\gamma_0 \eta_r \beta^2 H_r^{\mathrm{hard}}$. -/
theorem rateRLargeArray_eq_rateRUpperBoundFromGains {N : ℕ} (hN : 0 < N)
    {gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ} (hg0 : 0 < gamma_0) (het : 0 < eta_t)
    (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0) :
    rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r =
      rateRUpperBoundFromGains q_t q_r (gamma_0 * eta_t * α ^ 2 * hardenedGain N ε_t)
        (gamma_0 * eta_r * β ^ 2 * hardenedGain N ε_r) := by
  rw [rateRLargeArray_eq_min hN hg0 het her hα hβ hεt hεr, rateRUpperBoundFromGains_def]
  have hinv (eta coeff ε : ℝ) : (gamma_0 * eta * coeff ^ 2 * hardenedGain N ε)⁻¹ =
      16 * (Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε ^ 2 * eta * coeff ^ 2)⁻¹ := by
    rw [hardenedGain_def,
      show gamma_0 * eta * coeff ^ 2 * ((Real.pi ^ 2 / 16) * (N : ℝ) ^ 2 * ε ^ 2) =
        (Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε ^ 2 * eta * coeff ^ 2) / 16 by ring,
      inv_div, div_eq_mul_inv]
  rw [hinv eta_t α ε_t, hinv eta_r β ε_r]
/-- `rateRLargeArray` arises directly by substituting `hardenedGain N ε_t` and
`hardenedGain N ε_r` for $H_t$ and $H_r$ in `postSINR_TtoR_snr` and `postSINR_R_snr`. -/
theorem rateRLargeArray_eq_min_postSINR_snr {N : ℕ} (hN : 0 < N)
    {gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ} (hg0 : 0 < gamma_0) (het : 0 < eta_t)
    (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0) :
    rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r =
      min (rateLog2 (postSINR_TtoR_snr gamma_0 q_t q_r eta_t α (hardenedGain N ε_t)))
          (rateLog2 (postSINR_R_snr gamma_0 q_t q_r eta_r β (hardenedGain N ε_r))) := by
  rw [rateRLargeArray_eq_rateRUpperBoundFromGains hN hg0 het her hα hβ hεt hεr,
    rateRUpperBoundFromGains_def]
  have hHt_ne : gamma_0 * eta_t * α ^ 2 * hardenedGain N ε_t ≠ 0 :=
    (mul_pos (mul_pos (mul_pos hg0 het) (sq_pos_of_ne_zero hα)) (hardenedGain_pos hN hεt)).ne'
  have hHr_ne : gamma_0 * eta_r * β ^ 2 * hardenedGain N ε_r ≠ 0 :=
    (mul_pos (mul_pos (mul_pos hg0 her) (sq_pos_of_ne_zero hβ)) (hardenedGain_pos hN hεr)).ne'
  rw [rateLog2_def, rateLog2_def, postSINR_TtoR_snr_eq_div_add_inv hHt_ne,
    postSINR_R_snr_eq_div_add_inv hHr_ne]

/-! ### Phase Quantization Bit Gain and Channel Estimation Monotonicity (Remark 5) -/

/-- User $T$ rate improvement $R_b$ brought by adding one bit to the phase quantizer. -/
def quantBitGain (N : ℕ) (gamma_0 q_t eta_t α b : ℝ) : ℝ :=
  Real.logb 2
    ((16 + Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 *
        quantizationPhaseFactor (b + 1) ^ 2 * q_t ^ 2 * eta_t * α ^ 2) /
     (16 + Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 *
        quantizationPhaseFactor b ^ 2 * q_t ^ 2 * eta_t * α ^ 2))
/-- Unfolds `quantBitGain`. -/
@[simp, grind =] theorem quantBitGain_def (N : ℕ) (gamma_0 q_t eta_t α b : ℝ) :
    quantBitGain N gamma_0 q_t eta_t α b = Real.logb 2
      ((16 + Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 *
          quantizationPhaseFactor (b + 1) ^ 2 * q_t ^ 2 * eta_t * α ^ 2) /
       (16 + Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 *
          quantizationPhaseFactor b ^ 2 * q_t ^ 2 * eta_t * α ^ 2)) := by rfl
/-- `quantBitGain` equals the difference $R_t^+(b + 1) - R_t^+(b)$ between the $(b+1)$-bit and
$b$-bit large-array rates of user $T$. -/
theorem quantBitGain_eq_sub_rateTLargeArray (N : ℕ) {gamma_0 q_t eta_t α : ℝ}
    (hg0 : 0 ≤ gamma_0) (het : 0 ≤ eta_t) (b : ℝ) :
    quantBitGain N gamma_0 q_t eta_t α b =
      rateTLargeArray N gamma_0 q_t eta_t α (quantizationPhaseFactor (b + 1)) -
        rateTLargeArray N gamma_0 q_t eta_t α (quantizationPhaseFactor b) := by
  simp only [quantBitGain_def, rateTLargeArray_def]
  set A₁ := Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 *
    quantizationPhaseFactor (b + 1) ^ 2 * q_t ^ 2 * eta_t * α ^ 2
  set A₀ := Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 *
    quantizationPhaseFactor b ^ 2 * q_t ^ 2 * eta_t * α ^ 2
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hratio : (16 + A₁) / (16 + A₀) = (1 + A₁ / 16) / (1 + A₀ / 16) := by
    have : 16 + A₀ ≠ 0 := by linarith
    have : 1 + A₀ / 16 ≠ 0 := by linarith
    field_simp
  rw [hratio, Real.logb_div (by linarith) (by linarith)]
/-- Asymptotic one-bit quantization rate gain limit
$f(b) = \log_2\left(\frac{4 \sin^2(\pi / 2^{b+1})}{\sin^2(\pi / 2^b)}\right)$. -/
def quantBitLimitF (b : ℝ) : ℝ :=
  Real.logb 2 (4 * Real.sin (Real.pi / (2 : ℝ) ^ (b + 1)) ^ 2 /
    Real.sin (Real.pi / (2 : ℝ) ^ b) ^ 2)
/-- Unfolds `quantBitLimitF`. -/
@[simp, grind =] theorem quantBitLimitF_def (b : ℝ) :
    quantBitLimitF b = Real.logb 2 (4 * Real.sin (Real.pi / (2 : ℝ) ^ (b + 1)) ^ 2 /
      Real.sin (Real.pi / (2 : ℝ) ^ b) ^ 2) := by rfl
/-- For $b > 0$, $\sin(\pi / 2^b) > 0$. -/
theorem sin_pi_div_two_rpow_pos {b : ℝ} (hb : 0 < b) : 0 < Real.sin (Real.pi / (2 : ℝ) ^ b) :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos b))
    (div_lt_self Real.pi_pos (Real.one_lt_rpow one_lt_two hb))
/-- For $b > 0$, $\cos(\pi / 2^{b+1}) > 0$. -/
theorem cos_pi_div_two_rpow_add_one_pos {b : ℝ} (hb : 0 < b) :
    0 < Real.cos (Real.pi / (2 : ℝ) ^ (b + 1)) := by
  have h2b : 2 < (2 : ℝ) ^ (b + 1) := by
    rw [Real.rpow_add_one two_ne_zero]; linarith [Real.one_lt_rpow one_lt_two hb]
  have hpos : -(Real.pi / 2) < Real.pi / (2 : ℝ) ^ (b + 1) := by
    have := div_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos (b + 1)); linarith [Real.pi_pos]
  exact Real.cos_pos_of_mem_Ioo ⟨hpos, div_lt_div_of_pos_left Real.pi_pos two_pos h2b⟩
/-- Ratio of squared quantization phase factors:
$\frac{\epsilon_{b+1}^2}{\epsilon_b^2} = \frac{4 \sin^2(\pi / 2^{b+1})}{\sin^2(\pi / 2^b)}$. -/
theorem quantizationPhaseFactor_sq_div (b : ℝ) :
    quantizationPhaseFactor (b + 1) ^ 2 / quantizationPhaseFactor b ^ 2 =
      4 * Real.sin (Real.pi / (2 : ℝ) ^ (b + 1)) ^ 2 / Real.sin (Real.pi / (2 : ℝ) ^ b) ^ 2 := by
  simp only [quantizationPhaseFactor_def, Real.rpow_add_one two_ne_zero]
  have : (2 : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos two_pos b).ne'
  have : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp; ring
/-- Simplified cosine form of the quantization bit gain limit:
for $b > 0$, $f(b) = -2 \log_2\left(\cos\left(\frac{\pi}{2^{b+1}}\right)\right)$. -/
theorem quantBitLimitF_eq_neg_two_mul_logb_cos {b : ℝ} (hb : 0 < b) :
    quantBitLimitF b = -2 * Real.logb 2 (Real.cos (Real.pi / (2 : ℝ) ^ (b + 1))) := by
  set θ := Real.pi / (2 : ℝ) ^ (b + 1)
  have hsin_θ : 0 < Real.sin θ := sin_pi_div_two_rpow_pos (by linarith)
  have hcos_θ : 0 < Real.cos θ := cos_pi_div_two_rpow_add_one_pos hb
  have h2θ : Real.pi / (2 : ℝ) ^ b = 2 * θ := by
    dsimp [θ]; rw [Real.rpow_add_one two_ne_zero]
    have : (2 : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos two_pos b).ne'; field_simp
  have hratio :
      4 * Real.sin θ ^ 2 / Real.sin (Real.pi / (2 : ℝ) ^ b) ^ 2 = (Real.cos θ ^ 2)⁻¹ := by
    rw [h2θ, Real.sin_two_mul]
    have : Real.sin θ ≠ 0 := hsin_θ.ne'; have : Real.cos θ ≠ 0 := hcos_θ.ne'; field_simp; ring
  rw [quantBitLimitF_def]
  change Real.logb 2 (4 * Real.sin θ ^ 2 / Real.sin (Real.pi / (2 : ℝ) ^ b) ^ 2) =
    -2 * Real.logb 2 (Real.cos θ)
  rw [hratio, Real.logb_inv]; simp only [Real.logb, Real.log_pow, Nat.cast_ofNat]; ring
/-- The asymptotic one-bit quantization rate gain $f(b)$ is strictly positive for all $b > 0$. -/
theorem quantBitLimitF_pos {b : ℝ} (hb : 0 < b) : 0 < quantBitLimitF b := by
  rw [quantBitLimitF_eq_neg_two_mul_logb_cos hb]
  set θ := Real.pi / (2 : ℝ) ^ (b + 1)
  have hcos_pos : 0 < Real.cos θ := cos_pi_div_two_rpow_add_one_pos hb
  have hsin_pos : 0 < Real.sin θ := sin_pi_div_two_rpow_pos (by linarith)
  have hcos_lt1 : Real.cos θ < 1 := by
    have : Real.cos θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin_pos]
    nlinarith [hcos_pos]
  linarith [Real.logb_neg one_lt_two hcos_pos hcos_lt1]
private theorem quantizationPhaseFactor_pos_of_pos {b : ℝ} (hb : 0 < b) :
    0 < quantizationPhaseFactor b := by
  rw [quantizationPhaseFactor_def]
  have := sin_pi_div_two_rpow_pos hb; have := Real.rpow_pos_of_pos two_pos b; positivity
private theorem quantizationPhaseFactor_sq_lt_succ {b : ℝ} (hb : 0 < b) :
    quantizationPhaseFactor b ^ 2 < quantizationPhaseFactor (b + 1) ^ 2 := by
  have hpos := quantBitLimitF_pos hb
  rw [quantBitLimitF_def, ← quantizationPhaseFactor_sq_div] at hpos
  have hεb := quantizationPhaseFactor_pos_of_pos hb
  have hεb1 := quantizationPhaseFactor_pos_of_pos (by linarith : 0 < b + 1)
  exact (one_lt_div (sq_pos_of_pos hεb)).mp
    ((Real.logb_pos_iff one_lt_two (by positivity)).mp hpos)
/-- For every finite $N > 0$ and $b > 0$, adding one bit of phase quantization strictly improves
user $T$'s large-array rate ($R_b > 0$). -/
theorem quantBitGain_pos {N : ℕ} (hN : 0 < N) {gamma_0 q_t eta_t α b : ℝ}
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hb : 0 < b) :
    0 < quantBitGain N gamma_0 q_t eta_t α b := by
  rw [quantBitGain_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc : 0 < Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * q_t ^ 2 * eta_t * α ^ 2 := by positivity
  have hsq := quantizationPhaseFactor_sq_lt_succ hb
  have hden : 0 < 16 + Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 *
      quantizationPhaseFactor b ^ 2 * q_t ^ 2 * eta_t * α ^ 2 := by positivity
  exact Real.logb_pos one_lt_two ((one_lt_div hden).mpr (by nlinarith))
/-- As $N \to \infty$, the one-bit quantization rate gain $R_b(N)$ converges to $f(b)$. -/
theorem tendsto_quantBitGain {gamma_0 q_t eta_t α b : ℝ}
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ quantBitGain N gamma_0 q_t eta_t α b)
      atTop (nhds (quantBitLimitF b)) := by
  have hεb := quantizationPhaseFactor_pos_of_pos hb
  have hεb1 := quantizationPhaseFactor_pos_of_pos (by linarith : 0 < b + 1)
  set c₁ := Real.pi ^ 2 * gamma_0 * quantizationPhaseFactor (b + 1) ^ 2 * q_t ^ 2 * eta_t * α ^ 2
  set c₀ := Real.pi ^ 2 * gamma_0 * quantizationPhaseFactor b ^ 2 * q_t ^ 2 * eta_t * α ^ 2
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hratio_eq : c₁ / c₀ = 4 * Real.sin (Real.pi / (2 : ℝ) ^ (b + 1)) ^ 2 /
      Real.sin (Real.pi / (2 : ℝ) ^ b) ^ 2 := by
    rw [← quantizationPhaseFactor_sq_div b]; dsimp [c₁, c₀]
    have : q_t ^ 2 ≠ 0 := pow_ne_zero 2 hqt; have : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
    have : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'; field_simp
  have hinv_nat : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun N : ℕ ↦ 16 * ((N : ℝ) ^ 2)⁻¹) atTop (nhds 0) := by
    simpa [inv_pow] using (hinv_nat.pow 2).const_mul (16 : ℝ)
  have hfrac : Tendsto
      (fun N : ℕ ↦ (16 * ((N : ℝ) ^ 2)⁻¹ + c₁) / (16 * ((N : ℝ) ^ 2)⁻¹ + c₀))
      atTop (nhds (c₁ / c₀)) := by
    have hnum := hinv2.add (tendsto_const_nhds (x := c₁))
    have hden := hinv2.add (tendsto_const_nhds (x := c₀))
    rw [zero_add] at hnum hden; exact hnum.div hden hc₀.ne'
  have hlog : Tendsto
      (fun N : ℕ ↦ Real.logb 2 ((16 * ((N : ℝ) ^ 2)⁻¹ + c₁) / (16 * ((N : ℝ) ^ 2)⁻¹ + c₀)))
      atTop (nhds (quantBitLimitF b)) := by
    rw [quantBitLimitF_def, ← hratio_eq]
    exact ((Real.continuousAt_log (div_pos hc₁ hc₀).ne').tendsto.comp hfrac).div_const
      (Real.log 2)
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN_ne : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
  dsimp [quantBitGain]; congr 1; dsimp [c₁, c₀]; field_simp
/-- Asymptotic equivalence $R_b(N) \sim f(b)$ as $N \to \infty$, expressed via the ratio limit
$\lim_{N \to \infty} R_b(N) / f(b) = 1$ for $b > 0$. -/
theorem tendsto_quantBitGain_div_quantBitLimitF {gamma_0 q_t eta_t α b : ℝ}
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ quantBitGain N gamma_0 q_t eta_t α b / quantBitLimitF b)
      atTop (nhds 1) := by
  have h := (tendsto_quantBitGain hg0 hqt het hα hb).div_const (quantBitLimitF b)
  rwa [div_self (quantBitLimitF_pos hb).ne'] at h
/-- Exact derivative of the asymptotic quantization rate gain limit $f(b)$ for $b > 0$:
$f'(b) = -\frac{\pi}{2^b} \tan\left(\frac{\pi}{2^{b+1}}\right)$. -/
theorem hasDerivAt_quantBitLimitF {b : ℝ} (hb : 0 < b) :
    HasDerivAt quantBitLimitF
      (-(Real.pi / (2 : ℝ) ^ b) * Real.tan (Real.pi / (2 : ℝ) ^ (b + 1))) b := by
  have hθ : HasDerivAt (fun x : ℝ ↦ Real.pi / (2 : ℝ) ^ (x + 1))
      (-(Real.pi * Real.log 2) / (2 : ℝ) ^ (b + 1)) b := by
    have h2 := ((hasDerivAt_id b).add_const 1).const_rpow two_pos
    have h2_ne : (2 : ℝ) ^ (b + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos (b + 1)).ne'
    refine ((hasDerivAt_const b Real.pi).div h2 h2_ne).congr_deriv ?_
    dsimp only [id]; field_simp; ring
  set θ := Real.pi / (2 : ℝ) ^ (b + 1)
  have hcos_pos : 0 < Real.cos θ := cos_pi_div_two_rpow_add_one_pos hb
  have hcos := (Real.hasDerivAt_cos θ).comp b hθ
  have hlog : HasDerivAt
      (fun x : ℝ ↦ -2 * (Real.log (Real.cos (Real.pi / (2 : ℝ) ^ (x + 1))) / Real.log 2))
      (-(Real.pi / (2 : ℝ) ^ b) * Real.tan θ) b := by
    refine (((hcos.log hcos_pos.ne').div_const (Real.log 2)).const_mul (-2 : ℝ)).congr_deriv ?_
    change -2 * (-Real.sin θ * (-(Real.pi * Real.log 2) / (2 : ℝ) ^ (b + 1)) /
      Real.cos θ / Real.log 2) = -(Real.pi / (2 : ℝ) ^ b) * Real.tan θ
    rw [Real.tan_eq_sin_div_cos, Real.rpow_add_one two_ne_zero]
    have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have : Real.cos θ ≠ 0 := hcos_pos.ne'
    have : (2 : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos two_pos b).ne'; field_simp
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hb] with x hx
  exact quantBitLimitF_eq_neg_two_mul_logb_cos hx
/-- Closed-form derivative $f'(b) = -\frac{\pi}{2^b}\tan(\frac{\pi}{2^{b+1}})$ for $b > 0$. -/
theorem deriv_quantBitLimitF {b : ℝ} (hb : 0 < b) :
    deriv quantBitLimitF b = -(Real.pi / (2 : ℝ) ^ b) * Real.tan (Real.pi / (2 : ℝ) ^ (b + 1)) :=
  (hasDerivAt_quantBitLimitF hb).deriv
/-- The derivative $f'(b)$ is strictly negative for all $b > 0$. -/
theorem deriv_quantBitLimitF_neg {b : ℝ} (hb : 0 < b) : deriv quantBitLimitF b < 0 := by
  rw [deriv_quantBitLimitF hb, Real.tan_eq_sin_div_cos]
  have hsin : 0 < Real.sin (Real.pi / (2 : ℝ) ^ (b + 1)) := sin_pi_div_two_rpow_pos (by linarith)
  have hcos : 0 < Real.cos (Real.pi / (2 : ℝ) ^ (b + 1)) := cos_pi_div_two_rpow_add_one_pos hb
  have h2b : 0 < Real.pi / (2 : ℝ) ^ b := div_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos b)
  nlinarith [div_pos hsin hcos]
/-- The asymptotic quantization rate gain $f(b)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_quantBitLimitF : StrictAntiOn quantBitLimitF (Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (fun b (hb : 0 < b) ↦ (hasDerivAt_quantBitLimitF hb).continuousAt.continuousWithinAt)
    (fun b hb ↦ (hasDerivAt_quantBitLimitF (by rwa [interior_Ioi] at hb)).hasDerivWithinAt)
    (fun b hb ↦ ?_)
  have hb' : 0 < b := by rwa [interior_Ioi] at hb
  rw [← deriv_quantBitLimitF hb']; exact deriv_quantBitLimitF_neg hb'
/-- The von Mises phase-error factor $\epsilon_u(\kappa) = I_1(\kappa) / I_0(\kappa)$ is strictly
increasing on $[0, \infty)$. -/
theorem strictMonoOn_vonMisesPhaseFactor : StrictMonoOn vonMisesPhaseFactor (Ici 0) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  rw [vonMisesPhaseFactor_eq_besselIRatio hκ₁, vonMisesPhaseFactor_eq_besselIRatio hκ₂]
  exact Real.strictMono_besselIRatio (by norm_num : (-1 / 2 : ℝ) ≤ 0) hlt
/-- For $\kappa > 0$, the von Mises phase factor $\epsilon_u(\kappa)$ is strictly positive. -/
theorem vonMisesPhaseFactor_pos {κ : ℝ} (hκ : 0 < κ) : 0 < vonMisesPhaseFactor κ := by
  have h := strictMonoOn_vonMisesPhaseFactor (le_rfl : (0 : ℝ) ∈ Ici 0) hκ.le hκ
  rwa [vonMisesPhaseFactor_zero] at h
/-- For $N > 0, \gamma_0 > 0, q_t \ne 0, \eta_t > 0, \alpha \ne 0$, user $T$'s large-array rate
$R_t^+$ is strictly increasing in the phase-error factor $\epsilon_t \in [0, \infty)$. -/
theorem strictMonoOn_rateTLargeArray_eps {N : ℕ} (hN : 0 < N)
    {gamma_0 q_t eta_t α : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) :
    StrictMonoOn (fun ε_t : ℝ ↦ rateTLargeArray N gamma_0 q_t eta_t α ε_t) (Ici 0) := by
  intro ε₁ hε₁ ε₂ _ hlt; simp only [rateTLargeArray_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc : 0 < Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * q_t ^ 2 * eta_t * α ^ 2 / 16 := by
    positivity
  have hsq : ε₁ ^ 2 < ε₂ ^ 2 := pow_lt_pow_left₀ hlt hε₁ two_ne_zero
  exact Real.logb_lt_logb one_lt_two (by positivity) (by nlinarith)
/-- Increasing the von Mises concentration parameter $\kappa_t \ge 0$ strictly increases
user $T$'s large-array rate $R_t^+$. -/
theorem strictMonoOn_rateTLargeArray_vonMises {N : ℕ} (hN : 0 < N)
    {gamma_0 q_t eta_t α : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) :
    StrictMonoOn
      (fun κ_t : ℝ ↦ rateTLargeArray N gamma_0 q_t eta_t α (vonMisesPhaseFactor κ_t)) (Ici 0) :=
  fun _ hκ₁ _ hκ₂ hlt ↦ strictMonoOn_rateTLargeArray_eps hN hg0 hqt het hα
    (vonMisesPhaseFactor_mem_Ico hκ₁).1 (vonMisesPhaseFactor_mem_Ico hκ₂).1
    (strictMonoOn_vonMisesPhaseFactor hκ₁ hκ₂ hlt)
private theorem monotoneOn_rateRBranch {N : ℕ} (hN : 0 < N) {gamma_0 eta coeff : ℝ}
    (hg0 : 0 < gamma_0) (heta : 0 < eta) (hc : coeff ≠ 0) (q_t q_r : ℝ) :
    MonotoneOn (fun ε : ℝ ↦ Real.logb 2 (1 + q_r ^ 2 /
      (q_t ^ 2 + 16 * (Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε ^ 2 * eta * coeff ^ 2)⁻¹)))
      (Ioi 0) := by
  intro ε₁ (hε₁ : 0 < ε₁) ε₂ (_ : 0 < ε₂) hle
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc_pos : 0 < Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * eta * coeff ^ 2 := by positivity
  have hsq : ε₁ ^ 2 ≤ ε₂ ^ 2 := pow_le_pow_left₀ hε₁.le hle 2
  exact rateRBranch_le_of_le (by positivity) (by nlinarith) q_t q_r
private theorem strictMonoOn_rateRBranch {N : ℕ} (hN : 0 < N) {gamma_0 q_r eta coeff : ℝ}
    (hg0 : 0 < gamma_0) (hqr : q_r ≠ 0) (heta : 0 < eta) (hc : coeff ≠ 0) (q_t : ℝ) :
    StrictMonoOn (fun ε : ℝ ↦ Real.logb 2 (1 + q_r ^ 2 /
      (q_t ^ 2 + 16 * (Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε ^ 2 * eta * coeff ^ 2)⁻¹)))
      (Ioi 0) := by
  intro ε₁ (hε₁ : 0 < ε₁) ε₂ (_ : 0 < ε₂) hlt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc_pos : 0 < Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * eta * coeff ^ 2 := by positivity
  have hsq : ε₁ ^ 2 < ε₂ ^ 2 := pow_lt_pow_left₀ hlt hε₁.le two_ne_zero
  exact rateRBranch_lt_of_lt (by positivity) (by nlinarith) hqr q_t
/-- User $R$'s large-array rate $R_r^+$ is nondecreasing in $\epsilon_t \in (0, \infty)$. -/
theorem monotoneOn_rateRLargeArray_eps_t {N : ℕ} (hN : 0 < N)
    {gamma_0 q_t q_r eta_t eta_r α β ε_r : ℝ} (hg0 : 0 < gamma_0) (het : 0 < eta_t)
    (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεr : ε_r ≠ 0) :
    MonotoneOn
      (fun ε_t : ℝ ↦ rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r) (Ioi 0) := by
  intro ε₁ (hε₁ : 0 < ε₁) ε₂ (hε₂ : 0 < ε₂) hle; dsimp only
  rw [rateRLargeArray_eq_min hN hg0 het her hα hβ hε₁.ne' hεr,
    rateRLargeArray_eq_min hN hg0 het her hα hβ hε₂.ne' hεr]
  exact min_le_min_right _ (monotoneOn_rateRBranch hN hg0 het hα q_t q_r hε₁ hε₂ hle)
/-- User $R$'s large-array rate $R_r^+$ is nondecreasing in $\epsilon_r \in (0, \infty)$. -/
theorem monotoneOn_rateRLargeArray_eps_r {N : ℕ} (hN : 0 < N)
    {gamma_0 q_t q_r eta_t eta_r α β ε_t : ℝ} (hg0 : 0 < gamma_0) (het : 0 < eta_t)
    (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεt : ε_t ≠ 0) :
    MonotoneOn
      (fun ε_r : ℝ ↦ rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r) (Ioi 0) := by
  intro ε₁ (hε₁ : 0 < ε₁) ε₂ (hε₂ : 0 < ε₂) hle; dsimp only
  rw [rateRLargeArray_eq_min hN hg0 het her hα hβ hεt hε₁.ne',
    rateRLargeArray_eq_min hN hg0 het her hα hβ hεt hε₂.ne']
  exact min_le_min_left _ (monotoneOn_rateRBranch hN hg0 her hβ q_t q_r hε₁ hε₂ hle)
/-- User $R$'s large-array rate $R_r^+$ is nondecreasing in user $T$'s von Mises concentration
parameter $\kappa_t \in (0, \infty)$. -/
theorem monotoneOn_rateRLargeArray_vonMises_t {N : ℕ} (hN : 0 < N)
    {gamma_0 q_t q_r eta_t eta_r α β ε_r : ℝ} (hg0 : 0 < gamma_0) (het : 0 < eta_t)
    (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεr : ε_r ≠ 0) :
    MonotoneOn (fun κ_t : ℝ ↦
      rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β (vonMisesPhaseFactor κ_t) ε_r) (Ioi 0) :=
  fun _ (hκ₁ : 0 < _) _ (hκ₂ : 0 < _) hle ↦
    monotoneOn_rateRLargeArray_eps_t hN hg0 het her hα hβ hεr
      (vonMisesPhaseFactor_pos hκ₁) (vonMisesPhaseFactor_pos hκ₂)
      (strictMonoOn_vonMisesPhaseFactor.monotoneOn hκ₁.le hκ₂.le hle)
/-- User $R$'s large-array rate $R_r^+$ is nondecreasing in user $R$'s von Mises concentration
parameter $\kappa_r \in (0, \infty)$. -/
theorem monotoneOn_rateRLargeArray_vonMises_r {N : ℕ} (hN : 0 < N)
    {gamma_0 q_t q_r eta_t eta_r α β ε_t : ℝ} (hg0 : 0 < gamma_0) (het : 0 < eta_t)
    (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεt : ε_t ≠ 0) :
    MonotoneOn (fun κ_r : ℝ ↦
      rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t (vonMisesPhaseFactor κ_r)) (Ioi 0) :=
  fun _ (hκ₁ : 0 < _) _ (hκ₂ : 0 < _) hle ↦
    monotoneOn_rateRLargeArray_eps_r hN hg0 het her hα hβ hεt
      (vonMisesPhaseFactor_pos hκ₁) (vonMisesPhaseFactor_pos hκ₂)
      (strictMonoOn_vonMisesPhaseFactor.monotoneOn hκ₁.le hκ₂.le hle)
/-- When user $R$'s direct reflecting link is the active bottleneck
($\epsilon_r^2 \eta_r \beta^2 \le \epsilon_t^2 \eta_t \alpha^2$), $R_r^+$ is strictly increasing
in $\epsilon_r > 0$ whenever $q_r \ne 0$. -/
theorem strictMonoOn_rateRLargeArray_eps_r_of_le {N : ℕ} (hN : 0 < N)
    {gamma_0 q_t q_r eta_t eta_r α β ε_t : ℝ}
    (hg0 : 0 < gamma_0) (hqr : q_r ≠ 0) (her : 0 < eta_r) (hβ : β ≠ 0) :
    StrictMonoOn (fun ε_r : ℝ ↦ rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r)
      {ε_r ∈ Ioi 0 | ε_r ^ 2 * eta_r * β ^ 2 ≤ ε_t ^ 2 * eta_t * α ^ 2} := by
  intro ε₁ ⟨hε₁, hle₁⟩ ε₂ ⟨hε₂, hle₂⟩ hlt; dsimp only
  rw [rateRLargeArray_def, rateRLargeArray_def,
    ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr hle₁) h).elim,
    ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr hle₂) h).elim]
  exact strictMonoOn_rateRBranch hN hg0 hqr her hβ q_t hε₁ hε₂ hlt
private theorem strictMonoOn_rateRLargeArray_eps_joint {N : ℕ} (hN : 0 < N)
    {gamma_0 q_t q_r eta_t eta_r α β : ℝ} (hg0 : 0 < gamma_0) (hqr : q_r ≠ 0) (het : 0 < eta_t)
    (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) :
    StrictMonoOn
      (fun ε : ℝ ↦ rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε ε) (Ioi 0) := by
  intro ε₁ (hε₁ : 0 < ε₁) ε₂ (hε₂ : 0 < ε₂) hlt; dsimp only
  rw [rateRLargeArray_eq_min hN hg0 het her hα hβ hε₁.ne' hε₁.ne',
    rateRLargeArray_eq_min hN hg0 het her hα hβ hε₂.ne' hε₂.ne']
  exact lt_min
    ((min_le_left _ _).trans_lt (strictMonoOn_rateRBranch hN hg0 hqr het hα q_t hε₁ hε₂ hlt))
    ((min_le_right _ _).trans_lt (strictMonoOn_rateRBranch hN hg0 hqr her hβ q_t hε₁ hε₂ hlt))
/-- When both users share a common von Mises concentration parameter $\kappa \in (0, \infty)$ and
$q_r \ne 0$, user $R$'s large-array rate $R_r^+$ is strictly increasing in $\kappa$. -/
theorem strictMonoOn_rateRLargeArray_vonMises_joint {N : ℕ} (hN : 0 < N)
    {gamma_0 q_t q_r eta_t eta_r α β : ℝ} (hg0 : 0 < gamma_0) (hqr : q_r ≠ 0) (het : 0 < eta_t)
    (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) :
    StrictMonoOn (fun κ : ℝ ↦ rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β
      (vonMisesPhaseFactor κ) (vonMisesPhaseFactor κ)) (Ioi 0) :=
  fun _ (hκ₁ : 0 < _) _ (hκ₂ : 0 < _) hlt ↦
    strictMonoOn_rateRLargeArray_eps_joint hN hg0 hqr het her hα hβ
      (vonMisesPhaseFactor_pos hκ₁) (vonMisesPhaseFactor_pos hκ₂)
      (strictMonoOn_vonMisesPhaseFactor hκ₁.le hκ₂.le hlt)

/-! ### OMA Large-Array Benchmark and High-SNR NOMA vs OMA Comparison (Corollary 4) -/

/-- Large-array channel-hardening rate approximation $\tilde{R}_u^+$ in the OMA scheme:
$\tilde{R}_u^+ = \frac{1}{2}\log_2(1 + \pi^2 N^2 \gamma_0 \epsilon_u^2 \eta_u / 16)$. -/
def omaRateLargeArray (N : ℕ) (gamma_0 eta_u ε_u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_u ^ 2 * eta_u / 16)
/-- Unfolds `omaRateLargeArray`. -/
@[simp, grind =] theorem omaRateLargeArray_def (N : ℕ) (gamma_0 eta_u ε_u : ℝ) :
    omaRateLargeArray N gamma_0 eta_u ε_u = (1 / 2 : ℝ) *
      Real.logb 2 (1 + Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_u ^ 2 * eta_u / 16) := by rfl
/-- `omaRateLargeArray` arises by substituting `hardenedGain N ε_u` for $H_u$ in
$\frac{1}{2}\log_2(1 + \tilde{\gamma}_u)$. -/
theorem omaRateLargeArray_eq_half_rateLog2_omaSNR (N : ℕ) (gamma_0 eta_u ε_u : ℝ) :
    omaRateLargeArray N gamma_0 eta_u ε_u =
      (1 / 2 : ℝ) * rateLog2 (omaSNR gamma_0 eta_u (hardenedGain N ε_u)) := by
  simp only [omaRateLargeArray_def, rateLog2_def, omaSNR_def, hardenedGain_def]; congr 3; ring
/-- For $N > 0, \gamma_0 > 0, \eta_u > 0$, the OMA large-array rate $\tilde{R}_u^+$ is strictly
increasing in $\epsilon_u \in [0, \infty)$. -/
theorem strictMonoOn_omaRateLargeArray_eps {N : ℕ} (hN : 0 < N)
    {gamma_0 eta_u : ℝ} (hg0 : 0 < gamma_0) (heu : 0 < eta_u) :
    StrictMonoOn (fun ε_u : ℝ ↦ omaRateLargeArray N gamma_0 eta_u ε_u) (Ici 0) := by
  intro ε₁ hε₁ ε₂ _ hlt; simp only [omaRateLargeArray_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc : 0 < Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * eta_u / 16 := by positivity
  have hsq : ε₁ ^ 2 < ε₂ ^ 2 := pow_lt_pow_left₀ hlt hε₁ two_ne_zero
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb one_lt_two (by positivity) (by nlinarith)) one_half_pos
/-- Increasing the von Mises concentration parameter $\kappa_u \ge 0$ strictly increases the OMA
large-array rate $\tilde{R}_u^+$. -/
theorem strictMonoOn_omaRateLargeArray_vonMises {N : ℕ} (hN : 0 < N)
    {gamma_0 eta_u : ℝ} (hg0 : 0 < gamma_0) (heu : 0 < eta_u) :
    StrictMonoOn
      (fun κ_u : ℝ ↦ omaRateLargeArray N gamma_0 eta_u (vonMisesPhaseFactor κ_u)) (Ici 0) :=
  fun _ hκ₁ _ hκ₂ hlt ↦ strictMonoOn_omaRateLargeArray_eps hN hg0 heu
    (vonMisesPhaseFactor_mem_Ico hκ₁).1 (vonMisesPhaseFactor_mem_Ico hκ₂).1
    (strictMonoOn_vonMisesPhaseFactor hκ₁ hκ₂ hlt)
/-- Necessary and sufficient SNR threshold for NOMA to outperform OMA for user $T$:
$\tilde{R}_t^+ < R_t^+ \iff
\frac{16 - 32 q_t^2 \alpha^2}{\pi^2 N^2 \epsilon_t^2 \eta_t q_t^4 \alpha^4} < \gamma_0$. -/
theorem noma_gt_oma_userT_iff {N : ℕ} (hN : 0 < N) {gamma_0 q_t eta_t α ε_t : ℝ}
    (hg0 : 0 < gamma_0) (hqt : 0 < q_t) (het : 0 < eta_t) (hα : 0 < α) (hεt : ε_t ≠ 0) :
    omaRateLargeArray N gamma_0 eta_t ε_t < rateTLargeArray N gamma_0 q_t eta_t α ε_t ↔
      (16 - 32 * q_t ^ 2 * α ^ 2) /
        (Real.pi ^ 2 * (N : ℝ) ^ 2 * ε_t ^ 2 * eta_t * q_t ^ 4 * α ^ 4) < gamma_0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set B := Real.pi ^ 2 * (N : ℝ) ^ 2 * ε_t ^ 2 * eta_t / 16
  have hB : 0 < B := by dsimp [B]; positivity
  have h1_oma : 0 < 1 + B * gamma_0 := by positivity
  have h1_noma : 0 < 1 + B * (q_t ^ 2 * α ^ 2) * gamma_0 := by positivity
  rw [omaRateLargeArray_def, rateTLargeArray_def,
    show Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_t ^ 2 * eta_t / 16 = B * gamma_0 by
      dsimp [B]; ring,
    show Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_t ^ 2 * q_t ^ 2 * eta_t * α ^ 2 / 16 =
      B * (q_t ^ 2 * α ^ 2) * gamma_0 by dsimp [B]; ring]
  have h2log : 2 * Real.logb 2 (1 + B * (q_t ^ 2 * α ^ 2) * gamma_0) =
      Real.logb 2 ((1 + B * (q_t ^ 2 * α ^ 2) * gamma_0) ^ 2) := by
    simp only [Real.logb, Real.log_pow, Nat.cast_ofNat]; ring
  have hlog_iff : (1 / 2 : ℝ) * Real.logb 2 (1 + B * gamma_0) <
      Real.logb 2 (1 + B * (q_t ^ 2 * α ^ 2) * gamma_0) ↔
      1 + B * gamma_0 < (1 + B * (q_t ^ 2 * α ^ 2) * gamma_0) ^ 2 := by
    rw [← Real.logb_lt_logb_iff one_lt_two h1_oma (sq_pos_of_pos h1_noma), ← h2log]
    constructor <;> intro h <;> linarith
  have hpoly : 1 + B * gamma_0 < (1 + B * (q_t ^ 2 * α ^ 2) * gamma_0) ^ 2 ↔
      1 - 2 * q_t ^ 2 * α ^ 2 < B * (q_t ^ 4 * α ^ 4) * gamma_0 := by
    have : 0 < B * gamma_0 := mul_pos hB hg0; constructor <;> intro h <;> nlinarith
  rw [hlog_iff, hpoly, ← div_lt_iff₀' (by positivity : 0 < B * (q_t ^ 4 * α ^ 4))]
  suffices h_eq : (1 - 2 * q_t ^ 2 * α ^ 2) / (B * (q_t ^ 4 * α ^ 4)) =
      (16 - 32 * q_t ^ 2 * α ^ 2) /
        (Real.pi ^ 2 * (N : ℝ) ^ 2 * ε_t ^ 2 * eta_t * q_t ^ 4 * α ^ 4) by rw [h_eq]
  dsimp [B]; field_simp; ring
/-- In the high-SNR regime $\gamma_0 \to \infty$, user $T$'s NOMA large-array rate $R_t^+$
strictly exceeds user $T$'s OMA large-array rate $\tilde{R}_t^+$. -/
theorem eventually_noma_gt_oma_userT {N : ℕ} (hN : 0 < N) {q_t eta_t α ε_t : ℝ}
    (hqt : 0 < q_t) (het : 0 < eta_t) (hα : 0 < α) (hεt : ε_t ≠ 0) :
    ∀ᶠ gamma_0 : ℝ in atTop,
      omaRateLargeArray N gamma_0 eta_t ε_t < rateTLargeArray N gamma_0 q_t eta_t α ε_t := by
  let γ_th := (16 - 32 * q_t ^ 2 * α ^ 2) /
    (Real.pi ^ 2 * (N : ℝ) ^ 2 * ε_t ^ 2 * eta_t * q_t ^ 4 * α ^ 4)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop γ_th] with gamma_0 hg0 hgt
  exact (noma_gt_oma_userT_iff hN hg0 hqt het hα hεt).mpr hgt
/-- High-SNR limit of user $R$'s large-array NOMA rate:
as $\gamma_0 \to \infty$, $R_r^+ \to \log_2(1 + q_r^2 / q_t^2)$. -/
theorem tendsto_rateRLargeArray_gamma0 {N : ℕ} (hN : 0 < N) {q_t q_r eta_t eta_r α β ε_t ε_r : ℝ}
    (hqt : q_t ≠ 0) (het : 0 < eta_t) (her : 0 < eta_r)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0) :
    Tendsto (fun gamma_0 : ℝ ↦ rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r)
      atTop (nhds (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbranch (c : ℝ) (hc : 0 < c) :
      Tendsto (fun gamma_0 : ℝ ↦ Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + 16 * (c * gamma_0)⁻¹)))
        atTop (nhds (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) := by
    have hinv : Tendsto (fun gamma_0 : ℝ ↦ 16 * (c * gamma_0)⁻¹) atTop (nhds 0) := by
      have h1 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (16 * c⁻¹)
      rw [mul_zero] at h1; exact h1.congr fun gamma_0 ↦ by rw [mul_inv, mul_assoc]
    have hden := (tendsto_const_nhds (x := q_t ^ 2)).add hinv; rw [add_zero] at hden
    have harg := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := q_r ^ 2)).div hden (pow_ne_zero 2 hqt))
    have hpos : 1 + q_r ^ 2 / q_t ^ 2 ≠ 0 := by
      have : 0 ≤ q_r ^ 2 / q_t ^ 2 := div_nonneg (sq_nonneg q_r) (sq_nonneg q_t); linarith
    exact ((Real.continuousAt_log hpos).tendsto.comp harg).div_const (Real.log 2)
  by_cases hlt : ε_t ^ 2 * eta_t * α ^ 2 < ε_r ^ 2 * eta_r * β ^ 2
  · refine (hbranch (Real.pi ^ 2 * (N : ℝ) ^ 2 * ε_t ^ 2 * eta_t * α ^ 2) (by positivity)).congr
      fun gamma_0 ↦ ?_
    rw [rateRLargeArray_def, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]; congr 4; ring
  · refine (hbranch (Real.pi ^ 2 * (N : ℝ) ^ 2 * ε_r ^ 2 * eta_r * β ^ 2) (by positivity)).congr
      fun gamma_0 ↦ ?_
    rw [rateRLargeArray_def, ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]; congr 4; ring
/-- In the high-SNR regime $\gamma_0 \to \infty$, user $R$'s OMA rate $\tilde{R}_r^+$ strictly
exceeds user $R$'s NOMA rate $R_r^+$. -/
theorem eventually_oma_gt_noma_userR {N : ℕ} (hN : 0 < N) {q_t q_r eta_t eta_r α β ε_t ε_r : ℝ}
    (hqt : q_t ≠ 0) (het : 0 < eta_t) (her : 0 < eta_r)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0) :
    ∀ᶠ gamma_0 : ℝ in atTop, rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r <
      omaRateLargeArray N gamma_0 eta_r ε_r := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hR := tendsto_rateRLargeArray_gamma0 hN hqt het her hα hβ hεt hεr (q_r := q_r)
  have hOMA : Tendsto (fun gamma_0 : ℝ ↦ omaRateLargeArray N gamma_0 eta_r ε_r) atTop atTop := by
    have hc : 0 < Real.pi ^ 2 * (N : ℝ) ^ 2 * ε_r ^ 2 * eta_r / 16 := by positivity
    have hlin := tendsto_atTop_add_const_left _ 1 (Tendsto.const_mul_atTop hc tendsto_id)
    have hlog := Tendsto.const_mul_atTop one_half_pos
      ((Tendsto.atTop_div_const (Real.log_pos one_lt_two)) (Real.tendsto_log_atTop.comp hlin))
    refine hlog.congr fun gamma_0 ↦ ?_
    simp only [omaRateLargeArray_def, Real.logb]; dsimp only [Function.comp_apply, id]
    congr 3; ring
  filter_upwards [hR.eventually (eventually_lt_nhds
      (lt_add_one (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2)))),
    hOMA.eventually_gt_atTop (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2) + 1)] with gamma_0 h1 h2
  exact h1.trans h2
/-- Approximate system sum rate $S_{\mathrm{NOMA}} = R_t^+ + R_r^+$ of NOMA. -/
def sumRateNOMA (N : ℕ) (gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ) : ℝ :=
  rateTLargeArray N gamma_0 q_t eta_t α ε_t +
    rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r
/-- Unfolds `sumRateNOMA`. -/
@[simp, grind =] theorem sumRateNOMA_def (N : ℕ) (gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ) :
    sumRateNOMA N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r =
      rateTLargeArray N gamma_0 q_t eta_t α ε_t +
        rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r := by rfl
/-- Approximate system sum rate $S_{\mathrm{OMA}} = \tilde{R}_t^+ + \tilde{R}_r^+$ of OMA. -/
def sumRateOMA (N : ℕ) (gamma_0 eta_t eta_r ε_t ε_r : ℝ) : ℝ :=
  omaRateLargeArray N gamma_0 eta_t ε_t + omaRateLargeArray N gamma_0 eta_r ε_r
/-- Unfolds `sumRateOMA`. -/
@[simp, grind =] theorem sumRateOMA_def (N : ℕ) (gamma_0 eta_t eta_r ε_t ε_r : ℝ) :
    sumRateOMA N gamma_0 eta_t eta_r ε_t ε_r =
      omaRateLargeArray N gamma_0 eta_t ε_t + omaRateLargeArray N gamma_0 eta_r ε_r := by rfl
/-- High-SNR limit of the NOMA-minus-OMA sum-rate difference under $q_t^2 + q_r^2 = 1$:
$S_{\mathrm{NOMA}} - S_{\mathrm{OMA}} \to
\frac{1}{2}\log_2\left(\frac{\alpha^4 \epsilon_t^2 \eta_t}{\epsilon_r^2 \eta_r}\right)$
as $\gamma_0 \to \infty$. -/
theorem tendsto_sumRateNOMA_sub_sumRateOMA {N : ℕ} (hN : 0 < N)
    {q_t q_r eta_t eta_r α β ε_t ε_r : ℝ} (hq : IsValidNOMAPower q_t q_r)
    (het : 0 < eta_t) (her : 0 < eta_r) (hα : 0 < α) (hβ : 0 < β)
    (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0) :
    Tendsto (fun gamma_0 : ℝ ↦ sumRateNOMA N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r -
        sumRateOMA N gamma_0 eta_t eta_r ε_t ε_r) atTop
      (nhds ((1 / 2 : ℝ) * Real.logb 2 ((α ^ 4 * ε_t ^ 2 * eta_t) / (ε_r ^ 2 * eta_r)))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hqt : 0 < q_t := hq.qt_pos
  set Ct := Real.pi ^ 2 * (N : ℝ) ^ 2 * ε_t ^ 2 * eta_t / 16
  set Cr := Real.pi ^ 2 * (N : ℝ) ^ 2 * ε_r ^ 2 * eta_r / 16
  have hCt : 0 < Ct := by dsimp [Ct]; positivity
  have hCr : 0 < Cr := by dsimp [Cr]; positivity
  have hpart1 : Tendsto (fun gamma_0 : ℝ ↦
        rateTLargeArray N gamma_0 q_t eta_t α ε_t - sumRateOMA N gamma_0 eta_t eta_r ε_t ε_r)
      atTop (nhds ((1 / 2 : ℝ) *
        Real.logb 2 ((q_t ^ 4 * α ^ 4 * ε_t ^ 2 * eta_t) / (ε_r ^ 2 * eta_r)))) := by
    have hinv : Tendsto (fun gamma_0 : ℝ ↦ gamma_0⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have hnum := (hinv.add (tendsto_const_nhds (x := Ct * q_t ^ 2 * α ^ 2))).pow 2
    have hden := (hinv.add (tendsto_const_nhds (x := Ct))).mul
      (hinv.add (tendsto_const_nhds (x := Cr)))
    rw [zero_add] at hnum; rw [zero_add, zero_add] at hden
    have hrat := hnum.div hden (mul_pos hCt hCr).ne'
    have hrat_eq : (Ct * q_t ^ 2 * α ^ 2) ^ 2 / (Ct * Cr) =
        (q_t ^ 4 * α ^ 4 * ε_t ^ 2 * eta_t) / (ε_r ^ 2 * eta_r) := by
      dsimp [Ct, Cr]
      have : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
      have : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hN_pos.ne'
      have : ε_t ^ 2 ≠ 0 := pow_ne_zero 2 hεt; have : ε_r ^ 2 ≠ 0 := pow_ne_zero 2 hεr; field_simp
    have hlog := (((Real.continuousAt_log (by positivity)).tendsto.comp hrat).div_const
      (Real.log 2)).const_mul (1 / 2 : ℝ)
    rw [Function.comp_def, ← Real.logb, hrat_eq] at hlog; refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with gamma_0 hg0
    simp only [Pi.div_apply, rateTLargeArray_def, sumRateOMA_def, omaRateLargeArray_def,
      Real.logb]
    rw [show Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_t ^ 2 * q_t ^ 2 * eta_t * α ^ 2 / 16 =
          Ct * q_t ^ 2 * α ^ 2 * gamma_0 by dsimp [Ct]; ring,
      show Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_t ^ 2 * eta_t / 16 = Ct * gamma_0 by
        dsimp [Ct]; ring,
      show Real.pi ^ 2 * (N : ℝ) ^ 2 * gamma_0 * ε_r ^ 2 * eta_r / 16 = Cr * gamma_0 by
        dsimp [Cr]; ring]
    have h1 : 0 < 1 + Ct * q_t ^ 2 * α ^ 2 * gamma_0 := by positivity
    have h2 : 0 < 1 + Ct * gamma_0 := by positivity
    have h3 : 0 < 1 + Cr * gamma_0 := by positivity
    have hfrac_id : (gamma_0⁻¹ + Ct * q_t ^ 2 * α ^ 2) ^ 2 /
        ((gamma_0⁻¹ + Ct) * (gamma_0⁻¹ + Cr)) =
        (1 + Ct * q_t ^ 2 * α ^ 2 * gamma_0) ^ 2 / ((1 + Ct * gamma_0) * (1 + Cr * gamma_0)) := by
      field_simp
    rw [hfrac_id, Real.log_div (sq_pos_of_pos h1).ne' (mul_pos h2 h3).ne',
      Real.log_mul h2.ne' h3.ne', Real.log_pow, Nat.cast_ofNat]; ring
  have hpart2 :=
    tendsto_rateRLargeArray_gamma0 hN hqt.ne' het her hα.ne' hβ.ne' hεt hεr (q_r := q_r)
  have hq_id : 1 + q_r ^ 2 / q_t ^ 2 = (q_t ^ 2)⁻¹ := by
    have : q_t ^ 2 ≠ 0 := pow_ne_zero 2 hqt.ne'
    have hsum : q_t ^ 2 + q_r ^ 2 = 1 := ((isValidNOMAPower_def q_t q_r).mp hq).2.2
    field_simp; linarith
  rw [hq_id] at hpart2; have hadd := hpart1.add hpart2
  have hlim_eq :
      (1 / 2 : ℝ) * Real.logb 2 ((q_t ^ 4 * α ^ 4 * ε_t ^ 2 * eta_t) / (ε_r ^ 2 * eta_r)) +
        Real.logb 2 ((q_t ^ 2)⁻¹) =
      (1 / 2 : ℝ) * Real.logb 2 ((α ^ 4 * ε_t ^ 2 * eta_t) / (ε_r ^ 2 * eta_r)) := by
    have hinv_sq : Real.logb 2 ((q_t ^ 2)⁻¹) = (1 / 2 : ℝ) * Real.logb 2 ((q_t ^ 4)⁻¹) := by
      rw [show (q_t ^ 4)⁻¹ = ((q_t ^ 2)⁻¹) ^ 2 by ring]
      simp only [Real.logb, Real.log_pow, Nat.cast_ofNat]; ring
    rw [hinv_sq, ← mul_add, ← Real.logb_mul (by positivity) (by positivity)]
    congr 2; have : q_t ^ 4 ≠ 0 := pow_ne_zero 4 hqt.ne'; field_simp
  rw [hlim_eq] at hadd; exact hadd.congr fun gamma_0 ↦ by dsimp [sumRateNOMA]; ring
/-- High-SNR sum-rate superiority of NOMA when
$\alpha^4 \epsilon_t^2 \eta_t > \epsilon_r^2 \eta_r$: for all sufficiently large $\gamma_0$,
$S_{\mathrm{OMA}} < S_{\mathrm{NOMA}}$. -/
theorem eventually_sumRateOMA_lt_sumRateNOMA {N : ℕ} (hN : 0 < N)
    {q_t q_r eta_t eta_r α β ε_t ε_r : ℝ} (hq : IsValidNOMAPower q_t q_r)
    (het : 0 < eta_t) (her : 0 < eta_r) (hα : 0 < α) (hβ : 0 < β) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0)
    (hcond : ε_r ^ 2 * eta_r < α ^ 4 * ε_t ^ 2 * eta_t) :
    ∀ᶠ gamma_0 : ℝ in atTop, sumRateOMA N gamma_0 eta_t eta_r ε_t ε_r <
      sumRateNOMA N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r := by
  have hlim := tendsto_sumRateNOMA_sub_sumRateOMA hN hq het her hα hβ hεt hεr
  have hpos : 0 < (1 / 2 : ℝ) * Real.logb 2 ((α ^ 4 * ε_t ^ 2 * eta_t) / (ε_r ^ 2 * eta_r)) :=
    mul_pos one_half_pos (Real.logb_pos one_lt_two ((one_lt_div (by positivity)).mpr hcond))
  filter_upwards [hlim.eventually (eventually_gt_nhds hpos)] with gamma_0 h; linarith
/-- High-SNR sum-rate superiority of OMA when
$\alpha^4 \epsilon_t^2 \eta_t < \epsilon_r^2 \eta_r$: for all sufficiently large $\gamma_0$,
$S_{\mathrm{NOMA}} < S_{\mathrm{OMA}}$. -/
theorem eventually_sumRateNOMA_lt_sumRateOMA {N : ℕ} (hN : 0 < N)
    {q_t q_r eta_t eta_r α β ε_t ε_r : ℝ} (hq : IsValidNOMAPower q_t q_r)
    (het : 0 < eta_t) (her : 0 < eta_r) (hα : 0 < α) (hβ : 0 < β) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0)
    (hcond : α ^ 4 * ε_t ^ 2 * eta_t < ε_r ^ 2 * eta_r) :
    ∀ᶠ gamma_0 : ℝ in atTop, sumRateNOMA N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r <
      sumRateOMA N gamma_0 eta_t eta_r ε_t ε_r := by
  have hlim := tendsto_sumRateNOMA_sub_sumRateOMA hN hq het her hα hβ hεt hεr
  have hneg : (1 / 2 : ℝ) * Real.logb 2 ((α ^ 4 * ε_t ^ 2 * eta_t) / (ε_r ^ 2 * eta_r)) < 0 :=
    mul_neg_of_pos_of_neg one_half_pos
      (Real.logb_neg one_lt_two (by positivity) ((div_lt_one (by positivity)).mpr hcond))
  filter_upwards [hlim.eventually (eventually_lt_nhds hneg)] with gamma_0 h; linarith
/-! ### Concrete Numerical Crossover Witnesses ($d_r = 6$ vs $d_r = 15$) -/
private theorem sim_pathloss_pos {d_u : ℝ} (hdu : 0 < d_u) :
    0 < pathloss sim_Lambda sim_d_b d_u sim_chi := by
  rw [sim_Lambda_def, sim_d_b_def]; exact pathloss_pos sim_chi (by norm_num) (by norm_num) hdu
private theorem mul_pathloss_lt_iff {c L d_b d₁ d₂ χ : ℝ}
    (hL : 0 < L) (hdb : 0 < d_b) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    c * pathloss L d_b d₁ χ < pathloss L d_b d₂ χ ↔ c * d₂ ^ χ < d₁ ^ χ := by
  have hb := Real.rpow_pos_of_pos hdb χ
  have h1 := Real.rpow_pos_of_pos hd₁ χ; have h2 := Real.rpow_pos_of_pos hd₂ χ
  rw [pathloss_def, pathloss_def, mul_div_assoc', div_lt_div_iff₀ (mul_pos hb h1) (mul_pos hb h2)]
  constructor <;> intro h <;> nlinarith [mul_pos hL hb]
/-- At $d_r = 6\,\mathrm{m}$ under the reference parameters ($d_b = 10, d_t = 5, \chi = 2.4,
\alpha = 0.8, \Lambda_t = \Lambda_r = 10^{-3}, \kappa_t = \kappa_r = 2$), the high-SNR sum-rate
criterion satisfies $\alpha^4 \epsilon_t^2 \eta_t < \epsilon_r^2 \eta_r$. -/
theorem section6C_crossover_dr6_oma_better :
    sim_alpha ^ 4 * vonMisesPhaseFactor 2 ^ 2 * pathloss sim_Lambda sim_d_b sim_d_t sim_chi <
      vonMisesPhaseFactor 2 ^ 2 * pathloss sim_Lambda sim_d_b 6 sim_chi := by
  have hε2 : 0 < vonMisesPhaseFactor 2 ^ 2 := sq_pos_of_pos (vonMisesPhaseFactor_pos two_pos)
  suffices hη : sim_alpha ^ 4 * pathloss sim_Lambda sim_d_b sim_d_t sim_chi <
      pathloss sim_Lambda sim_d_b 6 sim_chi by nlinarith
  rw [sim_alpha_def, sim_Lambda_def, sim_d_b_def, sim_d_t_def, sim_chi_def,
    mul_pathloss_lt_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h5 : 0 < (5 : ℝ) ^ (12 / 5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hrpow : (6 : ℝ) ^ (12 / 5 : ℝ) < (25 / 16 : ℝ) * (5 : ℝ) ^ (12 / 5 : ℝ) := by
    rw [← div_lt_iff₀ h5, ← Real.div_rpow (by norm_num) (by norm_num)]
    refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (12 / 5 : ℝ) * (5 : ℕ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h6 : 0 < (6 : ℝ) ^ (12 / 5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  nlinarith [show (4 / 5 : ℝ) ^ 4 < 16 / 25 by norm_num]
/-- At $d_r = 6\,\mathrm{m}$ on a $4 \times 10$ rectangular IOS ($N = 40$) with
$\kappa_t = \kappa_r = 2$, OMA strictly outperforms NOMA in system sum rate for all sufficiently
large transmit SNR $\gamma_0$. -/
theorem eventually_section6C_dr6_sumRate_oma_gt_noma :
    ∀ᶠ gamma_0 : ℝ in atTop,
      sumRateNOMA 40 gamma_0 sim_q_t sim_q_r (pathloss sim_Lambda sim_d_b sim_d_t sim_chi)
          (pathloss sim_Lambda sim_d_b 6 sim_chi) sim_alpha sim_beta
          (vonMisesPhaseFactor 2) (vonMisesPhaseFactor 2) <
        sumRateOMA 40 gamma_0 (pathloss sim_Lambda sim_d_b sim_d_t sim_chi)
          (pathloss sim_Lambda sim_d_b 6 sim_chi)
          (vonMisesPhaseFactor 2) (vonMisesPhaseFactor 2) :=
  have hε : vonMisesPhaseFactor 2 ≠ 0 := (vonMisesPhaseFactor_pos two_pos).ne'
  eventually_sumRateNOMA_lt_sumRateOMA (by norm_num) isValidNOMAPower_sim
    (sim_pathloss_pos (by rw [sim_d_t_def]; norm_num)) (sim_pathloss_pos (by norm_num))
    (by rw [sim_alpha_def]; norm_num) (by rw [sim_beta_def]; norm_num) hε hε
    section6C_crossover_dr6_oma_better
/-- At $d_r = 15\,\mathrm{m}$ under the reference parameters ($d_b = 10, d_t = 5, \chi = 2.4,
\alpha = 0.8, \Lambda_t = \Lambda_r = 10^{-3}, \kappa_t = \kappa_r = 2$), the high-SNR sum-rate
criterion satisfies $\epsilon_r^2 \eta_r < \alpha^4 \epsilon_t^2 \eta_t$. -/
theorem section6C_crossover_dr15_noma_better :
    vonMisesPhaseFactor 2 ^ 2 * pathloss sim_Lambda sim_d_b 15 sim_chi <
      sim_alpha ^ 4 * vonMisesPhaseFactor 2 ^ 2 *
        pathloss sim_Lambda sim_d_b sim_d_t sim_chi := by
  have hε2 : 0 < vonMisesPhaseFactor 2 ^ 2 := sq_pos_of_pos (vonMisesPhaseFactor_pos two_pos)
  suffices hη : (sim_alpha ^ 4)⁻¹ * pathloss sim_Lambda sim_d_b 15 sim_chi <
      pathloss sim_Lambda sim_d_b sim_d_t sim_chi by rw [sim_alpha_def] at hη ⊢; nlinarith
  rw [sim_alpha_def, sim_Lambda_def, sim_d_b_def, sim_d_t_def, sim_chi_def,
    mul_pathloss_lt_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h5 : 0 < (5 : ℝ) ^ (12 / 5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hrpow : (9 : ℝ) * (5 : ℝ) ^ (12 / 5 : ℝ) ≤ (15 : ℝ) ^ (12 / 5 : ℝ) := by
    rw [← le_div_iff₀ h5, ← Real.div_rpow (by norm_num) (by norm_num),
      show (15 / 5 : ℝ) = 3 by norm_num, show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  nlinarith [show ((4 / 5 : ℝ) ^ 4)⁻¹ < 9 by norm_num]
/-- At $d_r = 15\,\mathrm{m}$ on a $4 \times 10$ rectangular IOS ($N = 40$) with
$\kappa_t = \kappa_r = 2$, NOMA strictly outperforms OMA in system sum rate for all sufficiently
large transmit SNR $\gamma_0$. -/
theorem eventually_section6C_dr15_sumRate_noma_gt_oma :
    ∀ᶠ gamma_0 : ℝ in atTop,
      sumRateOMA 40 gamma_0 (pathloss sim_Lambda sim_d_b sim_d_t sim_chi)
          (pathloss sim_Lambda sim_d_b 15 sim_chi)
          (vonMisesPhaseFactor 2) (vonMisesPhaseFactor 2) <
        sumRateNOMA 40 gamma_0 sim_q_t sim_q_r (pathloss sim_Lambda sim_d_b sim_d_t sim_chi)
          (pathloss sim_Lambda sim_d_b 15 sim_chi) sim_alpha sim_beta
          (vonMisesPhaseFactor 2) (vonMisesPhaseFactor 2) :=
  have hε : vonMisesPhaseFactor 2 ≠ 0 := (vonMisesPhaseFactor_pos two_pos).ne'
  eventually_sumRateOMA_lt_sumRateNOMA (by norm_num) isValidNOMAPower_sim
    (sim_pathloss_pos (by rw [sim_d_t_def]; norm_num)) (sim_pathloss_pos (by norm_num))
    (by rw [sim_alpha_def]; norm_num) (by rw [sim_beta_def]; norm_num) hε hε
    section6C_crossover_dr15_noma_better
end Papers.arxiv_2112_11512
