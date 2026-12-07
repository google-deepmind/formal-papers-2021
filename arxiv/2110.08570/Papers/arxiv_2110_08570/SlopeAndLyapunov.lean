module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ocran, R. Minkah, K. Doku-Amponsah, "A
   Reduced-Bias Weighted least square estimation of the Extreme Value Index", arXiv:2110.08570
   (v1), https://arxiv.org/abs/2110.08570. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08570.Estimator
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Slope Estimator Moment Generating Function, Consistency, and Lyapunov Condition

This module formalizes Lemmas 4 and 5 of Ocran, Minkah, and Doku-Amponsah, *A Reduced-bias
weighted least squares estimation of the Extreme Value Index* (`arXiv:2110.08570v2`), together
with the sharp repair of Lemma 4(ii) and the uniform weight bounds supporting Lyapunov's central
limit condition under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_08570.mgf_of_hasLaw_expMeasure`,
  `Papers.arxiv_2110_08570.integral_of_hasLaw_expMeasure`,
  `Papers.arxiv_2110_08570.variance_of_hasLaw_expMeasure`,
  `Papers.arxiv_2110_08570.integral_abs_sub_pow_three_le_of_hasLaw_expMeasure`: moment generating
  function, mean, variance, and third central absolute moment bound for exponential random
  variables with mean $\mu > 0$.
- `Papers.arxiv_2110_08570.mgf_wlsSlopeEst_eq_prod`: exact moment generating function of
  $k \hat{b}_{n,k}$ under independent exponential responses (Lemma 4(i), `(i)`).
- `Papers.arxiv_2110_08570.integral_sq_wlsSlopeEst_of_exp`,
  `Papers.arxiv_2110_08570.tendstoInMeasure_wlsSlopeEst_of_exp`,
  `Papers.arxiv_2110_08570.tendstoInMeasure_rpow_mul_wlsSlopeEst_of_exp`: exact $L^2$ identity
  and sharp consistency rates $\hat{b}_{n,k} \to_p 0$ and $k^\alpha \hat{b}_{n,k} \to_p 0$ for
  all $\alpha < 1 / 2$ (sharp repair of Lemma 4(ii), `(ii)`).
- `Papers.arxiv_2110_08570.tendsto_variance_exp_response`,
  `Papers.arxiv_2110_08570.tendsto_lyapunov_wls_sum`: limiting response variance $\gamma^2$ and
  Lyapunov's condition ($\delta = 1$) for the weighted sum of centered exponential responses
  (Lemma 5(i)--(ii), `(i)`--`(ii)`).

## Source correspondence

- `WLS-April9-2022.tex`, Section 2.1 (`` and ``).

## Formalization Notes

See `Papers/arxiv_2110_08570/README.md` (`## Formalization Notes`) for the sharp repair of
`(ii)`: the paper claims $\sqrt{k}\hat{b}_{n,k} \to_p 0$, whereas
$\mathrm{Var}(\sqrt{k}\hat{b}_{n,k})$ converges to a strictly positive limit for $\rho < 0$ and
$\gamma > 0$; the true convergence in probability holds for $k^\alpha \hat{b}_{n,k}$ whenever
$\alpha < 1 / 2$ and $k^\alpha b_{n,k} \to 0$.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace Papers.arxiv_2110_08570

/-! ### Exponential Distribution Moment Helpers -/

/-- Moment generating function $M_X(t) = (1 - \mu t)^{-1}$ for an exponential random variable $X$
with mean $\mu > 0$ (rate $\mu^{-1}$) whenever $\mu t < 1$. -/
theorem mgf_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ t : ℝ} (hμ : 0 < μ) (hX : HasLaw X (expMeasure μ⁻¹) P)
    (ht : μ * t < 1) :
    mgf X P t = 1 / (1 - μ * t) := by
  have hr : 0 < μ⁻¹ := inv_pos.mpr hμ
  have ht' : t < μ⁻¹ := by
    have hmul : μ * t < μ * μ⁻¹ := by
      rw [mul_inv_cancel₀ hμ.ne']
      exact ht
    exact lt_of_mul_lt_mul_left hmul hμ.le
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq, TauCeti.Probability.mgf_id_expMeasure hr ht']
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hsub : 1 - μ * t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  field_simp

/-- Expectation $\mathbb{E}[X] = \mu$ for an exponential random variable $X$ with mean $\mu > 0$.
-/
theorem integral_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} (hμ : 0 < μ) (hX : HasLaw X (expMeasure μ⁻¹) P) :
    ∫ ω, X ω ∂P = μ := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr hμ), inv_inv]

/-- Variance $\mathrm{Var}(X) = \mu^2$ for an exponential random variable $X$ with mean
$\mu > 0$. -/
theorem variance_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} (hμ : 0 < μ) (hX : HasLaw X (expMeasure μ⁻¹) P) :
    variance X P = μ ^ 2 := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_expMeasure (inv_pos.mpr hμ), inv_pow, inv_inv]

private theorem add_pow_three_le_four_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  have hsq : 0 ≤ 3 * (a + b) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg ha hb)) (sq_nonneg (a - b))
  linarith [show 4 * (a ^ 3 + b ^ 3) - (a + b) ^ 3 = 3 * (a + b) * (a - b) ^ 2 by ring]

/-- Third central absolute moment bound $\mathbb{E}[|X - \mu|^3] \le 56 \mu^3$ for an
exponential random variable $X$ with mean $\mu > 0$. -/
theorem integral_abs_sub_pow_three_le_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hX : HasLaw X (expMeasure μ⁻¹) P) :
    ∫ ω, |X ω - μ| ^ (3 : ℝ) ∂P ≤ 56 * μ ^ 3 := by
  have hr : 0 < μ⁻¹ := inv_pos.mpr hμ
  have hX3 : Integrable (fun ω ↦ X ω ^ 3) P :=
    hX.integrable_comp (TauCeti.Probability.integrable_pow_expMeasure hr 3)
  have hrhs_int : Integrable (fun ω ↦ 4 * (X ω ^ 3 + μ ^ 3)) P :=
    (hX3.add (integrable_const _)).const_mul 4
  have hae : ∀ᵐ ω ∂P, |X ω - μ| ^ (3 : ℝ) ≤ 4 * (X ω ^ 3 + μ ^ 3) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX] with ω hω
    have hnat : |X ω - μ| ^ (3 : ℝ) = |X ω - μ| ^ (3 : ℕ) := by
      norm_cast
    rw [hnat]
    have habs : |X ω - μ| ≤ X ω + μ := by
      calc
        |X ω - μ| ≤ |X ω| + |μ| := abs_sub (X ω) μ
        _ = X ω + μ := by rw [abs_of_pos hω, abs_of_pos hμ]
    calc
      |X ω - μ| ^ (3 : ℕ) ≤ (X ω + μ) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 3
      _ ≤ 4 * (X ω ^ 3 + μ ^ 3) := add_pow_three_le_four_mul hω.le hμ.le
  have hlhs_meas : AEStronglyMeasurable (fun ω ↦ |X ω - μ| ^ (3 : ℝ)) P :=
    ((hX.aemeasurable.sub aemeasurable_const).norm.pow_const (3 : ℝ)).aestronglyMeasurable
  have hlhs_int : Integrable (fun ω ↦ |X ω - μ| ^ (3 : ℝ)) P := by
    refine hrhs_int.mono' hlhs_meas ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hω
  have hmono : ∫ ω, |X ω - μ| ^ (3 : ℝ) ∂P ≤ ∫ ω, 4 * (X ω ^ 3 + μ ^ 3) ∂P :=
    integral_mono_ae hlhs_int hrhs_int hae
  have hX3_val : ∫ ω, X ω ^ 3 ∂P = 6 * μ ^ 3 := by
    have hcomp := hX.integral_comp (measurable_id.pow_const 3).aestronglyMeasurable
    change ∫ ω, X ω ^ 3 ∂P = ∫ x : ℝ, x ^ 3 ∂(expMeasure μ⁻¹) at hcomp
    rw [hcomp, TauCeti.Probability.integral_pow_expMeasure hr 3]
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hfac, inv_pow, div_inv_eq_mul]
  have hrhs_val : ∫ ω, 4 * (X ω ^ 3 + μ ^ 3) ∂P = 28 * μ ^ 3 := by
    rw [integral_const_mul, integral_add hX3 (integrable_const _), hX3_val, integral_const,
      probReal_univ, one_smul]
    ring
  linarith [pow_pos hμ 3]

/-! ### Lemma 4(i): Moment Generating Function of the Slope Estimator -/

/-- **Lemma 4(i)** (`(i)`): for independent exponential responses $Z_j$ with means
$\mu_j > 0$, the moment generating function of $\hat{b}_{n,k}$ evaluated at $k t$ factorizes as
$$M_{\hat{b}_{n,k}}(k t) = \prod_{j=0}^{k-1} \frac{1}{1 - \mu_j k \mathscr{M}_k(C_j) t}$$
whenever $\mu_j k \mathscr{M}_k(C_j) t < 1$ for every $j \in \mathrm{Fin}\,k$. -/
theorem mgf_wlsSlopeEst_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (k : ℕ) (ρ t : ℝ) {μ : Fin k → ℝ} {Z : Fin k → Ω → ℝ}
    (hindep : iIndepFun Z P)
    (hlaw : ∀ j : Fin k, HasLaw (Z j) (expMeasure (μ j)⁻¹) P)
    (hμ : ∀ j : Fin k, 0 < μ j)
    (ht : ∀ j : Fin k, μ j * ((k : ℝ) * wlsSlopeWeight k ρ j * t) < 1) :
    mgf (fun ω ↦ wlsSlopeEst k ρ (fun j ↦ Z j ω)) P ((k : ℝ) * t) =
      ∏ j : Fin k, (1 / (1 - μ j * ((k : ℝ) * wlsSlopeWeight k ρ j * t))) := by
  have hindep_W : iIndepFun (fun j : Fin k ↦ fun ω ↦ wlsSlopeWeight k ρ j * Z j ω) P :=
    hindep.comp (fun j x ↦ wlsSlopeWeight k ρ j * x) fun _ ↦ measurable_const_mul _
  have hmeas_W : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      AEMeasurable (fun ω ↦ wlsSlopeWeight k ρ j * Z j ω) P := fun j _ ↦
    aemeasurable_const.mul (hlaw j).aemeasurable
  have hfun_eq : (fun ω ↦ wlsSlopeEst k ρ (fun j ↦ Z j ω)) =
      (fun ω ↦ ∑ j ∈ (Finset.univ : Finset (Fin k)), wlsSlopeWeight k ρ j * Z j ω) := by
    ext ω
    exact wlsSlopeEst_eq_sum k ρ (fun j ↦ Z j ω)
  rw [hfun_eq, hindep_W.mgf_sum_of_aemeasurable hmeas_W]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mgf_const_mul]
  have harg : wlsSlopeWeight k ρ j * ((k : ℝ) * t) = (k : ℝ) * wlsSlopeWeight k ρ j * t := by
    ring
  rw [harg]
  exact mgf_of_hasLaw_expMeasure (hμ j) (hlaw j) (ht j)

/-! ### Uniform Design-Variance Lower Bound and Weight Bounds -/

private theorem normWlsWeight_ge_one_div_four_mul {k : ℕ} (hk : 8 ≤ k) {j : Fin k}
    (hj : (j : ℕ) < 3 * k / 4) :
    1 / (4 * (k : ℝ)) ≤ normWlsWeight k j := by
  have hk0 : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hsub_nat : k ≤ 4 * (k - (j : ℕ)) := by omega
  have hj_le : (j : ℕ) ≤ k := j.isLt.le
  have hsub_real : (k : ℝ) ≤ 4 * ((k : ℝ) - (j : ℝ)) := by
    have hcast : ((k : ℕ) : ℝ) ≤ ((4 * (k - (j : ℕ)) : ℕ) : ℝ) := Nat.cast_le.mpr hsub_nat
    push_cast [Nat.cast_sub hj_le] at hcast
    exact hcast
  have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk0
    linarith
  rw [normWlsWeight_eq hk0 j]
  have hden1 : 0 < 4 * (k : ℝ) := by positivity
  have hden2 : 0 < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hmul_le : (k : ℝ) * ((k : ℝ) + 1) ≤ (4 * ((k : ℝ) - (j : ℝ))) * (2 * (k : ℝ)) :=
    mul_le_mul hsub_real hk1_le (by positivity) (by linarith)
  linarith [one_mul ((k : ℝ) * ((k : ℝ) + 1)),
    show 2 * ((k : ℝ) - (j : ℝ)) * (4 * (k : ℝ)) = 4 * ((k : ℝ) - (j : ℝ)) * (2 * (k : ℝ)) by ring]

private theorem wlsCovariate_le_quarter_rpow {k : ℕ} (hk : 8 ≤ k) {ρ : ℝ} (hρ : ρ < 0)
    {j : Fin k} (hj : (j : ℕ) < k / 4) :
    wlsCovariate k ρ j ≤ ((1 : ℝ) / 4) ^ (-ρ) := by
  rw [wlsCovariate_def]
  refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
  have hnat : 4 * ((j : ℕ) + 1) ≤ k + 1 := by omega
  have hreal : 4 * ((j : ℝ) + 1) ≤ (k : ℝ) + 1 := by
    have hcast : ((4 * ((j : ℕ) + 1) : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    exact hcast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem wlsCovariate_ge_half_rpow {k : ℕ} {ρ : ℝ} (hρ : ρ < 0)
    {j : Fin k} (hj : k / 2 ≤ (j : ℕ)) :
    ((1 : ℝ) / 2) ^ (-ρ) ≤ wlsCovariate k ρ j := by
  rw [wlsCovariate_def]
  refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
  have hnat : k + 1 ≤ 2 * ((j : ℕ) + 1) := by omega
  have hreal : (k : ℝ) + 1 ≤ 2 * ((j : ℝ) + 1) := by
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((2 * ((j : ℕ) + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    exact hcast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Uniform positive lower bound on the design variance $S_2(k, \rho)$ for $\rho < 0$ and
$k \ge 8$. -/
theorem exists_pos_le_wlsS2 {ρ : ℝ} (hρ : ρ < 0) :
    ∃ c > 0, ∀ k : ℕ, 8 ≤ k → c ≤ wlsS2 k ρ := by
  have hneg : 0 < -ρ := neg_pos.mpr hρ
  set a : ℝ := ((1 : ℝ) / 4) ^ (-ρ)
  set b : ℝ := ((1 : ℝ) / 2) ^ (-ρ)
  have hab : a < b := Real.rpow_lt_rpow (by positivity) (by norm_num) hneg
  set δ : ℝ := (b - a) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨(1 / 32 : ℝ) * δ ^ 2, by positivity, fun k hk ↦ ?_⟩
  have hk0 : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  rw [wlsS2_eq_sum_sq hk0 ρ]
  let sLow : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < k / 4
  let sHigh : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k ↦ k / 2 ≤ (j : ℕ) ∧ (j : ℕ) < 3 * k / 4
  have hcard_low : k ≤ 8 * sLow.card := by
    have hbij : sLow.card = k / 4 := by
      have himg : sLow = (Finset.range (k / 4)).attach.image
          (fun x ↦ (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin k)) := by
        ext j
        simp only [sLow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        constructor
        · intro hj
          exact ⟨⟨(j : ℕ), Finset.mem_range.mpr hj⟩, Fin.ext rfl⟩
        · rintro ⟨⟨m, hm⟩, rfl⟩
          exact Finset.mem_range.mp hm
      rw [himg, Finset.card_image_of_injective _ (fun x y hxy ↦ Subtype.ext (Fin.mk.inj hxy)),
        Finset.card_attach, Finset.card_range]
    omega
  have hcard_high : k ≤ 8 * sHigh.card := by
    have hbij : sHigh.card = 3 * k / 4 - k / 2 := by
      have himg : sHigh = (Finset.Ico (k / 2) (3 * k / 4)).attach.image
          (fun x ↦ (⟨x.1, by have := Finset.mem_Ico.mp x.2; omega⟩ : Fin k)) := by
        ext j
        simp only [sHigh, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        constructor
        · intro hj
          exact ⟨⟨(j : ℕ), Finset.mem_Ico.mpr hj⟩, Fin.ext rfl⟩
        · rintro ⟨⟨m, hm⟩, rfl⟩
          exact Finset.mem_Ico.mp hm
      rw [himg, Finset.card_image_of_injective _ (fun x y hxy ↦ Subtype.ext (Fin.mk.inj hxy)),
        Finset.card_attach, Nat.card_Ico]
    omega
  by_cases hmid : (a + b) / 2 ≤ wlsS1 k ρ
  · calc
      (1 / 32 : ℝ) * δ ^ 2
          ≤ (∑ j ∈ sLow, normWlsWeight k j) * δ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ)
            have hw : ∀ j ∈ sLow, 1 / (4 * (k : ℝ)) ≤ normWlsWeight k j := fun j hj ↦ by
              simp only [sLow, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact normWlsWeight_ge_one_div_four_mul hk (by omega)
            have hsum_ge :
                (sLow.card : ℝ) * (1 / (4 * (k : ℝ))) ≤ ∑ j ∈ sLow, normWlsWeight k j := by
              calc
                (sLow.card : ℝ) * (1 / (4 * (k : ℝ))) = ∑ _j ∈ sLow, 1 / (4 * (k : ℝ)) := by
                  simp [nsmul_eq_mul]
                _ ≤ ∑ j ∈ sLow, normWlsWeight k j := Finset.sum_le_sum hw
            have hcard_real : (k : ℝ) ≤ 8 * (sLow.card : ℝ) := by
              have hcast : ((k : ℕ) : ℝ) ≤ ((8 * sLow.card : ℕ) : ℝ) := Nat.cast_le.mpr hcard_low
              push_cast at hcast
              exact hcast
            have h32 : (1 / 32 : ℝ) ≤ (sLow.card : ℝ) * (1 / (4 * (k : ℝ))) := by
              rw [mul_one_div, le_div_iff₀ (by positivity)]
              linarith
            linarith
      _ = ∑ j ∈ sLow, normWlsWeight k j * δ ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ sLow, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            simp only [sLow, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hC : wlsCovariate k ρ j ≤ a := wlsCovariate_le_quarter_rpow hk hρ hj
            have hdiff : δ ≤ wlsS1 k ρ - wlsCovariate k ρ j := by
              dsimp [δ]
              linarith
            have hsq : δ ^ 2 ≤ (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2 := by
              calc
                δ ^ 2 ≤ (wlsS1 k ρ - wlsCovariate k ρ j) ^ 2 :=
                  pow_le_pow_left₀ hδ.le hdiff 2
                _ = (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2 := by ring
            exact mul_le_mul_of_nonneg_left hsq (normWlsWeight_pos hk0 j).le
      _ ≤ ∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
              mul_nonneg (normWlsWeight_pos hk0 j).le (sq_nonneg _)
  · push Not at hmid
    calc
      (1 / 32 : ℝ) * δ ^ 2
          ≤ (∑ j ∈ sHigh, normWlsWeight k j) * δ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ)
            have hw : ∀ j ∈ sHigh, 1 / (4 * (k : ℝ)) ≤ normWlsWeight k j := fun j hj ↦ by
              simp only [sHigh, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact normWlsWeight_ge_one_div_four_mul hk hj.2
            have hsum_ge :
                (sHigh.card : ℝ) * (1 / (4 * (k : ℝ))) ≤ ∑ j ∈ sHigh, normWlsWeight k j := by
              calc
                (sHigh.card : ℝ) * (1 / (4 * (k : ℝ))) = ∑ _j ∈ sHigh, 1 / (4 * (k : ℝ)) := by
                  simp [nsmul_eq_mul]
                _ ≤ ∑ j ∈ sHigh, normWlsWeight k j := Finset.sum_le_sum hw
            have hcard_real : (k : ℝ) ≤ 8 * (sHigh.card : ℝ) := by
              have hcast : ((k : ℕ) : ℝ) ≤ ((8 * sHigh.card : ℕ) : ℝ) := Nat.cast_le.mpr hcard_high
              push_cast at hcast
              exact hcast
            have h32 : (1 / 32 : ℝ) ≤ (sHigh.card : ℝ) * (1 / (4 * (k : ℝ))) := by
              rw [mul_one_div, le_div_iff₀ (by positivity)]
              linarith
            linarith
      _ = ∑ j ∈ sHigh, normWlsWeight k j * δ ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ sHigh, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            simp only [sHigh, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hC : b ≤ wlsCovariate k ρ j := wlsCovariate_ge_half_rpow hρ hj.1
            have hdiff : δ ≤ wlsCovariate k ρ j - wlsS1 k ρ := by
              dsimp [δ]
              linarith
            have hsq : δ ^ 2 ≤ (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2 :=
              pow_le_pow_left₀ hδ.le hdiff 2
            exact mul_le_mul_of_nonneg_left hsq (normWlsWeight_pos hk0 j).le
      _ ≤ ∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
              mul_nonneg (normWlsWeight_pos hk0 j).le (sq_nonneg _)

/-- Uniform $O(1 / k)$ upper bound $|\mathscr{M}_k(C_j)| \le C / k$ on the WLS slope weights for
$\rho < 0$ and $k \ge 8$. -/
theorem exists_pos_abs_wlsSlopeWeight_le {ρ : ℝ} (hρ : ρ < 0) :
    ∃ C > 0, ∀ k : ℕ, 8 ≤ k → ∀ j : Fin k, |wlsSlopeWeight k ρ j| ≤ C / (k : ℝ) := by
  obtain ⟨c, hc, hs2⟩ := exists_pos_le_wlsS2 hρ
  refine ⟨2 / c, by positivity, fun k hk j ↦ ?_⟩
  have hk0 : 0 < k := by omega
  have hs2_k : c ≤ wlsS2 k ρ := hs2 k hk
  have hs2_pos : 0 < wlsS2 k ρ := lt_of_lt_of_le hc hs2_k
  have hw_pos : 0 < normWlsWeight k j := normWlsWeight_pos hk0 j
  have hw_le : normWlsWeight k j ≤ 2 / (k : ℝ) := normWlsWeight_le_two_div hk0 j
  have hcov_pos : 0 < wlsCovariate k ρ j := wlsCovariate_pos k ρ j
  have hcov_le : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
  have hs1_nonneg : 0 ≤ wlsS1 k ρ := wlsS1_nonneg hk0 ρ
  have hs1_le : wlsS1 k ρ ≤ 1 := wlsS1_le_one hk0 hρ.le
  have hdiff_abs : |wlsCovariate k ρ j - wlsS1 k ρ| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [wlsSlopeWeight_def, abs_div, abs_mul, abs_of_pos hw_pos, abs_of_pos hs2_pos]
  calc
    normWlsWeight k j * |wlsCovariate k ρ j - wlsS1 k ρ| / wlsS2 k ρ
        ≤ (2 / (k : ℝ)) * 1 / c := by
          refine div_le_div₀ (by positivity) ?_ hc hs2_k
          exact mul_le_mul hw_le hdiff_abs (abs_nonneg _) (by positivity)
    _ = (2 / c) / (k : ℝ) := by ring

/-- Uniform $O(1 / k)$ upper bound on the WLS intercept weights for $\rho < 0$ and $k \ge 8$. -/
theorem exists_pos_abs_wlsInterceptWeight_le {ρ : ℝ} (hρ : ρ < 0) :
    ∃ C > 0, ∀ k : ℕ, 8 ≤ k → ∀ j : Fin k, |wlsInterceptWeight k ρ j| ≤ C / (k : ℝ) := by
  obtain ⟨c, hc, hs2⟩ := exists_pos_le_wlsS2 hρ
  refine ⟨2 * (1 + 1 / c), by positivity, fun k hk j ↦ ?_⟩
  have hk0 : 0 < k := by omega
  have hs2_k : c ≤ wlsS2 k ρ := hs2 k hk
  have hs2_pos : 0 < wlsS2 k ρ := lt_of_lt_of_le hc hs2_k
  have hw_pos : 0 < normWlsWeight k j := normWlsWeight_pos hk0 j
  have hw_le : normWlsWeight k j ≤ 2 / (k : ℝ) := normWlsWeight_le_two_div hk0 j
  have hcov_pos : 0 < wlsCovariate k ρ j := wlsCovariate_pos k ρ j
  have hcov_le : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
  have hs1_nonneg : 0 ≤ wlsS1 k ρ := wlsS1_nonneg hk0 ρ
  have hs1_le : wlsS1 k ρ ≤ 1 := wlsS1_le_one hk0 hρ.le
  have hnum_abs : |wlsS1 k ρ ^ 2 - wlsS1 k ρ * wlsCovariate k ρ j| ≤ 1 := by
    have hnonneg1 : 0 ≤ wlsS1 k ρ ^ 2 := sq_nonneg _
    have hle1 : wlsS1 k ρ ^ 2 ≤ 1 := by nlinarith
    have hnonneg2 : 0 ≤ wlsS1 k ρ * wlsCovariate k ρ j := mul_nonneg hs1_nonneg hcov_pos.le
    have hle2 : wlsS1 k ρ * wlsCovariate k ρ j ≤ 1 := by nlinarith
    rw [abs_le]
    constructor <;> linarith
  have hfac_abs :
      |1 + (wlsS1 k ρ ^ 2 - wlsS1 k ρ * wlsCovariate k ρ j) / wlsS2 k ρ| ≤ 1 + 1 / c := by
    calc
      |1 + (wlsS1 k ρ ^ 2 - wlsS1 k ρ * wlsCovariate k ρ j) / wlsS2 k ρ|
          ≤ |(1 : ℝ)| + |(wlsS1 k ρ ^ 2 - wlsS1 k ρ * wlsCovariate k ρ j) / wlsS2 k ρ| :=
            abs_add_le _ _
      _ = 1 + |wlsS1 k ρ ^ 2 - wlsS1 k ρ * wlsCovariate k ρ j| / wlsS2 k ρ := by
            rw [abs_one, abs_div, abs_of_pos hs2_pos]
      _ ≤ 1 + 1 / c := by
            gcongr
  rw [wlsInterceptWeight_def, abs_mul, abs_of_pos hw_pos]
  calc
    normWlsWeight k j * |1 + (wlsS1 k ρ ^ 2 - wlsS1 k ρ * wlsCovariate k ρ j) / wlsS2 k ρ|
        ≤ (2 / (k : ℝ)) * (1 + 1 / c) :=
          mul_le_mul hw_le hfac_abs (abs_nonneg _) (by positivity)
    _ = 2 * (1 + 1 / c) / (k : ℝ) := by ring

/-- Cauchy--Schwarz lower bound $\sum_{j=0}^{k-1} w_{k,j}^2 \ge 1 / k$ on the squared intercept
weights for all $k \ge 1$. -/
theorem one_div_le_sum_wlsInterceptWeight_sq {k : ℕ} (hk : 0 < k) (ρ : ℝ) :
    1 / (k : ℝ) ≤ ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnonneg : 0 ≤ ∑ j : Fin k, (wlsInterceptWeight k ρ j - 1 / (k : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : (∑ j : Fin k, (wlsInterceptWeight k ρ j - 1 / (k : ℝ)) ^ 2) =
      (∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2) - 1 / (k : ℝ) := by
    calc
      (∑ j : Fin k, (wlsInterceptWeight k ρ j - 1 / (k : ℝ)) ^ 2)
          = ∑ j : Fin k,
              (wlsInterceptWeight k ρ j ^ 2 - 2 * (1 / (k : ℝ)) * wlsInterceptWeight k ρ j +
                (1 / (k : ℝ)) ^ 2) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2) -
            2 * (1 / (k : ℝ)) * (∑ j : Fin k, wlsInterceptWeight k ρ j) +
            (k : ℝ) * (1 / (k : ℝ)) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2) - 1 / (k : ℝ) := by
            rw [sum_wlsInterceptWeight hk]
            have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
            field_simp
            ring
  linarith

/-! ### Sharp Repair of Lemma 4(ii): $L^2$ Identity and Consistency Rates -/

private theorem memLp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (∑ i ∈ s, f i) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Exact second-moment identity for $\hat{b}_{n,k}$ under independent exponential responses
$Z_j \sim \mathrm{Exp}((\gamma + b C_j(\rho))^{-1})$:
$$\mathbb{E}[\hat{b}_{n,k}^2] = b^2 + \sum_{j=0}^{k-1} \mathscr{M}_k(C_j)^2
(\gamma + b C_j(\rho))^2.$$ -/
theorem integral_sq_wlsSlopeEst_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 2 ≤ k) {ρ γ b : ℝ} (hρ : ρ ≠ 0)
    {Z : Fin k → Ω → ℝ}
    (hindep : iIndepFun Z P)
    (hlaw : ∀ j : Fin k, HasLaw (Z j) (expMeasure (γ + b * wlsCovariate k ρ j)⁻¹) P)
    (hpos : ∀ j : Fin k, 0 < γ + b * wlsCovariate k ρ j) :
    ∫ ω, (wlsSlopeEst k ρ (fun j ↦ Z j ω)) ^ 2 ∂P =
      b ^ 2 + ∑ j : Fin k, wlsSlopeWeight k ρ j ^ 2 * (γ + b * wlsCovariate k ρ j) ^ 2 := by
  have hk0 : 0 < k := by omega
  have hs2 : wlsS2 k ρ ≠ 0 := (wlsS2_pos hk hρ).ne'
  set S : Ω → ℝ := fun ω ↦ wlsSlopeEst k ρ (fun j ↦ Z j ω)
  have hS_eq : S = ∑ j ∈ (Finset.univ : Finset (Fin k)), fun ω ↦ wlsSlopeWeight k ρ j * Z j ω := by
    ext ω
    simp [S, wlsSlopeEst_eq_sum]
  have hZ_mem : ∀ j : Fin k, MemLp (Z j) 2 P := fun j ↦
    (hlaw j).memLp (TauCeti.Probability.memLp_id_expMeasure (inv_pos.mpr (hpos j)))
  have hS_mem : MemLp S 2 P := by
    rw [hS_eq]
    exact memLp_finset_sum_fun _ fun j _ ↦ (hZ_mem j).const_mul _
  have hS_mean : ∫ ω, S ω ∂P = b := by
    refine integral_wlsSlopeEst (γ := γ) hk0 hs2
      (fun j ↦ (hZ_mem j).integrable one_le_two) fun j ↦ ?_
    exact integral_of_hasLaw_expMeasure (hpos j) (hlaw j)
  have hindep_mul : iIndepFun (fun j : Fin k ↦ fun ω ↦ wlsSlopeWeight k ρ j * Z j ω) P :=
    hindep.comp (fun j x ↦ wlsSlopeWeight k ρ j * x) fun _ ↦ measurable_const_mul _
  have hS_var : variance S P =
      ∑ j : Fin k, wlsSlopeWeight k ρ j ^ 2 * (γ + b * wlsCovariate k ρ j) ^ 2 := by
    rw [hS_eq, IndepFun.variance_sum (fun j _ ↦ (hZ_mem j).const_mul _)
      fun _ _ _ _ hij ↦ hindep_mul.indepFun hij]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [variance_const_mul, variance_of_hasLaw_expMeasure (hpos j) (hlaw j)]
  have hvar_sub := variance_eq_sub hS_mem
  change variance S P = ∫ ω, S ω ^ 2 ∂P - (∫ ω, S ω ∂P) ^ 2 at hvar_sub
  rw [hS_mean] at hvar_sub
  change ∫ ω, S ω ^ 2 ∂P = b ^ 2 + _
  linarith

private theorem eventually_integral_sq_wlsSlopeEst_le {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hindep : ∀ k, iIndepFun (Z k) (P k))
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k)) :
    ∃ C > 0, ∀ᶠ k in atTop,
      ∫ ω, (wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2 ∂(P k) ≤
        b k ^ 2 + 4 * C ^ 2 * γ ^ 2 / (k : ℝ) := by
  obtain ⟨C, hC, hW⟩ := exists_pos_abs_wlsSlopeWeight_le hρ
  refine ⟨C, hC, ?_⟩
  have hb_small : ∀ᶠ k in atTop, |b k| ≤ γ / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hb).eventually (Iic_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 8, hlaw, hb_small] with k hk8 hlaw_k hbk
  have hk0 : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hpos : ∀ j : Fin k, 0 < γ + b k * wlsCovariate k ρ j := fun j ↦ by
    have hcov_pos : 0 < wlsCovariate k ρ j := wlsCovariate_pos k ρ j
    have hcov_le : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
    have habs_le : |b k * wlsCovariate k ρ j| ≤ γ / 2 := by
      rw [abs_mul, abs_of_pos hcov_pos]
      nlinarith
    linarith [(abs_le.mp habs_le).1]
  have hupper : ∀ j : Fin k, γ + b k * wlsCovariate k ρ j ≤ 2 * γ := fun j ↦ by
    have hcov_pos : 0 < wlsCovariate k ρ j := wlsCovariate_pos k ρ j
    have hcov_le : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
    have habs_le : |b k * wlsCovariate k ρ j| ≤ γ / 2 := by
      rw [abs_mul, abs_of_pos hcov_pos]
      nlinarith
    linarith [(abs_le.mp habs_le).2]
  rw [integral_sq_wlsSlopeEst_of_exp (by omega) hρ.ne (hindep k) hlaw_k hpos]
  gcongr
  calc
    (∑ j : Fin k, wlsSlopeWeight k ρ j ^ 2 * (γ + b k * wlsCovariate k ρ j) ^ 2)
        ≤ ∑ _j : Fin k, (C / (k : ℝ)) ^ 2 * (2 * γ) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hw_sq : wlsSlopeWeight k ρ j ^ 2 ≤ (C / (k : ℝ)) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hW k hk8 j) 2
          have hμ_sq : (γ + b k * wlsCovariate k ρ j) ^ 2 ≤ (2 * γ) ^ 2 :=
            pow_le_pow_left₀ (hpos j).le (hupper j) 2
          exact mul_le_mul hw_sq hμ_sq (sq_nonneg _) (sq_nonneg _)
    _ = (k : ℝ) * ((C / (k : ℝ)) ^ 2 * (2 * γ) ^ 2) := by
          simp [nsmul_eq_mul]
    _ = 4 * C ^ 2 * γ ^ 2 / (k : ℝ) := by
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          field_simp
          ring

private theorem tendsto_measureReal_abs_of_tendsto_integral_sq {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {X : ∀ k, Ω k → ℝ}
    (hmeas : ∀ᶠ k in atTop, AEMeasurable (X k) (P k))
    (hint : ∀ᶠ k in atTop, Integrable (fun ω ↦ X k ω ^ 2) (P k))
    (hL2 : Tendsto (fun k ↦ ∫ ω, X k ω ^ 2 ∂(P k)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (P k).real {ω | ε ≤ |X k ω|}) atTop (𝓝 0) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hbound : ∀ᶠ k in atTop,
      (P k).real {ω | ε ≤ |X k ω|} ≤ (∫ ω, X k ω ^ 2 ∂(P k)) / ε ^ 2 := by
    filter_upwards [hmeas, hint] with k _ hk_int
    have hsub : {ω | ε ≤ |X k ω|} ⊆ {ω | ε ^ 2 ≤ X k ω ^ 2} := fun ω hω ↦
      (pow_le_pow_left₀ hε.le hω 2).trans_eq (sq_abs (X k ω))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ sq_nonneg (X k ω)) hk_int (ε ^ 2)
    have hmono : (P k).real {ω | ε ≤ |X k ω|} ≤ (P k).real {ω | ε ^ 2 ≤ X k ω ^ 2} :=
      measureReal_mono hsub
    rw [le_div_iff₀' hε2]
    nlinarith
  have hlim_rhs : Tendsto (fun k ↦ (∫ ω, X k ω ^ 2 ∂(P k)) / ε ^ 2) atTop (𝓝 0) := by
    simpa using hL2.div_const (ε ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

private theorem eventually_aemeasurable_wlsSlopeEst {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    {ρ γ : ℝ} {b : ℕ → ℝ} {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k)) :
    ∀ᶠ k in atTop, AEMeasurable (fun ω ↦ wlsSlopeEst k ρ (fun j ↦ Z k j ω)) (P k) := by
  filter_upwards [hlaw] with k hlaw_k
  have hsum_eq : (fun ω ↦ wlsSlopeEst k ρ (fun j ↦ Z k j ω)) =
      (fun ω ↦ ∑ j ∈ (Finset.univ : Finset (Fin k)), wlsSlopeWeight k ρ j * Z k j ω) := by
    ext ω
    exact wlsSlopeEst_eq_sum k ρ (fun j ↦ Z k j ω)
  rw [hsum_eq]
  exact Finset.aemeasurable_fun_sum _ fun j _ ↦ aemeasurable_const.mul (hlaw_k j).aemeasurable

private theorem eventually_integrable_sq_wlsSlopeEst {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k)) :
    ∀ᶠ k in atTop, Integrable (fun ω ↦ (wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2) (P k) := by
  have hb_small : ∀ᶠ k in atTop, |b k| ≤ γ / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hb).eventually (Iic_mem_nhds (by positivity))
  filter_upwards [hlaw, hb_small] with k hlaw_k hbk
  have hpos : ∀ j : Fin k, 0 < γ + b k * wlsCovariate k ρ j := fun j ↦ by
    have hcov_pos : 0 < wlsCovariate k ρ j := wlsCovariate_pos k ρ j
    have hcov_le : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
    have habs_le : |b k * wlsCovariate k ρ j| ≤ γ / 2 := by
      rw [abs_mul, abs_of_pos hcov_pos]
      nlinarith
    linarith [(abs_le.mp habs_le).1]
  have hsum_eq : (fun ω ↦ wlsSlopeEst k ρ (fun j ↦ Z k j ω)) =
      ∑ j ∈ (Finset.univ : Finset (Fin k)), fun ω ↦ wlsSlopeWeight k ρ j * Z k j ω := by
    ext ω
    simp [wlsSlopeEst_eq_sum]
  have hZ_mem : ∀ j : Fin k, MemLp (Z k j) 2 (P k) := fun j ↦
    (hlaw_k j).memLp (TauCeti.Probability.memLp_id_expMeasure (inv_pos.mpr (hpos j)))
  have hS_mem : MemLp (fun ω ↦ wlsSlopeEst k ρ (fun j ↦ Z k j ω)) 2 (P k) := by
    rw [hsum_eq]
    exact memLp_finset_sum_fun _ fun j _ ↦ (hZ_mem j).const_mul _
  exact hS_mem.integrable_sq

/-- Weak consistency $\hat{b}_{n,k} \to_p 0$ across possibly varying probability spaces
$(\Omega_k, P_k)$ under independent exponential responses (sharp repair of Lemma 4(ii),
`(ii)`, at rate $\alpha = 0$). -/
theorem tendsto_measureReal_abs_wlsSlopeEst_of_exp {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hindep : ∀ k, iIndepFun (Z k) (P k))
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (P k).real {ω | ε ≤ |wlsSlopeEst k ρ (fun j ↦ Z k j ω)|}) atTop (𝓝 0) := by
  obtain ⟨C, _, hL2_le⟩ := eventually_integral_sq_wlsSlopeEst_le hγ hρ hb hindep hlaw
  have hL2_zero : Tendsto (fun k ↦ ∫ ω, (wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2 ∂(P k))
      atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun k : ℕ ↦ b k ^ 2 + 4 * C ^ 2 * γ ^ 2 / (k : ℝ)) atTop (𝓝 0) := by
      have hb2 : Tendsto (fun k : ℕ ↦ b k ^ 2) atTop (𝓝 (0 ^ 2)) := hb.pow 2
      rw [zero_pow two_ne_zero] at hb2
      have hk_lim : Tendsto (fun k : ℕ ↦ 4 * C ^ 2 * γ ^ 2 / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using hb2.add hk_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ hL2_le
    exact Eventually.of_forall fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _
  exact tendsto_measureReal_abs_of_tendsto_integral_sq
    (eventually_aemeasurable_wlsSlopeEst hlaw)
    (eventually_integrable_sq_wlsSlopeEst hγ hρ hb hlaw) hL2_zero hε

/-- **Sharp repair of Lemma 4(ii)** (`(ii)`): on a fixed probability space $(\Omega, P)$,
$\hat{b}_{n,k} \to_p 0$ as $k \to \infty$ whenever $b_{n,k} \to 0$. -/
theorem tendstoInMeasure_wlsSlopeEst_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω → ℝ}
    (hindep : ∀ k, iIndepFun (Z k) P)
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) P) :
    TendstoInMeasure P (fun k ω ↦ wlsSlopeEst k ρ (fun j ↦ Z k j ω)) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simpa [Real.norm_eq_abs] using
    tendsto_measureReal_abs_wlsSlopeEst_of_exp (P := fun _ ↦ P) hγ hρ hb hindep hlaw hε

/-- Sharp polynomial rate $k^\alpha \hat{b}_{n,k} \to_p 0$ across varying probability spaces
$(\Omega_k, P_k)$ for every $\alpha < 1 / 2$ whenever $k^\alpha b_{n,k} \to 0$ and
$b_{n,k} \to 0$ (sharp repair of Lemma 4(ii), `(ii)`). -/
theorem tendsto_measureReal_rpow_mul_wlsSlopeEst_of_exp {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {γ ρ α : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    (hα : α < 1 / 2) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hbα : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α * b k) atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hindep : ∀ k, iIndepFun (Z k) (P k))
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ (P k).real {ω | ε ≤ |(k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)|})
      atTop (𝓝 0) := by
  obtain ⟨C, _, hL2_le⟩ := eventually_integral_sq_wlsSlopeEst_le hγ hρ hb hindep hlaw
  have hmeas : ∀ᶠ (k : ℕ) in atTop,
      AEMeasurable (fun ω ↦ (k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)) (P k) := by
    filter_upwards [eventually_aemeasurable_wlsSlopeEst hlaw] with k hk
    exact aemeasurable_const.mul hk
  have hint : ∀ᶠ (k : ℕ) in atTop,
      Integrable (fun ω ↦ ((k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2) (P k) := by
    filter_upwards [eventually_integrable_sq_wlsSlopeEst hγ hρ hb hlaw] with k hk
    have hfun : (fun ω ↦ ((k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2) =
        (fun ω ↦ ((k : ℝ) ^ α) ^ 2 * (wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2) := by
      ext ω
      ring
    rw [hfun]
    exact hk.const_mul _
  have hL2_bound : ∀ᶠ k in atTop,
      ∫ ω, ((k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2 ∂(P k) ≤
        ((k : ℝ) ^ α * b k) ^ 2 + 4 * C ^ 2 * γ ^ 2 * (k : ℝ) ^ (2 * α - 1) := by
    filter_upwards [eventually_ge_atTop 1, hL2_le] with k hk1 hk_le
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpull : (∫ ω, ((k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2 ∂(P k)) =
        ((k : ℝ) ^ α) ^ 2 * ∫ ω, (wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2 ∂(P k) := by
      have hfun : (fun ω ↦ ((k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2) =
          (fun ω ↦ ((k : ℝ) ^ α) ^ 2 * (wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2) := by
        ext ω
        ring
      rw [hfun, integral_const_mul]
    rw [hpull]
    have hpow_alg : ((k : ℝ) ^ α) ^ 2 * (b k ^ 2 + 4 * C ^ 2 * γ ^ 2 / (k : ℝ)) =
        ((k : ℝ) ^ α * b k) ^ 2 + 4 * C ^ 2 * γ ^ 2 * (k : ℝ) ^ (2 * α - 1) := by
      have h1 : ((k : ℝ) ^ α) ^ 2 = (k : ℝ) ^ (2 * α) := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ α) 2, ← Real.rpow_mul hk_pos.le]
        congr 1
        ring
      have h2 : (k : ℝ) ^ (2 * α) / (k : ℝ) = (k : ℝ) ^ (2 * α - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hk_pos]
        congr 1
      calc
        ((k : ℝ) ^ α) ^ 2 * (b k ^ 2 + 4 * C ^ 2 * γ ^ 2 / (k : ℝ))
            = ((k : ℝ) ^ α * b k) ^ 2 + 4 * C ^ 2 * γ ^ 2 * (((k : ℝ) ^ α) ^ 2 / (k : ℝ)) := by
              ring
        _ = ((k : ℝ) ^ α * b k) ^ 2 + 4 * C ^ 2 * γ ^ 2 * (k : ℝ) ^ (2 * α - 1) := by
              rw [h1, h2]
    calc
      ((k : ℝ) ^ α) ^ 2 * ∫ ω, (wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2 ∂(P k)
          ≤ ((k : ℝ) ^ α) ^ 2 * (b k ^ 2 + 4 * C ^ 2 * γ ^ 2 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_le (sq_nonneg _)
      _ = ((k : ℝ) ^ α * b k) ^ 2 + 4 * C ^ 2 * γ ^ 2 * (k : ℝ) ^ (2 * α - 1) := hpow_alg
  have hL2_zero : Tendsto
      (fun k : ℕ ↦ ∫ ω, ((k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)) ^ 2 ∂(P k))
      atTop (𝓝 0) := by
    have hlim_rhs : Tendsto
        (fun k : ℕ ↦ ((k : ℝ) ^ α * b k) ^ 2 + 4 * C ^ 2 * γ ^ 2 * (k : ℝ) ^ (2 * α - 1))
        atTop (𝓝 0) := by
      have hbα2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ α * b k) ^ 2) atTop (𝓝 (0 ^ 2)) := hbα.pow 2
      rw [zero_pow two_ne_zero] at hbα2
      have hrpow_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (2 * α - 1)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * α - 1))).comp
          tendsto_natCast_atTop_atTop).congr fun k ↦ by
            dsimp [Function.comp]
            congr 1
            ring
      simpa using hbα2.add (hrpow_lim.const_mul (4 * C ^ 2 * γ ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ hL2_bound
    exact Eventually.of_forall fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _
  exact tendsto_measureReal_abs_of_tendsto_integral_sq hmeas hint hL2_zero hε

/-- **Sharp repair of Lemma 4(ii)** (`(ii)`): on a fixed probability space $(\Omega, P)$,
$k^\alpha \hat{b}_{n,k} \to_p 0$ as $k \to \infty$ for every $\alpha < 1 / 2$ whenever
$k^\alpha b_{n,k} \to 0$ and $b_{n,k} \to 0$. -/
theorem tendstoInMeasure_rpow_mul_wlsSlopeEst_of_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ ρ α : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    (hα : α < 1 / 2) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hbα : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α * b k) atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω → ℝ}
    (hindep : ∀ k, iIndepFun (Z k) P)
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) P) :
    TendstoInMeasure P (fun (k : ℕ) ω ↦ (k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)) atTop
      (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simpa [Real.norm_eq_abs] using
    tendsto_measureReal_rpow_mul_wlsSlopeEst_of_exp (P := fun _ ↦ P) hγ hρ hα hb hbα hindep hlaw hε

/-! ### Lemma 5: Asymptotic Response Variance and Lyapunov Condition -/

/-- **Lemma 5(i), expectation** (`(i)`): along any index sequence
$j_k \in \mathrm{Fin}\,(k + 1)$, $\mathbb{E}[Z_{k+1, j_k}] \to \gamma$ as $k \to \infty$. -/
theorem tendsto_integral_exp_response {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k))
    (idx : (k : ℕ) → Fin (k + 1)) :
    Tendsto (fun k ↦ ∫ ω, Z (k + 1) (idx k) ω ∂(P (k + 1))) atTop (𝓝 γ) := by
  have hshift : Tendsto (fun k : ℕ ↦ k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hb_shift : Tendsto (fun k : ℕ ↦ b (k + 1)) atTop (𝓝 0) := hb.comp hshift
  have hlaw_shift : ∀ᶠ k in atTop,
      ∀ j : Fin (k + 1),
        HasLaw (Z (k + 1) j) (expMeasure (γ + b (k + 1) * wlsCovariate (k + 1) ρ j)⁻¹)
          (P (k + 1)) :=
    hshift.eventually hlaw
  have hb_small : ∀ᶠ k in atTop, |b (k + 1)| ≤ γ / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hb_shift).eventually (Iic_mem_nhds (by positivity))
  have hmean_eq : (fun k ↦ ∫ ω, Z (k + 1) (idx k) ω ∂(P (k + 1))) =ᶠ[atTop]
      (fun k ↦ γ + b (k + 1) * wlsCovariate (k + 1) ρ (idx k)) := by
    filter_upwards [hlaw_shift, hb_small] with k hlaw_k hbk
    have hcov_pos : 0 < wlsCovariate (k + 1) ρ (idx k) := wlsCovariate_pos (k + 1) ρ (idx k)
    have hcov_le : wlsCovariate (k + 1) ρ (idx k) ≤ 1 := wlsCovariate_le_one hρ.le (idx k)
    have hpos : 0 < γ + b (k + 1) * wlsCovariate (k + 1) ρ (idx k) := by
      have habs_le : |b (k + 1) * wlsCovariate (k + 1) ρ (idx k)| ≤ γ / 2 := by
        rw [abs_mul, abs_of_pos hcov_pos]
        nlinarith
      linarith [(abs_le.mp habs_le).1]
    exact integral_of_hasLaw_expMeasure hpos (hlaw_k (idx k))
  have hterm_zero :
      Tendsto (fun k : ℕ ↦ b (k + 1) * wlsCovariate (k + 1) ρ (idx k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_zero_iff_norm_tendsto_zero.mp hb_shift) ?_ ?_
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · refine Eventually.of_forall fun k ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (wlsCovariate_pos (k + 1) ρ (idx k))]
      exact mul_le_of_le_one_right (abs_nonneg _) (wlsCovariate_le_one hρ.le (idx k))
  have hlim :
      Tendsto (fun k : ℕ ↦ γ + b (k + 1) * wlsCovariate (k + 1) ρ (idx k)) atTop (𝓝 γ) := by
    simpa using (tendsto_const_nhds (x := γ)).add hterm_zero
  exact hlim.congr' hmean_eq.symm

/-- **Lemma 5(i), variance** (`(i)`): along any index sequence
$j_k \in \mathrm{Fin}\,(k + 1)$, $\mathrm{Var}(Z_{k+1, j_k}) \to \gamma^2$ as $k \to \infty$. -/
theorem tendsto_variance_exp_response {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k))
    (idx : (k : ℕ) → Fin (k + 1)) :
    Tendsto (fun k ↦ variance (Z (k + 1) (idx k)) (P (k + 1))) atTop (𝓝 (γ ^ 2)) := by
  have hshift : Tendsto (fun k : ℕ ↦ k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hb_shift : Tendsto (fun k : ℕ ↦ b (k + 1)) atTop (𝓝 0) := hb.comp hshift
  have hlaw_shift : ∀ᶠ k in atTop,
      ∀ j : Fin (k + 1),
        HasLaw (Z (k + 1) j) (expMeasure (γ + b (k + 1) * wlsCovariate (k + 1) ρ j)⁻¹)
          (P (k + 1)) :=
    hshift.eventually hlaw
  have hb_small : ∀ᶠ k in atTop, |b (k + 1)| ≤ γ / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hb_shift).eventually (Iic_mem_nhds (by positivity))
  have hvar_eq : (fun k ↦ variance (Z (k + 1) (idx k)) (P (k + 1))) =ᶠ[atTop]
      (fun k ↦ (γ + b (k + 1) * wlsCovariate (k + 1) ρ (idx k)) ^ 2) := by
    filter_upwards [hlaw_shift, hb_small] with k hlaw_k hbk
    have hcov_pos : 0 < wlsCovariate (k + 1) ρ (idx k) := wlsCovariate_pos (k + 1) ρ (idx k)
    have hcov_le : wlsCovariate (k + 1) ρ (idx k) ≤ 1 := wlsCovariate_le_one hρ.le (idx k)
    have hpos : 0 < γ + b (k + 1) * wlsCovariate (k + 1) ρ (idx k) := by
      have habs_le : |b (k + 1) * wlsCovariate (k + 1) ρ (idx k)| ≤ γ / 2 := by
        rw [abs_mul, abs_of_pos hcov_pos]
        nlinarith
      linarith [(abs_le.mp habs_le).1]
    exact variance_of_hasLaw_expMeasure hpos (hlaw_k (idx k))
  have hterm_zero :
      Tendsto (fun k : ℕ ↦ b (k + 1) * wlsCovariate (k + 1) ρ (idx k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_zero_iff_norm_tendsto_zero.mp hb_shift) ?_ ?_
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · refine Eventually.of_forall fun k ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (wlsCovariate_pos (k + 1) ρ (idx k))]
      exact mul_le_of_le_one_right (abs_nonneg _) (wlsCovariate_le_one hρ.le (idx k))
  have hlim :
      Tendsto (fun k : ℕ ↦ (γ + b (k + 1) * wlsCovariate (k + 1) ρ (idx k)) ^ 2) atTop
        (𝓝 (γ ^ 2)) := by
    simpa using ((tendsto_const_nhds (x := γ)).add hterm_zero).pow 2
  exact hlim.congr' hvar_eq.symm

/-- **Lemma 5(ii), unweighted form** (`(ii)`, `WLS-April9-2022.tex:540-541`): Lyapunov's
condition holds with $\delta = 1$ for the unweighted centered exponential responses
$T_{k, j} = Z_{k, j} - \mu_{k, j}$ and $S_k^2 = \sum_{j=0}^{k-1} \mathrm{Var}(Z_{k, j})$:
$$\lim_{k \to \infty} \frac{1}{(S_k^2)^{(2 + 1)/2}}
\sum_{j=0}^{k-1} \mathbb{E}\bigl[|Z_{k, j} - \mu_{k, j}|^{2 + 1}\bigr] = 0.$$ -/
theorem tendsto_lyapunov_unweighted_sum {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k)) :
    let S2 : ℕ → ℝ := fun k ↦ ∑ j : Fin k, variance (Z k j) (P k)
    Tendsto (fun k ↦
        (S2 k ^ ((2 + (1 : ℝ)) / 2))⁻¹ *
          ∑ j : Fin k,
            ∫ ω, |Z k j ω - (γ + b k * wlsCovariate k ρ j)| ^ (2 + (1 : ℝ)) ∂(P k))
      atTop (𝓝 0) := by
  intro S2
  have hb_small : ∀ᶠ k in atTop, |b k| ≤ γ / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hb).eventually (Iic_mem_nhds (by positivity))
  set K0 : ℝ := (γ ^ 2 / 4) ^ (-((2 + (1 : ℝ)) / 2)) * (448 * γ ^ 3)
  have hbound : ∀ᶠ k in atTop,
      (S2 k ^ ((2 + (1 : ℝ)) / 2))⁻¹ *
        ∑ j : Fin k,
          ∫ ω, |Z k j ω - (γ + b k * wlsCovariate k ρ j)| ^ (2 + (1 : ℝ)) ∂(P k) ≤
      K0 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hlaw, hb_small] with k hk1 hlaw_k hbk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hμ_bounds : ∀ j : Fin k,
        γ / 2 ≤ γ + b k * wlsCovariate k ρ j ∧ γ + b k * wlsCovariate k ρ j ≤ 2 * γ := fun j ↦ by
      have hcov_pos : 0 < wlsCovariate k ρ j := wlsCovariate_pos k ρ j
      have hcov_le : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
      have habs_le : |b k * wlsCovariate k ρ j| ≤ γ / 2 := by
        rw [abs_mul, abs_of_pos hcov_pos]
        nlinarith
      exact ⟨by linarith [(abs_le.mp habs_le).1], by linarith [(abs_le.mp habs_le).2]⟩
    have hS2_ge : (γ ^ 2 / 4) * (k : ℝ) ≤ S2 k := by
      have hvar_j : ∀ j : Fin k, γ ^ 2 / 4 ≤ variance (Z k j) (P k) := fun j ↦ by
        obtain ⟨hlow, _⟩ := hμ_bounds j
        rw [variance_of_hasLaw_expMeasure (by linarith) (hlaw_k j)]
        nlinarith
      calc
        (γ ^ 2 / 4) * (k : ℝ) = ∑ _j : Fin k, (γ ^ 2 / 4) := by
          simp [nsmul_eq_mul, mul_comm]
        _ ≤ S2 k := Finset.sum_le_sum fun j _ ↦ hvar_j j
    have hS2_pos : 0 < S2 k := lt_of_lt_of_le (by positivity) hS2_ge
    have hden_le : (S2 k ^ ((2 + (1 : ℝ)) / 2))⁻¹ ≤
        (γ ^ 2 / 4) ^ (-((2 + (1 : ℝ)) / 2)) * (k : ℝ) ^ (-((2 + (1 : ℝ)) / 2)) := by
      have hpow_le :
          ((γ ^ 2 / 4) * (k : ℝ)) ^ ((2 + (1 : ℝ)) / 2) ≤ S2 k ^ ((2 + (1 : ℝ)) / 2) :=
        Real.rpow_le_rpow (by positivity) hS2_ge (by norm_num)
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow_le
      have hrewrite :
          (((γ ^ 2 / 4) * (k : ℝ)) ^ ((2 + (1 : ℝ)) / 2))⁻¹ =
            (γ ^ 2 / 4) ^ (-((2 + (1 : ℝ)) / 2)) * (k : ℝ) ^ (-((2 + (1 : ℝ)) / 2)) := by
        rw [Real.mul_rpow (by positivity) hk_pos.le, mul_inv,
          ← Real.rpow_neg (by positivity), ← Real.rpow_neg hk_pos.le]
      linarith
    have hnum_le :
        (∑ j : Fin k,
            ∫ ω, |Z k j ω - (γ + b k * wlsCovariate k ρ j)| ^ (2 + (1 : ℝ)) ∂(P k)) ≤
          (448 * γ ^ 3) * (k : ℝ) := by
      have hterm_j : ∀ j : Fin k,
          ∫ ω, |Z k j ω - (γ + b k * wlsCovariate k ρ j)| ^ (2 + (1 : ℝ)) ∂(P k) ≤
            448 * γ ^ 3 := fun j ↦ by
        obtain ⟨hlow, hhigh⟩ := hμ_bounds j
        have hpos : 0 < γ + b k * wlsCovariate k ρ j := by linarith
        have h3 : (2 + (1 : ℝ)) = (3 : ℝ) := by norm_num
        rw [h3]
        calc
          ∫ ω, |Z k j ω - (γ + b k * wlsCovariate k ρ j)| ^ (3 : ℝ) ∂(P k)
              ≤ 56 * (γ + b k * wlsCovariate k ρ j) ^ 3 :=
                integral_abs_sub_pow_three_le_of_hasLaw_expMeasure hpos (hlaw_k j)
          _ ≤ 56 * (2 * γ) ^ 3 := by gcongr
          _ = 448 * γ ^ 3 := by ring
      calc
        (∑ j : Fin k,
            ∫ ω, |Z k j ω - (γ + b k * wlsCovariate k ρ j)| ^ (2 + (1 : ℝ)) ∂(P k))
            ≤ ∑ _j : Fin k, (448 * γ ^ 3) := Finset.sum_le_sum fun j _ ↦ hterm_j j
        _ = (448 * γ ^ 3) * (k : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    have hnum_nonneg :
        0 ≤ ∑ j : Fin k,
          ∫ ω, |Z k j ω - (γ + b k * wlsCovariate k ρ j)| ^ (2 + (1 : ℝ)) ∂(P k) :=
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _
    calc
      (S2 k ^ ((2 + (1 : ℝ)) / 2))⁻¹ *
          ∑ j : Fin k,
            ∫ ω, |Z k j ω - (γ + b k * wlsCovariate k ρ j)| ^ (2 + (1 : ℝ)) ∂(P k)
          ≤ ((γ ^ 2 / 4) ^ (-((2 + (1 : ℝ)) / 2)) * (k : ℝ) ^ (-((2 + (1 : ℝ)) / 2))) *
              ((448 * γ ^ 3) * (k : ℝ)) :=
            mul_le_mul hden_le hnum_le hnum_nonneg (by positivity)
      _ = K0 * ((k : ℝ) ^ (-((2 + (1 : ℝ)) / 2)) * (k : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]
            dsimp [K0]
            ring
      _ = K0 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hk_pos]
            congr 2
            norm_num
  have hlim_rhs : Tendsto (fun k : ℕ ↦ K0 * (k : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop
    simpa using hrpow.const_mul K0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ hbound
  refine Eventually.of_forall fun k ↦ mul_nonneg ?_ ?_
  · exact inv_nonneg.mpr (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ variance_nonneg _ _) _)
  · exact Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- **Lemma 5(ii), WLS-weighted form** (`(ii)`): Lyapunov's condition holds with
$\delta = 1$ for the weighted centered exponential responses
$Y_{k, j} = w_{k, j}(Z_{k, j} - \mu_{k, j})$, where $w_{k, j}$ are the WLS intercept weights and
$S_k^2 = \sum_{j=0}^{k-1} \mathrm{Var}(Y_{k, j})$:
$$\lim_{k \to \infty} \frac{1}{(S_k^2)^{(2 + 1)/2}}
\sum_{j=0}^{k-1} \mathbb{E}\bigl[|Y_{k, j}|^{2 + 1}\bigr] = 0.$$ -/
theorem tendsto_lyapunov_wls_sum {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k)) :
    let Y : (k : ℕ) → Fin k → Ω k → ℝ := fun k j ω ↦
      wlsInterceptWeight k ρ j * (Z k j ω - (γ + b k * wlsCovariate k ρ j))
    let S2 : ℕ → ℝ := fun k ↦ ∑ j : Fin k, variance (Y k j) (P k)
    Tendsto (fun k ↦
        (S2 k ^ ((2 + (1 : ℝ)) / 2))⁻¹ *
          ∑ j : Fin k, ∫ ω, |Y k j ω| ^ (2 + (1 : ℝ)) ∂(P k))
      atTop (𝓝 0) := by
  intro Y S2
  obtain ⟨C, hC, hW⟩ := exists_pos_abs_wlsInterceptWeight_le hρ
  have hb_small : ∀ᶠ k in atTop, |b k| ≤ γ / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hb).eventually (Iic_mem_nhds (by positivity))
  set K0 : ℝ := (γ ^ 2 / 4) ^ (-((2 + (1 : ℝ)) / 2)) * (448 * γ ^ 3 * C ^ 3)
  have hK0_nonneg : 0 ≤ K0 := by positivity
  have hbound : ∀ᶠ k in atTop,
      (S2 k ^ ((2 + (1 : ℝ)) / 2))⁻¹ *
        ∑ j : Fin k, ∫ ω, |Y k j ω| ^ (2 + (1 : ℝ)) ∂(P k) ≤
      K0 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 8, hlaw, hb_small] with k hk8 hlaw_k hbk
    have hk0 : 0 < k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hμ_bounds : ∀ j : Fin k,
        γ / 2 ≤ γ + b k * wlsCovariate k ρ j ∧ γ + b k * wlsCovariate k ρ j ≤ 2 * γ := fun j ↦ by
      have hcov_pos : 0 < wlsCovariate k ρ j := wlsCovariate_pos k ρ j
      have hcov_le : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
      have habs_le : |b k * wlsCovariate k ρ j| ≤ γ / 2 := by
        rw [abs_mul, abs_of_pos hcov_pos]
        nlinarith
      exact ⟨by linarith [(abs_le.mp habs_le).1], by linarith [(abs_le.mp habs_le).2]⟩
    have hS2_ge : γ ^ 2 / (4 * (k : ℝ)) ≤ S2 k := by
      have hvar_j : ∀ j : Fin k,
          (γ ^ 2 / 4) * wlsInterceptWeight k ρ j ^ 2 ≤ variance (Y k j) (P k) := fun j ↦ by
        obtain ⟨hlow, _⟩ := hμ_bounds j
        have hpos : 0 < γ + b k * wlsCovariate k ρ j := by linarith
        have hv : variance (Y k j) (P k) =
            wlsInterceptWeight k ρ j ^ 2 * (γ + b k * wlsCovariate k ρ j) ^ 2 := by
          dsimp [Y]
          rw [variance_const_mul,
            variance_sub_const (hlaw_k j).aemeasurable.aestronglyMeasurable _,
            variance_of_hasLaw_expMeasure hpos (hlaw_k j)]
        rw [hv]
        have hsq : γ ^ 2 / 4 ≤ (γ + b k * wlsCovariate k ρ j) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (wlsInterceptWeight k ρ j)]
      calc
        γ ^ 2 / (4 * (k : ℝ)) = (γ ^ 2 / 4) * (1 / (k : ℝ)) := by ring
        _ ≤ (γ ^ 2 / 4) * ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2 :=
              mul_le_mul_of_nonneg_left (one_div_le_sum_wlsInterceptWeight_sq hk0 ρ) (by positivity)
        _ = ∑ j : Fin k, (γ ^ 2 / 4) * wlsInterceptWeight k ρ j ^ 2 := Finset.mul_sum _ _ _
        _ ≤ S2 k := Finset.sum_le_sum fun j _ ↦ hvar_j j
    have hS2_pos : 0 < S2 k := lt_of_lt_of_le (by positivity) hS2_ge
    have hden_le : (S2 k ^ ((2 + (1 : ℝ)) / 2))⁻¹ ≤
        (γ ^ 2 / 4) ^ (-((2 + (1 : ℝ)) / 2)) * (k : ℝ) ^ ((2 + (1 : ℝ)) / 2) := by
      have hp_nonneg : 0 ≤ (2 + (1 : ℝ)) / 2 := by norm_num
      have hpow_le : (γ ^ 2 / (4 * (k : ℝ))) ^ ((2 + (1 : ℝ)) / 2) ≤ S2 k ^ ((2 + (1 : ℝ)) / 2) :=
        Real.rpow_le_rpow (by positivity) hS2_ge hp_nonneg
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow_le
      have hrewrite : ((γ ^ 2 / (4 * (k : ℝ))) ^ ((2 + (1 : ℝ)) / 2))⁻¹ =
          (γ ^ 2 / 4) ^ (-((2 + (1 : ℝ)) / 2)) * (k : ℝ) ^ ((2 + (1 : ℝ)) / 2) := by
        have hdiv_eq : γ ^ 2 / (4 * (k : ℝ)) = (γ ^ 2 / 4) / (k : ℝ) := by ring
        rw [hdiv_eq, Real.div_rpow (by positivity) hk_pos.le, inv_div, div_eq_mul_inv,
          ← Real.rpow_neg (by positivity), mul_comm]
      linarith
    have hnum_le : (∑ j : Fin k, ∫ ω, |Y k j ω| ^ (2 + (1 : ℝ)) ∂(P k)) ≤
        (448 * γ ^ 3 * C ^ 3) * (k : ℝ) ^ (-2 : ℝ) := by
      have hterm_j : ∀ j : Fin k,
          ∫ ω, |Y k j ω| ^ (2 + (1 : ℝ)) ∂(P k) ≤
            (C / (k : ℝ)) ^ (2 + (1 : ℝ)) * (448 * γ ^ 3) := fun j ↦ by
        obtain ⟨hlow, hhigh⟩ := hμ_bounds j
        have hpos : 0 < γ + b k * wlsCovariate k ρ j := by linarith
        have h3 : (2 + (1 : ℝ)) = (3 : ℝ) := by norm_num
        have hfactor : (fun ω ↦ |Y k j ω| ^ (2 + (1 : ℝ))) =
            (fun ω ↦ |wlsInterceptWeight k ρ j| ^ (2 + (1 : ℝ)) *
              |Z k j ω - (γ + b k * wlsCovariate k ρ j)| ^ (2 + (1 : ℝ))) := by
          ext ω
          dsimp [Y]
          rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        rw [hfactor, integral_const_mul]
        have hm3 : ∫ ω, |Z k j ω - (γ + b k * wlsCovariate k ρ j)| ^ (2 + (1 : ℝ)) ∂(P k) ≤
            448 * γ ^ 3 := by
          rw [h3]
          calc
            ∫ ω, |Z k j ω - (γ + b k * wlsCovariate k ρ j)| ^ (3 : ℝ) ∂(P k)
                ≤ 56 * (γ + b k * wlsCovariate k ρ j) ^ 3 :=
                  integral_abs_sub_pow_three_le_of_hasLaw_expMeasure hpos (hlaw_k j)
            _ ≤ 56 * (2 * γ) ^ 3 := by
                  gcongr
            _ = 448 * γ ^ 3 := by ring
        have hw_rpow : |wlsInterceptWeight k ρ j| ^ (2 + (1 : ℝ)) ≤
            (C / (k : ℝ)) ^ (2 + (1 : ℝ)) :=
          Real.rpow_le_rpow (abs_nonneg _) (hW k hk8 j) (by norm_num)
        exact mul_le_mul hw_rpow hm3
          (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      calc
        (∑ j : Fin k, ∫ ω, |Y k j ω| ^ (2 + (1 : ℝ)) ∂(P k))
            ≤ ∑ _j : Fin k, (C / (k : ℝ)) ^ (2 + (1 : ℝ)) * (448 * γ ^ 3) :=
              Finset.sum_le_sum fun j _ ↦ hterm_j j
        _ = (k : ℝ) * ((C / (k : ℝ)) ^ (3 : ℝ) * (448 * γ ^ 3)) := by
              have h3 : (2 + (1 : ℝ)) = (3 : ℝ) := by norm_num
              simp [nsmul_eq_mul, h3]
        _ = (448 * γ ^ 3 * C ^ 3) * (k : ℝ) ^ (-2 : ℝ) := by
              rw [Real.div_rpow hC.le hk_pos.le]
              have hC3 : C ^ (3 : ℝ) = C ^ 3 := by norm_cast
              have hk_inv3 : ((k : ℝ) ^ (3 : ℝ))⁻¹ = (k : ℝ) ^ (-3 : ℝ) := by
                rw [← Real.rpow_neg hk_pos.le]
              rw [hC3, div_eq_mul_inv, hk_inv3]
              calc
                (k : ℝ) * (C ^ 3 * (k : ℝ) ^ (-3 : ℝ) * (448 * γ ^ 3))
                    = (448 * γ ^ 3 * C ^ 3) * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-3 : ℝ)) := by
                      rw [Real.rpow_one]
                      ring
                _ = (448 * γ ^ 3 * C ^ 3) * (k : ℝ) ^ (-2 : ℝ) := by
                      rw [← Real.rpow_add hk_pos]
                      congr 1
                      norm_num
    have hnum_nonneg : 0 ≤ ∑ j : Fin k, ∫ ω, |Y k j ω| ^ (2 + (1 : ℝ)) ∂(P k) :=
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hden_nonneg : 0 ≤ (S2 k ^ ((2 + (1 : ℝ)) / 2))⁻¹ :=
      inv_nonneg.mpr (Real.rpow_nonneg hS2_pos.le _)
    calc
      (S2 k ^ ((2 + (1 : ℝ)) / 2))⁻¹ *
          ∑ j : Fin k, ∫ ω, |Y k j ω| ^ (2 + (1 : ℝ)) ∂(P k)
          ≤ ((γ ^ 2 / 4) ^ (-((2 + (1 : ℝ)) / 2)) * (k : ℝ) ^ ((2 + (1 : ℝ)) / 2)) *
              ((448 * γ ^ 3 * C ^ 3) * (k : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul hden_le hnum_le hnum_nonneg (by positivity)
      _ = K0 * ((k : ℝ) ^ ((2 + (1 : ℝ)) / 2) * (k : ℝ) ^ (-2 : ℝ)) := by
            dsimp [K0]
            ring
      _ = K0 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hk_pos]
            congr 2
            norm_num
  have hlim_rhs : Tendsto (fun k : ℕ ↦ K0 * (k : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop
    simpa using hrpow.const_mul K0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ hbound
  refine Eventually.of_forall fun k ↦ mul_nonneg ?_ ?_
  · exact inv_nonneg.mpr (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ variance_nonneg _ _) _)
  · exact Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _

end Papers.arxiv_2110_08570
