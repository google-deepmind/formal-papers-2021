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

public import Papers.arxiv_2110_08570.AsymptoticWeights
public import Papers.arxiv_2110_08570.SlopeAndLyapunov
public import Papers.arxiv_2110_08570.ExpRegressionNormality
public import Papers.arxiv_2110_08570.AsymptoticNormality
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Reduced-Bias WLS EVI Estimator: Counterexamples to Asymptotic Claims

This module constructs explicit, verified counterexamples under standard Lean axioms showing that
three asymptotic statements in Section 2.1 of Ocran, Minkah, and Doku-Amponsah, *A Reduced-bias
weighted least squares estimation of the Extreme Value Index* (`arXiv:2110.08570v2`), fail under
all standing assumptions of the paper:

1. **Counterexample 1 (``)**: at $\rho = -1 < 0$ and $k \ge 2$, the first slope weight
   satisfies $\mathscr{M}_k(C_1) = -12 / (k + 2)$, disproving the claimed uniform rate
   $\mathscr{M}_k(C_j) = O(1 / k^{1 + \omega})$ for any $\omega > 0$ (and in particular for
   $0 < \omega < 0.1$).
2. **Counterexample 2 (`(ii)`)**: under an i.i.d. unit-exponential sample
   $Z_j \sim \mathrm{Exp}(1)$ corresponding to the strict Pareto tail model ($\gamma = 1$,
   $\rho = -1 < 0$, $b_{n,k} = 0$, $\hat{\rho} \equiv -1$), the rescaled slope estimator
   $\sqrt{k}\hat{b}_{n,k}$ has limiting variance $96 / 5 > 0$ and converges in distribution to
   $\mathcal{N}(0, 96 / 5)$, so $\sqrt{k}\hat{b}_{n,k} \not\to_p 0$.
3. **Counterexample 3 (`` under `(E7)`)**: under the same strict Pareto model
   ($\gamma = 1$, $\rho = -1 < 0$, $b_{n,k} = 0$, $Z_j \sim \mathrm{Exp}(1)$), the rescaled
   variance $k\,\mathrm{Var}(\hat{\gamma}_{wls}^+)$ converges to $\sigma_{wls}^2(-1) = 24 / 5 \ne
   4 / 3$, and the Hill-scaled estimator $\sqrt{3k}(\hat{\gamma}_{wls}^+ - 1) / 2$ does **not**
   converge in distribution to $\mathcal{N}(0, 1)$, directly refuting equation `(E18)`.
4. **Counterexample 4 (``, `(E18)` on `weightedLogSpacing`)**: on the shifted-Pareto
   i.i.d. sample $X_j(\omega) = \mathrm{e}^{\omega_j} - 1$ ($\gamma = 1$, $\rho = -1 < 0$,
   $k_n = \lfloor \sqrt{n} \rfloor$, $\hat{\rho}_n \equiv -1$), all standing `(E2)+(E4)+(E10)`
   tail and quantile conditions, $k_n \to \infty$, $k_n / n \to 0$, and $\sqrt{k_n} b \to 0$
   bias rates hold, yet the Hill-scaled WLS estimator on `weightedLogSpacing` converges in
   distribution to $\mathcal{N}(0, 18 / 5)$ and does **not** converge in distribution to
   $\mathcal{N}(0, 1)$, refuting `(E18)` under the paper's full sample hypotheses.

## Main declarations

- `Papers.arxiv_2110_08570.wlsS1_neg_one`, `Papers.arxiv_2110_08570.wlsS2_neg_one`,
  `Papers.arxiv_2110_08570.wlsSlopeWeight_neg_one_zero`,
  `Papers.arxiv_2110_08570.not_wlsSlopeWeight_isBigO_rpow`:
  closed-form design moments and slope weight at $\rho = -1$ disproving ``.
- `Papers.arxiv_2110_08570.hasLaw_eval_infinitePi_expMeasure_one`,
  `Papers.arxiv_2110_08570.iIndepFun_eval_infinitePi_expMeasure_one`,
  `Papers.arxiv_2110_08570.wlsAsympS_neg_one`: public standing-hypothesis witnesses for the
  strict-Pareto i.i.d. $\mathrm{Exp}(1)$ counterexample space with $S(-1) = 18 < \infty$.
- `Papers.arxiv_2110_08570.wlsDotSLim_neg_one`, `Papers.arxiv_2110_08570.wlsDDotSLim_neg_one`,
  `Papers.arxiv_2110_08570.tendsto_k_mul_variance_wlsSlopeEst_neg_one`,
  `Papers.arxiv_2110_08570.tendstoInDistribution_sqrt_mul_wlsSlopeEst_neg_one`,
  `Papers.arxiv_2110_08570.not_tendsto_prob_sqrt_mul_wlsSlopeEst_ge_zero`:
  limiting variance, Gaussian central limit theorem, and failure of convergence in probability
  for $\sqrt{k}\hat{b}_{n,k}$ at $\rho = -1$, disproving `(ii)`.
- `Papers.arxiv_2110_08570.wlsAsympVar_neg_one`,
  `Papers.arxiv_2110_08570.wlsAsympVar_neg_one_ne`,
  `Papers.arxiv_2110_08570.tendsto_k_mul_variance_wlsEviEst_neg_one`,
  `Papers.arxiv_2110_08570.not_tendstoInDistribution_hillScale_wlsEviEst_neg_one`:
  exact limiting variance $24 / 5 \ne 4 / 3$ and direct negation of convergence in distribution
  to $\mathcal{N}(0, 1)$ at $\rho = -1$, disproving `` and `(E18)` under `(E7)`.
- `Papers.arxiv_2110_08570.not_tendstoInDistribution_hillScale_wlsEviEst_shiftedPareto`,
  `Papers.arxiv_2110_08570.exists_counterexample_theorem1_E18`:
  direct `(E2)+(E4)+(E10)+weightedLogSpacing+k/n→0` refutation of `(E18)` on the shifted-Pareto
  i.i.d. model and its packaged standing-hypothesis counterexample theorem.

## Source correspondence

- `WLS-April9-2022.tex`, Section 1 (``, ``, ``, ``) and
  Section 2.1 (``, `(ii)`, ``, ``).

## Formalization Notes

See `Papers/arxiv_2110_08570/README.md` (`## Formalization Notes`) for full mathematical
discussion and sharp repairs.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace Papers.arxiv_2110_08570

local instance instIsProbabilityMeasureExpOneCounterexamples :
    IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-! ### Finite-Sum Identities for Polynomial Moments on `Fin k` -/

private theorem sum_fin_succ_pow_one (k : ℕ) :
    (∑ j : Fin k, ((j : ℝ) + 1)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

private theorem sum_fin_succ_pow_two (k : ℕ) :
    (∑ j : Fin k, ((j : ℝ) + 1) ^ 2) =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

private theorem sum_fin_succ_pow_three (k : ℕ) :
    (∑ j : Fin k, ((j : ℝ) + 1) ^ 3) = ((k : ℝ) * ((k : ℝ) + 1) / 2) ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

/-! ### Counterexample 1: Exact Slope Weight at $\rho = -1$ and Disproof of Lemma 2 -/

private theorem wlsCovariate_neg_one (k : ℕ) (j : Fin k) :
    wlsCovariate k (-1) j = ((j : ℝ) + 1) / ((k : ℝ) + 1) := by
  rw [wlsCovariate_def, neg_neg, Real.rpow_one]

/-- Exact closed form $S_1(k, -1) = (k + 2) / (3(k + 1))$ for $k \ge 2$. -/
theorem wlsS1_neg_one {k : ℕ} (hk : 2 ≤ k) :
    wlsS1 k (-1) = ((k : ℝ) + 2) / (3 * ((k : ℝ) + 1)) := by
  have hk0 : 0 < k := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [wlsS1_def]
  have hterm :
      (∑ j : Fin k, normWlsWeight k j * wlsCovariate k (-1) j) =
        (2 / ((k : ℝ) * ((k : ℝ) + 1) ^ 2)) *
          ∑ j : Fin k, (((k : ℝ) + 1) * ((j : ℝ) + 1) - ((j : ℝ) + 1) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [normWlsWeight_eq hk0 j, wlsCovariate_neg_one]
    field_simp
    ring
  rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fin_succ_pow_one, sum_fin_succ_pow_two]
  field_simp
  ring

/-- Exact closed form $S_2(k, -1) = (k + 2)(k - 1) / (18(k + 1)^2)$ for $k \ge 2$. -/
theorem wlsS2_neg_one {k : ℕ} (hk : 2 ≤ k) :
    wlsS2 k (-1) = (((k : ℝ) + 2) * ((k : ℝ) - 1)) / (18 * ((k : ℝ) + 1) ^ 2) := by
  have hk0 : 0 < k := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [wlsS2_def, wlsS1_neg_one hk]
  have hterm :
      (∑ j : Fin k, normWlsWeight k j * wlsCovariate k (-1) j ^ 2) =
        (2 / ((k : ℝ) * ((k : ℝ) + 1) ^ 3)) *
          ∑ j : Fin k, (((k : ℝ) + 1) * ((j : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [normWlsWeight_eq hk0 j, wlsCovariate_neg_one]
    field_simp
    ring
  rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fin_succ_pow_two, sum_fin_succ_pow_three]
  field_simp
  ring

/-- Exact closed form $\mathscr{M}_k(C_1) = -12 / (k + 2)$ for the leading slope weight at
$\rho = -1$ and $k \ge 2$. -/
theorem wlsSlopeWeight_neg_one_zero {k : ℕ} (hk : 2 ≤ k) :
    wlsSlopeWeight k (-1) ⟨0, by omega⟩ = -12 / ((k : ℝ) + 2) := by
  have hk0 : 0 < k := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  rw [wlsSlopeWeight_def, normWlsWeight_eq hk0 ⟨0, by omega⟩, wlsCovariate_neg_one,
    wlsS1_neg_one hk, wlsS2_neg_one hk]
  simp only [CharP.cast_eq_zero, sub_zero, zero_add]
  field_simp
  ring

/-- **Counterexample 1 to Lemma 2** (``): at $\rho = -1 < 0$, there is no $\omega > 0$
(in particular no $0 < \omega < 0.1$) for which $\mathscr{M}_k(C_j) = O(1 / k^{1 + \omega})$
uniformly in $j \in \mathrm{Fin}\,k$. -/
theorem not_wlsSlopeWeight_isBigO_rpow {ω : ℝ} (hω : 0 < ω) :
    ¬ ∃ C > 0, ∀ᶠ k in atTop, ∀ j : Fin k, |wlsSlopeWeight k (-1) j| ≤ C / (k : ℝ) ^ (1 + ω) := by
  rintro ⟨C, hC, hev⟩
  have hrpow_top : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ω) atTop atTop :=
    (tendsto_rpow_atTop hω).comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ k : ℕ in atTop, C / 6 < (k : ℝ) ^ ω :=
    hrpow_top.eventually_gt_atTop (C / 6)
  obtain ⟨k, hk2, hbound_k, hgt_k⟩ :=
    ((eventually_ge_atTop (2 : ℕ)).and (hev.and hlarge)).exists
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hkrpow_pos : 0 < (k : ℝ) ^ (1 + ω) := Real.rpow_pos_of_pos hk_pos _
  have h0 := hbound_k ⟨0, by omega⟩
  rw [wlsSlopeWeight_neg_one_zero hk2, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12),
    abs_of_pos hk2_pos, div_le_div_iff₀ hk2_pos hkrpow_pos] at h0
  have hsplit : (k : ℝ) ^ (1 + ω) = (k : ℝ) * (k : ℝ) ^ ω := by
    rw [Real.rpow_add hk_pos, Real.rpow_one]
  have hk_add2_le : (k : ℝ) + 2 ≤ 2 * (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
    linarith
  have hmul_le : 12 * ((k : ℝ) * (k : ℝ) ^ ω) ≤ C * (2 * (k : ℝ)) := by
    rw [← hsplit]
    exact h0.trans (mul_le_mul_of_nonneg_left hk_add2_le hC.le)
  have hω_le : (k : ℝ) ^ ω ≤ C / 6 := by
    have : (k : ℝ) * (12 * (k : ℝ) ^ ω) ≤ (k : ℝ) * (2 * C) := by linarith
    have h12 : 12 * (k : ℝ) ^ ω ≤ 2 * C := le_of_mul_le_mul_left this hk_pos
    linarith
  linarith

/-! ### Counterexample 2: Limiting Variance and CLT for $\sqrt{k}\hat{b}_{n,k}$ -/

/-- Exact value $\lim_{k \to \infty} k \dot{S}(k, -1) = 1 / 9$. -/
theorem wlsDotSLim_neg_one : wlsDotSLim (-1) = 1 / 9 := by
  rw [wlsDotSLim_def]
  norm_num

/-- Exact value $\lim_{k \to \infty} k \ddot{S}(k, -1) = 8 / 135$. -/
theorem wlsDDotSLim_neg_one : wlsDDotSLim (-1) = 8 / 135 := by
  rw [wlsDDotSLim_def, wlsS1Lim_def]
  norm_num

/-- Standing-hypothesis witness: each coordinate $x \mapsto x_i$ on the infinite product of unit
exponentials follows $\mathrm{Exp}(1)$. -/
theorem hasLaw_eval_infinitePi_expMeasure_one (i : ℕ) :
    HasLaw (fun x : ℕ → ℝ ↦ x i) (expMeasure 1)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
  (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ expMeasure 1) i).hasLaw

/-- Standing-hypothesis witness: the coordinates $x \mapsto x_i$ on the infinite product of unit
exponentials are mutually independent. -/
theorem iIndepFun_eval_infinitePi_expMeasure_one :
    iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) ↦ x i)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
  iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id

/-- Standing-hypothesis witness: $S(-1) = 18 < \infty$, confirming $\mathbb{E}[S(\hat{\rho})] <
\infty$ for $\hat{\rho} \equiv -1$. -/
theorem wlsAsympS_neg_one : wlsAsympS (-1) = 18 := by
  rw [wlsAsympS_def]
  norm_num

private lemma integrable_abs_sub_one_pow_three_infinitePi :
    ∀ i : ℕ, Integrable (fun x : ℕ → ℝ ↦ |x i - 1| ^ (3 : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := by
  intro i
  set P := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  have hlaw : HasLaw (fun x : ℕ → ℝ ↦ x i) (expMeasure 1) P :=
    hasLaw_eval_infinitePi_expMeasure_one i
  have hX3 : Integrable (fun x : ℕ → ℝ ↦ x i ^ 3) P :=
    hlaw.integrable_comp (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 3)
  have hrhs : Integrable (fun x : ℕ → ℝ ↦ 4 * (x i ^ 3 + 1)) P :=
    (hX3.add (integrable_const _)).const_mul 4
  have hae : ∀ᵐ x ∂P, |x i - 1| ^ (3 : ℝ) ≤ 4 * (x i ^ 3 + 1) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw] with x hx
    have hnat : |x i - 1| ^ (3 : ℝ) = |x i - 1| ^ (3 : ℕ) := by norm_cast
    rw [hnat]
    have habs : |x i - 1| ≤ x i + 1 := by
      calc
        |x i - 1| ≤ |x i| + |(1 : ℝ)| := abs_sub (x i) 1
        _ = x i + 1 := by rw [abs_of_pos hx, abs_one]
    have hsq : 0 ≤ 3 * (x i + 1) * (x i - 1) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
    calc
      |x i - 1| ^ (3 : ℕ) ≤ (x i + 1) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habs 3
      _ ≤ 4 * (x i ^ 3 + 1) := by linarith
  refine hrhs.mono'
    (((hlaw.aemeasurable.sub aemeasurable_const).norm.pow_const (3 : ℝ)).aestronglyMeasurable) ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact hx

private lemma sum_wlsSlopeWeight_sq_eq (k : ℕ) (ρ : ℝ) :
    ∑ j : Fin k, wlsSlopeWeight k ρ j ^ 2 = wlsDDotS k ρ / wlsS2 k ρ ^ 2 := by
  rw [wlsDDotS_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wlsSlopeWeight_def]
  have hsq : (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2 = (wlsS1 k ρ - wlsCovariate k ρ j) ^ 2 := by ring
  calc
    (normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) / wlsS2 k ρ) ^ 2
        = normWlsWeight k j ^ 2 * (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2 / wlsS2 k ρ ^ 2 := by
          ring
    _ = normWlsWeight k j ^ 2 * (wlsS1 k ρ - wlsCovariate k ρ j) ^ 2 / wlsS2 k ρ ^ 2 := by
          rw [hsq]

private lemma variance_wlsSlopeEst_infinitePi_neg_one (k : ℕ) :
    variance (fun x : ℕ → ℝ ↦ wlsSlopeEst k (-1) (fun j : Fin k ↦ x j))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) =
    ∑ j : Fin k, wlsSlopeWeight k (-1) j ^ 2 := by
  set P := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  have hindep_fin : iIndepFun (fun (j : Fin k) (x : ℕ → ℝ) ↦ x (j : ℕ)) P :=
    iIndepFun_eval_infinitePi_expMeasure_one.precomp Fin.val_injective
  have hindep_mul :
      iIndepFun (fun (j : Fin k) (x : ℕ → ℝ) ↦ wlsSlopeWeight k (-1) j * x (j : ℕ)) P :=
    hindep_fin.comp (fun j y ↦ wlsSlopeWeight k (-1) j * y) fun _ ↦ measurable_const_mul _
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      MemLp (fun x : ℕ → ℝ ↦ wlsSlopeWeight k (-1) j * x (j : ℕ)) 2 P := fun j _ ↦
    ((hasLaw_eval_infinitePi_expMeasure_one (j : ℕ)).memLp
      (TauCeti.Probability.memLp_id_expMeasure zero_lt_one)).const_mul _
  have hsum_eq : (fun x : ℕ → ℝ ↦ wlsSlopeEst k (-1) (fun j : Fin k ↦ x j)) =
      ∑ j ∈ (Finset.univ : Finset (Fin k)),
        fun x : ℕ → ℝ ↦ wlsSlopeWeight k (-1) j * x (j : ℕ) := by
    ext x
    simp [wlsSlopeEst_eq_sum]
  rw [hsum_eq, IndepFun.variance_sum hmem fun _ _ _ _ hij ↦ hindep_mul.indepFun hij]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlaw_j : HasLaw (fun x : ℕ → ℝ ↦ x (j : ℕ)) (expMeasure (1 : ℝ)⁻¹) P := by
    simpa only [inv_one] using hasLaw_eval_infinitePi_expMeasure_one (j : ℕ)
  rw [variance_const_mul, variance_of_hasLaw_expMeasure zero_lt_one hlaw_j, one_pow, mul_one]

/-- Exact limiting variance $\lim_{k \to \infty} k\,\mathrm{Var}(\hat{b}_{n,k}) = 96 / 5 > 0$
under the i.i.d. unit-exponential model at $\rho = -1$ (counterexample to `(ii)`). -/
theorem tendsto_k_mul_variance_wlsSlopeEst_neg_one :
    Tendsto
      (fun k : ℕ ↦ (k : ℝ) *
        variance (fun x : ℕ → ℝ ↦ wlsSlopeEst k (-1) (fun j : Fin k ↦ x j))
          (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1))
      atTop (𝓝 (96 / 5)) := by
  have hnum : Tendsto (fun k : ℕ ↦ (k : ℝ) * wlsDDotS k (-1)) atTop (𝓝 (wlsDDotSLim (-1))) :=
    tendsto_k_mul_wlsDDotS (by norm_num : (-1 : ℝ) < 0)
  have hden : Tendsto (fun k : ℕ ↦ wlsS2 k (-1)) atTop (𝓝 (wlsS2Lim (-1))) :=
    tendsto_wlsS2 (by norm_num : (-1 : ℝ) < 0) tendsto_const_nhds
  have hs2_ne : wlsS2Lim (-1) ≠ 0 := (wlsS2Lim_pos (by norm_num : (-1 : ℝ) < 0)).ne'
  have hquot :
      Tendsto (fun k : ℕ ↦ ((k : ℝ) * wlsDDotS k (-1)) / wlsS2 k (-1) ^ 2)
        atTop (𝓝 (wlsDDotSLim (-1) / wlsS2Lim (-1) ^ 2)) :=
    hnum.div (hden.pow 2) (pow_ne_zero 2 hs2_ne)
  have heq :
      (fun k : ℕ ↦ ((k : ℝ) * wlsDDotS k (-1)) / wlsS2 k (-1) ^ 2) =
        fun k : ℕ ↦ (k : ℝ) *
          variance (fun x : ℕ → ℝ ↦ wlsSlopeEst k (-1) (fun j : Fin k ↦ x j))
            (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := by
    ext k
    rw [variance_wlsSlopeEst_infinitePi_neg_one, sum_wlsSlopeWeight_sq_eq]
    ring
  have hlim_eq : wlsDDotSLim (-1) / wlsS2Lim (-1) ^ 2 = 96 / 5 := by
    rw [wlsDDotSLim_neg_one, wlsS2Lim_def]
    norm_num
  rwa [heq, hlim_eq] at hquot

/-- **Gaussian central limit theorem for $\sqrt{k}\hat{b}_{n,k}$** at $\rho = -1$ under the i.i.d.
unit-exponential model: $\sqrt{k}\hat{b}_{n,k} \Rightarrow \mathcal{N}(0, 96 / 5)$. -/
theorem tendstoInDistribution_sqrt_mul_wlsSlopeEst_neg_one :
    TendstoInDistribution
      (fun (k : ℕ) (x : ℕ → ℝ) ↦ √(k : ℝ) * wlsSlopeEst k (-1) (fun j : Fin k ↦ x j))
      atTop id (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
      (gaussianReal 0 (96 / 5 : ℝ≥0)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let v : ℝ≥0 := 96 / 5
  let X : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j x ↦
    if hj : j < n then √(n : ℝ) * wlsSlopeWeight n (-1) ⟨j, hj⟩ * (x j - 1) else 0
  have hlaw_inv : ∀ i : ℕ, HasLaw (fun x : ℕ → ℝ ↦ x i) (expMeasure (1 : ℝ)⁻¹) P := fun i ↦ by
    simpa only [inv_one] using hasLaw_eval_infinitePi_expMeasure_one i
  have hsum_eq :
      (fun (n : ℕ) (x : ℕ → ℝ) ↦ ∑ j ∈ Finset.range n, X n j x) =
        fun (n : ℕ) (x : ℕ → ℝ) ↦ √(n : ℝ) * wlsSlopeEst n (-1) (fun j : Fin n ↦ x j) := by
    ext n x
    rw [← Fin.sum_univ_eq_sum_range]
    have hsimp : (∑ j : Fin n, X n (j : ℕ) x) =
        ∑ j : Fin n, √(n : ℝ) * wlsSlopeWeight n (-1) j * (x (j : ℕ) - 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [X]
      simp only [j.isLt, ↓reduceDIte]
    rw [hsimp]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · calc
        (∑ j : Fin n, √(n : ℝ) * wlsSlopeWeight n (-1) j * (x (j : ℕ) - 1))
            = √(n : ℝ) *
                ((∑ j : Fin n, wlsSlopeWeight n (-1) j * x (j : ℕ)) -
                  (∑ j : Fin n, wlsSlopeWeight n (-1) j)) := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = √(n : ℝ) * wlsSlopeEst n (-1) (fun j : Fin n ↦ x j) := by
              rw [sum_wlsSlopeWeight hn (-1), sub_zero, wlsSlopeEst_eq_sum]
  have hX_eq : ∀ n j (hj : j < n),
      X n j = fun x : ℕ → ℝ ↦ √(n : ℝ) * wlsSlopeWeight n (-1) ⟨j, hj⟩ * (x j - 1) :=
    fun n j hj ↦ funext fun x ↦ by dsimp only [X]; simp only [hj, ↓reduceDIte]
  have hmeas : ∀ n, ∀ j < n, AEStronglyMeasurable (X n j) P := fun n j hj ↦ by
    rw [hX_eq n j hj]
    exact (((measurable_pi_apply j).sub
      measurable_const).const_mul _).aemeasurable.aestronglyMeasurable
  have hint : ∀ n, ∀ j < n, Integrable (fun x : ℕ → ℝ ↦ |X n j x| ^ (2 + (1 : ℝ))) P :=
    fun n j hj ↦ by
      have hfun : (fun x : ℕ → ℝ ↦ |X n j x| ^ (2 + (1 : ℝ))) = fun x : ℕ → ℝ ↦
          |√(n : ℝ) * wlsSlopeWeight n (-1) ⟨j, hj⟩| ^ (3 : ℝ) * |x j - 1| ^ (3 : ℝ) :=
        funext fun x ↦ by
          rw [hX_eq n j hj, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
            show (2 + (1 : ℝ)) = (3 : ℝ) by norm_num]
      rw [hfun]; exact (integrable_abs_sub_one_pow_three_infinitePi j).const_mul _
  have hlyap :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ x, |X n j x| ^ (2 + (1 : ℝ)) ∂P) atTop (𝓝 0) := by
    obtain ⟨C, hC, hW⟩ := exists_pos_abs_wlsSlopeWeight_le (by norm_num : (-1 : ℝ) < 0)
    have hbound : ∀ᶠ n : ℕ in atTop,
        ∑ j ∈ Finset.range n, ∫ x, |X n j x| ^ (2 + (1 : ℝ)) ∂P ≤
          (56 * C ^ 3) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (8 : ℕ)] with n hn8
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hterm : ∀ j ∈ Finset.range n,
          ∫ x, |X n j x| ^ (2 + (1 : ℝ)) ∂P ≤ 56 * (C / √(n : ℝ)) ^ (3 : ℝ) := by
        intro j hj
        have hjn : j < n := Finset.mem_range.mp hj
        have hfun : (fun x : ℕ → ℝ ↦ |X n j x| ^ (2 + (1 : ℝ))) = fun x : ℕ → ℝ ↦
            |√(n : ℝ) * wlsSlopeWeight n (-1) ⟨j, hjn⟩| ^ (3 : ℝ) * |x j - 1| ^ (3 : ℝ) :=
          funext fun x ↦ by
            rw [hX_eq n j hjn, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
              show (2 + (1 : ℝ)) = (3 : ℝ) by norm_num]
        rw [hfun, integral_const_mul]
        have hw_le : |√(n : ℝ) * wlsSlopeWeight n (-1) ⟨j, hjn⟩| ≤ C / √(n : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          refine (mul_le_mul_of_nonneg_left (hW n hn8 ⟨j, hjn⟩) (Real.sqrt_nonneg _)).trans_eq ?_
          have hrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          calc √(n : ℝ) * (C / (n : ℝ))
              = √(n : ℝ) * (C / (√(n : ℝ) * √(n : ℝ))) := by rw [Real.mul_self_sqrt hn_pos.le]
            _ = C / √(n : ℝ) := by field_simp
        have hm3 : ∫ x, |x j - 1| ^ (3 : ℝ) ∂P ≤ 56 := by
          simpa only [one_pow, mul_one] using
            integral_abs_sub_pow_three_le_of_hasLaw_expMeasure zero_lt_one (hlaw_inv j)
        exact (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hw_le (by norm_num)) hm3
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (by positivity)).trans_eq (by ring)
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.div_rpow hC.le
        (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
        show (1 / 2 : ℝ) * (3 : ℝ) = 3 / 2 by norm_num,
        show C ^ (3 : ℝ) = C ^ 3 by norm_cast, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      calc (n : ℝ) * (56 * (C ^ 3 * (n : ℝ) ^ (-(3 / 2 : ℝ))))
          = (56 * C ^ 3) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
            rw [Real.rpow_one]; ring
        _ = (56 * C ^ 3) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; norm_num
    have hlim_rhs : Tendsto (fun n : ℕ ↦ (56 * C ^ 3) * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul (56 * C ^ 3)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hbound
  have hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) P := fun n ↦ by
    refine (iIndepFun_eval_infinitePi_expMeasure_one.restrict (Finset.range n)).comp
      (fun j y ↦ if hj : j.1 < n then √(n : ℝ) * wlsSlopeWeight n (-1) ⟨j.1, hj⟩ * (y - 1) else 0)
      fun j ↦ ?_
    by_cases hj : j.1 < n <;> simp only [hj, ↓reduceDIte] <;> fun_prop
  have hmean : ∀ n, ∀ j < n, ∫ x, X n j x ∂P = 0 := fun n j hj ↦ by
    have hj_int : Integrable (fun x : ℕ → ℝ ↦ x j) P :=
      ((hlaw_inv j).memLp
        (TauCeti.Probability.memLp_id_expMeasure (inv_pos.mpr zero_lt_one))).integrable
        one_le_two
    rw [hX_eq n j hj, integral_const_mul, integral_sub hj_int (integrable_const _), integral_const,
      probReal_univ, one_smul, integral_of_hasLaw_expMeasure zero_lt_one (hlaw_inv j), sub_self,
      mul_zero]
  have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ x, X n j x ^ 2 ∂P) atTop (𝓝 (v : ℝ)) := by
    have hev :
        (fun n : ℕ ↦ (n : ℝ) *
          variance (fun x : ℕ → ℝ ↦ wlsSlopeEst n (-1) (fun j : Fin n ↦ x j)) P) =
        fun n ↦ ∑ j ∈ Finset.range n, ∫ x, X n j x ^ 2 ∂P := by
      ext n
      rw [variance_wlsSlopeEst_infinitePi_neg_one, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfun : (fun x : ℕ → ℝ ↦ X n (j : ℕ) x ^ 2) =
          fun x : ℕ → ℝ ↦ (n : ℝ) * wlsSlopeWeight n (-1) j ^ 2 * (x (j : ℕ) - 1) ^ 2 :=
        funext fun x ↦ by
          rw [hX_eq n (j : ℕ) j.isLt, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hsub_var : ∫ x : ℕ → ℝ, (x (j : ℕ) - 1) ^ 2 ∂P = 1 := by
        have hmean_j := integral_of_hasLaw_expMeasure zero_lt_one (hlaw_inv (j : ℕ))
        have hvar_j : variance (fun x : ℕ → ℝ ↦ x (j : ℕ)) P = 1 := by
          simpa using variance_of_hasLaw_expMeasure zero_lt_one (hlaw_inv (j : ℕ))
        rwa [variance_eq_integral (hlaw_inv (j : ℕ)).aemeasurable, hmean_j] at hvar_j
      rw [hfun, integral_const_mul, hsub_var, mul_one]
    rw [← hev]
    exact tendsto_k_mul_variance_wlsSlopeEst_neg_one
  rw [← hsum_eq]
  exact tendstoInDistribution_sum_of_lyapunov zero_lt_one hmeas hint hlyap hindep hmean hvar
    { aemeasurable := aemeasurable_id, map_eq := Measure.map_id }

/-- **Counterexample 2 to Lemma 4(ii)** (`(ii)`): at $\rho = -1 < 0$, $\gamma = 1$,
$b_{n,k} = 0$, and $Z_j \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Exp}(1)$, the upper-tail
probabilities $P(\sqrt{k}\hat{b}_{n,k} \ge 1)$ do not converge to $0$, disproving
$\sqrt{k}\hat{b}_{n,k} \to_p 0$. -/
theorem not_tendsto_prob_sqrt_mul_wlsSlopeEst_ge_zero :
    ¬ Tendsto
      (fun k : ℕ ↦
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
          {x : ℕ → ℝ | 1 ≤ √(k : ℝ) * wlsSlopeEst k (-1) (fun j : Fin k ↦ x j)})
      atTop (𝓝 0) := by
  intro h0
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let v : ℝ≥0 := 96 / 5
  let S : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ √(k : ℝ) * wlsSlopeEst k (-1) (fun j : Fin k ↦ x j)
  have hv : v ≠ 0 := by
    intro h
    have : (96 / 5 : ℝ) = 0 := congrArg NNReal.toReal h
    norm_num at this
  have hclt := tendstoInDistribution_sqrt_mul_wlsSlopeEst_neg_one.tendsto
  have hlim_eq :
      (⟨(gaussianReal 0 v).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨gaussianReal 0 v, inferInstance⟩ :=
    Subtype.ext Measure.map_id
  rw [hlim_eq] at hclt
  have hport : gaussianReal 0 v (Ioi 1) ≤ atTop.liminf fun k : ℕ ↦ P.map (S k) (Ioi 1) :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt isOpen_Ioi
  have hmeas_S : ∀ k : ℕ, Measurable (S k) := by
    intro k
    have hfun : S k = fun x : ℕ → ℝ ↦
        √(k : ℝ) * ∑ j : Fin k, wlsSlopeWeight k (-1) j * x (j : ℕ) := by
      ext x
      dsimp [S]
      rw [wlsSlopeEst_eq_sum]
    rw [hfun]
    fun_prop
  have hle_ge : ∀ k : ℕ, P.map (S k) (Ioi 1) ≤ P {x : ℕ → ℝ | 1 ≤ S k x} := by
    intro k
    rw [Measure.map_apply (hmeas_S k) measurableSet_Ioi]
    exact measure_mono fun x (hx : 1 < S k x) ↦ hx.le
  have hliminf_le :
      (atTop.liminf fun k ↦ P.map (S k) (Ioi 1)) ≤
        atTop.liminf fun k ↦ P {x : ℕ → ℝ | 1 ≤ S k x} :=
    liminf_le_liminf (Eventually.of_forall hle_ge)
  rw [h0.liminf_eq] at hliminf_le
  have hgauss_zero : gaussianReal 0 v (Ioi 1) = 0 :=
    nonpos_iff_eq_zero.mp (hport.trans hliminf_le)
  have hvol_zero : volume (Ioi (1 : ℝ)) = 0 :=
    (gaussianReal_absolutelyContinuous' 0 hv) hgauss_zero
  exact (isOpen_Ioi.measure_pos volume ⟨2, by norm_num⟩).ne' hvol_zero

/-! ### Counterexample 3: Asymptotic Variance Factor at $\rho = -1$ and Disproof of Theorem 1 -/

/-- Exact limiting variance factor $\sigma_{wls}^2(-1) = 24 / 5$. -/
theorem wlsAsympVar_neg_one : wlsAsympVar (-1) = 24 / 5 := by
  rw [wlsAsympVar_def, wlsDDotSLim_neg_one, wlsDotSLim_neg_one, wlsS2Lim_def, wlsS1Lim_def]
  norm_num

/-- The exact limiting variance factor $\sigma_{wls}^2(-1) = 24 / 5$ strictly differs from the
value $4 / 3$ stated in Theorem 1 (``). -/
theorem wlsAsympVar_neg_one_ne : wlsAsympVar (-1) ≠ 4 / 3 := by
  rw [wlsAsympVar_neg_one]
  norm_num

/-- **Counterexample 3 to Theorem 1** (``): under the strict Pareto model with
$\rho = -1 < 0$, $\gamma = 1$, $b_{n,k} = 0$, and
$Z_j \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Exp}(1)$, the rescaled variance
$k\,\mathrm{Var}(\hat{\gamma}_{wls}^+)$ converges to $24 / 5 \ne 4 / 3$. -/
theorem tendsto_k_mul_variance_wlsEviEst_neg_one :
    Tendsto
      (fun k : ℕ ↦ (k : ℝ) *
        variance (fun x : ℕ → ℝ ↦ wlsEviEst k (-1) (fun j : Fin k ↦ x j))
          (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1))
      atTop (𝓝 (24 / 5)) := by
  set P := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  have heq :
      (fun k : ℕ ↦ (k : ℝ) * ∑ j : Fin k, wlsInterceptWeight k (-1) j ^ 2) =
        fun k : ℕ ↦ (k : ℝ) *
          variance (fun x : ℕ → ℝ ↦ wlsEviEst k (-1) (fun j : Fin k ↦ x j)) P := by
    ext k
    have hindep_fin : iIndepFun (fun (j : Fin k) (x : ℕ → ℝ) ↦ x (j : ℕ)) P :=
      iIndepFun_eval_infinitePi_expMeasure_one.precomp Fin.val_injective
    have hmem : ∀ j : Fin k, MemLp (fun x : ℕ → ℝ ↦ x (j : ℕ)) 2 P := fun j ↦
      (hasLaw_eval_infinitePi_expMeasure_one (j : ℕ)).memLp
        (TauCeti.Probability.memLp_id_expMeasure zero_lt_one)
    have hvar : ∀ j : Fin k, variance (fun x : ℕ → ℝ ↦ x (j : ℕ)) P = 1 := by
      intro j
      have hlaw_j : HasLaw (fun x : ℕ → ℝ ↦ x (j : ℕ)) (expMeasure (1 : ℝ)⁻¹) P := by
        simpa only [inv_one] using hasLaw_eval_infinitePi_expMeasure_one (j : ℕ)
      rw [variance_of_hasLaw_expMeasure zero_lt_one hlaw_j, one_pow]
    rw [variance_wlsEviEst k (-1) 1 hindep_fin hmem hvar, one_mul, ← sum_wlsInterceptWeight_sq]
  rw [← heq, ← wlsAsympVar_neg_one]
  exact tendsto_k_mul_sum_wlsInterceptWeight_sq (by norm_num : (-1 : ℝ) < 0)

private lemma not_tendstoInDistribution_gaussian_of_hillScale_neg_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℝ} (hmeas : ∀ n : ℕ, AEMeasurable (S n) P)
    (htrue : TendstoInDistribution S atTop
      (fun x : ℝ ↦ (√(3 * wlsAsympVar (-1)) / 2) * x) (fun _ ↦ P) (gaussianReal 0 1))
    (hfalse : TendstoInDistribution S atTop id (fun _ ↦ P) (gaussianReal 0 1)) :
    False := by
  set c : ℝ := √(3 * wlsAsympVar (-1)) / 2
  have hlim_true :=
    (tendstoInDistribution_iff_tendsto_charFun hmeas
      (measurable_const_mul c).aemeasurable).mp htrue 1
  have hlim_false :=
    (tendstoInDistribution_iff_tendsto_charFun hmeas aemeasurable_id).mp hfalse 1
  have hcf_eq :
      charFun ((gaussianReal 0 1).map (fun x : ℝ ↦ c * x)) 1 =
        charFun ((gaussianReal 0 1).map (id : ℝ → ℝ)) 1 :=
    tendsto_nhds_unique hlim_true hlim_false
  have hmap_mul :
      charFun ((gaussianReal 0 1).map (fun x : ℝ ↦ c * x)) 1 = charFun (gaussianReal 0 1) c := by
    rw [charFun_apply_real,
      integral_map (measurable_const_mul c).aemeasurable (by fun_prop),
      charFun_apply_real]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_mul]
  rw [hmap_mul, Measure.map_id, charFun_gaussianReal, charFun_gaussianReal] at hcf_eq
  have hc2 : c ^ 2 = 18 / 5 := by
    dsimp only [c]
    rw [div_pow, Real.sq_sqrt (by rw [wlsAsympVar_neg_one]; norm_num), wlsAsympVar_neg_one]
    norm_num
  have h1 : Complex.exp ((-(c ^ 2 / 2 : ℝ) : ℝ) : ℂ) =
      Complex.exp ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
    simpa [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, one_div] using hcf_eq
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at h1
  have hval := Real.exp_injective (Complex.ofReal_injective h1)
  linarith [hc2]

/-- **Direct refutation of Theorem 1, equation `(E18)` under `(E7)`** (``): under the
strict Pareto model with $\rho = -1 < 0$, $\hat{\rho} \equiv -1$ ($S(-1) = 18 < \infty$),
$\gamma = 1$, $b_{n,k} = 0$, and $Z_j \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Exp}(1)$, the
Hill-scaled WLS estimator $\sqrt{3k}(\hat{\gamma}_{wls}^+ - 1) / 2$ converges in distribution to
$\mathcal{N}(0, 18 / 5)$ and therefore does **not** converge in distribution to
$\mathcal{N}(0, 1)$. -/
theorem not_tendstoInDistribution_hillScale_wlsEviEst_neg_one :
    ¬ TendstoInDistribution
      (fun (k : ℕ) (x : ℕ → ℝ) ↦
        √(3 * (k : ℝ)) * (wlsEviEst k (-1) (fun j : Fin k ↦ x j) - 1) / (2 * 1))
      atTop id
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
      (gaussianReal 0 1) := by
  intro hfalse
  set P := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  have hZ_norm : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmeas_Z : ∀ k, ∀ j : Fin k, AEMeasurable (fun x : ℕ → ℝ ↦ x (j : ℕ)) P := fun _ j ↦
    (hasLaw_eval_infinitePi_expMeasure_one (j : ℕ)).aemeasurable
  have hindep_Z : ∀ k, iIndepFun (fun (j : Fin k) (x : ℕ → ℝ) ↦ x (j : ℕ)) P := fun _ ↦
    iIndepFun_eval_infinitePi_expMeasure_one.precomp Fin.val_injective
  have hlaw_Z : ∀ᶠ k in atTop,
      ∀ j : Fin k,
        HasLaw (fun x : ℕ → ℝ ↦ x (j : ℕ))
          (expMeasure (1 + (0 : ℝ) * wlsCovariate k (-1) j)⁻¹) P :=
    Eventually.of_forall fun _ j ↦ by
      simpa using hasLaw_eval_infinitePi_expMeasure_one (j : ℕ)
  have htrue :=
    tendstoInDistribution_hillScale_wlsEviEst_of_exp_consistent_rho
      (Ω := fun _ ↦ ℕ → ℝ) (P := fun _ ↦ P) (P' := gaussianReal 0 1)
      hZ_norm zero_lt_one (by norm_num : (-1 : ℝ) < 0)
      (b := fun _ ↦ 0) (by simp)
      (ρhat := fun _ ↦ (-1 : ℝ)) tendsto_const_nhds
      hmeas_Z hindep_Z hlaw_Z
  have hmeas_seq : ∀ k : ℕ,
      AEMeasurable (fun x : ℕ → ℝ ↦
        √(3 * (k : ℝ)) * (wlsEviEst k (-1) (fun j : Fin k ↦ x j) - 1) / (2 * 1)) P := fun k ↦
    ((aemeasurable_wlsEviEst k (-1) (hmeas_Z k)).sub aemeasurable_const).const_mul _ |>.div_const _
  exact not_tendstoInDistribution_gaussian_of_hillScale_neg_one hmeas_seq htrue hfalse

/-! ### Counterexample 4: Sample-Spacing Refutation of `(E18)` on Shifted Pareto -/

private lemma tendsto_sqrt_zero_of_sq {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hf2 : Tendsto (fun n ↦ f n ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp hf2
  rw [Real.sqrt_zero] at hs
  exact hs.congr fun n ↦ Real.sqrt_sq (hf n)

private theorem natSqrt_tendsto_atTop : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun m ↦ ⟨m * m, fun _ hn ↦ Nat.le_sqrt.mpr hn⟩

private theorem natSqrt_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_sqrt_zero_of_sq (fun _ ↦ by positivity) ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_sq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le n
  rw [div_pow]
  exact (div_le_div_of_nonneg_right hk_sq (sq_nonneg _)).trans_eq
    (by dsimp only [Function.comp_apply]; field_simp [hn_pos.ne'])

private theorem sqrt_natSqrt_mul_inv_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦ √(Nat.sqrt n : ℝ) * ((n : ℝ) / (Nat.sqrt n : ℝ))⁻¹) atTop (𝓝 0) := by
  refine tendsto_sqrt_zero_of_sq (fun _ ↦ by positivity) ?_
  refine tendsto_sqrt_zero_of_sq (fun _ ↦ sq_nonneg _) ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_sq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le n
  have hpow : ((√(Nat.sqrt n : ℝ) * ((n : ℝ) / (Nat.sqrt n : ℝ))⁻¹) ^ 2) ^ 2 =
      ((Nat.sqrt n : ℝ) ^ 2) ^ 3 / (n : ℝ) ^ 4 := by
    rw [inv_div, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rw [hpow]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hk_sq 3)
    (by positivity)).trans_eq
    (by dsimp only [Function.comp_apply]; field_simp [hn_pos.ne'])

/-- **Direct sample-spacing refutation of Theorem 1, equation `(E18)`** (``): on the
concrete i.i.d. shifted-Pareto model $X_j(\omega) = \mathrm{e}^{\omega_j} - 1$ ($\gamma = 1$,
$\rho = -1 < 0$, $k_n = \lfloor \sqrt{n} \rfloor$, $\hat{\rho}_n \equiv -1$), all standing
`(E2)+(E4)+(E10)` conditions, $k_n \to \infty$, $k_n / n \to 0$, and $\sqrt{k_n} b \to 0$ rates
hold, yet the Hill-scaled WLS estimator on `weightedLogSpacing` converges in distribution to
$\mathcal{N}(0, 18 / 5)$ and therefore does **not** converge in distribution to $\mathcal{N}(0, 1)$.
-/
theorem not_tendstoInDistribution_hillScale_wlsEviEst_shiftedPareto :
    ¬ TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦
        if hk : Nat.sqrt n < n then
          √(3 * (Nat.sqrt n : ℝ)) *
            (wlsEviEst (Nat.sqrt n) (-1)
              (fun j : Fin (Nat.sqrt n) ↦
                weightedLogSpacing
                  (fun i : Fin n ↦ Real.exp (ω (i : ℕ)) - 1) (Nat.sqrt n) j hk) - 1) /
            (2 * 1)
        else 0)
      atTop id (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) (gaussianReal 0 1) := by
  intro hfalse
  set P := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ Real.exp (ω j) - 1
  have hmeas : ∀ j, Measurable (X j) := fun j ↦
    (Real.measurable_exp.comp (measurable_pi_apply j)).sub_const 1
  have htrue :=
    tendstoInDistribution_hillScale_wlsEviEst_of_consistent_rho
      (⟨aemeasurable_id, Measure.map_id⟩ :
        HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1))
      shiftedPareto_iIndepFun shiftedPareto_identDistrib hmeas
      shiftedPareto_cdf_continuous isParetoTypeTailQuantile_shiftedPareto
      hasSecondOrderSlowVariation_shiftedParetoQuantile
      natSqrt_tendsto_atTop natSqrt_div_tendsto_zero sqrt_natSqrt_mul_inv_div_tendsto_zero
      (ρhat := fun _ ↦ (-1 : ℝ)) tendsto_const_nhds
  have hmeas_seq : ∀ n : ℕ,
      AEMeasurable (fun ω : ℕ → ℝ ↦
        if hk : Nat.sqrt n < n then
          √(3 * (Nat.sqrt n : ℝ)) *
            (wlsEviEst (Nat.sqrt n) (-1)
              (fun j : Fin (Nat.sqrt n) ↦
                weightedLogSpacing
                  (fun i : Fin n ↦ Real.exp (ω (i : ℕ)) - 1) (Nat.sqrt n) j hk) - 1) /
            (2 * 1)
        else 0) P := fun n ↦ by
    by_cases hk : Nat.sqrt n < n
    · simp only [hk, ↓reduceDIte]
      have hWLS : ∀ j : Fin (Nat.sqrt n),
          AEMeasurable (fun ω : ℕ → ℝ ↦
            weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (Nat.sqrt n) j hk) P := fun j ↦ by
        simp_rw [weightedLogSpacing_def]
        exact (measurable_const.mul (Real.measurable_log.comp
          (((TauCeti.measurable_orderStatistic _).comp
              (measurable_pi_iff.mpr fun i ↦ hmeas i)).div
            ((TauCeti.measurable_orderStatistic _).comp
              (measurable_pi_iff.mpr fun i ↦ hmeas i))))).aemeasurable
      exact ((aemeasurable_wlsEviEst (Nat.sqrt n) (-1) hWLS).sub
        aemeasurable_const).const_mul _ |>.div_const _
    · simp only [hk, ↓reduceDIte]; exact aemeasurable_const
  exact not_tendstoInDistribution_gaussian_of_hillScale_neg_one hmeas_seq htrue hfalse

/-- **Packaged standing-hypothesis counterexample to Theorem 1 (``, `(E18)`)**: there
exist a probability space, i.i.d. observations $X$, intermediate sequence $k_n$, parameters
$\gamma > 0$, $\rho < 0$, consistent estimator $\hat{\rho}_n \to_p \rho$ with $S(\rho) = 18$,
and second-order slowly varying functions $(\ell_F, b_F)$, $(\ell_u, b_u)$ satisfying **all**
standing hypotheses of Theorem 1 (`(E2)`, `(E4)`, `(E10)`, $k_n \to \infty$, $k_n / n \to 0$, and
both $\sqrt{k_n} b \to 0$ rates) for which the `(E18)` Hill-scaled WLS estimator on
`weightedLogSpacing` fails to converge in distribution to $\mathcal{N}(0, 1)$. -/
theorem exists_counterexample_theorem1_E18 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (k : ℕ → ℕ) (γ ρ : ℝ) (ρhat : ℕ → Ω → ℝ)
      (ℓ_F b_F ℓ_u b_u : ℝ → ℝ),
      0 < γ ∧ ρ < 0 ∧
      iIndepFun X P ∧
      (∀ j, IdentDistrib (X j) (X 0) P P) ∧
      (∀ j, Measurable (X j)) ∧
      Continuous (cdf (P.map (X 0))) ∧
      IsParetoTypeTail (cdf (P.map (X 0))) γ ℓ_F ∧
      HasSecondOrderSlowVariation ℓ_F b_F ρ ∧
      IsParetoTypeTailQuantile (fun t ↦ (P.map (X 0)).quantile (1 - 1 / t)) γ ℓ_u ∧
      HasSecondOrderSlowVariation ℓ_u b_u ρ ∧
      Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ √(k n : ℝ) * b_u ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ √(k n : ℝ) *
        b_F ((P.map (X 0)).quantile (1 - 1 / ((n : ℝ) / (k n : ℝ))))) atTop (𝓝 0) ∧
      wlsAsympS ρ = 18 ∧
      (∀ n, AEMeasurable (ρhat n) P) ∧
      (∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤ |ρhat n ω - ρ|}) atTop (𝓝 0)) ∧
      (∀ j, ∃ ω₁ ω₂, X j ω₁ ≠ X j ω₂) ∧
      ¬ TendstoInDistribution
        (fun (n : ℕ) ω ↦ if hk : k n < n then √(3 * (k n : ℝ)) * (wlsEviEst (k n) (ρhat n ω)
          (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
          (2 * γ) else 0)
        atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ Real.exp (ω j) - 1
  let b : ℝ → ℝ := fun x ↦ x⁻¹
  have hmeas : ∀ j, Measurable (X j) := fun j ↦
    (Real.measurable_exp.comp (measurable_pi_apply j)).sub_const 1
  have hU_eq : ∀ {t : ℝ}, 1 < t → (P.map (X 0)).quantile (1 - 1 / t) = t - 1 := fun {t} ht ↦ by
    have h := ((isParetoTypeTailQuantile_def _ _ _).mp
      isParetoTypeTailQuantile_shiftedPareto).2.2 t ht
    rw [h, Real.rpow_one, mul_sub, mul_one, mul_inv_cancel₀ (zero_lt_one.trans ht).ne']
  have hb_rate_F : Tendsto (fun n ↦ √(Nat.sqrt n : ℝ) *
      b ((P.map (X 0)).quantile (1 - 1 / ((n : ℝ) / (Nat.sqrt n : ℝ))))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using sqrt_natSqrt_mul_inv_div_tendsto_zero.const_mul 2)
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn4
    have hk_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by positivity
    have h2kn_le : 2 * Nat.sqrt n ≤ n := by
      have hle := Nat.sqrt_le n; nlinarith [Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ n)]
    have hr_ge2 : 2 ≤ (n : ℝ) / (Nat.sqrt n : ℝ) :=
      (le_div_iff₀ hk_pos).mpr (by exact_mod_cast h2kn_le)
    have hq_ge : ((n : ℝ) / (Nat.sqrt n : ℝ)) / 2 ≤ (n : ℝ) / (Nat.sqrt n : ℝ) - 1 := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      hU_eq (by linarith : 1 < (n : ℝ) / (Nat.sqrt n : ℝ))]
    dsimp only [b]; rw [abs_of_pos (inv_pos.mpr (by linarith))]
    have hinv_le : ((n : ℝ) / (Nat.sqrt n : ℝ) - 1)⁻¹ ≤ 2 * ((n : ℝ) / (Nat.sqrt n : ℝ))⁻¹ := by
      rw [← one_div, ← one_div]
      exact (one_div_le_one_div_of_le (by positivity) hq_ge).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg _)).trans_eq
      (by rw [inv_div]; ring)
  have hρhat_conv : ∀ η : ℝ, 0 < η →
      Tendsto (fun _ : ℕ ↦ P.real {ω : ℕ → ℝ | η ≤ |(-1 : ℝ) - (-1)|}) atTop (𝓝 0) :=
    fun η hη ↦ by
      simp only [sub_self, abs_zero]
      rw [show {ω : ℕ → ℝ | η ≤ 0} = ∅ by ext _; simp [hη.not_ge], measureReal_empty]
      exact tendsto_const_nhds
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, Nat.sqrt, 1, -1, fun _ _ ↦ -1,
    fun x ↦ (1 + x⁻¹)⁻¹, b, fun t ↦ 1 - t⁻¹, b,
    zero_lt_one, by norm_num, shiftedPareto_iIndepFun, shiftedPareto_identDistrib, hmeas,
    shiftedPareto_cdf_continuous, isParetoTypeTail_shiftedPareto,
    hasSecondOrderSlowVariation_shiftedPareto, isParetoTypeTailQuantile_shiftedPareto,
    hasSecondOrderSlowVariation_shiftedParetoQuantile, natSqrt_tendsto_atTop,
    natSqrt_div_tendsto_zero, sqrt_natSqrt_mul_inv_div_tendsto_zero, hb_rate_F,
    wlsAsympS_neg_one, fun _ ↦ aemeasurable_const, hρhat_conv,
    fun j ↦ ⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩,
    not_tendstoInDistribution_hillScale_wlsEviEst_shiftedPareto⟩
  simp only [X, Real.exp_zero, sub_self, ne_eq]
  linarith [Real.one_lt_exp_iff.mpr one_pos]

end Papers.arxiv_2110_08570
