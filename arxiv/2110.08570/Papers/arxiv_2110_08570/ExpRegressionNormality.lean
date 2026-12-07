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
public import Papers.arxiv_2110_08570.PluginConsistency
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Exponential Regression Asymptotic Normality of the Reduced-Bias WLS EVI Estimator

This module formalizes the exponential regression model `(E7)` asymptotic normality results
underlying Theorem 1 (``, equation `(E18)`) of Ocran, Minkah, and Doku-Amponsah,
*A Reduced-bias weighted least squares estimation of the Extreme Value Index*
(`arXiv:2110.08570v2`), together with sample-size sequence (`along k`) i.i.d. unit-exponential
bridges under standard Lean axioms.

## Main declarations (in `Papers.arxiv_2110_08570`)

- `wlsEviEst_sub_eq_sum_sub`, `wlsEviEst_sub_eq_sum_centered`, `normalizedWlsEviEst_eq_sum`:
  exact finite-sample linear centering decompositions of $\hat{\gamma}_{wls}^+(\rho) - \gamma$ via
  orthogonality of the WLS intercept weights to the constant and covariate columns.
- `tendstoInDistribution_wlsEviEst_of_exp`: Lyapunov central limit theorem under `(E7)` showing
  $\sqrt{k}(\hat{\gamma}_{wls}^+(\rho) - \gamma) / (\gamma \sigma_{wls}(\rho)) \to_d
  \mathcal{N}(0, 1)$ for known $\rho < 0$ when $\sqrt{k} b_{n,k} \to 0$.
- `tendstoInDistribution_wlsEviEst_of_exp_consistent_rho`,
  `tendstoInDistribution_wlsEviEst_of_exp_random_consistent_rho`: plug-in extensions under `(E7)`
  (sharp repair of Theorem 1, `` / `(E18)`) showing
  $\sqrt{k}(\hat{\gamma}_{wls}^+(\hat{\rho}_k) - \gamma) / (\gamma \sigma_{wls}(\rho)) \to_d
  \mathcal{N}(0, 1)$ for both deterministic consistent sequences $\hat{\rho}_k \to \rho < 0$ and
  arbitrary random consistent estimators $\hat{\rho}_k \to_p \rho < 0$ (without assuming
  independence between $\hat{\rho}_k$ and $Z_k$).
- `tendstoInDistribution_hillScale_wlsEviEst_of_exp_consistent_rho`,
  `tendstoInDistribution_hillScale_wlsEviEst_of_exp_random_consistent_rho`: corollaries under the
  Hill normalization $\sqrt{3k}(\hat{\gamma}_{wls}^+(\hat{\rho}_k) - \gamma) / (2\gamma)$,
  yielding the limiting law $\mathcal{N}(0, \frac{3}{4}\sigma_{wls}^2(\rho))$ whose variance
  strictly exceeds $1$.
- `tendstoInDistribution_wlsEviEst_of_iid_exp_along`,
  `tendsto_measureReal_abs_sqrt_mul_wlsEviEst_sub_of_iid_exp_consistent_rho_along`:
  asymptotic normality and random plug-in equivalence along a sample-size sequence
  $k(n) \to \infty$ for triangular arrays of i.i.d. $\mathrm{Exp}(1)$ random variables on a fixed
  probability space.

## Source correspondence

- `WLS-April9-2022.tex`, Section 2.1 (``, ``, ``).

## Formalization Notes

See `Papers/arxiv_2110_08570/README.md` (`## Formalization Notes`) for the sharp repair of
`` / `(E18)`: the paper drops the $O(1/k)$ terms $2 S_1 \dot{S} / S_2 + S_1^2 \ddot{S} /
S_2^2$ in $\mathrm{Var}(\hat{\gamma}_{wls}^+)$ and states
$\sqrt{3k}(\hat{\gamma}_{wls}^+ - \gamma) / (2\gamma) \to_d \mathcal{N}(0, 1)$, whereas the true
limiting variance under that scaling is $\frac{3}{4}\sigma_{wls}^2(\rho) > 1$.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace Papers.arxiv_2110_08570

/-! ### Finite-Sample Centering Decompositions and Rate Helpers -/

/-- General finite-sample centering decomposition of $\hat{\gamma}_{wls}^+(\rho) - \gamma$ for any
intercept $\gamma$, slope $b$, and $k \ge 1$, exposing the residual covariate inner product. -/
theorem wlsEviEst_sub_eq_sum_sub {k : ℕ} (hk : 0 < k) (ρ γ b : ℝ) (Z : Fin k → ℝ) :
    wlsEviEst k ρ Z - γ =
      (∑ j : Fin k, wlsInterceptWeight k ρ j * (Z j - (γ + b * wlsCovariate k ρ j))) +
        b * ∑ j : Fin k, wlsInterceptWeight k ρ j * wlsCovariate k ρ j := by
  have hsplit :
      (∑ j : Fin k, wlsInterceptWeight k ρ j * (Z j - (γ + b * wlsCovariate k ρ j))) =
        (∑ j : Fin k, wlsInterceptWeight k ρ j * Z j) -
          γ * (∑ j : Fin k, wlsInterceptWeight k ρ j) -
          b * ∑ j : Fin k, wlsInterceptWeight k ρ j * wlsCovariate k ρ j := by
    calc
      (∑ j : Fin k, wlsInterceptWeight k ρ j * (Z j - (γ + b * wlsCovariate k ρ j)))
          = ∑ j : Fin k,
              (wlsInterceptWeight k ρ j * Z j - γ * wlsInterceptWeight k ρ j -
                b * (wlsInterceptWeight k ρ j * wlsCovariate k ρ j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin k, wlsInterceptWeight k ρ j * Z j) -
            γ * (∑ j : Fin k, wlsInterceptWeight k ρ j) -
            b * ∑ j : Fin k, wlsInterceptWeight k ρ j * wlsCovariate k ρ j := by
            simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsplit, ← wlsEviEst_eq_sum, sum_wlsInterceptWeight hk, mul_one]
  ring

/-- Exact finite-sample centering identity $\hat{\gamma}_{wls}^+(\rho) - \gamma =
\sum_{j=0}^{k-1} w_{k,j}(\rho) (Z_{j+1} - (\gamma + b C_{j+1}(\rho)))$ whenever $k \ge 1$ and
$S_2(k, \rho) \ne 0$: orthogonality of the intercept weights eliminates any bias $b$ identically. -/
theorem wlsEviEst_sub_eq_sum_centered {k : ℕ} (hk : 0 < k) {ρ : ℝ} (hs2 : wlsS2 k ρ ≠ 0)
    (γ b : ℝ) (Z : Fin k → ℝ) :
    wlsEviEst k ρ Z - γ =
      ∑ j : Fin k, wlsInterceptWeight k ρ j * (Z j - (γ + b * wlsCovariate k ρ j)) := by
  rw [wlsEviEst_sub_eq_sum_sub hk ρ γ b Z, sum_wlsInterceptWeight_mul_covariate k hs2,
    mul_zero, add_zero]

/-- Normalized triangular-array representation of
$\sqrt{k}(\hat{\gamma}_{wls}^+(\rho) - \gamma) / (\gamma \sigma_{wls}(\rho))$ for $k \ge 2$ and
$\rho < 0$. -/
theorem normalizedWlsEviEst_eq_sum {k : ℕ} (hk : 2 ≤ k) {γ ρ : ℝ} (hρ : ρ < 0) (b : ℝ)
    (Z : Fin k → ℝ) :
    √(k : ℝ) * (wlsEviEst k ρ Z - γ) / (γ * √(wlsAsympVar ρ)) =
      ∑ j : Fin k,
        (√(k : ℝ) / (γ * √(wlsAsympVar ρ)) * wlsInterceptWeight k ρ j) *
          (Z j - (γ + b * wlsCovariate k ρ j)) := by
  rw [wlsEviEst_sub_eq_sum_centered (by omega) (wlsS2_pos hk hρ.ne).ne' γ b Z, div_eq_mul_inv,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem tendsto_zero_of_tendsto_sqrt_mul {b : ℕ → ℝ}
    (hb : Tendsto (fun k : ℕ ↦ √(k : ℝ) * b k) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hb ⊢
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hsqrt1 : (1 : ℝ) ≤ √(k : ℝ) := by
    simpa using Real.sqrt_le_sqrt hk1
  rw [norm_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [abs_nonneg (b k)]

private theorem add_pow_three_le_four_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  have hsq : 0 ≤ 3 * (a + b) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg ha hb)) (sq_nonneg (a - b))
  linarith [show 4 * (a ^ 3 + b ^ 3) - (a + b) ^ 3 = 3 * (a + b) * (a - b) ^ 2 by ring]

private theorem integrable_abs_sub_pow_three_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hX : HasLaw X (expMeasure μ⁻¹) P) :
    Integrable (fun ω ↦ |X ω - μ| ^ (3 : ℝ)) P := by
  have hr : 0 < μ⁻¹ := inv_pos.mpr hμ
  have hX3 : Integrable (fun ω ↦ X ω ^ 3) P :=
    hX.integrable_comp (TauCeti.Probability.integrable_pow_expMeasure hr 3)
  have hrhs_int : Integrable (fun ω ↦ 4 * (X ω ^ 3 + μ ^ 3)) P :=
    (hX3.add (integrable_const _)).const_mul 4
  have hae : ∀ᵐ ω ∂P, |X ω - μ| ^ (3 : ℝ) ≤ 4 * (X ω ^ 3 + μ ^ 3) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX] with ω hω
    have hnat : |X ω - μ| ^ (3 : ℝ) = |X ω - μ| ^ (3 : ℕ) := by norm_cast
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
  refine hrhs_int.mono' hlhs_meas ?_
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact hω

private theorem tendstoInDistribution_congr' {Ω : ℕ → Type*} {mΩ : ∀ k, MeasurableSpace (Ω k)}
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : (k : ℕ) → Ω k → ℝ} {Z : Ω' → ℝ}
    (hY_meas : ∀ k, AEMeasurable (Y k) (P k))
    (hXY : ∀ᶠ k in atTop, X k = Y k)
    (hX : TendstoInDistribution X atTop Z P P') :
    TendstoInDistribution Y atTop Z P P' where
  forall_aemeasurable := hY_meas
  aemeasurable_limit := hX.aemeasurable_limit
  tendsto := hX.tendsto.congr' <| by
    filter_upwards [hXY] with k hk
    rw [hk]

/-- Almost-everywhere measurability of the WLS EVI estimator `wlsEviEst k ρ` for fixed `ρ` when
the responses `Z j` are `AEMeasurable`. -/
theorem aemeasurable_wlsEviEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (k : ℕ) (ρ : ℝ) {Z : Fin k → Ω → ℝ} (hmeas : ∀ j : Fin k, AEMeasurable (Z j) P) :
    AEMeasurable (fun ω ↦ wlsEviEst k ρ (fun j ↦ Z j ω)) P := by
  have hsum : (fun ω ↦ wlsEviEst k ρ (fun j ↦ Z j ω)) =
      fun ω ↦ ∑ j ∈ (Finset.univ : Finset (Fin k)), wlsInterceptWeight k ρ j * Z j ω := by
    ext ω
    exact wlsEviEst_eq_sum k ρ (fun j ↦ Z j ω)
  rw [hsum]
  exact Finset.aemeasurable_fun_sum _ fun j _ ↦ aemeasurable_const.mul (hmeas j)

private theorem integrable_fin_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {f : Fin k → Ω → ℝ} (hf : ∀ j : Fin k, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j : Fin k, f j ω) P := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun j ↦ hf j.castSucc).add (hf (Fin.last m))

private theorem memLp_fin_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} {k : ℕ} {f : Fin k → Ω → ℝ} (hf : ∀ j : Fin k, MemLp (f j) p P) :
    MemLp (fun ω ↦ ∑ j : Fin k, f j ω) p P := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hfun : (fun ω ↦ ∑ j : Fin (m + 1), f j ω) =
        (fun ω ↦ ∑ j : Fin m, f j.castSucc ω) + f (Fin.last m) := by
      ext ω; simp [Fin.sum_univ_castSucc]
    rw [hfun]; exact (ih fun j ↦ hf j.castSucc).add (hf (Fin.last m))

private theorem integral_fin_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {f : Fin k → Ω → ℝ} (hint : ∀ j : Fin k, Integrable (f j) P) :
    ∫ ω, ∑ j : Fin k, f j ω ∂P = ∑ j : Fin k, ∫ ω, f j ω ∂P := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [Fin.sum_univ_castSucc]
    rw [integral_add (integrable_fin_sum fun j ↦ hint j.castSucc) (hint (Fin.last m)),
      ih fun j ↦ hint j.castSucc]

/-! ### Asymptotic Normality for Known $\rho < 0$ -/

/-- **Asymptotic normality of $\hat{\gamma}_{wls}^+(\rho)$ for known $\rho < 0$**: under
independent exponential responses $Z_{k,j} \sim \mathrm{Exp}((\gamma + b_k C_j(\rho))^{-1})$ with
$\gamma > 0$, $\rho < 0$, and $\sqrt{k} b_k \to 0$, the standardized WLS estimator
$\sqrt{k}(\hat{\gamma}_{wls}^+(\rho) - \gamma) / (\gamma \sigma_{wls}(\rho))$ converges in
distribution to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_wlsEviEst_of_exp {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z_norm : Ω' → ℝ} (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P')
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto (fun k : ℕ ↦ √(k : ℝ) * b k) atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hmeas : ∀ k, ∀ j : Fin k, AEMeasurable (Z k j) (P k))
    (hindep : ∀ k, iIndepFun (Z k) (P k))
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k)) :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦ √(k : ℝ) * (wlsEviEst k ρ (fun j ↦ Z k j ω) - γ) / (γ * √(wlsAsympVar ρ)))
      atTop Z_norm P P' := by
  have hb0 : Tendsto b atTop (𝓝 0) := tendsto_zero_of_tendsto_sqrt_mul hb
  have hb_small : ∀ᶠ k in atTop, |b k| ≤ γ / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hb0).eventually (Iic_mem_nhds (by positivity))
  have hvar_pos : 0 < wlsAsympVar ρ := wlsAsympVar_pos hρ
  have hden_pos : 0 < γ * √(wlsAsympVar ρ) := mul_pos hγ (Real.sqrt_pos.mpr hvar_pos)
  have hev : ∀ᶠ k in atTop,
      2 ≤ k ∧
      (∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k)) ∧
      |b k| ≤ γ / 2 :=
    (eventually_ge_atTop 2).and (hlaw.and hb_small)
  rw [eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  have hμ_pos : ∀ k, K₀ ≤ k → ∀ j : Fin k, 0 < γ + b k * wlsCovariate k ρ j := by
    intro k hk j
    have hcov_pos : 0 < wlsCovariate k ρ j := wlsCovariate_pos k ρ j
    have hcov_le : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
    have hbk : |b k| ≤ γ / 2 := (hK₀ k hk).2.2
    have habs_le : |b k * wlsCovariate k ρ j| ≤ γ / 2 := by
      rw [abs_mul, abs_of_pos hcov_pos]
      nlinarith
    linarith [(abs_le.mp habs_le).1]
  let s : ℕ → ℝ := fun k ↦ √(k : ℝ) / (γ * √(wlsAsympVar ρ))
  let rowLen : ℕ → ℕ := fun k ↦ if K₀ ≤ k then k else 0
  let X : (k : ℕ) → ℕ → Ω k → ℝ := fun k j ω ↦
    if hk : K₀ ≤ k then
      if hj : j < k then
        s k * wlsInterceptWeight k ρ ⟨j, hj⟩ *
          (Z k ⟨j, hj⟩ ω - (γ + b k * wlsCovariate k ρ ⟨j, hj⟩))
      else 0
    else 0
  have hX_meas : ∀ k, ∀ j < rowLen k, AEStronglyMeasurable (X k j) (P k) := by
    intro k j hj
    dsimp only [rowLen] at hj
    split_ifs at hj with hk
    · simp only [X, dite_eq_left hk, dite_eq_left hj]
      exact (((hK₀ k hk).2.1 ⟨j, hj⟩).aemeasurable.sub aemeasurable_const).const_mul _
        |>.aestronglyMeasurable
    · omega
  have hX_int : ∀ k, ∀ j < rowLen k, Integrable (fun ω ↦ |X k j ω| ^ (2 + (1 : ℝ))) (P k) := by
    intro k j hj
    dsimp only [rowLen] at hj
    split_ifs at hj with hk
    · let idx : Fin k := ⟨j, hj⟩
      have h3 :
          Integrable (fun ω ↦ |Z k idx ω - (γ + b k * wlsCovariate k ρ idx)| ^ (3 : ℝ)) (P k) :=
        integrable_abs_sub_pow_three_of_hasLaw_expMeasure (hμ_pos k hk idx) ((hK₀ k hk).2.1 idx)
      have hfun : (fun ω ↦ |X k j ω| ^ (2 + (1 : ℝ))) =
          fun ω ↦ |s k * wlsInterceptWeight k ρ idx| ^ (3 : ℝ) *
            |Z k idx ω - (γ + b k * wlsCovariate k ρ idx)| ^ (3 : ℝ) := by
        ext ω
        simp only [X, idx, dite_eq_left hk, dite_eq_left hj,
          abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        norm_num
        ring
      rw [hfun]
      exact h3.const_mul _
    · omega
  have hX_mean : ∀ k, ∀ j < rowLen k, ∫ ω, X k j ω ∂(P k) = 0 := by
    intro k j hj
    dsimp only [rowLen] at hj
    split_ifs at hj with hk
    · let idx : Fin k := ⟨j, hj⟩
      have hlaw_j := (hK₀ k hk).2.1 idx
      have hpos_j := hμ_pos k hk idx
      have hint_j : Integrable (Z k idx) (P k) :=
        (hlaw_j.memLp (TauCeti.Probability.memLp_id_expMeasure (inv_pos.mpr hpos_j))).integrable
          one_le_two
      simp only [X, dite_eq_left hk, dite_eq_left hj]
      rw [integral_const_mul,
        integral_sub hint_j (integrable_const _), integral_const, probReal_univ, one_smul,
        integral_of_hasLaw_expMeasure hpos_j hlaw_j, sub_self, mul_zero]
    · omega
  have hX_indep : ∀ k, iIndepFun ((Finset.range (rowLen k)).restrict (X k)) (P k) := by
    intro k
    by_cases hk : K₀ ≤ k
    · have hrow : rowLen k = k := ite_eq_left hk
      let g : ↑(Finset.range (rowLen k)) → Fin k := fun i ↦
        ⟨i.1, by
          have hi_row : i.1 < rowLen k := Finset.mem_range.mp i.2
          omega⟩
      have hg_inj : Function.Injective g := fun i₁ i₂ h ↦ Subtype.ext (Fin.mk.inj h)
      have hpre := (hindep k).precomp hg_inj
      have hcomp := hpre.comp
        (fun (i : ↑(Finset.range (rowLen k))) (x : ℝ) ↦
          s k * wlsInterceptWeight k ρ (g i) * (x - (γ + b k * wlsCovariate k ρ (g i))))
        (fun _ ↦ by fun_prop)
      refine hcomp.congr fun i ↦ Filter.Eventually.of_forall fun ω ↦ ?_
      have hi_lt : i.1 < k := (g i).isLt
      simp only [Finset.restrict, X, g, Function.comp_apply, dite_eq_left hk, dite_eq_left hi_lt]
    · have hrow : rowLen k = 0 := ite_eq_right hk
      rw [iIndepFun_iff]
      intro s' f' _
      have hs'_empty : s' = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i
        have hi : i.1 < rowLen k := Finset.mem_range.mp i.2
        omega
      subst hs'_empty
      simp
  have hX_sq_eq : ∀ k, K₀ ≤ k →
      (∑ j ∈ Finset.range (rowLen k), ∫ ω, X k j ω ^ 2 ∂(P k)) =
        ((k : ℝ) / (γ ^ 2 * wlsAsympVar ρ)) *
          ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2 * (γ + b k * wlsCovariate k ρ j) ^ 2 := by
    intro k hk
    have hrow : rowLen k = k := ite_eq_left hk
    have hrange_eq :
        (∑ j ∈ Finset.range (rowLen k), ∫ ω, X k j ω ^ 2 ∂(P k)) =
          ∑ j : Fin k, ∫ ω, X k (j : ℕ) ω ^ 2 ∂(P k) := by
      rw [hrow, Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [dite_eq_left (Finset.mem_range.mp hj)]
    rw [hrange_eq]
    have hterm : ∀ j : Fin k,
        ∫ ω, X k (j : ℕ) ω ^ 2 ∂(P k) =
          ((k : ℝ) / (γ ^ 2 * wlsAsympVar ρ)) *
            (wlsInterceptWeight k ρ j ^ 2 * (γ + b k * wlsCovariate k ρ j) ^ 2) := by
      intro j
      have hlaw_j := (hK₀ k hk).2.1 j
      have hpos_j := hμ_pos k hk j
      have hZ_mem : MemLp (Z k j) 2 (P k) :=
        hlaw_j.memLp (TauCeti.Probability.memLp_id_expMeasure (inv_pos.mpr hpos_j))
      have hX_mem : MemLp (X k (j : ℕ)) 2 (P k) := by
        have hfun : X k (j : ℕ) = fun ω ↦
            s k * wlsInterceptWeight k ρ j * (Z k j ω - (γ + b k * wlsCovariate k ρ j)) := by
          ext ω
          dsimp only [X]
          rw [dite_eq_left hk, dite_eq_left j.isLt]
        rw [hfun]
        exact (hZ_mem.sub (memLp_const _)).const_mul _
      have hmean_j : ∫ ω, X k (j : ℕ) ω ∂(P k) = 0 :=
        hX_mean k (j : ℕ) (by rw [hrow]; exact j.isLt)
      have hv_eq := variance_eq_sub hX_mem
      change variance (X k (j : ℕ)) (P k) =
        ∫ ω, X k (j : ℕ) ω ^ 2 ∂(P k) - (∫ ω, X k (j : ℕ) ω ∂(P k)) ^ 2 at hv_eq
      rw [hmean_j, zero_pow two_ne_zero, sub_zero] at hv_eq
      rw [← hv_eq]
      have hfun : X k (j : ℕ) = fun ω ↦
          s k * wlsInterceptWeight k ρ j * (Z k j ω - (γ + b k * wlsCovariate k ρ j)) := by
        ext ω
        dsimp only [X]
        rw [dite_eq_left hk, dite_eq_left j.isLt]
      rw [hfun, variance_const_mul,
        variance_sub_const hlaw_j.aemeasurable.aestronglyMeasurable _,
        variance_of_hasLaw_expMeasure hpos_j hlaw_j]
      have hs2 : s k ^ 2 = (k : ℝ) / (γ ^ 2 * wlsAsympVar ρ) := by
        dsimp only [s]
        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt hvar_pos.le]
      rw [mul_pow, hs2]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
  have hX_var : Tendsto (fun k ↦ ∑ j ∈ Finset.range (rowLen k), ∫ ω, X k j ω ^ 2 ∂(P k))
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    have hw2 := tendsto_k_mul_sum_wlsInterceptWeight_sq hρ
    have hb_abs : Tendsto (fun k ↦ |b k|) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hb0
    have hval : γ ^ 2 / (γ ^ 2 * wlsAsympVar ρ) * wlsAsympVar ρ = 1 := by
      have hγ0 : γ ≠ 0 := hγ.ne'
      have hv0 : wlsAsympVar ρ ≠ 0 := hvar_pos.ne'
      field_simp
    have hlow_lim : Tendsto (fun k : ℕ ↦ (γ - |b k|) ^ 2 / (γ ^ 2 * wlsAsympVar ρ) *
        ((k : ℝ) * ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2)) atTop (𝓝 1) := by
      have hnum : Tendsto (fun k ↦ (γ - |b k|) ^ 2) atTop (𝓝 (γ ^ 2)) := by
        simpa using ((tendsto_const_nhds (x := γ)).sub hb_abs).pow 2
      have hprod := (hnum.div_const (γ ^ 2 * wlsAsympVar ρ)).mul hw2
      rwa [hval] at hprod
    have hhigh_lim : Tendsto (fun k : ℕ ↦ (γ + |b k|) ^ 2 / (γ ^ 2 * wlsAsympVar ρ) *
        ((k : ℝ) * ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2)) atTop (𝓝 1) := by
      have hnum : Tendsto (fun k ↦ (γ + |b k|) ^ 2) atTop (𝓝 (γ ^ 2)) := by
        simpa using ((tendsto_const_nhds (x := γ)).add hb_abs).pow 2
      have hprod := (hnum.div_const (γ ^ 2 * wlsAsympVar ρ)).mul hw2
      rwa [hval] at hprod
    have hcov_bd : ∀ k (j : Fin k), |b k * wlsCovariate k ρ j| ≤ |b k| := fun k j ↦ by
      rw [abs_mul, abs_of_pos (wlsCovariate_pos k ρ j)]
      exact mul_le_of_le_one_right (abs_nonneg _) (wlsCovariate_le_one hρ.le j)
    rw [NNReal.coe_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop K₀] with k hk
      rw [hX_sq_eq k hk]
      have hbk : |b k| ≤ γ / 2 := (hK₀ k hk).2.2
      have hsum_ge : (γ - |b k|) ^ 2 * ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2 ≤
          ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2 * (γ + b k * wlsCovariate k ρ j) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_comm (wlsInterceptWeight k ρ j ^ 2)]
        have h1 : γ - |b k| ≤ γ + b k * wlsCovariate k ρ j := by
          linarith [(abs_le.mp (hcov_bd k j)).1]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h1 2) (sq_nonneg _)
      calc (γ - |b k|) ^ 2 / (γ ^ 2 * wlsAsympVar ρ) *
            ((k : ℝ) * ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2)
          = ((k : ℝ) / (γ ^ 2 * wlsAsympVar ρ)) *
              ((γ - |b k|) ^ 2 * ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    · filter_upwards [eventually_ge_atTop K₀] with k hk
      rw [hX_sq_eq k hk]
      have hsum_le :
          (∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2 * (γ + b k * wlsCovariate k ρ j) ^ 2) ≤
            (γ + |b k|) ^ 2 * ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_comm (wlsInterceptWeight k ρ j ^ 2)]
        have h1 : γ + b k * wlsCovariate k ρ j ≤ γ + |b k| := by
          linarith [(abs_le.mp (hcov_bd k j)).2]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hμ_pos k hk j).le h1 2) (sq_nonneg _)
      calc ((k : ℝ) / (γ ^ 2 * wlsAsympVar ρ)) *
            ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2 * (γ + b k * wlsCovariate k ρ j) ^ 2
          ≤ ((k : ℝ) / (γ ^ 2 * wlsAsympVar ρ)) *
              ((γ + |b k|) ^ 2 * ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = _ := by ring
  have hX_lyap :
      Tendsto (fun k ↦ ∑ j ∈ Finset.range (rowLen k), ∫ ω, |X k j ω| ^ (2 + (1 : ℝ)) ∂(P k))
        atTop (𝓝 0) := by
    let Y : (k : ℕ) → Fin k → Ω k → ℝ := fun k j ω ↦
      wlsInterceptWeight k ρ j * (Z k j ω - (γ + b k * wlsCovariate k ρ j))
    let S2 : ℕ → ℝ := fun k ↦ ∑ j : Fin k, variance (Y k j) (P k)
    have hlyap_Y := tendsto_lyapunov_wls_sum hγ hρ hb0 hlaw
    dsimp only [Y, S2] at hlyap_Y
    have hS2_scaled : Tendsto (fun k : ℕ ↦ s k ^ 2 * S2 k) atTop (𝓝 1) := by
      have hev_eq :
          (fun k : ℕ ↦ ∑ j ∈ Finset.range (rowLen k), ∫ ω, X k j ω ^ 2 ∂(P k)) =ᶠ[atTop]
            fun k : ℕ ↦ s k ^ 2 * S2 k := by
        filter_upwards [eventually_ge_atTop K₀] with k hk
        rw [hX_sq_eq k hk]
        have hs2 : s k ^ 2 = (k : ℝ) / (γ ^ 2 * wlsAsympVar ρ) := by
          dsimp only [s]
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt hvar_pos.le]
        dsimp only [S2]
        rw [hs2, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlaw_j := (hK₀ k hk).2.1 j
        have hpos_j := hμ_pos k hk j
        dsimp only [Y]
        rw [variance_const_mul,
          variance_sub_const hlaw_j.aemeasurable.aestronglyMeasurable _,
          variance_of_hasLaw_expMeasure hpos_j hlaw_j]
      exact hX_var.congr' hev_eq
    have hpref :
        Tendsto (fun k : ℕ ↦ (s k ^ 2 * S2 k) ^ ((2 + (1 : ℝ)) / 2)) atTop (𝓝 1) := by
      have hcont : Continuous fun x : ℝ ↦ x ^ ((2 + (1 : ℝ)) / 2) :=
        Real.continuous_rpow_const (by norm_num)
      have hcomp := (hcont.tendsto 1).comp hS2_scaled
      rw [Real.one_rpow] at hcomp
      exact hcomp
    have hprod_zero :
        Tendsto (fun k : ℕ ↦
          (s k ^ 2 * S2 k) ^ ((2 + (1 : ℝ)) / 2) *
            ((S2 k ^ ((2 + (1 : ℝ)) / 2))⁻¹ *
              ∑ j : Fin k, ∫ ω, |Y k j ω| ^ (2 + (1 : ℝ)) ∂(P k))) atTop (𝓝 0) := by
      have hmul := hpref.mul hlyap_Y
      rw [one_mul] at hmul
      exact hmul
    refine hprod_zero.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hk0 : 0 < k := by have := (hK₀ k hk).1; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hs_pos : 0 < s k := div_pos (Real.sqrt_pos.mpr hk_pos) hden_pos
    have hS2_pos : 0 < S2 k := by
      have h1 : (γ ^ 2 / 4) * (1 / (k : ℝ)) ≤ S2 k := by
        have hterm :
            ∀ j : Fin k, (γ ^ 2 / 4) * wlsInterceptWeight k ρ j ^ 2 ≤ variance (Y k j) (P k) := by
          intro j
          have hlaw_j := (hK₀ k hk).2.1 j
          have hpos_j := hμ_pos k hk j
          have hcov_pos : 0 < wlsCovariate k ρ j := wlsCovariate_pos k ρ j
          have hcov_le : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
          have hbk : |b k| ≤ γ / 2 := (hK₀ k hk).2.2
          have habs_le : |b k * wlsCovariate k ρ j| ≤ γ / 2 := by
            rw [abs_mul, abs_of_pos hcov_pos]
            nlinarith
          have hlow : γ / 2 ≤ γ + b k * wlsCovariate k ρ j := by linarith [(abs_le.mp habs_le).1]
          dsimp only [Y]
          rw [variance_const_mul,
            variance_sub_const hlaw_j.aemeasurable.aestronglyMeasurable _,
            variance_of_hasLaw_expMeasure hpos_j hlaw_j]
          have hsq : γ ^ 2 / 4 ≤ (γ + b k * wlsCovariate k ρ j) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (wlsInterceptWeight k ρ j)]
        calc
          (γ ^ 2 / 4) * (1 / (k : ℝ))
              ≤ (γ ^ 2 / 4) * ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2 :=
                mul_le_mul_of_nonneg_left (one_div_le_sum_wlsInterceptWeight_sq hk0 ρ)
                  (by positivity)
          _ = ∑ j : Fin k, (γ ^ 2 / 4) * wlsInterceptWeight k ρ j ^ 2 := Finset.mul_sum _ _ _
          _ ≤ S2 k := Finset.sum_le_sum fun j _ ↦ hterm j
      exact lt_of_lt_of_le (by positivity) h1
    have hrow : rowLen k = k := ite_eq_left hk
    have hrange_lyap :
        (∑ j ∈ Finset.range (rowLen k), ∫ ω, |X k j ω| ^ (2 + (1 : ℝ)) ∂(P k)) =
          ∑ j : Fin k, ∫ ω, |X k (j : ℕ) ω| ^ (2 + (1 : ℝ)) ∂(P k) := by
      rw [hrow, Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [dite_eq_left (Finset.mem_range.mp hj)]
    rw [hrange_lyap]
    symm
    have hsum_X :
        (∑ j : Fin k, ∫ ω, |X k (j : ℕ) ω| ^ (2 + (1 : ℝ)) ∂(P k)) =
          s k ^ (2 + (1 : ℝ)) * ∑ j : Fin k, ∫ ω, |Y k j ω| ^ (2 + (1 : ℝ)) ∂(P k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfun : (fun ω ↦ |X k (j : ℕ) ω| ^ (2 + (1 : ℝ))) =
          fun ω ↦ s k ^ (2 + (1 : ℝ)) * |Y k j ω| ^ (2 + (1 : ℝ)) := by
        ext ω
        dsimp only [X, Y]
        rw [dite_eq_left hk, dite_eq_left j.isLt, mul_assoc, abs_mul, abs_of_pos hs_pos,
          Real.mul_rpow hs_pos.le (abs_nonneg _)]
      rw [hfun, integral_const_mul]
    rw [hsum_X, Real.mul_rpow (sq_nonneg _) hS2_pos.le,
      ← Real.rpow_natCast (s k) 2, ← Real.rpow_mul hs_pos.le,
      show ((2 : ℕ) : ℝ) * ((2 + (1 : ℝ)) / 2) = 2 + (1 : ℝ) by norm_num,
      mul_assoc, ← mul_assoc (S2 k ^ ((2 + (1 : ℝ)) / 2)),
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hS2_pos _).ne', one_mul]
  have hclt := tendstoInDistribution_sum_of_lyapunov (δ := 1) zero_lt_one
    hX_meas hX_int hX_lyap hX_indep hX_mean hX_var hZ_norm
  refine tendstoInDistribution_congr' ?_ ?_ hclt
  · intro k
    exact ((aemeasurable_wlsEviEst k ρ (hmeas k)).sub aemeasurable_const).const_mul _ |>.div_const _
  · filter_upwards [eventually_ge_atTop K₀] with k hk
    ext ω
    have hrow : rowLen k = k := ite_eq_left hk
    have hrange_eq :
        (∑ j ∈ Finset.range (rowLen k), X k j ω) = ∑ j : Fin k, X k (j : ℕ) ω := by
      rw [hrow, Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [dite_eq_left (Finset.mem_range.mp hj)]
    rw [hrange_eq, normalizedWlsEviEst_eq_sum (hK₀ k hk).1 hρ (b k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [X, s]
    rw [dite_eq_left hk, dite_eq_left j.isLt]

/-! ### Plug-in Asymptotic Normality under Consistent $\hat{\rho}_k \to \rho < 0$ -/

private theorem integrable_cexp_mul_I {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ) (t : ℝ) :
    Integrable (fun ω ↦ Complex.exp ((t * f ω : ℝ) * Complex.I)) μ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)

private theorem cexp_mul_I_sub (t a b : ℝ) :
    Complex.exp ((t * (a + b) : ℝ) * Complex.I) - Complex.exp ((t * a : ℝ) * Complex.I) =
      Complex.exp ((t * a : ℝ) * Complex.I) * (Complex.exp ((t * b : ℝ) * Complex.I) - 1) := by
  have harg : ((t * (a + b) : ℝ) : ℂ) * Complex.I =
      ((t * a : ℝ) : ℂ) * Complex.I + ((t * b : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_add]; ring

private theorem norm_charFun_map_add_sub_charFun_map_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Ω → ℝ}
    (hA : AEMeasurable A μ) (hB : Integrable B μ) (t : ℝ) :
    ‖charFun (μ.map (fun ω ↦ A ω + B ω)) t - charFun (μ.map A) t‖ ≤
      |t| * ∫ ω, |B ω| ∂μ := by
  have hAB_meas : AEMeasurable (fun ω ↦ A ω + B ω) μ := hA.add hB.aemeasurable
  have hcharAB : charFun (μ.map (fun ω ↦ A ω + B ω)) t =
      ∫ ω, Complex.exp ((t * (A ω + B ω) : ℝ) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map hAB_meas (by fun_prop)]; simp only [Complex.ofReal_mul]
  have hcharA : charFun (μ.map A) t = ∫ ω, Complex.exp ((t * A ω : ℝ) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map hA (by fun_prop)]; simp only [Complex.ofReal_mul]
  have hintAB := integrable_cexp_mul_I hAB_meas t
  have hintA := integrable_cexp_mul_I hA t
  rw [hcharAB, hcharA, ← integral_sub hintAB hintA]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono :
      ∫ ω, ‖Complex.exp ((t * (A ω + B ω) : ℝ) * Complex.I) -
        Complex.exp ((t * A ω : ℝ) * Complex.I)‖ ∂μ ≤ ∫ ω, |t| * |B ω| ∂μ := by
    refine integral_mono (hintAB.sub hintA).norm (hB.abs.const_mul |t|) fun ω ↦ ?_
    rw [cexp_mul_I_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm _ Complex.I]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * B ω)).trans_eq
      (by rw [Real.norm_eq_abs, abs_mul])
  exact hmono.trans_eq (integral_const_mul |t| _)

private theorem tendsto_integral_abs_of_tendsto_integral_sq {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {B : ∀ k, Ω k → ℝ}
    (hint : ∀ᶠ k in atTop, Integrable (B k) (P k))
    (hint2 : ∀ᶠ k in atTop, Integrable (fun ω ↦ B k ω ^ 2) (P k))
    (hL2 : Tendsto (fun k ↦ ∫ ω, B k ω ^ 2 ∂(P k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, |B k ω| ∂(P k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hscaled : Tendsto (fun k ↦ (∫ ω, B k ω ^ 2 ∂(P k)) / (4 * (ε / 2))) atTop (𝓝 0) := by
    simpa using hL2.div_const (4 * (ε / 2))
  filter_upwards [hint, hint2, (tendsto_order.mp hscaled).2 (ε / 2) hhalf] with k hk1 hk2 hkL2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hle : ∫ ω, |B k ω| ∂(P k) ≤ ∫ ω, (ε / 2 + B k ω ^ 2 / (4 * (ε / 2))) ∂(P k) := by
    refine integral_mono hk1.abs ((integrable_const _).add (hk2.div_const _)) fun ω ↦ ?_
    have h4 : 0 < 4 * (ε / 2) := by positivity
    have hsq : 0 ≤ (2 * (ε / 2) - |B k ω|) ^ 2 := sq_nonneg _
    have hsq_abs : |B k ω| ^ 2 = B k ω ^ 2 := sq_abs (B k ω)
    have hmul : |B k ω| * (4 * (ε / 2)) ≤ (ε / 2) * (4 * (ε / 2)) + B k ω ^ 2 := by nlinarith
    rwa [← le_div_iff₀ h4, add_div, mul_div_cancel_right₀ _ h4.ne'] at hmul
  have hrhs : ∫ ω, (ε / 2 + B k ω ^ 2 / (4 * (ε / 2))) ∂(P k) =
      ε / 2 + (∫ ω, B k ω ^ 2 ∂(P k)) / (4 * (ε / 2)) := by
    rw [integral_add (integrable_const _) (hk2.div_const _), integral_const, probReal_univ,
      one_smul, integral_div]
  linarith

/-- **Asymptotic normality under `(E7)` with deterministic consistent $\hat{\rho}_k \to \rho < 0$**
(analog of Theorem 1, `` / `(E18)`): for $\gamma > 0$, $\rho < 0$, $\sqrt{k} b_k \to 0$,
and any deterministic consistent sequence $\hat{\rho}_k \to \rho$, the studentized plug-in WLS
estimator satisfies
$$\frac{\sqrt{k}\bigl(\hat{\gamma}_{wls}^+(\hat{\rho}_k) - \gamma\bigr)}{\gamma\,\sigma_{wls}(\rho)}
\xrightarrow{d} \mathcal{N}(0, 1).$$ -/
theorem tendstoInDistribution_wlsEviEst_of_exp_consistent_rho {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z_norm : Ω' → ℝ} (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P')
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto (fun k : ℕ ↦ √(k : ℝ) * b k) atTop (𝓝 0))
    {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 ρ))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hmeas : ∀ k, ∀ j : Fin k, AEMeasurable (Z k j) (P k))
    (hindep : ∀ k, iIndepFun (Z k) (P k))
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k)) :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦
        √(k : ℝ) * (wlsEviEst k (ρhat k) (fun j ↦ Z k j ω) - γ) / (γ * √(wlsAsympVar ρ)))
      atTop Z_norm P P' := by
  have hclt_true := tendstoInDistribution_wlsEviEst_of_exp hZ_norm hγ hρ hb hmeas hindep hlaw
  have hb0 : Tendsto b atTop (𝓝 0) := tendsto_zero_of_tendsto_sqrt_mul hb
  have hb_small : ∀ᶠ k in atTop, |b k| ≤ γ / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hb0).eventually (Iic_mem_nhds (by positivity))
  have hvar_pos : 0 < wlsAsympVar ρ := wlsAsympVar_pos hρ
  have hden_pos : 0 < γ * √(wlsAsympVar ρ) := mul_pos hγ (Real.sqrt_pos.mpr hvar_pos)
  let s : ℕ → ℝ := fun k ↦ √(k : ℝ) / (γ * √(wlsAsympVar ρ))
  let A : (k : ℕ) → Ω k → ℝ := fun k ω ↦
    √(k : ℝ) * (wlsEviEst k ρ (fun j ↦ Z k j ω) - γ) / (γ * √(wlsAsympVar ρ))
  let B : (k : ℕ) → Ω k → ℝ := fun k ω ↦
    √(k : ℝ) * (wlsEviEst k (ρhat k) (fun j ↦ Z k j ω) - wlsEviEst k ρ (fun j ↦ Z k j ω)) /
      (γ * √(wlsAsympVar ρ))
  have hA_meas : ∀ k, AEMeasurable (A k) (P k) := fun k ↦
    ((aemeasurable_wlsEviEst k ρ (hmeas k)).sub aemeasurable_const).const_mul _ |>.div_const _
  have hB_meas : ∀ k, AEMeasurable (B k) (P k) := fun k ↦
    ((aemeasurable_wlsEviEst k (ρhat k) (hmeas k)).sub
      (aemeasurable_wlsEviEst k ρ (hmeas k))).const_mul _ |>.div_const _
  have hev : ∀ᶠ k in atTop,
      2 ≤ k ∧ ρhat k < 0 ∧
      (∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k)) ∧
      |b k| ≤ γ / 2 :=
    (eventually_ge_atTop 2).and ((hρhat.eventually (Iio_mem_nhds hρ)).and (hlaw.and hb_small))
  have hB_decomp : ∀ᶠ k in atTop,
      ∃ (B₁ : Ω k → ℝ) (cbias : ℝ),
        B k = (fun ω ↦ B₁ ω + cbias) ∧
        MemLp B₁ 2 (P k) ∧
        ∫ ω, B₁ ω ^ 2 ∂(P k) ≤
          4 / wlsAsympVar ρ *
            ((k : ℝ) *
              ∑ j : Fin k, (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) ^ 2) ∧
        cbias ^ 2 ≤
          ((√(k : ℝ) * b k) / (γ * √(wlsAsympVar ρ))) ^ 2 *
            ((k : ℝ) *
              ∑ j : Fin k, (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) ^ 2) := by
    filter_upwards [hev] with k ⟨hk2, _, hlaw_k, hbk⟩
    have hk0 : 0 < k := by omega
    have hμ_bds : ∀ j : Fin k, 0 < γ + b k * wlsCovariate k ρ j ∧
        γ + b k * wlsCovariate k ρ j ≤ 2 * γ := fun j ↦ by
      have hcov_pos := wlsCovariate_pos k ρ j
      have hcov_le := wlsCovariate_le_one hρ.le j
      have habs_le : |b k * wlsCovariate k ρ j| ≤ γ / 2 := by
        rw [abs_mul, abs_of_pos hcov_pos]
        nlinarith [abs_nonneg (b k)]
      exact ⟨by linarith [(abs_le.mp habs_le).1], by linarith [(abs_le.mp habs_le).2]⟩
    let wdiff : Fin k → ℝ := fun j ↦ wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j
    let B₁ : Ω k → ℝ := fun ω ↦
      ∑ j : Fin k, (s k * wdiff j) * (Z k j ω - (γ + b k * wlsCovariate k ρ j))
    let cbias : ℝ :=
      (√(k : ℝ) * b k / (γ * √(wlsAsympVar ρ))) * ∑ j : Fin k, wdiff j * wlsCovariate k ρ j
    have hZ_mem : ∀ j : Fin k, MemLp (Z k j) 2 (P k) := fun j ↦
      (hlaw_k j).memLp (TauCeti.Probability.memLp_id_expMeasure (inv_pos.mpr (hμ_bds j).1))
    have hB₁_mem : MemLp B₁ 2 (P k) :=
      memLp_fin_sum fun j ↦ ((hZ_mem j).sub (memLp_const _)).const_mul _
    refine ⟨B₁, cbias, ?_, hB₁_mem, ?_, ?_⟩
    · ext ω
      dsimp only [B, B₁, cbias, s, wdiff]
      have h1 : ∑ j : Fin k, (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) = 0 := by
        rw [Finset.sum_sub_distrib, sum_wlsInterceptWeight hk0, sum_wlsInterceptWeight hk0,
          sub_self]
      have hdiff_sum :
          wlsEviEst k (ρhat k) (fun j ↦ Z k j ω) - wlsEviEst k ρ (fun j ↦ Z k j ω) =
            (∑ j : Fin k, (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) *
                (Z k j ω - (γ + b k * wlsCovariate k ρ j))) +
              b k * ∑ j : Fin k,
                (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) *
                  wlsCovariate k ρ j := by
        rw [wlsEviEst_eq_sum, wlsEviEst_eq_sum, ← Finset.sum_sub_distrib]
        calc (∑ j : Fin k, (wlsInterceptWeight k (ρhat k) j * Z k j ω -
              wlsInterceptWeight k ρ j * Z k j ω))
            = ∑ j : Fin k, ((wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) *
                  (Z k j ω - (γ + b k * wlsCovariate k ρ j)) +
                γ * (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) +
                b k * ((wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) *
                  wlsCovariate k ρ j)) := Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ j : Fin k, (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) *
                (Z k j ω - (γ + b k * wlsCovariate k ρ j))) +
              γ * (∑ j : Fin k, (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j)) +
              b k * ∑ j : Fin k, (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) *
                wlsCovariate k ρ j := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
          _ = _ := by rw [h1, mul_zero, add_zero]
      rw [hdiff_sum, mul_add, add_div, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    · have hB₁_mean : ∫ ω, B₁ ω ∂(P k) = 0 := by
        dsimp only [B₁]
        rw [integral_fin_sum
          (f := fun j ω ↦ (s k * wdiff j) * (Z k j ω - (γ + b k * wlsCovariate k ρ j)))
          fun j ↦ (((hZ_mem j).sub (memLp_const _)).const_mul _).integrable one_le_two]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [integral_const_mul,
          integral_sub ((hZ_mem j).integrable one_le_two) (integrable_const _),
          integral_const, probReal_univ, one_smul,
          integral_of_hasLaw_expMeasure (hμ_bds j).1 (hlaw_k j), sub_self, mul_zero]
      have hv_eq := variance_eq_sub hB₁_mem
      change variance B₁ (P k) = ∫ ω, B₁ ω ^ 2 ∂(P k) - (∫ ω, B₁ ω ∂(P k)) ^ 2 at hv_eq
      rw [hB₁_mean, zero_pow two_ne_zero, sub_zero] at hv_eq
      rw [← hv_eq]
      let term : Fin k → Ω k → ℝ := fun j ω ↦
        (s k * wdiff j) * (Z k j ω - (γ + b k * wlsCovariate k ρ j))
      have hindep_mul : iIndepFun term (P k) :=
        (hindep k).comp
          (fun j x ↦ (s k * wdiff j) * (x - (γ + b k * wlsCovariate k ρ j)))
          (fun _ ↦ by fun_prop)
      have hsum : B₁ = ∑ j ∈ (Finset.univ : Finset (Fin k)), term j := by
        ext ω; simp [B₁, term]
      rw [hsum, IndepFun.variance_sum (s := Finset.univ) (X := term)
        (fun j _ ↦ ((hZ_mem j).sub (memLp_const _)).const_mul _)
        (fun _ _ _ _ hij ↦ hindep_mul.indepFun hij)]
      have hs2 : s k ^ 2 = (k : ℝ) / (γ ^ 2 * wlsAsympVar ρ) := by
        dsimp only [s]
        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt hvar_pos.le]
      calc (∑ j : Fin k, variance (term j) (P k))
          = ∑ j : Fin k, (s k * wdiff j) ^ 2 * (γ + b k * wlsCovariate k ρ j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [term]
            rw [variance_const_mul,
              variance_sub_const (hlaw_k j).aemeasurable.aestronglyMeasurable _,
              variance_of_hasLaw_expMeasure (hμ_bds j).1 (hlaw_k j)]
        _ ≤ ∑ j : Fin k, (s k * wdiff j) ^ 2 * (2 * γ) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hμ_bds j).1.le (hμ_bds j).2 2) (sq_nonneg _)
        _ = 4 / wlsAsympVar ρ * ((k : ℝ) * ∑ j : Fin k, wdiff j ^ 2) := by
            have hγ0 : γ ≠ 0 := hγ.ne'
            have hv0 : wlsAsympVar ρ ≠ 0 := hvar_pos.ne'
            simp_rw [mul_pow, hs2]; rw [← Finset.sum_mul, ← Finset.mul_sum]; field_simp; ring
    · dsimp only [cbias]; rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hcs : (∑ j : Fin k, wdiff j * wlsCovariate k ρ j) ^ 2 ≤
          (k : ℝ) * ∑ j : Fin k, (wdiff j * wlsCovariate k ρ j) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
          (fun _ ↦ (1 : ℝ)) (fun j ↦ wdiff j * wlsCovariate k ρ j)
        simpa using h
      refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
        (Nat.cast_nonneg k))
      have hc_pos : 0 ≤ wlsCovariate k ρ j := (wlsCovariate_pos k ρ j).le
      have hc_le : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
      have hc_sq : wlsCovariate k ρ j ^ 2 ≤ 1 := by nlinarith
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hc_sq (sq_nonneg (wdiff j))).trans_eq (mul_one _)
  have hB_int : ∀ᶠ k in atTop, Integrable (B k) (P k) := by
    filter_upwards [hB_decomp] with k ⟨_, _, hB_eq, hB₁_mem, _, _⟩
    rw [hB_eq]; exact (hB₁_mem.integrable one_le_two).add (integrable_const _)
  have hB_int2 : ∀ᶠ k in atTop, Integrable (fun ω ↦ B k ω ^ 2) (P k) := by
    filter_upwards [hB_decomp] with k ⟨_, cbias, hB_eq, hB₁_mem, _, _⟩
    rw [hB_eq]; exact (hB₁_mem.add (memLp_const cbias)).integrable_sq
  have hB_L2 : Tendsto (fun k ↦ ∫ ω, B k ω ^ 2 ∂(P k)) atTop (𝓝 0) := by
    have hw_sub := tendsto_k_mul_sum_wlsInterceptWeight_sub_sq hρ hρhat
    have hbias_scale :
        Tendsto (fun k : ℕ ↦ ((√(k : ℝ) * b k) / (γ * √(wlsAsympVar ρ))) ^ 2) atTop (𝓝 0) := by
      simpa using (hb.div_const (γ * √(wlsAsympVar ρ))).pow 2
    have hlim_rhs : Tendsto (fun k : ℕ ↦
        2 * (4 / wlsAsympVar ρ *
          ((k : ℝ) * ∑ j : Fin k, (wlsInterceptWeight k (ρhat k) j -
            wlsInterceptWeight k ρ j) ^ 2)) +
        2 * (((√(k : ℝ) * b k) / (γ * √(wlsAsympVar ρ))) ^ 2 *
          ((k : ℝ) * ∑ j : Fin k, (wlsInterceptWeight k (ρhat k) j -
            wlsInterceptWeight k ρ j) ^ 2)))
        atTop (𝓝 0) := by
      simpa using ((hw_sub.const_mul (4 / wlsAsympVar ρ)).const_mul 2).add
        ((hbias_scale.mul hw_sub).const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _) ?_
    filter_upwards [hB_decomp] with k ⟨B₁, cbias, hB_eq, hB₁_mem, hB₁_sq, hcbias_sq⟩
    rw [hB_eq]
    have hpt : ∀ ω, (B₁ ω + cbias) ^ 2 ≤ 2 * B₁ ω ^ 2 + 2 * cbias ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg (B₁ ω - cbias)]
    have hint_rhs : Integrable (fun ω ↦ 2 * B₁ ω ^ 2 + 2 * cbias ^ 2) (P k) :=
      (hB₁_mem.integrable_sq.const_mul 2).add (integrable_const _)
    have hmono := integral_mono ((hB₁_mem.add (memLp_const cbias)).integrable_sq) hint_rhs hpt
    change ∫ ω, (B₁ ω + cbias) ^ 2 ∂(P k) ≤ _ at hmono
    rw [integral_add (hB₁_mem.integrable_sq.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
    linarith
  have hB_L1 := tendsto_integral_abs_of_tendsto_integral_sq hB_int hB_int2 hB_L2
  have hAB_eq :
      (fun (k : ℕ) ω ↦
        √(k : ℝ) * (wlsEviEst k (ρhat k) (fun j ↦ Z k j ω) - γ) / (γ * √(wlsAsympVar ρ))) =
        fun (k : ℕ) ω ↦ A k ω + B k ω := by
    ext k ω
    dsimp only [A, B]
    ring
  rw [hAB_eq]
  refine (tendstoInDistribution_iff_tendsto_charFun
    (fun k ↦ (hA_meas k).add (hB_meas k)) hZ_norm.aemeasurable).mpr fun t ↦ ?_
  have hcharA :=
    (tendstoInDistribution_iff_tendsto_charFun hA_meas hZ_norm.aemeasurable).mp hclt_true t
  have hdiff_zero :
      Tendsto (fun k ↦ charFun ((P k).map (fun ω ↦ A k ω + B k ω)) t - charFun ((P k).map (A k)) t)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_t : Tendsto (fun k ↦ |t| * ∫ ω, |B k ω| ∂(P k)) atTop (𝓝 0) := by
      simpa using hB_L1.const_mul |t|
    refine squeeze_zero_norm' ?_ hlim_t
    filter_upwards [hB_int] with k hkB
    rw [norm_norm]
    exact norm_charFun_map_add_sub_charFun_map_le (hA_meas k) hkB t
  have hlim := hdiff_zero.add hcharA
  rw [zero_add] at hlim
  have hfun :
      (fun x ↦ charFun ((P x).map (fun ω ↦ A x ω + B x ω)) t - charFun ((P x).map (A x)) t +
        charFun ((P x).map (A x)) t) = fun n ↦ charFun ((P n).map (A n + B n)) t := by
    ext n
    exact sub_add_cancel _ _
  rwa [hfun] at hlim

/-- **Hill-scaled asymptotic distribution under `(E7)` for deterministic consistent
$\hat{\rho}_k \to \rho < 0$**: under the scaling
$\sqrt{3k}(\hat{\gamma}_{wls}^+(\hat{\rho}_k) - \gamma) / (2\gamma)$ used in equation `(E18)` of
``, the limiting distribution is centered Gaussian with variance
$\frac{3}{4}\sigma_{wls}^2(\rho) > 1$. -/
theorem tendstoInDistribution_hillScale_wlsEviEst_of_exp_consistent_rho {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z_norm : Ω' → ℝ} (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P')
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto (fun k : ℕ ↦ √(k : ℝ) * b k) atTop (𝓝 0))
    {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 ρ))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hmeas : ∀ k, ∀ j : Fin k, AEMeasurable (Z k j) (P k))
    (hindep : ∀ k, iIndepFun (Z k) (P k))
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k)) :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦ √(3 * (k : ℝ)) * (wlsEviEst k (ρhat k) (fun j ↦ Z k j ω) - γ) / (2 * γ))
      atTop (fun ω ↦ (√(3 * wlsAsympVar ρ) / 2) * Z_norm ω) P P' := by
  have hbase :=
    tendstoInDistribution_wlsEviEst_of_exp_consistent_rho hZ_norm hγ hρ hb hρhat hmeas hindep hlaw
  have hcont := hbase.continuous_comp
    (g := fun x : ℝ ↦ (√(3 * wlsAsympVar ρ) / 2) * x) (continuous_const.mul continuous_id)
  have hvar_pos : 0 < wlsAsympVar ρ := wlsAsympVar_pos hρ
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hv0 : √(wlsAsympVar ρ) ≠ 0 := (Real.sqrt_pos.mpr hvar_pos).ne'
  have heq :
      (fun (k : ℕ) ω ↦ √(3 * (k : ℝ)) * (wlsEviEst k (ρhat k) (fun j ↦ Z k j ω) - γ) / (2 * γ)) =
        (fun (k : ℕ) ↦ (fun x : ℝ ↦ (√(3 * wlsAsympVar ρ) / 2) * x) ∘
          fun ω ↦ √(k : ℝ) * (wlsEviEst k (ρhat k) (fun j ↦ Z k j ω) - γ) /
            (γ * √(wlsAsympVar ρ))) := by
    ext k ω
    dsimp only [Function.comp]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) (k : ℝ),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) (wlsAsympVar ρ)]
    field_simp
  rw [heq]
  exact hcont

/-! ### `(E7)` Asymptotic Normality for Random Consistent $\hat{\rho}_k \to_p \rho < 0$ -/

/-- Almost-everywhere measurability of the WLS EVI estimator `wlsEviEst k (ρhat ω)` for a random
`AEMeasurable` tuning parameter `ρhat` and `AEMeasurable` responses `Z j`. -/
theorem aemeasurable_wlsEviEst_random {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (k : ℕ) {ρhat : Ω → ℝ} (hρhat : AEMeasurable ρhat P)
    {Z : Fin k → Ω → ℝ} (hZ : ∀ j : Fin k, AEMeasurable (Z j) P) :
    AEMeasurable (fun ω ↦ wlsEviEst k (ρhat ω) (fun j ↦ Z j ω)) P := by
  have hcov : ∀ j : Fin k, AEMeasurable (fun ω ↦ wlsCovariate k (ρhat ω) j) P := fun j ↦ by
    have hfun : (fun ω ↦ wlsCovariate k (ρhat ω) j) =
        fun ω ↦ (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (-ρhat ω) := by
      ext ω; exact wlsCovariate_def k (ρhat ω) j
    rw [hfun]
    exact aemeasurable_const.pow hρhat.neg
  have hs1 : AEMeasurable (fun ω ↦ wlsS1 k (ρhat ω)) P := by
    have hfun : (fun ω ↦ wlsS1 k (ρhat ω)) =
        fun ω ↦ ∑ j : Fin k, normWlsWeight k j * wlsCovariate k (ρhat ω) j := by
      ext ω; exact wlsS1_def k (ρhat ω)
    rw [hfun]
    exact Finset.aemeasurable_fun_sum _ fun j _ ↦ aemeasurable_const.mul (hcov j)
  have hs2 : AEMeasurable (fun ω ↦ wlsS2 k (ρhat ω)) P := by
    have hfun : (fun ω ↦ wlsS2 k (ρhat ω)) =
        fun ω ↦ (∑ j : Fin k, normWlsWeight k j * wlsCovariate k (ρhat ω) j ^ 2) -
          wlsS1 k (ρhat ω) ^ 2 := by
      ext ω; exact wlsS2_def k (ρhat ω)
    rw [hfun]
    exact (Finset.aemeasurable_fun_sum _ fun j _ ↦
      aemeasurable_const.mul ((hcov j).pow_const 2)).sub (hs1.pow_const 2)
  have hw : ∀ j : Fin k, AEMeasurable (fun ω ↦ wlsInterceptWeight k (ρhat ω) j) P := fun j ↦ by
    have hfun : (fun ω ↦ wlsInterceptWeight k (ρhat ω) j) =
        fun ω ↦ normWlsWeight k j *
          (1 + (wlsS1 k (ρhat ω) ^ 2 - wlsS1 k (ρhat ω) * wlsCovariate k (ρhat ω) j) /
            wlsS2 k (ρhat ω)) := by
      ext ω; exact wlsInterceptWeight_def k (ρhat ω) j
    rw [hfun]
    exact aemeasurable_const.mul
      (aemeasurable_const.add (((hs1.pow_const 2).sub (hs1.mul (hcov j))).div hs2))
  have hfun : (fun ω ↦ wlsEviEst k (ρhat ω) (fun j ↦ Z j ω)) =
      fun ω ↦ ∑ j : Fin k, wlsInterceptWeight k (ρhat ω) j * Z j ω := by
    ext ω; exact wlsEviEst_eq_sum k (ρhat ω) (fun j ↦ Z j ω)
  rw [hfun]
  exact Finset.aemeasurable_fun_sum _ fun j _ ↦ (hw j).mul (hZ j)

/-- Characteristic function perturbation bound using a cutoff at threshold `ε > 0`:
`‖φ_{A+B}(t) - φ_A(t)‖ ≤ |t| * ε + 2 * μ.real {ω | ε ≤ |B ω|}` for any probability measure `μ`. -/
theorem norm_charFun_map_add_sub_charFun_map_le_of_cutoff {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → ℝ} (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖charFun (μ.map (fun ω ↦ A ω + B ω)) t - charFun (μ.map A) t‖ ≤
      |t| * ε + 2 * μ.real {ω | ε ≤ |B ω|} := by
  have hAB_meas : AEMeasurable (fun ω ↦ A ω + B ω) μ := hA.add hB
  have hcharAB : charFun (μ.map (fun ω ↦ A ω + B ω)) t =
      ∫ ω, Complex.exp ((t * (A ω + B ω) : ℝ) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map hAB_meas (by fun_prop)]; simp only [Complex.ofReal_mul]
  have hcharA : charFun (μ.map A) t = ∫ ω, Complex.exp ((t * A ω : ℝ) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map hA (by fun_prop)]; simp only [Complex.ofReal_mul]
  have hintAB := integrable_cexp_mul_I hAB_meas t
  have hintA := integrable_cexp_mul_I hA t
  rw [hcharAB, hcharA, ← integral_sub hintAB hintA]
  refine (norm_integral_le_integral_norm _).trans ?_
  let B' : Ω → ℝ := hB.mk B
  have hB'_meas : Measurable B' := hB.measurable_mk
  have hB_ae : B =ᵐ[μ] B' := hB.ae_eq_mk
  let s : Set Ω := {ω | ε ≤ |B' ω|}
  have hs_meas : MeasurableSet s :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hB'_meas)
  have hs_real : μ.real s = μ.real {ω | ε ≤ |B ω|} := by
    apply measureReal_congr
    filter_upwards [hB_ae] with ω hω
    dsimp only [s]; rw [Set.mem_ofPred_eq, hω]
  have hint_ind : Integrable (s.indicator (fun _ : Ω ↦ (2 : ℝ))) μ :=
    (integrable_const (2 : ℝ)).indicator hs_meas
  have hae_le : ∀ᵐ ω ∂μ,
      ‖Complex.exp ((t * (A ω + B ω) : ℝ) * Complex.I) -
        Complex.exp ((t * A ω : ℝ) * Complex.I)‖ ≤
      |t| * ε + s.indicator (fun _ : Ω ↦ (2 : ℝ)) ω := by
    filter_upwards [hB_ae] with ω hω
    by_cases hmem : ω ∈ s
    · rw [Set.indicator_of_mem hmem]
      have htri := norm_sub_le (Complex.exp ((t * (A ω + B ω) : ℝ) * Complex.I))
        (Complex.exp ((t * A ω : ℝ) * Complex.I))
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I] at htri
      linarith [mul_nonneg (abs_nonneg t) hε.le]
    · rw [Set.indicator_of_notMem hmem, add_zero]
      have hlt : |B ω| < ε := by rw [hω]; exact not_le.mp hmem
      rw [cexp_mul_I_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm _ Complex.I]
      exact ((Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * B ω)).trans_eq
        (by rw [Real.norm_eq_abs, abs_mul])).trans (mul_le_mul_of_nonneg_left hlt.le (abs_nonneg t))
  have hmono := integral_mono_ae (hintAB.sub hintA).norm ((integrable_const _).add hint_ind) hae_le
  have hrhs : ∫ ω, (|t| * ε + s.indicator (fun _ : Ω ↦ (2 : ℝ)) ω) ∂μ =
      |t| * ε + 2 * μ.real {ω | ε ≤ |B ω|} := by
    rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ, one_smul,
      integral_indicator hs_meas, setIntegral_const, smul_eq_mul, hs_real]; ring
  exact hmono.trans_eq hrhs

/-- **Asymptotic normality under `(E7)` for random consistent $\hat{\rho}_k \to_p \rho < 0$**
(analog of Theorem 1, `` / `(E18)`): under the exponential regression model `(E7)` with
$\gamma > 0$, $\rho < 0$, $\sqrt{k} b_k \to 0$, and an arbitrary measurable consistent estimator
$\hat{\rho}_k \to_p \rho$ (without assuming independence between $\hat{\rho}_k$ and $Z_k$),
$$\frac{\sqrt{k}\bigl(\hat{\gamma}_{wls}^+(\hat{\rho}_k) - \gamma\bigr)}{\gamma\,\sigma_{wls}(\rho)}
\xrightarrow{d} \mathcal{N}(0, 1).$$ -/
theorem tendstoInDistribution_wlsEviEst_of_exp_random_consistent_rho {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z_norm : Ω' → ℝ} (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P')
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto (fun k : ℕ ↦ √(k : ℝ) * b k) atTop (𝓝 0))
    {ρhat : (k : ℕ) → Ω k → ℝ}
    (hρhat_meas : ∀ k, AEMeasurable (ρhat k) (P k))
    (hρhat : ∀ η : ℝ, 0 < η →
      Tendsto (fun k ↦ (P k).real {ω | η ≤ |ρhat k ω - ρ|}) atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hmeas : ∀ k, ∀ j : Fin k, AEMeasurable (Z k j) (P k))
    (hindep : ∀ k, iIndepFun (Z k) (P k))
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k)) :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦
        √(k : ℝ) * (wlsEviEst k (ρhat k ω) (fun j ↦ Z k j ω) - γ) / (γ * √(wlsAsympVar ρ)))
      atTop Z_norm P P' := by
  have hclt_true := tendstoInDistribution_wlsEviEst_of_exp hZ_norm hγ hρ hb hmeas hindep hlaw
  have hvar_pos : 0 < wlsAsympVar ρ := wlsAsympVar_pos hρ
  set cscale : ℝ := γ * √(wlsAsympVar ρ)
  have hcscale_pos : 0 < cscale := mul_pos hγ (Real.sqrt_pos.mpr hvar_pos)
  let A : (k : ℕ) → Ω k → ℝ := fun k ω ↦
    √(k : ℝ) * (wlsEviEst k ρ (fun j ↦ Z k j ω) - γ) / cscale
  let B : (k : ℕ) → Ω k → ℝ := fun k ω ↦
    √(k : ℝ) * (wlsEviEst k (ρhat k ω) (fun j ↦ Z k j ω) -
      wlsEviEst k ρ (fun j ↦ Z k j ω)) / cscale
  have hA_meas : ∀ k, AEMeasurable (A k) (P k) := fun k ↦
    (aemeasurable_const.mul
      ((aemeasurable_wlsEviEst_random k aemeasurable_const (hmeas k)).sub
        aemeasurable_const)).div_const _
  have hB_meas : ∀ k, AEMeasurable (B k) (P k) := fun k ↦
    (aemeasurable_const.mul
      ((aemeasurable_wlsEviEst_random k (hρhat_meas k) (hmeas k)).sub
        (aemeasurable_wlsEviEst_random k aemeasurable_const (hmeas k)))).div_const _
  have hB_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ (P k).real {ω | ε ≤ |B k ω|}) atTop (𝓝 0) := fun ε hε ↦ by
    have hraw := tendsto_measureReal_abs_sqrt_mul_wlsEviEst_sub_of_consistent_rho
      hγ hρ hb hρhat hindep hlaw (mul_pos hε hcscale_pos)
    refine hraw.congr fun k ↦ ?_
    congr 1
    ext ω
    simp only [B, Set.mem_ofPred_eq, abs_div, abs_of_pos hcscale_pos, le_div_iff₀ hcscale_pos]
  have hAB_eq :
      (fun (k : ℕ) ω ↦
        √(k : ℝ) * (wlsEviEst k (ρhat k ω) (fun j ↦ Z k j ω) - γ) / (γ * √(wlsAsympVar ρ))) =
        fun (k : ℕ) ω ↦ A k ω + B k ω := by
    ext k ω
    dsimp only [A, B, cscale]
    ring
  rw [hAB_eq]
  refine (tendstoInDistribution_iff_tendsto_charFun
    (fun k ↦ (hA_meas k).add (hB_meas k)) hZ_norm.aemeasurable).mpr fun t ↦ ?_
  have hcharA :=
    (tendstoInDistribution_iff_tendsto_charFun hA_meas hZ_norm.aemeasurable).mp hclt_true t
  have hdiff_zero :
      Tendsto (fun k ↦ charFun ((P k).map (fun ω ↦ A k ω + B k ω)) t - charFun ((P k).map (A k)) t)
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set ε : ℝ := δ / (2 * (|t| + 1))
    have hε : 0 < ε := by positivity
    have htε : |t| * ε < δ / 2 := by
      dsimp only [ε]
      have hden : 0 < |t| + 1 := by positivity
      have h1 : |t| * (δ / (2 * (|t| + 1))) = (|t| / (|t| + 1)) * (δ / 2) := by field_simp
      rw [h1]
      have hlt : |t| / (|t| + 1) < 1 := (div_lt_one hden).mpr (by linarith)
      nlinarith
    have hprob_ev : ∀ᶠ k in atTop, 2 * (P k).real {ω | ε ≤ |B k ω|} < δ / 2 := by
      have hlim : Tendsto (fun k ↦ 2 * (P k).real {ω | ε ≤ |B k ω|}) atTop (𝓝 0) := by
        simpa using (hB_prob ε hε).const_mul 2
      exact hlim.eventually (gt_mem_nhds (half_pos hδ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hprob_ev
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_zero_right]
    have hbd := norm_charFun_map_add_sub_charFun_map_le_of_cutoff (hA_meas k) (hB_meas k) t hε
    linarith [hN k hk]
  have hlim := hdiff_zero.add hcharA
  rw [zero_add] at hlim
  have hfun :
      (fun x ↦ charFun ((P x).map (fun ω ↦ A x ω + B x ω)) t - charFun ((P x).map (A x)) t +
        charFun ((P x).map (A x)) t) = fun n ↦ charFun ((P n).map (fun ω ↦ A n ω + B n ω)) t := by
    ext n
    exact sub_add_cancel _ _
  rwa [hfun] at hlim

/-- **Hill-scaled asymptotic distribution under `(E7)` for random consistent
$\hat{\rho}_k \to_p \rho < 0$**: under the scaling
$\sqrt{3k}(\hat{\gamma}_{wls}^+(\hat{\rho}_k) - \gamma) / (2\gamma)$ used in equation `(E18)` of
``, the limiting distribution is centered Gaussian with variance
$\frac{3}{4}\sigma_{wls}^2(\rho) > 1$. -/
theorem tendstoInDistribution_hillScale_wlsEviEst_of_exp_random_consistent_rho {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z_norm : Ω' → ℝ} (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P')
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto (fun k : ℕ ↦ √(k : ℝ) * b k) atTop (𝓝 0))
    {ρhat : (k : ℕ) → Ω k → ℝ}
    (hρhat_meas : ∀ k, AEMeasurable (ρhat k) (P k))
    (hρhat : ∀ η : ℝ, 0 < η →
      Tendsto (fun k ↦ (P k).real {ω | η ≤ |ρhat k ω - ρ|}) atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hmeas : ∀ k, ∀ j : Fin k, AEMeasurable (Z k j) (P k))
    (hindep : ∀ k, iIndepFun (Z k) (P k))
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k)) :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦
        √(3 * (k : ℝ)) * (wlsEviEst k (ρhat k ω) (fun j ↦ Z k j ω) - γ) / (2 * γ))
      atTop (fun ω ↦ (√(3 * wlsAsympVar ρ) / 2) * Z_norm ω) P P' := by
  have hbase := tendstoInDistribution_wlsEviEst_of_exp_random_consistent_rho
    hZ_norm hγ hρ hb hρhat_meas hρhat hmeas hindep hlaw
  have hcont := hbase.continuous_comp
    (g := fun x : ℝ ↦ (√(3 * wlsAsympVar ρ) / 2) * x) (continuous_const.mul continuous_id)
  have hvar_pos : 0 < wlsAsympVar ρ := wlsAsympVar_pos hρ
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hv0 : √(wlsAsympVar ρ) ≠ 0 := (Real.sqrt_pos.mpr hvar_pos).ne'
  have heq :
      (fun (k : ℕ) ω ↦
          √(3 * (k : ℝ)) * (wlsEviEst k (ρhat k ω) (fun j ↦ Z k j ω) - γ) / (2 * γ)) =
        (fun (k : ℕ) ↦ (fun x : ℝ ↦ (√(3 * wlsAsympVar ρ) / 2) * x) ∘
          fun ω ↦ √(k : ℝ) * (wlsEviEst k (ρhat k ω) (fun j ↦ Z k j ω) - γ) /
            (γ * √(wlsAsympVar ρ))) := by
    ext k ω
    dsimp only [Function.comp]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) (k : ℝ),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) (wlsAsympVar ρ)]
    field_simp
  rw [heq]
  exact hcont

/-! ### Sample-Size Sequence (`along k`) I.I.D. Exponential Bridges -/

private theorem wlsEviEst_cast {m n : ℕ} (h : m = n) (ρ : ℝ) (z : Fin n → ℝ) :
    wlsEviEst m ρ (fun j ↦ z (j.cast h)) = wlsEviEst n ρ z := by
  subst h; rfl

private theorem iIndepFun_comp_fst {Ω Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₂]
    {P : Measure Ω} {Q : Measure Ω₂} [IsProbabilityMeasure Q]
    {ι : Type*} {f : ι → Ω → ℝ} (hf : iIndepFun f P) :
    iIndepFun (fun i (p : Ω × Ω₂) ↦ f i p.1) (P.prod Q) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S sets hS
  have hL : (⋂ i ∈ S, (fun p : Ω × Ω₂ ↦ f i p.1) ⁻¹' sets i) =
      (⋂ i ∈ S, f i ⁻¹' sets i) ×ˢ Set.univ := by ext ⟨ω, x⟩; simp
  have hR : ∀ i, (fun p : Ω × Ω₂ ↦ f i p.1) ⁻¹' sets i = (f i ⁻¹' sets i) ×ˢ Set.univ :=
    fun i ↦ by ext ⟨ω, x⟩; exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
  simp_rw [hL, Measure.prod_prod, measure_univ, mul_one, hR, Measure.prod_prod, measure_univ,
    mul_one]
  exact hf S hS

private theorem iIndepFun_comp_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ι : Type*} {f : ι → Ω₂ → ℝ} (hf : iIndepFun f P₂) :
    iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ f i p.2) (P₁.prod P₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S sets hS
  have hL : (⋂ i ∈ S, (fun p : Ω₁ × Ω₂ ↦ f i p.2) ⁻¹' sets i) =
      Set.univ ×ˢ (⋂ i ∈ S, f i ⁻¹' sets i) := by ext ⟨ω, x⟩; simp
  have hR : ∀ i, (fun p : Ω₁ × Ω₂ ↦ f i p.2) ⁻¹' sets i = Set.univ ×ˢ (f i ⁻¹' sets i) :=
    fun i ↦ by ext ⟨ω, x⟩; exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  simp_rw [hL, Measure.prod_prod, measure_univ, one_mul, hR, Measure.prod_prod, measure_univ,
    one_mul]
  exact hf S hS

private theorem hasLaw_const_mul_pi_expMeasure {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (j : Fin m) :
    HasLaw (fun x : Fin m → ℝ ↦ γ * x j) (expMeasure γ⁻¹)
      (Measure.pi fun _ : Fin m ↦ expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  refine ⟨((continuous_const.mul (continuous_apply j)).measurable).aemeasurable, ?_⟩
  change (Measure.pi fun _ : Fin m ↦ expMeasure 1).map ((fun r : ℝ ↦ γ * r) ∘ Function.eval j) =
    expMeasure γ⁻¹
  rw [← Measure.map_map (measurable_const_mul γ) (measurable_pi_apply j),
    (measurePreserving_eval (fun _ : Fin m ↦ expMeasure (1 : ℝ)) j).map_eq,
    TauCeti.Probability.expMeasure_map_const_mul hγ, one_div]

private theorem hasLaw_const_mul_fst {Ω Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₂]
    {P : Measure Ω} {Q : Measure Ω₂} [IsProbabilityMeasure Q] {γ : ℝ} (hγ : 0 < γ)
    {X : Ω → ℝ} (hX : HasLaw X (expMeasure 1) P) :
    HasLaw (fun p : Ω × Ω₂ ↦ γ * X p.1) (expMeasure γ⁻¹) (P.prod Q) := by
  have hfst : AEMeasurable (fun p : Ω × Ω₂ ↦ X p.1) (P.prod Q) :=
    hX.aemeasurable.comp_quasiMeasurePreserving (measurePreserving_fst.quasiMeasurePreserving)
  have hmap_fst : (P.prod Q).map Prod.fst = P := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hgX_meas : AEMeasurable (fun ω ↦ γ * X ω) ((P.prod Q).map Prod.fst) := by
    rw [hmap_fst]
    exact (measurable_const_mul γ).comp_aemeasurable hX.aemeasurable
  refine ⟨(measurable_const_mul γ).comp_aemeasurable hfst, ?_⟩
  change (P.prod Q).map ((fun ω ↦ γ * X ω) ∘ Prod.fst) = expMeasure γ⁻¹
  rw [← AEMeasurable.map_map_of_aemeasurable hgX_meas measurable_fst.aemeasurable, hmap_fst]
  change P.map ((fun r : ℝ ↦ γ * r) ∘ X) = expMeasure γ⁻¹
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul γ).aemeasurable hX.aemeasurable,
    hX.map_eq, TauCeti.Probability.expMeasure_map_const_mul hγ, one_div]

private theorem hasLaw_const_mul_snd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (j : Fin m) :
    HasLaw (fun p : Ω × (Fin m → ℝ) ↦ γ * p.2 j) (expMeasure γ⁻¹)
      (P.prod (Measure.pi fun _ : Fin m ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let Q : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ expMeasure 1
  have : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  have hmeas_g : Measurable fun x : Fin m → ℝ ↦ γ * x j :=
    (continuous_const.mul (continuous_apply j)).measurable
  refine ⟨(hmeas_g.comp measurable_snd).aemeasurable, ?_⟩
  change (P.prod Q).map ((fun x : Fin m → ℝ ↦ γ * x j) ∘ Prod.snd) = expMeasure γ⁻¹
  rw [← Measure.map_map hmeas_g measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
    (hasLaw_const_mul_pi_expMeasure hγ m j).map_eq]

/-- **Asymptotic normality along a sample-size sequence `k n → ∞` for i.i.d. unit-exponential
arrays**: on a fixed probability space `(Ω, P)`, if `Fstar n : Fin (k n) → Ω → ℝ` are independent
and eventually `Exp(1)`-distributed with `k n → ∞`, then
$\sqrt{k_n}(\hat{\gamma}_{wls}^+(\rho; \gamma F_n^\star) - \gamma)/(\gamma \sigma_{wls}(\rho))
\xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_wlsEviEst_of_iid_exp_along
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z_norm : Ω' → ℝ} (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P')
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    {Fstar : (n : ℕ) → Fin (k n) → Ω → ℝ}
    (hmeas : ∀ n, ∀ j : Fin (k n), AEMeasurable (Fstar n j) P)
    (hindep : ∀ n, iIndepFun (Fstar n) P)
    (hlaw : ∀ᶠ n in atTop, ∀ j : Fin (k n), HasLaw (Fstar n j) (expMeasure 1) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(k n : ℝ) * (wlsEviEst (k n) ρ (fun j ↦ γ * Fstar n j ω) - γ) /
          (γ * √(wlsAsympVar ρ)))
      atTop Z_norm (fun _ ↦ P) P' := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let Ω₀ : ℕ → Type := fun m ↦ Fin m → ℝ
  let P₀ : ∀ m, Measure (Ω₀ m) := fun m ↦ Measure.pi fun _ : Fin m ↦ expMeasure 1
  have : ∀ m, IsProbabilityMeasure (P₀ m) := fun m ↦ by dsimp only [P₀]; infer_instance
  let Z₀ : (m : ℕ) → Fin m → Ω₀ m → ℝ := fun _ j x ↦ γ * x j
  have hmeas₀ : ∀ m, ∀ j : Fin m, AEMeasurable (Z₀ m j) (P₀ m) := fun m j ↦
    ((continuous_const.mul (continuous_apply j)).measurable).aemeasurable
  have hindep₀ : ∀ m, iIndepFun (Z₀ m) (P₀ m) := fun m ↦
    iIndepFun_pi (μ := fun _ : Fin m ↦ expMeasure (1 : ℝ))
      (X := fun _ (r : ℝ) ↦ γ * r) fun _ ↦ (measurable_const_mul γ).aemeasurable
  have hlaw₀ : ∀ᶠ m in atTop,
      ∀ j : Fin m, HasLaw (Z₀ m j) (expMeasure (γ + 0 * wlsCovariate m ρ j)⁻¹) (P₀ m) :=
    Eventually.of_forall fun m j ↦ by
      simpa using hasLaw_const_mul_pi_expMeasure hγ m j
  have hclt₀ := tendstoInDistribution_wlsEviEst_of_exp (Ω := Ω₀) (P := P₀)
    hZ_norm hγ hρ (b := fun _ ↦ 0) (by simp) hmeas₀ hindep₀ hlaw₀
  let g : (m : ℕ) → (Fin m → ℝ) → ℝ := fun m x ↦
    √(m : ℝ) * (wlsEviEst m ρ (fun j ↦ γ * x j) - γ) / (γ * √(wlsAsympVar ρ))
  have hg_meas : ∀ m, Measurable (g m) := fun m ↦ by
    have hfun : g m = fun x : Fin m → ℝ ↦
        √(m : ℝ) * ((∑ j : Fin m, wlsInterceptWeight m ρ j * (γ * x j)) - γ) /
          (γ * √(wlsAsympVar ρ)) := by
      ext x; dsimp only [g]; rw [wlsEviEst_eq_sum]
    rw [hfun]; fun_prop
  have hY_meas : ∀ n, AEMeasurable (fun ω ↦ g (k n) (fun j ↦ Fstar n j ω)) P := fun n ↦
    (hg_meas (k n)).comp_aemeasurable (aemeasurable_pi_iff.mpr (hmeas n))
  refine (tendstoInDistribution_iff_tendsto_charFun hY_meas hZ_norm.aemeasurable).mpr fun t ↦ ?_
  have hchar₀ := ((tendstoInDistribution_iff_tendsto_charFun
    (fun m ↦ (hg_meas m).aemeasurable) hZ_norm.aemeasurable).mp hclt₀ t).comp hk_top
  refine hchar₀.congr' ?_
  filter_upwards [hlaw] with n hlaw_n
  have hpi : P.map (fun ω j ↦ Fstar n j ω) = P₀ (k n) := by
    rw [(hindep n).map_fun_eq_pi_map (hmeas n)]
    exact congrArg Measure.pi (funext fun j ↦ (hlaw_n j).map_eq)
  have hmap : P.map (fun ω ↦ g (k n) (fun j ↦ Fstar n j ω)) = (P₀ (k n)).map (g (k n)) := by
    change P.map (g (k n) ∘ fun ω j ↦ Fstar n j ω) = (P₀ (k n)).map (g (k n))
    rw [← AEMeasurable.map_map_of_aemeasurable (hg_meas (k n)).aemeasurable
      (aemeasurable_pi_iff.mpr (hmeas n)), hpi]
  dsimp only [Function.comp_def]
  rw [hmap]

/-- **Random plug-in equivalence along `k n → ∞` for i.i.d. unit-exponential arrays**:
if `ρhat n →_p ρ < 0` (arbitrary dependence on `Fstar n`) and `k n → ∞`, then
$\sqrt{k_n}\bigl(\hat{\gamma}_{wls}^+(\hat{\rho}_n; \gamma F_n^\star) -
\hat{\gamma}_{wls}^+(\rho; \gamma F_n^\star)\bigr) \to_p 0$. -/
theorem tendsto_measureReal_abs_sqrt_mul_wlsEviEst_sub_of_iid_exp_consistent_rho_along
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    {ρhat : ℕ → Ω → ℝ}
    (hρhat : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P.real {ω | η ≤ |ρhat n ω - ρ|}) atTop (𝓝 0))
    {Fstar : (n : ℕ) → Fin (k n) → Ω → ℝ}
    (hindep : ∀ n, iIndepFun (Fstar n) P)
    (hlaw : ∀ᶠ n in atTop, ∀ j : Fin (k n), HasLaw (Fstar n j) (expMeasure 1) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      P.real {ω | ε ≤ |√(k n : ℝ) *
        (wlsEviEst (k n) (ρhat n ω) (fun j ↦ γ * Fstar n j ω) -
          wlsEviEst (k n) ρ (fun j ↦ γ * Fstar n j ω))|})
      atTop (𝓝 0) := by
  classical
  let f : ℕ → ℝ := fun n ↦ P.real {ω | ε ≤ |√(k n : ℝ) *
    (wlsEviEst (k n) (ρhat n ω) (fun j ↦ γ * Fstar n j ω) -
      wlsEviEst (k n) ρ (fun j ↦ γ * Fstar n j ω))|}
  by_contra hnot
  have hfreq : ∃ δ > 0, ∃ᶠ n in atTop, δ ≤ f n := by
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    rcases hnot with ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
    rcases h N with ⟨n, hn, hfn⟩
    exact ⟨n, hn, by rwa [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg] at hfn⟩
  rcases hfreq with ⟨δ, hδ, hfreq⟩
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hkφ : Tendsto (fun r ↦ k (φ r)) atTop atTop := hk_top.comp hφ_mono.tendsto_atTop
  have hstep : ∀ r₀ : ℕ, ∃ r₁ : ℕ, r₀ < r₁ ∧ k (φ r₀) < k (φ r₁) := fun r₀ ↦ by
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hkφ.eventually (eventually_gt_atTop (k (φ r₀))))
    exact ⟨max (r₀ + 1) S, by omega, hS _ (le_max_right _ _)⟩
  let ψ : ℕ → ℕ := Nat.rec 0 fun _ r ↦ (hstep r).choose
  let σ : ℕ → ℕ := fun r ↦ φ (ψ r)
  let mSeq : ℕ → ℕ := fun r ↦ k (σ r)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun r ↦ (hstep (ψ r)).choose_spec.1
  have hσ_mono : StrictMono σ := hφ_mono.comp hψ_mono
  have hmSeq_mono : StrictMono mSeq := strictMono_nat_of_lt_succ fun r ↦ (hstep (ψ r)).choose_spec.2
  let Q₀ : (m : ℕ) → Measure (Fin m → ℝ) := fun m ↦ Measure.pi fun _ ↦ expMeasure 1
  let Ω₀ : ℕ → Type _ := fun m ↦ Ω × (Fin m → ℝ)
  let P₀ : ∀ m, Measure (Ω₀ m) := fun m ↦ P.prod (Q₀ m)
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ m, IsProbabilityMeasure (Q₀ m) := fun m ↦ by dsimp only [Q₀]; infer_instance
  have : ∀ m, IsProbabilityMeasure (P₀ m) := fun m ↦ by dsimp only [P₀]; infer_instance
  let ρhat₀ : (m : ℕ) → Ω₀ m → ℝ := fun m p ↦
    if h : ∃ r, mSeq r = m then ρhat (σ h.choose) p.1 else ρ
  let Z₀ : (m : ℕ) → Fin m → Ω₀ m → ℝ := fun m j p ↦
    if h : ∃ r, mSeq r = m then γ * Fstar (σ h.choose) (j.cast h.choose_spec.symm) p.1
    else γ * p.2 j
  have hρhat₀ : ∀ η : ℝ, 0 < η →
      Tendsto (fun m ↦ (P₀ m).real {p | η ≤ |ρhat₀ m p - ρ|}) atTop (𝓝 0) := fun η hη ↦ by
    rw [Metric.tendsto_atTop]
    intro τ hτ
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((hρhat η hη).eventually (gt_mem_nhds hτ))
    refine ⟨mSeq N₁ + 1, fun m hm ↦ ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg]
    by_cases h : ∃ r, mSeq r = m
    · have hr_gt : N₁ < h.choose := hmSeq_mono.lt_iff_lt.mp (by linarith [h.choose_spec])
      have hset : {p : Ω₀ m | η ≤ |ρhat₀ m p - ρ|} =
          {ω : Ω | η ≤ |ρhat (σ h.choose) ω - ρ|} ×ˢ Set.univ := by
        ext ⟨ω, x⟩
        simp only [Set.mem_ofPred_eq, ρhat₀, dite_eq_left h]
        exact ⟨fun hx ↦ ⟨hx, trivial⟩, fun hx ↦ hx.1⟩
      rw [hset, measureReal_def, Measure.prod_prod, measure_univ, mul_one]
      exact hN₁ (σ h.choose) (le_trans hr_gt.le (hσ_mono.id_le _))
    · have hset : {p : Ω₀ m | η ≤ |ρhat₀ m p - ρ|} = ∅ := by
        ext ⟨ω, x⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, ρhat₀, dite_eq_right h,
          sub_self, abs_zero]
        exact hη.not_ge
      simpa [hset] using hτ
  have hindep₀ : ∀ m, iIndepFun (Z₀ m) (P₀ m) := fun m ↦ by
    by_cases h : ∃ r, mSeq r = m
    · have hZ_eq :
          Z₀ m = fun j p ↦ γ * Fstar (σ h.choose) (j.cast h.choose_spec.symm) p.1 := by
        ext j p; simp [Z₀, dite_eq_left h]
      rw [hZ_eq]
      exact iIndepFun_comp_fst
        (((hindep (σ h.choose)).precomp (Fin.cast_injective h.choose_spec.symm)).comp
          (fun _ r ↦ γ * r) fun _ ↦ measurable_const_mul γ)
    · have hZ_eq : Z₀ m = fun j p ↦ γ * p.2 j := by ext j p; simp [Z₀, dite_eq_right h]
      rw [hZ_eq]
      exact iIndepFun_comp_snd (iIndepFun_pi (μ := fun _ : Fin m ↦ expMeasure (1 : ℝ))
        (X := fun _ (r : ℝ) ↦ γ * r) fun _ ↦ (measurable_const_mul γ).aemeasurable)
  have hlaw₀ : ∀ᶠ m in atTop, ∀ j : Fin m,
      HasLaw (Z₀ m j) (expMeasure (γ + 0 * wlsCovariate m ρ j)⁻¹) (P₀ m) := by
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hlaw
    refine eventually_atTop.mpr ⟨mSeq N₂ + 1, fun m hm j ↦ ?_⟩
    simp only [zero_mul, add_zero]
    by_cases h : ∃ r, mSeq r = m
    · have hr_gt : N₂ < h.choose := hmSeq_mono.lt_iff_lt.mp (by linarith [h.choose_spec])
      have hZ_eq :
          Z₀ m j = fun p : Ω₀ m ↦ γ * Fstar (σ h.choose) (j.cast h.choose_spec.symm) p.1 := by
        ext p; simp [Z₀, dite_eq_left h]
      rw [hZ_eq]
      exact hasLaw_const_mul_fst hγ (hN₂ (σ h.choose) (le_trans hr_gt.le (hσ_mono.id_le _)) _)
    · have hZ_eq : Z₀ m j = fun p : Ω₀ m ↦ γ * p.2 j := by ext p; simp [Z₀, dite_eq_right h]
      rw [hZ_eq]
      exact hasLaw_const_mul_snd hγ m j
  have hmain := (tendsto_measureReal_abs_sqrt_mul_wlsEviEst_sub_of_consistent_rho
    hγ hρ (b := fun _ ↦ 0) (by simp) hρhat₀ hindep₀ hlaw₀ hε).comp hmSeq_mono.tendsto_atTop
  have hsub_eq : (fun r ↦ (P₀ (mSeq r)).real {p | ε ≤ |√(mSeq r : ℝ) *
      (wlsEviEst (mSeq r) (ρhat₀ (mSeq r) p) (fun j ↦ Z₀ (mSeq r) j p) -
        wlsEviEst (mSeq r) ρ (fun j ↦ Z₀ (mSeq r) j p))|}) = fun r ↦ f (σ r) := by
    ext r
    have h : ∃ r', mSeq r' = mSeq r := ⟨r, rfl⟩
    have hr' : h.choose = r := hmSeq_mono.injective h.choose_spec
    have hset : {p : Ω₀ (mSeq r) | ε ≤ |√(mSeq r : ℝ) *
        (wlsEviEst (mSeq r) (ρhat₀ (mSeq r) p) (fun j ↦ Z₀ (mSeq r) j p) -
          wlsEviEst (mSeq r) ρ (fun j ↦ Z₀ (mSeq r) j p))|} =
        {ω : Ω | ε ≤ |√(k (σ r) : ℝ) *
          (wlsEviEst (k (σ r)) (ρhat (σ r) ω) (fun j ↦ γ * Fstar (σ r) j ω) -
            wlsEviEst (k (σ r)) ρ (fun j ↦ γ * Fstar (σ r) j ω))|} ×ˢ Set.univ := by
      ext ⟨ω, x⟩
      simp only [Set.mem_ofPred_eq, ρhat₀, Z₀, dite_eq_left h]
      rw [wlsEviEst_cast h.choose_spec.symm _ (fun j ↦ γ * Fstar (σ h.choose) j ω),
        wlsEviEst_cast h.choose_spec.symm _ (fun j ↦ γ * Fstar (σ h.choose) j ω), hr']
      dsimp only [mSeq]
      exact ⟨fun hx ↦ ⟨hx, trivial⟩, fun hx ↦ hx.1⟩
    rw [hset, measureReal_def, Measure.prod_prod, measure_univ, mul_one]
    rfl
  dsimp only [Function.comp_def] at hmain
  rw [hsub_eq] at hmain
  have hlt := eventually_atTop.mp (hmain.eventually (gt_mem_nhds hδ))
  obtain ⟨R, hR⟩ := hlt
  linarith [hR R le_rfl, hφ (ψ R)]

end Papers.arxiv_2110_08570
