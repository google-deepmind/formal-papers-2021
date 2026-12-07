module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Andrzej Jarosz, "Cleaning
   large-dimensional covariance matrices for correlated samples", arXiv:2107.01352,
   https://arxiv.org/abs/2107.01352, DOI: https://doi.org/10.1103/PhysRevE.105.034136. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2107_01352.SandwichModel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# $\mathrm{VARMA}(r_1, r_2)$ Autocorrelation Processes and Section VI Analytical Models

Formalization of the $\mathrm{VARMA}(r_1, r_2)$ temporal autocorrelation models of Section IV.C and
the analytical covariance / effective-sample-size constructions of Section VI of Z. Burda and
A. Jarosz, *"Cleaning large-dimensional covariance matrices for correlated samples"*
(`arXiv:2107.01352`, DOI `10.1103/PhysRevE.105.034136`), under standard Lean axioms:
1. General $\mathrm{VARMA}(r_1, r_2)$ stochastic recurrence `IsVarmaProcess` (Eq. (55)).
2. Stationary causal $\mathrm{VAR}(1)$ representation `var1CausalSeries`, almost-sure recurrence
   `isVarmaProcess_var1CausalSeries`, $L^2$ integrability, zero mean, and exact exponential-decay
   two-point covariance $\mathbb{E}[Y_{i,t} Y_{j,s}] = C_{ij} e^{-|t - s| / \tau}$.
3. $\mathrm{VMA}(1)$ and causal $\mathrm{VARMA}(1, 1)$ processes (`vma1Process`,
   `varma11CausalSeries`), normalized autocorrelation sequences (`vma1Autocorr`,
   `varma11Autocorr`), Toeplitz autocorrelation matrices (`vma1Matrix`, `varma11Matrix`), positive
   semidefiniteness, and exact separable two-point covariances.
4. Section VI effective sample size $T_{\mathrm{eff}} = T (1 - e^{-1 / \tau_{\mathrm{eff}}}) \sim
   T / \tau_{\mathrm{eff}}$ and Example 3 inverse-Wishart noise ratio $q_{\mathrm{IW}}$, sample
   count $T_{\mathrm{IW}} = \lfloor N / q_{\mathrm{IW}} \rfloor$, and population covariance matrix
   $C = (1 - q_{\mathrm{IW}}) W^{-1}$.

## Main declarations

* `Papers.arxiv_2107_01352.IsVarmaProcess`, `Papers.arxiv_2107_01352.var1CausalSeries`,
  `Papers.arxiv_2107_01352.isVarmaProcess_var1CausalSeries`,
  `Papers.arxiv_2107_01352.integral_var1CausalSeries_mul_var1CausalSeries`.
* `Papers.arxiv_2107_01352.vma1Process`, `Papers.arxiv_2107_01352.vma1Autocorr`,
  `Papers.arxiv_2107_01352.vma1Matrix`, `Papers.arxiv_2107_01352.posSemidef_vma1Matrix`,
  `Papers.arxiv_2107_01352.integral_vma1Process_mul_vma1Process`.
* `Papers.arxiv_2107_01352.varma11Weight`, `Papers.arxiv_2107_01352.varma11CausalSeries`,
  `Papers.arxiv_2107_01352.isVarmaProcess_varma11CausalSeries`,
  `Papers.arxiv_2107_01352.varma11Autocorr`, `Papers.arxiv_2107_01352.varma11Matrix`,
  `Papers.arxiv_2107_01352.posSemidef_varma11Matrix`,
  `Papers.arxiv_2107_01352.integral_varma11CausalSeries_mul_varma11CausalSeries`.
* `Papers.arxiv_2107_01352.effectiveSampleSize`,
  `Papers.arxiv_2107_01352.tendsto_effectiveSampleSize_div`,
  `Papers.arxiv_2107_01352.inverseWishartNoiseRatio`,
  `Papers.arxiv_2107_01352.inverseWishartSampleCount`,
  `Papers.arxiv_2107_01352.inverseWishartPopulationCov`,
  `Papers.arxiv_2107_01352.posDef_inverseWishartPopulationCov`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.01352`), lines 416–421
(Eq. (55)) and Section VI lines 627–653.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Real Set
open scoped ENNReal MatrixOrder NNReal Topology

namespace Papers.arxiv_2107_01352

/-! ### 1. General $\mathrm{VARMA}(r_1, r_2)$ Recurrence and Causal Wold-Series Infrastructure -/

/-- $\mathrm{VARMA}(r_1, r_2)$ linear recurrence relation (Eq. (55)) almost surely under
$\mu$: $Y_{i, t} = \sum_{\beta = 1}^{r_1} b_\beta Y_{i, t - \beta} +
\sum_{\alpha = 0}^{r_2} a_\alpha \varepsilon_{i, t - \alpha}$. -/
def IsVarmaProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N r₁ r₂ : ℕ}
    (b : Fin r₁ → ℝ) (a : Fin (r₂ + 1) → ℝ) (Y ε : Ω → Fin N → ℤ → ℝ) : Prop :=
  ∀ i (t : ℤ), ∀ᵐ ω ∂μ, Y ω i t =
    (∑ β : Fin r₁, b β * Y ω i (t - ((β : ℕ) + 1 : ℤ))) +
      (∑ α : Fin (r₂ + 1), a α * ε ω i (t - (α : ℤ)))

/-- Definitional unfolding of `IsVarmaProcess`. -/
theorem isVarmaProcess_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N r₁ r₂ : ℕ}
    (b : Fin r₁ → ℝ) (a : Fin (r₂ + 1) → ℝ) (Y ε : Ω → Fin N → ℤ → ℝ) :
    IsVarmaProcess μ b a Y ε = (∀ i (t : ℤ), ∀ᵐ ω ∂μ, Y ω i t =
      (∑ β : Fin r₁, b β * Y ω i (t - ((β : ℕ) + 1 : ℤ))) +
        (∑ α : Fin (r₂ + 1), a α * ε ω i (t - (α : ℤ)))) := by rw [IsVarmaProcess]

@[simp, grind =]
theorem isVarmaProcess_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N r₁ r₂ : ℕ}
    (b : Fin r₁ → ℝ) (a : Fin (r₂ + 1) → ℝ) (Y ε : Ω → Fin N → ℤ → ℝ) :
    IsVarmaProcess μ b a Y ε ↔ ∀ i (t : ℤ), ∀ᵐ ω ∂μ, Y ω i t =
      (∑ β : Fin r₁, b β * Y ω i (t - ((β : ℕ) + 1 : ℤ))) +
        (∑ α : Fin (r₂ + 1), a α * ε ω i (t - (α : ℤ))) := by rw [isVarmaProcess_def]

private lemma lintegral_enorm_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (a b : ℝ) :
    ∫⁻ ω, ‖(a * f ω) * (b * g ω)‖ₑ ∂μ ≤
      ENNReal.ofReal (|a| * |b| * ((∫ ω, f ω ^ 2 ∂μ + ∫ ω, g ω ^ 2 ∂μ) / 2)) := by
  have hint1 : Integrable (fun ω ↦ ‖(a * f ω) * (b * g ω)‖) μ :=
    ((hf.const_mul a).integrable_mul (hg.const_mul b)).norm
  simp_rw [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun _ ↦ norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := by simpa [Pi.mul_def, sq] using hf.integrable_mul hf
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) μ := by simpa [Pi.mul_def, sq] using hg.integrable_mul hg
  have hle := integral_mono hint1 ((hf2.add hg2).div_const 2 |>.const_mul (|a| * |b|)) fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hxy : |f ω| * |g ω| ≤ (f ω ^ 2 + g ω ^ 2) / 2 := by
      nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
    calc |a| * |f ω| * (|b| * |g ω|) = |a| * |b| * (|f ω| * |g ω|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxy (mul_nonneg (abs_nonneg a) (abs_nonneg b))
  dsimp only [Pi.add_apply] at hle
  rwa [integral_const_mul, integral_div, integral_add hf2 hg2] at hle

private lemma white_noise_cov_diag_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {C : Matrix (Fin N) (Fin N) ℝ} {ε : Ω → Fin N → ℤ → ℝ}
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (m : Fin N) (u : ℤ) : 0 ≤ C m m := by
  have h2 := hcov m m u u; simp only [← sq, ↓reduceIte, mul_one] at h2
  rw [← h2]; exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma wold_series_tsum_enorm_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {ψ : ℕ → ℝ} (hψ : Summable (fun k ↦ |ψ k|))
    {C : Matrix (Fin N) (Fin N) ℝ} {ε : Ω → Fin N → ℤ → ℝ}
    (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i : Fin N) (t : ℤ) : ∑' k : ℕ, ∫⁻ ω, ‖ψ k * ε ω i (t - (k : ℤ))‖ₑ ∂μ ≠ ⊤ := by
  have hCii := white_noise_cov_diag_nonneg hcov i t
  have hbound (k : ℕ) : ∫⁻ ω, ‖ψ k * ε ω i (t - (k : ℤ))‖ₑ ∂μ ≤
      ENNReal.ofReal (|ψ k| * ((C i i + 1) / 2)) := by
    simpa [one_mul, mul_one, abs_one, show ∫ ω, ε ω i (t - (k : ℤ)) ^ 2 ∂μ = C i i by
        have h2 := hcov i i (t - k) (t - k); simpa [sq] using h2] using
      lintegral_enorm_mul_le (hLp i (t - k)) (memLp_const (1 : ℝ)) (ψ k) 1
  have hts := tsum_le_tsum hbound
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hψ.mul_right _)] at hts
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hts

private lemma summable_wold_series_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {ψ : ℕ → ℝ} (hψ : Summable (fun k ↦ |ψ k|))
    {C : Matrix (Fin N) (Fin N) ℝ} {ε : Ω → Fin N → ℤ → ℝ}
    (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i : Fin N) (t : ℤ) : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ ‖ψ k * ε ω i (t - (k : ℤ))‖) := by
  have hf_meas (k : ℕ) : AEStronglyMeasurable (fun ω ↦ ψ k * ε ω i (t - (k : ℤ))) μ :=
    (hLp i (t - k)).aestronglyMeasurable.const_mul _
  have htop := wold_series_tsum_enorm_ne_top hψ hLp hcov i t
  rw [← lintegral_tsum fun k ↦ (hf_meas k).eNorm] at htop
  refine (ae_lt_top' (AEMeasurable.tsum fun k ↦ (hf_meas k).eNorm) htop).mono fun ω hω ↦ ?_
  simpa [eNorm_eq_nnNorm, ← NNReal.summable_coe] using ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne

private lemma wold_prod_tsum_enorm_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {ψ : ℕ → ℝ} (hψ : Summable (fun k ↦ |ψ k|))
    {C : Matrix (Fin N) (Fin N) ℝ} {ε : Ω → Fin N → ℤ → ℝ}
    (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i j : Fin N) (t s : ℤ) :
    ∑' p : ℕ × ℕ, ∫⁻ ω, ‖(ψ p.1 * ε ω i (t - p.1)) * (ψ p.2 * ε ω j (s - p.2))‖ₑ ∂μ ≠ ⊤ := by
  have hCii := white_noise_cov_diag_nonneg hcov i t
  have hCjj := white_noise_cov_diag_nonneg hcov j s
  have hbound (p : ℕ × ℕ) : ∫⁻ ω, ‖(ψ p.1 * ε ω i (t - p.1)) * (ψ p.2 * ε ω j (s - p.2))‖ₑ ∂μ ≤
      ENNReal.ofReal (|ψ p.1| * |ψ p.2| * ((C i i + C j j) / 2)) := by
    simpa [show ∫ ω, ε ω i (t - p.1) ^ 2 ∂μ = C i i by
        have h2 := hcov i i (t - p.1) (t - p.1); simpa [sq] using h2,
      show ∫ ω, ε ω j (s - p.2) ^ 2 ∂μ = C j j by
        have h2 := hcov j j (s - p.2) (s - p.2); simpa [sq] using h2] using
      lintegral_enorm_mul_le (hLp i (t - p.1)) (hLp j (s - p.2)) (ψ p.1) (ψ p.2)
  have hts := tsum_le_tsum hbound
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((hψ.mul_of_nonneg hψ (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).mul_right _)] at hts
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hts

private lemma memLp_wold_series {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {ψ : ℕ → ℝ} (hψ : Summable (fun k ↦ |ψ k|))
    {C : Matrix (Fin N) (Fin N) ℝ} {ε : Ω → Fin N → ℤ → ℝ}
    (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i : Fin N) (t : ℤ) : MemLp (fun ω ↦ ∑' k : ℕ, ψ k * ε ω i (t - (k : ℤ))) 2 μ := by
  let u (k : ℕ) (ω : Ω) : ℝ := ψ k * ε ω i (t - k)
  have hu_meas (k : ℕ) : AEStronglyMeasurable (u k) μ :=
    (hLp i (t - k)).aestronglyMeasurable.const_mul _
  have hsum_ae := summable_wold_series_ae hψ hLp hcov i t
  have hY_meas : AEStronglyMeasurable (fun ω ↦ ∑' k : ℕ, u k ω) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hu_meas k)
      (hsum_ae.mono fun ω h ↦ h.of_norm.hasSum.tendsto_sum_nat)
  rw [memLp_two_iff_integrable_sq_norm hY_meas]
  let S (ω : Ω) : ℝ := ∑' k : ℕ, ‖u k ω‖
  have hS_meas : AEStronglyMeasurable S μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hu_meas k).norm)
    (hsum_ae.mono fun ω h ↦ h.hasSum.tendsto_sum_nat)
  have hS_fin : HasFiniteIntegral (fun ω ↦ S ω ^ 2) μ := by
    rw [hasFiniteIntegral_iff_eNorm]
    have hae_sq : (fun ω ↦ ‖S ω ^ 2‖ₑ) =ᵐ[μ] fun ω ↦ ∑' p : ℕ × ℕ, ‖u p.1 ω * u p.2 ω‖ₑ := by
      filter_upwards [hsum_ae] with ω h
      have hu_s : Summable fun k : ℕ ↦ ‖u k ω‖ := h
      have hsumm_p : Summable fun p : ℕ × ℕ ↦ ‖u p.1 ω * u p.2 ω‖ := by
        simpa [norm_mul] using
          hu_s.mul_of_nonneg hu_s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      have hprod_eq : S ω * S ω = ∑' p : ℕ × ℕ, ‖u p.1 ω * u p.2 ω‖ := by
        rw [show S ω * S ω = ∑' z : ℕ × ℕ, ‖u z.1 ω‖ * ‖u z.2 ω‖ from
          tsum_mul_tsum_of_summable_norm (by simpa [norm_norm] using hu_s)
            (by simpa [norm_norm] using hu_s)]
        exact tsum_congr fun p ↦ (norm_mul _ _).symm
      rw [sq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_self_nonneg _), hprod_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsumm_p]
      exact tsum_congr fun _ ↦ ofReal_norm _
    rw [lintegral_congr_ae hae_sq, lintegral_tsum (μ := μ)
      (f := fun (p : ℕ × ℕ) ω ↦ ‖u p.1 ω * u p.2 ω‖ₑ)
      fun p ↦ ((hu_meas p.1).mul (hu_meas p.2)).eNorm]
    exact (wold_prod_tsum_enorm_ne_top hψ hLp hcov i i t t).lt_top
  refine (Integrable.mono' ⟨hS_meas.pow 2, hS_fin⟩ (hY_meas.norm.pow 2)) (hsum_ae.mono fun ω h ↦ ?_)
  dsimp only [Pi.pow_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm h) 2

private lemma integral_wold_series {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {ψ : ℕ → ℝ} (hψ : Summable (fun k ↦ |ψ k|))
    {C : Matrix (Fin N) (Fin N) ℝ} {ε : Ω → Fin N → ℤ → ℝ}
    (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hmean : ∀ i (t : ℤ), ∫ ω, ε ω i t ∂μ = 0)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i : Fin N) (t : ℤ) : ∫ ω, (∑' k : ℕ, ψ k * ε ω i (t - (k : ℤ))) ∂μ = 0 := by
  rw [integral_tsum (f := fun k : ℕ ↦ fun ω ↦ ψ k * ε ω i (t - (k : ℤ)))
    (fun k ↦ (hLp i (t - k)).aestronglyMeasurable.const_mul _)
    (wold_series_tsum_enorm_ne_top hψ hLp hcov i t)]
  simp_rw [integral_const_mul, hmean, mul_zero, tsum_zero]

private lemma summable_wold_cov_kernel {ψ : ℕ → ℝ} (hψ : Summable (fun k ↦ |ψ k|)) (c : ℝ)
    (a b : ℤ) : Summable (fun p : ℕ × ℕ ↦
      ψ p.1 * ψ p.2 * (c * if b - (p.1 : ℤ) = a - (p.2 : ℤ) then 1 else 0)) :=
  Summable.of_norm_bounded (g := fun p : ℕ × ℕ ↦ |ψ p.1| * |ψ p.2| * |c|)
    ((hψ.mul_of_nonneg hψ (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).mul_right _) fun p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    by_cases h : b - (p.1 : ℤ) = a - (p.2 : ℤ)
    · simp [h]
    · simp [h]

private lemma tsum_wold_cov_kernel {ψ : ℕ → ℝ} (hψ : Summable (fun k ↦ |ψ k|)) (c : ℝ) (t s : ℤ) :
    ∑' p : ℕ × ℕ, ψ p.1 * ψ p.2 * (c * if t - (p.1 : ℤ) = s - (p.2 : ℤ) then 1 else 0) =
      c * ∑' k : ℕ, ψ k * ψ (k + (t - s).natAbs) := by
  have hle_eval (a b : ℤ) (hab : a ≤ b) : (∑' p : ℕ × ℕ, ψ p.1 * ψ p.2 *
      (c * if b - (p.1 : ℤ) = a - (p.2 : ℤ) then 1 else 0)) =
      c * ∑' l : ℕ, ψ l * ψ (l + (b - a).natAbs) := by
    let d : ℕ := (b - a).natAbs
    have hswap : (∑' p : ℕ × ℕ, ψ p.1 * ψ p.2 *
        (c * if b - (p.1 : ℤ) = a - (p.2 : ℤ) then 1 else 0)) =
        ∑' p : ℕ × ℕ, ψ p.2 * ψ p.1 *
          (c * if b - (p.2 : ℤ) = a - (p.1 : ℤ) then 1 else 0) :=
      ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦
        ψ p.1 * ψ p.2 * (c * if b - (p.1 : ℤ) = a - (p.2 : ℤ) then 1 else 0))).symm
    have hsum_swap : Summable (fun p : ℕ × ℕ ↦ ψ p.2 * ψ p.1 *
        (c * if b - (p.2 : ℤ) = a - (p.1 : ℤ) then 1 else 0)) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr (summable_wold_cov_kernel hψ c a b)
    rw [hswap, hsum_swap.tsum_prod]
    have hinner (l : ℕ) : (∑' k : ℕ, ψ k * ψ l *
        (c * if b - (k : ℤ) = a - (l : ℤ) then 1 else 0)) = c * (ψ l * ψ (l + d)) := by
      have hite : (∑' k : ℕ, ψ k * ψ l * (c * if b - (k : ℤ) = a - (l : ℤ) then 1 else 0)) =
          ∑' k : ℕ, (if k = l + d then c * (ψ l * ψ (l + d)) else 0) := tsum_congr fun k ↦ by
        by_cases hk : k = l + d
        · subst hk; have heq : b - ((l + d : ℕ) : ℤ) = a - (l : ℤ) := by dsimp [d]; omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), ite_eq_left_iff.mpr (by simp)]
          ring
        · have hne : b - (k : ℤ) ≠ a - (l : ℤ) := by dsimp [d]; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]; simp
      rw [hite, tsum_ite_eq]
    rw [tsum_congr hinner, tsum_mul_left]
  by_cases hst : s ≤ t
  · exact hle_eval s t hst
  · have hswap : (∑' p : ℕ × ℕ, ψ p.1 * ψ p.2 *
        (c * if t - (p.1 : ℤ) = s - (p.2 : ℤ) then 1 else 0)) =
        ∑' p : ℕ × ℕ, ψ p.1 * ψ p.2 *
          (c * if s - (p.1 : ℤ) = t - (p.2 : ℤ) then 1 else 0) :=
      ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦ ψ p.1 * ψ p.2 *
        (c * if t - (p.1 : ℤ) = s - (p.2 : ℤ) then 1 else 0))).symm.trans (tsum_congr fun p ↦ by
          dsimp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
          simp only [mul_comm (ψ p.2), eq_comm (a := t - (p.2 : ℤ))])
    rw [hswap, hle_eval t s (le_of_not_ge hst), show (s - t).natAbs = (t - s).natAbs by omega]

private lemma integral_wold_series_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {ψ : ℕ → ℝ} (hψ : Summable (fun k ↦ |ψ k|))
    {C : Matrix (Fin N) (Fin N) ℝ} {ε : Ω → Fin N → ℤ → ℝ}
    (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i j : Fin N) (t s : ℤ) :
    ∫ ω, (∑' k : ℕ, ψ k * ε ω i (t - (k : ℤ))) * (∑' l : ℕ, ψ l * ε ω j (s - (l : ℤ))) ∂μ =
      C i j * ∑' k : ℕ, ψ k * ψ (k + (t - s).natAbs) := by
  let w (p : ℕ × ℕ) (ω : Ω) : ℝ := (ψ p.1 * ε ω i (t - p.1)) * (ψ p.2 * ε ω j (s - p.2))
  have hae_eq : (fun ω ↦ (∑' k : ℕ, ψ k * ε ω i (t - (k : ℤ))) *
      (∑' l : ℕ, ψ l * ε ω j (s - (l : ℤ)))) =ᵐ[μ] fun ω ↦ ∑' p : ℕ × ℕ, w p ω := by
    filter_upwards [summable_wold_series_ae hψ hLp hcov i t,
      summable_wold_series_ae hψ hLp hcov j s] with ω h1 h2
    exact tsum_mul_tsum_of_summable_norm h1 h2
  rw [integral_congr_ae hae_eq, integral_tsum (f := w)
    (fun p ↦ ((hLp i (t - p.1)).aestronglyMeasurable.const_mul _).mul
      ((hLp j (s - p.2)).aestronglyMeasurable.const_mul _))
    (wold_prod_tsum_enorm_ne_top hψ hLp hcov i j t s)]
  simp_rw [fun p : ℕ × ℕ ↦ show ∫ ω, w p ω ∂μ =
      ψ p.1 * ψ p.2 * (C i j * if t - (p.1 : ℤ) = s - (p.2 : ℤ) then 1 else 0) by
    dsimp [w]; simp_rw [mul_assoc (ψ p.1), mul_left_comm (ε _ i _) (ψ p.2), ← mul_assoc (ψ p.1)]
    rw [integral_const_mul, hcov i j (t - p.1) (s - p.2)]]
  exact tsum_wold_cov_kernel hψ (C i j) t s

/-! ### 2. Stationary Causal $\mathrm{VAR}(1)$ Exponential-Decay Model -/

/-- Causal stationary $\mathrm{VAR}(1)$ representation
$Y_{i, t} = \sqrt{1 - b_1^2} \sum_{k=0}^\infty b_1^k \varepsilon_{i, t - k}$ with
$b_1 = e^{-1 / \tau}$. -/
def var1CausalSeries {Ω : Type*} {N : ℕ} (τ : ℝ) (ε : Ω → Fin N → ℤ → ℝ) (ω : Ω)
    (i : Fin N) (t : ℤ) : ℝ :=
  Real.sqrt (1 - Real.exp (-1 / τ) ^ 2) * ∑' k : ℕ, Real.exp (-1 / τ) ^ k * ε ω i (t - (k : ℤ))

/-- Definitional unfolding of `var1CausalSeries`. -/
theorem var1CausalSeries_def {Ω : Type*} {N : ℕ} (τ : ℝ) (ε : Ω → Fin N → ℤ → ℝ) (ω : Ω)
    (i : Fin N) (t : ℤ) : var1CausalSeries τ ε ω i t = Real.sqrt (1 - Real.exp (-1 / τ) ^ 2) *
      ∑' k : ℕ, Real.exp (-1 / τ) ^ k * ε ω i (t - (k : ℤ)) := by rw [var1CausalSeries]

private lemma summable_abs_exp_neg_inv_pow {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun k : ℕ ↦ |Real.exp (-1 / τ) ^ k|) := by
  obtain ⟨hpos, hlt⟩ := exp_neg_inv_mem_Ioo hτ
  exact (summable_geometric_of_lt_one hpos.le hlt).congr fun k ↦
    (abs_of_nonneg (pow_nonneg hpos.le k)).symm

/-- **VAR(1) recurrence theorem**: `var1CausalSeries τ ε` satisfies the $\mathrm{VAR}(1)$ equation
$Y_{i, t} = b_1 Y_{i, t - 1} + a_0 \varepsilon_{i, t}$ with $b_1 = e^{-1 / \tau}$ and
$a_0 = \sqrt{1 - b_1^2}$ almost surely (`main.tex` line 420). -/
theorem isVarmaProcess_var1CausalSeries {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} {τ : ℝ} (hτ : 0 < τ) {C : Matrix (Fin N) (Fin N) ℝ}
    {ε : Ω → Fin N → ℤ → ℝ} (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0) :
    IsVarmaProcess μ ![Real.exp (-1 / τ)] ![Real.sqrt (1 - Real.exp (-1 / τ) ^ 2)]
      (var1CausalSeries τ ε) ε := by
  rw [isVarmaProcess_iff]; intro i t
  filter_upwards [summable_wold_series_ae (summable_abs_exp_neg_inv_pow hτ) hLp hcov i t] with ω hs
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Matrix.cons_val_zero, add_zero,
    CharP.cast_eq_zero, zero_add]
  rw [sub_zero, var1CausalSeries_def, var1CausalSeries_def, hs.of_norm.tsum_eq_zero_add, pow_zero,
    one_mul, Nat.cast_zero, sub_zero]
  have hshift : (∑' k : ℕ, Real.exp (-1 / τ) ^ (k + 1) * ε ω i (t - ((k + 1 : ℕ) : ℤ))) =
      Real.exp (-1 / τ) * ∑' k : ℕ, Real.exp (-1 / τ) ^ k * ε ω i (t - 1 - (k : ℤ)) := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by
      rw [pow_succ', mul_assoc, show t - ((k + 1 : ℕ) : ℤ) = t - 1 - (k : ℤ) by push_cast; ring]
  rw [hshift, mul_add, add_comm, ← mul_assoc, mul_comm (Real.sqrt _), mul_assoc]

/-- Square-integrability of `var1CausalSeries τ ε`. -/
theorem memLp_var1CausalSeries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {τ : ℝ} (hτ : 0 < τ) {C : Matrix (Fin N) (Fin N) ℝ}
    {ε : Ω → Fin N → ℤ → ℝ} (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i : Fin N) (t : ℤ) : MemLp (fun ω ↦ var1CausalSeries τ ε ω i t) 2 μ := by
  simp_rw [var1CausalSeries_def]
  exact (memLp_wold_series (summable_abs_exp_neg_inv_pow hτ) hLp hcov i t).const_mul _

/-- Zero-mean property of `var1CausalSeries τ ε` for centered white noise. -/
theorem integral_var1CausalSeries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {τ : ℝ} (hτ : 0 < τ) {C : Matrix (Fin N) (Fin N) ℝ}
    {ε : Ω → Fin N → ℤ → ℝ} (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hmean : ∀ i (t : ℤ), ∫ ω, ε ω i t ∂μ = 0)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i : Fin N) (t : ℤ) : ∫ ω, var1CausalSeries τ ε ω i t ∂μ = 0 := by
  simp_rw [var1CausalSeries_def]
  rw [integral_const_mul, integral_wold_series (summable_abs_exp_neg_inv_pow hτ) hLp hmean hcov,
    mul_zero]

/-- **VAR(1) exponential-decay covariance theorem**: `var1CausalSeries τ ε` has exact two-point
covariance $\mathbb{E}[Y_{i, t} Y_{j, s}] = C_{ij} e^{-|t - s| / \tau}$. -/
theorem integral_var1CausalSeries_mul_var1CausalSeries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {C : Matrix (Fin N) (Fin N) ℝ} {ε : Ω → Fin N → ℤ → ℝ}
    (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i j : Fin N) (t s : ℤ) : ∫ ω, var1CausalSeries τ ε ω i t * var1CausalSeries τ ε ω j s ∂μ =
      C i j * expDecayAutocorr τ (t - s).natAbs := by
  set b₁ := Real.exp (-1 / τ); obtain ⟨hb₁_pos, hb₁_lt⟩ := exp_neg_inv_mem_Ioo hτ
  have h1b : 0 < 1 - b₁ ^ 2 := by nlinarith
  have hfactor (ω : Ω) : var1CausalSeries τ ε ω i t * var1CausalSeries τ ε ω j s =
      (1 - b₁ ^ 2) * ((∑' k : ℕ, b₁ ^ k * ε ω i (t - (k : ℤ))) *
        (∑' l : ℕ, b₁ ^ l * ε ω j (s - (l : ℤ)))) := by
    rw [var1CausalSeries_def, var1CausalSeries_def]
    calc (Real.sqrt (1 - b₁ ^ 2) * ∑' k : ℕ, b₁ ^ k * ε ω i (t - k)) *
          (Real.sqrt (1 - b₁ ^ 2) * ∑' l : ℕ, b₁ ^ l * ε ω j (s - l))
        = (Real.sqrt (1 - b₁ ^ 2) * Real.sqrt (1 - b₁ ^ 2)) *
            ((∑' k : ℕ, b₁ ^ k * ε ω i (t - k)) * (∑' l : ℕ, b₁ ^ l * ε ω j (s - l))) := by ring
      _ = _ := by rw [Real.mul_self_sqrt h1b.le]
  simp_rw [hfactor]
  rw [integral_const_mul, integral_wold_series_mul (summable_abs_exp_neg_inv_pow hτ) hLp hcov]
  let d : ℕ := (t - s).natAbs
  have hgeom : (∑' k : ℕ, b₁ ^ k * b₁ ^ (k + d)) = b₁ ^ d * (1 - b₁ ^ 2)⁻¹ := by
    rw [show (fun k : ℕ ↦ b₁ ^ k * b₁ ^ (k + d)) = fun k ↦ b₁ ^ d * (b₁ ^ 2) ^ k from
      funext fun k ↦ by
        rw [pow_add, ← mul_assoc, ← pow_add, show k + k = 2 * k by omega, pow_mul, mul_comm],
      tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg b₁) (by nlinarith)]
  change (1 - b₁ ^ 2) * (C i j * ∑' k : ℕ, b₁ ^ k * b₁ ^ (k + d)) = C i j * expDecayAutocorr τ d
  rw [hgeom, expDecayAutocorr_eq_pow]
  calc (1 - b₁ ^ 2) * (C i j * (b₁ ^ d * (1 - b₁ ^ 2)⁻¹))
      = C i j * b₁ ^ d * ((1 - b₁ ^ 2) * (1 - b₁ ^ 2)⁻¹) := by ring
    _ = C i j * b₁ ^ d := by rw [mul_inv_cancel₀ h1b.ne', mul_one]

/-! ### 3. $\mathrm{VMA}(1)$ and Causal $\mathrm{VARMA}(1, 1)$ Models -/

/-- $\mathrm{VMA}(1)$ stochastic process $Y_{i, t} = a_0 \varepsilon_{i, t} +
a_1 \varepsilon_{i, t - 1}$. -/
def vma1Process {Ω : Type*} {N : ℕ} (a₀ a₁ : ℝ) (ε : Ω → Fin N → ℤ → ℝ) (ω : Ω)
    (i : Fin N) (t : ℤ) : ℝ :=
  a₀ * ε ω i t + a₁ * ε ω i (t - 1)

/-- Definitional unfolding of `vma1Process`. -/
theorem vma1Process_def {Ω : Type*} {N : ℕ} (a₀ a₁ : ℝ) (ε : Ω → Fin N → ℤ → ℝ) (ω : Ω)
    (i : Fin N) (t : ℤ) : vma1Process a₀ a₁ ε ω i t = a₀ * ε ω i t + a₁ * ε ω i (t - 1) := by
  rw [vma1Process]

/-- `vma1Process a₀ a₁ ε` satisfies the $\mathrm{VMA}(1)$ (`r₁ = 0, r₂ = 1`) recurrence. -/
theorem isVarmaProcess_vma1Process {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (a₀ a₁ : ℝ) (ε : Ω → Fin N → ℤ → ℝ) :
    IsVarmaProcess μ ![] ![a₀, a₁] (vma1Process a₀ a₁ ε) ε := by
  rw [isVarmaProcess_iff]; intro i t; refine ae_of_all _ fun ω ↦ ?_
  simp [vma1Process_def, Fin.sum_univ_two]

/-- Normalized autocorrelation sequence for $\mathrm{VMA}(1)$ with coefficients $a_0, a_1$. -/
def vma1Autocorr (a₀ a₁ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then (a₀ * a₁) / (a₀ ^ 2 + a₁ ^ 2) else 0

/-- Definitional unfolding of `vma1Autocorr`. -/
theorem vma1Autocorr_def (a₀ a₁ : ℝ) (k : ℕ) : vma1Autocorr a₀ a₁ k =
    if k = 0 then 1 else if k = 1 then (a₀ * a₁) / (a₀ ^ 2 + a₁ ^ 2) else 0 := by rw [vma1Autocorr]

@[simp, grind =]
theorem vma1Autocorr_zero (a₀ a₁ : ℝ) : vma1Autocorr a₀ a₁ 0 = 1 := by simp [vma1Autocorr_def]

theorem vma1Autocorr_one (a₀ a₁ : ℝ) :
    vma1Autocorr a₀ a₁ 1 = (a₀ * a₁) / (a₀ ^ 2 + a₁ ^ 2) := by simp [vma1Autocorr_def]

theorem vma1Autocorr_of_two_le (a₀ a₁ : ℝ) {k : ℕ} (hk : 2 ≤ k) : vma1Autocorr a₀ a₁ k = 0 := by
  rw [vma1Autocorr_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Exact separable two-point covariance of `vma1Process a₀ a₁ ε` when $(a_0, a_1) \neq (0, 0)$. -/
theorem integral_vma1Process_mul_vma1Process {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {a₀ a₁ : ℝ} (ha : a₀ ≠ 0 ∨ a₁ ≠ 0) {C : Matrix (Fin N) (Fin N) ℝ}
    {ε : Ω → Fin N → ℤ → ℝ} (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i j : Fin N) (t s : ℤ) : ∫ ω, vma1Process a₀ a₁ ε ω i t * vma1Process a₀ a₁ ε ω j s ∂μ =
      (a₀ ^ 2 + a₁ ^ 2) * C i j * vma1Autocorr a₀ a₁ (t - s).natAbs := by
  have ha_pos : 0 < a₀ ^ 2 + a₁ ^ 2 := by
    rcases ha with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hint (u v : ℤ) : Integrable (fun ω ↦ ε ω i u * ε ω j v) μ :=
    (hLp i u).integrable_mul (hLp j v)
  simp_rw [vma1Process_def]
  have hexp : (fun ω ↦ (a₀ * ε ω i t + a₁ * ε ω i (t - 1)) *
      (a₀ * ε ω j s + a₁ * ε ω j (s - 1))) = fun ω ↦
      (a₀ * a₀ * (ε ω i t * ε ω j s) + a₀ * a₁ * (ε ω i t * ε ω j (s - 1))) +
        (a₁ * a₀ * (ε ω i (t - 1) * ε ω j s) +
          a₁ * a₁ * (ε ω i (t - 1) * ε ω j (s - 1))) := funext fun _ ↦ by ring
  have hint1 := integral_add ((hint t s).const_mul (a₀ * a₀)) ((hint t (s - 1)).const_mul (a₀ * a₁))
  have hint2 := integral_add ((hint (t - 1) s).const_mul (a₁ * a₀))
    ((hint (t - 1) (s - 1)).const_mul (a₁ * a₁))
  have hint3 := integral_add
    (((hint t s).const_mul (a₀ * a₀)).add ((hint t (s - 1)).const_mul (a₀ * a₁)))
    (((hint (t - 1) s).const_mul (a₁ * a₀)).add ((hint (t - 1) (s - 1)).const_mul (a₁ * a₁)))
  dsimp only [Pi.add_apply] at hint1 hint2 hint3
  rw [hexp, hint3, hint1, hint2]
  simp_rw [integral_const_mul, hcov]
  by_cases h0 : t = s
  · subst h0
    rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ t = t - 1),
      ite_eq_right (by omega : ¬ t - 1 = t), ite_eq_left rfl, sub_self, Int.natAbs_zero,
      vma1Autocorr_zero]
    ring
  · by_cases h1 : t - 1 = s
    · rw [ite_eq_right h0, ite_eq_right (by omega : ¬ t = s - 1), ite_eq_left h1,
        ite_eq_right (by omega : ¬ t - 1 = s - 1), show (t - s).natAbs = 1 by omega,
        vma1Autocorr_one]
      field_simp [ha_pos.ne']; ring
    · by_cases h2 : t = s - 1
      · rw [ite_eq_right h0, ite_eq_left h2, ite_eq_right h1,
          ite_eq_right (by omega : ¬ t - 1 = s - 1), show (t - s).natAbs = 1 by omega,
          vma1Autocorr_one]
        field_simp [ha_pos.ne']; ring
      · rw [ite_eq_right h0, ite_eq_right h2, ite_eq_right h1,
          ite_eq_right (by omega : ¬ t - 1 = s - 1),
          vma1Autocorr_of_two_le a₀ a₁ (by omega : 2 ≤ (t - s).natAbs)]
        ring

/-- $\mathrm{VMA}(1)$ Toeplitz temporal autocorrelation matrix. -/
def vma1Matrix (T : ℕ) (a₀ a₁ : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  autocorrelationToeplitz T (vma1Autocorr a₀ a₁)

theorem vma1Matrix_def (T : ℕ) (a₀ a₁ : ℝ) :
    vma1Matrix T a₀ a₁ = autocorrelationToeplitz T (vma1Autocorr a₀ a₁) := by rw [vma1Matrix]

@[simp, grind =] theorem vma1Matrix_apply (T : ℕ) (a₀ a₁ : ℝ) (t s : Fin T) :
    vma1Matrix T a₀ a₁ t s = vma1Autocorr a₀ a₁ ((t : ℤ) - s).natAbs := by
  rw [vma1Matrix_def, autocorrelationToeplitz_apply]

theorem isToeplitz_vma1Matrix (T : ℕ) (a₀ a₁ : ℝ) : (vma1Matrix T a₀ a₁).IsToeplitz := by
  rw [vma1Matrix_def]; exact isToeplitz_autocorrelationToeplitz T _

theorem isSymm_vma1Matrix (T : ℕ) (a₀ a₁ : ℝ) : (vma1Matrix T a₀ a₁).IsSymm := by
  rw [vma1Matrix_def]; exact isSymm_autocorrelationToeplitz T _

theorem isHermitian_vma1Matrix (T : ℕ) (a₀ a₁ : ℝ) : (vma1Matrix T a₀ a₁).IsHermitian := by
  rw [vma1Matrix_def]; exact isHermitian_autocorrelationToeplitz T _

theorem inv_mul_trace_vma1Matrix {T : ℕ} (hT : 1 ≤ T) (a₀ a₁ : ℝ) :
    (T : ℝ)⁻¹ * (vma1Matrix T a₀ a₁).trace = 1 := by
  rw [vma1Matrix_def]; exact inv_mul_trace_autocorrelationToeplitz hT (vma1Autocorr_zero a₀ a₁)

/-- Wold moving-average coefficients $\psi_k$ of causal $\mathrm{VARMA}(1, 1)$:
$\psi_0 = a_0$ and $\psi_k = b_1^{k - 1} (a_0 b_1 + a_1)$ for $k \ge 1$. -/
def varma11Weight (a₀ a₁ b₁ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then a₀ else b₁ ^ (k - 1) * (a₀ * b₁ + a₁)

theorem varma11Weight_def (a₀ a₁ b₁ : ℝ) (k : ℕ) : varma11Weight a₀ a₁ b₁ k =
    if k = 0 then a₀ else b₁ ^ (k - 1) * (a₀ * b₁ + a₁) := by rw [varma11Weight]

@[simp, grind =] theorem varma11Weight_zero (a₀ a₁ b₁ : ℝ) : varma11Weight a₀ a₁ b₁ 0 = a₀ := by
  simp [varma11Weight_def]

@[simp, grind =] theorem varma11Weight_succ (a₀ a₁ b₁ : ℝ) (k : ℕ) :
    varma11Weight a₀ a₁ b₁ (k + 1) = b₁ ^ k * (a₀ * b₁ + a₁) := by simp [varma11Weight_def]

private lemma summable_abs_varma11Weight (a₀ a₁ : ℝ) {b₁ : ℝ} (hb₁ : |b₁| < 1) :
    Summable (fun k : ℕ ↦ |varma11Weight a₀ a₁ b₁ k|) := by
  rw [← summable_nat_add_iff 1]
  simp_rw [varma11Weight_succ, abs_mul, abs_pow]
  exact (summable_geometric_of_lt_one (abs_nonneg b₁) hb₁).mul_right |a₀ * b₁ + a₁|

/-- Causal stationary $\mathrm{VARMA}(1, 1)$ series
$Y_{i, t} = \sum_{k=0}^\infty \psi_k \varepsilon_{i, t - k}$. -/
def varma11CausalSeries {Ω : Type*} {N : ℕ} (a₀ a₁ b₁ : ℝ) (ε : Ω → Fin N → ℤ → ℝ) (ω : Ω)
    (i : Fin N) (t : ℤ) : ℝ :=
  ∑' k : ℕ, varma11Weight a₀ a₁ b₁ k * ε ω i (t - (k : ℤ))

theorem varma11CausalSeries_def {Ω : Type*} {N : ℕ} (a₀ a₁ b₁ : ℝ) (ε : Ω → Fin N → ℤ → ℝ) (ω : Ω)
    (i : Fin N) (t : ℤ) : varma11CausalSeries a₀ a₁ b₁ ε ω i t =
      ∑' k : ℕ, varma11Weight a₀ a₁ b₁ k * ε ω i (t - (k : ℤ)) := by rw [varma11CausalSeries]

/-- **VARMA(1, 1) recurrence theorem**: for $|b_1| < 1$, `varma11CausalSeries a₀ a₁ b₁ ε` satisfies
$Y_{i, t} = b_1 Y_{i, t - 1} + a_0 \varepsilon_{i, t} + a_1 \varepsilon_{i, t - 1}$ almost
surely. -/
theorem isVarmaProcess_varma11CausalSeries {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (a₀ a₁ : ℝ) {b₁ : ℝ} (hb₁ : |b₁| < 1)
    {C : Matrix (Fin N) (Fin N) ℝ} {ε : Ω → Fin N → ℤ → ℝ}
    (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0) :
    IsVarmaProcess μ ![b₁] ![a₀, a₁] (varma11CausalSeries a₀ a₁ b₁ ε) ε := by
  rw [isVarmaProcess_iff]; intro i t
  have hψ := summable_abs_varma11Weight a₀ a₁ hb₁
  filter_upwards [summable_wold_series_ae hψ hLp hcov i t,
    summable_wold_series_ae hψ hLp hcov i (t - 1)] with ω hs₀ hs₁
  have hsum_ar : (∑ β : Fin 1, (![b₁] : Fin 1 → ℝ) β *
      varma11CausalSeries a₀ a₁ b₁ ε ω i (t - ((β : ℕ) + 1 : ℤ))) =
      b₁ * varma11CausalSeries a₀ a₁ b₁ ε ω i (t - 1) := by
    simp
  have hsum_ma : (∑ α : Fin 2, (![a₀, a₁] : Fin 2 → ℝ) α * ε ω i (t - (α : ℤ))) =
      a₀ * ε ω i t + a₁ * ε ω i (t - 1) := by
    simp [Fin.sum_univ_succ]
  rw [hsum_ar, hsum_ma, varma11CausalSeries_def, varma11CausalSeries_def,
    hs₀.of_norm.tsum_eq_zero_add, varma11Weight_zero, Nat.cast_zero, sub_zero]
  have hs_shift : Summable (fun k : ℕ ↦ varma11Weight a₀ a₁ b₁ (k + 1) *
      ε ω i (t - 1 - (k : ℤ))) := by
    have h1 := (summable_nat_add_iff 1).mpr hs₀.of_norm
    exact h1.congr fun k ↦ by
      rw [show t - ((k + 1 : ℕ) : ℤ) = t - 1 - (k : ℤ) by push_cast; ring]
  have htail : (∑' k : ℕ, varma11Weight a₀ a₁ b₁ (k + 1) * ε ω i (t - ((k + 1 : ℕ) : ℤ))) =
      b₁ * (∑' k : ℕ, varma11Weight a₀ a₁ b₁ k * ε ω i (t - 1 - (k : ℤ))) +
        a₁ * ε ω i (t - 1) := by
    have hcongr : (∑' k : ℕ, varma11Weight a₀ a₁ b₁ (k + 1) * ε ω i (t - ((k + 1 : ℕ) : ℤ))) =
        ∑' k : ℕ, varma11Weight a₀ a₁ b₁ (k + 1) * ε ω i (t - 1 - (k : ℤ)) :=
      tsum_congr fun k ↦ by rw [show t - ((k + 1 : ℕ) : ℤ) = t - 1 - (k : ℤ) by push_cast; ring]
    rw [hcongr]
    have hdiff : (∑' k : ℕ, (varma11Weight a₀ a₁ b₁ (k + 1) * ε ω i (t - 1 - (k : ℤ)) -
        b₁ * (varma11Weight a₀ a₁ b₁ k * ε ω i (t - 1 - (k : ℤ))))) = a₁ * ε ω i (t - 1) := by
      rw [show (fun k : ℕ ↦ varma11Weight a₀ a₁ b₁ (k + 1) * ε ω i (t - 1 - (k : ℤ)) -
          b₁ * (varma11Weight a₀ a₁ b₁ k * ε ω i (t - 1 - (k : ℤ)))) =
          fun k ↦ if k = 0 then a₁ * ε ω i (t - 1) else 0 from funext fun k ↦ by
        rcases k with _ | m
        · simp [varma11Weight_succ, varma11Weight_zero]; ring
        · simp [varma11Weight_succ, pow_succ']; ring, tsum_ite_eq]
    rw [hs_shift.tsum_sub (hs₁.of_norm.mul_left b₁), tsum_mul_left] at hdiff
    linarith
  rw [htail]; ring

/-- Square-integrability of `varma11CausalSeries a₀ a₁ b₁ ε` for $|b_1| < 1$. -/
theorem memLp_varma11CausalSeries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (a₀ a₁ : ℝ) {b₁ : ℝ} (hb₁ : |b₁| < 1)
    {C : Matrix (Fin N) (Fin N) ℝ} {ε : Ω → Fin N → ℤ → ℝ}
    (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i : Fin N) (t : ℤ) : MemLp (fun ω ↦ varma11CausalSeries a₀ a₁ b₁ ε ω i t) 2 μ := by
  simp_rw [varma11CausalSeries_def]
  exact memLp_wold_series (summable_abs_varma11Weight a₀ a₁ hb₁) hLp hcov i t

/-- Zero-mean property of `varma11CausalSeries a₀ a₁ b₁ ε` for centered white noise. -/
theorem integral_varma11CausalSeries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (a₀ a₁ : ℝ) {b₁ : ℝ} (hb₁ : |b₁| < 1)
    {C : Matrix (Fin N) (Fin N) ℝ} {ε : Ω → Fin N → ℤ → ℝ}
    (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hmean : ∀ i (t : ℤ), ∫ ω, ε ω i t ∂μ = 0)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i : Fin N) (t : ℤ) : ∫ ω, varma11CausalSeries a₀ a₁ b₁ ε ω i t ∂μ = 0 := by
  simp_rw [varma11CausalSeries_def]
  exact integral_wold_series (summable_abs_varma11Weight a₀ a₁ hb₁) hLp hmean hcov i t

/-- Normalized autocorrelation sequence for causal $\mathrm{VARMA}(1, 1)$ ($|b_1| < 1$). -/
def varma11Autocorr (a₀ a₁ b₁ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1
  else ((a₀ * b₁ + a₁) * (a₀ + a₁ * b₁) / (a₀ ^ 2 + 2 * a₀ * a₁ * b₁ + a₁ ^ 2)) * b₁ ^ (k - 1)

theorem varma11Autocorr_def (a₀ a₁ b₁ : ℝ) (k : ℕ) : varma11Autocorr a₀ a₁ b₁ k = if k = 0 then 1
    else ((a₀ * b₁ + a₁) * (a₀ + a₁ * b₁) / (a₀ ^ 2 + 2 * a₀ * a₁ * b₁ + a₁ ^ 2)) *
      b₁ ^ (k - 1) := by rw [varma11Autocorr]

@[simp, grind =] theorem varma11Autocorr_zero (a₀ a₁ b₁ : ℝ) : varma11Autocorr a₀ a₁ b₁ 0 = 1 := by
  simp [varma11Autocorr_def]

theorem varma11Autocorr_succ (a₀ a₁ b₁ : ℝ) (k : ℕ) : varma11Autocorr a₀ a₁ b₁ (k + 1) =
    ((a₀ * b₁ + a₁) * (a₀ + a₁ * b₁) / (a₀ ^ 2 + 2 * a₀ * a₁ * b₁ + a₁ ^ 2)) * b₁ ^ k := by
  simp [varma11Autocorr_def]

theorem varma11Autocorr_zero_ar (a₀ a₁ : ℝ) (k : ℕ) :
    varma11Autocorr a₀ a₁ 0 k = vma1Autocorr a₀ a₁ k := by
  rcases k with _ | _ | k
  · simp [varma11Autocorr_zero, vma1Autocorr_zero]
  · simp [varma11Autocorr_succ, vma1Autocorr_one, mul_comm a₀ a₁]
  · simp [varma11Autocorr_succ, vma1Autocorr_of_two_le _ _ (by omega : 2 ≤ k + 1 + 1)]

theorem varma11Autocorr_zero_ma {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (τ : ℝ) (k : ℕ) :
    varma11Autocorr a₀ 0 (Real.exp (-1 / τ)) k = expDecayAutocorr τ k := by
  rcases k with _ | k
  · rw [varma11Autocorr_zero, expDecayAutocorr_zero]
  · rw [varma11Autocorr_succ, expDecayAutocorr_eq_pow, pow_succ']
    field_simp [pow_ne_zero 2 ha₀]; ring

private lemma varma11_denom_pos {a₀ a₁ b₁ : ℝ} (ha : a₀ ≠ 0 ∨ a₁ ≠ 0) (hb₁ : |b₁| < 1) :
    0 < a₀ ^ 2 + 2 * a₀ * a₁ * b₁ + a₁ ^ 2 := by
  have h1b : 0 < 1 - b₁ ^ 2 := by nlinarith [(abs_lt.mp hb₁).1, (abs_lt.mp hb₁).2]
  rw [show a₀ ^ 2 + 2 * a₀ * a₁ * b₁ + a₁ ^ 2 =
    (a₀ + a₁ * b₁) ^ 2 + a₁ ^ 2 * (1 - b₁ ^ 2) by ring]
  by_cases ha₁ : a₁ = 0
  · subst ha₁
    rcases ha with ha₀ | h0
    · simpa using sq_pos_of_ne_zero ha₀
    · exact absurd rfl h0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero ha₁) h1b)

private lemma summable_varma11Weight_mul (a₀ a₁ : ℝ) {b₁ : ℝ} (hb₁ : |b₁| < 1) (d : ℕ) :
    Summable (fun k : ℕ ↦ varma11Weight a₀ a₁ b₁ k * varma11Weight a₀ a₁ b₁ (k + d)) := by
  have h1b : b₁ ^ 2 < 1 := by nlinarith [(abs_lt.mp hb₁).1, (abs_lt.mp hb₁).2]
  rw [← summable_nat_add_iff 1]
  have hstep (m : ℕ) : varma11Weight a₀ a₁ b₁ (m + 1) * varma11Weight a₀ a₁ b₁ (m + 1 + d) =
      (a₀ * b₁ + a₁) ^ 2 * b₁ ^ d * (b₁ ^ 2) ^ m := by
    rw [varma11Weight_succ, show m + 1 + d = (m + d) + 1 by omega, varma11Weight_succ, pow_add]
    calc b₁ ^ m * (a₀ * b₁ + a₁) * (b₁ ^ m * b₁ ^ d * (a₀ * b₁ + a₁))
        = (a₀ * b₁ + a₁) ^ 2 * b₁ ^ d * (b₁ ^ m * b₁ ^ m) := by ring
      _ = (a₀ * b₁ + a₁) ^ 2 * b₁ ^ d * (b₁ ^ 2) ^ m := by
          rw [← pow_add, show m + m = 2 * m by omega, pow_mul]
  simp_rw [hstep]
  exact (summable_geometric_of_lt_one (sq_nonneg b₁) h1b).mul_left _

private lemma tsum_varma11Weight_mul {a₀ a₁ b₁ : ℝ} (ha : a₀ ≠ 0 ∨ a₁ ≠ 0) (hb₁ : |b₁| < 1)
    (d : ℕ) : ∑' k : ℕ, varma11Weight a₀ a₁ b₁ k * varma11Weight a₀ a₁ b₁ (k + d) =
      ((a₀ ^ 2 + 2 * a₀ * a₁ * b₁ + a₁ ^ 2) / (1 - b₁ ^ 2)) * varma11Autocorr a₀ a₁ b₁ d := by
  have h1b : 0 < 1 - b₁ ^ 2 := by nlinarith [(abs_lt.mp hb₁).1, (abs_lt.mp hb₁).2]
  have hD_pos := varma11_denom_pos ha hb₁
  have hstep (m : ℕ) : varma11Weight a₀ a₁ b₁ (m + 1) * varma11Weight a₀ a₁ b₁ (m + 1 + d) =
      (a₀ * b₁ + a₁) ^ 2 * b₁ ^ d * (b₁ ^ 2) ^ m := by
    rw [varma11Weight_succ, show m + 1 + d = (m + d) + 1 by omega, varma11Weight_succ, pow_add]
    calc b₁ ^ m * (a₀ * b₁ + a₁) * (b₁ ^ m * b₁ ^ d * (a₀ * b₁ + a₁))
        = (a₀ * b₁ + a₁) ^ 2 * b₁ ^ d * (b₁ ^ m * b₁ ^ m) := by ring
      _ = (a₀ * b₁ + a₁) ^ 2 * b₁ ^ d * (b₁ ^ 2) ^ m := by
          rw [← pow_add, show m + m = 2 * m by omega, pow_mul]
  rw [(summable_varma11Weight_mul a₀ a₁ hb₁ d).tsum_eq_zero_add]
  simp_rw [hstep, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg b₁) (by nlinarith)]
  rcases d with _ | d₀
  · simp only [zero_add, varma11Weight_zero, varma11Autocorr_zero, pow_zero, mul_one]
    field_simp [h1b.ne']; ring
  · simp only [zero_add, varma11Weight_zero, varma11Weight_succ, varma11Autocorr_succ]
    set D : ℝ := a₀ ^ 2 + 2 * a₀ * a₁ * b₁ + a₁ ^ 2
    have hD_ne : D ≠ 0 := hD_pos.ne'
    rw [pow_succ', ← div_eq_mul_inv]; field_simp [h1b.ne', hD_ne]; ring

/-- **VARMA(1, 1) separable covariance theorem**: for $|b_1| < 1$ and $(a_0, a_1) \neq (0, 0)$,
`varma11CausalSeries a₀ a₁ b₁ ε` has exact two-point covariance proportional to
`C i j * varma11Autocorr a₀ a₁ b₁ |t - s|`. -/
theorem integral_varma11CausalSeries_mul_varma11CausalSeries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} {a₀ a₁ b₁ : ℝ} (ha : a₀ ≠ 0 ∨ a₁ ≠ 0)
    (hb₁ : |b₁| < 1) {C : Matrix (Fin N) (Fin N) ℝ} {ε : Ω → Fin N → ℤ → ℝ}
    (hLp : ∀ i (t : ℤ), MemLp (fun ω ↦ ε ω i t) 2 μ)
    (hcov : ∀ i j (t s : ℤ), ∫ ω, ε ω i t * ε ω j s ∂μ = C i j * if t = s then 1 else 0)
    (i j : Fin N) (t s : ℤ) :
    ∫ ω, varma11CausalSeries a₀ a₁ b₁ ε ω i t * varma11CausalSeries a₀ a₁ b₁ ε ω j s ∂μ =
      ((a₀ ^ 2 + 2 * a₀ * a₁ * b₁ + a₁ ^ 2) / (1 - b₁ ^ 2)) * C i j *
        varma11Autocorr a₀ a₁ b₁ (t - s).natAbs := by
  simp_rw [varma11CausalSeries_def]
  rw [integral_wold_series_mul (summable_abs_varma11Weight a₀ a₁ hb₁) hLp hcov,
    tsum_varma11Weight_mul ha hb₁]
  ring

/-- Causal $\mathrm{VARMA}(1, 1)$ Toeplitz temporal autocorrelation matrix. -/
def varma11Matrix (T : ℕ) (a₀ a₁ b₁ : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  autocorrelationToeplitz T (varma11Autocorr a₀ a₁ b₁)

theorem varma11Matrix_def (T : ℕ) (a₀ a₁ b₁ : ℝ) :
    varma11Matrix T a₀ a₁ b₁ = autocorrelationToeplitz T (varma11Autocorr a₀ a₁ b₁) := by
  rw [varma11Matrix]

@[simp, grind =] theorem varma11Matrix_apply (T : ℕ) (a₀ a₁ b₁ : ℝ) (t s : Fin T) :
    varma11Matrix T a₀ a₁ b₁ t s = varma11Autocorr a₀ a₁ b₁ ((t : ℤ) - s).natAbs := by
  rw [varma11Matrix_def, autocorrelationToeplitz_apply]

theorem isToeplitz_varma11Matrix (T : ℕ) (a₀ a₁ b₁ : ℝ) :
    (varma11Matrix T a₀ a₁ b₁).IsToeplitz := by
  rw [varma11Matrix_def]; exact isToeplitz_autocorrelationToeplitz T _

theorem isSymm_varma11Matrix (T : ℕ) (a₀ a₁ b₁ : ℝ) : (varma11Matrix T a₀ a₁ b₁).IsSymm := by
  rw [varma11Matrix_def]; exact isSymm_autocorrelationToeplitz T _

theorem isHermitian_varma11Matrix (T : ℕ) (a₀ a₁ b₁ : ℝ) :
    (varma11Matrix T a₀ a₁ b₁).IsHermitian := by
  rw [varma11Matrix_def]; exact isHermitian_autocorrelationToeplitz T _

theorem inv_mul_trace_varma11Matrix {T : ℕ} (hT : 1 ≤ T) (a₀ a₁ b₁ : ℝ) :
    (T : ℝ)⁻¹ * (varma11Matrix T a₀ a₁ b₁).trace = 1 := by
  rw [varma11Matrix_def]
  exact inv_mul_trace_autocorrelationToeplitz hT (varma11Autocorr_zero _ _ _)

/-- Positive semidefiniteness of the causal $\mathrm{VARMA}(1, 1)$ Toeplitz matrix ($|b_1| < 1$). -/
theorem posSemidef_varma11Matrix (T : ℕ) (a₀ a₁ : ℝ) {b₁ : ℝ} (hb₁ : |b₁| < 1) :
    (varma11Matrix T a₀ a₁ b₁).PosSemidef := by
  by_cases ha01 : a₀ = 0 ∧ a₁ = 0
  · obtain ⟨rfl, rfl⟩ := ha01
    rw [show varma11Matrix T 0 0 b₁ = 1 from Matrix.ext fun t s ↦ by
      rw [varma11Matrix_apply, Matrix.one_apply]; rcases eq_or_ne t s with rfl | hne
      · simp [varma11Autocorr_zero]
      · simp [varma11Autocorr_def, show ((t : ℤ) - s).natAbs ≠ 0 by omega, hne]]
    exact Matrix.PosSemidef.one
  have ha : a₀ ≠ 0 ∨ a₁ ≠ 0 := by tauto
  have h1b : 0 < 1 - b₁ ^ 2 := by nlinarith [(abs_lt.mp hb₁).1, (abs_lt.mp hb₁).2]
  have hD_pos := varma11_denom_pos ha hb₁
  let ψ := varma11Weight a₀ a₁ b₁
  let D : ℝ := a₀ ^ 2 + 2 * a₀ * a₁ * b₁ + a₁ ^ 2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_varma11Matrix T a₀ a₁ b₁, fun x ↦ ?_⟩
  let f (i j : Fin T) (m : ℕ) : ℝ :=
    if i.1 ≤ m ∧ j.1 ≤ m then x i * x j * (ψ (m - i.1) * ψ (m - j.1)) else 0
  have hf_shift (i j : Fin T) (k : ℕ) :
      f i j (k + max i.1 j.1) = (x i * x j) * (ψ k * ψ (k + ((i : ℤ) - j).natAbs)) := by
    dsimp [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_add_of_nonneg_of_le k.zero_le
      (le_max_left _ _), le_add_of_nonneg_of_le k.zero_le (le_max_right _ _)⟩ h]
    by_cases hij : j.1 ≤ i.1
    · rw [max_eq_left hij, show k + i.1 - i.1 = k by omega,
        show k + i.1 - j.1 = k + ((i : ℤ) - j).natAbs by omega]
    · rw [max_eq_right (le_of_not_ge hij), show k + j.1 - j.1 = k by omega,
        show k + j.1 - i.1 = k + ((i : ℤ) - j).natAbs by omega, mul_comm (ψ (k + _))]
  have hf_summ (i j : Fin T) : Summable (f i j) := by
    rw [← summable_nat_add_iff (max i.1 j.1)]
    simpa [funext (hf_shift i j)] using
      (summable_varma11Weight_mul a₀ a₁ hb₁ ((i : ℤ) - j).natAbs).mul_left (x i * x j)
  have hf_tsum (i j : Fin T) :
      ∑' m : ℕ, f i j m = x i * x j * ((D / (1 - b₁ ^ 2)) * varma11Matrix T a₀ a₁ b₁ i j) := by
    have hsum_add := (hf_summ i j).sum_add_tsum_nat_add (max i.1 j.1)
    rw [Finset.sum_eq_zero (fun m hm ↦ by
      have hm_lt := Finset.mem_range.mp hm; simp [f, show ¬ (i.1 ≤ m ∧ j.1 ≤ m) by omega]),
      zero_add] at hsum_add
    rw [← hsum_add, varma11Matrix_apply, ← tsum_varma11Weight_mul ha hb₁ ((i : ℤ) - j).natAbs,
      ← tsum_mul_left]
    exact tsum_congr (hf_shift i j)
  let c (m : ℕ) : ℝ := ∑ i : Fin T, if i.1 ≤ m then x i * ψ (m - i.1) else 0
  have hc_sq (m : ℕ) : c m ^ 2 = ∑ i : Fin T, ∑ j : Fin T, f i j m := by
    dsimp [c, f]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : i.1 ≤ m <;> by_cases hj : j.1 ≤ m <;> simp [hi, hj]; ring
  have htsum_c : ∑' m : ℕ, c m ^ 2 =
      (D / (1 - b₁ ^ 2)) * dotProduct (star x) (varma11Matrix T a₀ a₁ b₁ *ᵥ x) := by
    simp_rw [hc_sq]
    rw [Summable.tsum_finsetSum fun i _ ↦ ⟨_, hasSum_sum fun j _ ↦ (hf_summ i j).hasSum⟩]
    simp_rw [Summable.tsum_finsetSum (fun j _ ↦ hf_summ _ j), hf_tsum]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact nonneg_of_mul_nonneg_right (htsum_c ▸ tsum_nonneg fun m ↦ sq_nonneg (c m))
    (div_pos hD_pos h1b)

/-- Positive semidefiniteness of the $\mathrm{VMA}(1)$ Toeplitz matrix for all $T, a_0, a_1$. -/
theorem posSemidef_vma1Matrix (T : ℕ) (a₀ a₁ : ℝ) : (vma1Matrix T a₀ a₁).PosSemidef := by
  have hEq : vma1Matrix T a₀ a₁ = varma11Matrix T a₀ a₁ 0 := by
    ext t s; rw [vma1Matrix_apply, varma11Matrix_apply, varma11Autocorr_zero_ar]
  rw [hEq]; exact posSemidef_varma11Matrix T a₀ a₁ (by norm_num)

/-! ### 4. Section VI Effective Sample Size and Inverse-Wishart Population Construction -/

/-- Effective sample size $T_{\mathrm{eff}} = T (1 - e^{-1 / \tau_{\mathrm{eff}}})$
(`main.tex` line 637). -/
def effectiveSampleSize (T : ℕ) (τ_eff : ℝ) : ℝ := (T : ℝ) * (1 - Real.exp (-1 / τ_eff))

theorem effectiveSampleSize_def (T : ℕ) (τ_eff : ℝ) :
    effectiveSampleSize T τ_eff = (T : ℝ) * (1 - Real.exp (-1 / τ_eff)) := by
  rw [effectiveSampleSize]

theorem effectiveSampleSize_mem_Ioo {T : ℕ} (hT : 1 ≤ T) {τ_eff : ℝ} (hτ : 0 < τ_eff) :
    0 < effectiveSampleSize T τ_eff ∧ effectiveSampleSize T τ_eff < T := by
  obtain ⟨_, hexp_lt⟩ := exp_neg_inv_mem_Ioo hτ
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  rw [effectiveSampleSize_def]; exact ⟨mul_pos hT_pos (sub_pos.mpr hexp_lt), by nlinarith⟩

/-- Large-$\tau_{\mathrm{eff}}$ asymptotic scaling:
$\lim_{\tau_{\mathrm{eff}} \to \infty} \frac{\tau_{\mathrm{eff}} \, T_{\mathrm{eff}}}{T} = 1$. -/
theorem tendsto_effectiveSampleSize_div {T : ℕ} (hT : 1 ≤ T) :
    Tendsto (fun τ_eff ↦ τ_eff * effectiveSampleSize T τ_eff / (T : ℝ)) atTop (𝓝 1) := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hslope : Tendsto (fun h : ℝ ↦ (Real.exp h - 1) / h) (𝓝[≠] 0) (𝓝 1) :=
    (by simpa [sub_zero, Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope_zero :
      Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp t - 1)) (𝓝[≠] 0) (𝓝 1)).congr'
      (Eventually.of_forall fun h ↦ by ring)
  have htend_h : Tendsto (fun τ_eff : ℝ ↦ -1 / τ_eff) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact div_ne_zero (by norm_num) hx.ne'
  refine (hslope.comp htend_h).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ_eff hτ
  simp only [Function.comp_apply, effectiveSampleSize_def]; field_simp [hT_ne, hτ.ne']; ring

/-- Inverse-Wishart effective noise ratio $q_{\mathrm{IW}} = (1 + 2\kappa)^{-1}$
(`main.tex` line 649). -/
def inverseWishartNoiseRatio (κ : ℝ) : ℝ := 1 / (1 + 2 * κ)

theorem inverseWishartNoiseRatio_def (κ : ℝ) :
    inverseWishartNoiseRatio κ = 1 / (1 + 2 * κ) := by rw [inverseWishartNoiseRatio]

theorem inverseWishartNoiseRatio_mem_Ioo {κ : ℝ} (hκ : 0 < κ) :
    inverseWishartNoiseRatio κ ∈ Set.Ioo 0 1 := by
  rw [inverseWishartNoiseRatio_def, Set.mem_Ioo]
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem inverseWishartNoiseRatio_two : inverseWishartNoiseRatio 2 = 1 / 5 := by
  rw [inverseWishartNoiseRatio_def]; norm_num

/-- Inverse-Wishart auxiliary sample count
$T_{\mathrm{IW}} = \lfloor N / q_{\mathrm{IW}} \rfloor$ (`main.tex` line 649). -/
def inverseWishartSampleCount (N : ℕ) (κ : ℝ) : ℕ :=
  ⌊(N : ℝ) / inverseWishartNoiseRatio κ⌋₊

theorem inverseWishartSampleCount_def (N : ℕ) (κ : ℝ) :
    inverseWishartSampleCount N κ = ⌊(N : ℝ) / inverseWishartNoiseRatio κ⌋₊ := by
  rw [inverseWishartSampleCount]

/-- For $\kappa > 0$, $T_{\mathrm{IW}} = \lfloor N (1 + 2\kappa) \rfloor \ge N$. -/
theorem le_inverseWishartSampleCount (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    N ≤ inverseWishartSampleCount N κ := by
  have hne : (1 : ℝ) + 2 * κ ≠ 0 := by linarith
  rw [inverseWishartSampleCount_def, inverseWishartNoiseRatio_def,
    show (N : ℝ) / (1 / (1 + 2 * κ)) = (N : ℝ) * (1 + 2 * κ) by field_simp [hne]]
  exact Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) N])

/-- Section VI Example 3 population covariance matrix $C = (1 - q_{\mathrm{IW}}) W^{-1}$
formed from $W = \frac{1}{T_{\mathrm{IW}}} R R^{\top}$ (`main.tex` line 649). -/
def inverseWishartPopulationCov (κ : ℝ) {N T_IW : ℕ} (R : Matrix (Fin N) (Fin T_IW) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 - inverseWishartNoiseRatio κ) • (wishartMatrix R)⁻¹

theorem inverseWishartPopulationCov_def (κ : ℝ) {N T_IW : ℕ} (R : Matrix (Fin N) (Fin T_IW) ℝ) :
    inverseWishartPopulationCov κ R = (1 - inverseWishartNoiseRatio κ) • (wishartMatrix R)⁻¹ := by
  rw [inverseWishartPopulationCov]

/-- Positive definiteness of `inverseWishartPopulationCov κ R` when $\kappa > 0$ and
$W = \frac{1}{T_{\mathrm{IW}}} R R^{\top}$ is positive definite. -/
theorem posDef_inverseWishartPopulationCov {κ : ℝ} (hκ : 0 < κ) {N T_IW : ℕ}
    {R : Matrix (Fin N) (Fin T_IW) ℝ} (hW : (wishartMatrix R).PosDef) :
    (inverseWishartPopulationCov κ R).PosDef := by
  rw [inverseWishartPopulationCov_def]
  exact hW.inv.smul (sub_pos.mpr (inverseWishartNoiseRatio_mem_Ioo hκ).2)

end Papers.arxiv_2107_01352
end
end
