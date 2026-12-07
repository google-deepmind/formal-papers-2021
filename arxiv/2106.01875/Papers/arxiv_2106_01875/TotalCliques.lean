module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Michielan, Clara Stegehuis,
   "Cliques in geometric inhomogeneous random graph", arXiv:2106.01875,
   https://arxiv.org/abs/2106.01875, DOI: https://doi.org/10.1093/comnet/cnac002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2106_01875.RescaledLimitsG
public import Papers.arxiv_2106_01875.RescaledLimitsNG

import Papers.arxiv_2106_01875.LowerBound
import Papers.arxiv_2106_01875.SelfAveraging
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Cliques in GIRGs: Total Clique Asymptotics, Moment Optimality & Typical Cliques
(`arxiv-2106.01875`)

This module formalizes the main asymptotic and structural theorems of `arXiv:2106.01875v3`
(*Cliques in geometric inhomogeneous random graphs*, R. Michielan, C. Stegehuis) under standard
Lean axioms:

* **Total clique asymptotics (Theorem 2)**: convergence in probability and $\Theta_{\mathbb{P}}$
  scaling of $N(\mathcal{K}_k)$ in both the non-geometric ($k > 2 / (3 - \tau)$) and geometric
  ($k < 2 / (3 - \tau)$) regimes.
* **Moment-based exponent optimality (Section 4.3)**: upper bound
  $\mathbb{E}[N(\mathcal{K}_k)] = O(n^{\max\{1, k(3-\tau)/2\}})$ and its corollary
  $f(\boldsymbol{\alpha}, \boldsymbol{\beta}) \le \max\{1, k(3-\tau)/2\}$ via Theorem 1(i).
* **Typical cliques (Theorem 3)**: conditional probability convergence and uniform
  high-probability localization of conditioned $k$-cliques into $W^{\mathrm{NG}}(\varepsilon)$ and
  $W^{\mathrm{G}}(\varepsilon)$.

## Main declarations

* **Total clique count asymptotics**: `thm_totalcliques_ng`, `thm_totalcliques_g`,
  `thm_totalcliques_ng_isThetaInProb`, `thm_totalcliques_g_isThetaInProb`.
* **Moment-based optimality of the scaling exponent**: `expectation_girgCliqueCount_isBigO_max`,
  `girgExponent_le_max_via_moments`.
* **Typical clique localization**: `girgMeasure_real_girgCliqueEvent_pos`, `cond_girgWNGEvent_eq`,
  `cond_girgWGEvent_eq`, `thm_typicalcliques_ng_tendsto`, `thm_typicalcliques_g_tendsto`,
  `cond_girgWNGEvent_tendsto_one`, `cond_girgWGEvent_tendsto_one`, `thm_typicalcliques_ng`,
  `thm_typicalcliques_g`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- `` (``, ``),
  Sections 4.1–4.2 and Section 2.3 ($\Theta_{\mathbb{P}}$): `thm_totalcliques_ng`,
  `thm_totalcliques_g`, `thm_totalcliques_ng_isThetaInProb`, `thm_totalcliques_g_isThetaInProb`.
- Section 4.3 (``): `expectation_girgCliqueCount_isBigO_max`,
  `girgExponent_le_max_via_moments`.
- ``, Section 4.4: `girgMeasure_real_girgCliqueEvent_pos`,
  `cond_girgWNGEvent_eq`, `cond_girgWGEvent_eq`, `thm_typicalcliques_ng_tendsto`,
  `thm_typicalcliques_g_tendsto`, `cond_girgWNGEvent_tendsto_one`,
  `cond_girgWGEvent_tendsto_one`, `thm_typicalcliques_ng`, `thm_typicalcliques_g`.

## Formalization Notes

The limiting constants in `thm_totalcliques_ng` and `thm_totalcliques_g` carry the exact
Pareto-normalized prefactors `girgNGPrefactor` and `girgGPrefactor` (see `RescaledLimitsNG.lean`
and `RescaledLimitsG.lean`) correcting the unnormalized / sign-inverted printed expressions in
`` (lines 246 and 251). The prefactor cancellation in Section 4.4 yields
the exact ratios $J^{\mathrm{NG}}(\varepsilon) / J^{\mathrm{NG}}$ and
$J^{\mathrm{G}}(\varepsilon) / J^{\mathrm{G}}$ in `thm_typicalcliques_ng_tendsto` and
`thm_typicalcliques_g_tendsto`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph Asymptotics
open scoped ENNReal NNReal Topology Sym2

/-! ### 1. Total Clique Count Asymptotics -/

private lemma girgCliqueCount_eq_girgTupleCliqueCount_univ {d n k : ℕ}
    (ω : GirgSampleSpace d n) :
    girgCliqueCount k ω = girgTupleCliqueCount (Set.univ : Set (GirgAttrSpace d k)) ω := by
  rw [girgCliqueCount_eq_sum_orderEmb, girgTupleCliqueCount_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp

private lemma one_le_of_gt_two_div_three_sub {τ : ℝ} (hτ₂ : 2 < τ) (hτ₃ : τ < 3) {k : ℕ}
    (hk : (k : ℝ) > 2 / (3 - τ)) : 1 ≤ k := by
  have hlt1 : 0 < 3 - τ := sub_pos.mpr hτ₃
  have hlt2 : 3 - τ < 1 := by linarith
  have hgt : (2 : ℝ) < (k : ℝ) := by
    have h2 : 2 < 2 / (3 - τ) := (lt_div_iff₀ hlt1).mpr (by linarith)
    exact h2.trans hk
  have hk2 : 2 < k := by exact_mod_cast hgt
  omega

private lemma tendstoInProbability_cliqueCount_of_limits {d : ℕ} {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₁ : 1 < τ) {k : ℕ} {scale : ℕ → ℝ} (hscale_nn : ∀ n, 0 ≤ scale n)
    {S : ℕ → ℝ → Set (GirgAttrSpace d k)} (hS_meas : ∀ n ε, MeasurableSet (S n ε))
    {c b : ℝ → ℝ} {L : ℝ}
    (hmean : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto
      (fun n ↦ (∫ ω, girgTupleCliqueCount (S n ε) ω ∂girgMeasure d w₀ τ γ n) / scale n)
      Filter.atTop (nhds (c ε)))
    (hvar : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto
      (fun n ↦ variance (girgTupleCliqueCount (S n ε)) (girgMeasure d w₀ τ γ n) /
        (scale n) ^ 2)
      Filter.atTop (nhds 0))
    (hc : Filter.Tendsto c (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hrem : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto
      (fun n ↦ (∫ ω, girgTupleCliqueCount (S n ε)ᶜ ω ∂girgMeasure d w₀ τ γ n) / scale n)
      Filter.atTop (nhds (b ε)))
    (hb : Filter.Tendsto b (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    TendstoInProbability Filter.atTop (fun n ↦ girgMeasure d w₀ τ γ n)
      (fun n ω ↦ girgCliqueCount k ω / scale n) L := by
  let _ : ∀ n, IsProbabilityMeasure (girgMeasure d w₀ τ γ n) := fun n ↦
    isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
  refine TendstoInProbability.of_decomp_nonneg zero_lt_one
    (W := fun ε n ω ↦ girgTupleCliqueCount (S n ε) ω / scale n)
    (R := fun ε n ω ↦ girgTupleCliqueCount (S n ε)ᶜ ω / scale n) (c := c) (b := b)
    (fun ε _ n ω ↦ by rw [girgCliqueCount_eq_add_girgTupleCliqueCount (S n ε) ω, add_div])
    (fun ε _ n ω ↦ div_nonneg (girgTupleCliqueCount_nonneg _ ω) (hscale_nn n))
    (fun ε _ n ↦ ((memLp_girgTupleCliqueCount (hS_meas n ε).compl _).integrable
      one_le_two).div_const _)
    (fun ε hε ↦ TendstoInProbability.of_mean_and_variance
      (fun n ↦ by
        simpa only [div_eq_inv_mul] using
          (memLp_girgTupleCliqueCount (hS_meas n ε) _).const_mul (scale n)⁻¹)
      (by simp_rw [integral_div]; exact hmean ε hε)
      (by
        have hvar_eq : (fun n : ℕ ↦
            variance (fun ω ↦ girgTupleCliqueCount (S n ε) ω / scale n)
              (girgMeasure d w₀ τ γ n)) =
            fun n : ℕ ↦ variance (girgTupleCliqueCount (S n ε)) (girgMeasure d w₀ τ γ n) /
              (scale n) ^ 2 := by
          ext n; simp_rw [div_eq_inv_mul, ProbabilityTheory.variance_const_mul, inv_pow]
        rw [hvar_eq]; exact hvar ε hε))
    hc (fun ε hε ↦ by simp_rw [integral_div]; exact hrem ε hε) hb

/-- Convergence in probability of the rescaled total $k$-clique count in the non-geometric regime
$k > 2 / (3 - \tau)$:
$N(\mathcal{K}_k) / n^{(3 - \tau) k / 2} \xrightarrow{p}
\frac{((\tau - 1) w_0^{\tau - 1})^k}{\mu^{(\tau - 1) k / 2} k!} J^{\mathrm{NG}}$. -/
theorem thm_totalcliques_ng {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ)) :
    TendstoInProbability Filter.atTop (fun n ↦ girgMeasure d w₀ τ γ n)
      (fun n ω ↦ girgCliqueCount k ω / (n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2))
      (girgNGPrefactor w₀ τ k * girgJNG d τ γ k) := by
  have hk₁ : 1 ≤ k := one_le_of_gt_two_div_three_sub hτ₂ hτ₃ hk
  refine tendstoInProbability_cliqueCount_of_limits hw₀ (by linarith)
    (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (fun n ε ↦ measurableSet_girgWNGTupleSet d w₀ τ n k ε)
    (fun ε hε ↦ by
      simp_rw [← girgWNGCliqueCount_def]
      exact integral_girgWNGCliqueCount_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk hε.1)
    (fun ε hε ↦ by
      simp_rw [show ∀ n, girgTupleCliqueCount (girgWNGTupleSet d w₀ τ n k ε) =
        girgWNGCliqueCount d w₀ τ n k ε from
        fun n ↦ funext fun ω ↦ (girgWNGCliqueCount_def ..).symm]
      exact variance_girgWNGCliqueCount_div_tendsto hd hw₀ hτ₂ hτ₃ γ hk₁ hε.1 hε.2)
    ((tendsto_girgJNGTrunc hd hτ₂ hτ₃ hγ hk).const_mul _)
    (fun ε hε ↦ by
      simp_rw [← girgWNGComplCliqueCount_def]
      exact integral_girgWNGComplCliqueCount_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk hε.1)
    (by simpa only [mul_zero] using (tendsto_girgJNGRem hd hτ₂ hτ₃ hγ hk).const_mul _)

/-- Convergence in probability of the rescaled total $k$-clique count in the geometric regime
$1 \le k < 2 / (3 - \tau)$:
$N(\mathcal{K}_k) / n \xrightarrow{p}
\frac{((\tau - 1) w_0^{\tau - 1})^k}{\mu^{k - 1} k!} J^{\mathrm{G}}$. -/
theorem thm_totalcliques_g {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) (hk : (k : ℝ) < 2 / (3 - τ)) :
    TendstoInProbability Filter.atTop (fun n ↦ girgMeasure d w₀ τ γ n)
      (fun n ω ↦ girgCliqueCount k ω / (n : ℝ))
      (girgGPrefactor w₀ τ k * girgJG d w₀ τ γ k) :=
  tendstoInProbability_cliqueCount_of_limits hw₀ (by linarith) (fun n ↦ Nat.cast_nonneg n)
    (fun n ε ↦ measurableSet_girgWGTupleSet d w₀ τ n k ε)
    (fun ε hε ↦ by
      simp_rw [← girgWGCliqueCount_def]
      exact integral_girgWGCliqueCount_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk₁ hk hε.1)
    (fun ε hε ↦ by
      simp_rw [show ∀ n, girgTupleCliqueCount (girgWGTupleSet d w₀ τ n k ε) =
        girgWGCliqueCount d w₀ τ n k ε from
        fun n ↦ funext fun ω ↦ (girgWGCliqueCount_def ..).symm]
      exact variance_girgWGCliqueCount_div_tendsto hd hw₀ hτ₂ hτ₃ γ hk₁ hε.1 hε.2)
    ((tendsto_girgJGTrunc hd hw₀ hτ₂ hτ₃ hγ hk₁ hk).const_mul _)
    (fun ε hε ↦ by
      simp_rw [← girgWGComplCliqueCount_def]
      exact integral_girgWGComplCliqueCount_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk₁ hk hε.1)
    (by simpa only [mul_zero] using (tendsto_girgJGRem hd hw₀ hτ₂ hτ₃ hγ hk₁ hk).const_mul _)

private lemma girgCliqueCount_isThetaInProb_of_tendsto {d : ℕ} {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₁ : 1 < τ) {k : ℕ} {scale : ℕ → ℝ} (hscale_pos : ∀ᶠ n in Filter.atTop, 0 < scale n)
    {L : ℝ} (hL : 0 < L)
    (htend : TendstoInProbability Filter.atTop (fun n ↦ girgMeasure d w₀ τ γ n)
      (fun n ω ↦ girgCliqueCount k ω / scale n) L) :
    IsThetaInProb Filter.atTop (fun n ↦ girgMeasure d w₀ τ γ n)
      (fun _ ω ↦ girgCliqueCount k ω) scale :=
  htend.isThetaInProb_of_pos hL hscale_pos (fun _ ω ↦ girgCliqueCount_nonneg k ω)
    (Eventually.of_forall fun n ↦ by
      let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
      infer_instance)

/-- Probabilistic $\Theta_{\mathbb{P}}$ scaling of total $k$-cliques in the non-geometric regime
$k > 2 / (3 - \tau)$: $N(\mathcal{K}_k) = \Theta_{\mathbb{P}}(n^{(3 - \tau) k / 2})$. -/
theorem thm_totalcliques_ng_isThetaInProb {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ)) :
    IsThetaInProb Filter.atTop (fun n ↦ girgMeasure d w₀ τ γ n)
      (fun _ ω ↦ girgCliqueCount k ω) (fun n ↦ (n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2)) :=
  girgCliqueCount_isThetaInProb_of_tendsto hw₀ (by linarith)
    ((eventually_ge_atTop (1 : ℕ)).mono fun _ hn ↦
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    (mul_pos (girgNGPrefactor_pos hw₀ hτ₂ k) (girgJNG_pos hd hτ₂ hτ₃ hγ hk))
    (thm_totalcliques_ng hd hw₀ hτ₂ hτ₃ hγ hk)

/-- Probabilistic $\Theta_{\mathbb{P}}$ scaling of total $k$-cliques in the geometric regime
$1 \le k < 2 / (3 - \tau)$: $N(\mathcal{K}_k) = \Theta_{\mathbb{P}}(n)$. -/
theorem thm_totalcliques_g_isThetaInProb {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) :
    IsThetaInProb Filter.atTop (fun n ↦ girgMeasure d w₀ τ γ n)
      (fun _ ω ↦ girgCliqueCount k ω) (fun n ↦ (n : ℝ)) :=
  girgCliqueCount_isThetaInProb_of_tendsto hw₀ (by linarith)
    ((eventually_ge_atTop (1 : ℕ)).mono fun _ hn ↦ Nat.cast_pos.mpr hn)
    (mul_pos (girgGPrefactor_pos hw₀ hτ₂ k) (girgJG_pos hd hw₀ hτ₂ hτ₃ hγ hk₁ hk))
    (thm_totalcliques_g hd hw₀ hτ₂ hτ₃ hγ hk₁ hk)

/-! ### 2. Moment-Based Optimality of the Scaling Exponent -/

private lemma isBigO_of_div_tendsto {f g : ℕ → ℝ} {L : ℝ} (hg : ∀ᶠ n in Filter.atTop, 0 < g n)
    (htend : Filter.Tendsto (fun n ↦ f n / g n) Filter.atTop (nhds L)) :
    f =O[Filter.atTop] g := by
  refine IsBigO.of_bound (|L| + 1) ?_
  filter_upwards [hg, Metric.tendsto_nhds.mp htend 1 zero_lt_one] with n hgn hdist
  rw [Real.dist_eq] at hdist
  have hdiv : |f n / g n| ≤ |L| + 1 := by
    calc |f n / g n| = |(f n / g n - L) + L| := by ring_nf
      _ ≤ |f n / g n - L| + |L| := abs_add_le _ _
      _ ≤ 1 + |L| := by linarith
      _ = |L| + 1 := add_comm _ _
  rw [abs_div, abs_of_pos hgn, div_le_iff₀ hgn] at hdiv
  simpa only [Real.norm_eq_abs, abs_of_pos hgn] using hdiv

/-- Asymptotic upper bound on the expected total $k$-clique count:
$\mathbb{E}[N(\mathcal{K}_k)] = O(n^{\max\{1, (3 - \tau) k / 2\}})$ whenever
$k \ne 2 / (3 - \tau)$. -/
theorem expectation_girgCliqueCount_isBigO_max {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk_ne : (k : ℝ) ≠ 2 / (3 - τ)) :
    (fun n : ℕ ↦ ∫ ω, girgCliqueCount k ω ∂girgMeasure d w₀ τ γ n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ max 1 ((3 - τ) * (k : ℝ) / 2)) := by
  have h3 : 0 < 3 - τ := sub_pos.mpr hτ₃
  rcases lt_or_gt_of_ne hk_ne with hk_lt | hk_gt
  · have hlt : (3 - τ) * (k : ℝ) / 2 < 1 := by
      have hmul := (lt_div_iff₀ h3).mp hk_lt
      linarith
    have hmax : max 1 ((3 - τ) * (k : ℝ) / 2) = 1 := max_eq_left hlt.le
    simp_rw [hmax, Real.rpow_one]
    exact isBigO_of_div_tendsto
      ((eventually_ge_atTop (1 : ℕ)).mono fun _ hn ↦ Nat.cast_pos.mpr hn)
      (integral_girgCliqueCount_g_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk₁ hk_lt)
  · have hgt : 1 < (3 - τ) * (k : ℝ) / 2 := by
      have hmul := (div_lt_iff₀ h3).mp hk_gt
      linarith
    have hmax : max 1 ((3 - τ) * (k : ℝ) / 2) = (3 - τ) * (k : ℝ) / 2 := max_eq_right hgt.le
    simp_rw [hmax]
    refine isBigO_of_div_tendsto ?_
      (integral_girgCliqueCount_ng_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk_gt)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

/-- Moment-comparison proof that $f(\boldsymbol{\alpha}, \boldsymbol{\beta}) \le
\max\{1, (3 - \tau) k / 2\}$ for all $\alpha_i \ge 0$ and $\beta_i^{(h)} \le 0$ when
$k \ne 2 / (3 - \tau)$. -/
theorem girgExponent_le_max_via_moments {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) (hk_ne : (k : ℝ) ≠ 2 / (3 - τ))
    {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i) {β : {i : Fin k // 0 < i.1} → Fin d → ℝ}
    (hβ : ∀ i h, β i h ≤ 0) :
    girgExponent d τ γ k α β ≤ max 1 ((3 - τ) * (k : ℝ) / 2) := by
  have hτ₁ : 1 < τ := by linarith
  have hO1 := thm_lowerbound_expected_isBigO hd zero_lt_one hτ₂ hτ₃ hγ hk₁ (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) hα hβ
  have hO2 : (fun n : ℕ ↦ ∫ ω, girgLocalizedCliqueCount d 1 τ n k (1 / 4) α β ω
        ∂girgMeasure d 1 τ γ n) =O[Filter.atTop]
      (fun n : ℕ ↦ ∫ ω, girgCliqueCount k ω ∂girgMeasure d 1 τ γ n) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    let _ := isProbabilityMeasure_girgMeasure (d := d) zero_lt_one hτ₁ γ n
    have hloc_int : Integrable (girgLocalizedCliqueCount d 1 τ n k (1 / 4) α β)
        (girgMeasure d 1 τ γ n) := by
      rw [show girgLocalizedCliqueCount d 1 τ n k (1 / 4) α β =
          girgTupleCliqueCount (girgLocalizedTupleSet d 1 τ n k (1 / 4) α β) from
        funext (girgLocalizedCliqueCount_def d 1 τ n k (1 / 4) α β)]
      exact (memLp_girgTupleCliqueCount (measurableSet_girgLocalizedTupleSet ..) _).integrable
        one_le_two
    have htot_int : Integrable (girgCliqueCount k) (girgMeasure d 1 τ γ n) := by
      rw [show (girgCliqueCount k : GirgSampleSpace d n → ℝ) = girgTupleCliqueCount Set.univ from
        funext girgCliqueCount_eq_girgTupleCliqueCount_univ]
      exact (memLp_girgTupleCliqueCount MeasurableSet.univ _).integrable one_le_two
    have hnn1 : 0 ≤ ∫ ω, girgLocalizedCliqueCount d 1 τ n k (1 / 4) α β ω
        ∂girgMeasure d 1 τ γ n := integral_nonneg fun ω ↦ by
      rw [girgLocalizedCliqueCount_def]; exact girgTupleCliqueCount_nonneg _ ω
    have hnn2 : 0 ≤ ∫ ω, girgCliqueCount k ω ∂girgMeasure d 1 τ γ n :=
      integral_nonneg fun ω ↦ girgCliqueCount_nonneg k ω
    simpa only [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2, one_mul] using
      integral_mono hloc_int htot_int fun ω ↦
        girgLocalizedCliqueCount_le_girgCliqueCount d 1 τ n k (1 / 4) α β ω
  have hO := (hO1.trans hO2).trans
    (expectation_girgCliqueCount_isBigO_max hd zero_lt_one hτ₂ hτ₃ hγ hk₁ hk_ne)
  set f := girgExponent d τ γ k α β
  set m := max 1 ((3 - τ) * (k : ℝ) / 2)
  by_contra hnot
  have hlt : 0 < f - m := sub_pos.mpr (lt_of_not_ge hnot)
  obtain ⟨C, hC⟩ := hO.bound
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (f - m) ≤ C := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hC] with n hn hCn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hm_pos : 0 < (n : ℝ) ^ m := Real.rpow_pos_of_pos hn_pos m
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le f), Real.norm_of_nonneg hm_pos.le] at hCn
    rw [show f - m = f + (-m) by ring, Real.rpow_add hn_pos, Real.rpow_neg hn_pos.le,
      ← div_eq_mul_inv]
    exact (div_le_iff₀ hm_pos).mpr hCn
  have htend := (tendsto_rpow_atTop hlt).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn1, hn2⟩ := (hev_le.and (htend.eventually_ge_atTop (C + 1))).exists
  dsimp at hn2
  linarith

/-! ### 3. Typical Cliques -/

private lemma measure_eq_zero_of_real_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Set α} (h : μ.real s = 0) : μ s = 0 := by
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h
  exact h.resolve_right (measure_ne_top _ _)

private lemma ae_forall_gt_girgAttrMeasure {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₁ : 1 < τ)
    (k : ℕ) :
    ∀ᵐ wx ∂girgAttrMeasure d w₀ τ k, ∀ i : Fin k, w₀ < wx.1 i := by
  let _ := isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ₁)
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  have hnull : (paretoMeasure w₀ (τ - 1)) (Set.Ioi w₀)ᶜ = 0 :=
    measure_eq_zero_of_real_eq_zero (by
      rw [probReal_compl_eq_one_sub measurableSet_Ioi,
        paretoMeasure_real_Ioi w₀ hw₀ hτ₁ le_rfl, div_self hw₀.ne', Real.one_rpow, sub_self])
  rw [girgAttrMeasure_def]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr fun i ↦ ae_iff.mpr
    (Measure.pi_eval_preimage_null (μ := fun _ : Fin k ↦ paretoMeasure w₀ (τ - 1)) hnull))

private lemma ae_forall_pos_torus_diff_girgAttrMeasure {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀)
    (hτ₁ : 1 < τ) {k : ℕ} (hk₁ : 1 ≤ k) :
    ∀ᵐ wx ∂girgAttrMeasure d w₀ τ k,
      ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), 0 < ‖wx.2 i.1 h - wx.2 ⟨0, hk₁⟩ h‖ := by
  let _ := isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ₁)
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  have hzero_circle : (volume : Measure UnitAddCircle) {0} = 0 := by
    have himg : {(0 : UnitAddCircle)} = (((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 0) := by
      ext u; simp [QuotientAddGroup.mk_zero]
    exact measure_eq_zero_of_real_eq_zero (by
      rw [himg, unitAddCircle_volume_real_image_Icc ⟨le_rfl, zero_le_one⟩
        ⟨le_rfl, zero_le_one⟩ le_rfl, sub_self])
  let S₀ : Set (UnitAddTorus (Fin d)) := {z | ∀ h : Fin d, 0 < ‖z h‖}
  have hS₀_meas : MeasurableSet S₀ := by
    rw [show S₀ = ⋂ h : Fin d, (fun z : UnitAddTorus (Fin d) ↦ ‖z h‖) ⁻¹' Set.Ioi 0 by
      ext z; simp [S₀]]
    exact MeasurableSet.iInter fun h ↦
      measurableSet_Ioi.preimage (continuous_norm.measurable.comp (measurable_pi_apply h))
  have hS₀_compl : (volume : Measure (UnitAddTorus (Fin d))) S₀ᶜ = 0 := by
    rw [show S₀ᶜ = ⋃ h : Fin d, (fun z : UnitAddTorus (Fin d) ↦ z h) ⁻¹' {(0 : UnitAddCircle)} by
      ext z; simp [S₀]]
    refine measure_iUnion_null fun h ↦ ?_
    rw [volume_pi]
    exact Measure.pi_eval_preimage_null
      (μ := fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) (i := h) hzero_circle
  have hS₀_real : (volume : Measure (UnitAddTorus (Fin d))).real S₀ = 1 := by
    rw [← compl_compl S₀, probReal_compl_eq_one_sub hS₀_meas.compl, measureReal_def, hS₀_compl,
      ENNReal.toReal_zero, sub_zero]
  let E : Set (Fin k → UnitAddTorus (Fin d)) :=
    {x | ∀ j : {j : Fin k // j ≠ ⟨0, hk₁⟩}, x j.1 - x ⟨0, hk₁⟩ ∈ S₀}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ j : {j : Fin k // j ≠ ⟨0, hk₁⟩},
        (fun x : Fin k → UnitAddTorus (Fin d) ↦ x j.1 - x ⟨0, hk₁⟩) ⁻¹' S₀ by ext x; simp [E]]
    exact MeasurableSet.iInter fun j ↦
      hS₀_meas.preimage ((measurable_pi_apply j.1).sub (measurable_pi_apply (⟨0, hk₁⟩ : Fin k)))
  have hE_compl :
      (Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))) Eᶜ = 0 :=
    measure_eq_zero_of_real_eq_zero (by
      rw [probReal_compl_eq_one_sub hE_meas]
      dsimp only [E]
      rw [torusPi_real_sub_mem (d := d) (⟨0, hk₁⟩ : Fin k) (fun _ ↦ hS₀_meas)]
      simp [hS₀_real])
  have hsub : {x : Fin k → UnitAddTorus (Fin d) |
      ¬ ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), 0 < ‖x i.1 h - x ⟨0, hk₁⟩ h‖} ⊆ Eᶜ :=
    fun x hx hmem ↦ hx fun i h ↦ hmem ⟨i.1, fun hEq ↦ by simpa [hEq] using i.2⟩ h
  rw [girgAttrMeasure_def]
  exact Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (measure_mono_null hsub hE_compl))

private lemma integrable_girgTupleProd {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₁ : 1 < τ)
    (γ scale : ℝ) (k : ℕ) :
    Integrable (fun wx : GirgAttrSpace d k ↦ ∏ p ∈ girgOffDiagPairs k,
      girgConnProb d γ scale (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖)
      (girgAttrMeasure d w₀ τ k) := by
  let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ₁ k
  refine Integrable.of_bound (measurable_girgTupleProd γ scale).aestronglyMeasurable 1
    (ae_of_all _ fun wx ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)]
  exact Finset.prod_le_one₀ (fun _ _ ↦ girgConnProb_nonneg ..) fun _ _ ↦ girgConnProb_le_one ..

private lemma girgMeasure_real_girgCliqueEvent_eq_integral {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀)
    (hτ₁ : 1 < τ) (γ : ℝ) {n k : ℕ} (v : Fin k ↪ Fin n) :
    (girgMeasure d w₀ τ γ n).real (girgCliqueEvent v) =
      ∫ wx : GirgAttrSpace d k, ∏ p ∈ girgOffDiagPairs k,
        girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1) (wx.1 p.2)
          ‖wx.2 p.1 - wx.2 p.2‖ ∂girgAttrMeasure d w₀ τ k := by
  have hset : girgCliqueEvent (d := d) v =
      {ω | girgTupleProj v ω.1 ∈ (Set.univ : Set (GirgAttrSpace d k))} ∩
        girgCliqueEvent v := by ext ω; simp
  rw [hset, girgMeasure_real_tuple_cliqueEvent_eq hw₀ hτ₁ γ v MeasurableSet.univ,
    setIntegral_univ]

/-- Strict positivity of the $k$-clique event probability for any injective $k$-tuple
$v : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$ when $k \ge 1$. -/
theorem girgMeasure_real_girgCliqueEvent_pos {d : ℕ} (hd : 0 < d) {w₀ τ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) {γ : ℝ} (hγ : 0 ≤ γ) {n k : ℕ} (hk₁ : 1 ≤ k) (v : Fin k ↪ Fin n) :
    0 < (girgMeasure d w₀ τ γ n).real (girgCliqueEvent v) := by
  have hτ₁ : 1 < τ := by linarith
  have hn_pos : 0 < n := Nat.zero_lt_of_lt (v ⟨0, hk₁⟩).isLt
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ₁ k
  rw [girgMeasure_real_girgCliqueEvent_eq_integral hw₀ hτ₁ γ v]
  set b : ℝ := min (((w₀ * w₀) / ((n : ℝ) * girgMean w₀ τ * (1 / 2 : ℝ) ^ d)) ^ γ) 1
  have hb_pos : 0 < b := lt_min (Real.rpow_pos_of_pos (by positivity) γ) zero_lt_one
  set c : ℝ := b ^ (girgOffDiagPairs k).card
  have hc_pos : 0 < c := pow_pos hb_pos _
  have hae_le : ∀ᵐ wx ∂girgAttrMeasure d w₀ τ k,
      c ≤ ∏ p ∈ girgOffDiagPairs k,
        girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1) (wx.1 p.2)
          ‖wx.2 p.1 - wx.2 p.2‖ := by
    filter_upwards [ae_forall_gt_girgAttrMeasure hw₀ hτ₁ k] with wx hwx
    rw [show c = ∏ _ ∈ girgOffDiagPairs k, b by simp [c]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hb_pos.le) fun p _ ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg (wx.2 p.1 - wx.2 p.2)) with hr0 | hr_pos
    · rw [← hr0, girgConnProb_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      exact min_le_right _ 1
    · rw [girgConnProb_of_pos (hw₀.trans (hwx p.1)).le (hw₀.trans (hwx p.2)).le
        (mul_pos (Nat.cast_pos.mpr hn_pos) hμ) hr_pos]
      refine min_le_min (Real.rpow_le_rpow (by positivity) ?_ hγ) le_rfl
      exact div_le_div₀ (mul_nonneg (hw₀.trans (hwx p.1)).le (hw₀.trans (hwx p.2)).le)
        (mul_le_mul (hwx p.1).le (hwx p.2).le hw₀.le (hw₀.trans (hwx p.1)).le)
        (mul_pos (mul_pos (Nat.cast_pos.mpr hn_pos) hμ) (pow_pos hr_pos d))
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr_pos.le (unitAddTorus_norm_sub_le_half hd _ _) d)
          (mul_nonneg (Nat.cast_nonneg n) hμ.le))
  have hconst : c = ∫ _ : GirgAttrSpace d k, c ∂girgAttrMeasure d w₀ τ k := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact hc_pos.trans_le (hconst.le.trans (integral_mono_ae (integrable_const c)
    (integrable_girgTupleProd hw₀ hτ₁ γ ((n : ℝ) * girgMean w₀ τ) k) hae_le))

private lemma cond_girgTupleEvent_eq {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    (γ : ℝ) {n k : ℕ} (v : Fin k ↪ Fin n) {S : Set (GirgAttrSpace d k)}
    (hS : MeasurableSet S) :
    ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real {ω | girgTupleProj v ω.1 ∈ S} =
      (∫ ω, girgTupleCliqueCount S ω ∂girgMeasure d w₀ τ γ n) /
        (∫ ω, girgCliqueCount k ω ∂girgMeasure d w₀ τ γ n) := by
  have hτ₁ : 1 < τ := by linarith
  let μ := girgMeasure d w₀ τ γ n
  let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
  have hcond : (μ[|girgCliqueEvent v]).real {ω | girgTupleProj v ω.1 ∈ S} =
      μ.real ({ω | girgTupleProj v ω.1 ∈ S} ∩ girgCliqueEvent v) /
        μ.real (girgCliqueEvent v) := by
    rw [measureReal_def, ProbabilityTheory.cond_apply (measurableSet_girgCliqueEvent v),
      ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm,
      ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  have hle : k ≤ n := by simpa using Fintype.card_le_of_injective v v.injective
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hle)
  have hden :=
    integral_girgTupleCliqueCount (d := d) hw₀ hτ₁ γ MeasurableSet.univ (n := n) (k := k)
  rw [setIntegral_univ] at hden
  rw [hcond, girgMeasure_real_tuple_cliqueEvent_eq hw₀ hτ₁ γ v hS,
    girgMeasure_real_girgCliqueEvent_eq_integral hw₀ hτ₁ γ v,
    integral_girgTupleCliqueCount hw₀ hτ₁ γ hS,
    show (girgCliqueCount k : GirgSampleSpace d n → ℝ) = girgTupleCliqueCount Set.univ from
      funext girgCliqueCount_eq_girgTupleCliqueCount_univ,
    hden, mul_div_mul_left _ _ hchoose_pos.ne']

/-- Exact conditional-probability identity for $W^{\mathrm{NG}}(\varepsilon)$:
$\mathbb{P}(\mathbf{v} \in W^{\mathrm{NG}}(\varepsilon) \mid \mathrm{GIRG}|_{\mathbf{v}} =
\mathcal{K}_k) = \mathbb{E}[N(\mathcal{K}_k, W^{\mathrm{NG}}(\varepsilon))] /
\mathbb{E}[N(\mathcal{K}_k)]$. -/
theorem cond_girgWNGEvent_eq {d : ℕ} (_ : 0 < d) {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    {γ : ℝ} (_ : 0 ≤ γ) {n k : ℕ} (_ : 1 ≤ k) (ε : ℝ) (v : Fin k ↪ Fin n) :
    ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real (girgWNGEvent d w₀ τ n k ε v) =
      (∫ ω, girgWNGCliqueCount d w₀ τ n k ε ω ∂girgMeasure d w₀ τ γ n) /
        (∫ ω, girgCliqueCount k ω ∂girgMeasure d w₀ τ γ n) := by
  rw [girgWNGEvent_def, show girgWNGCliqueCount d w₀ τ n k ε =
    girgTupleCliqueCount (girgWNGTupleSet d w₀ τ n k ε) from
    funext (girgWNGCliqueCount_def d w₀ τ n k ε)]
  exact cond_girgTupleEvent_eq hw₀ hτ₂ γ v (measurableSet_girgWNGTupleSet d w₀ τ n k ε)

/-- Exact conditional-probability identity for $W^{\mathrm{G}}(\varepsilon)$:
$\mathbb{P}(\mathbf{v} \in W^{\mathrm{G}}(\varepsilon) \mid \mathrm{GIRG}|_{\mathbf{v}} =
\mathcal{K}_k) = \mathbb{E}[N(\mathcal{K}_k, W^{\mathrm{G}}(\varepsilon))] /
\mathbb{E}[N(\mathcal{K}_k)]$. -/
theorem cond_girgWGEvent_eq {d : ℕ} (_ : 0 < d) {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    {γ : ℝ} (_ : 0 ≤ γ) {n k : ℕ} (_ : 1 ≤ k) (ε : ℝ) (v : Fin k ↪ Fin n) :
    ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real (girgWGEvent d w₀ τ n k ε v) =
      (∫ ω, girgWGCliqueCount d w₀ τ n k ε ω ∂girgMeasure d w₀ τ γ n) /
        (∫ ω, girgCliqueCount k ω ∂girgMeasure d w₀ τ γ n) := by
  rw [girgWGEvent_def, show girgWGCliqueCount d w₀ τ n k ε =
    girgTupleCliqueCount (girgWGTupleSet d w₀ τ n k ε) from
    funext (girgWGCliqueCount_def d w₀ τ n k ε)]
  exact cond_girgTupleEvent_eq hw₀ hτ₂ γ v (measurableSet_girgWGTupleSet d w₀ τ n k ε)

private lemma typicalcliques_tendsto_of_limits {d : ℕ} {w₀ τ γ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    {k : ℕ} {scale : ℕ → ℝ} (hscale_pos : ∀ᶠ n in Filter.atTop, 0 < scale n)
    {S : ℕ → Set (GirgAttrSpace d k)} (hS : ∀ n, MeasurableSet (S n))
    {pref Jε J : ℝ} (hpref : 0 < pref) (hJ : 0 < J)
    (hnum : Filter.Tendsto (fun n ↦ (∫ ω, girgTupleCliqueCount (S n) ω
      ∂girgMeasure d w₀ τ γ n) / scale n) Filter.atTop (nhds (pref * Jε)))
    (hden : Filter.Tendsto (fun n ↦ (∫ ω, girgCliqueCount k ω
      ∂girgMeasure d w₀ τ γ n) / scale n) Filter.atTop (nhds (pref * J)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v : Fin k ↪ Fin n,
      |((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real {ω | girgTupleProj v ω.1 ∈ S n} -
        Jε / J| < δ := by
  have hq := hnum.div hden (mul_pos hpref hJ).ne'
  rw [mul_div_mul_left _ _ hpref.ne'] at hq
  have hdiv_tend : Filter.Tendsto (fun n ↦
      (∫ ω, girgTupleCliqueCount (S n) ω ∂girgMeasure d w₀ τ γ n) /
        (∫ ω, girgCliqueCount k ω ∂girgMeasure d w₀ τ γ n))
      Filter.atTop (nhds (Jε / J)) := by
    refine hq.congr' ?_
    filter_upwards [hscale_pos] with n hn
    exact div_div_div_cancel_right₀ hn.ne' _ _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiv_tend δ hδ
  refine ⟨N, fun n hn v ↦ ?_⟩
  rw [cond_girgTupleEvent_eq hw₀ hτ₂ γ v (hS n)]
  simpa only [Real.dist_eq] using hN n hn

/-- Asymptotic convergence of the conditional $W^{\mathrm{NG}}(\varepsilon)$-probability in the
non-geometric regime $k > 2 / (3 - \tau)$: uniformly in $v : \mathrm{Fin}\,k \hookrightarrow
\mathrm{Fin}\,n$, $\mathbb{P}(\mathbf{v} \in W^{\mathrm{NG}}(\varepsilon) \mid
\mathrm{GIRG}|_{\mathbf{v}} = \mathcal{K}_k) \to J^{\mathrm{NG}}(\varepsilon) /
J^{\mathrm{NG}}$. -/
theorem thm_typicalcliques_ng_tendsto {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v : Fin k ↪ Fin n,
      |((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real (girgWNGEvent d w₀ τ n k ε v) -
        girgJNGTrunc d τ γ k ε / girgJNG d τ γ k| < δ := by
  simp_rw [girgWNGEvent_def]
  refine typicalcliques_tendsto_of_limits hw₀ hτ₂
    ((eventually_ge_atTop (1 : ℕ)).mono fun _ hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    (fun n ↦ measurableSet_girgWNGTupleSet d w₀ τ n k ε)
    (girgNGPrefactor_pos hw₀ hτ₂ k) (girgJNG_pos hd hτ₂ hτ₃ hγ hk) ?_
    (integral_girgCliqueCount_ng_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk) hδ
  simp_rw [← girgWNGCliqueCount_def]
  exact integral_girgWNGCliqueCount_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk hε

/-- Asymptotic convergence of the conditional $W^{\mathrm{G}}(\varepsilon)$-probability in the
geometric regime $1 \le k < 2 / (3 - \tau)$: uniformly in $v : \mathrm{Fin}\,k \hookrightarrow
\mathrm{Fin}\,n$, $\mathbb{P}(\mathbf{v} \in W^{\mathrm{G}}(\varepsilon) \mid
\mathrm{GIRG}|_{\mathbf{v}} = \mathcal{K}_k) \to J^{\mathrm{G}}(\varepsilon) /
J^{\mathrm{G}}$. -/
theorem thm_typicalcliques_g_tendsto {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v : Fin k ↪ Fin n,
      |((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real (girgWGEvent d w₀ τ n k ε v) -
        girgJGTrunc d w₀ τ γ k ε / girgJG d w₀ τ γ k| < δ := by
  simp_rw [girgWGEvent_def]
  refine typicalcliques_tendsto_of_limits hw₀ hτ₂
    ((eventually_ge_atTop (1 : ℕ)).mono fun _ hn ↦ Nat.cast_pos.mpr hn)
    (fun n ↦ measurableSet_girgWGTupleSet d w₀ τ n k ε)
    (girgGPrefactor_pos hw₀ hτ₂ k) (girgJG_pos hd hw₀ hτ₂ hτ₃ hγ hk₁ hk) ?_
    (integral_girgCliqueCount_g_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk₁ hk) hδ
  simp_rw [← girgWGCliqueCount_def]
  exact integral_girgWGCliqueCount_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk₁ hk hε

private lemma tendsto_cond_girgTupleEvent_of_ae {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    {γ : ℝ} (hγ : 0 ≤ γ) {n k : ℕ} (hk₁ : 1 ≤ k) (hd : 0 < d) (v : Fin k ↪ Fin n)
    {S : ℝ → Set (GirgAttrSpace d k)} (hS : ∀ ε, MeasurableSet (S ε))
    (hae_mem : ∀ᵐ wx ∂girgAttrMeasure d w₀ τ k,
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), wx ∈ S ε) :
    Filter.Tendsto
      (fun ε ↦ ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
        {ω | girgTupleProj v ω.1 ∈ S ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hτ₁ : 1 < τ := by linarith
  let μ := girgMeasure d w₀ τ γ n
  let g : GirgAttrSpace d k → ℝ := fun wx ↦ ∏ p ∈ girgOffDiagPairs k,
    girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖
  have hden_eq := girgMeasure_real_girgCliqueEvent_eq_integral (d := d) hw₀ hτ₁ γ v
  have hden_pos : 0 < ∫ wx, g wx ∂girgAttrMeasure d w₀ τ k :=
    hden_eq ▸ girgMeasure_real_girgCliqueEvent_pos hd hw₀ hτ₂ hγ hk₁ v
  have hnum_tend : Filter.Tendsto
      (fun ε ↦ ∫ wx in S ε, g wx ∂girgAttrMeasure d w₀ τ k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ wx, g wx ∂girgAttrMeasure d w₀ τ k)) := by
    let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ₁ k
    simp_rw [← integral_indicator (hS _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun ε ↦
        (measurable_girgTupleProd γ ((n : ℝ) * girgMean w₀ τ)).aestronglyMeasurable.indicator
          (hS ε))
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun wx ↦ by
        by_cases hmem : wx ∈ S ε
        · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg
            (Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)]
          exact Finset.prod_le_one₀ (fun _ _ ↦ girgConnProb_nonneg ..)
            fun _ _ ↦ girgConnProb_le_one ..
        · rw [Set.indicator_of_notMem hmem, norm_zero]; exact zero_le_one)
      (integrable_const (1 : ℝ)) ?_
    filter_upwards [hae_mem] with wx hwx
    exact tendsto_const_nhds.congr' (hwx.mono fun _ hε ↦ (Set.indicator_of_mem hε _).symm)
  have hrew : (fun ε ↦ ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
        {ω | girgTupleProj v ω.1 ∈ S ε}) =
      fun ε ↦ (∫ wx in S ε, g wx ∂girgAttrMeasure d w₀ τ k) /
        (∫ wx, g wx ∂girgAttrMeasure d w₀ τ k) := by
    ext ε
    rw [measureReal_def, ProbabilityTheory.cond_apply (measurableSet_girgCliqueEvent v),
      ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm, ← measureReal_def,
      ← measureReal_def, inv_mul_eq_div, hden_eq,
      girgMeasure_real_tuple_cliqueEvent_eq hw₀ hτ₁ γ v (hS ε)]
  rw [hrew]
  simpa only [div_self hden_pos.ne'] using hnum_tend.div_const
    (∫ wx, g wx ∂girgAttrMeasure d w₀ τ k)

private lemma eventually_between_mul_div {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε * s ≤ x ∧ x ≤ s / ε := by
  filter_upwards [Ioo_mem_nhdsGT (lt_min (div_pos hx hs) (div_pos hs hx))] with ε hε
  refine ⟨(le_div_iff₀ hs).mp (hε.2.le.trans (min_le_left _ _)), (le_div_iff₀ hε.1).mpr ?_⟩
  have h1 := (lt_div_iff₀ hx).mp (hε.2.trans_le (min_le_right _ _))
  linarith

/-- For fixed $n \ge k \ge 1$ and $v : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$, the
conditional probability $\mathbb{P}(\mathbf{v} \in W^{\mathrm{NG}}(\varepsilon) \mid
\mathrm{GIRG}|_{\mathbf{v}} = \mathcal{K}_k)$ tends to $1$ as $\varepsilon \downarrow 0$. -/
theorem cond_girgWNGEvent_tendsto_one {d : ℕ} (hd : 0 < d) {w₀ τ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) {γ : ℝ} (hγ : 0 ≤ γ) {n k : ℕ} (hk₁ : 1 ≤ k) (v : Fin k ↪ Fin n) :
    Filter.Tendsto
      (fun ε ↦ ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
        (girgWNGEvent d w₀ τ n k ε v))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hτ₁ : 1 < τ := by linarith
  have hs_pos : 0 < Real.sqrt (girgMean w₀ τ * (n : ℝ)) := Real.sqrt_pos.mpr
    (mul_pos (girgMean_pos hw₀ hτ₂) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (v ⟨0, hk₁⟩).isLt)))
  simp_rw [girgWNGEvent_def]
  refine tendsto_cond_girgTupleEvent_of_ae hw₀ hτ₂ hγ hk₁ hd v
    (measurableSet_girgWNGTupleSet d w₀ τ n k) ?_
  filter_upwards [ae_forall_gt_girgAttrMeasure hw₀ hτ₁ k] with wx hwx
  simp_rw [mem_girgWNGTupleSet, Filter.eventually_all, girgScaleInterval_half]
  exact fun i ↦ eventually_between_mul_div (hw₀.trans (hwx i)) hs_pos

/-- For fixed $n \ge k \ge 1$ and $v : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$, the
conditional probability $\mathbb{P}(\mathbf{v} \in W^{\mathrm{G}}(\varepsilon) \mid
\mathrm{GIRG}|_{\mathbf{v}} = \mathcal{K}_k)$ tends to $1$ as $\varepsilon \downarrow 0$. -/
theorem cond_girgWGEvent_tendsto_one {d : ℕ} (hd : 0 < d) {w₀ τ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) {γ : ℝ} (hγ : 0 ≤ γ) {n k : ℕ} (hk₁ : 1 ≤ k) (v : Fin k ↪ Fin n) :
    Filter.Tendsto
      (fun ε ↦ ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
        (girgWGEvent d w₀ τ n k ε v))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hτ₁ : 1 < τ := by linarith
  have hs_pos : 0 < (girgMean w₀ τ * (n : ℝ)) ^ (-(1 / (d : ℝ))) := Real.rpow_pos_of_pos
    (mul_pos (girgMean_pos hw₀ hτ₂) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (v ⟨0, hk₁⟩).isLt))) _
  simp_rw [girgWGEvent_def]
  refine tendsto_cond_girgTupleEvent_of_ae hw₀ hτ₂ hγ hk₁ hd v
    (measurableSet_girgWGTupleSet d w₀ τ n k) ?_
  filter_upwards [ae_forall_pos_torus_diff_girgAttrMeasure hw₀ hτ₁ hk₁] with wx hwx
  simp_rw [mem_girgWGTupleSet, Filter.eventually_all, girgScaleInterval_def]
  exact fun i h ↦ eventually_between_mul_div (hwx i h) hs_pos

private lemma girgScaleInterval_antitone {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (n : ℕ)
    {ε₁ ε₂ η : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    girgScaleInterval w₀ τ n ε₂ η ⊆ girgScaleInterval w₀ τ n ε₁ η := by
  intro x hx
  rw [girgScaleInterval_def] at hx ⊢
  have hs_nn : 0 ≤ (girgMean w₀ τ * (n : ℝ)) ^ η :=
    Real.rpow_nonneg (mul_nonneg (girgMean_nonneg hw₀.le hτ₂) (Nat.cast_nonneg n)) η
  exact ⟨(mul_le_mul_of_nonneg_right hε hs_nn).trans hx.1,
    hx.2.trans (div_le_div_of_nonneg_left hs_nn hε₁ hε)⟩

private lemma cond_girgTupleEvent_antitone {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    (γ : ℝ) {n k : ℕ} {S : ℝ → Set (GirgAttrSpace d k)} (hS : ∀ ε, MeasurableSet (S ε))
    {ε₁ ε₂ : ℝ} (hsub : S ε₂ ⊆ S ε₁) (v : Fin k ↪ Fin n) :
    ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real {ω | girgTupleProj v ω.1 ∈ S ε₂} ≤
      ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
        {ω | girgTupleProj v ω.1 ∈ S ε₁} := by
  have hτ₁ : 1 < τ := by linarith
  let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
  rw [cond_girgTupleEvent_eq hw₀ hτ₂ γ v (hS ε₂), cond_girgTupleEvent_eq hw₀ hτ₂ γ v (hS ε₁)]
  exact div_le_div_of_nonneg_right
    (integral_mono ((memLp_girgTupleCliqueCount (hS ε₂) _).integrable one_le_two)
      ((memLp_girgTupleCliqueCount (hS ε₁) _).integrable one_le_two)
      fun ω ↦ girgTupleCliqueCount_mono hsub ω)
    (integral_nonneg fun ω ↦ girgCliqueCount_nonneg k ω)

private lemma typicalcliques_of_limits {d : ℕ} {w₀ τ γ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    {k : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {T : ℕ → ℝ → Set (GirgAttrSpace d k)} (hT_meas : ∀ n ε, MeasurableSet (T n ε))
    (hT_anti : ∀ n {ε₁ ε₂}, 0 < ε₁ → ε₁ ≤ ε₂ → T n ε₂ ⊆ T n ε₁)
    {Jtrunc : ℝ → ℝ} {J : ℝ} (hJ_pos : 0 < J)
    (hJ_tend : Filter.Tendsto Jtrunc (nhdsWithin 0 (Set.Ioi 0)) (nhds J))
    (h_tend : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ v : Fin k ↪ Fin n,
      |((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
          {ω | girgTupleProj v ω.1 ∈ T n ε} - Jtrunc ε / J| < δ)
    (h_one : ∀ {n : ℕ} (v : Fin k ↪ Fin n), Filter.Tendsto
      (fun ε ↦ ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
        {ω | girgTupleProj v ω.1 ∈ T n ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :
    ∃ ε > 0, ∀ (n : ℕ) (v : Fin k ↪ Fin n),
      p ≤ ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
        {ω | girgTupleProj v ω.1 ∈ T n ε} := by
  set δ : ℝ := (1 - p) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith [hp.2]
  have hratio_tend : Filter.Tendsto (fun ε ↦ Jtrunc ε / J)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa [div_self hJ_pos.ne'] using hJ_tend.div_const J
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_order.mp hratio_tend).1 (1 - δ) (by linarith))
  set ε₀ : ℝ := r₀ / 2
  have hε₀ : 0 < ε₀ := half_pos hr₀
  have hε₀_ratio : 1 - δ < Jtrunc ε₀ / J := hr₀_sub ⟨hε₀, half_lt_self hr₀⟩
  obtain ⟨N, hN⟩ := h_tend hε₀ hδ
  have hgeN : ∀ n ≥ N, ∀ v : Fin k ↪ Fin n,
      p ≤ ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
        {ω | girgTupleProj v ω.1 ∈ T n ε₀} := by
    intro n hn v
    have hlt := hN n hn v
    have h1 : Jtrunc ε₀ / J - δ <
        ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
          {ω | girgTupleProj v ω.1 ∈ T n ε₀} := by
      linarith [neg_le_abs (((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
        {ω | girgTupleProj v ω.1 ∈ T n ε₀} - Jtrunc ε₀ / J)]
    dsimp [δ] at h1 hε₀_ratio; linarith [hp.2]
  have hfin : ∀ S : Finset ℕ, ∃ ε > 0, ε ≤ ε₀ ∧
      ∀ n ∈ S, k ≤ n → ∀ v : Fin k ↪ Fin n,
        p ≤ ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
          {ω | girgTupleProj v ω.1 ∈ T n ε} := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨ε₀, hε₀, le_rfl, fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim⟩
    | @insert a s _ ih =>
      obtain ⟨ε_s, hεs_pos, hεs_le, hεs⟩ := ih
      by_cases ha : k ≤ a
      · let v₀ : Fin k ↪ Fin a := Fin.castLEEmb ha
        obtain ⟨r_a, hra, hra_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
          ((tendsto_order.mp (h_one v₀)).1 p hp.2)
        refine ⟨min ε_s (r_a / 2), lt_min hεs_pos (half_pos hra),
          (min_le_left _ _).trans hεs_le, fun n hn hkn v ↦ ?_⟩
        have hmin_pos : 0 < min ε_s (r_a / 2) := lt_min hεs_pos (half_pos hra)
        rcases Finset.mem_insert.mp hn with rfl | hns
        · have hv₀_p : p ≤ ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v₀]).real
              {ω | girgTupleProj v₀ ω.1 ∈ T n (min ε_s (r_a / 2))} :=
            le_of_lt (hra_sub ⟨hmin_pos, (min_le_right _ _).trans_lt (half_lt_self hra)⟩)
          rwa [cond_girgTupleEvent_eq hw₀ hτ₂ γ v (hT_meas n _),
            ← cond_girgTupleEvent_eq hw₀ hτ₂ γ v₀ (hT_meas n _)]
        · exact (hεs n hns hkn v).trans (cond_girgTupleEvent_antitone hw₀ hτ₂ γ (hT_meas n)
            (hT_anti n hmin_pos (min_le_left _ _)) v)
      · refine ⟨ε_s, hεs_pos, hεs_le, fun n hn hkn v ↦ ?_⟩
        rcases Finset.mem_insert.mp hn with rfl | hns
        · exact (ha hkn).elim
        · exact hεs n hns hkn v
  obtain ⟨ε, hε_pos, hε_le, hε_ltN⟩ := hfin (Finset.Ico k N)
  refine ⟨ε, hε_pos, fun n v ↦ ?_⟩
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective v v.injective
  by_cases hnN : n < N
  · exact hε_ltN n (Finset.mem_Ico.mpr ⟨hkn, hnN⟩) hkn v
  · exact (hgeN n (not_lt.mp hnN) v).trans (cond_girgTupleEvent_antitone hw₀ hτ₂ γ (hT_meas n)
      (hT_anti n hε_pos hε_le) v)

/-- Typical non-geometric cliques dominate for $k > 2 / (3 - \tau)$: for every $p \in (0, 1)$,
there exists $\varepsilon > 0$ such that every injective $k$-tuple
$v : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$ satisfies
$\mathbb{P}(\mathbf{v} \in W^{\mathrm{NG}}(\varepsilon) \mid \mathrm{GIRG}|_{\mathbf{v}} =
\mathcal{K}_k) \ge p$ for all $n$. -/
theorem thm_typicalcliques_ng {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ)) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    ∃ ε > 0, ∀ (n : ℕ) (v : Fin k ↪ Fin n),
      p ≤ ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
        (girgWNGEvent d w₀ τ n k ε v) := by
  have hk₁ : 1 ≤ k := one_le_of_gt_two_div_three_sub hτ₂ hτ₃ hk
  simp_rw [girgWNGEvent_def]
  exact typicalcliques_of_limits hw₀ hτ₂ hp (measurableSet_girgWNGTupleSet d w₀ τ · k)
    (fun n _ _ hε₁ hε wx hwx ↦ mem_girgWNGTupleSet.mpr fun i ↦
      girgScaleInterval_antitone hw₀ hτ₂ n hε₁ hε (mem_girgWNGTupleSet.mp hwx i))
    (girgJNG_pos hd hτ₂ hτ₃ hγ hk) (tendsto_girgJNGTrunc hd hτ₂ hτ₃ hγ hk)
    (fun hε hδ ↦ by
      simpa [girgWNGEvent_def] using thm_typicalcliques_ng_tendsto hd hw₀ hτ₂ hτ₃ hγ hk hε hδ)
    (fun v ↦ by
      simpa [girgWNGEvent_def] using
        cond_girgWNGEvent_tendsto_one hd hw₀ hτ₂ (by linarith) hk₁ v)

/-- Typical geometric cliques dominate for $1 \le k < 2 / (3 - \tau)$: for every $p \in (0, 1)$,
there exists $\varepsilon > 0$ such that every injective $k$-tuple
$v : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$ satisfies
$\mathbb{P}(\mathbf{v} \in W^{\mathrm{G}}(\varepsilon) \mid \mathrm{GIRG}|_{\mathbf{v}} =
\mathcal{K}_k) \ge p$ for all $n$. -/
theorem thm_typicalcliques_g {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) (hk : (k : ℝ) < 2 / (3 - τ))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∃ ε > 0, ∀ (n : ℕ) (v : Fin k ↪ Fin n),
      p ≤ ((girgMeasure d w₀ τ γ n)[|girgCliqueEvent v]).real
        (girgWGEvent d w₀ τ n k ε v) := by
  simp_rw [girgWGEvent_def]
  exact typicalcliques_of_limits hw₀ hτ₂ hp (measurableSet_girgWGTupleSet d w₀ τ · k)
    (fun n _ _ hε₁ hε wx hwx ↦ mem_girgWGTupleSet.mpr fun i h ↦
      girgScaleInterval_antitone hw₀ hτ₂ n hε₁ hε (mem_girgWGTupleSet.mp hwx i h))
    (girgJG_pos hd hw₀ hτ₂ hτ₃ hγ hk₁ hk) (tendsto_girgJGTrunc hd hw₀ hτ₂ hτ₃ hγ hk₁ hk)
    (fun hε hδ ↦ by
      simpa [girgWGEvent_def] using
        thm_typicalcliques_g_tendsto hd hw₀ hτ₂ hτ₃ hγ hk₁ hk hε hδ)
    (fun v ↦ by
      simpa [girgWGEvent_def] using
        cond_girgWGEvent_tendsto_one hd hw₀ hτ₂ (by linarith) hk₁ v)

end Papers.arxiv_2106_01875

end

end
